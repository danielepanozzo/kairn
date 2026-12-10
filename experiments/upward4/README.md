# A four-limb interval rounded upward (experiment)

**This is a record: the header it describes has been removed.** The round-up interval of four limbs
is now the library's `kairn/upward4.hpp`, `kairn::upward::Interval<double, 4>`, over kernels generated
from listings (`include/kairn/gen/upward4.hpp`) whose statements of soundness are all proved since
version 0.7.0, and which claim no width ([the proofs page](../../docs/proofs/index.md); the plan, its
steps and what the generated kernels gave against this header:
[the design page](../../docs/developer/design/upward-k.md)).
There is no alias. What follows describes the experimental header as it was shipped in versions 0.5.0
and 0.6.0, and its measurements; the header (`include/kairn/experimental/upward4.hpp`,
`upward4_arrays.hpp`), its forms (`include/kairn/experimental/upward4_forms.hpp` here), its programs
(`CMakeLists.txt`, `tests/check.cpp`, `tests/sum_study.cpp` here) and the study of fallbacks for its
exact path (`experiments/upward4-fallback/`) are in the history of the repository. The exact checks
of the library's type, `tests/api/upward4/check.cpp`, were ported from `tests/check.cpp`.

**EXPERIMENTAL, NOT VERIFIED, opt-in. No bound stated here is proved.** In versions 0.5.0 and 0.6.0
its header was in the library's tree, `include/kairn/experimental/upward4.hpp`, shipped without proofs by the
owner's decision recorded on 2026-11-28 so that clients can experiment while the proofs are worked on:
a file that included it defined `KAIRN_EXPERIMENTAL_UNVERIFIED` first, nothing else in `include/`
included it, its exact checks ran as ctest tests (label `experimental`), and
[the concept page](../../docs/concepts/experimental.md) described it. It existed
so that a client can try a four-limb ("quad double") interval computed under the rounding mode upward,
and to measure it next to the one-limb and two-limb round-up intervals, before anyone decides whether
to prove it. No MSVC and no Windows were part of this experiment (GCC and Clang on Linux x86-64, Apple
clang and GCC on macOS arm64 only); the header refuses MSVC with a message.

Requires the rounding mode upward set by `kairn::upward::Scope` and the options of
`docs/concepts/upward.md` (GCC and Clang `-frounding-math`), exactly as `kairn/upward.hpp`, whose scopes,
barriers and conventions it reuses, and an FMA: on x86-64 compile with `-mfma`, which the CMake target
`kairn::fma` adds (and `-mavx2` for the four-lane forms: the functions on arrays, and a form of the
measurements); without it the library's headers that it includes stop the build. Its form of plain
numbers, whose fused operation is `std::fma` (correct, slow where it is not an instruction), is the
form of other targets, or of any target where it is forced.

```cpp
#define KAIRN_EXPERIMENTAL_UNVERIFIED       // the opt-in: no bound of the header is proved
#include <kairn/experimental/upward4.hpp>   // through the CMake targets kairn::upward and kairn::fma
namespace u4 = kairn::experimental::upward4;
u4::Interval x(1.0, 2.0), y(0.1);
u4::Interval z;
{
    kairn::upward::Scope scope;              // every operation that rounds runs inside a Scope
    z = x * y - u4::sqr(x) + 3.0;
}
bool positive = z.certainly_positive();     // exact members: any rounding mode
```

## What it is

`kairn::experimental::upward4::Interval` (`include/kairn/experimental/upward4.hpp`), for `double`:

- **Storage.** The interval $[a, b]$ is two *upper quadruples*: $(u_0, u_1, u_2, u_3)$ with
  $u_0 + u_1 + u_2 + u_3 \ge b$ and $(n_0, \dots, n_3)$ with $\sum n_i \ge -a$, so that every rounding
  goes up; in fact the stored values are the bounds: the interval is exactly $[-N, U]$. They sit in
  four registers of two lanes, $R_i = (u_i, n_i)$, lane 0 the upper bound and lane 1 the negated lower
  bound, as in `kairn::upward::Interval<double>` and the two-limb experiment: one four-limb operation
  rounded up computes both bounds. In memory $u_0, n_0, u_1, n_1, u_2, n_2, u_3, n_3$.
- **The invariant**, of each quadruple: every adjacent pair of limbs is upper-normalized,
  $a_i = \mathrm{RU}(a_i + a_{i+1})$ for $i = 0, 1, 2$ (the two-limb invariant on each pair: each later
  limb is not positive and smaller in magnitude than the gap below the limb before); a first limb
  $+\infty$ or $\pm\Omega$ has zero later limbs. It is equivalent to the strong form
  $a_i = \mathrm{RU}(a_i + \dots + a_3)$ (the header's comment gives the induction), which gives: the
  sign of the value from the first limb alone; the order of two quadruples as the lexicographic order
  of their limbs (the product takes the greater of two candidates by it); $a_0$ the tightest number
  above the value and $(a_0, a_1)$ the tightest two-limb upper pair, so that the conversions to fewer
  limbs are truncations.
- **How it is kept, by construction.** Each operation computes four limbs by a fixed sequence of
  two-sums rounded up and then tests, in both lanes, a few things in a few instructions: the invariant
  itself ($\mathrm{RU}(z_i + z_{i+1}) = z_i$, $|z_0| < \Omega$); for a product, that the steps whose
  error could fail to be a number of the format had an exact error (below), and that its first limb is
  not near underflow; for a sum, that the result is not more than 48 bits below the operands (a deep
  cancellation; the one error of the sum that may fail to be a number, the heads', is written exactly
  instead, below). Where a test fails, the operation returns its **cold path, which is exact**: the limbs,
  or the products of limbs, added as integers in a fixed-point accumulator of 2176 bits, from which the
  four limbs are taken out each rounded up, the best upper quadruple of the exact value; it also
  handles every special value. So every result satisfies the invariant whatever the fixed sequences
  do; what is argued (and only tested) of the sequences is their tightness and how rarely they leave
  the fast path.
- **The rule that makes every result an upper bound: a term is never dropped, only rounded up.** Every
  operation is rounded up; a two-sum $(s, t)$ rounded up has $s + t \ge a + b$ for every pair; the error
  of a product, one fused operation rounded up, is the exact error when nothing underflows and at least
  it in every case; the products of limbs that are not kept exactly (levels 3 to 6) are computed by
  fused operations rounded up, an upper bound of them whatever their signs; the only terms left out are
  errors of additions rounded up, which are not positive.
- **The register forms**: the two-limb experiment's register layer (`KAIRN_UPWARD2_FORM`): SSE2 with FMA
  on x86-64 (`__m128d`; the measured four-lane product form `sel4` on AVX2), NEON on AArch64
  (`float64x2_t`; every comparison an integer test of the bits, as the two-limb header does, because
  Clang under strict floating point scalarizes vector comparisons of doubles), two plain doubles
  elsewhere.

### The sum

The shape of the *sloppy* addition of quad-double arithmetic (Hida, Li and Bailey, "Algorithms for
Quad-Double Precision Floating Point Arithmetic", ARITH 15, 2001): the limbs of each level added by a
two-sum, each level gathered with the errors of the level above, then a renormalization. Under rounding
upward it differs in three ways:

- Every two-sum is one rounded up (the two-limb experiment's `two_sum`, the smaller of the two orders of
  Fast2Sum's last steps, and `two_sum_nonpos` for operands that are not positive), and every error that
  the published algorithm drops as below its error bound is either kept or, being not positive, rounded
  up instead.
- **The error of a sum rounded up is not always a number of the format**: when the smaller operand is
  positive and more than about 53 bits below the larger, $\mathrm{RU}(a + b)$ steps up and the error is
  $(a - s) + b$, a run of ones from the last place of $s$ down to the last bit of $b$, which no number
  holds (Boldo, Graillat and Muller, "On the robustness of the 2Sum and Fast2Sum algorithms", ACM TOMS
  44(1), 2017, state that the error of a sum rounded up or down is a number when the exponents differ by
  at most $p - 1 = 52$; their statement read here as Yang et al. quote it, arXiv:2404.05948, Lemma 3.7,
  not in their own text). A two-sum would return its rounding up, losing up to $2^{-53}$ of it, which at
  the heads costs $2^{-105}$ of the result. In a sum of two upper quadruples every later limb and every
  error is not positive, so only the heads' two-sum meets it (a sum with a much smaller positive
  number), and the heads' error is **written exactly as three numbers** (`two_sum_cascade`): with $a$
  the operand of the greater magnitude, $r = \mathrm{RU}(a - s)$, $c_1 = \mathrm{RU}(r + b)$,
  $n_1 = \mathrm{RU}(r - c_1)$, $c_2 = \mathrm{RU}(b + n_1)$, $n_2 = \mathrm{RU}(n_1 - c_2)$,
  $c_3 = \mathrm{RU}(b + n_2)$, each step peeling about 53 bits of the run of ones: $c_1$ in level 1,
  $c_2$ in level 2, $c_3$ with level 2's new error rounded into the last level, the rest, below level
  4 and not positive, left out. Every rounding of the chain keeps it an upper bound for any numbers,
  with no lemma ($e = (a - s) + b \le r + b \le c_1$, $e - c_1 \le b + n_1 \le c_2$, $e - c_1 - c_2 \le
  b + n_2 \le c_3$); that its steps are exact, which only the tightness needs, is Fast2Sum's lemma of
  directed rounding (its first two operations exact when the first operand is the larger: Boldo,
  Graillat and Muller, the same quotation) applied to the pairs $(a, b)$, $(r, b)$, $(n_1, b)$,
  $(n_2, b)$, and is tested (below). So the sum tests no step's exactness, and a sum of operands of
  very different magnitudes stays on the fast path. Where the heads' error is a number, $c_2 = c_3 = 0$
  and the result is, bit for bit, that of the sum until 2026-11-28 (the form `tested`, which tested the
  heads' exactness and took the exact cold path where it failed: "The sum of far magnitudes", below).
- The heads are added to level 1 before the renormalization, so that when they cancel (a difference of
  close numbers) the new head is the small exact sum and what remains is two levels below it.

Two forms: **accurate** (the type's): every error kept down to the fifth level and the renormalization
exact until the last limb, so that the result is within a few units of its own fourth limb's last
place for cancellations up to 48 bits (beyond, the exact cold path); **sloppy**
(`KAIRN_UPWARD4_SUM_SLOPPY`): the fourth limbs' error and the third level's errors rounded up, whose
excess is relative to the operands rather than to the result. Both write the heads' error by the
cascade. Their times and tightness are below.

**What still takes the sum's exact cold path**: a cancellation of more than 48 bits (the result's first
limb below $2^{-48}$ of the larger head, and not zero), special values, overflow, and a carry the fixed
sequence did not propagate (the invariant's test). On the checks' classes that is 31.5% of the class of
cancellations of 30 to 210 bits (those beyond 48), 2.1% of the partial cancellations of 1 to 48 bits,
2.8% of the differences of results of earlier operations, 0.01% of the values near overflow, and no sum
of any other class ("How often each operation takes the cold path", below). **`width` and `radius`**
are the sum of the two quadruples $U + N$, whose heads cancel: on an interval narrower than $2^{-48}$ of
its bounds (every narrow interval of the benchmark's kind) they take the exact cold path, and the
cascade does not change that ("The sum of far magnitudes", below, has the times).

### The product

The shape of the accurate multiplication of quad-double arithmetic: the products $p_i q_j$ by level
$i + j$; levels 0 to 2 with their errors (one fused operation each, exact when nothing underflows),
level 3 by a chain of fused operations rounded up, and levels 4 to 6, which the published algorithm
drops, also computed by fused operations rounded up (each can be positive: leaving one out would be a
bug). Each level is gathered by two-sums rounded up, and a renormalization ends it.

The inexact errors of sums rounded up meet the product where a positive term of one level is added to
a larger term of the level above. The products of the interval case table pair operands whose tails
have the same sign relative to their heads, so level 1 is never positive and its two-sums are exact;
level 2's $p_1 q_1$ has the sign of the head, so the renormalization's step of levels 1 and 2 keeps its
error exactly as two numbers ($r = c_1 - s_1$, exact because $|c_1| \ge |v|$, which is tested, and $v$,
gathered by a fast two-sum whose exactness is tested), and its first step tests its own exactness; the
product takes the exact cold path only where a test fails, which on the checks' classes happens only
below $2^{-860}$ and at the overflow threshold ("How often each operation takes the cold path",
below). The square has its own network (14 products instead of 22), and chooses its operands by
branches on the signs of the first limbs, as the product's form `branch` does.

**The interval product** decides the case from the signs of the bounds' first limbs, one quadruple
product per bound except where both intervals contain zero (two candidates per bound, the
lexicographic greater; only the chosen candidate's exactness matters). Forms (`upward4_forms.hpp`):
`branch` (the type's: the cases by branches, every case sharing one product network), `table` (the
lanes of each case by a table of permutations, a branch only to the case of two zeros), `sel2`
(branch-free: two candidates per bound always), `sel4` (AVX2: `sel2`'s two candidates in the four lanes
of 256-bit registers). The forms that compute every candidate also test level 1's two-sums (their
other pairs mix the signs), and there meet the error the sum's heads met (a positive term far below the
other, "The sum" above): in the checks `sel2` and `sel4` took the exact cold path on 32% of the products of
points over $2^{\pm 60}$, where `branch` takes none, and the benchmark's determinant on points 5.2 to 8.9
times `branch`'s time with them. They are forms of the measurements, and were not changed. The square's form without branches on the signs, its two bounds' maximum
taken by masks for every interval, is `sqr_sel`, kept for the measurements.

### What a client has

Construction from one or two numbers (the cases of `Interval<double, 2>`: the empty set when
`hi < lo`, the whole line for a NaN or the same infinity twice), `empty()`, `whole()`, `from_limbs` and
`to_limbs` (the eight numbers), `upper_limb(i)` and `neg_lower_limb(i)` (exact access); `+`, `-`,
unary `-`, `*`, `sqr`, the same with a `double`; `lower()` and `upper()`, the bounds rounded outward to
numbers (exact: the first limbs); `certainly_positive()`, `certainly_negative()`, `contains_zero()`,
`is_empty()`; `width(x)` and `radius(x)`, rounded up (under the mode upward). Conversions, each
containing its operand: `from_upward2` and `to_upward2` (the two-limb round-up type: exact, any mode;
to it a truncation), `from_upward1` and `to_upward1` (`kairn::upward::Interval<double>`: exact, any
mode), `from_interval` (`Interval<double, 2>`, **under the mode upward**: each bound peeled exactly into
an upper quadruple) and `to_interval` (**under rounding to nearest**: the first two limbs, exactly).
The exact members are the same in every mode and under every option; every operation that rounds needs
a `kairn::upward::Scope`.

The functions on arrays (`include/kairn/experimental/upward4_arrays.hpp`): `add`, `sub` and `mul`,
`z = x + y`, `x - y`, `x y` element by element, on views `View<double>` (written) and
`View<const double>` (read) of eight plain arrays, `u[0..3]` and `n[0..3]` (element $k$ has the upper
quadruple $(u_0[k], \dots, u_3[k])$ and the negated lower one $(n_0[k], \dots, n_3[k])$, a canonical
state, as `to_limbs` gives them) and a length. The views have the same length; the result may be
written into an operand's arrays or into arrays that overlap neither. Each function holds its own
scope of the mode upward, so it may be called where the mode is to nearest; each element is the type's
operator's result for it, bit for bit. They are called by their qualified names
(`kairn::experimental::upward4::add`), being in an unnamed namespace.

The two-limb type (`experiments/upward2`) has the same members added: `lower()`, `upper()`, the three
predicates, `width`, `radius`, `from_upward1`, `to_upward1`.

**Missing**: division, square root, hull, intersection, comparisons beyond the sign predicates, `float`,
MSVC, Windows; a fast path for `width` and `radius` of an interval narrower than $2^{-48}$ of its bounds
("What still takes the sum's exact cold path", above); a checked build's reports (`KAIRN_CHECKS`
asserts the mode, as `kairn/upward.hpp`, and checks nothing of the operands).

### Special values

As the two-limb experiment (which follows `Interval<double, 2>`): the empty set (NaN first limbs), the
unbounded intervals (a first limb $+\infty$), $0 \cdot \infty = 0$, an infinite or NaN number operand of
an operation with a number is the whole line; a first limb $-\Omega$ is a finite bound (a value below
$-\Omega$ rounds up to it); a bound above $\Omega$ becomes $+\infty$. Checked on every pair of a list of
38 special intervals (the two-limb experiment's list converted, and quadruples with near-full tails,
subnormal limbs and a first limb next to $\Omega$) against the exact range in the extended reals; the
structure of every answer (empty, which bounds are infinite) compared with the two-limb type's: equal on
all but 79 of 9576 cases, all at the overflow threshold, where four limbs keep a finite bound that two
limbs make infinite (listed by the check program).

## What was measured (2026-11-27, 2026-11-28 after the changes below, and the final code)

**What changed on 2026-11-28** (the reasons in the header's comments):

- **The sum's heads by the cascade** (the owner's decision of 2026-11-28): "The sum" above, and "The sum
  of far magnitudes" below, which has its measurements.
- **The product's step of level 1 with level 2.** A product of bounds of the sign of the head has a
  positive term in level 2, the product of the second limbs (the square of the second limb, for the
  upper bound of a square). Where it outweighs the level's errors and lies far below the last place of
  level 1, the error of their sum rounded up is not a number of the format; the fast path tested it
  and sent the operation to the exact cold path: 0.7-2.7% of the squares and 0.04-1.3% of the products
  of the checks' classes away from underflow and overflow, 2.1% of the squares on the benchmark's kind
  of operands, at about half a microsecond each (this made the square 1.9 to 3.0 times slower than a
  product). The renormalization now keeps that error exactly as two numbers, $r = c_1 - s_1$ (exact
  when $|c_1| \ge |v|$, tested) and $v$, gathered by one more fast two-sum whose exactness is tested,
  the second of its two terms joining the last step so that no path to the first two limbs gets
  longer. Wherever the earlier version's test passed, the results are the same.
- **The square** chooses its operands by branches on the signs of the first limbs, as the product's form
  `branch` does, instead of computing the lexicographic maximum of its two bounds over the four limbs
  and the lanes by masks for every interval; the maximum is taken only where the two first limbs are
  equal (a symmetric interval). The form without branches on the signs is kept for the measurements
  (`sqr_sel` in `upward4_forms.hpp`).
- **The cold paths' accumulator** uses only the words the terms' range needs (4 to 8 of its 34 for
  quadruples without wide gaps) and builds each limb without a call of the C library. Measured on the
  final code on points of four limbs (`tests/sum_study.cpp`, mode `cold`), a sum's cold path takes 165 to
  209 ns and a product network's 245 to 258 ns on the M3 with Apple clang (198 to 285 and 372 to 401 with
  GCC 16; on the Zen 2 436 to 564 and 896 to 924 with GCC 13, 422 to 492 and 607 to 629 with Clang 18).
- **The functions on arrays** (`upward4_arrays.hpp`): `add`, `sub`, `mul` element by element over eight
  plain arrays (the limbs $u_0..u_3$ and $n_0..n_3$, `View`), each function holding its own scope of the
  mode upward, vectorized across elements (four per register on AVX2, two elsewhere) with the type's
  kernels and tests lane by lane, the product's case chosen by masks with the type's pairs (two
  candidates only in packs where an element has both operands containing zero); a pack in which an
  element fails a test, and the remainder, go through the type's operators. Each element is the type's
  result for it, bit for bit (the checks compare them).

`kairn-bench-up-LEVEL` with `KAIRN_BENCH_UPWARD2` and `KAIRN_BENCH_UPWARD4` on, `--reps 31`, three runs
per configuration at `-O2` and three at `-O3`: Apple M3 Max with Apple clang 21 and GCC 16 (not
pinned, each run waiting for a one-minute load average below 3); AMD EPYC 7452 (Zen 2), one logical CPU
of the second socket pinned, its SMT sibling idle, with GCC 13 and Clang 18. The same operands for every
type (the two-limb experiment's intervals of half-width $2^{-80}$, points). Time per operation, the
minimum per run, the range over the six runs of a configuration (M3 Apple clang | M3 GCC | Zen 2 GCC |
Zen 2 Clang); ratios taken within each run. The tables below, and the ratios that follow them up to the
table "Before and after", are of the final code, with the sum's cascade: runs of 2026-11-28 (Apple clang
on the M3; the Zen 2) and of 2026-11-30 (GCC 16 on the M3). "Before and after" and the paragraph after it
are of the first round of 2026-11-28 (the product's changes): its "before" is the program of the code
before those changes, built and run once per level in the same session, and the three runs per level of
2026-11-27.

| ns | 1 limb (`kairn::upward`) | 2 limbs | 4 limbs | 4 limbs / 2 limbs |
|---|---|---|---|---|
| sum, loop | 0.36-0.38, 0.36-0.61, 0.59-0.60, 0.60-0.82 | 2.14-2.21, 2.07-2.22, 5.18-5.21, 5.16-5.34 | 11.6, 11.5-12.4, 28.6-29.1, 28.6-28.7 | 5.2-5.4, 5.2-5.6, 5.5-5.6, 5.4-5.6 |
| product, loop | 1.10-1.17, 1.16-1.18, 1.99-2.01, 1.99-2.14 | 1.81-1.85, 2.16-2.23, 3.88-4.55, 4.35-4.66 | 11.7-12.4, 12.2-12.9, 34.4-34.8, 32.7-33.3 | 6.5-6.7, 5.6-5.9, 7.6-8.8, 7.1-7.6 |
| sum, chain | 0.71, 0.72-0.74, 1.01-1.04, 1.01-1.18 | 8.57, 8.52-8.54, 10.2-10.3, 10.2-10.7 | 22.6, 22.4, 28.8-29.3, 27.3-27.7 | 2.6, 2.6, 2.8-2.9, 2.6-2.7 |
| product, chain | 4.57-4.87, 4.56-4.77, 3.26-3.52, 3.55-3.56 | 5.77-5.78, 5.50-5.88, 7.59-7.66, 10.0-10.7 | 19.5-20.5, 21.2-22.9, 34.0-34.3, 31.2-31.9 | 3.4-3.6, 3.7-3.9, 4.5, 2.9-3.1 |
| 3 by 3 determinant on points | 11.6-11.8, 11.6-11.7, 22.4-22.6, 23.2-23.4 | 51.6-55.6, 53.5-58.7, 147-149, 155-156 | 348-349, 378-379, 749-757, 703-705 | 6.3-6.7, 6.4-7.1, 5.0-5.1, 4.5 |
| Horner of degree 8 | 14.2-15.2, 14.8-16.5, 27.0-27.1, 26.6-27.1 | 77.3-77.7, 75.9-76.8, 143-144, 161-162 | 326-327, 325-326, 515-517, 480-482 | 4.2, 4.2-4.3, 3.6, 3.0 |

**The square and the product, four limbs** (same runs; the square on X, and on XR whose signs are random
and do not repeat within a call, as the product's):

| | ns | over the product of the same operands |
|---|---|---|
| product, loop | 11.7-12.4, 12.2-12.9, 34.4-34.8, 32.7-33.3 | |
| square, loop | 9.54-10.21, 9.36-10.05, 26.7-26.9, 23.8-23.9 | 0.82-0.84, 0.77-0.78, 0.77-0.78, 0.71-0.73 |
| product, random signs | 11.9-12.8, 12.7-13.7, 45.8-46.1, 39.9-40.2 | |
| square, random signs | 11.5-12.3, 9.45-10.51, 31.8-32.0, 28.9-29.0 | 0.94-0.97, 0.74-0.79, 0.69-0.70, 0.72 |
| square without branches on the signs (`sqr_sel`), loop | 12.1-13.0, 11.2-12.0, 28.4-28.9, 27.2-27.3 | 1.01-1.07, 0.92-0.95, 0.82-0.84, 0.82-0.84 |
| the same, random signs | 12.0-12.9, 11.0-11.8, 28.2-28.4, 27.2-27.3 | 0.97-1.01, 0.83-0.89, 0.61-0.62, 0.68 |

The square is faster than the product everywhere: 0.71-0.84 of its time in loops, 0.69-0.97 on random
signs (before the first changes of 2026-11-28: 1.9 to 3.0 times). Its form without branches is slower on
the usual operands (1.06-1.28 times the type's) and faster on random signs only on the Zen 2 (0.88-0.94
times; 1.04-1.17 on the M3), as the product's forms are; the type keeps the branches. The product where
both intervals contain zero (two candidates per bound) is 1.8 to 2.1 times the product of one sign.

**Before and after** the first changes of 2026-11-28 (the product's; runs of that round, not those of the
tables above), the time of that round over the time of the code before the changes, the range over
every pair of runs of a level (M3 Apple clang | M3 GCC | Zen 2 GCC | Zen 2 Clang):

| | over the code before, run in the same session | over the runs of 2026-11-27 |
|---|---|---|
| sum, loop (unchanged) | 0.89-1.00, 1.00-1.02, 0.99-1.02, 0.98-1.03 | 0.98-1.10, 1.02-1.05, 1.00-1.02, 0.99-1.02 |
| product, loop | 0.68-0.76, 0.62, 0.68-0.69, 0.76-0.77 | 0.73-0.79, 0.60-0.63, 0.68-0.69, 0.77-0.78 |
| product, one sign | 0.67-0.75, 0.58-0.61, 0.68, 0.75-0.78 | 0.71-0.78, 0.59-0.62, 0.68, 0.77-0.79 |
| product, around zero | 0.59-0.68, 0.49-0.50, 0.54-0.55, 0.77-0.79 | 0.63-0.73, 0.50-0.51, 0.54-0.55, 0.77-0.79 |
| product, random signs | 0.83-0.91, 0.79-0.82, 0.90-0.91, 0.92-0.93 | 0.89-0.92, 0.78-0.82, 0.91, 0.91-0.92 |
| square, loop | 0.24-0.29, 0.15-0.16, 0.21, 0.28-0.30 | 0.25-0.31, 0.16, 0.21, 0.28-0.30 |
| product, chain | 0.78-0.84, 0.67-0.69, 0.68-0.69, 0.75-0.77 | 0.82-0.91, 0.68-0.71, 0.68-0.69, 0.76-0.77 |
| product chain, random signs | 0.89-0.94, 0.82-0.86, 0.91-0.92, 0.91 | 0.98-1.02, 0.82-0.90, 0.91, 0.91-0.92 |
| 3 by 3 determinant on points | 0.87-0.95, 0.87-0.89, 0.87-0.89, 0.91-0.92 | 0.93-1.03, 0.88-0.89, 0.83-0.88, 0.91-0.92 |
| Horner of degree 8 | 0.95-0.99, 0.95-1.01, 1.01, 0.99 | 1.08, 0.97-1.01, 1.01, 0.99 |

In that round the M3 was shared with other work (a one-minute load average of 2.5 to 3 at the runs'
start), and code that did not change took up to 10% more time than on 2026-11-27; with Apple clang the
four-limb time over the two-limb type's in the same run, that round over 2026-11-27: Horner 0.98-0.99, the determinant
0.91-1.01, a product loop 0.71-0.77, a product chain 0.75-0.83, the sum chain 1.00-1.08. Horner did not
gain: its products have the full tails of earlier results, which never took the cold path; a first
version of the change, which added the second error term before the second vector sum (two operations
more on the path to the second limb), made it 3 to 10% slower on the Zen 2, and the version kept is
within 1% there.

**The functions on arrays**, time per element (the same X and Y, 256 elements per call; the loop of the
type's operators over the same eight arrays, element by element inside one scope, is what a client
would write without them; the runs of the tables above, on the final code):

| ns per element | functions on arrays | loop of the operators over the same arrays | arrays over that loop | arrays over the type's loop on its own layout | 4 limbs over 2 limbs (arrays) |
|---|---|---|---|---|---|
| sum | 11.9-12.6, 10.9-12.4, 14.4-14.5, 13.8-14.0 | 13.6-14.0, 13.5-14.5, 36.1-36.6, 29.8-30.0 | 0.87-0.92, 0.81-0.90, 0.40, 0.46-0.47 | 1.03-1.09, 0.95-1.05, 0.50-0.51, 0.48-0.49 | 5.2-5.5, 4.8-5.5, 5.8-5.9, 5.4-5.5 |
| difference | 11.9-12.8, 11.0-12.4, 14.5-14.6, 13.8-13.9 | 14.0-15.0, 13.9-15.0, 36.2-36.4, 30.5-30.6 | 0.82-0.85, 0.77-0.89, 0.40, 0.45-0.46 | 1.01-1.08, 0.92-1.02, 0.49-0.50, 0.47-0.48 | 5.2-5.6, 4.9-5.5, 5.8-5.9, 5.4-5.5 |
| product | 13.3-13.7, 13.9-14.8, 15.7-15.8, 15.1-15.2 | 13.6-14.6, 14.6-15.7, 41.0-41.4, 34.5-34.6 | 0.94-0.97, 0.89-1.01, 0.38, 0.44 | 1.11-1.14, 1.09-1.19, 0.45-0.46, 0.45-0.46 | 4.0-4.1, 4.1-4.4, 4.3-4.4, 3.3 |

On the Zen 2 (AVX2, four elements per register) the functions take 0.38-0.47 of the loop of the
operators over the same arrays and about half the time of the type's own loop; on the M3 (NEON, two
elements per register, as many as the type's own registers hold) 0.77-1.01 of that loop, and from 0.92
to 1.19 times the type's loop on its own layout: there they save the gathering of each element's limbs,
not arithmetic. GCC 16 at `-O2` kept the header's loops over the four limbs as loops (the arrays of
registers then in memory, the product 1.3 times that loop) until they were marked for complete
unrolling.

There is no default type of four limbs. Against the default `Interval<double, 2>` on the same operands
(same runs), the four-limb round-up type takes 0.72-0.77, 0.77-0.82, 0.51-0.58 and 0.70-0.71 of its
time for the determinant, 0.44-0.73 for Horner and 0.42-0.45 for a product; `Ball<double, 2>` takes
0.85-1.04 of the two-limb round-up type's time for the determinant.

The forms of the product, against `branch` within a run: `table` 1.11-1.26 times in loops of one sign
(0.91-0.93 on Zen 2 for random signs, where `branch` mispredicts; 1.14-1.20 on the M3); `sel2` 1.9-2.7
times on one sign; `sel4` (AVX2, Zen 2) 1.23-1.47 times on one sign: the 256-bit registers do not pay for
the branch-free form. On the determinant of points `sel2` takes 5.2 to 8.9 times `branch`'s time and
`sel4` 5.7 to 8.6 (their exact cold path, "The product" above). The sloppy sum takes 0.76-0.89 of the
accurate sum's time in loops and chains and 0.87-0.94 in the determinant and Horner.

The machine code of the loops (x86-64, the final code; the widest loop of each function, all its paths):
the sum 170-195 instructions (the form `tested`, the sum until 2026-11-28, 164-182), the product 450-482
over all its cases (381-487 before the first changes of 2026-11-28), the square 217-234 (by masks,
`sqr_sel`, 221-451), against 39 and 114-216 for two limbs and 7-18 and 23 for one; nothing is called in
them but the cold paths. The widths, on points (the exact values in integer arithmetic), the same as
before: the four-limb determinant is exact on these points (width 0: its exact value, about 170 bits,
fits in four limbs); Horner of degree 8 has a median width of $6.6\cdot 10^{-63}$ of the value against
$1.5\cdot 10^{-30}$ for two limbs and $1.3\cdot 10^{-14}$ for one.

**How often each operation takes the cold path**, per class of the checks (the share of results; the same
with every compiler and level, the classes' operands differing slightly between compilers): the square
and the product before the changes of 2026-11-28 above (100 000 cases per class, Apple clang `-O2`) and
on the final code; the sum until 2026-11-28 (the form `tested`) and the type's sum on the final code (2
million cases per class, every variant of the checks with GCC 13, Clang 18, Apple clang 21 and GCC 16):

| class | square, before | square | product, before | product | sum until 2026-11-28 (`tested`) | sum |
|---|---|---|---|---|---|---|
| as the benchmark (two limbs, $2^{-80}$, $2^{\pm 8}$) | 2.1% | 0 | 0.12% | 0 | 0 | 0 |
| points, $2^{\pm 60}$ | 1.5% | 0 | 0.05% | 0 | 30% | 0 |
| narrow, $2^{-20}..2^{-200}$ | 1.8% | 0 | 0.10% | 0 | 30% | 0 |
| wide (unrelated bounds) | 1.5% | 0 | 0.09% | 0 | 32% | 0 |
| around zero | 1.4% | 0 | 0.15% | 0 | 46% | 0 |
| zeros (a bound 0, [0, 0]) | 0.72% | 0 | 0.04% | 0 | 7.6% | 0 |
| cancellation (30..210 bits) | 1.9% | 0 | 1.3% | 0 | 38% | 32% |
| limbs with gaps | 1.8% | 0 | 0.23% | 0 | 36% | 0 |
| magnitudes apart (up to $2^{300}$) | 1.7% | 0 | 0.19% | 0 | 82% | 0 |
| results of earlier operations | 2.7% | 0 | 0.50% | 0 | 2.2% | 0 |
| any kind, $2^{\pm 500}$ | 7.3% | 5.7% | 1.4% | 1.2% | 83% | 0 |
| tiny (later limbs underflow) | 100% | 100% | 87% | 87% | 76% | 0 |
| huge (near overflow) | 100% | 100% | 73% | 73% | 63% | 0.012% |
| gap $2^{-20}$ | — | 0 | — | 0 | 0 | 0 |
| gap $2^{-40}$ | — | 0 | — | 0 | 0 | 0 |
| gaps $2^{-50}$ to $2^{-56}$ | — | 0 | — | 0 | 30% | 0 |
| gap $2^{-60}$ | — | 0 | — | 0 | 92% | 0 |
| gap $2^{-100}$ | — | 0 | — | 0 | 93% | 0 |
| gap $2^{-300}$ | — | 0 | — | 0 | 93% | 0 |
| gaps $2^{-0}$ to $2^{-1000}$, $x > 0 > y$ | — | 28% | — | 14% | 81% | 0 |
| partial cancellation (1..48 bits) | — | 0 | — | 0 | 2.4%-2.5% | 2.1% |

What remains for the square and the product is by design: below $2^{-860}$ (tiny values, and the
squares and products of $2^{\pm 500}$ and of the gaps up to $2^{-1000}$ that fall there) and at the
overflow threshold the fast path does not hold. **The sum** took the cold path wherever the two
operands' magnitudes differed by more than about $2^{53}$ (the form `tested`: 30% of the pairs of
numbers spread over $2^{\pm 60}$, 82 to 83% over $2^{\pm 300}$ or $2^{\pm 500}$, 92 to 93% at gaps of
$2^{-60}$ and beyond); since the cascade it takes it only for a cancellation of more than 48 bits (32% of
the class of cancellations of 30 to 210 bits, 2.1% of the partial ones), the overflow threshold
(0.01%), and, for the difference, 2.8% of the results of earlier operations (cancellations again); the
sum with a number 86% of its cancellation class (its $t$ is $-x$'s first limb) and 3.7% of the partial
one. ("The sum of far magnitudes", below.)

The excess of a bound over the exact one (units of $u^4 = 2^{-212}$ relative; 2 million cases per class on
the Zen 2 for every program, and on the M3 for the form of the target at `-O2`, fewer for the others),
away from underflow and overflow, on the final code: the accurate sum and the difference at most 2 where
the form `tested` kept its fast path, and up to 12 on sums of far magnitudes (99th percentile up to 7.9;
"The sum of far magnitudes", below); the sum with a number up to 12 (99th percentile up to 7.2); the
sloppy sum up to 21 at the 99th percentile away from cancellations, and $2.8\cdot 10^{13}$ (largest
$3.8\cdot 10^{15}$) under cancellation; the product median 3.7-4.8, 99th percentile 19-37, largest 148;
the square median 2.0-2.9, 99th percentile up to 33, largest 94; the product by a number 38. The sentences
that follow compare the round of 2026-11-28's first changes with the checks of 2026-11-27. Against the checks of 2026-11-27 with
the same cases (the programs that ran as many), no largest excess grew but that of the measured form
`sel2` (76.5 to 79.2 in one class at `-O3`); the 99th percentiles of the square and of the type's product
grew by at most 0.2 (the cases that took the exact path before now take the fast one), those of `sel2` by
at most 1.8. Below about $2^{-860}$ (the classes of tiny values and of $2^{\pm 500}$) a product's result
has fewer than 212 bits of the format below it, and the excess is that of the best upper quadruple, which
the cold path gives.

## The sum of far magnitudes (2026-11-28)

On 2026-11-28 the owner chose the form `cascade` measured here as the type's sum, to go into the
experimental headers before they are merged
([the decisions log](https://github.com/danielepanozzo/kairn/blob/main/docs/developer/design/phase0/decisions.md#decisions-log));
the rest of this section (the cause, the forms measured, what was kept) is the authors'. The forms kept
for the measurements are in `include/kairn/experimental/upward4_forms.hpp`: `tested`, the type's sum
until then; `cascade4`, `warm` and `inexact`, below. `tests/sum_study.cpp` makes the measurements that
are not the checks' or the benchmark's (built here as `x4-study-O2`, `x4-study-O3`, and `x4-studyc` with
the cold paths counted; `x4-study MODE`, the modes `gaps`, `time`, `cold`, `kernels`, `arrays`, `width`).

**The cause.** Measured with the form `tested` (mode `gaps`: its tests lane by lane on pairs whose heads
are $2^{-d}$ apart, every kind of operand): the only test that failed was the heads' exactness
(`two_sum_x`); the cancellation test and the invariant never did. It failed in the lane whose smaller
head is positive: lane 0 when the smaller operand's upper bound is positive, lane 1 when its lower
bound is negative; for a point always exactly one lane, for an interval that contains zero both. Share
of the sums that took the cold path, by the gap $d$ between the heads' exponents (significands random,
both signs; 200 000 pairs per entry on the Zen 2 with GCC 13, 20 000 on the M3 with Apple clang, the
same within sampling; the gaps 0, 10, 20, 30, 40, 45, 48, 50 to 56, 58, 60, 70, 80, 100, 104 to 107,
110, 120, 150, 159, 160, 200, 212, 250, 300, 500 and 1000 measured):

| $d$ | 0 to 53 | 54 | 55 | 56 | 58 | 60 | 70 | 80 | 100 and more |
|---|---|---|---|---|---|---|---|---|---|
| points of one or four limbs, narrow intervals, wide ones of one sign | 0 | 25-72% | 62-86% | 81-93% | 95-98% | 98.8-99.6% | 100% | 100% | 100% |
| wide intervals, $x > 0 > y$ (a lane adds bounds closer than the heads) | 0 | 0 | 1.8% | 4.0% | 8.7% | 14% | 39% | 64% | 99.98% (100% from 104) |
| the smaller operand containing zero (both lanes) | 0 (42-63% at 53) | 90% | 97.5% | 99.4% | 99.97% | 100% | 100% | 100% | 100% |

The type's sum, on the same pairs: no cold path. The same test was in the sum with a number, the
difference and the functions on arrays (where a pack with one such element went through the operators,
two or four elements at a time). The benchmark's kernels met it only on wider ranges than their own
(mode `kernels`; the shares of the form `tested`'s sums, ns per evaluation of the form `tested` against
the type's, M3 Apple clang | M3 GCC 16 | Zen 2 GCC 13 | Zen 2 Clang 18, `-O2`):

| kernel | its sums on the cold path | `tested` | the type |
|---|---|---|---|
| determinant of points, coordinates $2^{\pm 8}$ (the benchmark's range) | 0 | 339, 358, 710, 671 | 339, 365, 725, 675 |
| the same, $2^{\pm 30}$ | 1.0-2.3% | 355, 368, 854, 714 | 339, 359, 724, 676 |
| the same, $2^{\pm 60}$ | 25-29% | 762, 873, 2157, 1767 | 342, 361, 725, 682 |
| Horner T8 on narrow intervals around $x$ in $[-1, 1]$ (the benchmark's) | 0 | 321, 330, 495, 466 | 324, 335, 501, 472 |
| the same, $x$ of magnitude $2^{-40}$ to $2^{-30}$ | 48-49% | 860, 935, 1975, 1922 | 324, 336, 503, 474 |
| the same, $x$ of magnitude $2^{-100}$ to $2^{-80}$ | 50% | 904, 992, 2105, 2035 | 325, 336, 504, 474 |
| Taylor polynomial of exp, degree 16, $x$ in $[-1, 1]$ | 0 | 659, 678, 986, 931 | 664, 689, 997, 947 |
| the same, $x$ of magnitude $2^{-60}$ to $2^{-50}$ | 79% | 2329, 2663, 5832, 5605 | 665, 693, 1001, 948 |
| the same, $x$ of magnitude $2^{-100}$ to $2^{-80}$ | 100% | 2823, 3153, 7232, 6887 | 664, 689, 995, 945 |

**What the exact cold path costs** (mode `cold`, points of four limbs, random signs, gaps of 0 to 1000
bits, `-O2` and `-O3`): a sum 165-209, 198-285, 436-564 and 422-492 ns (M3 Apple clang | M3 GCC 16 |
Zen 2 GCC 13 | Zen 2 Clang 18), both lanes recomputed even where one failed, each about half: building
the accumulator (the terms, the range, the additions with carries) 24-41, 30-59, 97-148 and 70-122 ns,
taking out the four limbs 40-70, 46-78, 89-149 and 89-125 ns; 6 to 7 words of 64 bits for gaps up to 100
bits, 9 at 300, 17 at 1000. One product network's exact path, on the same points up to a gap of 600 bits, 245-258, 372-401,
896-924 and 607-629 ns. The time is in loops whose lengths and carries depend on the data.

**The forms measured.**

- **`cascade`**, now the type's: the heads' error written exactly as three numbers ("The sum", above).
- **`tested`**: the type's sum until 2026-11-28, kept as a form.
- **`cascade4`**: the cascade one step deeper ($c_4$), and $c_3$ and level 2's new error kept exactly in
  level 3 (two more two-sums): as tight as `tested` everywhere.
- **`warm`**: `tested` on the fast path; where only its test of the heads' exactness failed, `cascade4`'s
  network as a second path (not inlined), the exact cold path where that fails too.
- **`inexact`** (a reference for the tightness only): `tested` without its test, the heads' error rounded
  up as the two-limb type's sum does; an upper bound, which loses up to $2^{-105}$ of the result.
- Measured in the first round of that day and removed, their code no longer in the tree: `cascade` with
  only $c_3$ (`cascadeb`) or with both level-3 terms (`cascade3`) kept exactly, whose largest excess lay
  between `cascade`'s and `cascade4`'s, and nearer `cascade`'s for `cascadeb`; `warm` with its second path
  written in the operator (`warmi`), no faster than `warm` on the whole; and a cold path that recomputes
  only the lane that failed (`lanes`), still several times the fast path.

**The checks** of the forms and of the type's sum on the final code: 2 million cases per class, 21
classes, every variant of this project at `-O2` and `-O3` (on the Zen 2 the four with GCC 13 and Clang 18,
on the M3 the three with Apple clang 21 and GCC 16); every result contains the exact range and satisfies the
invariant; the functions on arrays give the operators' results bit for bit; wherever `tested` kept its
fast path (23.6 million sums per run) the type's sum gave its bits; the cascade's steps, on 8 million pairs per
run, each exact, the rest below a unit of the last term, and an upper bound in the wrong order, where
$r$ is not exact in 93% of the pairs. The largest excess ($u^4$, every class and run): the type's sum and
difference 2 where `tested` kept its fast path (the classes of gaps of $2^{-20}$ and $2^{-40}$, the
benchmark's), up to 8 on gaps of $2^{-50}$ to $2^{-100}$ and 12 on gaps of $2^{-300}$ and in the classes of
wide ranges, 99th percentile up to 7.9; `tested`, `cascade4` and `warm` 2, 99th percentile up to 1.9; the
sum with a number up to 12 (99th percentile 7.7); `inexact` above $10^{30}$. Rounding level 3's terms into
the last level costs that much in a sum of far magnitudes because its head steps up and back down
through levels whose terms are then larger than the result's.

**Times.** The benchmark (the runs of the tables of "What was measured", above: three runs per level
at `-O2` and `-O3`), each form over the type's sum within a run (M3 Apple clang | M3 GCC 16 | Zen 2 GCC 13
| Zen 2 Clang 18):

| | `tested` (the sum until 2026-11-28) | `cascade4` | `warm` |
|---|---|---|---|
| benchmark: sum, loop | 1.01-1.08, 0.98-1.04, 0.95-0.97, 0.93-0.94 | 1.10, 1.06-1.12, 1.08-1.10, 1.06 | 1.01-1.08, 0.98-1.00, 0.96-0.97, 0.95-0.97 |
| benchmark: sum, chain | 0.97-0.98, 0.97, 0.97-0.98, 0.99-1.00 | 1.09, 1.10, 1.09-1.11, 1.07-1.09 | 0.97-0.98, 0.97, 0.97-1.00, 1.06-1.07 |
| benchmark: difference, loop | 1.00-1.06, 0.97-1.01, 0.97-0.99, 0.92-0.94 | 1.09-1.15, 1.07-1.15, 1.09-1.10, 1.03-1.05 | 1.00-1.07, 0.97-1.03, 0.97-0.99, 0.94-0.98 |
| benchmark: determinant | 0.99, 0.96-0.97, 0.98-0.99, 0.98-1.21 (one run of six above 0.99) | 1.06-1.07, 1.04-1.05, 1.05-1.07, 1.04 | 0.99, 0.94-0.99, 0.98-0.99, 1.00 |
| benchmark: Horner (on intervals and on points) | 0.99, 0.98-0.99, 0.98-0.99, 0.98 | 1.05, 1.04-1.06, 1.03, 1.03 | 0.99, 0.97-0.99, 0.97-0.98, 1.01 |

So on the benchmark's operands, where `tested` never took its cold path, the type's sum takes from 8%
less to 8% more of the earlier sum's time in loops (0.93 to 1.02 of it on the M3, 1.03 to 1.08 on the Zen
2), 0 to 3% more in chains, and 1 to 4% more in the determinant and Horner. On operands whose magnitudes
are far apart (mode `time`, loops of independent sums at gaps of $2^{-60}$ to $2^{-300}$ and over
$2^{\pm 300}$, ns per sum, `-O2` and `-O3`):

| ns | the type | `tested` | `cascade4` | `warm` |
|---|---|---|---|---|
| M3, Apple clang 21 | 11.4-11.5 | 136-186 | 12.6-12.7 | 20.8-23.4 |
| M3, GCC 16 | 11.3 | 164-249 | 12.4-12.7 | 20.7-24.1 |
| Zen 2, GCC 13 | 28.1-28.3 | 402-538 | 30.7-31.2 | 67.2-78.1 |
| Zen 2, Clang 18 | 28.2-28.4 | 392-492 | 29.6 | 61.5-70.7 |

and in chains that add terms $2^{-60}$ to $2^{-300}$ of an interval near 1 to it, the type's sum takes
22.4, 22.2-22.6, 28.6 and 27.0 ns per sum, as on near terms, against 167-182, 197-236, 439-492 and
427-468 for `tested`. `warm`'s second path costs the call, a misprediction and both networks; on the
benchmark's operands its fast path executes `tested`'s instructions, yet Clang 18 made its chain 7%
slower: the second path changes the code around the first. On the Zen 2, programs with the same instructions at
other addresses are known to differ by several percent (the [log](https://github.com/danielepanozzo/kairn/blob/main/docs/developer/design/phase0/decisions.md#decisions-log),
2026-11-27), which the ratios of `tested` there include.

**`width` and `radius`** (mode `width`): on an interval narrower than $2^{-48}$ of its bounds the two
bounds cancel, and the sum $U + N$ takes the exact cold path by the cancellation test, as before:
148-171, 190-218, 381-461 and 372-421 ns against 11.7, 11.5, 28.3 and 27.3-27.4 on a wider interval (M3
Apple clang | M3 GCC 16 | Zen 2 GCC 13 | Zen 2 Clang 18). The cascade does not change that; a lighter test for a result of one limb would.

**What it changed.** For the type's invariant, nothing: every result is still tested by `normal()`,
and the cold path is the same. For the informal argument: the heads' two-sum is no longer tested for
exactness; its error is kept by a chain whose upper bound needs no lemma and whose exactness (only the
tightness needs it) rests on the lemma the header already relied on; the tightness argument gains the
cascade's rest ($< 2^{-211}$ of the result) and the roundings of level 3's terms. For a proof, the
cascade's upper bound is a short chain of monotone roundings, simpler than an exactness test whose
failure branch leads to the integer accumulator; its tightness, like the rest of the network's, would
need the lemma.

## What is argued, and what is only tested

Every rounding step has its reason in a comment of the header; none is proved. Relied on and not
reproved: that Fast2Sum's first two operations are exact in a directed mode when the first operand is
the larger in magnitude, and that the error of a sum rounded up or down is a number of the format when
the exponents differ by at most $p - 1$ (Boldo, Graillat and Muller, "On the robustness of the 2Sum and
Fast2Sum algorithms", ACM TOMS 44(1), 2017: its bibliographic data checked, its text not read here; the
statements read as Yang et al., "On the robustness of double-word addition algorithms",
arXiv:2404.05948, quote them, its Lemma 3.7 and section 2); every result is an upper bound without it,
the sum's cascade included (its chain of roundings up, "The sum"), and only the product's exactness
tests, the exactness of the cascade's steps and the tightness depend on it. The cascade is a direct use
of that lemma; nothing here says it is new. Argued and tested: that the invariant holds on every result
(it is tested at the end of each fast path, and the cold path's limbs are by construction the best
upper quadruple); that the sign patterns of the case table keep level 1 of a product non-positive; that
each step of the cascade is exact (in exact arithmetic, on 8 million pairs per run of the checks). Tested
only: that the fixed sequences are tight (the excess measured below), how often they leave the fast
path, and that the error of a two-sum rounded up whose smaller operand is not positive is a number of the
format (assumed by the tests that are not made). The accumulator of the cold path is exact integer arithmetic; it is checked against exact
arithmetic, and so is every result.

## The checks

`tests/check.cpp` (`x4-check-VARIANT-LEVEL`, built by `CMakeLists.txt` here): 21 classes of operands
(2 million cases per class at `-O2` by default: the benchmark's, points, narrow and wide intervals,
around zero, zeros, any kind over $2^{\pm 500}$, tiny values whose later limbs underflow, huge values
near overflow, cancellation of 30 to 210 bits, limbs with gaps, magnitudes up to $2^{300}$ apart,
results of earlier operations; and since 2026-11-28 the heads $2^{-20}$, $2^{-40}$, $2^{-50}$ to $2^{-56}$,
$2^{-60}$, $2^{-100}$ and $2^{-300}$ apart, $2^{-0}$ to $2^{-1000}$ apart with $x > 0 > y$, and a partial
cancellation of 1 to 48 bits), each operation (both sums, the difference, the forms `tested`, `cascade4`,
`warm` and `inexact` of the sum, the four products, the square in both forms, the type's and
`sqr_sel`, the operations with a number, the negation, the conversions, the members, the functions on
arrays); every result must contain the exact range (exact
integer arithmetic, `../upward2/tests/exact.hpp`, extended for these checks) and satisfy the invariant;
each element of a function on arrays must be the type's operator's result bit for bit; the excess of
each bound over the exact one is printed relative, in units of $u^4 = 2^{-212}$, with the share of each
operation's results that took a cold path; the exact cold path is compared with the best quadruple of
exact arithmetic; wherever the form `tested` kept its fast path, the type's sum must give its bits;
the steps of the sum's cascade are checked in exact arithmetic on $4n$ pairs (every gap of exponents
from 0 to 1100, short, subnormal and zero significands): each step exact, the rest below a unit of the
last term, and an upper bound with the operands in the wrong order, where $r$ is not exact. Then every
pair of the special values, through the operators and through the functions on arrays.

Kairn's own tests run this program (`tests/experimental/`, label `experimental`):
`experimental.upward4.check` in the quick tier, on 20 000 cases per class with the build's flags, and
`full.experimental.upward4.VARIANT.LEVEL` in the full tier, on 100 000 per class in each variant of
this project (the form of the target, the form of plain numbers forced, a checked build, and on x86-64
FMA without AVX2) at `-O2` and `-O3`. This project builds the same programs for longer runs:

```sh
cmake -S experiments/upward4 -B build-x4 -DCMAKE_BUILD_TYPE=Release [-DCMAKE_CXX_COMPILER=g++]
cmake --build build-x4
build-x4/x4-check-native-O2 2000000      # [cases per class] [seed] [threads]
```

## The benchmark

The units `bench/x4_*.cpp`, added to `kairn-bench-up-LEVEL` by `-DKAIRN_BENCH_UPWARD4=ON` (default off;
needs `-DKAIRN_BENCH_UPWARD2=ON`): the type (backend `x4`, with its forms), the one-limb round-up
interval (`x4u`), `Interval` and `Ball` of one and two limbs (`x4d`) and plain `double` (`x4f`), all on
the two-limb experiment's operands converted outside the timed functions; the two-limb round-up type is
the backend `x2` on the same operands. Among the type's functions, the square on operands of random
signs, the type's form and `sqr_sel` (`x4/tp/sqrrand/native`, `x4/tp/sqrrand/sel`); the forms of the
sum `tested`, `cascade4` and `warm` as variants of the sums, differences, determinant and Horner
(`x4/tp/add/tested`, ...); and the functions on arrays (backend `x4a`: `x4a/tp/OP/native`, the function,
and `x4a/tp/OP/loop`, the loop of the type's operators over the same eight arrays inside one scope). Every function is checked before it is
timed: bit for bit against the same kernels on operands read through volatile objects, and in exact
arithmetic.

```sh
cmake -S . -B build-bench -DCMAKE_BUILD_TYPE=Release -DKAIRN_BUILD_TESTS=OFF -DKAIRN_BUILD_BENCHMARKS=ON \
      -DKAIRN_BENCH_UPWARD2=ON -DKAIRN_BENCH_UPWARD4=ON
cmake --build build-bench --target kairn-bench-up-O2 kairn-bench-up-O3
build-bench/bench/kairn-bench-up-O2 --check-only --filter x4
```
