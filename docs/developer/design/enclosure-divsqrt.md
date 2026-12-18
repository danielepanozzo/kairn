# Division and square root of an interval: design (stage S3)

This page is the design of the division, the reciprocal, the reverse product (`mul_rev_to_pair`)
and the square root of the enclosures, stage S3 of
[the plan](operation-list-plan.md#stages): the semantics, the kernels, their claims and proofs,
how the oracle judges them, the C++ interface, and the choices made. Notation is that of
[Numbers](phase0/numbers.md): $p$ the precision, $u = 2^{-p}$, $\eta = 2^{q_{\min}}$ the smallest
positive subnormal number, $\Omega$ the greatest finite number, $2^{e_{\max}}$ the overflow
threshold, RN, RD and RU the roundings to nearest even, down and up. $T = 2^{2p}\eta = \eta/u^2$:
$2^{-968}$ for `double`, $2^{-101}$ for `float`.

**State (version 0.15.0).** Built, proved and tested for `Interval<T, 1>` and `Interval<T, 2>`,
for `Ball<T, 1>` and `Ball<T, 2>` through their intervals, and for the round-up intervals of one
and two limbs through the default ones: the kernels `interval_div_1`, `interval_sqrt_1`
(version 0.14.0), `interval_div_2` and `interval_sqrt_2` (0.15.0), their theorems
(`proofs/theories/IeeeIntervalDiv1.v`, `IeeeIntervalSqrt1.v`, `IeeeIntervalDiv2.v`,
`IeeeIntervalSqrt2.v`), one theorem for each composition of a ball or a round-up interval
(`proofs/theories/IeeeComposed.v`), the oracle's vocabulary for them, and the public operations
below. **Not built**: the operations of the plan that come after them in S3 (`pown`, `hypot`,
`rsqrt`, `cbrt`, `fma`), and the division and the root of the round-up intervals of four or more
limbs, which still stop the compilation with a message. [What is left](#what-is-left) says what
each needs.

## Sources

* **IEEE 1788**: IEEE Std 1788-2015 and IEEE Std 1788.1-2017, interval arithmetic: the semantics
  below (the range of a function over the part of the operands where it is defined, the cases of
  division, `recip`, `sqrt`, `mulRevToPair`), restated in our own words; nothing of the standards'
  text is reproduced.
* **Mar90**: P. W. Markstein, "Computation of elementary functions on the IBM RISC System/6000
  processor", IBM Journal of Research and Development 34(1), 1990: a quotient or a root rounded to
  nearest is corrected with the remainder computed by one fused multiply-add. The kernels here use
  only the sign of that remainder, rounded, to choose between a number and its neighbour.
* **BD03**: S. Boldo, M. Daumas, "Representable correction terms for possibly underflowing
  floating point operations", ARITH 16, 2003: when the remainder of a division is exact. Not used
  by the proofs, which need less (below), but the reason why the exactness test needs a threshold.

* **JMP17** and **LLMPR23**: the two-limb quotient (DWDivDW2, Theorem 7.1) and square root
  (SQRTDWtoDW, Theorem 3.6) of stage S2 and their error bounds, as [divsqrt.md](divsqrt.md) cites
  them. The kernels of two limbs use those bounds through the theorems of stage S2 (`Div22.v`,
  `Sqrt2.v`, written for this work), nothing more of the papers.

The proofs are new to this work (MIT, as the rest of `proofs/`), with Flocq 4.2.2 (LGPL-3.0, used
as a library, as everywhere in `proofs/`). No code or proof was taken from elsewhere.

## Semantics

An interval is a set of real numbers ([Enclosures](../../concepts/enclosures.md)). For a function $f$
of one or two real numbers, the result for operands $X$ (and $Y$) is an interval that contains the
**range of $f$ over the operands' members where $f$ is defined**: for division
$\{x / y : x \in X, y \in Y, y \ne 0\}$, for the square root $\{\sqrt{x} : x \in X, x \ge 0\}$.
A zero of the divisor and the negative members of the radicand are left out, not reported. So:

| Operands | Range of $x / y$ |
|---|---|
| $X$ or $Y$ empty, or $Y = [0, 0]$ | empty |
| $X = [0, 0]$, $Y \ne [0, 0]$ | $[0, 0]$ |
| $0 \notin Y$ | the least and the greatest quotient of a bound of $X$ by a bound of $Y$, chosen by the signs, with $x / \pm\infty = 0$ |
| $0$ at one end of $Y$ only, $X$ on one side of $0$ | a half-line: e.g. $[1, 2] / [0, 4] = [1/4, +\infty]$ |
| $0$ strictly inside $Y$ and $X \ne [0, 0]$, or $X$ with members of both signs and $0 \in Y$ | the whole line |

The square root of $X = [a, b]$ is empty when $X$ is or $b < 0$, and otherwise
$[\sqrt{\max(a, 0)}, \sqrt{b}]$, with $\sqrt{+\infty} = +\infty$. `recip(Y)` is $[1, 1] / Y$.
`mul_rev_to_pair(B, C)` is the set $\{x : x b = c \text{ for some } b \in B, c \in C\}$ as two
intervals, the second empty when the set is one interval: the whole line when $0 \in B$ and
$0 \in C$; otherwise $C / B$ when $0$ is not strictly inside $B$, and $C / [b_l, 0]$ and
$C / [0, b_u]$, the lower one first, when it is.

What Kairn's intervals do differently from the standard (milestone2.md, "IEEE 1788") stays as it
is: no decorations, and the interval of a NaN or of an infinite number is the whole line; so
`X / a` for a NaN or infinite `a` is `X / Interval(a)`, a quotient by the whole line.

## The kernels

`interval_div_1` and `interval_sqrt_1` (gen/kernels/), without a branch: every case is computed
and the result selected.

**A directed quotient.** For a numerator $n$ and a divisor $d$, finite, $q = \mathrm{RN}(n/d)$ and
$r = \mathrm{RN}(q d - n)$ by one `fms`. The lower bound is $q$ stepped down to the number before
it when $r$ says that $q$ may be above $n/d$: $r$ of the sign of $d$ (so $q d - n$ has that sign,
rounding being monotone), or $r = 0$ with $n \ne 0$ and $|n| < T$. The upper bound likewise, up.

Why the threshold: $r = 0$ says $q d = n$ when $q d - n$ is a multiple of $\eta$ (it then rounds
to 0 only when it is 0). It is one when the exponents of $q$ and $d$ add up to at least
$q_{\min}$, which holds when $|n| \ge T$: otherwise $|q d| < T/2$ (the product of two numbers
whose exponents add up to less than $q_{\min}$, each with $p$ bits), so $|q d - n| > T/2 \ge \eta$
and $r \ne 0$ (exact_remainder in `IeeeIntervalDiv1.v`). Below $T$ a zero remainder proves nothing
(the product $q d$ may lose bits below $\eta$), and the bound steps: one number of `T` wider than
the tightest, for dividends below $2^{-968}$ in `double`. Above $T$ the bound is the directed
rounding exactly.

The numerators and divisors are chosen by the signs as the table above says (the lower bound of a
positive $Y$ takes $x_l$ and $y_u$ when $x_l \ge 0$, and so on), each case selected after its test;
an infinite operand gives the quotient of IEEE 754, whose remainder is a NaN and fails every test,
so the quotient is kept: $x / \infty = 0$, $\infty / y = \infty$. A quotient beyond $\Omega$ gives
$\Omega$ on the inner side and the infinity on the outer one.

**A directed root.** $s = \mathrm{RN}(\sqrt{a})$, $r = \mathrm{RN}(s s - a)$, stepped outward by
the sign of $r$ or by $r = 0$ with $0 < a < T$, the same argument with $q = d = s$. The lower
radicand is $\max(x_l, 0)$ ($+0$ when $x_l \le 0$, whose root is exact), the upper one $x_u$.
The remainder does not overflow: $|s s - a| \le 1$ for $a \le 1$, and $\le a$ for $a > 1$, where
$\sqrt{a}$ is normal and $s$ within a relative $u$ of it.

**What they cost** ([Benchmarks, division and square root of an
interval](../results/bench-enclosure-divsqrt.md)): the quotient of `Interval<double, 1>` 0.9
times its product on the Mac, 1.5 times with GCC 13 and 0.5 times with Clang 18 on the Linux
machine; the root 0.4 to 0.7 times. In `float` the operator's quotient 0.7 to 1.1 times the
product, but 3.0 times with GCC 13, where the quotient costs as much as in `double` and the product
half of it.

## Claims

In the vocabulary of `gen/kernels/` (gen/README.md), each kernel has one `encloses_interval` entry:

```
ensures: encloses_interval zl zu x/y x=xl,xu y=yl,yu tight=rounded;steps=1;when=dividend_large bounded_when=abs_le(x/y,omega) bounded_exactly
ensures: encloses_interval zl zu sqrt(x) x=xl,xu tight=rounded;steps=1;when=radicand_large bounded_when=abs_le(sqrt(x),omega) bounded_exactly
```

The sets `X/Y` (two names) and `sqrt(X)` (one) are new; their exact range is over the domain of
the function, and may be empty when the operands are not. The conditions `dividend_large` (each
finite bound of $X$ is zero or at least $T$ in magnitude) and `radicand_large` (each finite bound of
$X$ at most 0 or at least $T$) say when the bounds are the directed roundings exactly. The
division also requires `format wide`, $2p < e_{\max}$ (`float` and `double` are): a bound stepped
below $T$ is then a quotient below $2^{2p} \le 2^{e_{\max}-1}$, which the step cannot carry past
$\Omega$; in a format that is not wide it could, and I5 fails there (an exhaustive run of a toy
format that is not wide finds it).

## The theorems

The generated statements are `interval_div_1_spec` and `interval_sqrt_1_spec`
(`proofs/gen/IeeeStatements.v`); the theorems `interval_div_1_correct` and
`interval_sqrt_1_correct` prove them in the IEEE model (Flocq's binary_float, every value), for
canonical operands:

- **I1** the result is canonical; **I2** it is empty exactly when the exact range is;
  **I3** it contains every member of the exact range, unbounded operands included;
- **I4** when the range is not empty, with $\ell$ and $h$ its bounds as extended real numbers, the
  lower bound is $\mathrm{RD}(\ell)$ (with overflow) or the number before it, the upper bound
  $\mathrm{RU}(h)$ or the number after it, and exactly the two roundings under `dividend_large`
  (`radicand_large`);
- **I5** for bounded operands the result is bounded exactly when the range is not empty and within
  $\Omega$.

Hypotheses: the division from precision 2, in a wide format ($2p < e_{\max}$); the square root
from precision 2, in every format of Flocq (which assumes $p < e_{\max}$). No limit on the
precision from above, and none that excludes `float` or `double`. The proof of the division
(`IeeeIntervalDiv1.v`) has two parts: one bound (div_low_spec, div_high_spec: the output is the
directed rounding of $n/d$ or, for a dividend below $T$, its neighbour), and the bounds of the
exact range for each case of the signs (range_lower_A, range_lower_B, range_lower_B0 for a divisor
at least 0, the others by $x/y = (-x)/(-y) = -((-x)/y)$); result_of_range turns "the result is
empty when the range is, and otherwise its bounds are the directed roundings of the range's bounds
or one step beyond, the step only below $T$" into I1 to I5. The root (`IeeeIntervalSqrt1.v`)
reuses result_of_range and exact_remainder. `Print Assumptions` of both lists the four allowed
axioms only (the audit, `make -C proofs`).

## Two limbs: the quotient and the root widened by their proved bounds

The owner's decision of 2026-12-17, "Widen by the proved bound": each bound of `Interval<T, 2>`
is the two-limb quotient or root to nearest of stage S2 (`div_2_2`, `sqrt_2`;
[divsqrt.md](divsqrt.md)), moved outward by a number at least its proved error, and the proof
composes the two. No exact remainder test of two limbs.

**The kernels** `interval_div_2` and `interval_sqrt_2` (gen/kernels/), without a branch, decide
the cases of [the semantics](#semantics) on the leading limbs (a canonical two-limb value has the
sign of its leading limb, and is zero or infinite exactly when that limb is). For a finite bound,
$w = $ `div_2_2(n, d)`, whose error is at most
$B = (15 + 56u)u^2|n/d| + \eta + 2\eta/|d_0|$ (JMP17, Theorem 7.1, with the underflow terms of
`Div22.v`), or $w = $ `sqrt_2(a)`, at most $B = \tfrac{25}{8}u^2\sqrt{a} + \eta/2 +
\tfrac12\eta/\sqrt{a_0}$ (LLMPR23, Theorem 3.6, with those of `Sqrt2.v`). A radius $e \ge B$
is computed by rounding to nearest on nonnegative numbers, from $|w_0|$ and from $|d_0|$ (the root:
from $s = \mathrm{RN}(\sqrt{a_0})$, at most $2\sqrt{a_0}$):
$q = \mathrm{RN}(N/m)\cdot 4u$ with $m = \min(|d_0|, 4u)$ (the root: $\mathrm{RN}(N/m)\cdot 2u$ with
$m = \min(s, 2u)$), $t = \mathrm{RN}(|w_0| C + q)$, $e = \mathrm{RN}(t G + N)$, where
$N = \eta/(2u)$ is the smallest normal number, $C = (1 + u)c\,u^2$ and
$G = 1/((1 - u)^3(1 - c\,u^2))$ rounded up, $c = 15 + 56u$ (the root: $c = 25/8$). The lower
bound is $w$ moved down by $e$, the upper one $w$ moved up, each renormalized exactly as
`mul_dir_2_2` moves its product; a moved value that is not finite is the infinity on its side; the
lower bound of a root moved below 0 is 0. A zero dividend or radicand gives 0, an infinite operand
the quotient of IEEE 754 of the leading limbs (as `div_2_2_full` does), or $+\infty$.

**No subnormal number in the radius** (a choice of the work, below). The rule of the listings
(milestone2.md) admits no subnormal constant or operation in `binary64` and `binary32`; the term
$2\eta/|d_0|$ is $N \cdot 4u/|d_0|$, so $N/m$ is normal and finite for every $m$ between $\eta$ and
$4u$ and its product by $4u$ exact; for $|d_0| \ge 4u$ it is at most $N$ and $q$ is $N$. The cost
is the absolute term of the claim: about $4N$, where a radius that added $\eta$-sized terms would
have had about $14\eta$.

**Claims**, in the vocabulary of `gen/kernels/`:

```
ensures: encloses_interval zl zu x/y x=xl,xu y=yl,yu tight=outward;rel=R;abs=A;when=dividend_large bounded_when=abs_le(x/y,-1);abs_le(x,-1)
ensures: encloses_interval zl zu sqrt(x) x=xl,xu tight=outward;rel=R;abs=A;when=radicand_large bounded_when=abs_le(sqrt(x),omega) bounded_exactly
```

with $R$ and $A$ the expressions of the kernels' files: $R = 36.000\,u^2$ for the quotient
($36.00003\,u^2$ in `float`) and $10.25\,u^2$ for the root, $A = 4.000\,N$ (`double`: $8.9 \cdot
10^{-308}$, $2^{54}\eta$; `float`: $4.7 \cdot 10^{-38}$). `tight=outward` says: each bound on
its side of the bound $v$ of the exact range, and, under `dividend_large` (`radicand_large`) and
when the result is bounded, within $R|v| + A$ of it. The quotient is bounded when the range and
$X$ are within $2^{e_{\max}-1}$ (where `div_2_2` is proved finite); the root exactly when the
range is not empty and $X$ bounded above.

**How much wider than the tightest.** The tightest two-limb enclosure of a bound $v$ is within
about $2u^2|v| + \eta$ of it (the spacing of two-limb numbers). The proved distance is
$36u^2|v| + 4N$ for the quotient, up to 18 times as far in relative terms, and
$10.25u^2|v| + 4N$ for the root, about 5 times. The absolute term outweighs the relative one only
for $|v|$ below $4N/(36u^2)$, about $2^{-919}$ in `double` and $2^{-81}$ in `float` (the root:
$2^{-917}$, $2^{-79}$). Below `dividend_large` ($|n| < T$) the term $2\eta/|d_0|$ of $B$ is not
relative to the quotient and the theorem claims containment only, as for one limb.

**The theorems** `interval_div_2_correct` and `interval_sqrt_2_correct` (`IeeeIntervalDiv2.v`,
`IeeeIntervalSqrt2.v`) prove the generated statements I1 to I5 in the IEEE model from precision 7
(the real-number lemmas use $u \le 1/128$; `float` and `double` have 24 and 53: a minimum
precision of at most 24, acceptable for the two formats Kairn ships). The core is one lemma per
kernel (`bound_core`): $e \ge B$, from the error theorems of `div_2_2` and `sqrt_2` in the IEEE
model, the three roundings of the radius, and the passage from $|w_0|$ to $|n/d|$. Containment
then follows from the exact moves; the case analysis of the signs is that of one limb.
`Print Assumptions` lists the four allowed axioms.

## The compositions

Each is one theorem of `proofs/theories/IeeeComposed.v`, for canonical operands, from precision 2
with one limb (and $2p < e_{\max}$ for the quotient) and from precision 7 with two.

- **`Ball<T, K>`, K = 1, 2**: `X / Y`, `X /= Y` and `sqrt(X)` are the ball of the quotient or the
  root of the operands' intervals (`ball_to_interval_K`, `interval_div_K` or `interval_sqrt_K`,
  `interval_to_ball_K`); C++ returns the empty ball at once when an operand is empty, which the
  composition gives too. `ball_div_1_contains`, `ball_div_2_contains`, `ball_sqrt_1_contains`,
  `ball_sqrt_2_contains`: the result is a canonical ball, empty when an operand is, and contains
  $x/y$ for every member $x$ of $X$ and $y \ne 0$ of $Y$ ($\sqrt{x}$ for every $x \ge 0$ of $X$).
  `recip(Y)` is `Ball(1) / Y`.
- **The round-up intervals of one and two limbs**: the owner's decision of 2026-12-17,
  "Straightforward, then measure": no kernel of their own. `X / Y` (and `X / t`, `t / X`, `/=`,
  `recip`) and `sqrt(X)` convert each operand to the default interval (`upward_to_interval_K`),
  compute the default type's quotient or root rounded to nearest inside a scope that sets the
  register's mode to nearest, and convert the result back (`upward_from_interval_K`). With one
  limb both conversions are exact, so the bounds are those of `Interval<T, 1>`, the sign of a
  zero bound aside (tests/api/upward/differential.cpp checks the same set); with two, `upward_to_interval_2` rounds to
  nearest inside the scope and `upward_from_interval_2` upward after it, in the caller's upward
  scope, and moves each bound out by at most $4u^2$ of it (its claim). `upward_div_1_contains`,
  `upward_div_2_contains`, `upward_sqrt_1_contains`, `upward_sqrt_2_contains`: the result is
  canonical, empty exactly when the exact range is, and contains it. Each operation writes the
  control register twice (the scope's entry and exit); on MSVC the gap of the round-up type
  ([upward.md](../../concepts/upward.md#msvc)) applies to the scope as to every scope.


## What is still argued, not one theorem

- `mul_rev_to_pair(B, C)`: one or two divisions, each proved; that their union contains the set
  is an argument (a solution $x$ with $b \ne 0$ is $c / b$ with $b$ in $B$, and in one of
  $[b_l, 0]$, $[0, b_u]$ when 0 is inside $B$; with $b = 0$, $c = 0$ and every $x$ is one), tested
  case by case (tests/api/interval_div.cpp). The two parts are kept apart even when the outward
  roundings make them touch at 0 (a choice of the work).
- `recip(Y)` of an interval is `Interval(1) / Y`, and `X / a`, `a / Y` are quotients by and of
  `Interval(a)`: instances of the division's theorem with the constructor's operand (1 is at
  least $T$, so the bounds of `recip` of one limb are the directed roundings exactly). The same
  for the forms with a number of the round-up intervals (`X / t`, `t / X`), whose number becomes
  the default `Interval(t)` inside the scope, and for `recip(Y)` of a ball, `Ball(1) / Y`.
  Immediate, not written as theorems of their own.

## The oracle

`oracle/kairn_oracle/intervals.py` reads the sets `X/Y` and `sqrt(X)` and the conditions
`dividend_large` and `radicand_large`, and judges I1 to I5 with integers only. A bound of the
range is a rational number (a quotient) or the root of one: the oracle keeps it at the scale
$\eta/2$ with a sticky bit, $2\lfloor v/\eta\rfloor$ plus 1 when $v$ is not a multiple of $\eta$.
That number lies strictly between the same two multiples of $\eta$ as $v$ when $v$ is not one, and
is $v$ when it is; every number of the format, $\Omega$ and every limit of `bounded_when` is a
multiple of $\eta$, so every comparison, every directed rounding and every count of steps is the
same as with $v$ itself. The square root is an integer square root at that scale. An empty range of
nonempty operands is a class of its own (`operands not empty, range empty`), as is an unbounded
range of bounded operands (a divisor containing 0).

The generator of cases (gen6.py) has strata of its own for these sets: for `X/Y` divisors that
touch or contain 0 (`divzero`), dividends about $T$ (`aroundt`), exact quotients of bounds
(`exactq`), quotients about $\Omega$ (`threshold`); for `sqrt(X)` operands below or about 0
(`negative`), bounds about $T$, and squares of numbers of the format. The oracle's own tests
(selftest_s3i.py) compare its ranges with the images of sample points, and judge hand-written
lines, right and wrong.

## Tests

- The cross-checks of every compiled runner and of the interpreter (tests/CMakeLists.txt): the
  interpreter on every operand of `fp:2:-4:3` (492 804 pairs of intervals, a wide format of
  precision 2 of the shape of the IEEE model, in which $T = 1$ and $\Omega = 24$) and of `fp:5:-9:2`
  for the root (87 152 intervals), and on random cases of `fp:5:-13:6` (division) and `fp:8:-21:8`
  (root); the compiled runners on random cases of `double` and `float`; the emulated tier on
  `fp:8:-25:12` (division) and its usual format (root).
- Two limbs: an interval of two limbs is two pairs, beyond any enumeration at precision 7, the
  least of the proofs; the interpreter judges random cases of the oracle's strata in `fp:7:-19:8`
  (of the IEEE shape, $T = 2^{-5}$ and the overflow threshold $2^{15}$ inside the format), the
  compiled runners random cases of `double` and `float`, the emulated tier its usual formats.
- api.interval_div: every case of the [semantics](#semantics) written out, every public form, for
  one and two limbs (the bounds of two limbs on their side of the exact ones and within $40u^2$ of
  them in relative terms), and the balls of one and two limbs.
- api.oracle: the public forms through the oracle, as for every kernel, of one and two limbs.
- The round-up intervals: tests/api/upward/differential.cpp compares `/`, `/=`, the forms with a
  number, `recip` and `sqrt` of one limb with the default type's, the same set, on every pair of its
  intervals (274 268 comparisons with the default type in all); tests/api/upward2/check.cpp checks
  those of two limbs against the composition they are (the conversion of the default type's
  result) on its special values; the reject tests that a default operand is refused.
- The brute-force enumeration (tests/brute): the quotient on every operand of `fp:2:-4:3`,
  `fp:2:-5:4` and `fp:3:-7:4` (31 million pairs; precision 4 would be `fp:4:-10:5`, 1.4 billion),
  the root on four formats of precision 2 to 6; every one passed when the stage was written.

## Choices of the work

Each was made by the authors of this stage, not by the owner, and is in
[the decisions log](phase0/decisions.md#decisions-log) for review:

1. The step below $T$ (one number of `T` wider than the tightest for a dividend or radicand below
   $2^{-968}$ in `double`) rather than an exact test there: the tightness is claimed exactly above
   $T$, and the cost is one comparison.
2. A number as an operand of `/` (`X / a`, `a / Y`), which the other interval operations do not
   take: the plan asks for it; it is `Interval(a)`, so a NaN or an infinite `a` is the whole line.
3. `mul_rev_to_pair` returns `IntervalPair<T, K>` (`first`, `second`), the parts kept apart even
   when they touch at 0, and is built from two divisions in C++ rather than a kernel of its own.
4. (Version 0.14.0, now replaced.) The operations of two limbs were refused at compile time with
   a message, rather than computed through one limb.
5. The radius of two limbs without a subnormal number, so that its listing follows the rule of
   the listings: the absolute term of the claim is about $4N$ ($N$ the smallest normal number,
   $2^{54}\eta$ in `double`) instead of about $14\eta$. It matters only for bounds below about
   $2^{-919}$ in `double`. **Flagged**: a weaker absolute term than a radius computed with
   subnormal numbers would have.
6. The radius computed at run time from $|w_0|$ and $|d_0|$ (or $s$), not a fixed multiple of
   $|w_0|$, so that the term $2\eta/|d_0|$ of the error is covered for every divisor.
7. Minimum precision 7 for the two-limb kernels, that of the real-number lemmas ($u \le 1/128$);
   `float` and `double` are far above it.
8. The balls of two limbs through their intervals, as those of one limb; and `Interval<T, 2>` not
   through the ball: the ball's quotient is the interval's plus the conversions, and measured 2
   to 6.5 times the interval's ([the benchmarks](../results/bench-enclosure-divsqrt.md)).
9. The division and the root of the round-up intervals through the default type's kernels inside
   a scope that sets the register's mode to nearest (the owner chose "straightforward" and no
   dedicated kernel; the scope is the work's way of doing it), with the forms with a number
   (`X / t`, `t / X`) that the other operations of the round-up type also take.

## What is left

- `pown`, `hypot`, `rsqrt`, `cbrt`, `fma` of the enclosures (S3's second half), which need the
  number-level kernels of S2.
- The division and the root of the round-up intervals of four limbs and of the general $K$, which
  still stop the compilation with a message: the default type has no kernel of those limb counts
  to go through.
- A faster round-up division: each operation now writes the control register twice, which
  dominates its cost ([the benchmarks](../results/bench-enclosure-divsqrt.md)). A kernel of its own
  under the mode upward would need IR operations of a division and a root rounded upward; the
  owner chose not to write one for now.
