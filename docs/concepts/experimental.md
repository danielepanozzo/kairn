# Two and four limbs rounded upward (experimental)

!!! warning "EXPERIMENTAL, NOT VERIFIED: no bound stated by these headers is proved"

    Kairn's rule is that every bound it ships is machine-checked. The headers on this page are the
    stated exception: by the owner's decision recorded on 2026-11-28
    ([decisions log](../developer/design/phase0/decisions.md#decisions-log)) they ship **without
    proofs**, so that clients can experiment with them while the proofs are worked on. What protects
    a user meanwhile is the banner at the top of each header, the opt-in that each file which
    includes one must write, and the exact checks of their tests, which are tests, not proofs.
    Their interface may change or disappear in any version. GCC and Clang only: MSVC is refused, and
    no Windows build was ever tested. Nothing in `kairn/kairn.hpp` or `kairn/upward.hpp` includes
    them, no claim of `gen/claims.json` and no page of the [reference](../reference/index.md) covers
    them, and `kairn::unverified` does not apply to them.

`kairn/experimental/upward2.hpp` and `kairn/experimental/upward4.hpp` hold an interval of two limbs
and an interval of four limbs of `double`, `kairn::experimental::upward2::Interval` and
`kairn::experimental::upward4::Interval`, computed under the rounding mode upward as the
[round-up interval](upward.md) of one limb is: each bound is a sum of two or four `double`s (about
106 or 212 bits), the upper bound and the lower bound negated, so that every rounding goes the same
way and one operation on registers of two lanes computes both bounds. They are the multi-limb
counterparts of `kairn::upward::Interval<double>`, and use its scopes, its options and its
conventions. `kairn/experimental/upward2_arrays.hpp` and `kairn/experimental/upward4_arrays.hpp`
have the sum, the difference and the product of such intervals element by element on plain arrays
(four of them for two limbs, eight for four), each function holding its own scope, as the round-up
interval's functions on arrays do.

They are not the numbers of three and four limbs of [Milestone 4](../developer/design/phase0/plan.md#milestones):
those are `Expansion`, `Ball` and `Interval` of three and four limbs under rounding to nearest,
generated and proved as the rest of the library is, and they are not built. These two types are
written by hand, round upward, are intervals only, and have no proof.

## How to use them

The rules of the [round-up interval](upward.md#what-the-program-guarantees) hold as they are: every
file that includes a header is compiled with `-frounding-math`, which the CMake target
`kairn::upward` adds; every operation that rounds runs inside a `kairn::upward::Scope`; the mode
is never set by hand. They also need hardware fused multiply-add, as the rest of the library does:
on x86-64 `kairn::fma` adds `-mfma`, without which the library's headers that these include stop
the build, and AArch64 always has it (a form of plain numbers, whose fused operation is `std::fma`,
is used on other targets, slowly). On x86-64 with AVX2 (`-mavx2`) the functions on arrays use 256-bit
registers, four elements at a time. And the file defines `KAIRN_EXPERIMENTAL_UNVERIFIED` before it
includes the first experimental header, or the header stops the build:

```cpp
--8<-- "docs/examples/cpp/concepts_experimental.cpp:opt_in"
```

The headers are installed with the library, and the targets are the round-up interval's; there is
no target of their own, so that the opt-in stays in the program's code. A file that includes them
compiles under `-Wall -Wextra -Wpedantic -Werror` with GCC and Clang, as the consumer project of the
tests does:

```cmake
--8<-- "tests/consume/experimental/CMakeLists.txt:13:15"
```

One false warning is known: given arrays whose length it can see and that are shorter than a
register of the functions on arrays (two elements, four with AVX2), GCC 16 at `-O3` warns
(`-Warray-bounds`) of their vector loop, which does not run there.

A typical use is the one of the round-up interval, a filter that decides a sign, where one limb
cannot. The value below is exactly $2^{-156}$, but on the way the cube
$x^3 = 1 + 3 \cdot 2^{-52} + 3 \cdot 2^{-104} + 2^{-156}$ needs 157 bits, which one and two limbs
cannot hold, so their intervals contain zero; four limbs hold it, and give the value exactly.

```cpp
--8<-- "docs/examples/cpp/concepts_experimental.cpp:sign"
```

```cpp
--8<-- "docs/examples/cpp/concepts_experimental.cpp:sign_call"
```

```text
--8<-- "docs/examples/cpp/concepts_experimental.txt:1:3"
```

The conversions from and to the default `Interval<double, 2>` keep the set, and each needs its
mode: from it under the mode upward, to it under rounding to nearest, outside the scope.

```cpp
--8<-- "docs/examples/cpp/concepts_experimental.cpp:convert"
```

```text
--8<-- "docs/examples/cpp/concepts_experimental.txt:4:5"
```

The functions on arrays take the limbs in plain arrays, one array per limb of each bound:

```cpp
--8<-- "docs/examples/cpp/concepts_experimental.cpp:arrays"
```

```text
--8<-- "docs/examples/cpp/concepts_experimental.txt:6:7"
```

The program is
[`docs/examples/cpp/concepts_experimental.cpp`](https://github.com/danielepanozzo/kairn/blob/main/docs/examples/cpp/concepts_experimental.cpp),
which ctest builds with `kairn::upward` and `kairn::fma` and whose output it compares with the text
on this page each time (`experimental.example`).

## What a program can do with them, and what it cannot yet

Both types have: construction from one or two `double`s, with the cases of `Interval<double, 2>`
(the empty set when `hi < lo`, the whole line for a NaN or the same infinity twice); `empty()`,
`whole()`, `is_empty()`; `from_limbs` and `to_limbs`, the stored numbers; `+`, `-`, unary `-`,
`*`, `sqr`, and the same with a `double` operand; `lower()` and `upper()`, the bounds rounded
outward to `double`s; `certainly_positive()`, `certainly_negative()` and `contains_zero()`, the
predicates of a filter; `width(x)` and `radius(x)`, rounded up, under the mode upward; the
conversions `from_upward1` and `to_upward1` from and to `kairn::upward::Interval<double>`
(exact, in any mode), `from_interval` from `Interval<double, 2>` (under the mode upward) and
`to_interval` to it (under rounding to nearest). The four-limb type also has `from_upward2` and
`to_upward2` (exact, in any mode), and `upper_limb(i)` and `neg_lower_limb(i)`. The members of the
classes are exact and the same in every mode; every function that rounds needs a scope, except the
functions on arrays, which hold their own, so that they may be called where the mode is to nearest.
Those are `add`, `sub` and `mul` of each namespace (`kairn::experimental::upward2::add`, ...), on views
`View<double>` (written) and `View<const double>` (read): of four plain arrays for two limbs (the upper
pairs' heads and tails, then the negated lower pairs'), of eight for four limbs (`u[0..3]`, the limbs of
the upper bounds, and `n[0..3]`, those of the lower bounds negated). Each element is a state as an
operation returns it, and comes out as the type's operator gives it, bit for bit; the views have the
same length, and the result is written into an operand's arrays or into arrays that overlap neither.
They are called by their qualified names.

They do not have: division, square root, hull, intersection, comparisons beyond the three sign
predicates, `float` limbs, `constexpr`, MSVC or any Windows build, and a checked build's reports on
operands (`KAIRN_CHECKS` asserts the mode, and checks nothing else).

**A four-limb sum of numbers of very different magnitudes costs what any sum costs, and is looser.**
Until 2026-11-28 the four-limb sum took its exact path wherever its operands' magnitudes differed by
more than about $2^{53}$ (30% of the sums of numbers spread over $2^{\pm 60}$, 82 to 83% over $2^{\pm 300}$ and $2^{\pm 500}$),
right and 135 to 185 ns on an Apple M3 instead of about 12. Its heads' error, which there is not a
number of the format, is now written exactly as three numbers, so that such a sum stays on the fast
path: 11.5 ns on the M3, as an ordinary sum. The price is in the bound: on sums of operands of very
different magnitudes the checks measured an excess of at most 12 $u^4$ ($u^4 = 2^{-212}$, relative to the
exact bound) and a 99th percentile up to 7.9, against 2 and 1.9 for the exact path they took before; every other
sum gives the result it gave before, bit for bit. **What still takes the exact path**: a sum whose result
cancels more than 48 bits of its operands (by design: beyond, the fixed sequence would not be within a
few units of its own last limb), special values, and overflow: on the checks' classes, a third of the
sums of the class of cancellations of 30 to 210 bits, 2% of partial cancellations, 3% of differences of
results of earlier operations, and none of the other classes. That includes **`width` and `radius`** of
an interval narrower than $2^{-48}$ of its bounds, which are the sum of its two bounds and cancel: they
cost 150 to 170 ns on the M3 there, against about 12 on a wider interval. The product and the square
leave their fast path only below about $2^{-860}$ and at the overflow threshold.

**Special values** follow `Interval<double, 2>`: the empty set, unbounded intervals,
$0 \cdot \infty = 0$, and an infinite or NaN number operand of an operation with a number is the
whole line. They differ at the overflow threshold only, always containing the exact range: a bound
$-\Omega$, the largest finite number negated, stays finite where the default type would make the
result the whole line, and a bound just above $\Omega$ becomes infinite. The two READMEs list each
difference:
[two limbs](https://github.com/danielepanozzo/kairn/blob/main/experiments/upward2/README.md),
[four limbs](https://github.com/danielepanozzo/kairn/blob/main/experiments/upward4/README.md).

## How they work, in short

**Two limbs.** Each bound is an *upper pair* $(h, l)$ with $h + l$ at least the bound, kept
*upper-normalized*: $h = \mathrm{RU}(h + l)$, so that $l \le 0$ and $h$ alone is the tightest
`double` above the bound, which gives the sign of the bound from $h$ and the order of two pairs as
the lexicographic order of $(h, l)$. The sum is the accurate double-word sum of Joldes, Muller and
Popescu (2017) with every two-sum replaced by one that is an upper bound under the mode upward; the
product decides the case from the signs of the heads and computes one pair product per bound, or
two and the greater where both intervals contain zero.

**Four limbs.** Each bound is an *upper quadruple*, every adjacent pair of limbs upper-normalized.
Each operation computes the four limbs by a fixed sequence of two-sums rounded up, following the
shape of the quad-double algorithms of Hida, Li and Bailey (2001), with one rule: **a term is never
dropped, only rounded up**. It then tests its own result in a few instructions (the invariant, and
the exactness of the few steps whose error might not be a number); where a test fails it returns an
exact result instead, computed as an integer in a fixed-point accumulator and rounded up limb by
limb. So every result keeps the invariant by construction, and what is argued but only tested is
how tight the fast sequences are and how rarely they leave the fast path. The product keeps exactly,
as two numbers, the one error of its network that is not always a number of the format, so that on
the checks' classes it and the square leave the fast path only near underflow and overflow. The sum
writes the one error of its network that may not be a number, its heads' (a run of ones where the
smaller head is positive and far below the larger), exactly as three numbers, by Fast2Sum's exact step
repeated, so that it tests no step's exactness and leaves the fast path only for a cancellation of
more than 48 bits, special values and overflow (above). The square chooses its operands by the signs
of the first limbs, and costs 0.69 to 0.97 of a product.

Every rounding step of both headers has its reason in a comment; the experiments' READMEs say what
is argued, what is relied on from the literature, and what is only tested.

## What is tested

The exact checks of each type, the programs of the experiments (`experiments/upward2/tests/`,
`experiments/upward4/tests/`), run as ctest tests with the label `experimental`. For each class of
operands (the benchmark's, points, narrow and wide intervals, around zero, zeros, values whose later
limbs underflow, values near overflow, heavy and partial cancellation, limbs with gaps, results of
earlier operations, and for four limbs operands whose magnitudes are $2^{-20}$ to $2^{-1000}$ apart)
and for each operation, every result must contain the exact range, computed in exact
integer arithmetic, and keep the type's invariant; each function on arrays must give, element by
element, the type's operator's result bit for bit; then every pair of a list of special values,
against the exact range in the extended reals. A result that does not contain the exact range fails
the test. The four-limb program also prints, per operation and class, the share of results that took
the exact path.

- The quick tier runs them with the build's flags on 20 000 cases per class
  (`experimental.upward2.check`, `experimental.upward4.check`), with a test that each header
  refuses to compile without the opt-in (`experimental.opt_in.*`), a test that reads the tree
  (`experimental.headers`: every experimental header starts with the banner and the guard, nothing
  of the library includes one, no claim and no reference page names them), the example above, and
  a consumer project, through `add_subdirectory` and through `find_package`.
- The full tier runs them in every variant (the target's form of the registers, the form of plain
  numbers, a checked build, and on x86-64 FMA without AVX2) at `-O2` and `-O3`, on 100 000 cases per
  class.
- The CI runs both tiers on Linux x86-64 and arm64 with GCC and Clang and on macOS arm64 with Apple
  clang. With MSVC and clang-cl the tests are not registered.

Before they came to the library the experiments ran the same checks on 2 million cases per class,
with Apple clang 21 and GCC 16 on an Apple M3 and GCC 13 and Clang 18 on an x86-64 machine, at
`-O2` and `-O3`; the four-limb checks ran so again on the code of this version, in every variant
([Testing](../developer/testing.md#the-experimental-headers)).

**What none of this shows**: that a result contains the exact range on operands the checks did not
try. Tests sample; a proof covers every operand. The tightness of the bounds is measured, never
stated as a bound.

## What is machine-checked so far

Only part of the two-limb type, and none of the four-limb one. A proof probe, in Rocq, under
`experiments/upward2/proofs/`, proves in the library's model of real numbers (every precision from
a small minimum, with gradual underflow, and **without overflow, infinities or NaN**):

- **the sum**: the two-sums rounded up (each result an upper bound of the exact sum and
  upper-normalized, for any operands, with no condition on their magnitudes, and the exactness of
  Fast2Sum's first two operations in a directed mode), the type's sum (an upper pair of the exact
  sum, upper-normalized, with an excess of at most $64 u^2 |x + y| + 16\eta$), and the sum with a
  finite number;
- **the product**: the order of upper-normalized pairs, the pair product (an upper bound,
  upper-normalized, with an excess of at most $40 u^2 |PQ| + 8\eta$), and the interval product's
  fast path in all nine cases of the signs, which contains the exact range.

What it does not cover: the special values and the slow path of the product, overflow, the signed
zeros, the product by a number, the square, the conversions, `width` and `radius`, the functions on
arrays, and the four-limb type entirely. Its definitions are transcribed from the
header by hand, operation by operation, not generated from one description as the library's proofs
are, and nothing checks that the two stay the same (the line numbers its comments give are those of
the header before it moved here; the operations it transcribes have not changed since). **The CI
does not build it**; its files are kept so that the proofs can continue from them, and its
`Makefile` says how to build it with the library's proofs.

## How fast they are

Measured with the benchmark program of the round-up interval (`kairn-bench-up-LEVEL` with
`KAIRN_BENCH_UPWARD2` and `KAIRN_BENCH_UPWARD4` on, both off by default) on the code of this version,
`--reps 31`, three runs per configuration at `-O2` and three at `-O3`: an Apple M3 Max with Apple clang
21 (2026-11-28) and GCC 16 (2026-11-30), not pinned, each run waiting for a one-minute load average below
3, and an AMD EPYC 7452 (Zen 2), one logical CPU pinned with its SMT sibling idle, with GCC 13 and Clang
18 (2026-11-28). The same operands for every type (intervals of half-width $2^{-80}$, and
points, of magnitudes within $2^{\pm 8}$); the time per operation in nanoseconds, the minimum of each
run, as the range over the six runs of a configuration, in the order M3 Apple clang | M3 GCC | Zen 2
GCC | Zen 2 Clang; the ratio taken within each run:

| ns | 1 limb (`kairn::upward`) | 2 limbs | 4 limbs | 4 limbs / 2 limbs |
|---|---|---|---|---|
| sum, loop | 0.36-0.38, 0.36-0.61, 0.59-0.60, 0.60-0.82 | 2.14-2.21, 2.07-2.22, 5.18-5.21, 5.16-5.34 | 11.6, 11.5-12.4, 28.6-29.1, 28.6-28.7 | 5.2-5.4, 5.2-5.6, 5.5-5.6, 5.4-5.6 |
| product, loop | 1.10-1.17, 1.16-1.18, 1.99-2.01, 1.99-2.14 | 1.81-1.85, 2.16-2.23, 3.88-4.55, 4.35-4.66 | 11.7-12.4, 12.2-12.9, 34.4-34.8, 32.7-33.3 | 6.5-6.7, 5.6-5.9, 7.6-8.8, 7.1-7.6 |
| sum, chain | 0.71, 0.72-0.74, 1.01-1.04, 1.01-1.18 | 8.57, 8.52-8.54, 10.2-10.3, 10.2-10.7 | 22.6, 22.4, 28.8-29.3, 27.3-27.7 | 2.6, 2.6, 2.8-2.9, 2.6-2.7 |
| product, chain | 4.57-4.87, 4.56-4.77, 3.26-3.52, 3.55-3.56 | 5.77-5.78, 5.50-5.88, 7.59-7.66, 10.0-10.7 | 19.5-20.5, 21.2-22.9, 34.0-34.3, 31.2-31.9 | 3.4-3.6, 3.7-3.9, 4.5, 2.9-3.1 |
| 3 by 3 determinant on points | 11.6-11.8, 11.6-11.7, 22.4-22.6, 23.2-23.4 | 51.6-55.6, 53.5-58.7, 147-149, 155-156 | 348-349, 378-379, 749-757, 703-705 | 6.3-6.7, 6.4-7.1, 5.0-5.1, 4.5 |
| Horner of degree 8 | 14.2-15.2, 14.8-16.5, 27.0-27.1, 26.6-27.1 | 77.3-77.7, 75.9-76.8, 143-144, 161-162 | 326-327, 325-326, 515-517, 480-482 | 4.2, 4.2-4.3, 3.6, 3.0 |

The four-limb square took 0.71 to 0.84 of the time of a product in loops (9.4 to 26.9 ns), and 0.69
to 0.97 on operands of random signs; the product where both intervals contain zero (two candidates per
bound) 1.8 to 2.1 times the product of one sign. The four-limb functions on arrays, per element on
arrays of 256 elements: on the Zen 2 (AVX2, four elements per register) 0.38 to 0.47 of the time of a
loop of the type's operators over the same eight arrays, and about half that of the type's own loop;
on the M3 (NEON, two elements per register, as many as the type's own registers hold) 0.77 to 1.01 of
that loop, and 0.92 to 1.19 times the type's loop on its own layout. The four-limb sum with the
heads' error written exactly takes, on these operands, from 8% less to 8% more of the time of the sum
before 2026-11-28 in loops (0.93 to 1.02 on the M3, 1.03 to 1.08 on the Zen 2) and 0 to 4% more in chains,
the determinant and Horner; on sums of operands of very different magnitudes 0.04 to 0.09 of it
([above](#what-a-program-can-do-with-them-and-what-it-cannot-yet); the README of four limbs has these
measurements).

In the two-limb experiment's own runs, the two-limb type was 6.4 to 8.8 times faster than the
default `Interval<double, 2>` on the determinant, and its median width over the exact value about 6
times smaller there (10 times on Horner); in the runs above, `Ball<double, 2>` took 0.85 to 1.04 of
its time on the determinant. There is no default type of four limbs to compare with; against
`Interval<double, 2>` on the same operands, the four-limb type took 0.51 to 0.82 of its time on the
determinant, 0.44 to 0.73 on Horner and 0.42 to 0.45 on a product, and its determinant on these
points was exact. The experiments' READMEs ([two limbs](https://github.com/danielepanozzo/kairn/blob/main/experiments/upward2/README.md),
[four limbs](https://github.com/danielepanozzo/kairn/blob/main/experiments/upward4/README.md)) have
the other measurements: the forms that were rejected, the times before and after the changes of
2026-11-28, the tightness of each operation in units of $u^2$ and $u^4$, and how often each four-limb
operation takes its exact path, class by class.
