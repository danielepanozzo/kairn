# Experimental headers

!!! warning "EXPERIMENTAL, PARTLY VERIFIED: the sum and the difference of `kairn/experimental/expansion4.hpp` are proved; its product, its square and its operations written by hand are not"

    Kairn's rule is that every bound it ships is machine-checked. The header on this page is the
    stated exception: by the owner's decision recorded on 2026-12-11
    ([decisions log](../developer/design/phase0/decisions.md#decisions-log)) it ships **before all
    its proofs**, so that programs can use numbers of four limbs while the proofs are worked on.
    **Proved**: the sum and the difference, within $\frac{16}{1-2u}u^4\lvert x \pm y\rvert$, from
    a precision of 18 bits (`float` and `double` both), with Rocq's virtual machine in the trusted
    base of that proof by the owner's decision of 2026-12-15, and Rocq's built-in integers, strings
    and arrays, which its certificates' decoder uses, by the owner's decision of 2026-12-16, so that
    the certificates are checked in 23 minutes of processor time rather than about 2.5 hours
    ([Guarantees](../getting-started/guarantees.md#the-experimental-header)). **Not proved**: the
    product, $256u^4\lvert xy\rvert + 5\eta$, Zhang and Aiken's published constant for another form
    of its network, the square, $256u^4x^2 + 3\eta$, Kairn's, and the operations written by hand in
    the header ([below](#the-exact-operations): the roundings to an integer, `min`, `max`, `<=>`,
    `sign`, the classifications, `ldexp`, `half`, `to_down`, `to_up` and `std::numeric_limits`),
    argued and tested; what protects a user of those meanwhile is the banner at the top of the header, the opt-in that each file which includes
    it must write, and the exact checks of its tests, which are tests, not proofs. Its interface
    may change in any version, and the header goes away when the type moves into
    `kairn/expansion.hpp` with all its proofs. `kairn/kairn.hpp` does not include it,
    `kairn::traits` exports nothing for it, and `kairn::unverified` does not apply to it: the
    opt-in stands for the marker.

`kairn/experimental/expansion4.hpp` (since version 0.9.0) holds `kairn::Expansion<T, 4>`, a number of four limbs of
`float` or `double` under rounding to nearest: the value is the exact sum of the four limbs, each at
most half a unit in the last place of the one before, about 212 bits with `double` limbs and 96 bits
with `float` limbs. It is the first type of [Milestone 4](../developer/design/phase0/plan.md#milestones)'s
numbers of four limbs, shipped as the milestone's plan says, "the networks first, marked
unverified, then their Rocq proofs": its four kernels are generated from descriptions in
`gen/kernels/` (`add_4_4`, `sub_4_4`, `mul_4_4`, `sqr_4`) like every other kernel, with claims in
`gen/claims.json` and a reference page each
([Experimental: numbers of four limbs](../reference/index.md#experimental-numbers-of-four-limbs)):
`add_4_4` and `sub_4_4` have the status proved, `mul_4_4` and `sqr_4` UNVERIFIED. The proofs of the
product and the square are the next step.

## How to use it

The file defines `KAIRN_EXPERIMENTAL_UNVERIFIED` before it includes the header, or the header stops
the build:

```cpp
--8<-- "docs/examples/cpp/concepts_experimental.cpp:opt_in"
```

The header is installed with the library and has no CMake target of its own, so that the opt-in
stays in the program's code: a program links `kairn::kairn` and `kairn::fma`, as for two limbs. A
file that includes it compiles under `-Wall -Wextra -Wpedantic -Werror` with GCC and Clang, as the
tests and the consumer projects compile it.

The value below needs 157 bits: two limbs (about 106) lose its last term, four limbs hold it
exactly.

```cpp
--8<-- "docs/examples/cpp/concepts_experimental.cpp:cube"
```

```text
--8<-- "docs/examples/cpp/concepts_experimental.txt:1:2"
```

**Comparisons compare values, never limbs.** Unlike one or two limbs, a value of four limbs can
have more than one normalized form, so equal values may have different limbs: the comparisons take
the sign of the difference $x - y$ (the leading limb of `sub_4_4`'s result), which is exact
wherever the difference's claims hold.

```cpp
--8<-- "docs/examples/cpp/concepts_experimental.cpp:compare"
```

```text
--8<-- "docs/examples/cpp/concepts_experimental.txt:3:3"
```

The conversions to two limbs and to one round, and are explicit; from `T`, from one limb and from
two they are exact:

```cpp
--8<-- "docs/examples/cpp/concepts_experimental.cpp:convert"
```

```text
--8<-- "docs/examples/cpp/concepts_experimental.txt:4:4"
```

At overflow and for infinities and NaN the operators return what `T` would, as two limbs do:

```cpp
--8<-- "docs/examples/cpp/concepts_experimental.cpp:special"
```

```text
--8<-- "docs/examples/cpp/concepts_experimental.txt:5:5"
```

The program is
[`docs/examples/cpp/concepts_experimental.cpp`](https://github.com/danielepanozzo/kairn/blob/main/docs/examples/cpp/concepts_experimental.cpp),
which ctest builds and whose output it compares with the text on this page each time
(`experimental.example`).

## What it has, and what it does not have yet

`Expansion<T, 4>` has: the constructors from `T`, from `Expansion<T, 1>` and from `Expansion<T, 2>`
(exact, implicit; a `T` passes through the guard of the library's constructors);
`from_limbs` and `from_limbs_unchecked`; the explicit conversions to `Expansion<T, 2>` (the
library's proved two-limb sum of $(x_0, x_1)$ and $(x_2, x_3)$, within $\frac{3u^2}{1-4u}\lvert x\rvert$)
and to `Expansion<T, 1>` (the leading limb: a faithful rounding, the value rounded to nearest except
when $x_0 + x_1$ is exactly halfway between two numbers of `T` and $x_2$ lies beyond $x_1$); `+`,
`-` and `*`, with a four-limb number, a `T`, a one-limb or a two-limb number on either side, which
convert exactly; `+=`, `-=`, `*=`, unary `-` (exact); `kairn::square`; `kairn::abs` (exact);
`<`, `>`, `<=`, `>=`, `==`, `!=`; and `kairn::is_normalized`.

It also has the exact operations of one and two limbs, with the same names and meanings
([The exact operations](#the-exact-operations) below): `floor`, `ceil`, `trunc`, `round` (ties away
from zero) and `roundeven` (ties to even); `min` and `max` (IEEE 754's minimum and maximum); `<=>`;
`sign`, `isfinite`, `isnan`, `isinf` and `signbit`; `ldexp` and `half`; `to_down` and `to_up`; and
`std::numeric_limits<Expansion<T, 4>>`.

The sums, the differences, the comparisons, the constructors, `abs` and the exact operations are
`constexpr`; the product and the square are not (as two limbs, their products are fused
operations). With `KAIRN_CHECKS` on, every operation checks the floating-point environment and that
its operands are canonical, as the two-limb operations do.

It does not have yet (later steps): `Ball<T, 4>` and `Interval<T, 4>`; arrays, `Packed` and the
functions on arrays; division and square root; kernels with an operand of one or two limbs (`x + a`
goes through the four-limb kernel, after converting `a`); the forms of `kairn::finite::` without the
fix-up; entries of `kairn::traits`; numbers of three limbs; and the proofs of the product and
the square.

## The exact operations

Each is written by hand in the header, not generated: the claims language states the value of a
result for one and two limbs only (the IEEE vocabulary has no four-limb value), so no kernel can
claim these results. Each is **argued in the header and tested, not proved**: checked
exhaustively, on every normalized four-limb number of formats of 2 to 4 bits (to 5 bits for the
constants; `experiments/expansion4/py/exact_ops.py`), and against exact arithmetic in `float` and
`double` (`tests/experimental/check.cpp`).

| Operation | What it returns | How |
|---|---|---|
| `floor(x)`, `ceil(x)`, `trunc(x)`, `round(x)`, `roundeven(x)` | the integer, exactly, as a canonical four-limb number; infinities and NaN as they are; the sign of a zero result is not specified | the limbs up to the first that is not an integer, that limb rounded (at a half-integer limb, the sign of the next limb decides; a tie of the whole value goes away from zero, or to the even integer), the later limbs zero, then the renormalization of quad-double arithmetic (Hida, Li and Bailey, ARITH 15, 2001), with TwoSum. *Argued* not to overflow when $e_{\max} > 4p + 3$, which `float` and `double` satisfy |
| `min(x, y)`, `max(x, y)` | IEEE 754's minimum and maximum: a NaN when either is a NaN, otherwise the smaller (larger) operand as it is, `x` when they are equal | the comparison `y < x` (`x < y`): the sign of a difference |
| `x <=> y` | `std::partial_ordering`: less, greater or equivalent; unordered with a NaN | the sign of the leading limb of `x - y`, one subtraction, as `x < y` reads it |
| `sign(x)` | $-1$, $0$ or $+1$; $0$ for a zero and a NaN | the leading limb: a normalized number is zero exactly when its leading limb is, and otherwise has its sign |
| `isfinite(x)`, `isnan(x)`, `isinf(x)`, `signbit(x)` | tests of the leading limb, which for a canonical number classify the value | its bit pattern |
| `ldexp(x, n)`, `half(x)` | $2^n x$ (and $x/2$): normalized, within $\eta$ of it, and exactly it when no limb's product falls below the normal range (every `n >= 0` while finite); finite when $\lvert 2^n x\rvert \le \Omega$ | each limb scaled by the one-limb `ldexp` (in steps beyond the powers of two of `T`), guarded, then renormalized as above |
| `to_down(x)`, `to_up(x)` | the largest (smallest) `T` not above (below) $x$; $\mp\infty$ beyond $\mp\Omega$ | the two-limb `to_down` (`to_up`) of the leading pair $(x_0, x_1)$: the rest is too small to move $x$ past a neighbour of $x_0$ |

`std::numeric_limits<Expansion<T, 4>>` follows the two-limb one: `digits` $= 4p$ (212 and 96, every
$4p$-bit number from `min()` up to `max()` being a four-limb number: checked exhaustively in formats
of 2 to 5 bits, up to `max()` in those of 2 to 4, *argued* for 24 and 53 bits); `min()` $=
2^{-863}$ ($2^{-54}$ for `float`), the smallest power of two at whose magnitude every $4p$-bit
number has its last bit at least $\eta$;
`max()` $= (\Omega, h_1, h_2, h_3)$, each limb the largest number below half a gap of the one before,
which exceeds $\Omega$; `epsilon()` $= 2^{1-4p} = 2u^4$. Its `round_error()`, 128 units of
`epsilon()`, comes from the bound of the product, $256u^4$, which is **tested, not proved**: it
cannot be stated with the confidence of the two-limb one. The header says how each constant is
derived.

**Choices to know.** `ldexp` returns $(\pm\infty, 0, 0, 0)$ when its leading limb overflows, also
for values between $\Omega$ and `max()` that a four-limb number could hold. The comparisons, and so
`min`, `max` and `<=>`, rest on the difference's bound, which is proved (that the comparisons
follow from it is argued, not machine-checked); `<=>` uses one subtraction
where `x < y` and `y < x` use one each, and the tests check that they agree.

## What it states, what is proved and what is tested

With $u = 2^{-p}$ the unit roundoff of `T` ($2^{-53}$ for `double`, $2^{-24}$ for `float`) and
$\eta$ its smallest subnormal number ($2^{-1074}$, $2^{-149}$), each operator returns, for canonical
operands, a canonical result $w$; if every operand is finite and $w_0$ is finite (for the sum and
the difference: its four limbs), $w$ is normalized and within the operation's bound. The bounds of
the sum and the difference are **proved**, those of the product and the square **tested, not
proved**:

| Operation | Kernel | Bound stated | Where the constant comes from | Largest error seen |
|---|---|---|---|---|
| `x + y`, `x - y` | `add_4_4`, `sub_4_4` (124 operations) | **PROVED**: $\frac{16}{1-2u}u^4\lvert x \pm y\rvert$, from a precision of 18 bits, gradual underflow included, no term in $\eta$ | Kairn's proof ([The four-limb sum](../proofs/index.md#the-four-limb-sum)); Zhang and Aiken's automatic search (FPANVerifier, `add444`) published $8u^4$ without underflow, which the tests keep as a tested claim | $2.0u^4\lvert x \pm y\rvert$ |
| `x * y` | `mul_4_4` (121 operations) | UNVERIFIED: $256u^4\lvert x y\rvert + 5\eta$ | 256: their search, for their form of the network (`mul444`), without underflow; Kairn's form computes the four products of the third level as one chain of fused operations, as the two-limb product does, which their check does not cover. $5\eta$: Kairn's, $\eta/2$ for each of the ten roundings of a product, the count that gives the proved two-limb product its $\frac{3}{2}\eta$ | $11.0u^4\lvert xy\rvert$ away from underflow; $3.50\eta$ beyond $256u^4\lvert xy\rvert$ near it |
| `square(x)` | `sqr_4` (93 operations) | UNVERIFIED: $256u^4 x^2 + 3\eta$ | **no published bound**: 256 is the product's, claimed by Kairn; $3\eta$ for its six roundings of a product | $10.1u^4x^2$; $2.00\eta$ |

**Precision near underflow.** The sum and the difference keep their relative bound at every
magnitude (proved, gradual underflow included). The bounds of the product and the square give the
full accuracy of four limbs only where the result is at least $2^{e_{\min} + 4p}$: about $2^{-810}$ for `double`, and **only $2^{-30}$ for
`float`**, whose range is narrow. Below that, the later limbs fall into the subnormal range and the
term in $\eta$ dominates: with `float` limbs the probe saw errors of $6 \cdot 10^7 u^4$ times the
result at results near $2^{-80}$, which are still within $3\eta$
([Precision and magnitude](precision.md) says the same of two limbs).

**Overflow and special values**, as two limbs ([Overflow, infinities and NaN](expansions.md#overflow-infinities-and-nan)):
an operation with an infinite or NaN operand gives the canonical form of the operation of `T` on the
leading limbs ($(\pm\infty, 0, 0, 0)$ or four NaN); an overflow gives $(\pm\infty, 0, 0, 0)$, with
the sign of that operation. The result of a sum or a difference is finite when the leading limbs of
its operands are at most $2^{e_{\max} - 1}$ in magnitude, a quarter of the overflow threshold
($2^{1022}$ for `double`, $2^{126}$ for `float`): **proved**
(`add_4_4_ieee_finite`, `sub_4_4_ieee_finite`); that of a product or a square when it is at most
$2^{e_{\max} - 1}$ (tested). Above those thresholds a step of the network can overflow although the
exact result is finite, and the result is then infinite, never a wrong finite value (proved for
the sum and the difference: a result whose four limbs are finite is the one of the real model):
the tests saw it for sums and differences as small as half the largest finite number $\Omega$,
every time with the leading limb of an operand equal to $\Omega$ (the probe's tests had seen none).
The sum and the difference test the four limbs of the network's result before they return it, and
take the overflow path if one of them is not finite; the product and the square test the leading
limb.

**What is tested.** The networks are the probe's, bit for bit (`experiments/expansion4/`, checked on
2 million cases of each format): $1.2 \cdot 10^{11}$ cases of formats of 2 to 6 bits, exhaustive in
windows, $3.5 \cdot 10^9$ more with gradual underflow and $1.3 \cdot 10^8$ cases of `float` and
`double`, with hill climbs on the error, none above the published bounds. In the library's tests,
with the label `experimental` and the oracle's:

- **Exact checks of the type** (`tests/experimental/check.cpp`): every operator and function, with
  `float` and `double` limbs, on random operands of six classes (uniform exponents, close, cancelling
  to a depth of one to three limbs, ties in the tails, near underflow, near overflow), the result
  against the exact one computed in integer arithmetic: canonical, normalized and within the bound
  above (for the sum and the difference, the published $8u^4$, tighter than the proved bound), or after an overflow the canonical infinity, and never where the result should be finite;
  every pair of a list of special values; the comparisons against the exact sign of the difference,
  on pairs of the classes and on pairs of equal values written in two different normalized forms;
  the conversions. 20 000 cases per class, operation and type in the quick tier
  (`experimental.expansion4.check`: 2.2 million results), 200 000 in the full tier, at `-O2` and
  `-O3` and with `KAIRN_CHECKS` on. The exact operations, on a quarter as many numbers of each of
  those classes and of five more (exponents spread over the limbs, leading limbs at $2^{p-1}$,
  $2^{2p}$ and $2^{4p}$, sparse numbers whose last limb is near 1, a limb forced to a half-integer,
  values below 1 and subnormal ones) and on special values: each integer rounding exactly the
  integer, `ldexp` within $\eta$ (exact where stated), `to_down` and `to_up` the neighbours of the
  value, `sign` its sign; `min`, `max` and `<=>` with the comparisons; the constants of
  `std::numeric_limits` against their derivations (0.55 million integer roundings and 0.66 million
  scalings in the quick tier).
- **The oracle on the kernels**, as on every kernel: the compiled kernels of each runner and each
  contraction setting, scalar and packed, on 6 000 random cases of each format in the quick tier and
  20 000 in the full tier (`crosscheck.compiled.KERNEL.FORMAT`). For the product and the square, the
  generator's interpreter on every pair of four-limb numbers of a toy format of 3 bits with $x$ in
  $[1/2, 1)$ and $y$ in $[1/8, 1)$ (106 272 cases; the square: all 130 013 numbers of a format of 5
  bits), and on random cases of a format of 5 bits and 64 binades; and an emulated format of 8 bits
  (`full.crosscheck.*`). The sum and the difference are claimed from 18 bits, where they are proved,
  which no enumeration reaches: the interpreter runs them on 20 000 random cases of a format of 18
  bits.
- **The oracle on the operators** (`api.oracle.KERNEL.FORMAT`): each operator as a client writes it
  (`x + y`, `x += y`, `x + a`, `a + x`, `x + y2`, ...), 2 000 cases of each format in the quick tier
  and 10 000 in the full tier.
- **The header's own rules** (`experimental.headers`, `experimental.opt_in.expansion4`): the
  banner and the guard; nothing of the library includes the header or defines the opt-in; of its
  kernels, `mul_4_4` and `sqr_4` are UNVERIFIED in `gen/claims.json`, `add_4_4` and `sub_4_4` proved
  and named in the banner, which says PARTLY VERIFIED, and their reference pages say which; the
  header refuses to compile without the opt-in. A consumer project builds a program that includes it, installed
  and from the source tree.

The largest errors of the table are the maxima of all of those runs and of hill climbs on the
error (the probe's for the relative error, this version's for the term in $\eta$: random cases had
shown at most $1.27\eta$, and a climb found $3.50\eta$, which is why the product's term is $5\eta$
rather than the $2\eta$ the probe suggested).

**What none of this shows**: that a result of the product or the square is within its bound on
operands the checks did not try. Tests sample; a proof covers every operand, as the proofs of the
sum and the difference do.

## How fast it is

Measured with `kairn-bench-e4` (`bench/e4.cpp`) on an Apple M3 Max and an AMD EPYC 7452, both
shared with other work, with Apple clang 21, GCC 13 and Clang 18 at `-O2` and `-O3`
([the measurements](../developer/results/bench-expansion4.md)). The time of four limbs over that of
two limbs, and over that of the probe's prototype of the same networks (written by hand and inlined
by force), lowest and highest over the six configurations:

| Loop | 4 limbs / 2 limbs | 4 limbs / the prototype | 4 limbs, ns per operation |
|---|---|---|---|
| a chain of dependent sums, products or squares | 3.3 to 6.0 | 0.71 to 1.13 | 31 to 55 |
| Horner's rule, degree 8 | 3.8 to 8.8 | 0.89 to 1.18 | 33 to 48 (per operation of the 16) |
| a loop of independent sums or products | 6.5 to 31 | 0.92 to 3.7 | 13 to 35 |
| a 3x3 determinant | 8.8 to 55 | 0.88 to 1.01 | 19 to 40 (per operation of the 14) |

`float` limbs take the time of `double` limbs. The widest ratios are where a compiler vectorizes
one of the loops compared and not the other (the loops of independent operations of two limbs with
Clang, some of the prototype's with GCC at `-O3`): without the compilers' vectorizers every ratio to
the prototype is 0.78 to 1.06. So the type costs what its networks cost, about four to six times two
limbs where operations depend on each other, and nothing for being a type with operators.

## The removed experimental headers

!!! warning "Removed in versions 0.6.0 and 0.7.0, with no alias"

    The headers `kairn/experimental/upward2.hpp` and `upward2_arrays.hpp`, the experimental intervals
    of two limbs rounded upward (version 0.5.0, removed in 0.6.0), and `upward4.hpp` and
    `upward4_arrays.hpp`, the experimental intervals of four limbs (versions 0.5.0 and 0.6.0, removed
    in 0.7.0), are no longer in the library. **This is a breaking change**: a program that includes
    one of them no longer compiles, and there is no alias. The library's round-up intervals of two
    and four limbs replace them, over generated kernels that are all proved
    ([The round-up interval](upward.md)).

Those headers were EXPERIMENTAL and NOT VERIFIED too: written by hand, with no kernel, no claim and
no proof, and on `main` by the owner's decision recorded on 2026-11-28, so that clients could
experiment while the proofs were worked on. They used the same opt-in, `KAIRN_EXPERIMENTAL_UNVERIFIED`.

### Moving a program

**Two limbs** (since 0.6.0): `kairn::experimental::upward2::Interval` is
`kairn::upward::Interval<double, 2>` of `kairn/upward2.hpp` ([Two limbs](upward.md#two-limbs)).

**Four limbs** (since 0.7.0): a program that included `kairn/experimental/upward4.hpp` includes
`kairn/upward4.hpp` instead, through the CMake targets `kairn::upward` and `kairn::fma` as before, no
longer defines `KAIRN_EXPERIMENTAL_UNVERIFIED` for it, and names `kairn::upward::Interval<double, 4>`
and `kairn::upward::View<double, 4>`; the functions on arrays are `kairn::upward::add`, `sub` and
`mul` ([Four limbs](upward.md#four-limbs)). Every kernel of four limbs is proved, so no operation
needs the marker `kairn::unverified`. The type keeps the header's rules: GCC and Clang only (MSVC is
refused), `double` only, every operation that rounds inside a `kairn::upward::Scope`. The
conversions from and to the default `Interval<double, 2>` are `kairn::upward::from_interval<4>(x)`,
inside a scope, and `kairn::upward::to_interval(y)`, outside every scope.

### What differs from the four-limb header

The networks differ, so results may differ in their last bits; every result contains the exact
range, as the proofs say. Three differences are larger:

- **Deep cancellations.** The header's sum took an exact path, on integers, when its result cancelled
  more than 48 bits of its operands. The type's sum has no such path (a fallback built only from
  operations that the proofs can express replaced it), so after a cancellation of a whole limb its
  result can be much wider than the header's was, relative to the result, while its excess stays of
  the order of $u^5$ times the operands (a few times that, as measured; at most 66176 times
  $u^4\lvert v\rvert + u^5(\lvert x\rvert + \lvert y\rvert)$, as proved in the real model:
  [Four limbs](upward.md#four-limbs), "How wide a sum is"). `width` and
  `radius`, which are such sums, are no longer slow on narrow intervals, where the header took its
  exact path, and can be wider there.
- **The products' slow path.** Where a product's leading products are not finite and below the
  largest finite `double` in magnitude (an operand empty or unbounded, $0 \cdot \infty$, an
  overflow), the type takes the one-limb product of the heads, each bound padded with three zeros, as
  two limbs does: such bounds have one-limb accuracy.
- **The time.** The type's sums take 0.89 to 0.96 of the header's time on an AMD EPYC 7452 and 1.14
  times on an Apple M3 Max, its products 1.04 to 1.37 times, its square 1.64 to 2.09 times
  ([the speed gate](../developer/results/bench-upward.md#four-limbs), which gives each entry and its
  cause).

### The record

The four-limb experiment's design and measurements are in the experiment's
[README](https://github.com/danielepanozzo/kairn/blob/main/experiments/upward4/README.md), and the
header's source in the history of the repository (version 0.6.0). The two-limb experiment's proof
probe stays under `experiments/upward2/proofs/` as history, and the CI does not build it. What is
proved of the library's types is on the [proofs page](../proofs/index.md).
