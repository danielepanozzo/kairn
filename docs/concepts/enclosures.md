# Intervals, balls and ball vectors: which to use

A number of two limbs has a small error, but a program that holds one does not know how large.
When the program needs to know, it computes with *sets* of real numbers instead, each of which
contains the exact result of the computation that made it: then the size of the set is a bound on
the error, known without knowing the answer. Kairn has three such sets, called *enclosures* here:

- **`Interval<T, k>`**, two bounds, each a number of $k$ limbs of type `T`: the reals between them.
- **`Ball<T, k>`**, a center of $k$ limbs and a radius of type `T`: the reals within the radius of
  the center.
- **`BallVector<T, k, N>`**, $N$ centers and one radius: the vectors of $N$ reals each of whose
  entries is within the radius of its center.

This page says what each stores, what it guarantees, what it costs, and when to use which.

## One sum, four ways

The set of the one number 1, plus the set of the one number $2^{-60}$:

```cpp
--8<-- "docs/examples/cpp/concepts_enclosures.cpp:sum"
```

```text
--8<-- "docs/examples/cpp/concepts_enclosures.txt::5"
```

All four contain $1 + 2^{-60}$, and they get there in two different ways:

- **An interval rounds each bound outward.** With one limb, the exact sum $1 + 2^{-60}$ is not a
  `double`, so the lower bound is it rounded down, 1, and the upper bound it rounded up, the next
  `double`, $1 + 2^{-52}$: the tightest interval of `double` that contains the sum
  ([`interval_add_1`](../reference/interval_add_1.md)). With two limbs, each bound is the sum of two
  limbs rounded to nearest, moved outward by a bound of its own error, so even an exact sum gives an
  interval of positive width ([`interval_add_2`](../reference/interval_add_2.md)).
- **A ball rounds its center to nearest and lets the radius absorb the error.** With one limb the
  center is $\mathrm{RN}(1 + 2^{-60}) = 1$, and the radius, just above $2^{-53}$, covers the radii of
  the operands and the proved bound of that rounding, about $u\lvert c\rvert$; with two limbs the center is
  $1 + 2^{-60}$ itself, and the radius, about $3u^2 = 3 \cdot 2^{-106}$, covers the bound of the
  two-limb sum, which the operation adds whether or not the sum was exact
  ([`ball_add_1_full`](../reference/ball_add_1_full.md), [`ball_add_2_full`](../reference/ball_add_2_full.md)).

The program is
[`docs/examples/cpp/concepts_enclosures.cpp`](https://github.com/danielepanozzo/kairn/blob/main/docs/examples/cpp/concepts_enclosures.cpp)
(ctest: `api.example.concepts_enclosures`).

## What each stores and guarantees

The guarantee every arithmetic operation of the three types shares is **containment**: for every
member $x$ of the first operand and $y$ of the second, $x \circ y$ is a member of the result. It is
proved for each of them, in a model of IEEE 754 where values overflow and can be infinite or NaN,
for every canonical operand, the special sets included ([What "correct" means here](correctness.md)).
Beyond it the three differ:

| | `Interval<T, k>` | `Ball<T, k>` | `BallVector<T, k, N>` |
|---|---|---|---|
| Stores | two bounds of $k$ limbs | a center of $k$ limbs, a radius of `T` | $N$ centers of $k$ limbs, one radius of `T` |
| Can be | $[\ell, h]$, a half-line such as $[0, +\infty]$, the whole line, the empty set | a finite ball, the whole line, the empty set | a finite ball vector, the whole space; no empty set |
| How close a sum or product is to the exact range | one limb: the bounds of the exact range rounded outward (a product in the underflow range: at most one number of `T` further); two limbs: each bound within about $8u^2$ (sums) or $10u^2$ (products) of the exact bound, relative to it, plus about $2^{-1021}$ for `double` | the radius covers the operands' radii and the bound of the center's rounding, as its reference page lists; how much wider than the exact range the ball is, is not claimed | the centers as a ball's, entry by entry; one radius, as wide as the widest entry needs; how much wider, not claimed |
| When a bounded result is claimed | one limb: exactly when the exact range is within $\Omega$; two limbs: when it is within a quarter of the overflow threshold | when no member of the exact result exceeds a quarter of the overflow threshold (a sixteenth for the product of balls of one limb) | under conditions each operation states, a quarter of the threshold on its entries and radii |
| Sources | [What holds today, Intervals](../getting-started/guarantees.md#intervals) | [Overflow and non-finite values](../getting-started/guarantees.md#overflow-and-non-finite-values) | [Ball vectors](../reference/ball_vector.md) |

$\Omega$ is the largest finite number of `T`; the overflow threshold is $2^{1024}$ for `double` and
$2^{128}$ for `float`.

Neither an interval nor a ball removes the *dependency problem*: in an expression where a variable
appears twice, such as $x(1 - x)$, each occurrence is treated as if it could take its own value in
the set, and the result can be much wider than the exact range. Rewriting the expression and
splitting the set are the remedies; [The range of a polynomial](../tutorials/intervals.md) shows
both.

## What is exact, what is certain, what is not claimed

Beyond the arithmetic, both types answer the same questions (below), and how far each answer can be
trusted depends on the type and the number of limbs. The [interface's reference
page](../reference/enclosure.md#what-is-exact-what-is-certain-what-is-not-claimed) has the full
table; in short:

- **Exact** means the answer is the truth about the members, for every canonical operand.
  Everything an interval answers is exact: its predicates (`is_empty`, the signs), its member and
  subset tests (`contains`), its three-valued comparisons (`less`, `less_equal`, `equal`), the
  relations of IEEE 1788, its hull and its intersection.
- **A ball of one limb** answers its predicates and its member and subset tests exactly, and its
  comparisons exactly when the sum of the two radii is at most $\Omega$ (beyond, they can answer
  *unknown* where the answer is known, never a wrong answer).
- **A ball of two limbs** is exact only in its signs (`certainly_positive()` and the others). Its
  member and subset tests and its comparisons are **certain**: an answer given is right, and near
  the boundary an answer may not be given (a `bool` false, a `Trit` *unknown*), within a band that
  is measured, not claimed.
- **Not claimed**: that `split()` splits at the midpoint (only that the two parts meet at a point of
  the interval, or cover the ball); that a ball's hull or intersection is the smallest ball that
  contains what it must; the tightest interval of a product of one limb in the underflow range, or of
  any operation of two limbs; the sign of a zero bound.

The functions of an interval of stage S1 read the same way:

- **Exact**, for one limb and for two: `abs`, `min`, `max`, the roundings to an integer (`floor`,
  `ceil`, `trunc`, `round`, `roundeven`), `magnitude()` and `mignitude()`, the relations `less`,
  `strictLess`, `precedes` and `strictPrecedes` of `kairn::ieee1788`, and the tests
  `is_singleton()` and `is_common()` (also `is_finite()`). Each result is the image of the members,
  or the true answer about them. The roundings of two limbs need a format with $2p < e_{\max}$,
  which `float` and `double` are.
- **Rounded**: `sqr(X)` rounds as the product does, but its range is
  $[\mathrm{mig}(X)^2, \mathrm{mag}(X)^2]$, tighter than `X * X` when $X$ contains 0. For one limb
  its bounds are the exact ones rounded down and up where each product of two bounds is zero or at
  least $2^{2p-1}\eta$ in magnitude, and at most one number of `T` beyond otherwise; for two limbs
  each bound is within $A\lvert v\rvert + B$ of the exact one $v$, with the constants of the
  product. `width()` is the width rounded up for one limb; for two limbs it is a number of `T` at
  least the width $W$ and at most $W + AW + B$ rounded up, with the constants of the difference of
  two limbs.
- **The cancellative difference** `cancel_minus(X, Y)` (`cancelMinus` of IEEE 1788), and
  `cancel_plus(X, Y)`, which is `cancel_minus(X, -Y)`, exist for one limb only. Whether the inner
  difference exists, $\mathrm{wid}(Y) \le \mathrm{wid}(X)$, is decided exactly; its bounds are
  rounded outward, and where it does not exist the result is the whole line. There is none of two
  limbs: deciding that condition exactly takes the sign of a sum of eight numbers of `T`, and no
  proved kernel computes it.

A ball has `abs`, `min`, `max`, `sqr` and the roundings to an integer too, of one limb and of two,
with no kernel of its own: each converts the ball to its interval, applies the function of the
interval and converts the result back, `Ball(f(Interval(X)))`. Each of the three kernels is proved
to contain what it is given, so the result contains the image of the members (for the roundings,
its hull): a **proved containment by composition**, not one statement. `abs`, `min` and `max`
return an operand itself (or $-X$ for `abs`) where the order of the members is certain, which the
relation precedes of the intervals decides; otherwise the result is wider than the image by the
two conversions. For two limbs each conversion widens a bound by a few $u^2$ even where the bound
is a number of two limbs, so a rounding of a ball whose bound is an integer may gain the next
integer (`ceil` of the ball of center 3 and radius 1 is $[2, 5]$ rather than $[2, 4]$). The width,
the magnitude, the mignitude and the relations of stage S1 are of the interval only.

**Division and the square root** (stage S3): `X / Y`, `X / a`, `a / Y`, `/=`, `recip(Y)`,
`sqrt(X)` and `mul_rev_to_pair(B, C)` of `Interval<T, 1>` and `Interval<T, 2>`, and `X / Y`, `/=`,
`recip(Y)` and `sqrt(X)` of `Ball<T, 1>` and `Ball<T, 2>`, through their intervals as above. Each result contains the
range of the function over the members **where it is defined**, as IEEE 1788 says: a zero of the
divisor and the negative members of a radicand are left out. So `[1, 2] / [0, 4]` is
$[1/4, +\infty]$, `X / [0, 0]` and `sqrt([-2, -1])` are empty, and a divisor with 0 strictly inside
gives the whole line unless the dividend is $[0, 0]$. `mul_rev_to_pair(B, C)` returns the two
half-lines of `C / B` for such a divisor, as a pair. Each bound is the exact one rounded outward,
or at most one number of `T` beyond it when the dividend's (or radicand's) bound is below
$2^{2p}\eta$, about $2^{-968}$ for `double`: [proved](../developer/design/enclosure-divsqrt.md#the-theorems),
for `float` and `double`. With two limbs each bound is the two-limb quotient or root moved outward
by a proved bound of its error (the owner's decision of 2026-12-17), so it is valid but not the
tightest: within $36u^2|v| + 4N$ of the exact bound $v$ for a quotient and $10.25u^2|v| + 4N$ for a
root ($N$ the smallest normal number), where the tightest two-limb bound is within about
$2u^2|v| + \eta$ ([proved](../developer/design/enclosure-divsqrt.md#two-limbs-the-quotient-and-the-root-widened-by-their-proved-bounds)).

The three-valued comparisons return a `kairn::Trit`, *yes*, *no* or *unknown*, which converts to no
`bool`: a program writes `kairn::certainly(less(x, y))` or `kairn::possibly(...)`, and the sets have
no comparison operators ([Three-valued answers](../reference/enclosure.md#three-valued-answers)).

## What they cost, and how wide they are

Measured in [Benchmarks, Milestone 2](../developer/results/bench-milestone2.md#in-short), on an Apple M3
(Apple clang 21, GCC 16) and an AMD Zen 2 (GCC 13, Clang 18), in loops of independent operations:

| | Sum | Product | A polynomial of degree 8 by Horner's rule |
|---|---|---|---|
| `Interval<double, 1>` over `Ball<double, 1>` | 2.3 to 3.2 times | 5.6 to 10 times | 2.4 to 6.6 times |
| `Interval<double, 2>` over `Ball<double, 2>` | 3.5 to 6.3 times | 18 to 31 times | 5.8 to 8.1 times |

In a chain of dependent operations the gaps are smaller: an interval of one limb took 1.4 to 2.1
times a ball for a sum and 1.8 to 2.4 times for a product, one of two limbs 2.0 to 2.8 and 7.0 to 10.6
times ([question 2](../developer/results/bench-milestone2.md#2-intervalt-1),
[question 3](../developer/results/bench-milestone2.md#3-intervalt-2)). A ball of two limbs costs
about what its center costs: in a chain a sum of balls took 0.93 to 1.04 times the sum of their
centers, in a loop 1.12 to 1.36 times, and a product 1.23 to 2.58 times in a loop
([Benchmarks, Milestone 1](../developer/results/bench-milestone1.md#3-the-cost-of-a-ball-operation));
the Horner evaluation on `Ball<double, 2>` took 1.06 to 1.34 times the same on
`Expansion<double, 2>` ([question 4](../developer/results/bench-milestone2.md#4-a-polynomial-cost-and-tightness)).
An interval's bound costs more than the operation it rounds because the default interval never
changes the rounding mode: it computes each directed rounding under rounding to nearest, a sum
rounded down in about fifteen operations
([question 1](../developer/results/bench-milestone2.md#1-rounding-down-and-up-without-a-rounding-mode),
which compares it with changing the mode). The opt-in round-up interval of `kairn/upward.hpp` is the
alternative for speed: an interval of one limb computed under the rounding mode upward, which its
scopes set, in files compiled with the options it names ([The round-up interval](upward.md)); in a
loop inside one scope its sum was 2.5 to 7.5 times, and its product 4.3 to 8.5 times, faster than
the default interval's on the two test machines
([Benchmarks](../developer/results/bench-upward.md#1-the-type-against-the-default-interval)).

What the interval gives back in width is small. In the same measurement, on the degree-8
polynomial ([question 4](../developer/results/bench-milestone2.md#4-a-polynomial-cost-and-tightness),
the table "Tightness"), on arguments wider than a few units in their last place the width was set by
the dependency problem and the types agreed: on narrow sets all four enclosures were 8.6 times the
exact range at the median, and on wide sets the intervals 9.4 times and the balls 10.5 times. Only at
a point did a ball of one limb come out wider than an interval of one limb, 3.3 times at the median
($3.5 \times 10^{-14}$ of $\lvert p(x)\rvert$ against $1.0 \times 10^{-14}$), and 19% wider within a
few units of the last place; with two limbs the two were as tight. A product of *wide* balls covers
more than the product of the intervals they stand for, which this example shows with an algorithm
written once for both.

## One algorithm, any enclosure

`Interval` and `Ball` answer the same questions under the same names: `lower()`, `upper()`,
`lower_as<T>()`, `upper_as<T>()`, `midpoint()`, `radius()`, `mid_rad()`, `is_empty()`, `is_whole()`,
`is_finite()` (a set neither empty nor unbounded: for an interval both bounds finite, so false for a
half-line), `contains(t)`, `contains(Y)`, `certainly_positive()`, `certainly_negative()`,
`certainly_zero()`, `hull`, `intersection`, `split`, `kairn::less`, `less_equal`, `equal` and their
mirrors, and two constructors: `X::from_bounds(lo, hi)`, a set from two bounds, and
`X::from_limbs(p)`, a set from the limbs read out of one, each type with its own layout of limbs
([Plain values](values.md#plain-values)); [One enclosure interface](../reference/enclosure.md) has
the table. So an algorithm can be written once as a template and run on the type that suits the
problem.

**`X(a, b)` is two different sets for the two types.** `Interval<T, k>(a, b)` is the interval
$[a, b]$, but `Ball<T, k>(a, b)` is the ball of center $a$ and radius $b$: a template that writes
`S(lo, hi)` compiles for both and means a different set for each. The one spelling of a set from
two bounds is **`S::from_bounds(lo, hi)`**, and this template builds its set with it:

```cpp
--8<-- "docs/examples/cpp/concepts_enclosures.cpp:generic"
```

```text
--8<-- "docs/examples/cpp/concepts_enclosures.txt:7:14"
```

On $[0.25, 0.75]$ the exact range of $x(1 - x)$ is $[0.1875, 0.25]$. The interval product
$[0.25, 0.75] \cdot [0.25, 0.75]$ gives $[0.0625, 0.5625]$, positive; the ball of center $0.5$ and
radius $0.25$, times itself, has a radius of $0.5 \cdot 0.25 + 0.5 \cdot 0.25 + 0.25^2 = 0.3125$
around $0.25$, and reaches below zero. On the narrow set $[0.49, 0.51]$ all three are positive.
[Zeros of a polynomial by bisection](../tutorials/bisection.md) is a longer algorithm written this
way.

The two spellings side by side:

```cpp
--8<-- "docs/examples/cpp/concepts_enclosures.cpp:spelling"
```

```text
--8<-- "docs/examples/cpp/concepts_enclosures.txt:22:26"
```

What `from_bounds` claims is the claim of the kernel each type calls, for any two values of `T`,
finite, infinite or NaN:

- **Of an interval** it is `Interval(lo, hi)` under another name
  ([`interval_make_1`](../reference/interval_make_1.md), [`interval_make_2`](../reference/interval_make_2.md)):
  by the first case that applies, the whole line when a bound is a NaN, whatever the other, or when
  both are the same infinity; the empty set when $lo > hi$; otherwise $[lo, hi]$, the half-lines and
  $[-\infty, +\infty]$ included. It does not round. For two limbs each bound is first made a number
  of two limbs by `make_2`, which gives it exactly: a composition of two proved kernels
  ([What is not machine-checked](correctness.md#what-is-not-machine-checked)).
- **Of a ball** it is `Ball::from_interval(lo, hi)` under another name
  ([`ball_from_interval_1`](../reference/ball_from_interval_1.md),
  [`ball_from_interval_2`](../reference/ball_from_interval_2.md)): a canonical ball, by the first
  case that applies the whole line for a NaN bound or the same infinity twice, the empty set when
  $lo > hi$, the whole line when a bound is infinite (a ball cannot be a half-line), and for finite
  $lo \le hi$ a finite ball that **contains** $[lo, hi]$. Its center is the exact midpoint
  $(lo + hi)/2$ only for two limbs and only when $lo/2$ and $hi/2$ are numbers of `T`, and its
  radius is then the smallest of `T` for that center, as above; for two limbs with a halving that is
  not exact only the containment is claimed; for one limb the center is a number of `T` between the
  bounds within $u\lvert m\rvert + \eta$ of the midpoint $m$, with the smallest radius of `T` for
  it.

An interval also takes two numbers of $k$ limbs as bounds, and a ball of one limb two numbers of one
limb; `Ball<T, 2>::from_bounds` takes two values of `T` only, since no kernel makes a ball of two
bounds of two limbs (`Ball<T, 2>(Interval<T, 2>(lo, hi))` composes two kernels, each with its
claim). The older spellings, `Interval(lo, hi)` and `Ball::from_interval(lo, hi)`, remain.

## One radius for many centers

A `BallVector` keeps one radius for all its entries. Each operation computes the $N$ centers with one
kernel per entry and the radius once, from the largest magnitude among the entries, so the radius is
as wide as the widest entry needs, and the narrower entries get it too:

```cpp
--8<-- "docs/examples/cpp/concepts_enclosures.cpp:vector"
```

```text
--8<-- "docs/examples/cpp/concepts_enclosures.txt:16:20"
```

The entry 1 would have a radius of about $2^{-53}$ as a ball of its own; in the ball vector it has
the radius of the entry $10^6$, about $2^{-33}$. That the one radius of a sum, a difference or a
scaling equals the largest of the radii the entrywise `Ball` operations give is what the loops
compute and what the tests find in every case they compare, and it is not claimed: what is claimed
is containment, when the result is finite, and that halving or scaling by a power of two is exact
when nothing underflows ([Ball vectors](../reference/ball_vector.md#the-operations)).

**What it costs next to $N$ balls**, measured: one radius pays from about 16 entries. A sum, a
difference, a scaling or an `axpy` of a `BallVector` of 16 entries is 2 to 4 times faster than the
same on 16 balls on an AMD Zen 2 (AVX2, four lanes) and 1.6 to 2.7 times on an Apple M3 (two lanes),
of 64 entries 3.3 to 6.2 and 1.7 to 2.6 times, in 0.53 to 0.75 of the bytes; at 4 entries it is no
faster, the check of the environment at entry and the operations of the radius being then a large
part of the call (measured on 2026-11-22; on 2026-11-23 the report of the check moved out of line,
and what the check costs a short ball vector was measured again:
[question 14](../developer/results/bench-milestone2.md#14-short-arrays-and-the-check-at-entry)).
The width is the price: where every entry has the same radius nothing is lost,
and where the radii differ the one radius is the widest entry's, 1 to 2 times the largest radius the
balls would have after a sum, 2.4 to 118 times after a product of polynomials, and up to
$2 \times 10^6$ times the median one
([Benchmarks, Milestone 2](../developer/results/bench-milestone2.md#18-one-radius-for-many-centers)).
`kairn/ball_vector.hpp`, not included by `kairn/kairn.hpp`, costs a file 1.3 to 1.7 s to compile on
that Zen 2 and 0.5 to 0.7 s on the M3, against 0.5 to 0.7 and 0.2 to 0.3 s for `kairn/kairn.hpp`
alone ([Compile time](../reference/ball_vector.md#compile-time),
[Benchmarks](../developer/results/bench-milestone2.md#19-compile-time-of-the-functions-on-arrays-and-the-ball-vectors)).

## Which to use

Each line rests on a statement or a measurement above.

- **If your sets are wide**, such as the domain of a search, or unbounded on one side, use
  **`Interval`**: a ball cannot be a half-line (an unbounded ball is the whole line), and a product of
  wide balls covers more than that of intervals (the example above; on wide sets the intervals were
  9.4 times the exact range and the balls 10.5 times).
- **If you want the tightest bounds of `T`** for each sum and product, use **`Interval<T, 1>`**: its
  bounds are the exact ones rounded outward (in the underflow range a product's bound may be one number
  of `T` further).
- **If your values are known to within small errors**, such as results of a long computation on
  data with rounding errors, use **`Ball`**: an interval costs 2.3 to 31 times as much per operation in
  a loop, and on narrow sets it was no narrower (at a point, with one limb, the interval was the
  narrower one).
- **If you need more digits than `T` has**, use **`Ball<T, 2>`**: an interval of two limbs costs 3.5
  to 6.3 times as much for a sum and 18 to 31 times for a product, and was as tight.
- **If you need exact answers to comparisons with two limbs**, use **`Interval<T, 2>`**: those of a ball
  of two limbs are only certain.
- **If you hold $N$ values whose errors are of the same size**, such as the coefficients of a
  polynomial in the Bernstein basis, a **`BallVector`** computes one radius instead of $N$; if their
  errors differ much in size, hold them as **$N$ `Ball`s**, since every entry of a `BallVector` gets the
  widest radius.
- **If you cannot tell in advance**, write the algorithm once over the shared interface, as above,
  and run it on both.

The [tutorial on ball vectors](../tutorials/ball-vectors.md) subdivides and multiplies polynomials
held as `BallVector`s.
