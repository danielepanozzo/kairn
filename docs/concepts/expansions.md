# Numbers of several limbs

A `double` holds 53 significant bits. When a computation needs more, because a sum cancels or
because a result is wanted to more digits, Kairn stores a number as the exact, unevaluated sum of
two `double`s (or two `float`s): `kairn::Expansion<T, 2>`, a *floating-point expansion*, also
called a double-word or double-double number. Each of the two numbers is a *limb*. Arithmetic on
such numbers is a short, fixed sequence of ordinary operations of `T`, which computes the rounding
errors of the main operations exactly (with *error-free transformations* such as TwoSum) and carries
them in the second limb. This page says what such a number is, what
"normalized" means and why it matters, what the operators return when a value overflows or is
not a number, and what the quotient and the square root guarantee.

## An example to check by hand

$1 + 2^{-60}$ is not a `double`: written in binary it is a 1, then 59 zeros, then a 1, which needs
61 significant bits. The sum of two `double`s rounds it to 1. Two limbs keep it:

```cpp
--8<-- "docs/examples/cpp/concepts_expansions.cpp:limbs"
```

The program prints the limbs in hexadecimal, where $2^{-60}$ is `0x1p-60`:

```text
--8<-- "docs/examples/cpp/concepts_expansions.txt::2"
```

The first limb is 1 and the second is $2^{-60}$, and their sum, in exact arithmetic, is the number.
The sum of the `Expansion` and the `double` is the operation `x + a` of a two-limb number and a
limb, whose result is claimed to be within $2u^2\lvert x + a\rvert$ of the exact sum, with
$u = 2^{-53}$ ([`add_2_1_full`](../reference/add_2_1_full.md)). Here the exact sum fits in two
limbs, and the result is that sum: the program checks it.

The whole program is
[`docs/examples/cpp/concepts_expansions.cpp`](https://github.com/danielepanozzo/kairn/blob/main/docs/examples/cpp/concepts_expansions.cpp);
ctest builds and runs it, checks the values it prints, and compares its output with the text on
this page (`api.example.concepts_expansions`).

## Normalized numbers

A pair of `double`s can stand for the same value in more than one way: $1 + 2^{-60}$ is also
$(1 + 2^{-52}) + (2^{-60} - 2^{-52})$. Kairn allows only one of them. A two-limb number
$x = x_0 + x_1$ is **normalized** when adding the second limb to the first and rounding to nearest
gives the first back:

$$x_0 = \mathrm{RN}(x_0 + x_1).$$

In words: the second limb is at most half a unit in the last place of the first, so it is too small
to change the first limb when the two are added, and the first limb is the value rounded to the
nearest `double` ([Numbers](../developer/design/phase0/numbers.md#the-normalization-invariant)).
For two limbs this fixes the representation: a value has one normalized pair, up to the signs of
zero limbs. For example, $1 + 2^{-53}$ lies exactly halfway between 1 and the next `double`,
$1 + 2^{-52}$; rounding to nearest breaks the tie toward the even one, 1, so of these two pairs with
that value only the first is normalized:

```cpp
--8<-- "docs/examples/cpp/concepts_expansions.cpp:normalized"
```

```text
--8<-- "docs/examples/cpp/concepts_expansions.txt:3:4"
```

Why it matters:

- **Every guarantee assumes it.** Each operation's proved statement requires normalized operands
  and gives a normalized result whenever the result is finite (each kernel's page in the
  [reference](../reference/index.md) lists it under "Requires"). Every constructor and operator
  returns such numbers, so a program that builds its numbers with them never sees another kind.
- **The leading limb is the value rounded to `T`.** `kairn::to_nearest(x)` is that rounding
  ([`to_nearest_2`](../reference/to_nearest_2.md)), and the sign of the value is the sign of the
  leading limb.
- **It is checked where a program could break it.** A program that writes the limbs itself, through
  `Expansion<T, 2>::from_limbs(p)`, gets a check in a build with checks (the default without
  `NDEBUG`), which stops the program on a pair that is not canonical (below);
  `from_limbs_unchecked(p)` and writing `x.limb[i]` directly are not checked. In a build with checks
  every operator checks its operands too; without them, an operation on a pair that is not
  normalized has no undefined behavior, and no guarantee for its result
  ([Troubleshooting](../getting-started/index.md#when-a-check-of-a-build-without-ndebug-fails)).
  `kairn::is_normalized(x)` tests a pair, exactly.

A number is **canonical** when it is finite and normalized, or one of the three values that stand
for something that is not a finite number: $(+\infty, 0)$, $(-\infty, 0)$ and
$(\mathrm{NaN}, \mathrm{NaN})$. Every operator requires canonical operands and returns canonical
results ([What holds today](../getting-started/guarantees.md)).

## One limb and two

`Expansion<T, 1>` is a value of `T` with Kairn's interface: every value of `T` is a one-limb number,
and each of its operations is the IEEE 754 operation of `T`. It is there so that code written for
k-numbers can run at the precision of `T`, and its operations are meant to cost what those of `T`
cost: the test `api.k1.zero_cost` finds the same machine instructions as for `T`, or fewer, in the
loops it compiles, with the exceptions that [One limb](../getting-started/guarantees.md#one-limb)
lists (under Clang's default contraction a product followed by a sum is fused for `double` and not
for `Expansion<double, 1>`; MSVC does not vectorize a loop over the wrapper).

`Expansion<T, 2>` has $2p$ significant bits, 106 for `double` and 48 for `float`, where its value is
large enough for the second limb not to fall into the subnormal range
([Precision and magnitude](precision.md)). Each of its operations is a short, fixed sequence of
operations of `T`, listed on its reference page: the sum of two two-limb numbers has twenty, the
product nine ([`add_2_2`](../reference/add_2_2.md), [`mul_2_2`](../reference/mul_2_2.md)). Measured
on three machines with five compilers, a two-limb sum `x + y` took 5.1 to 10.4 ns per step of a
chain of dependent sums, and 1.5 to 4.4 ns per operation in a loop of independent ones, where the
processor overlaps them; a `double` addition took 0.29 to 0.80 ns per step of a chain, a figure that
the page explains is below the latency of one addition
([Benchmarks, Milestone 1](../developer/results/bench-milestone1.md#3-the-cost-of-a-ball-operation),
the table "In absolute terms").

An operand of type `T` next to a two-limb number is a limb, and has operations of its own:
`x + a`, `x - a`, `a - x` and `x * a`, shorter than the operations of two two-limb numbers (eleven
operations of `T` for `x + a`, [`add_2_1`](../reference/add_2_1.md)), with bounds of their own:
`x + a` is within $2u^2\lvert x + a\rvert$, where `x + y` is within
$\frac{3u^2}{1-4u}\lvert x + y\rvert$ ([What holds today](../getting-started/guarantees.md#the-operations)
has the table). An `Expansion<T, 1>` next to an `Expansion<T, 2>` is the same: its limb.

## Overflow, infinities and NaN

The operators of two limbs return what `T` would return: an overflow gives an infinity with the
sign of the exact result, as $(\pm\infty, 0)$, and an operation with an infinite or NaN operand
gives the canonical form of the operation of `T` on the leading limbs:

```cpp
--8<-- "docs/examples/cpp/concepts_expansions.cpp:special"
```

```text
--8<-- "docs/examples/cpp/concepts_expansions.txt:5:7"
```

This is proved, in a model of IEEE 754 with overflow, as five statements about the result $w$ of
every arithmetic operator of two limbs, for canonical operands ([What holds today](../getting-started/guarantees.md#overflow-and-non-finite-values),
F1 to F5): $w$ is canonical; if its leading limb is finite, every operand was finite and $w$ is
normalized and within the operation's bound, so that an overflow inside the computation can never
give a finite wrong result; it is finite when the operands are below a stated threshold (a quarter
of the overflow threshold for sums, $2^{1022}$ for `double`; [Precision and magnitude](precision.md)
has the others); if every operand is finite and $w$ is not, $w$ is $(\pm\infty, 0)$; and with an
operand that is not finite, $w$ is what `T` gives ($+\infty + 1 = +\infty$,
$\infty - \infty = \mathrm{NaN}$, $0 \cdot \infty = \mathrm{NaN}$; which NaN is not specified). A
program tests a result with `kairn::isfinite(x)`, which reads the leading limb.

**`kairn::finite::`** is the same arithmetic without the step that makes infinities and NaN
canonical: `add`, `sub`, `mul`, `div`, `recip`, `sqrt`, `add_fast` and `ldexp`, on the same
operands as the operators (and a nonzero divisor for `div` and `recip`, a positive operand for
`sqrt`; [below](#division-and-square-root)).
Each is the operation's *core*, and its contract is the core's: either the leading limb of the
result is not finite, or the result is normalized and within its bound. Which pattern of
non-finite limbs comes out is not specified (it may be $(+\infty, \mathrm{NaN})$), so such a result
is not canonical and must be tested with `kairn::isfinite` before it is given to an operator. For one
limb the functions are the operators themselves. The step they leave out costs little in a chain of
dependent operations and more in a loop of independent ones: the operators took 0.94 to 1.07 times
as long as the cores in a chain, and 1.08 to 2.60 times as long in a loop, most where the compiler
vectorized the core's loop and not the operator's
([Benchmarks, Milestone 1](../developer/results/bench-milestone1.md#2-the-fix-up-for-non-finite-results)).
`kairn::finite::` is for code that knows its values stay finite and wants those operations back.

## Exact operations

Some operations of a number give a number of its own type exactly, with no error bound:

- `kairn::floor(x)`, `ceil(x)`, `trunc(x)`: the integer below $x$, above it, and toward zero;
  `kairn::round(x)` the nearest integer with ties away from zero, as `std::round`, and
  `kairn::roundeven(x)` with ties to even, as C23's `roundeven`. Every number of `T` from
  $2^{p-1}$ up is an integer, so of one limb these round only below it; of two, the result is a
  canonical pair, and the statements of `floor`, `ceil`, `round` and `roundeven` are for formats
  with $2p < e_{\max}$, which `float` and `double` are: in a narrower format the integer next to
  $\pm\Omega$ can lie beyond the largest pair.
- `kairn::min(x, y)` and `kairn::max(x, y)`: IEEE 754's minimum and maximum, a NaN when either
  operand is one. This differs from `std::fmin` and `std::fmax`, which return the other operand,
  and from `std::min`, whose answer depends on the order of the operands; for two limbs the result
  is one of the operands, its limbs unchanged.
- `kairn::sign(x)`, $-1$, $0$ or $+1$ ($0$ for a NaN), and `x <=> y`, a `std::partial_ordering`,
  unordered when an operand is a NaN: from the proved comparisons.
- `kairn::square(x)` is not exact: of one limb it is `x * x`, with the product's bound; of two it
  has a kernel of its own, [`sqr_2_full`](../reference/sqr_2_full.md), the product's listing with
  its two cross products one fused operation on $2x_1$ and $x_1^2$ left out, so one rounding below
  the leading product where `x * x` has four: $|w - x^2| \le 3u^2x^2 + \eta$ (the product's
  $4u^2x^2 + \tfrac32\eta$), finite when $x^2 \le 2^{e_{\max}-1}$, as `x * x`, and not `constexpr`.

The roundings, the minimum and the maximum are generated from descriptions and proved exact in
the model of IEEE 754, for every binary format from two bits of precision (one for the minimum and
the maximum), non-finite operands included
([Roundings to an integer, minimum and maximum](../reference/index.md#roundings-to-an-integer-minimum-and-maximum));
`std::numeric_limits<kairn::Expansion<T, 2>>` gives the properties of the type, `digits` $2p$
(106 for `double`), the largest pair, and the smallest power of two from which every number of
$2p$ bits is a pair, written in the header from the definition of a canonical pair.

## Division and square root

Two limbs also divide and take square roots: `x / y`, `x / a` and `a / y` (with `a` a `T` or an
`Expansion<T, 1>`), `x /= y` and `x /= a`, `kairn::recip(y)` for $1/y$, and `kairn::sqrt(x)`:

```cpp
--8<-- "docs/examples/cpp/concepts_expansions.cpp:divsqrt"
```

```text
--8<-- "docs/examples/cpp/concepts_expansions.txt:8:12"
```

`kairn::sqrt` is found by argument-dependent lookup, the way generic code calls a square root:
after `using std::sqrt;`, `sqrt(x)` calls `kairn::sqrt` for a two-limb `x` and `std::sqrt` for a
`double`, which Kairn leaves alone. One limb has neither operation: a program divides the values of
`T` and calls `std::sqrt` on them.

**The bounds** are the published ones of the algorithms the operations use, proved again in a
format with subnormal numbers ([What holds today](../getting-started/guarantees.md#the-operations)
has the table; [the design](../developer/design/divsqrt.md) the algorithms):

- `x / y`, `a / y` and `recip(y)`: within $(15 + 56u)\,u^2$ of the exact quotient, relatively,
  about $15u^2$ (Joldes, Muller and Popescu's DWDivDW2);
- `x / a`: within $3u^2$ (their DWDivFP3);
- `sqrt(x)`: within $\frac{25}{8}u^2$ (Lefèvre, Louvet, Muller, Picot and Rideau's SQRTDWtoDW).

Over $10^6$ random operands of each kernel in `double` and in `float`, the largest errors observed
were $7.5u^2$ for `x / y` and $4.9u^2$ for `a / y`, half their bound or less, and $2.9u^2$ for
`x / a`, close to its $3u^2$; $2.7u^2$ for the square root, but a search for hard cases found
$3.1249999999993u^2$ in `double`, just below $\frac{25}{8} = 3.125$: that bound cannot be made much
smaller
([Benchmarks, division and square root](../developer/results/bench-divsqrt.md#the-errors)).

Each bound also has two **absolute terms**, which matter only for tiny numbers. The first is
$\eta$, the smallest positive subnormal number ($2^{-1074}$ for `double`), as for the other
operations ([Precision and magnitude](precision.md)). The second is new: $2\eta/\lvert y_0\rvert$
for a quotient ($y_0$ the leading limb of the divisor, or $a$), $\frac12\eta/\sqrt{x_0}$ for a square
root. Inside each algorithm a remainder is computed whose own rounding error is lost when it falls
below $\eta$, and the last step divides that error by the divisor. Relative to the result, the term
is about $\eta/\lvert x\rvert$, $x$ the dividend or the operand of the square root: it exceeds the
relative bound only when $\lvert x\rvert$ is below about $2^{-968}$ for `double` and $2^{-101}$ for
`float`. Above, the bound is the relative one plus $\eta$. `kairn::traits` gives the three
constants of each bound (`tiny_den` is the factor of $\eta/\lvert y_0\rvert$; [How to read a reference
page](../reference/reading.md#notation)).

**Special values** are those of the IEEE 754 operation of `T` on the leading limbs, made canonical:
a nonzero finite number divided by $\pm 0$ gives $(\pm\infty, 0)$ with the sign that `T` gives
($1/(-0) = -\infty$); $0/0$ and $\infty/\infty$ give $(\mathrm{NaN}, \mathrm{NaN})$; a finite
number divided by an infinity gives a zero; $\sqrt{-0} = -0$, the square root of a negative number
or of $-\infty$ is $(\mathrm{NaN}, \mathrm{NaN})$, that of $+\infty$ is $(+\infty, 0)$.

**An infinity for a finite quotient.** A quotient is finite whenever the dividend and the quotient
are at most $2^{1023}$ in magnitude for `double` ($2^{127}$ for `float`), half the overflow
threshold. Above that, a quotient that would fit may come out as an infinity, with the sign of the
exact quotient: inside the algorithm, a product of the divisor and the first quotient can round
above the largest number. The tests found such cases in small formats only; `double` and `float`
are not known to have one. The square root of a finite positive number is always finite.

**The cost.** In loops of independent operations, `x / y` took 1.5 to 2.4 times as long as a
product `x * y` (`a / y` and `recip(y)` about as long as `x / y`), `x / a` 1.1 to 1.7 times, and
`sqrt(x)` 0.9 to 1.8 times, on the two machines measured, in scalar code and with `Packed`
([Benchmarks, division and square root](../developer/results/bench-divsqrt.md)).

## Where to go next

- [Precision and magnitude](precision.md): how many bits a number has at each magnitude, and the
  error bound of each operation.
- [What "correct" means here](correctness.md): what a bound such as $2u^2\lvert x + a\rvert$
  promises, and how it is established.
- [Accurate sums and dot products](../tutorials/accurate-sums.md): two limbs at work on a sum that
  `double` gets entirely wrong.
