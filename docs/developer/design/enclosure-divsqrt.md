# Division and square root of an interval: design (stage S3)

This page is the design of the division, the reciprocal, the reverse product (`mul_rev_to_pair`)
and the square root of the enclosures, stage S3 of
[the plan](operation-list-plan.md#stages): the semantics, the kernels, their claims and proofs,
how the oracle judges them, the C++ interface, and the choices made. Notation is that of
[Numbers](phase0/numbers.md): $p$ the precision, $u = 2^{-p}$, $\eta = 2^{q_{\min}}$ the smallest
positive subnormal number, $\Omega$ the greatest finite number, $2^{e_{\max}}$ the overflow
threshold, RN, RD and RU the roundings to nearest even, down and up. $T = 2^{2p}\eta = \eta/u^2$:
$2^{-968}$ for `double`, $2^{-101}$ for `float`.

**State (version 0.14.0).** Built, proved and tested for `Interval<T, 1>`, and for `Ball<T, 1>`
through its interval: the kernels `interval_div_1` and `interval_sqrt_1`, their theorems
(`proofs/theories/IeeeIntervalDiv1.v`, `proofs/theories/IeeeIntervalSqrt1.v`), the oracle's
vocabulary for them, and the public operations below. **Not built**: the division and the square
root of `Interval<T, 2>` and `Ball<T, 2>` (the default types), and of the round-up intervals of one
and two limbs; the operations of the plan that come after them in S3 (`pown`, `hypot`, `rsqrt`,
`cbrt`, `fma`). The operations of two limbs stop the compilation with a message that says so.
[What is left](#what-is-left) says what each needs.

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

## Composed operations: proved parts, argued whole

- `recip(Y)` is `Interval(1) / Y`: the theorem of the division with $X = [1, 1]$ (and 1 is at
  least $T$, so the bounds are the directed roundings exactly).
- `X / a` and `a / Y` are quotients by and of `Interval(a)`, the theorem of the constructor and
  that of the division.
- `mul_rev_to_pair(B, C)`: one or two divisions, each proved; that their union contains the set
  is an argument (a solution $x$ with $b \ne 0$ is $c / b$ with $b$ in $B$, and in one of
  $[b_l, 0]$, $[0, b_u]$ when 0 is inside $B$; with $b = 0$, $c = 0$ and every $x$ is one), tested
  case by case (tests/api/interval_div.cpp), **not one theorem**. The two parts are kept apart even
  when the outward roundings make them touch at 0 (a choice of the work).
- `Ball<T, 1>`: `X / Y`, `recip(Y)` and `sqrt(X)` go through the interval of the ball, the proved
  kernel, and the ball of the result: containment by composition of proved kernels, as `sqr` of a
  ball, not one statement.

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
- api.interval_div: every case of the [semantics](#semantics) written out, every public form.
- api.oracle: the public forms through the oracle, as for every kernel.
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
4. The operations of two limbs are refused at compile time with a message, rather than computed
   through one limb.

## What is left

- `Interval<T, 2>` and `Ball<T, 2>`: a directed quotient and root of two limbs. The two-limb
  number's quotient (`div_2_2`, within about $3.6u^2$) is not directed: an enclosure needs either
  a widening by its proved bound (two limbs, the bound of [divsqrt.md](divsqrt.md)) with a proof
  that composes the claims of `div_2_2` with the interval's, or an exact remainder test of two
  limbs. Neither is written; the plan estimates 4 to 7 agent-days for the ball and 1 to 2 for the
  interval through it.
- The round-up intervals of one and two limbs: their division and root are computed under the
  rounding mode upward, so the one-limb operations are the IEEE operations themselves; they need
  the IR operations of a division and a root rounded upward, their models and their kernels. The
  two-limb residual division is the larger part (the probe measured it at 19 to 29 times the
  product).
- `pown`, `hypot`, `rsqrt`, `cbrt`, `fma` of the enclosures (S3's second half), which need the
  number-level kernels of S2.
