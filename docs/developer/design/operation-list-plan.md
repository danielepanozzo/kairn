# The operations of a reference interval library: plan and state

This page is the plan for bringing the operations of a reference interval library to Kairn's types,
where it stands, and what was decided, written so that the work can be resumed from here. It
gathers the plan made when the work was asked for (2026-12-14), the findings of the feasibility
probe that calibrated it (stage S0), the owner's decisions of 2026-12-14 to 2026-12-16, and the
state after version 0.11.0, which lands the first stage, version 0.12.0, which lands the proved
sum and difference of the four-limb number ([below](#the-four-limb-number)), and version 0.13.0,
which lands the proved division, reciprocal and square root of the two-limb number, the first part
of stage S2 ([below](#the-division-and-the-square-root-of-two-limbs)). The README's
[Milestones](https://github.com/danielepanozzo/kairn/blob/main/README.md#milestones) list carries the
same work as a short checklist; the [plan](phase0/plan.md#milestones) has its row, and the
[decisions log](phase0/decisions.md#decisions-log) its decisions. **The work is paused** after the
batch that lands stage S1, the proved sum and difference of the four-limb number and the division and
square root of the two-limb number (the owner's decision of 2026-12-15); nothing beyond that batch
has started.

Notation is that of [Numbers](phase0/numbers.md): $p$ the precision, $u = 2^{-p}$, $\eta$ the
smallest positive subnormal number, $e_{\max}$ the exponent of the overflow threshold. Estimates are
in agent-days, the unit of the repository's other plans (one run of the work from its description to
a landed branch), and are ranges: guesses calibrated on earlier stages, not measurements.

## The reference library

The owner's request, on 2026-12-14: "I want the 2-limb and 4-limb number type to support all
operations supported here: https://gitlab.com/minimize-solve/tight".

**TIGHT** ([gitlab.com/minimize-solve/tight](https://gitlab.com/minimize-solve/tight); the paper:
F. Sichetti, M. Attene, E. Puppo, *TIGHT Intervals for Provably Correct Geometric Computation*,
STAG 2025, doi:10.2312/stag.20251319) is an interval library of one type: an interval whose two
bounds are single `double`s, computed with the processor's rounding mode set upward for the whole
program, with a build that claims conformance to IEEE Std 1788-2015; its elementary functions are
CORE-MATH's correctly rounded `double` functions evaluated at the bounds. It has no `float`, no type
of several limbs, no GPU code and no functions on arrays besides four reductions. So the request is
read as **its list of operations on Kairn's types**; its claims of "tightest" results are notions of
one limb that have no counterpart at two and four limbs, where Kairn states its own bounds.

**License: GPL-3.0.** Kairn is MIT, and takes **no code, table, comment, test or test datum** from
it. What is used is the list of its operations, whose names are those of IEEE Std 1788-2015 and of
C's `<math.h>`, and the published algorithms, each cited to its original source. **Contributors who
write code for this work do not read its source**; the inventory below is all that is needed of it.
Its references entry is in [References](phase0/references.md#tight).

## Inventory

TIGHT's public operations, about 160 names in 15 groups, and where each group goes in this plan.

| Group | Operations | In this plan |
|---|---|---|
| Construction and access | from a `double`, from two bounds, from text, from a rational; `inf`, `sup`; the constants $\pi$, $\pi/2$, $3\pi/2$, $2\pi$; the whole line, the empty set | text and constants: S4; the rest exists |
| Arithmetic | `+`, `-`, `*`, `/` (with a `double` on either side), negation, the compound assignments, `sqr`, `recip`, `abs`, `sqrt`, `min`, `max`, `fma` | `sqr`, `abs`, `min`, `max`: S1; division, `recip`, `sqrt`, `fma`: S2 (numbers), S3 (sets) |
| Integer functions | `sign`, `ceil`, `floor`, `trunc`, `roundTiesToEven`, `roundTiesToAway` | S1 |
| Cancellative operations | `cancelMinus`, `cancelPlus` | one limb: S1; two limbs: open |
| Two-output division | `mulRevToPair` | S3 |
| Elementary functions and roots (38) | `sin`, `cos`, `tan`, `asin`, `acos`, `atan`, `sinpi`, `cospi`, `tanpi`, `asinpi`, `acospi`, `atanpi`, `sinh`, `cosh`, `tanh`, `asinh`, `acosh`, `atanh`, `exp`, `exp2`, `exp10`, `expm1`, `exp2m1`, `exp10m1`, `log`, `log2`, `log10`, `log1p`, `log2p1`, `log10p1`, `rsqrt`, `cbrt`, `erf`, `erfc`, `pow`, `pown`, `hypot`, `atan2` | the roots, `pown` and `hypot`: S2 and S3; the others: S5 (two limbs), S6 (four limbs) |
| Reverse mode (12) | `sqrRev`, `absRev`, `coshRev`, `pownRev`, `sinRev`, `cosRev`, `tanRev`, `mulRev`, `powRev1`, `powRev2`, `atan2Rev1`, `atan2Rev2` | optional, last (S7) |
| Numeric functions | `wid`, `mid`, `rad`, `mag`, `mig`, membership, conversion to `double` | `wid`, `mag`, `mig`: S1; the rest exists |
| Boolean functions | `isEmpty`, `isEntire`, `isCommonInterval`, `isSingleton`, `equal`, `subset`, `interior`, `disjoint`, `less`, `strictLess`, `precedes`, `strictPrecedes`, comparisons with a `double` | S1 for those that were missing |
| Set operations | intersection, convex hull | exist |
| Decorations | the decorated interval and its five decorations | excluded |
| Exceptions and operand checks | sticky flags and their functions | excluded |
| Text and interchange | output to text (nearest, exact, decimal outward), the interchange encoding | text: S4; the interchange encoding: excluded |
| Reductions | `sum`, `dot`, `sumAbs`, `sumSquare` on arrays of `double` | `sum`, `dot` exist; `sumAbs`, `sumSquare`: S1 |
| Environment | setting the rounding mode for the program | not applicable: the default types never change the mode, the round-up types use scopes |

Not in TIGHT, for comparison: `std::numeric_limits`, functions on arrays beyond the four
reductions, GPU code, `constexpr`, `ldexp`, stream input, `float` bounds, any type of several limbs.

## Two tracks

- **Numbers** (`Expansion<T, 2>`, the experimental `Expansion<T, 4>`): each algebraic operation
  gets Kairn's usual a-priori bound, $\lvert z - v\rvert \le c\,u^k\lvert v\rvert + t\eta$, with a
  normalized result and IEEE-like special values, **proved** at two limbs from published proofs
  (division: Joldes, Muller and Popescu, ACM TOMS 44(2), 2017, with the Rocq proofs of Muller and
  Rideau, ACM TOMS 48(1), 2022; square root: Lefèvre, Louvet, Muller, Picot and Rideau, ACM TOMS
  49(1), 2023), carried to gradual underflow and to the IEEE layer; at four limbs tested until the
  four-limb arithmetic is proved. The elementary functions of the numbers are **tested and marked
  unverified** (the owner's decision of 2026-12-14).
- **Enclosures** (`Interval<T, 2>`, `Ball<T, 2>`, the round-up intervals of two and four limbs):
  each operation gets **proved containment**, every special case included, by composition of kernels
  that are already proved plus, for the elementary functions, one certified bound of a polynomial
  approximation (argument reduction by an exact identity with constants held as proved enclosures;
  the polynomial evaluated by interval Horner; the approximation error added as an interval, its
  bound certified in Rocq with CoqInterval). No rounding-error analysis per function, and the proofs
  work for every number of limbs that has proved interval kernels, which includes the round-up
  interval of four limbs. Division and square root of enclosures by a residual: for any approximation
  $\tilde q$, $x/y = \tilde q + (x - \tilde q y)/y$, the residual computed with proved interval
  operations. Width bounds only where they come cheaply.

## Stages

| Stage | Delivers | Version | State |
|---|---|---|---|
| S0, the probe | division and square root on the numbers and the enclosures, `exp` on the enclosures by composition, its certificates; a calibrated cost | none: `experiments/t1-s0/` on the branch [`t1-s0-probe`](https://github.com/danielepanozzo/kairn/tree/t1-s0-probe/experiments/t1-s0) | done, 2026-12-14 ([findings](#the-probes-findings)) |
| S1, the exact operations | on numbers, arrays, intervals, balls and the round-up intervals: the operations that do not approximate ([below](#what-stage-s1-delivered)) | 0.11.0 | landed |
| S2, the algebraic operations of the numbers | `Expansion<T, 2>` proved: division by a two-limb number and by a `T`, a `T` divided by a two-limb number, the reciprocal, the square root; then `rsqrt`, `hypot`, `pown`, `cbrt` and `fma`; `Expansion<T, 4>` tested | division, reciprocal and square root of two limbs: 0.13.0 | the first part landed ([below](#the-division-and-the-square-root-of-two-limbs)); the rest to do |
| S3, the algebraic operations of the enclosures | on `Interval<T, 2>`, `Ball<T, 2>` and the round-up intervals of two and four limbs: division with every case of IEEE 1788 (a divisor containing zero, half-lines, the empty set), `recip`, `sqrt`, `rsqrt`, `cbrt`, `hypot`, `pown`, `fma`, `mulRevToPair`; containment proved; the one-limb directed division and root in the IEEE model; compositions in the generator | division, `recip`, `sqrt` and `mulRevToPair` of one limb: 0.14.0 | the one-limb part landed ([below](#the-division-and-the-square-root-of-one-limb-enclosures)); two limbs and the round-up intervals to do |
| S4, text and constants | exact hexadecimal text, proved; decimal input and output, tested; for numbers (nearest) and enclosures (outward), two and four limbs; `operator<<`, `to_chars`, `from_chars`, IEEE 1788 literals, rationals of any length; the constants $\pi$, $\pi/2$, $3\pi/2$, $2\pi$, $\ln 2$, $\ln 10$, $e$ as numbers and enclosures | later | to do |
| S5, elementary functions at two limbs | the 38 functions on `Interval<T, 2>`, `Ball<T, 2>` and the round-up `Interval<T, 2>` with containment proved, on `Expansion<T, 2>` tested and marked unverified; by families: exp, log, trigonometric, inverse trigonometric and `atan2`, hyperbolic and inverse hyperbolic, `pow`, `erf` and `erfc`; `double` limbs first, then `float` | later | to do |
| S6, elementary functions at four limbs | the same on the round-up `Interval<T, 4>` with containment proved and on `Expansion<T, 4>` tested; `double` first, then `float` | later | to do |
| S7, reverse mode | the 12 reverse functions on the intervals, tested, then containment proved | optional, last | to do |
| S8, decorations, exception flags, the interchange encoding | — | — | excluded by the owner's decision |

**The four-limb number's own proofs** run beside the stages: its sum and difference are proved, in
0.12.0 ([below](#the-four-limb-number)); its product and square follow, then the four-limb forms of
the stages' number operations.

## What stage S1 delivered

Version 0.11.0 (`include/kairn/version.hpp` has the full entry):

- **Numbers of one and two limbs**: `floor`, `ceil`, `trunc`, `round`, `roundeven`, `min` and `max`
  (IEEE 754-2019's minimum and maximum), 14 kernels proved exact in the model of IEEE 754; `sign`
  and `<=>` through the proved comparisons; `kairn::square` of two limbs through a kernel of its own,
  $\lvert w - x^2\rvert \le 3u^2x^2 + \eta$, proved; the classification functions and
  `std::numeric_limits`, written by hand and not machine-checked.
- **Arrays**: `sum_abs` (proved folds) and `sum_square` (the dot product of an array with itself).
- **Intervals of one and two limbs**: `abs`, `min`, `max`, the roundings, `sqr`, `width()`,
  `magnitude()`, `mignitude()`, `is_singleton()`, `is_common()`, IEEE 1788's `less`, `strictLess`,
  `precedes` and `strictPrecedes`, and the cancellative difference and sum of one limb: 37 kernels
  proved; IEEE 1788's names in `kairn::ieee1788`. **Balls**: `abs`, `min`, `max`, `sqr` and the
  roundings, through the interval of the ball.
- **The round-up interval of one limb**: the same functions, tests and relations but the
  cancellative ones, 18 kernels proved. **The round-up intervals of two and four limbs**: `abs`,
  `min`, `max`, `less`, `strictLess` and `is_common()`, 6 kernels each, proved; their other
  operations of the stage fail to compile with a message. The round-up interval of any number of
  limbs has none of the stage's operations: it gets an operation only where it comes for free.
- **The experimental `Expansion<T, 4>`**: the same exact operations, written by hand and tested,
  NOT VERIFIED (and still so in 0.12.0, which proves the header's sum and difference only).

## The four-limb number

Version 0.12.0 lands the proved sum and difference of the experimental `Expansion<T, 4>`
(`include/kairn/version.hpp` has the full entry; the [proofs
page](../../proofs/index.md#the-four-limb-sum) says how; `experiments/expansion4/README.md`,
sections 10 and 11, has the steps E2 to E4b with what each cost).

- **What is proved.** For the kernels `add_4_4` and `sub_4_4`, in Rocq, for every binary format of
  at least 18 bits of precision (`float` and `double`), rounding to nearest with gradual underflow:
  for normalized operands the result is normalized and $\lvert z - (x \pm y)\rvert \le
  \frac{16}{1-2u}u^4\lvert x \pm y\rvert$ (`Add44.v`); in the IEEE model, when the four limbs of the
  result are finite, so is every operation of the kernel and the bound holds, and the result is
  finite when the leading limbs of the operands are at most $2^{e_{\max}-2}$ (`IeeeAdd44.v`). Their
  status in `gen/claims.json` is proved; the header is PARTLY VERIFIED: its product, its square and
  its operations written by hand are not.
- **The route: certificates.** Each value of the network is abstracted to a few integers (sign,
  exponents, whether a power of two); what rounding, TwoSum and Fast2Sum say becomes clauses over
  them, each proved sound; the bound follows from 21 facts, each refuted by a certificate that a
  solver outside Rocq finds and a checker proved sound checks. The certificates are committed in a
  compact form, 21 files of `proofs/theories/certs/` (12.9 MB); Rocq's virtual machine decodes and
  checks each one in one computation, 1,358 s of processor time in all (*measured*).
  `experiments/expansion4/cpp/run_e3.sh --check` makes them again and compares.
- **The trusted base.** For these two kernels alone, beside Rocq's kernel and the four allowed
  axioms: Rocq's virtual machine (the owner's decision of 2026-12-15) and its built-in 63-bit
  integers, strings and arrays, which the decoder uses (the owner's decision of 2026-12-16). The
  audit allows those 18 primitives to the seven theorems that rest on the certificates, named one by
  one, and rejects them anywhere else; the solver and the decoder are not trusted.
- **What remains: the product and the square**, by the same route: rules for the product's
  roundings and their proofs 3 to 5 agent-days; the product's network in the tool 2 to 4; solving
  and new rules 2 to 6 (whether the abstraction refutes every goal is known only by trying);
  assembly with the term in $\eta$ 1 to 2: **the product 8 to 17 agent-days, the square 2 to 4
  more, then 3 to 5 for their IEEE layer and wiring** (*estimates*; the 9 to 20 estimated before
  included the compact certificates, now done). About 360 values against the sum's 101: the
  certificates may be five to twenty times the sum's (*estimated*), so their check, 2 to 8 hours of
  processor time at the sum's rate, would not fit the proofs workflow's limit, and where they are
  checked is a question for the owner when they exist.

## The division and the square root of two limbs

Version 0.13.0 lands the first part of stage S2: `x / y`, `x / a`, `a / y`, `x /= y`, `x /= a`,
`kairn::recip(y)` and `kairn::sqrt(x)` of `Expansion<T, 2>` and `Packed<T, 2>`, `T` `float` or
`double`, with their `finite::` forms (`include/kairn/version.hpp` has the full entry; the
[design](divsqrt.md) the algorithms, claims and choices; [What holds
today](../../getting-started/guarantees.md#the-operations) the table).

- **What is proved.** Ten generated kernels, the cores in the real model and the full kernels in the
  IEEE model, for every binary format from a minimum precision of 4, 5 or 7 bits (`float` and
  `double` included): within $(15 + 56u)u^2\lvert v\rvert + \eta + 2\eta/\lvert y_0\rvert$ for a
  quotient by two limbs (Joldes, Muller and Popescu's DWDivDW2), $3u^2\lvert v\rvert + \eta +
  2\eta/\lvert a\rvert$ by a number (DWDivFP3), $\frac{25}{8}u^2\lvert v\rvert + \frac12\eta +
  \frac12\eta/\sqrt{x_0}$ for the square root (Lefèvre, Louvet, Muller, Picot and Rideau's
  SQRTDWtoDW); special values those of IEEE 754 on the leading limbs, made canonical. Each theorem
  rests on the four allowed axioms; nothing new enters the trusted base.
- **Measured.** The largest errors seen are half the quotient's bound or less and close to the
  others ($7.4u^2$, $2.8u^2$; a search found $3.1249999999993u^2$ for the square root, just below
  $\frac{25}{8}$); a quotient costs 1.5 to 2.4 times a product, a square root 0.9 to 1.8 times
  ([results](../results/bench-divsqrt.md)).

**What S2 taught, for the stages after it.**

- **Proving directly in the format with gradual underflow was the route, not porting.** The three
  published analyses are in a format without underflow, and the formal proofs of one of them (MIT
  licensed) are too; the bounds were proved again in Flocq's format with gradual underflow (FLT),
  from the operations' definitions and Kairn's own lemmas, with no published Rocq text reused. The
  same is likely for the rest of S2's compositions.
- **Underflow leaves a term of its own, $\eta$ over the divisor.** Inside each algorithm a
  remainder is computed whose rounding error is lost below $\eta$, and the last step divides it by
  the divisor (or by $2\sqrt{x_0}$). The term is genuine: it exceeds the relative bound only for
  operands below about $2^{-968}$ in `double` and $2^{-101}$ in `float`. The generator, the oracle
  and the reference pages gained a field for it (`tden`, `den`); `kairn::traits` gives its
  constant (`tiny_den`).
- **A quotient's finite range is half the overflow threshold.** Inside the algorithm a product of
  the divisor and the first quotient can round above the largest number, so a quotient is
  guaranteed finite only when the dividend and the quotient are at most $2^{e_{\max}-1}$; above
  that it may come out as an infinity with the right sign, never a wrong finite value. The tests
  found such cases in small formats only.
- **No new proof library was needed.** The proofs use Flocq and Kairn's lemmas only; CoqInterval,
  which the owner accepted as a proof-time dependency, was not needed here and is still not in the
  proofs' container or CI.

**Open questions for the owner**, two choices of the work that make these theorems weaker in form
than those of the sum and the product (the [decisions log](phase0/decisions.md#decisions-log) has
them as choices of the work, not the owner's):

- **A. The term $\eta$ over the divisor.** The sum's and the product's bounds have only constant
  multiples of $\eta$; these have a term that grows when the divisor (or the radicand's leading
  limb) is tiny. It is stated over all inputs, as the proofs found it. Is that the form wanted, or
  should the claim instead exclude tiny divisors and keep the sum's form?
- **F. The finite range of a quotient.** A finite result is guaranteed when the dividend and the
  quotient are at most $2^{e_{\max}-1}$ ($2^{1023}$ for `double`), and these hypotheses are written
  in the theorem. Above that, a quotient that would fit may overflow to an infinity. Is that
  acceptable, or should the work look for a scaling that removes the gap, at some cost in speed?

## The division and the square root of one-limb enclosures

Version 0.14.0 lands the first part of stage S3: `X / Y`, `X / a`, `a / Y`, `/=`, `recip(Y)`,
`sqrt(X)` and `mul_rev_to_pair(B, C)` (`mulRevToPair`) of `Interval<T, 1>`, and `X / Y`, `recip(Y)`
and `sqrt(X)` of `Ball<T, 1>` through its interval, `T` `float` or `double` ([design](enclosure-divsqrt.md)).

- **What is proved.** Two generated kernels, `interval_div_1` and `interval_sqrt_1`, in the IEEE
  model, from a precision of 2 bits (the division in a format with $2p < e_{\max}$): the result is
  canonical, empty exactly when the range over the function's domain is (a zero divisor and
  negative radicands left out, as IEEE 1788 says), contains every member of it, unbounded operands
  included, and each bound is the directed rounding of the range's bound, or one number beyond it
  when the dividend's or radicand's bound is nonzero and below $2^{2p}\eta$; bounded exactly when
  the range is within $\Omega$. Four axioms, the usual ones. `recip`, the forms with a number and
  the ball's operations are compositions of proved kernels; `mul_rev_to_pair` is two proved
  divisions whose union's containment is argued and tested, not one theorem.
- **What it costs** ([measured](../results/bench-enclosure-divsqrt.md)): a quotient of
  `Interval<double, 1>` 0.5 to 1.5 times its product on the three compilers measured, a square
  root 0.4 to 0.7 times.
- **Not done.** The same operations on `Interval<T, 2>` and `Ball<T, 2>` (the default types), on
  the round-up intervals of one and two limbs, and `pown`, `hypot`, `rsqrt`, `cbrt` and `fma` of the
  enclosures: [What is left](enclosure-divsqrt.md#what-is-left).

**What it taught.** The directed operation of one limb needs no new primitive: the quotient
rounded to nearest and the sign of its remainder, by one fused multiply-add, give the directed
rounding exactly wherever a zero remainder proves the quotient exact, which is above $2^{2p}\eta$;
below, one step outward costs a number of `T` and saves a proof of exactness that does not hold.
The range over the domain needed the oracle to represent quotients and roots exactly enough to
compare them with numbers of the format; a sticky bit at half the smallest subnormal does.

## The division and the square root of two-limb enclosures and of the round-up intervals

Version 0.15.0 lands the second part of stage S3, by the owner's decisions of 2026-12-17: the same
operations on `Interval<T, 2>` (`X / Y`, `X / a`, `a / Y`, `/=`, `recip(Y)`, `sqrt(X)`,
`mul_rev_to_pair(B, C)`) and on `Ball<T, 2>` through its interval, and `/` (with a number on
either side), `/=`, `recip` and `sqrt` of the round-up intervals of one and two limbs through the
default ones ([design](enclosure-divsqrt.md#two-limbs-the-quotient-and-the-root-widened-by-their-proved-bounds)).

- **What is proved.** Two generated kernels, `interval_div_2` and `interval_sqrt_2`, in the IEEE
  model from a precision of 7 bits: I1 to I5 as for one limb, each finite bound the two-limb
  quotient or root to nearest moved outward by a proved bound of its error ("Widen by the proved
  bound"), within $36u^2|v| + 4N$ (the root: $10.25u^2|v| + 4N$) of the exact bound $v$ where the
  dividend (radicand) is zero or at least $2^{2p}\eta$, against about $2u^2|v| + \eta$ for the
  tightest; one theorem for each composition of a ball or a round-up interval
  (`proofs/theories/IeeeComposed.v`, eight in all). Four axioms, the usual ones.
- **What it costs** ([measured](../results/bench-enclosure-divsqrt.md)): a quotient of
  `Interval<T, 2>` 0.5 to 0.6 times its product, a root 0.2 to 0.4 times; a ball's 2 to 6.5 times
  the interval's (the conversions around it); the round-up quotient 14 to 33 times the round-up
  product, the root 10 to 30 times, the two writes of the control register costing more than the
  quotient.
- **Not done.** `pown`, `hypot`, `rsqrt`, `cbrt` and `fma` of the enclosures; the division and
  the root of the round-up intervals of four and more limbs; a dedicated round-up division kernel,
  which the owner set aside: [What is left](enclosure-divsqrt.md#what-is-left).

**What it taught.** Widening by the proved bound costs one radius per bound, a few products and
sums to nearest, and it composes the proofs without a new primitive; the rule of the listings (no
subnormal number) shaped the radius, at the cost of an absolute term of $4N$ instead of about
$14\eta$. The straightforward round-up division is correct by construction and proved in a few
lines, but its two writes of the control register cost more than the quotient itself.

## What remains

In the order the owner set on 2026-12-16 for landing, then the order of the stages:

1. **Landed**: the division, reciprocal and square root of `Expansion<T, 2>`, proved (the first
   part of S2, version 0.13.0, [above](#the-division-and-the-square-root-of-two-limbs)), and the
   proved sum and difference of the experimental `Expansion<T, 4>`, the other item of the batch,
   as 0.12.0 ([above](#the-four-limb-number)).
2. **The rest of S2**: `rsqrt`, `hypot`, `pown`, `cbrt` and `fma` of the numbers (each composition
   with a statement of its own; `cbrt` has no published double-word bound), and the four-limb
   number's division and roots, tested.
3. **S3**: division, roots and the operations of intervals only on the default intervals, the balls
   and the round-up intervals; the one-limb `Interval` and `Ball` landed as 0.14.0
   ([above](#the-division-and-the-square-root-of-one-limb-enclosures)), those of two limbs and the
   round-up intervals of one and two limbs as 0.15.0
   ([above](#the-division-and-the-square-root-of-two-limb-enclosures-and-of-the-round-up-intervals));
   left: `pown`, `hypot`, `rsqrt`, `cbrt`, `fma` and the operations of intervals only. An option
   the owner set aside on 2026-12-17 ("Straightforward, then measure"): a dedicated division kernel
   for the round-up intervals, 2 to 3 agent-days tested or 5 to 10 proved.
4. **S4**: text and constants.
5. **S5**, the elementary functions at two limbs, then **S6** at four; `double` limbs first, `float`
   after.
6. **The four-limb number's product and square**, proved: 8 to 17 agent-days for the product and 2
   to 4 for the square, then 3 to 5 for their IEEE layer and wiring
   ([above](#the-four-limb-number)).
7. **Two open questions of stage S1**, for the owner, on the round-up intervals of two and four limbs
   ([What stage S1 leaves out](upward-multi.md#what-stage-s1-leaves-out)): the type that
   `magnitude()` and `mignitude()` return there (`T` rounded outward from the bounds of `abs(X)`, an
   exact `Expansion<T, 2>` with a new statement of conversion, or none); and whether to build
   `precedes`, `strictPrecedes` and `is_singleton()` of two limbs with the exact algorithm found
   (about 2 to 4 days; at four limbs no algorithm is known here, one to two weeks). Their integer
   roundings need a new algorithm on upper pairs: about 2 to 3 days at two limbs, a week at four.
8. **The cancellative difference and sum of two limbs**: deciding exactly whether
   $\mathrm{wid}(Y) \le \mathrm{wid}(X)$ needs the sign of a sum of eight numbers of `T`, for which no
   proved kernel exists yet.
9. **A known test gap**: a change of the last hexadecimal digit of the constant in the error term of
   `interval_width_2` is caught by no test (its proof is of the constant as written).
10. **S7**, the reverse functions, optional and last.

**Design questions to settle before S3 and S5**: how the C++ of a composition of kernels is tied to
its Rocq model (the composition written in the generator, which prints both, or a hand-written model
reviewed against the C++); today compositions of kernels are argued, not proved, and a proved
division of an enclosure or a proved `exp` needs one or the other. And where the proof-time
dependencies the owner accepted (CoqInterval and its own dependencies) enter the proofs' container
and CI: they are not added yet.

## The probe's findings

The probe of 2026-12-14 (stage S0) answered the plan's open questions. Its prototypes, checks, Rocq
files and measured runs, on an Apple M3 Max and an AMD EPYC 7452, are in `experiments/t1-s0/` on the
branch `t1-s0-probe` (commit `2581a37a`); nothing there is part of the library.

**Division and square root of the numbers.** The published double-word algorithms stay within their
proved bounds on exact checks of millions of cases per class: the largest relative errors seen are
$6.69u^2$ for DWDivDW2 (bound $15u^2 + 56u^3$), $5.19u^2$ for DWDivDW3 ($9.8u^2$), $2.70u^2$ for the
division by a `double` DWDivFP3 ($3u^2$) and $2.87u^2$ for the square root SQRTDWtoDW
($\tfrac{25}{8}u^2$). They cost 1.0 to 2.9 times a product. The Rocq proofs of Muller and Rideau
(MIT) build on Kairn's Rocq 9.0.1 and Flocq 4.2.2 with the import edits Kairn already applies to its
imported files; they are in a model without underflow, and one of their definitions is a
`Parameter`, which Kairn's audit rejects. Flocq 4.2.2 has the remainder of a division and of a
square root as numbers of the format only without underflow, so the default types' one-limb directed
quotients need a lemma of their own or the rounded value widened by its error bound; the round-up
types need neither, since the hardware's division and root are rounded upward there.

**Division and square root of the enclosures, by the residual.** No containment failure in any run.
The results are tight (a few $u^K$ over the exact bounds) but the speed depends on the type:

| Apple M3 Max, ns per operation | `*` | division | square root | `exp` |
|---|---|---|---|---|
| `Expansion<double, 2>` (published algorithms) | 2.11 | 2.73 | 2.40 | — |
| `Interval<double, 2>` (default) | 31.7 | 256 | 238 | 956 |
| `Interval<double, 2>`, through the ball, bound by bound | | 89.4 | 77.7 | 260 (a point) |
| `Ball<double, 2>` | 10.2 | 31.5 | 27.9 | 219 |
| `upward::Interval<double, 2>` | 2.03 | 43.1 | 38.8 | 206 |
| `upward::Interval<double, 4>` | 15.1 | 356 | 400 | 1437 |

On the round-up types the residual division is a long dependent chain, 19 to 27 times the type's
product; a dedicated kernel should be several times faster (expected, not prototyped) and needs its
own proof. On the ball it is 3 to 5 times the product, so **the ball is the cheapest enclosure to
extend**, and **the default interval computed through the ball**, bound by bound, is about three
times faster than natively and as tight, its containment the ball's plus the proved conversions. The
containment of the residual division on the round-up interval of any number of limbs was proved in
Rocq by composition of the proved kernels, in about 150 lines, with one lemma admitted (that the
one-limb enclosure of $1/y$ is a valid state containing it).

**`exp` end to end.** One algorithm on all four enclosure types, from their operations and constants
held as enclosures: Cody and Waite's reduction by $\ln 2/64$ with exact products, a range check at
run time, a Taylor polynomial by Horner plus the certified error, a table of $2^{j/64}$. No
containment failure against MPFR; the largest excess of a bound over the exact one, relative to it,
from $16.3u^2$ (the ball) to $24.0u^2$ (the default interval) at two limbs and $80.5u^4$ at four. **The certificates** $\lvert \exp r - P(r)\rvert \le
\varepsilon$ at $\varepsilon = 2^{-112}$ and $2^{-218}$ are proved with CoqInterval 4.11.5 on Rocq
9.0.1 and Flocq 4.2.2 in seconds (at most 13.6 s for a file), and, with CoqInterval's tactic
instantiated on the floats over Stdlib's integers, they rest on Kairn's four allowed axioms only. The
plan's first risk, that certificates near $2^{-215}$ would be too slow to check, is retired. What
remains between them and a proved kernel: the constants as states with their lemmas, the exactness of
the reduction's products, the identity of the reduction, the composition's proof, the special values
of IEEE 1788, and the tie between the C++ and the model (above).

**Which types.** The probe recommended: the numbers get division and square root proved and the
elementary functions tested; `Ball<T, 2>` is the engine of the two-limb enclosures; the default
`Interval<T, 2>` is computed through the ball; the round-up interval of four limbs (and of any
number) gets the same functions; the round-up interval of two limbs gets division and square root,
and the elementary functions only if the round-up family is to be uniform. The owner chose every
type, the elementary functions of the round-up interval of two limbs included.

**Estimates**, agent-days, `double` limbs, proved (tested only in parentheses), revised by the probe:

| Part | Estimate |
|---|---|
| S2, the numbers' division, roots, `fma` (two limbs proved; four limbs tested, then proved after the four-limb arithmetic) | 27–44 (7–10) |
| S3, once: compositions in the generator, the one-limb directed division and root in the IEEE model, the cases of IEEE 1788 | 4–8 (2–3) |
| S3, `Ball<T, 2>` | 4–7 (2–3) |
| S3, `Interval<T, 2>` through the ball | 1–2 (1) |
| S3, the round-up intervals of two, four and any number of limbs (residual) | 5–9 (2–4) |
| S3, option: a dedicated division kernel for the round-up interval of two limbs | +5–10 (+2–3) |
| S4, text and constants (not revised) | 15–26 (5–8) |
| S5 on the ball (the 38 functions; constants, certificates, reductions, Payne and Hanek's reduction for huge arguments, `erf` and `erfc`) | 30–55 (12–22) |
| S5, `Interval<T, 2>` through the ball | 5–10 (2–4) |
| S5, the round-up interval of two limbs | 10–20 (3–6) |
| S6, the round-up interval of four limbs and of any number | 10–20 (5–10) |
| S7, reverse mode (optional, not revised) | 10–18 (5–8) |
| `float` limbs for the elementary functions (not revised) | +15–30 (+6–12) |

S2, S3, S5 and S6 for every type the owner chose: **96 to 175 agent-days proved** (36 to 63 tested
only), against the plan's 120 to 225 before the probe. What did not change: Payne and Hanek's
reduction, `pow`, `erf` and `erfc`, the case analysis of IEEE 1788 for functions that are not
monotone, and the tie between the C++ and the model, which these figures assume is done once.

## The owner's decisions

| Date | Decision |
|---|---|
| 2026-12-14 | The request: the operations of the reference library on the numbers of two and four limbs, planned and estimated first. |
| 2026-12-14 | On the plan, in the question dialog: which types, to be decided after the probe; the elementary functions: **containment proved on the intervals and balls, the numbers' results tested and marked unverified**; of the operations of intervals only, **the useful ones** (the width, the magnitude, the mignitude, the missing relations, the cancellative difference and sum, the two-output division), **the reverse functions optional and last**, **no decorations, exception flags or interchange encoding**; text: **hexadecimal proved, decimal tested**; **`double` first, `float` after**; **a milestone row of its own**, between Milestones 2 and 3. The hold on the four-limb number's proofs lifted. The first stage, S1, decided as recorded in the [decisions log](phase0/decisions.md#decisions-log): the list on every type, `float` and `double`, the experimental `Expansion<T, 4>` staying NOT VERIFIED. |
| 2026-12-14 | After the probe: **the operations on every type**: the numbers, `Ball<T, 2>`, the default `Interval<T, 2>` and the round-up intervals of two and four limbs, **the elementary functions of the round-up interval of two limbs included**; the proof-time-only dependencies **CoqInterval (CeCILL-C), Coquelicot (LGPL-3.0 or later), MathComp (CeCILL-B) and Bignums accepted**, the audit still allowing four axioms (not yet added to the proofs' container or CI); the four-limb number's proof to continue **by building a verified abstraction checker**: certificates computed outside Rocq, checked in Rocq by a checker proved sound. |
| 2026-12-15 | The four-limb number's proof: the certificates made compact first; **Rocq's virtual machine accepted in the trusted base**, documented; the order: compact certificates, then the sum and difference landed, then the product, then the square. **Pause after the current batch**: finish and commit what is running, start nothing new. |
| 2026-12-16 | The four-limb number's proof: **a fast check of the certificates, with a wider trust**: the audit may list Rocq's built-in primitives that the checker uses, on an allow-list per theorem, documented; **the statement as proved accepted**: precision at least 18 bits, a finite result when the operands' leading limbs are at most $2^{e_{\max}-2}$ (never a wrong finite value above), fewer exhaustive tests at that precision. Landing: stage S1 as 0.11.0, then the four-limb sum and difference as 0.12.0, then the two-limb division and square root as 0.13.0; the remaining work recorded as this row's checklist and this page. |
