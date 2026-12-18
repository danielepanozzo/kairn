# Kairn

Kairn is a header-only C++20 library, in development, for floating-point expansions with interval
and ball arithmetic. Its aim is that every error bound it states carries a machine-checked proof,
and that the code it ships is generated from the same description the proofs are about.

**Status: pre-release. Milestone 1 is complete
([report](developer/results/milestone1.md)), Milestone 2 is complete and was reviewed by the owner on 2026-11-23
([report](developer/results/milestone2.md#the-owners-review); [what each milestone adds](developer/design/phase0/plan.md#milestones)),
and nothing in this repository should be relied on yet.** The public headers of this version have k-numbers of one
and two limbs (of two limbs with a division and a square root, [proved](developer/design/divsqrt.md)), balls and intervals around them with the interface the two share, the building
blocks on `float` and `double`, constants built at compile time from an integer or a fraction, and
the accumulator of a sum or a dot product, all included by `kairn/kairn.hpp`; and, in headers of
their own that it does not include, the packed SIMD type `Packed` and containers in
structure-of-arrays form (`kairn/packed.hpp`, `kairn/soa.hpp`), the functions on arrays
(`kairn/batch.hpp`), `BallVector` (`kairn/ball_vector.hpp`), and the opt-in round-up interval
(`kairn/upward.hpp`), an interval of one limb computed under the rounding mode upward, for speed,
which requires compiler options and the header's scopes ([The round-up interval](concepts/upward.md)),
with its intervals of two and of four limbs of `double` (`kairn/upward2.hpp` and
`kairn/upward4.hpp`, GCC and Clang only), whose 27 kernels each are proved
([proofs page](proofs/index.md); [Two limbs](concepts/upward.md#two-limbs),
[Four limbs](concepts/upward.md#four-limbs)); of four limbs, what is proved is that each result
contains the exact one, and no statement bounds its width yet. Opt-in and **PARTLY VERIFIED**, the
experimental `Expansion<T, 4>` of `kairn/experimental/expansion4.hpp` is a number of four limbs
under rounding to nearest whose sum and difference are proved and whose product, square and
operations written by hand are tested and not proved
([Experimental headers](concepts/experimental.md)); the experimental headers of earlier versions,
unproved too, are removed.
The rest of the plan is to come.
The kernels these operations call have checked proofs of their
claims: the error bounds, normalization and the containment of ball arithmetic in a model where
nothing overflows, and in a model of IEEE 754 what they return at overflow and for infinities and
NaN, results like those of `float` and `double`, and every claim of the intervals and of the
interface of the sets; the loops of the functions on arrays and of `BallVector` are proved in both
models; the kernels of the round-up interval are proved in the model of IEEE 754 with their sums
and products rounded upward, and that the compiled code runs them so is assumed, the program's to
arrange ([What holds today](getting-started/guarantees.md); the
[reference](reference/index.md) has each statement and its theorem). Not machine-checked: `ldexp`
by a power of two outside the limb type's range, composed from proved steps by an argument that is
tested ([`mul_pow2_2_full`](reference/mul_pow2_2_full.md), [`mul_1_1`](reference/mul_1_1.md));
`kairn::rational` and `kairn::integer`, integer code that is specified exactly and tested, and with
them that the ball of such a constant contains it
([Constants from fractions](reference/rational.md)); a few compositions of proved kernels in the
headers, argued and not proved as one statement; the integer bookkeeping of the bounds of arrays
and of the accumulator (the count of terms, its conversion to the limb type); the tests of bit
patterns written by hand (`sign`, `isfinite`, `is_normalized`, the states of a ball, `is_finite()`
of an interval); and, for the round-up interval, that each of its operations that rounds runs as
the IEEE operation rounded upward.

## What it is

A *k-number* stores a value as an unevaluated sum of $k$ `double`s or $k$ `float`s, its *limbs*,
most significant first. Two `double` limbs carry up to $2 \times 53 = 106$ significant bits, but
only where the value is large enough for the lowest limb not to underflow: the precision of each
combination of limb type and $k$ depends on magnitude, and the
[Numbers](developer/design/phase0/numbers.md#precision-depends-on-magnitude) page gives the ranges.

On top of k-numbers the design has intervals, whose two endpoints are k-numbers, and balls, a
k-number center with a radius of the limb type. The library is to be used as the CMake target
`kairn::kairn`, in namespace `kairn`, under the MIT license.

## What it will guarantee

- **A theorem for every operation.** Each operation has a statement in plain mathematics: what its
  operands must satisfy, and a bound on the error of its result, of the form
  $|z - \text{exact}| \le c\,u^k\,|\text{exact}| + t\,\eta$ (for some operations relative to
  the operands rather than to the exact result), where $u$ is the unit roundoff of a limb
  ($2^{-53}$ for `double`) and $\eta$ its smallest subnormal number, so that the second term
  accounts for underflow ([Operations](developer/design/phase0/operations.md#the-shape-of-every-statement);
  the [reference](reference/index.md) has the statement of every operation that exists).
- **A machine-checked proof of it.** The statement is proved in Rocq with the Flocq library, about
  a formal model generated from the same kernel description as the C++ code, and an audit checks
  that each proof uses no axioms beyond the four allowed
  ([Architecture](developer/architecture.md#the-formal-model)).
- **Containment for intervals and balls.** The exact result of an operation on intervals or balls
  lies inside the interval or ball it returns
  ([Operations](developer/design/phase0/operations.md#enclosures)).
- **Tests for what proofs do not cover**: a wrong statement, a generator bug, a compiler or the
  hardware. Results are checked in exact arithmetic by an oracle that shares no code with the
  library or the generator ([Plan](developer/design/phase0/plan.md#testing)).
- **No unproved bound presented as one.** An operation whose proof is not checked yet is marked
  `UNVERIFIED`: it compiles only with the marker `kairn::unverified` on an operand, its error
  constants are not exported, and its measured errors are reported as measurements, never as
  bounds. No release
  happens before every public operation is proved, documented and exercised by a tutorial example
  in CI ([Plan](developer/design/phase0/plan.md#milestones)). The one stated exception, by the
  owner's decision recorded on 2026-11-28, was the experimental headers of `kairn/experimental/` of
  versions 0.5.0 and 0.6.0, which shipped without proofs so that clients could experiment while
  the proofs were worked on, compiled only in a file that defined `KAIRN_EXPERIMENTAL_UNVERIFIED`,
  and stated no bound; version 0.7.0 removed the last of them. By the owner's decision recorded on
  2026-12-11 the exception applies again, to `kairn/experimental/expansion4.hpp`, with the same
  opt-in: its kernels are generated and stated but UNVERIFIED, and its bounds are tested, not
  proved ([Experimental headers](concepts/experimental.md)).

## What Phase 0 found

Phase 0 checked that Kairn can be built as specified, by experiment, before any library code was
written ([report](developer/design/phase0/index.md#verdict)). In short:

- With some flags, two compilers silently reduce a double-word product to the accuracy of one
  limb, by contracting a product and an addition into one fused operation. Writing every rounded
  product as `fma(a, b, 0)` survived all 23 configurations tested, and became a rule of the
  generator's design.
- Two limbs is engineering: machine-checked proofs exist, but all of them ignore underflow and have
  to be redone with it. Three and four limbs are the highest proof risk of the plan. For five limbs and
  more there is no algorithm with a correctness proof of any kind in the literature, so eight
  limbs and a $k$ chosen at run time are research.
- `float` k-numbers lose precision below magnitudes of $10^{-16}$ to $10^{-31}$, depending on $k$
  (higher on Apple GPUs): a property of the format that no algorithm can remove.

## Status

- **Phase 0**, specification and feasibility: complete, reviewed on 2026-11-18.
- **Milestone 1**, complete, with the owner's decisions of 2026-11-20
  ([report](developer/results/milestone1.md)): `double` and `float` limbs with $k = 1$ and $2$;
  addition, subtraction and multiplication; scalar, AVX2 and NEON code; `Ball`; the generator, the
  Rocq proofs with gradual underflow, the oracle and CI. Every kernel of the milestone is proved. At overflow and
  for infinities and NaN the operations return IEEE-like results and the special states of a
  ball, which is proved in a model of IEEE 754, with a condition under which a `Ball` operation
  stays finite. The report lists what is open.
- **Milestone 2**, complete, reviewed by the owner on 2026-11-23
  ([report](developer/results/milestone2.md), [design](developer/design/milestone2.md)):
  `Interval`, the interface intervals and balls share, the building blocks, constants at compile
  time, `Packed` and the containers, the functions on arrays, the accumulator and `BallVector`.
  Every kernel and every loop over arrays is proved; the report lists what is open, what was
  measured, and the rulings of the authors, each with the owner's answer.
- **The round-up interval**, between Milestones 2 and 3 and not a milestone, complete and reviewed
  by the owner on 2026-11-27 ([design](developer/design/upward.md), [concept](concepts/upward.md),
  [measurements](developer/results/bench-upward.md)): the opt-in header
  `kairn/upward.hpp`, an interval of one limb computed under the rounding mode upward, for speed,
  with its scopes, its functions on arrays and its self-check. Its 24 kernels (42 since 0.11.0) are proved, in the
  model of IEEE 754 with their sums and products rounded upward. Version 0.4.0.
- **The round-up interval of two limbs**, not a milestone ([design](developer/design/upward-multi.md),
  [concept](concepts/upward.md#two-limbs)): the opt-in header `kairn/upward2.hpp`,
  `kairn::upward::Interval<double, 2>` (and `float` since 0.8.0) and its functions on arrays, over 21 kernels (27 since 0.11.0) generated from
  listings and proved in the model of IEEE 754 rounded upward (the
  [proofs page](proofs/index.md)); it replaces the experimental two-limb header. Version 0.6.0
  ([measurements](developer/results/bench-upward.md#two-limbs)).
- **The round-up interval of four limbs**, not a milestone ([design](developer/design/upward-k.md),
  [concept](concepts/upward.md#four-limbs)): the opt-in header `kairn/upward4.hpp`,
  `kairn::upward::Interval<double, 4>` (and `float` since 0.8.0) and its functions on arrays, over 21 kernels (27 since 0.11.0) generated from
  listings written once for every number of limbs and proved in the model of IEEE 754 rounded
  upward, for `double` and `float`: each result is a canonical state that contains the exact one, on all values
  (the product and the square from a precision of 4 bits, which both meet); no statement bounds
  the width of a result yet. It replaces the experimental four-limb header, removed with no alias.
  Version 0.7.0 ([measurements](developer/results/bench-upward.md#four-limbs)).
- **The `float` forms of the round-up intervals of two and four limbs**, not a milestone:
  `kairn::upward::Interval<float, 2>` and `Interval<float, 4>`, with the interface and the
  statements of the `double` types, over the `float` forms of the same generated kernels; the
  statements are for every binary format from the kernel's minimum precision on (at most 7 bits),
  so no new proof was needed. Version 0.8.0
  ([measurements](developer/results/bench-upward.md#float-limbs)).
- **The round-up interval of any number of limbs**, not a milestone ([design](developer/design/upward-k.md#any-number-of-limbs),
  [concept](concepts/upward.md#any-number-of-limbs)): the opt-in header `kairn/upward_k.hpp`,
  `kairn::upward::Interval<T, K>` for `float` and `double` and any `K` chosen at compile time (two
  and four limbs are the types above, unchanged), and its functions on arrays, over generic kernels
  printed for every `K` from the one description whose Rocq model their statements are about,
  proved once for every number of limbs: each result is a canonical state that contains the exact
  one; no statement bounds the width of a result, and none will for the generic product (the
  owner's decisions 25 to 28 of 2026-12-10). `K` is at most `KAIRN_UPWARD_MAX_LIMBS`, 8 unless a
  program defines it larger (the owner's decision 29 of 2026-12-11). Version 0.10.0.
- **The operations of a reference interval library**, a row of its own between Milestones 2 and 3
  ([plan and state](developer/design/operation-list-plan.md)): the list of operations of an interval
  library under a license Kairn takes no code from, brought to every Kairn type in stages, by the
  owner's decisions of 2026-12-14. The first stage, the exact operations, is in version 0.11.0: on the
  numbers of one and two limbs the roundings to an integer, IEEE 754's minimum and maximum and a
  square of its own; on arrays `sum_abs` and `sum_square`; on the intervals of one and two limbs and
  the round-up interval of one limb `abs`, `min`, `max`, the roundings, `sqr`, the width, the
  magnitude, the mignitude and the relations and tests of IEEE 1788 that were missing; on balls and on
  the round-up intervals of two and four limbs a part of them; each a proved kernel. On the
  experimental `Expansion<T, 4>` the same, tested and not verified. Of the same batch, version 0.12.0
  proves the sum and the difference of the experimental `Expansion<T, 4>` (below). Version 0.13.0,
  the first part of the second stage, proves the division, the reciprocal and the square root of
  the number of two limbs ([Division and square root](concepts/expansions.md#division-and-square-root)):
  within $(15 + 56u)u^2$, $3u^2$ (by a number) and $\frac{25}{8}u^2$ of the exact result, relatively,
  with absolute terms for tiny operands. Version 0.14.0, the first part of the third stage, proves
  the division, the reciprocal, the reverse product (`mulRevToPair`) and the square root of the
  interval of one limb, and gives them to the ball of one limb through its interval
  ([Enclosures](concepts/enclosures.md#what-is-exact-what-is-certain-what-is-not-claimed)): the
  range over the function's domain, as IEEE 1788 says, rounded outward. Version 0.15.0, the
  second part of the third stage, gives the same to the interval and the ball of two limbs, each
  bound the two-limb quotient or root moved outward by its proved error (within $36u^2$ and
  $10.25u^2$ relatively, about 18 and 5 times as far as the tightest two-limb bound), and to the
  round-up intervals of one and two limbs, through the default types. The rest of the second
  stage (`rsqrt`, `hypot`, `pown`, `cbrt`, `fma`; four limbs tested), `pown`, `hypot`, `rsqrt`,
  `cbrt` and `fma` of the enclosures, text, constants and the elementary functions are the later
  stages.
- **The experimental intervals of two and four limbs rounded upward**, not a milestone and **NOT
  VERIFIED**, by the owner's decision recorded on 2026-11-28 ([page](concepts/experimental.md)):
  the opt-in headers of `kairn/experimental/` (`upward2.hpp`, `upward4.hpp`, and functions on
  arrays), tested by exact checks in both tiers, with no proof. They were not Milestone 4's numbers
  of three and four limbs. Version 0.5.0. Both have since been removed, with no alias: two limbs
  for `kairn/upward2.hpp` in 0.6.0, four limbs for `kairn/upward4.hpp` in 0.7.0 (above).
- **The experimental `Expansion<T, 4>`**, the first step of Milestone 4 and **PARTLY VERIFIED**, by
  the owner's decision recorded on 2026-12-11 ([page](concepts/experimental.md)): the opt-in header
  `kairn/experimental/expansion4.hpp`, a number of four limbs of `float` or `double` under rounding
  to nearest, over four generated kernels. The sum and the difference are proved, within
  $\frac{16}{1-2u}u^4\lvert x \pm y\rvert$ from a precision of 18 bits, with Rocq's virtual machine
  and its built-in integers, strings and arrays in the trusted base of their proof (the owner's
  decisions of 2026-12-15 and 2026-12-16); the claims of the product
  and the square are UNVERIFIED (the literature's constant for the product, Kairn's for the square
  and the terms in $\eta$), tested by exact checks and by the oracle in both tiers. Their proofs are
  the next step. Its exact operations (`floor`, `min`, `ldexp`, `std::numeric_limits`, ...), written
  by hand in the header, are argued and tested, not proved. Version 0.9.0; the proofs of the sum and
  the difference, version 0.12.0.
- The later milestones are in the [Plan](developer/design/phase0/plan.md#milestones).

## Where to go next

- [Getting started](getting-started/index.md): build and test the repository, and a first program.
- [Concepts](concepts/index.md): what a number of several limbs is, how many digits it has at each
  magnitude, intervals, balls and ball vectors and when to use which, what a guarantee says and how
  it is established, what the library needs of the floating-point environment, arrays, the
  opt-in round-up intervals of one, two, four and any number of limbs, the experimental number of
  four limbs, and the experimental headers that the round-up intervals of two and four limbs
  replaced.
- [Accurate sums and dot products](tutorials/accurate-sums.md): a tutorial with two-limb numbers
  and balls, on a sum that `double` gets entirely wrong.
- [The range of a polynomial](tutorials/intervals.md): a tutorial with intervals and balls, on the
  dependency problem and how splitting the interval narrows the result.
- [Zeros of a polynomial by bisection](tutorials/bisection.md): one algorithm, written once with the
  interface intervals and balls share, run on an interval of one limb and balls of one and two
  limbs, and why it tests its own progress.
- [A vector loop](tutorials/vector-loop.md): a dot product of two-limb numbers written once for
  AVX2, AArch64 and targets with neither, with `Packed`, and what can be claimed about its result.
- [Sums and dot products of arrays](tutorials/arrays.md): the functions on arrays of
  `kairn/batch.hpp`, in both orders of summation, checked against the bound `kairn::traits` gives
  for their length.
- [Reference](reference/index.md): every operation, with its proved statement, its theorem, and
  what the brute-force runs measured.
- [What holds today](getting-started/guarantees.md): which operations are proved, and what is not
  written yet.
- [Proofs](proofs/index.md): how to check the proofs yourself, and what they rest on.
- [Architecture](developer/architecture.md): how the repository is organized and how its parts
  connect.
- [The Phase 0 report](developer/design/phase0/index.md): the design, and the measurements behind
  it.
