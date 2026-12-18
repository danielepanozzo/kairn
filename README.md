# Kairn

Rigorous floating-point expansions ("k-numbers") with interval and ball arithmetic, in
header-only C++20. Every error bound is meant to carry a machine-checked proof, and the shipped
code is generated from the same source the proofs are about.

**Status: pre-release (version 0.15.0). Phase 0 (specification and feasibility) and Milestone 1
are complete ([report](docs/developer/results/milestone1.md)); Milestone 2 is complete, and the
changes decided at the owner's review of 2026-11-23 are made
([report](docs/developer/results/milestone2.md#the-owners-review)); the opt-in round-up interval
is complete and was reviewed by the owner on 2026-11-27; its interval of two limbs, over generated
kernels, all 27 proved, has replaced the experimental two-limb header, its interval of four
limbs, over 27 generated kernels proved sound (no claim yet of how wide a result is), has replaced
the experimental four-limb header, and its interval of any number of limbs runs 7 generic kernels
proved sound once for every number of limbs (the proofs of their kernels: the
[proofs page](docs/proofs/index.md)); the experimental four-limb number `Expansion<T, 4>`, opt-in
and **PARTLY VERIFIED** (its sum and difference proved; its product, its square and its operations
written by hand not), is the first step of Milestone 4; the operations of a reference interval
library are being brought to every type in stages, the first, the exact operations, done
(version 0.11.0; the four-limb sum and difference proved in 0.12.0; the division, the reciprocal
and the square root of the two-limb number, proved, the first part of the second stage, in 0.13.0;
those of the interval and the ball of one limb, proved, the first part of the third, in 0.14.0;
those of the interval and the ball of two limbs and of the round-up intervals of one and two
limbs, proved, in 0.15.0)
([plan and state](docs/developer/design/operation-list-plan.md)); Milestone 3 has not started ([what each milestone adds](#milestones)). Nothing here should be relied on yet.** The
documentation is at <https://danielepanozzo.github.io/kairn/>.

Public on `main`, for `T` = `float` or `double`:

- in `kairn/kairn.hpp`: the numbers of one and two limbs, `kairn::Expansion<T, 1>` and
  `kairn::Expansion<T, 2>`, with the division, the reciprocal and the square root of two limbs;
  the balls `kairn::Ball<T, k>` and the intervals `kairn::Interval<T, k>`
  around them (of one limb with a division and a square root), with the enclosure interface the two share (predicates, three-valued comparisons,
  hull, intersection, split, midpoint and radius, the conversions between them); the building
  blocks on `T` (`two_sum`, `two_prod`, sums and products rounded down and up without changing the
  rounding mode); constants built at compile time from an integer or a fraction
  (`kairn::rational`, `kairn::integer`); and the accumulator `kairn::Accumulator<T, k>`, a running
  sum with its error bound;
- in `kairn/batch.hpp`: the functions on arrays (sum, dot product, `axpy`, scaling, convolution,
  an upper bound of the norm), with their error bounds as functions of the length;
- in `kairn/ball_vector.hpp`: `kairn::BallVector<T, k, N>`, N centers with one radius;
- in `kairn/packed.hpp` and `kairn/soa.hpp`: the packed SIMD type `kairn::Packed<T, k>` and the
  containers in structure-of-arrays form;
- in `kairn/upward.hpp`, opt-in: the round-up interval `kairn::upward::Interval<T>`, an interval of
  one limb kept in one SIMD register and computed under the rounding mode upward, for speed, with
  its functions on arrays, the scopes that set the mode, and a self-check. **It requires compiler
  options** (`-frounding-math` with GCC and Clang, `/fp:strict` with MSVC, which the CMake target
  `kairn::upward` adds) **and its scopes** around every operation that rounds
  ([The round-up interval](docs/concepts/upward.md));
- in `kairn/upward2.hpp`, opt-in, for `float` and `double` and GCC and Clang only: the round-up
  interval of two limbs `kairn::upward::Interval<T, 2>`, each bound a sum of two `T`s computed under
  the rounding mode upward, with its functions on arrays, over 27 generated kernels whose statements are
  in the model of IEEE 754 rounded upward, all proved there ([proofs page](docs/proofs/index.md);
  [Two limbs](docs/concepts/upward.md#two-limbs)). The same options and scopes as one limb; MSVC is
  refused;
- in `kairn/upward4.hpp`, opt-in, for `float` and `double` and GCC and Clang only: the round-up
  interval of four limbs `kairn::upward::Interval<T, 4>`, with its functions on arrays, over 27 generated
  kernels whose statements are in the same model, all proved there: each result contains the exact
  range and is a valid state, on all values, the product of two intervals and the square from
  precision 4; **no statement claims how wide a sum or a product is**: the width bound of the sum
  is proved in the real model, for every number of limbs, and that of the product at three and
  four limbs under a condition on the operands' limbs, neither yet carried to these statements
  ([Four limbs](docs/concepts/upward.md#four-limbs)).
  The same options and scopes; MSVC is refused. It is not Milestone 4's numbers of four limbs;
- in `kairn/upward_k.hpp`, opt-in, for `float` and `double` and GCC and Clang only: the round-up
  interval of any number of limbs `kairn::upward::Interval<T, K>`, `K` chosen at compile time (two
  and four limbs are the types above, unchanged; three, and five up to `KAIRN_UPWARD_MAX_LIMBS`, 8
  by default, run generic kernels), with its functions on arrays, over kernels printed for every `K`
  from the one description whose Rocq model their statements are about, proved once for every
  number of limbs in the same model: each result contains the exact range and is a valid state, the
  products for every `K` with $4(K-1)^2 \le 2^p$; **no statement claims how wide a result is**, and
  none will for the generic product ([Any number of limbs](docs/concepts/upward.md#any-number-of-limbs)).
  The same options and scopes; MSVC is refused;
- in `kairn/experimental/expansion4.hpp`, opt-in and **EXPERIMENTAL, PARTLY VERIFIED**: the number
  of four limbs `kairn::Expansion<T, 4>` under rounding to nearest (about 212 bits with `double`
  limbs, 96 with `float`), with `+`, `-`, `*`, `square`, comparisons and conversions from and to one
  and two limbs, over four generated kernels. **The sum and the difference are proved**, within
  $\frac{16}{1-2u}u^4\lvert x \pm y\rvert$ from a precision of 18 bits, with Rocq's virtual machine
  and its built-in integers, strings and arrays in the trusted base of their proof (the owner's
  decisions of 2026-12-15 and 2026-12-16); the literature's
  automatic search published $8u^4$, which stays a tested claim. **The product and the square are
  not**: the product's $256u^4$ is the literature's, the square has no published bound, the terms
  in $\eta$ are Kairn's, and their claims are UNVERIFIED, tested: against exact arithmetic, 2.2 million results in the quick
  tier and 21.6 million in each of the full tier's four builds (after the probe's $1.2 \cdot 10^{11}$
  cases of small formats), and by the oracle. The largest errors seen: $2.0u^4$ (sum), $11.0u^4$
  and $3.50\eta$ (product), $10.1u^4$ and $2.00\eta$ (square). A file defines
  `KAIRN_EXPERIMENTAL_UNVERIFIED` before including it, or it does not compile
  ([Experimental headers](docs/concepts/experimental.md)).

`kairn/kairn.hpp` does not include the last nine headers. The later milestones are not built.

The experimental headers of `kairn/experimental/` of version 0.5.0 (intervals of two and four limbs
rounded upward, not verified) are removed, with no alias: two limbs are `kairn/upward2.hpp` since
version 0.6.0 and four limbs `kairn/upward4.hpp` since 0.7.0, above
([The removed experimental headers](docs/concepts/experimental.md#the-removed-experimental-headers)).

**What is proved.** The kernels these operations call have proved claims: error bounds and the
containment of ball arithmetic in a model where nothing overflows; what happens at overflow and
for infinities and NaN, every claim of the intervals and of the interface of the sets, and the
loops over arrays for every length and order of summation, in a model of IEEE 754; and every claim
of the 42 kernels of the round-up interval, in that model with their sums and products rounded
upward, and of the 27 kernels of its interval of two limbs, in the same model (two of them with
one property more of an operation that every machine form has), and the soundness of the 27
kernels of its interval of four limbs, in the same model (containment, valid states, special
values; two of the products from precision 4; no claim of width: the
[proofs page](docs/proofs/index.md)). The operators return results like those of `T` at overflow and for infinities and NaN (a ball: the whole line or
the empty set; an interval: an infinite bound, or the whole line); `kairn::finite::` skips that
layer.

**Not machine-checked:** `ldexp` by a power of two that the limb type cannot represent, whose
steps are proved and whose composition is argued and tested; `kairn::rational` and
`kairn::integer`, integer code that is specified exactly, tested for equality and, by default,
checked against its statement for each constant computed at compile time, and with them that the
ball of such a constant contains it; a few compositions of two proved kernels in the headers,
argued and not proved as one statement; the integer bookkeeping of the bounds of arrays and of the
accumulator (the count of terms and its conversion to the limb type); the tests of bit
patterns written by hand (`sign`, `isfinite`, `is_normalized`, the states of a ball); for the
round-up interval, that each of its operations that rounds runs as the IEEE operation rounded
upward, which is the program's to arrange with the options and the scopes.
[What holds today](docs/getting-started/guarantees.md) says what is proved, in which model, and
what is not yet.

- [Milestone 1 report](docs/developer/results/milestone1.md): what exists, what is proved, what
  the tests and the benchmarks measured, and what is open.
- [Phase 0 report](docs/developer/design/phase0/index.md): what Kairn will be, what was measured,
  and the decisions taken at its review.
- [Experiments](experiments/phase0/README.md) behind the report.
- [The original brief](docs/developer/design/brief.md).

## Milestones

Kairn is built in milestones. Each ends with a short report (what is done, which bounds are proved,
what the brute-force runs found, benchmarks, documentation added, open issues) and ships the
documentation for what it added. The table with each milestone's exit criteria and main risk is in
[the plan](docs/developer/design/phase0/plan.md#milestones); what was decided since is in
[the decisions log](docs/developer/design/phase0/decisions.md#decisions-log).

| # | What it adds | State |
|---|---|---|
| 0 | Specification and feasibility: what Kairn will be, the experiments behind it, the decisions taken at its review | done ([report](docs/developer/design/phase0/index.md)) |
| 1 | The vertical slice: numbers of one and two limbs (`double`, and `float`, which came with the proofs); addition, subtraction, multiplication, operations with a `T` operand, `ldexp`, comparisons, conversions; scalar, AVX2 and NEON; `Ball`; the generator; the Rocq proofs, with gradual underflow; the oracle with its quick and brute-force tiers; CI with the matrix of compiler flags and the object-code check; the self-test and the check of the floating-point environment; the documentation site | done ([report](docs/developer/results/milestone1.md)) |
| 2 | `Interval`; one enclosure interface shared by `Interval` and `Ball` (predicates, comparisons, hull, intersection, midpoint and radius, conversions, split); the building blocks as public functions (`two_sum`, `two_prod`, sums and products rounded down and up without changing the rounding mode); numbers built at compile time from an integer or a rational; `BallVector`, arrays of centers with one radius, and the functions on arrays (sum, dot product, `axpy`, convolution, an upper bound of the norm, the accumulator) with their bounds as functions of the length; containers in structure-of-arrays form and the packed SIMD type; exhaustive tests on small emulated formats; each cross-check of the quick tier in one process. It ends when the first client's ball path can be written against it | done; reviewed by the owner on 2026-11-23, and the changes decided then are made: the operators of `Packed<T, 1>`, guards in the constructors of two limbs, the report of the environment check out of line, reference pages that show every stored run of unchanged code; one limitation found then is documented and not repaired, a square passed straight in under Clang's `-ffp-contract=fast` ([report](docs/developer/results/milestone2.md#the-owners-review), [design](docs/developer/design/milestone2.md)) |
| — | The round-up interval, between Milestones 2 and 3 and not a milestone: the opt-in header `kairn/upward.hpp`, an interval of one limb of `float` or `double` kept in one SIMD register and computed under the rounding mode upward, used only for speed, with every special case answered as `Interval<T, 1>` answers it; scopes that set the mode, functions on two plain arrays, a self-check, a compile-time guard of the options and the CMake target `kairn::upward`; 24 kernels of their own, proved in the model of IEEE 754 with their sums and products rounded upward. Decided by the owner on 2026-11-24 and 2026-11-25; the default types do not change. Version 0.4.0 | complete, reviewed by the owner on 2026-11-27: the header, its 24 kernels, all proved, its tests in both tiers with MSVC and clang-cl in jobs of their own in CI, the measurements on the shipped code ([results](docs/developer/results/bench-upward.md)) and its documentation ([concept](docs/concepts/upward.md), [design](docs/developer/design/upward.md)) |
| — | The round-up interval of two limbs, between Milestones 2 and 3 and not a milestone: the opt-in header `kairn/upward2.hpp`, `kairn::upward::Interval<double, 2>` and its functions on arrays, over 21 kernels generated from listings and stated in the model of IEEE 754 rounded upward, which replace the experimental two-limb header (removed, with no alias); the one-limb type becomes `Interval<T, K = 1>`, so that code that names it compiles unchanged. Planned in steps M0 to M9 of the [design page](docs/developer/design/upward-multi.md#work-breakdown), with the four-limb proofs after it (its steps Q0 to Q4, since replaced: the row of four limbs below). Version 0.6.0 | complete (steps M1 to M9), not yet reviewed by the owner: the library type, its tests in the quick and full tiers on Linux and macOS (not with MSVC, which the header refuses, or clang-cl) and its documentation; its 21 kernels, all proved (step M7; the square's and the arrays' product's statements each assume one property more of an operation, decisions 10 and 11 of the owner on 2026-12-09; the arrays' product's listing was repaired near overflow before its proof, decision 12, a fault that 0.5.0's experimental two-limb product on arrays has) ([proofs page](docs/proofs/index.md)), with a reference page each; its measurements on the shipped code ([results](docs/developer/results/bench-upward.md#two-limbs)) |
| — | The experimental intervals of two and four limbs rounded upward, between Milestones 2 and 3 and not a milestone, **NOT VERIFIED**: the opt-in headers `kairn/experimental/upward2.hpp` and `kairn/experimental/upward4.hpp`, intervals of two and four limbs of `double` kept in registers of two lanes and computed under the rounding mode upward like the round-up interval, with functions on arrays; written by hand, with no kernel, no claim and no proof. On `main` without proofs by the owner's decision recorded on 2026-11-28, so that clients can experiment while the proofs are worked on: the one stated exception to the rule that every shipped bound is machine-checked. The four limbs here are not Milestone 4's numbers of three and four limbs, which are `Expansion`, `Ball` and `Interval` under rounding to nearest, generated and proved. Version 0.5.0 | removed, with no alias: the two-limb header in version 0.6.0 for the library's `kairn/upward2.hpp` (the row above), the four-limb header and its arrays header in version 0.7.0 for `kairn/upward4.hpp` (the row below), by the owner's decisions 7 and 19; their record is the [concept page](docs/concepts/experimental.md) |
| — | The round-up interval of four limbs, between Milestones 2 and 3 and not a milestone: `kairn::upward::Interval<double, 4>` in `<kairn/upward4.hpp>`, its networks and their real-model theorems written once for every number of limbs and instantiated at four, the IEEE layer per size (the owner's decision of 2026-12-09); soundness first, the width bound after it; it replaces the experimental four-limb header. Built in steps G1 to G7 of the [design page](docs/developer/design/upward-k.md#work-breakdown), after a probe of a generic number of limbs (`experiments/upward-k/`). Version 0.7.0 | soundness complete (steps G1 to G7), not yet reviewed by the owner: the library type and its functions on arrays, its tests in the quick and full tiers on Linux and macOS (not with MSVC, which the header refuses, or clang-cl) and its documentation ([Four limbs](docs/concepts/upward.md#four-limbs)); its 21 kernels, all proved in the IEEE model for soundness (containment, valid states, special values; the product of two intervals and the square from precision 4, the owner's decision 22), with a reference page each ([proofs page](docs/proofs/index.md)); the experimental four-limb headers removed (decision 19). The width bound of the sum is proved in the real model for every number of limbs (decision 21), and that of the product at three and four limbs under a condition on the operands' limbs (decisions 23 and 24; it is false for the generic product from six limbs); neither is carried to the kernels' statements yet. Its measurements against the removed header ([results](docs/developer/results/bench-upward.md#four-limbs)): 67 of 102 cells over the gate's 5%, the square 1.6 to 2.1 times the header's |
| — | The `float` forms of the round-up intervals of two and four limbs, between Milestones 2 and 3 and not a milestone: `kairn::upward::Interval<float, 2>` and `Interval<float, 4>`, with their views and functions on arrays, the interface of the `double` types over the `float` forms of the same generated kernels; no operation mixes the formats. Asked for by the owner ("I want it anyway, schedule it after"; "can you start with the float two and four limb?"). No new proof: every statement is for every binary format from its kernel's minimum precision on (at most 7 bits), and the proofs' audit applies each theorem to binary32 as to binary64. Version 0.8.0 | complete, not yet reviewed by the owner: the types, their tests in the quick and full tiers on Linux and macOS (not with MSVC, which the headers refuse, or clang-cl) and their documentation ([Two limbs](docs/concepts/upward.md#two-limbs), [Four limbs](docs/concepts/upward.md#four-limbs)); measured against `double` ([results](docs/developer/results/bench-upward.md#float-limbs)): the functions on arrays 0.48 to 0.65 of its time, one operation at a time about its time, but the four-limb products 1.27 to 1.59 times on the AMD EPYC, where their lowest partial products fall in binary32's subnormal range |
| — | The experimental number of four limbs, the first step of Milestone 4, **NOT VERIFIED** when it landed, **PARTLY VERIFIED** since its sum and difference were proved: the opt-in header `kairn/experimental/expansion4.hpp`, `kairn::Expansion<T, 4>` of `float` and `double` under rounding to nearest, its sum, difference, product, square, comparisons and conversions, over four kernels generated from descriptions (`add_4_4`, `sub_4_4`, `mul_4_4`, `sqr_4`: Zhang and Aiken's networks, the product's level 3 as one chain of fused operations) whose claims are UNVERIFIED: $8u^4$ (sum) and $256u^4$ (product) from the literature's automatic search, the square with no published bound, the terms in $\eta$ Kairn's; tested against exact arithmetic (2.2 million results in the quick tier, 21.6 million in each of four builds of the full tier), the largest errors seen $2.0u^4$, $11.0u^4$ and $3.50\eta$, $10.1u^4$ and $2.00\eta$. By the owner's decisions of 2026-12-11: rounding to nearest; experimental now, a looser proof after (a bound with a larger constant, relative to $\lvert x\rvert + \lvert y\rvert$ for the sum), the published constants staying as tested claims; of 2026-12-15: compact certificates first, Rocq's virtual machine in the trusted base, then the sum and the difference, the product, the square; of 2026-12-16: the certificates checked as decoded, with Rocq's built-in integers, strings and arrays in the trusted base of the sum and the difference. Ball, interval, arrays, `Packed`, division and square root of four limbs come later. Version 0.9.0 | step E1 complete, not yet reviewed by the owner: the header, its kernels and their reference pages, its tests in both tiers (exact checks, the oracle on the kernels and on the operators), its measurements ([results](docs/developer/results/bench-expansion4.md)) and its documentation ([concept](docs/concepts/experimental.md)); the sum and the difference proved (version 0.12.0), within $\frac{16}{1-2u}u^4\lvert x \pm y\rvert$ from precision 18, in the real and the IEEE models ([proofs](docs/proofs/index.md#the-four-limb-sum)); the product and the square not yet |
| — | The round-up interval of any number of limbs, between Milestones 2 and 3 and not a milestone: `kairn::upward::Interval<T, K>` in `<kairn/upward_k.hpp>` for `float` and `double` and any `K >= 2` chosen at compile time, `K = 2` and `K = 4` the proved types above unchanged and every other `K` over generic kernels printed from one description for every `K`, the same description the Rocq model of their proofs is printed from; proved for every `K`, nothing unproved shipped; containment only for the generic product, no width claim; first the sum, difference, product and square, the operations with a number and the functions on arrays (the owner's decisions 25 to 28 of 2026-12-10); `K` at most `KAIRN_UPWARD_MAX_LIMBS`, 8 unless a program defines it larger (the owner's decision 29 of 2026-12-11). After a probe of the generic networks, their description and their proofs (`experiments/upward-generic/`); [design](docs/developer/design/upward-k.md#any-number-of-limbs). Version 0.10.0 | complete, not yet reviewed by the owner: the description and its two printers, the public type and its functions on arrays (loops of the scalar kernels; no SIMD form yet), its tests in the quick and full tiers on Linux and macOS (not with MSVC, which the header refuses, or clang-cl) and its documentation ([Any number of limbs](docs/concepts/upward.md#any-number-of-limbs)); its 7 generic kernels proved once for every number of limbs in the audited tree, the products where $4(K-1)^2 \le 2^p$, with a reference page each ([proofs page](docs/proofs/index.md)); its measurements against two and four limbs ([results](docs/developer/results/bench-upward.md#any-number-of-limbs)) |
| — | The operations of a reference interval library on every Kairn type, between Milestones 2 and 3 and not a milestone, in a row of its own (the owner's decisions of 2026-12-14): the list of operations of the interval library TIGHT (GPL-3.0: only its list, whose names are those of IEEE 1788-2015 and of C, is used, no code) on the numbers `Expansion<T, 2>` and the experimental `Expansion<T, 4>`, on `Ball<T, 2>`, the default `Interval<T, 2>` and the round-up intervals of two and four limbs, for `float` and `double` (`double` first where the work is per format), without decorations, exception flags or the exchange format: division, roots, `fma`, the roundings to an integer, minimum and maximum, the width, magnitude, mignitude and relations of IEEE 1788, the cancellative operations, the two-output division, text, constants and the elementary functions. The numbers' algebraic operations get proved error bounds (at four limbs after the four-limb number's own proofs), the enclosures' operations proved containment; the elementary functions of the numbers are tested and marked unverified. In stages S0 to S7 ([plan and state](docs/developer/design/operation-list-plan.md)); stage S1, the exact operations, is version 0.11.0, the four-limb sum and difference proved, an item of its batch, version 0.12.0, and the division, the reciprocal and the square root of two limbs, the first part of Milestone 5 and of stage S2: `x / y`, `x / a`, `a / y`, `recip` and `sqrt` of `Expansion<T, 2>` and `Packed<T, 2>` for `float` and `double`, over ten kernels proved in the real and IEEE models with the published bounds (about $15u^2$, $3u^2$, $\frac{25}{8}u^2$), tested against exact arithmetic in both tiers and on MSVC, measured at 1.5 to 2.4 times a product for a quotient and about one product for a square root, version 0.13.0 | S1, the four-limb sum and difference and the first part of S2 done; what comes next and what remains: the [checklist](#the-operations-of-a-reference-interval-library-checklist) |
| 3 | The CUDA backend, for the kernels and loops that are proved today, with `float` limbs and with `double` limbs: the generated code for the device; the public operations callable from device code, element by element, with helpers for a program that spreads an array over the threads of a warp; a self-test on the device; the oracle's cross-checks run on the devices; and benchmarks of `float` against `double` on the GPUs. No new theorem is planned: by default CUDA's arithmetic is the IEEE arithmetic the proofs are about, which Phase 0 measured on three cards ([environment](docs/developer/design/phase0/environment.md#cuda)). To be measured there: what the device compiler does with a product the program passes in. The scope is the owner's decision of 2026-11-23; what this row held besides is in Milestone 4 | planned; not started |
| 4 | Numbers of three and four limbs: the networks first, marked unverified, then their Rocq proofs. The highest proof risk of the plan. Moved here from Milestone 3 by the owner's decision of 2026-11-23: the conversions of numbers and balls between limb types (`double` limbs to `float` limbs with the enclosure kept, and back), which need a second number format in the generator, its Rocq model and the oracle, and with them the bounds of a ball or an interval as numbers of another limb type ([design](docs/developer/design/milestone2.md#limbs-of-another-type)): two `float` limbs hold 48 bits, fewer than one `double`, so numbers of `float` limbs pass `double` only with four; the Metal backend, with the proofs for flush-to-zero arithmetic that its devices need, its device code and its self-test; and the flush-to-zero variant of the exhaustive tests on emulated formats, which needs those statements to be judged against | planned |
| 5 | Division and square root (two limbs from the existing proofs; three and four limbs by Newton iteration); matrix-vector and matrix-matrix products; dispatch to AVX-512. Division and square root of two and four limbs, of the numbers and of the enclosures, are now planned in the row of the reference interval library's operations above (the owner's decision of 2026-12-14 gives that work a row of its own) | planned; the division, the reciprocal and the square root of two limbs landed in that row as version 0.13.0 |
| 6 | Eight limbs, and a number of limbs chosen at run time. Research: it ends with an algorithm that has an induction proof, or with a documented negative result | planned |
| 7 | Decimal input and output; the elementary functions; a C interface and bindings. Text and the elementary functions of two and four limbs are now planned in the row of the reference interval library's operations above | planned |
| 8 | Release hardening: benchmarks against QD, CAMPARY, MultiFloats.jl, CCCL fpmp2, MPFR and Arb; the full tutorials and the gallery | planned |

Milestones 2 and 3 do not depend on 4, so balls with two-limb centers on the CPU and on the GPU
come before the risky proofs. No release happens before every public operation is proved,
documented and exercised by a tutorial example in CI; the milestones before that are development
snapshots.

### The operations of a reference interval library: checklist

Where the row of the reference interval library's operations stands. The details, the estimates (in
agent-days) and the owner's decisions are on
[its page](docs/developer/design/operation-list-plan.md). The work is paused after the batch that
lands the first stage, the four-limb sum and difference and the item that was marked next, the
division, reciprocal and square root of the two-limb number (the owner's decision of 2026-12-15).

- [x] S0, the probe: division, square root and `exp` on Kairn's types, measured and partly proved
  (outside the library, `experiments/t1-s0/` on the branch `t1-s0-probe`)
- [x] S1, the exact operations, on every type: version 0.11.0
- [x] The four-limb sum and difference proved: version 0.12.0 (the experimental header PARTLY
  VERIFIED; [state](docs/developer/design/operation-list-plan.md#the-four-limb-number))
- [x] The division, reciprocal and square root of the two-limb number, proved: version 0.13.0
  (the first part of S2; [state](docs/developer/design/operation-list-plan.md#the-division-and-the-square-root-of-two-limbs))
- [ ] The rest of S2: `rsqrt`, `hypot`, `pown`, `cbrt` and `fma` of the numbers; the four-limb
  number's division and roots, tested
- [x] The division, reciprocal, `mulRevToPair` and square root of the interval and the ball of one
  limb, proved: version 0.14.0 (the first part of S3;
  [state](docs/developer/design/operation-list-plan.md#the-division-and-the-square-root-of-one-limb-enclosures))
- [x] The division, reciprocal, `mulRevToPair` and square root of the interval and the ball of
  two limbs, each bound widened by the proved error of the two-limb quotient or root, and those of
  the round-up intervals of one and two limbs through the default ones, proved: version 0.15.0
  (the second part of S3; [state](docs/developer/design/operation-list-plan.md#the-division-and-the-square-root-of-two-limb-enclosures-and-of-the-round-up-intervals))
- [ ] The rest of S3: `pown`, `hypot`, `rsqrt`, `cbrt` and `fma` of the enclosures; division and
  roots of the round-up intervals of four and more limbs; the operations of intervals only; an
  option the owner set aside for now ("Straightforward, then measure", 2026-12-17), a dedicated
  division kernel for the round-up intervals (5 to 10 agent-days proved)
- [ ] S4: text (hexadecimal proved, decimal tested) and constants
- [ ] S5, then S6: the elementary functions at two limbs, then at four; `double` first, then `float`
- [ ] The four-limb number's product and square, proved: 8 to 17 agent-days for the product and 2
  to 4 for the square, then 3 to 5 for their IEEE layer
- [ ] On the round-up intervals of two and four limbs, two open questions of S1 for the owner: the
  type that `magnitude()` and `mignitude()` return there, and whether to build `precedes`,
  `strictPrecedes` and `is_singleton()` (about 2 to 4 days at two limbs); then their integer
  roundings (about 2 to 3 days at two limbs)
- [ ] The cancellative difference and sum of two limbs
- [ ] A known test gap: a change of the last digit of the constant in the error term of
  `interval_width_2` is caught by no test
- [ ] Optional, last: the reverse functions (S7)

## Build and test

Needs CMake 3.21 or later and a C++20 compiler, and on x86-64 a CPU with FMA; the tests also need
Python 3. (A project that only uses the library needs CMake 3.18.) From the repository root:

```sh
cmake -S . -B build                      # Release unless CMAKE_BUILD_TYPE says otherwise
cmake --build build
ctest --test-dir build --output-on-failure
cmake --install build --prefix PREFIX    # optional: then find_package(kairn) with PREFIX in CMAKE_PREFIX_PATH
```

With Visual Studio or Xcode, add `--config Release` to the build and `-C Release` to `ctest`. The
tests are the quick tier, the library with this compiler and its flags: cross-checks in which the
oracle judges every kernel compiled on random `binary64` and `binary32` operands, under each
contraction setting of the compiler, the tests of the public interface, whose every operation the
oracle judges too, the stored regression cases and the examples of the documentation. On
2026-11-22, with about 1 200 tests, its test step took 228 to 746 seconds with `--parallel 4` on
the hosted runners of the CI (four to five minutes on Linux and macOS, twelve on Windows; 192
seconds on a developer's Mac), over the two minutes per platform that the plan asks
([Testing](docs/developer/testing.md#time)). The full tier, `ctest --test-dir build/tests/full`, runs the rest:
the same on more operands, every operand of small formats through the generator's interpreter, and
the own tests of the generator, the oracle and the other tools. They are listed in
[Getting started](docs/getting-started/index.md#configure-build-and-test) and explained in
[Testing](docs/developer/testing.md).

The CMake target `kairn::kairn` holds the headers; a program includes `kairn/kairn.hpp`
([a first program](docs/getting-started/index.md#a-first-program)). On x86-64 the kernels need
hardware FMA: compile for such a CPU, or also link `kairn::fma`, which adds the option for your
compiler ([Hardware FMA](docs/getting-started/index.md#hardware-fma)).

## Documentation

The site is built with MkDocs from `docs/` ([how](docs/developer/documentation.md)):

```sh
python3 -m venv .venv
.venv/bin/pip install -r docs/requirements.txt
.venv/bin/mkdocs serve             # http://127.0.0.1:8000
.venv/bin/mkdocs build --strict    # writes site/
python3 docs/tools/check_links.py
```

License: MIT.
