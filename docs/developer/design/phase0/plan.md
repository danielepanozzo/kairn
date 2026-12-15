# Plan: testing, documentation, milestones, performance

## Testing

Proofs are the guarantee. Tests look for what proofs do not cover: a wrong theorem statement, a
generator bug, a compiler, the hardware ([trusted base](verification.md#trusted-base)).

**Oracle.** A separate program under `oracle/`, sharing no code with the library or the
generator. Exact dyadic rationals on GMP for $+$, $-$, $\times$, `fma`, conversions, sums and dot
products; MPFR and Arb enclosures for quotients, square roots, elementary functions and decimal
I/O, with the precision doubled until the verdict is decisive. The two are cross-checked on a
sample, and the checker is itself tested by injecting wrong results and wrong bounds. Phase 0
already works this way at small scale: every experiment's numbers come from a checker written
with Python rationals, separate from the code under test, and the tracer includes a negative
control.

**Cases** are text lines of hexadecimal floats: operation, $(T, k)$, operands, oracle result or
enclosure, bound. Generation is counter-based, so case $i$ of a generator and seed is computed
without generating the others.

**Checks on every case**: containment (for enclosure operands, also sampled exact points inside
them); measured error against the proven bound, recording the largest error-to-bound ratio per
operation so that loose bounds show up too; the normalization invariant on every result; special
values. Every backend is checked against the oracle, never against another backend.

**Strata**: the full exponent range; catastrophic cancellation; near overflow; near underflow and
subnormals (and below $\lambda$ for Metal); powers of two and ties; limbs at the extremes of the
invariant ($x_{i+1} = \pm\tfrac12\mathrm{ulp}(x_i)$, and the non-unique representations); long
carry chains; sums and dot products with prescribed condition numbers; enclosures that contain
zero or are degenerate, huge, empty or unbounded; for elementary functions, hard-to-round and
large arguments. An adversarial search maximizes error over bound, seeded with near-misses from
the proofs.

| Tier | Content | Runs |
|---|---|---|
| Quick | A checked-in corpus: edge cases of every stratum, all regressions, a small random sample. Under 2 minutes per platform. Includes every documentation example. | Every commit, every platform, also under QEMU |
| Brute force | Generated from seeds, sized by a time budget (3 to 4 hours per machine), all cores and GPU batches. Reports cases per stratum, cases per second, the largest error-to-bound ratio per (operation, T, k, backend), and the worst operands. | Nightly and before each milestone report, on each real machine |
| Exhaustive | The generated scalar kernels instantiated on an emulated format ($p = 8$ to $11$, a small exponent range, gradual and flushing variants): all operand combinations for small $k$ where feasible, dense sampling otherwise. | Part of the brute-force run |

A containment failure or a bound violation blocks release; the failing case is shrunk, added to
the quick corpus, and classified (statement, generator, code, compiler, hardware). For
`UNVERIFIED` operations the brute-force maxima are reported as empirical and never as bounds.
Benchmarks run separately.

**Machines.**

| Machine | Covers | Gap |
|---|---|---|
| Apple M3 Max | AArch64 NEON, Apple clang, GCC, Metal | — |
| Linux workstation (Threadripper 3995WX, GeForce RTX 3080 Ti) | x86-64 AVX2, GCC, Clang, CUDA on a consumer GPU | Shared and loaded (load average 117 during Phase 0) and its disk is 98% full: fine for GPU runs, poor for timing |
| Linux server (EPYC 7452, RTX A5000 and RTX 6000 Ada) | x86-64 AVX2, CUDA, containers (the Rocq toolchain ran here) | Workstation GPUs, same 64:1 `double` penalty as GeForce |
| Windows machine (Intel, 20 threads) | MSVC 19.52 | No clang-cl, no ARM64 cross tools, no GPU |
| — | **AVX-512** | **None of the four machines has AVX-512.** The AVX-512 path can be tested for correctness under Intel SDE or on a hosted runner, but not benchmarked |

See [D10](decisions.md#d10-test-infrastructure).

## Documentation outline

MkDocs with Material, following the wildmeshing-toolkit site's structure and conventions
(`mkdocs.yml`, pinned `docs/requirements.txt`, `gen-files` and `literate-nav`, MathJax through
`pymdownx.arithmatex`, snippets with section markers, tabs linked across the site, `--strict`
builds in CI, Doxygen under `/api/`).

```
Home                      what it is, what it guarantees, where to go next
Getting started           installation (CMake package, flags per compiler) · a first program ·
                          choosing T and k (leads with the range table) · troubleshooting
                          (fast-math, contraction, FTZ/DAZ, Metal self-test, UNVERIFIED)
Concepts                  expansions and normalization · precision versus magnitude · intervals,
                          balls, BallVector · what "correct" means · the floating-point contract ·
                          thread safety · verified versus UNVERIFIED · CPU versus GPU, float versus double
Tutorials                 accurate sum and dot product · dense linear algebra and a verified solve ·
                          ODE stepping on CUDA and Metal · interval Newton · orientation predicate ·
                          elementary functions · decimal I/O · making a templated library generic
                          over float, double and k-numbers · Python, Julia and Rust through the C ABI
Gallery                   error versus bound, throughput per backend and k, from stored results
Reference                 one generated page per operation · C ABI · Doxygen C++ API
Proofs                    how to check them locally · map from each plain-math theorem to its
                          formal statement · the axioms
Developer guide           architecture and the generator · adding an operation end to end ·
                          testing tiers · benchmarks · writing documentation · contributing ·
                          design notes (this report) and the decisions log
About                     citing · changelog · license · related libraries
```

Conventions carried over from the template:

- **Reference pages are generated at build time** from the generator's metadata (algorithm,
  citation, bound, preconditions, theorem name and file, verification status, the printed axioms)
  and from the latest stored brute-force results. A `--check` mode fails CI when an operation
  lacks a doc, a bound or a reference entry.
- **Every example is a file** under `docs/examples/{cpp,cuda,metal,python,c}/`, included with
  snippet markers, built and run by ctest in the quick tier, and checking its own output. A page
  never contains example code that is not in one of those files.
- Every public entity has a Doxygen comment, and Doxygen warnings fail the build.
- Pages are written for a reader who knows C++ but not error analysis, and every claim about a
  bound links to its reference page.

This report lives under *Developer guide → design notes*. It is written in Markdown that both
GitHub and MkDocs render; the site skeleton itself is a Milestone 1 deliverable.

## Milestones

Each milestone ends with a short report (what is done, bounds proven, brute-force results,
benchmarks, docs added, open issues) and ships the documentation for what it added.

| # | Content | Exit criteria | Main risk |
|---|---|---|---|
| 0 | This report | Your review | — |
| **1** | **Vertical slice**: `double`, $k = 1, 2$; $+$, $-$, $\times$ (accurate and fast addition, operations with a `T` operand, `ldexp`, comparisons, conversions to `T`); scalar, AVX2, NEON; `Ball`; generator; Rocq proofs with gradual underflow; oracle with quick and brute-force tiers; CI with the flag matrix and the object-code check; self-test and environment check; site skeleton (Home, Getting started, one tutorial, generated reference) | Every shipped operation has a checked theorem; brute force clean on Mac, Linux, Windows; `mkdocs build --strict` passes | Porting the double-word proofs to gradual underflow is the unknown in the estimate |
| 2 | `float` limbs (they came in Milestone 1, whose proofs hold for every precision from a small minimum: [report](../../results/milestone1.md); noted on 2026-11-21); `Interval`; `BallVector` and the first batch kernels (sum, dot, axpy, convolution, `norm_upper`, accumulator); SoA containers and the packed SIMD type; exhaustive tier on emulated formats. Added at the review of Milestone 1 (2026-11-20): the enclosure interface shared by `Interval` and `Ball`; the building blocks as public functions; k-numbers built at compile time from an integer or a rational; each cross-check of the quick tier in one process | Same, plus the first client's ball path can be written against it | Interval tightness constants |
| — | **The round-up interval**, between Milestones 2 and 3 and not a milestone (the owner's decisions of 2026-11-24 and 2026-11-25, [log](decisions.md#decisions-log)): the opt-in header `kairn/upward.hpp`, an interval of one limb of `float` or `double` kept in one SIMD register and computed under the rounding mode upward, for speed, with every special case answered as `Interval<T, 1>` answers it; its scopes, which set the mode, its functions on arrays, its self-check, its compile-time guard of the options and the CMake target `kairn::upward`; 24 kernels of a family of their own in the generator, the oracle and the IEEE model, with four new operations of the IR ([design](../upward.md)). The default types do not change. Version 0.4.0 | Every kernel of the family proved; its tests pass on every compiler of CI, MSVC in a job of its own; the measurements rerun on the shipped code; the owner's review | The register printers; code without barriers next to a scope's boundary, which no barrier of the header can order; MSVC's weaker assurance (an operation sunk below a scope's end, and two modules) |
| — | **The round-up interval of two limbs**, between Milestones 2 and 3 and not a milestone ([design page](../upward-multi.md), whose Decisions list what the owner decided on 2026-12-08): the opt-in header `kairn/upward2.hpp`, `kairn::upward::Interval<double, 2>` and its functions on arrays, over 21 kernels generated from listings and stated in the model of IEEE 754 rounded upward, replacing the experimental two-limb header, which is removed with no alias; the one-limb type becomes `Interval<T, K = 1>` ([concept](../../../concepts/upward.md#two-limbs)). Version 0.6.0 | Steps M0 to M9 of the design page: every kernel proved (the [proofs page](../../../proofs/index.md)); the type and its tests in both tiers on every compiler of CI but MSVC, which the header refuses, and clang-cl, which is not tested; the benchmarks redone ([results](../../results/bench-upward.md#two-limbs)) and the reference pages; the owner's review | The products' fast-path lemmas (step M7); the generated code's speed against the experimental header's |
| — | **The experimental intervals of two and four limbs rounded upward**, between Milestones 2 and 3 and not a milestone, **NOT VERIFIED** (the owner's decision recorded on 2026-11-28, [log](decisions.md#decisions-log)): the opt-in headers `kairn/experimental/upward2.hpp` and `kairn/experimental/upward4.hpp`, with functions on arrays, intervals of two and four limbs of `double` computed under the rounding mode upward like the round-up interval; written by hand, with no kernel, no claim and no proof, on `main` so that clients can experiment while the proofs are worked on: the stated exception to the rule that every shipped bound is machine-checked ([concept](../../../concepts/experimental.md)). Not Milestone 4's $k = 3, 4$, which are numbers, balls and intervals under rounding to nearest, generated and proved. Version 0.5.0. Both headers have since been removed, with no alias: two limbs in version 0.6.0 (the row above), four limbs in version 0.7.0 (the row below) | Opt-in and marked NOT VERIFIED in every header and page that names them; their exact checks in both tiers pass on every compiler of CI but MSVC and clang-cl, which are excluded; the owner's review of the timings and of the draft pull request. No proof is required to land; leaving the experimental status needs a checked proof of every operation | No proof yet: a result outside the exact range on operands the checks never tried, which nothing excludes; the four-limb networks, whose proofs would be new work; an interface that the proofs may change |
| — | **The round-up interval of four limbs**, between Milestones 2 and 3 and not a milestone ([design page](../upward-k.md); the owner's decisions of 2026-12-09, [log](decisions.md#decisions-log)): `kairn::upward::Interval<double, 4>` in `<kairn/upward4.hpp>`, its networks and their real-model theorems written once for every number of limbs and instantiated at four, the IEEE layer per size; it replaces the experimental four-limb header and the two-limb design page's four-limb steps Q0 to Q4. Stage 1 in version 0.7.0 ([concept](../../../concepts/upward.md#four-limbs)); of stage 2, the width bounds proved in the real model only: the sum's for every number of limbs, the product's at three and four limbs under a condition on the operands' limbs (decisions 23 and 24; false for the generic product from six limbs) | Stage 1: every kernel's soundness proved (a canonical result, empty exactly when an operand is, containment, the bounded results within $\Omega$); the type and its tests in both tiers; the speed gate against the experimental header; the owner's review. Stage 2: the width bound | The generic width bound and the lemma on the fallback's passes it needs (a per-size proof is the fallback); the time to check the four-limb listings by computation |
| — | **The experimental number of four limbs**, the first step of Milestone 4's $k = 4$, **PARTLY VERIFIED** (the owner's decisions of 2026-12-11, [log](decisions.md#decisions-log): rounding to nearest; experimental now, a looser proof after; of 2026-12-15: compact certificates first, Rocq's virtual machine in the trusted base, then the sum and the difference, the product, the square; and of 2026-12-16: the certificates checked as decoded, with Rocq's built-in integers, strings and arrays in the trusted base of the sum and the difference): `kairn::Expansion<T, 4>` in the opt-in `<kairn/experimental/expansion4.hpp>`, `float` and `double`, its sum, difference, product, square, comparisons and conversions, over four generated kernels (`add_4_4`, `sub_4_4`, `mul_4_4`, `sqr_4`) whose claims are UNVERIFIED, the published constants ($8u^4$, $256u^4$) and Kairn's (the square's, the terms in $\eta$) tested and not proved ([concept](../../../concepts/experimental.md)); after the feasibility probe `experiments/expansion4/`. Later in the same line: the proofs (a bound with a larger constant, relative to $\lvert x\rvert + \lvert y\rvert$ for the sum; the sum and the difference are proved in version 0.12.0, relative to $\lvert x \pm y\rvert$ with the constant $\frac{16}{1-2u}$ from precision 18, [proofs](../../../proofs/index.md#the-four-limb-sum)), then ball, interval, arrays, `Packed`, division and square root of four limbs | Step E1: the header and its kernels, every claim labelled unproved, exact checks and the oracle in both tiers, measurements; the owner's review. The proof step: each kernel's claim proved, with the constant it proves | The proofs: the published constants come from an automatic search with no counterpart in the library's proofs (the probe's verdict: feasible with a looser constant) |
| — | **The round-up interval of any number of limbs**, between Milestones 2 and 3 and not a milestone ([design page](../upward-k.md#any-number-of-limbs); the owner's decisions 25 to 28 of 2026-12-10 and 29 of 2026-12-11, [log](decisions.md#decisions-log)): `kairn::upward::Interval<T, K>` in `<kairn/upward_k.hpp>` for `float` and `double` and any `K >= 2` chosen at compile time; `K = 2` and `K = 4` the proved types unchanged, every other `K` over generic kernels printed for every `K` from the one description whose Rocq model their proofs are about; containment only for the generic product, no width claim; first the sum, difference, product and square, the operations with a number and the functions on arrays ([concept](../../../concepts/upward.md#any-number-of-limbs)) | Every generic kernel proved for every `K` it runs at (nothing unproved shipped); the type and its tests in both tiers on every compiler of CI but MSVC and clang-cl; its benchmarks against two and four limbs; the owner's review | Compile time and code size, which grow with `K` (the product as $K^3$): a cap on `K` by default; the functions on arrays, loops of the scalar kernels until a SIMD form |
| — | **The operations of a reference interval library**, between Milestones 2 and 3 and not a milestone, in a row of its own ([plan and state](../operation-list-plan.md); the owner's decisions of 2026-12-14 to 2026-12-16, [log](decisions.md#decisions-log)): the list of operations of the interval library TIGHT (GPL-3.0: its list only, whose names are those of IEEE 1788-2015 and of C, no code) on `Expansion<T, 2>`, the experimental `Expansion<T, 4>`, `Ball<T, 2>`, the default `Interval<T, 2>` and the round-up intervals of two and four limbs, `float` and `double` (`double` first where the work is per format), without decorations, exception flags or the interchange encoding; in stages, S0 (a probe) to S7 (the reverse functions, optional and last). Stage S1, the exact operations, in version 0.11.0; the four-limb sum and difference proved, an item of its batch, in version 0.12.0 | Per stage: every operation of the numbers with a proved bound at two limbs (four limbs tested until the four-limb arithmetic is proved), every operation of the enclosures with proved containment, the elementary functions of the numbers tested and marked unverified, text in hexadecimal proved and in decimal tested; the tests in both tiers; the owner's review | The tie between the C++ of a composition of kernels and its Rocq model; Payne and Hanek's reduction, `pow`, `erf` and `erfc`; the speed of the residual division on the round-up types; the proof of the four-limb number's product |
| 3 | The CUDA backend for the kernels and loops proved by the end of Milestone 2, with `float` and with `double` limbs: device code from the same descriptions, the public operations callable from device code element by element, warp helpers, the device self-test, the oracle's cross-checks on the devices, float-versus-double benchmarks on the GPUs. No new theorem: CUDA's default arithmetic is the IEEE arithmetic of the proofs ([environment](environment.md#cuda)). Scope decided by the owner on 2026-11-23 ([log](decisions.md#decisions-log)); until then this row also held the Metal backend with the flush-to-zero proofs, the conversions between limb types (moved here from Milestone 2 on 2026-11-20) and the flush-to-zero variant of the exhaustive tier ([deviation 27](decisions.md#deviations-from-the-brief-flagged)), which are now in Milestone 4 | Every public operation of the proved kernels gives on the three GPUs the bits it gives on the host, and the oracle is clean on the devices | The device compiler at the boundary with the program's own products (contraction; a square's guard); the hosted runners have no GPU, so the device tests run on the test machines |
| 4 | $k = 3, 4$: networks first behind `UNVERIFIED`, then their Rocq proofs. Moved here from Milestone 3 by the owner's decision of 2026-11-23: the conversions of numbers and balls between limb types, which need a second format in the generator's IR, in the Rocq model and in the oracle ([design](../milestone2.md#limbs-of-another-type)), with `lower_as<U>` and `upper_as<U>` for a limb type other than the enclosure's; the Metal backend, with the flush-to-zero proofs, its device code and self-test; the flush-to-zero variant of the exhaustive tier on emulated formats ([deviation 27](decisions.md#deviations-from-the-brief-flagged)). A remark of the authors, not a decision: this row now holds two bodies of proof work, the networks of three and four limbs and the flush-to-zero model, and may be split when it is planned | Proofs checked, or an explicit report that a route failed and which is next; for what moved here, the same on the M3's GPU as on the host under the flush-to-zero model | **Highest proof risk of the plan**, and with it now the flush-to-zero proof framework |
| 5 | Division and square root ($k = 2$ from the existing proofs; $k = 3, 4$ by Newton iteration); gemv, gemm; AVX-512 dispatch. Division and square root of two and four limbs, of the numbers and of the enclosures, are now planned in the row of the reference interval library's operations above (the owner's decision of 2026-12-14 gives that work a row of its own) | Proofs checked for $k = 2$; others may stay `UNVERIFIED` | No AVX-512 hardware |
| 6 | $k = 8$ and runtime $k$ | An algorithm with an induction proof, or a documented negative result | **Research** |
| 7 | Decimal I/O; elementary functions; C ABI and bindings. Text and the elementary functions of two and four limbs are now planned in the row of the reference interval library's operations above | One checked proof per function and format | Volume |
| 8 | Release hardening: benchmarks against QD, CAMPARY, MultiFloats.jl, CCCL fpmp2, MPFR and Arb; full tutorials and gallery | The brief's release conditions | — |

Milestones 2 and 3 do not depend on 4, so the first client's use case (balls with 2-limb centers
on CPU and GPU) is served before the risky proofs. No release happens before every public
operation is proved, documented and exercised by a tutorial example in CI; milestones before that
are development snapshots.

## Performance targets

**Workload priority** (proposal, [D8](decisions.md#d8-workload-priority)):

1. **Verified computation with balls**: `BallVector` sums, scalings, convolutions and norms at
   $k = 2, 4$ on CPU and GPU. It is the only workload with a real client waiting.
2. **Linear algebra**: dot, gemv, gemm. It is where published baselines exist to compare with.
3. **Elementwise GPU loops** (simulation, ODE steps): the float-versus-double question lives here.
4. **Geometric predicates**: last, because a predicate wants the sign of one expression, which
   adaptive exact arithmetic already does well; k-numbers help mostly as the filter stage.

**Non-rigorous operations within 1.2× of the fastest library.** The fastest published scalar
algorithms at $k = 2, 3, 4$ are the networks Kairn adopts, so parity of the networks is by
construction. Three things Kairn does that the baselines do not, and whose cost Milestone 1 must
measure against the 1.2× budget: the opaque product (an FMA in place of a multiplication), the
canonicalization of non-finite results ([D5](decisions.md#d5-non-finite-results)), and the
environment check at batch entry. If the default configuration misses the target, the
`kairn::finite::` variants are the like-for-like comparison, and the report will show both.

**Rigorous operations faster than MPFR and Arb.** A 2-limb ball product is one 9-flop kernel and
about ten `T` operations for the radius. The baselines' authors report their unverified 2- to
4-limb arithmetic at 35 to 41 times the speed of MPFR and FLINT on BLAS kernels
([ZA-SC25](references.md#za-sc25)); a factor of two or three for rigor leaves a wide margin. Not
measured in Phase 0.

**GPU: float limbs or double limbs.** Measured on the three NVIDIA cards: `float` runs 69 times
faster than `double`; a 2-limb `float` multiply-add is 2.5 times faster than a plain `double`
one, and 72 times faster than a 2-limb `double` one. For a precision target of about 48 bits or
90 bits the `float`-limb number wins by a large factor *as long as the data stays above the range
thresholds of [Numbers](numbers.md#precision-depends-on-magnitude)*; the per-precision crossover
with all $k$ and with memory-bound kernels is a Milestone 3 benchmark. These are compute-bound
numbers from one synthetic kernel, not predictions for real workloads.
