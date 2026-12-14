# Probe S0 of the TIGHT-parity plan: division, square root and `exp` on Kairn's types

A feasibility probe, 2026-12-14, on Kairn 0.10.0 (`d1ce2f7b`). **Nothing here is part of the
library, nothing is shipped, and nothing is verified unless this page says it is machine-checked.**
The reference list of operations is that of the interval library TIGHT (GPL-3.0): only its list of
operation names was used; no code, table, comment or test of TIGHT was read or copied. Every
algorithm here is cited to its published source.

Questions asked of the probe, and where the answers are: division and square root (section 1), one
elementary function end to end (section 2), what the evidence says about which types and what they
cost (section 3).

## Contents

| Path | What |
|---|---|
| `cpp/dw_divsqrt.hpp` | `Expansion<double, 2>`, rounding to nearest: JMP17 DWDivFP3 (Alg. 15), DWDivDW2 (Alg. 17), DWDivDW3 (Alg. 18); LLMPR23 SQRTDWtoDW (Alg. 8) |
| `cpp/upward_res.hpp` | `kairn::upward::Interval<double, K>` (K = 2, 4): division and square root by the residual method, from the type's proved operations only, plus one-limb divisions and roots of doubles under the mode upward |
| `cpp/nearest_res.hpp` | the default `Interval<double, 2>` and `Ball<double, 2>`: division and square root by the residual method from their proved operations, the approximation from `dw_divsqrt.hpp`; and the default interval computed through the ball, bound by bound (`div_via_ball`, `sqrt_via_ball`; `exp_via_ball` in `exp_proto.hpp`) |
| `cpp/exp_proto.hpp`, `cpp/exp_constants.hpp` | `exp` on all four enclosure types by composition (one generic algorithm, an adapter per type); the constants as rigorous enclosures |
| `py/gen_exp_constants.py` | writes `exp_constants.hpp`: enclosures of 1/n!, ln(2)/64 (Cody–Waite pieces and tail), 2^(j/64), in exact rational arithmetic (standard library only) |
| `cpp/check_divsqrt.cpp` | exact checks (the exact integer arithmetic of `tests/api/upward2/exact.hpp`) of every result: containment of every corner quotient and root, excess of each bound over the exact one |
| `cpp/check_exp.cpp` | checks of `exp` against MPFR (rounded down and up at 800 bits on the operand's exact bounds) |
| `cpp/bench_ops.cpp`, `cpp/bench_mpfr.cpp` | times: the prototypes against `+` and `*` of the same type; MPFR as context |
| `rocq/interval/*.v` | certificates of the approximation of `exp` by CoqInterval |
| `rocq/div/DivResidual.v` | the containment theorem of the residual division on the generic round-up interval, by composition of Kairn's proved kernels (closed, one admitted lemma) |
| `results/` | outputs of the runs on an Apple M3 Max (Apple clang 21) and an AMD EPYC 7452 (GCC 13.3, Clang 18.1) |

Build (from the repository root; MPFR only for `check_exp` and `bench_mpfr`):

```sh
c++ -std=c++20 -O2 -frounding-math -ffp-contract=off -Iinclude -Itests/api/upward2 \
    experiments/t1-s0/cpp/check_divsqrt.cpp -o check_divsqrt        # add -march=native on x86-64
c++ -std=c++20 -O2 -frounding-math -ffp-contract=off -Iinclude experiments/t1-s0/cpp/check_exp.cpp \
    -o check_exp -lmpfr -lgmp
c++ -std=c++20 -O2 -DNDEBUG -frounding-math -ffp-contract=off -Iinclude \
    experiments/t1-s0/cpp/bench_ops.cpp -o bench_ops
python3 experiments/t1-s0/py/gen_exp_constants.py > experiments/t1-s0/cpp/exp_constants.hpp
```

The checks were built without `NDEBUG`, so Kairn's checks of canonical operands (`KAIRN_CHECKS`)
were on throughout.

## 1. Division and square root

### 1a. What Flocq 4.2.2 has

Read in the installed Flocq 4.2.2 (`Flocq/Prop/Div_sqrt_error.v`, and a search of all of Flocq,
`Pff` included):

- `div_error_FLX : forall rnd {Valid_rnd rnd} x y, format x -> format y -> format (x - round beta
  (FLX_exp prec) rnd (x / y) * y)` — the remainder of a division is a number of the format, **for
  every rounding (nearest and directed), but only in FLX** (unbounded exponents: no underflow).
- `sqrt_error_FLX_N : (1 < prec) -> forall x, format x -> format (x - Rsqr (round beta (FLX_exp
  prec) (Znearest choice) (sqrt x)))` — **rounding to nearest only, FLX only.**
- Relative errors of the square root: `sqrt_error_N_FLX`, `sqrt_error_N_FLT_ex` (FLT, under
  `emin <= 2 (1 - prec)`), `sqrt_error_N_FLX_round_ex`, `sqrt_error_N_FLT_round_ex`.
- Remainders with an integer quotient: `format_REM`, `format_REM_ZR`, `format_REM_N` (any `fexp`).
- **There is no FLT version** (gradual underflow, Kairn's model) of either remainder theorem.
  The nearest analogue is `mult_error_FLT`, which needs `bpow (emin + 2 prec - 1) <= |x y|`. An
  FLT remainder theorem would need a hypothesis of that kind (the remainder's quantum at least
  `bpow emin`) and is new work.
- IEEE layer: `BinarySingleNaN.Bdiv_correct` and `Bsqrt_correct` give the rounded value for every
  mode `m` (`round_mode m`), with overflow for the division.

What this means: **the round-up intervals do not need the remainder theorems at all.** Under the
mode upward the hardware division and square root are rounded up (`Bdiv`, `Bsqrt` with
`mode_UP`), and their one-limb lower bounds are negations; the residual itself is computed with the
type's proved interval operations. The default types (rounding to nearest) need one-limb directed
quotients and roots: either the remainder's sign (exact remainder: `div_error_FLX` plus an FLT
lemma to write) to get the tightest one-limb bound, or simply the rounded value widened by its
error bound (`Bdiv_correct` with `error_le_half_ulp`), which the residual method makes harmless
since that bound multiplies a residual of order u^K.

### 1b. Prototypes and measurements

**Correctness.** Exact checks of every result, random operands in classes (random; limbs at the
edges; near powers of two; limbs far apart; exponents up to ±900), near-points, narrow, wide and
very wide intervals, mixed signs; quotients that may exceed 2^1020 and divisors containing 0 give
the whole line in the probe and are not checked. **No containment failure in any run.** Worst over
the committed runs (`results/`: on the EPYC 4 million cases per class for the numbers and about 1.2
million per width class for the intervals, with GCC; 300 000 per class with Clang; 200 000 per class on
the M3):

| Type and algorithm | Worst excess of a bound over the exact one, relative to it | Bound (published) |
|---|---|---|
| `Expansion<double,2>` DWDivDW2 (JMP17 Alg. 17) | 6.69 u² (relative error) | 15u² + 56u³ |
| `Expansion<double,2>` DWDivDW3 (JMP17 Alg. 18) | 5.19 u² | 9.8u² |
| `Expansion<double,2>` DWDivFP3 (JMP17 Alg. 15, by a double) | 2.70 u² | 3u² |
| `Expansion<double,2>` SQRTDWtoDW (LLMPR23 Alg. 8) | 2.87 u² | 25/8 u² |
| `upward::Interval<double,2>` division, residual | 9.2 u² | none claimed |
| `upward::Interval<double,2>` square root, residual | 6.0 u² | none claimed |
| `upward::Interval<double,4>` division, residual | 27.0 u⁴ | none claimed |
| `upward::Interval<double,4>` square root, residual | 4.0 u⁴ | none claimed |
| `Interval<double,2>` (default) division, residual | 12.4 u² | none claimed |
| `Interval<double,2>` (default) square root, residual | 8.2 u² | none claimed |
| `Ball<double,2>` division, residual (points) | 10.6 u² | none claimed |
| `Ball<double,2>` square root, residual (points) | 7.1 u² | none claimed |
| `Interval<double,2>` through the ball, division | 14.9 u² | none claimed |
| `Interval<double,2>` through the ball, square root | 11.1 u² | none claimed |

u = 2^-53. The excess is relative to the exact bound; below about 2^(53K + 64) above the
subnormal range (operands or results) only containment is judged, since a K-limb number has less
relative precision there. For balls that are not points the result's width over the exact range's
width was at most 1.0005 (relative widths 2^-40 to 2^-10) and 1.20 (relative widths up to 1/2):
the first-order overestimation of a ball, not of the method.

**Speed**, ns per operation in a throughput loop (`results/bench_ops_*`); the round-up types inside
one `Scope`; operands positive, near points:

| Type | `+` | `*` | division | square root | exp |
|---|---|---|---|---|---|
| M3 Max, Apple clang 21 | | | | | |
| `Expansion<double,2>` (JMP17, LLMPR23) | 2.75 | 2.11 | 2.73 (DW2), 4.11 (DW3), 2.10 (by a double) | 2.40 | — |
| `Interval<double,2>` (default) | 9.44 | 31.7 | 256 | 238 | 956 |
| `Interval<double,2>` through the ball, bound by bound | | | 89.4 | 77.7 | 260 (a point) |
| `Ball<double,2>` | 10.6 | 10.2 | 31.5 | 27.9 | 219 |
| `upward::Interval<double,2>` | 2.71 | 2.03 | 43.1 | 38.8 | 206 |
| `upward::Interval<double,4>` | 14.8 | 15.1 | 356 | 400 | 1437 |
| MPFR 4.2.2, 106 bits, two directed calls | 10.6 | 11.0 | 21.1 | 26.5 | 1783 |
| MPFR 4.2.2, 212 bits, two directed calls | 21.9 | 48.2 | 107 | 194 | 2559 |
| EPYC 7452, GCC 13.3 / Clang 18.1 | | | | | |
| `Expansion<double,2>` | 6.22 / 6.09 | 4.13 / 3.90 | 7.23 (DW2), 12.0 (DW3), 4.81 (by a double) | 6.2 | — |
| `Interval<double,2>` (default) | 26.0 / 23.8 | 83.4 / 76.4 | 591 / 537 | 540 / 484 | 2137 / 1879 |
| `Interval<double,2>` through the ball, bound by bound | | | 200 / 195 | 196 / 179 | 705 / 588 (a point) |
| `Ball<double,2>` | 20.6 / 15.9 | 19.0 / 14.4 | 82.2 / 74.3 | 69.4 / 65.5 | 636 / 524 |
| `upward::Interval<double,2>` | 5.90 / 6.12 | 3.45 / 4.43 | 100 / 98 | 104 / 98 | 442 / 402 |
| `upward::Interval<double,4>` | 27.3 / 26.8 | 40.3 / 34.5 | 502 / 481 | 587 / 554 | 2235 / 2086 |
| MPFR 4.2.1, 106 / 212 bits | 22.6 / 36.0 | 33.4 / 76.5 | 53.3 / 203 | 57.5 / 370 | 3072 / 4498 |

The EPYC was shared (load about 25 to 30 on 128 threads); the times there are less stable.

What the numbers say:

- **Numbers**: the published double-word algorithms cost 1.0 to 2.0 times a product on the M3
  and 1.2 to 2.9 times on the EPYC, well inside their proved bounds.
- **Residual method on the round-up types**: tight (a few units u^K) but **slow relative to the
  type's own product** (19 to 27 times on the M3, 12 to 29 times on the EPYC), and at two limbs
  slower than MPFR's division at 106 bits. It is a long chain of dependent operations (K steps of a
  product by a double and a difference, a product, K sums), latency-bound. A dedicated lane-level
  kernel (one quotient digit per limb, the residual bounded with `fma_ru`) should be several times
  faster (an expectation: it was not prototyped), and it needs its own proof (not a composition).
- **Residual method on the ball**: 3 to 5 times the ball's product; the ball is the cheapest place to
  put division with a containment proof by composition.
- **The default `Interval<double,2>`** pays its expensive product (15 to 24 times the round-up
  one): division 7 to 9 times its product, `exp` 1 to 2 µs.

### 1c. Rocq proofs of double-word division and square root

- **MR22** (J.-M. Muller, L. Rideau, ACM TOMS 48(1), 2022; MIT, copyright 2020 the authors): the
  archive `DW_arithmetic-submitted_paper_release` (from the URL in the paper,
  `www-sop.inria.fr/members/Laurence.Rideau/`; the gitlab project named in its opam file now
  requires a sign-in; SHA-256 `786ae0b8…`, the same archive as Kairn's `proofs/third_party/mr22`)
  has `DWDivFP.v` (2481 lines) and `DWDivDW.v` (2170 lines), Flocq-based, real-number model in
  **FLX (no underflow, no overflow)**. Theorems: `DWDFP3_correct` (DWDivFP3, `4 <= p`, 3u²),
  `DWDDW_correct` (DWDivDW2, `7 <= p`, 15u² + 56u³), `DWDDW3_correct` (DWDivDW3, `14 <= p`,
  9.8u²). **All ten files build on Rocq 9.0.1 and Flocq 4.2.2 with only the import edits Kairn
  already applied to its five imported files** (`mathcomp.ssreflect.ssreflect` replaced by Stdlib's
  ssreflect with three local settings; `From Stdlib` prefixes): no proof script changed, 124 s with
  four jobs. Their assumptions: Kairn's four axioms plus **`DWTimesFP.TwoProd`, a `Parameter`**
  (tied to `Fast2Mult` by a section hypothesis), which Kairn's audit rejects; it must become a
  definition. Statements are over reals, for a parameter `p` and ties to even (`choice`),
  universally quantified as Kairn's are.
- **LLMPR23** (V. Lefèvre, N. Louvet, J.-M. Muller, J. Picot, L. Rideau, ACM TOMS 2023): the HAL
  annex `en_sqrt_dw_coq.tar.gz` (opam `license: "MIT"`; the paper CC BY 4.0) has
  `square_root_flx.v` (main bound `SQRTDW_bounds`, 25/8 u², `5 <= p`) and `square_root_flt.v`
  (underflow handled by case lemmas, under `x >= 2^(2k)` with `2k >= emin + p`). With the same
  import edits and **one** repaired line (a goal already closed in Rocq 9), the three square-root
  files and their dependencies build (the two files on Euclidean norms were not tried).
  Its proofs call CoqInterval's default `interval` twice (`square_root_flx.v`), which makes
  `SQRTDW_bounds` rest on about a hundred assumptions (primitive floats, primitive integers and
  their specification axioms); those two calls must be redone (by hand, or with the instance of
  CoqInterval on Stdlib's `Z` described in section 2b, which keeps Kairn's four axioms).
- **ExpFloat** (L. Théry, L. Rideau, MIT, Rocq 9.2 / Flocq 4.2.2): FMA products and `Fast2Sum`
  with gradual underflow; useful lemmas, no division.

Estimate of the port for `Expansion<T, 2>` (division by a double and by two limbs, square root),
proved in Kairn's IEEE model: the proofs build, so the work is the underflow terms (FLT instead of
FLX, as Kairn did for the products from scratch), replacing `Parameter TwoProd`, the two
`interval` calls, and the statements in Kairn's generated form with the IEEE layer (special values,
overflow): **8 to 12 agent-days** for the three, consistent with the earlier private estimate (7 to
11).

**Containment of the residual division on the round-up interval** (`rocq/div/DivResidual.v`,
compiled against Kairn's proofs at `d1ce2f7b` with Rocq 9.0.1 and Flocq 4.2.2): for the generic
kernels of k limbs (k >= 3, `4 (k-1)^2 <= 2^prec`),

```coq
Theorem div_res_contains (X Y R : state) (qs : list float) :
  ok_k k X -> ok_k k Y -> ok_k k R ->
  (forall y, mem Y y -> y <> 0 /\ mem R (/ y)) ->
  ok_k k (div_res X Y R qs) /\
  (forall x y, mem X x -> mem Y y -> mem (div_res X Y R qs) (x / y)).
```

where `div_res X Y R qs` is the composition the C++ runs on near points (`T_(i+1) = T_i - Y q_i`
with `upward_mul_num_k` and `upward_sub_k`, then `upward_mul_k` by `R`, then `upward_add_num_k` of
each `q_i`), **for every list of floats `qs`** (the partial quotients play no role in soundness).
**It is closed** — 150 lines of proof, `Print Assumptions` lists only Kairn's four axioms — using
only the generated statements' theorems (`upward_sub_k_correct`, `upward_mul_k_correct`,
`upward_mul_num_k_correct`, `upward_add_num_k_correct`). **Admitted** (`recip_state_ok`): that
`R`, a state of one limb and zeros built from Y's heads with two `Bdiv mode_UP`, is canonical and
contains 1/y for every member y of Y (Flocq's `Bdiv_correct` and monotonicity of rounding up).
Not covered: the wide path (two chains on near points of the bounds, joined lane by lane), the
signs (Y < 0 by negation; 0 in Y: the cases of IEEE 1788), the overflow guard, the square root
(the same pattern), K = 2 and K = 4 (the same proof against `Upward2Statements.v` and
`Upward4Statements.v`), and the tie between this model and the C++.

## 2. `exp` end to end

### 2a. Design

One algorithm for every enclosure type (`cpp/exp_proto.hpp`), only operations of the type plus
constants:

1. k = round(x 64/ln 2) from a head (`std::round`, which does not depend on the rounding mode;
   `nearbyint` under the mode upward gave k one too large and failed the range check in the first
   run). Soundness does not depend on k.
2. R = X − k c0 − k c1 − k c2 − k L_tail: c_i doubles of at most 35 bits (so k c_i, |k| < 2^17, is
   an exact product of doubles), L_tail an enclosure of ln(2)/64 − (c0 + c1 + c2) multiplied with
   the type's product by a number (Cody–Waite splitting, W. J. Cody, W. Waite, *Software Manual for
   the Elementary Functions*, 1980; J.-M. Muller, *Elementary Functions*, 3rd ed., 2016). On the
   default interval, multiplying a point by k with the type's product instead widened the result by
   about |x| · 30 u² (its product widens even exact products by its error bound), hence the exact
   products.
3. **Range check at run time**: R inside [−ρ, ρ], ρ = 45/8192 ≥ ln(2)/128, from R's outward heads;
   otherwise the evaluation is not used.
4. P_N(R) by Horner on enclosures of 1/n! (N = 11 for two limbs, 20 for four), plus [−ε, ε],
   ε = 2^-112 (2^-218): **the certificate is |exp(r) − P_N(r)| ≤ ε on [−ρ, ρ]**, P_N the Taylor
   polynomial with exact rational coefficients 1/n!. No Sollya: Taylor polynomials need no fitting
   (Sollya is installed on neither machine; a minimax polynomial would save about 2 degrees at two
   limbs and 3 at four, and would need it).
5. Times the enclosure of 2^(j/64), j = k mod 64 (a table of 64 constants), times 2^q, q = ⌊k/64⌋,
   by the product with a double (in two steps beyond 2^±1000, so that overflow gives +∞ and
   underflow a bound at least 0).
6. Near-point operands (width at most 2^-(53K−24) of the magnitude): one evaluation on X itself.
   Otherwise the two endpoints, each a near point, joined (exp is increasing): the interval Horner
   on a wide R would otherwise overestimate (by about 1% of the width, from the dependency).
7. Special values in the probe: empty, unbounded, results beyond 2^1020 → whole line; a library
   version needs the IEEE 1788 cases (exp(−∞) = 0, half-lines, overflow to [Ω, +∞]).

At four limbs only N, ε and the constants' limbs change; the code is the same template. For the
default interval and the ball, the same code through an adapter (`Ops<E>`).

### 2b. The machine-checked part

**CoqInterval works with Rocq 9.0.1 and Flocq 4.2.2.** Installed in a separate copy of the Rocq
container (not the shared one): `coq-interval 4.11.5` with `coq-coquelicot 3.4.5`,
`coq-mathcomp-ssreflect 2.6.0` (which brings `rocq-elpi`, `rocq-hierarchy-builder` and their OCaml
dependencies), `coq-bignums 9.0.0+rocq9.0`, `coq-flocq 4.2.2`: 41 packages, about 18 minutes.
Licenses: CoqInterval CeCILL-C, Coquelicot LGPL-3.0-or-later, MathComp CeCILL-B: proof-only
dependencies, as Flocq is.

Certificates (`rocq/interval/`), each `forall r, -rho <= r <= rho -> Rabs (exp r - P r) <= eps`
with the polynomial written out in Horner form with rational coefficients:

| File | Range | Degree | ε | Tactic time | File (load + check) | Assumptions |
|---|---|---|---|---|---|---|
| `Exp2L.v` | ±45/8192 | 11 | 2^-112 | 0.18 s | 5.0 s | 55 |
| `Exp2LZ.v` | ±45/8192 | 11 | 2^-112 | 0.46 s | 5.9 s | **4 (Kairn's)** |
| `Exp4L.v` | ±45/8192 | 20 | 2^-218 | 0.29 s | 5.2 s | 55 |
| `Exp4LZ.v` | ±45/8192 | 20 | 2^-218 | 1.77 s | 6.9 s | **4** |
| `ExpWide2LZ.v` | ±7/20 (no table) | 23 | 2^-112 | 1.39 s | 6.4 s | **4** |
| `ExpWide4LZ.v` | ±7/20 (no table) | 45 | 2^-218 | 8.29 s | 13.6 s | **4** |
| `ConstZ.v` | ln 2 and 2^(37/64) to about 2^-280 | | | 0.37 s, 0.78 s | 8.3 s | **4** |

**Axioms.** CoqInterval's default tactic computes with floats on Bignums, which rest on Rocq's
primitive 63-bit integers: `Print Assumptions` then lists Kairn's four axioms plus 25 `PrimInt63`
primitives and 26 `Uint63Axioms` specifications (51 more, `results/coqinterval_assumptions_and_times.txt`).
**Instantiating the tactic's functor on the floats of `Interval.Float.Specific_stdz`** (Stdlib's
`Z`), as the `*Z.v` files do,

```coq
Module SFZ2 := SpecificFloat StdZRadix2.
Module ITZ := IntervalTactic SFZ2.
... ITZ.Private.do_interval constr:((i_taylor r :: i_degree 14 :: i_prec 160 :: nil)%list).
```

leaves **exactly Kairn's four allowed axioms**, at 2.5 to 6 times the tactic's time — still
seconds. (`ITZ.Private` is an internal name of CoqInterval 4.11.5: a dependency on it should be
pinned, or the instance asked of the authors as a supported entry point.) The risk the plan named
first, that certificates near 2^-215 are too slow, is retired: 1.8 s with the table, 8.3 s without.

**The approximation bound for two limbs is closed** (`Exp2LZ.v`, four axioms), and for four limbs
(`Exp4LZ.v`).

**What remains between that and an audited containment theorem for the kernel**:

1. The constants as states of the type, each with a lemma: the 1/n! (exact rationals: a
   computation), ln(2)/64's pieces and tail (from `ConstZ.v`-style enclosures of ln 2), the 64
   entries of 2^(j/64) (64 lemmas of `ConstZ.v`'s kind, or the integer-root argument the generator
   uses: lo^64 ≤ 2^j ≤ hi^64 in exact arithmetic), and their limbs as the generator prints them.
2. The exactness of the products k c_i (one Flocq lemma: an integer of 17 bits times a float of 35).
3. The identity exp(x) = 2^q 2^(j/64) exp(r) for x = (64q + j) ln(2)/64 + r (Stdlib's `exp_plus`,
   `Rpower`).
4. The composition, as `DivResidual.v` does for the division: the reduction steps, the run-time
   range check (from the heads: a lemma that heads bound the members), Horner as a fold with the
   invariant "H contains P_n(r)", [−ε, ε] from the certificate, the products by the table entry
   and by 2^q, the endpoint path and its join; and the special values in Kairn's vocabulary.
5. **The tie between the C++ and the model.** Kairn's kernels are generated from one description
   (the IR, or `upward_generic.desc` for any K) printed both as C++ and as the Rocq model;
   compositions of kernels are today written by hand in C++ and "argued, not proved". A proved
   `exp` needs the composition itself in the generator (calls of kernels, loops over constant
   tables, a run-time test), or a hand-written model reviewed against the C++. This is the main
   design decision of stage S5, not a proof difficulty.
6. The same for each type the owner chooses: the composition proof is per type (each has its own
   statements and vocabulary); items 1 to 3 and the certificates are shared.

### 2c. The prototype on two limbs, and the others

Against MPFR (Mac: MPFR 4.2.2 from Homebrew; Linux: the system's MPFR 4.2.1), `exp` rounded down and
up at 800 bits on the exact bounds of the operand; up to 200 000 operands per class on the EPYC
(`results/epyc_check_exp_gcc_200k.txt`), classes |x| < 2^-60, |x| < 1/256, |x| < 20,
−708 < x < 709, x within 2^-40 of k ln(2)/64, −745 < x < −708 (subnormal results: containment
only), and wide operands [a, a + w], w from 2^-40 to 8. **No containment failure.** Worst excess of
a bound over the exact one, relative to it, over the point classes:

| Type | Worst excess | Mean (upper bound) | Wide operands: excess over the exact width |
|---|---|---|---|
| `upward::Interval<double,2>` | 20.7 u² | about 6 u² | at most 2.2 × 10^-19 of it |
| `upward::Interval<double,4>` | 80.5 u⁴ | about 6.5 u⁴ | at most 9.6 × 10^-51 of it |
| `Interval<double,2>` (default) | 24.0 u² | about 15 u² | at most 2.8 × 10^-19 of it |
| `Interval<double,2>` through the ball, bound by bound | 20.2 u² | about 15 u² | at most 2.5 × 10^-19 of it |
| `Ball<double,2>` | 16.3 u² | about 12 u² | at most 2.3 × 10^-16 of it |

(u² |v| = 2^-106 |v| is about half a unit in the last place of the second limb when that limb is as
large as it can be.) Time: see the table of section 1b — two limbs on the
round-up type 205 ns (M3) and 440 ns (EPYC), the ball about the same, the default interval 1 to 2 µs,
four limbs 1.4 to 2.3 µs; MPFR's interval of `exp` (two calls) 1.8 to 3.1 µs at 106 bits. The
Horner chain is latency-bound; Estrin's scheme, or evaluating the two endpoints interleaved, would
shorten it (not tried).

## 3. Which types, and what it costs

What the measurements say about the four kinds of type (double limbs):

1. **`Expansion<T, 2>`**: division and square root by the published algorithms cost 1.0 to 2.9 times a
   product and stay within their proved bounds; their Rocq proofs exist (MIT) and build on Kairn's
   Rocq and Flocq; the port is the underflow and IEEE layers.
2. **`Ball<T, 2>`** is the cheapest enclosure to extend: residual division 3 to 5 times its product,
   `exp` about 220 ns on the M3 (MPFR's interval of `exp` at 106 bits: 1.8 µs), tight (at most about
   20 u² on points), containment by composition of its proved kernels, and portable (no rounding
   mode, MSVC included).
3. **The default `Interval<T, 2>`** pays for its product (31 to 83 ns). Computed **through the ball,
   bound by bound** (each bound of the result a bound of the ball's result on a point; exact
   conversions in, outward conversions out), division is 2.9 times faster (89 against 256 ns on the
   M3; 2.7 to 3.0 times on the EPYC), the square root 2.7 to 3.1 times, `exp` on a point 3.0 to 3.7
   times (260 against 956 ns on the M3), and as tight (at most about 15 u² for division, 20 u² for
   `exp`). Its containment proof is the ball's plus the
   conversion theorems, so this type costs little once the ball has the operation.
4. **`upward::Interval<T, 2>`** has the fastest sum and product, but the residual division is a long
   dependent chain (43 ns on the M3, slower than MPFR's division at 106 bits) and its `exp` costs what
   the ball's does (206 against 219 ns). Fast division needs a dedicated lane-level kernel and its own
   proof (not prototyped).
5. **`upward::Interval<T, 4>`** (and `K`) is the only proved four-limb enclosure; the same code works
   there: `exp` 1.4 to 2.3 µs (MPFR's interval at 212 bits: 2.6 to 4.5 µs), division 356 to 502 ns
   (MPFR: 107 to 203 ns, faster).
6. The **certificates** are shared by every type at a given precision and cost seconds.

**Recommendation for "which types"**: the numbers get division and square root proved and the
elementary functions tested (the midpoint of the ball's result); **`Ball<T, 2>` is the engine** of the
two-limb enclosures (division, roots, elementary functions, containment proved); **the default
`Interval<T, 2>` is computed through the ball, bound by bound** (proved by composition with the
conversions); **`upward::Interval<T, 4>`** (generic `K`) gets the same functions for four limbs;
`upward::Interval<T, 2>` gets division and square root (so the family is complete) and the elementary
functions only if uniformity of the round-up family matters, since for them it is not faster than the
ball.

**Revised estimates**, agent-days, `double` limbs (stages of the plan; S1 and S4 not revised):

| Part | Tested only | Proved | Plan (tested / proved) |
|---|---|---|---|
| S2 numbers: division, roots, `fma` (two limbs proved; four limbs tested, then proved after the four-limb arithmetic) | 7–10 | 27–44 | 8–12 / 30–49 |
| S3 once: compositions in the generator, one-limb directed division and root in the IEEE model, the IEEE 1788 division cases | 2–3 | 4–8 | |
| S3 `Ball<T, 2>` | 2–3 | 4–7 | |
| S3 `Interval<T, 2>` through the ball (natively: 2–3 / 4–7) | 1 | 1–2 | |
| S3 round-up, two and four limbs and `K` (residual; a fast two-limb division kernel +2–3 / +5–10) | 2–4 | 5–9 | |
| **S3 total, all four** | **7–11** | **14–26** | 6–9 / 15–26 |
| S5 on the ball (the 38 functions, the first engine: constants, certificates, reductions, Payne–Hanek, `erf`/`erfc`) | 12–22 | 30–55 | |
| S5 `Interval<T, 2>` through the ball | 2–4 | 5–10 | |
| S5 round-up two limbs (optional) | 3–6 | 10–20 | |
| **S5 total, three types** | **17–32** | **45–85** | 18–34 / 50–105 |
| **S6** round-up four limbs and `K` | 5–10 | 10–20 | 10–18 / 25–45 |

Totals of S2, S3, S5 and S6 by option (proved, tested only in parentheses): numbers and the ball and
the default interval through it, **71–126 (26–43)**; the same plus the round-up types of two and four
limbs, **96–175 (36–63)**; the same without the round-up type's elementary functions at two limbs,
**86–155 (33–57)**. The plan's figure for the same stages was 120–225 (42–73). What lowered it: the
certificates' time and axioms (risk 1 of the plan) are settled, the compositions' proofs are short
(`DivResidual.v`), the four-limb functions reuse the two-limb code, and the default interval rides on
the ball. What did not change: Payne–Hanek reduction for huge trigonometric arguments, `pow`,
`erf`/`erfc`, the IEEE 1788 case analysis of non-monotone functions, and the design of compositions in
the generator (the tie between C++ and model), which these figures assume is done once.

## Admitted, and other limits of the probe

- `DivResidual.v`: `recip_state_ok` (Admitted).
- No other Admitted. The CoqInterval certificates are closed; the MR22 and LLMPR23 files were built
  only to measure the port and are not stored here (third-party archives).
- The C++ is a prototype: special values partly handled (see above); no MSVC; no `float` limbs; the
  margins of the one-limb reciprocal enclosures of `nearest_res.hpp` (2^-50) are an argument, not a
  proof.
