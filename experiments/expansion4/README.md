# Four-limb expansions, `Expansion<T, 4>`: feasibility probe (step P4)

**EXPERIMENT. Nothing here is part of the library, and no bound stated here is proved unless it is
marked *machine-checked*.** The probe answers two questions before the plan's 30 to 40 agent-days
are spent on `kairn::Expansion<T, 4>` (float and double): can the four-limb sum, product and square
of rounding to nearest be written in Kairn's rule form and proved, and at what constant and cost
(Part A); and, since the rounding mode of the number type is not decided (the owner's decision of
2026-12-10: a two-day probe first, the mode left open, more information asked on nearest against
round-up), how a four-limb number rounding upward compares with one rounding to nearest, in
accuracy, in what is already proved and in speed (Part B). Every claim carries one label:

- *machine-checked*: a Rocq 9.0.1 + Flocq 4.2.2 theorem, closed, in `rocq/` (this probe) or in
  `proofs/theories/` (the library);
- *measured*: computed by the programs here, exactly (integer arithmetic), on the cases said;
- *argued*: an argument in prose, not checked by a machine;
- *from the literature*: with the reference ([Sources and licences](#8-sources-and-licences)).

The model: a binary format of precision $p$ with gradual underflow below $\eta = 2^{e_{\min}}$,
$u = 2^{-p}$; a four-limb expansion $x_0 + x_1 + x_2 + x_3$ is *normalized* (the "strongly
nonoverlapping" invariant) when $x_i = \mathrm{RN}(x_i + x_{i+1})$ for $i = 0, 1, 2$, the
two-limb `normalized_2` pair by pair, and an *upper expansion* when $x_i = \mathrm{RU}(x_i +
x_{i+1})$ (the round-up interval's lanes). $v$ is the exact result, $\rho$ its magnitude.

## 0. The answers in short

**Part A, the four-limb number rounding to nearest.**

1. **Networks.** The sum, product and square of Zhang and Aiken (MultiFloats.jl, MIT; the sum and
   the product checked by their FPANVerifier, MIT) are written in Kairn's rule form in
   `cpp/nets4.hpp`: sum 124 operations (13 TwoSum, 14 Fast2Sum, 4 sums), product 124 (form 1:
   the published one, products as `prod` = FMA with a zero addend, TwoProd as `prod` + `fms`) or
   121 (form 2: the level-3 products and their sums as one FMA chain, as `mul_2_2` does), square
   93. The four limbs of Kairn's sum are those of the verified network; the product of form 1 is
   MultiFloats.jl's (the verified network with twelve error outputs dropped, those the
   verifier's file bounds); form 2 and the square are not covered by any published check.
   [Section 2](#2-the-networks-part-a1).
2. **Checks** (*measured*). No case breaks the invariant or a published bound, in $1.2 \cdot 10^{11}$
   exhaustive cases at 2 to 6 bits (the larger windows strided), $3.5 \cdot 10^9$ more with
   gradual underflow at 3 bits, $4.0 \cdot 10^9$ random cases to 12 bits and $1.3 \cdot 10^8$
   hardware cases of binary32 and binary64. The largest errors seen: sum $2.0u^4\rho$ (bound
   $8u^4\rho$), product $11u^4\rho$ (form 1 $10.2$, form 2 $11.0$; bound $256u^4\rho$), square
   $10.1u^4\rho$ (no published bound; $256$ used). The sum needs no underflow term; the products
   do, about $1.3\eta$ (the published bounds assume no underflow; step E1's climbs later found
   $3.50\eta$ for the product and $2.00\eta$ for the square, see Section 3). With the two-limb full
   kernels' fix-up, no result is infinite or NaN while $\rho \le \Omega$ (step E1 later found
   sums of operands above $2^{e_{\max}-2}$ that overflow, see Section 3). Binary32 caveat: full four-limb
   accuracy needs $\rho \ge 2^{-126 + 96} = 2^{-30}$; below that the products' underflow term
   dominates (errors to $6 \cdot 10^7 u^4 \rho$ seen at $\rho \approx 2^{-80}$).
   [Section 3](#3-the-checks-part-a2).
3. **Proof.** `rocq/` states the sum's theorem in the form of `add_2_2_spec` and reduces it, in
   Rocq, to three obligations: every Fast2Sum gate exact (O1), the four dropped errors within
   $c u^4 \rho$ (O2), the result normalized (O3). Proved (*machine-checked*): the network as a
   program, its value equation (result + dropped errors = $x + y$ exactly), the theorem from O1
   to O3, and Fast2Sum's exactness under the exponent condition (new: the library had only $|b|
   \le |a|$). Not proved: O1, O2, O3 (*admitted*, listed in [section 4](#4-the-proof-route-part-a3)).
   The stuck point is O2 with O3: the published bound comes from an automatic search
   (FPANVerifier's SELTZO abstraction, per format) whose case analysis has no counterpart in the
   library's proof style; five of the fourteen Fast2Sum gates need the exponent form of Fast2Sum,
   not the library's $|b| \le |a|$. Minimum precision: nothing fails at $p = 2$ in the window
   checked; the statement is made from $p = 3$. One argument covers float and double (the
   statement is in $p$, as for two limbs).
4. **Verdict: feasible with a looser constant.** The networks work and keep their published
   bounds with a wide margin, but proving those bounds in Rocq is not within the plan's 30 to 40
   agent-days. Revised costs ([section 5](#5-verdict-and-cost-part-a4)): tested only (claims
   `unverified`, resting on the published automatic checks and these runs) 10 to 14 agent-days;
   proved with a looser constant, relative to $|x| + |y|$ as the library's round-up excess proofs
   are, the published constants tested only, 28 to 43; the published constants proved by hand 48
   to 81, with a high risk.
5. **Step E2 (later, [section 9](#9-step-e2-the-first-gates-of-the-sum-machine-checked)).** The
   first three of the sum's fourteen Fast2Sum gates are *machine-checked* exact (precision 3 and
   up, any `emin`); the rest of O1, and O2 and O3, are not proved. One condition, $|b| <
   2^{v(a)+1}$, explains every gate (*measured*); the result's normalization needs an argument on
   the parity of ties. The sum alone is now estimated at 13 to 24 agent-days.
6. **Step E3 (later, [section 10](#10-step-e3-a-checked-abstraction-and-the-sum-proved)).** A
   checker in Rocq proves facts about a whole network from certificates found by an untrusted
   solver, over an abstraction (sign, exponent, valuation, binade position) whose every rule is
   proved. With it the sum and the difference are *machine-checked* in the real model: result
   normalized, every Fast2Sum gate exact, error at most $16/(1-2u) \cdot u^4 |x + y|$, from
   precision 18 (float and double covered). Not wired into the library (the certificates are about
   120 MB); the product is estimated at 9 to 20 agent-days with the tool, the square 2 to 4 more.

**Part B, nearest against round-up** ([section 6](#6-part-b-a-four-limb-number-rounding-upward-against-one-rounding-to-nearest)).
A one-lane round-up number was built from the proved interval networks (`upward_add_4`,
`upward_mul_4`, lane u) plus a new negation network, and a nearest number from Part A's networks;
both pass random checks against exact results in binary32 and binary64 (no unsound or
non-normalized result, special values as IEEE does them on the heads). In plain words:

- **Speed** (an Apple M3 Max, quiet; an AMD EPYC 7452, loaded, so less sure; binary64 and
  binary32 alike): a sum costs the same in both modes (0.8 to 1.2 times); a product of operands of
  either sign costs 1.9 to 3.1 times as much rounding upward, a square 1.6 to 2.8 times, because a
  one-lane round-up number must negate a negative operand with a network of its own (13 to 30 ns;
  nearest: free) and branch on the signs; with positive operands the product costs 1.1 (M3) to 1.6
  (EPYC) times. A Horner evaluation costs 1.4 (M3) to 2.2 (EPYC) times, a 3x3 determinant 2.4 to 3.0
  times. Setting the mode around each operation adds 15 to 55 ns per operation on the M3 and up to
  145 ns on the EPYC: a round-up number is only worth having where whole loops run in one scope.
- **Accuracy**: nearest is better. Nearest: sum and difference within $8u^4\rho$ (seen $1.7$),
  product within $256u^4\rho$ (seen $11$). Round-up: sum within about $2u^4\rho$ unless the
  operands cancel by more than about $p - 16$ bits; a difference adds the rounding of the negated
  operand, up to $2u^4|y|$, so under cancellation it keeps only about $u^4(|x| + |y|)$ in absolute
  terms (seen: an error of $2 \cdot 10^4 u^4\rho$ on uniform random operands, nearest $0.18$);
  product within about $80u^4\rho$, square $42u^4\rho$.
- **Proof**: round-up is far cheaper to prove: its networks, their upper-bound theorems in the IEEE
  model and their excess bounds at four limbs (constants $66176$ and $10752$, loose) are already
  machine-checked in the library; a round-up number needs the negation network's proof, the sign
  dispatch and the number's special values, about 10 to 15 agent-days in all.

## 1. What was done, and the files

| file | what |
|---|---|
| `cpp/nets4.hpp` | the networks of Part A in Kairn's rule form, generic over the operations (MIT notice of the sources) |
| `cpp/emu.hpp`, `cpp/exh4.cpp`, `cpp/run_exh.sh` | exact emulation of small formats (rounding to nearest, gradual underflow) and the exhaustive, format and random runs, and the instrumented runs (`exh4 gates`) |
| `cpp/hw4.cpp`, `cpp/exact.hpp`, `cpp/run_hw.sh` | binary32 and binary64 on the hardware: random strata, a hill climb on the error, the oracle's line protocol |
| `py/nets4.py`, `py/crosscheck.py` | an independent transcription in Python over the oracle's exact rounding; the cross-check of completed lines |
| `claims/expansion4.json` | the claims of the four kernels for `oracle/kairn-oracle check` (status `unverified`) |
| `proofs/theories/Add44Net.v`, `Add44Value.v` (moved from `rocq/E4Net.v`, `rocq/E4Add.v` in step E4) | the proof route: networks as programs over registers, the sum's statement and its reduction |
| `cpp/neg4.hpp`, `cpp/negru.cpp` | Part B: the negation network of upper expansions and its checks |
| `py/lane.py`, `cpp/ru4_gen.hpp`, `cpp/ru4.hpp` | Part B: lane u of the library's interval kernels as C++ (generated), the one-lane round-up number |
| `cpp/rn4.hpp` | Part B: the nearest number (Part A's networks with the full kernels' fix-up) |
| `cpp/checkb.cpp`, `cpp/run_partb_checks.sh` | Part B: random checks of both numbers against exact results |
| `bench/` | Part B: the speed measurement (`build.sh`, `run_bench_linux.sh`) |
| `results/exh/`, `results/hw/`, `results/oracle/`, `results/partb/` | the outputs, each with its command line and its last lines |
| `rocq/E4Gate12.v`, `rocq/E4Check.v`, and `proofs/theories/Add44Gate5.v`, `Add44Gate10.v` (moved from `rocq/E4Gate5.v`, `rocq/E4Gate10.v` in step E4) | step E2 ([section 9](#9-step-e2-the-first-gates-of-the-sum-machine-checked)): the first three Fast2Sum gates of the sum proved exact; the axioms they rest on |
| `cpp/e2net.hpp`, `cpp/e2rel.cpp`, `cpp/e2crit.cpp`, `cpp/e2tail.cpp`, `cpp/e2chain.cpp` | step E2: the relations between the registers at every step, the exactness condition of each Fast2Sum gate under several input invariants, the last gates |
| `py/e2abs.py`, `py/e2clauses.py`, `py/e2emit.py`, `cpp/e2dl.cpp`, `py/e2levels.py` | step E2: an abstraction of the sum (magnitudes and valuations) and a solver for it; the magnitude bound of the dropped errors |
| `results/e2/` | step E2's outputs |
| `proofs/theories/DlCheck.v`, `AbsSem.v`, `AbsRefute.v` (moved in step E4 from `rocq/E3Dl.v`, `rocq/E3Sem.v`, `rocq/E3Ref.v`) | step E3 ([section 10](#10-step-e3-a-checked-abstraction-and-the-sum-proved)): the certificate checker and its soundness |
| `proofs/theories/AbsAttr.v`, `AbsFacts1.v`, `AbsFacts2.v`, `AbsClauses.v`, `AbsSound.v` (from `rocq/E3Defs.v`, `E3Facts1.v`, `E3Facts2.v`, `E3Gen.v`, `E3Bridge.v`) | step E3: the abstraction (attributes, rules, the sum's clauses) and the proof that every clause holds |
| `proofs/theories/Add44Run.v`, `Add44Top.v` (from `rocq/E3Run.v`, `rocq/E3Top.v`) | step E3: the run with TwoSum gates, the theorems |
| `proofs/theories/DlDecode.v`, `proofs/theories/certs/Add44Cert_*.v`, `cpp/e3pack.cpp`, `py/e3mkcert.py` | step E4 ([section 11](#11-step-e4-compact-certificates-and-the-sum-landed)): the compact certificates, their decoder (untrusted), the packer and the writer of the certificate files |
| `proofs/theories/NetProg.v`, `Add44.v`, `IeeeAdd44.v` | step E4: the network tied to the generated model and program, the generated statements proved, the IEEE layer |
| `proofs/audit/audit.py` (`CERTIFICATE_PRIMITIVES`, `CERTIFICATE_THEOREMS`), `proofs/audit/BadPrimitives.v` | step E4b ([section 11.5](#115-step-e4b-the-certificates-checked-as-decoded)): the primitives the audit allows to the theorems of the certificates alone, and the negative control of that allowance |
| `py/e3gen.py`, `cpp/e3sat.cpp`, `cpp/run_e3.sh`, `py/e3sound.py`, `py/e3listing.py` | steps E3 and E4, untrusted: the clauses, the solver, the script that makes the certificate files again (and checks that they are reproduced), a random test of the clauses, the Rocq network against the library's listing |

Two transcriptions agree: 4800 lines of the emulator (precisions 3, 5, 8, all four kernels) and
4800 hardware lines (binary32 and binary64, six strata) recomputed by `py/nets4.py` with the
oracle's rounding: 0 differences (*measured*; 127 hardware lines with an overflow skipped).

## 2. The networks (Part A.1)

**Sources** (*from the literature*): D. K. Zhang and A. Aiken's branch-free algorithms for
extended precision (SC'25) as implemented in MultiFloats.jl v3 (`src/mfadd.jl`, `src/mfmul.jl`,
`src/mfsqr.jl`, the methods for four limbs, commit 39cebe5f); the sum and the product as checked
by their FPANVerifier (CAV 2025; `examples/add444.fpan`, `examples/mul444.fpan`, commit 20f327dc).
Both repositories are under the MIT licence; the networks were retyped gate by gate, the notice
is in `cpp/nets4.hpp`. No GPL code was read or used.

**Kairn's form** (`docs/developer/design/phase0/environment.md`, `gen/kairn_gen/rules.py`): no plain
multiplication (R1): a rounded product is `prod(a, b)`, an FMA with a zero addend; TwoProd is
`(prod(a, b), fms(a, b, p))`, the error an FMS so that no negated fused result appears; a doubling
is `prod(a, 2)`, never `a + a`; TwoSum and Fast2Sum are the library's six and three operations.

**How Kairn's networks differ from the checked ones:**

| | published, checked | Kairn's | effect |
|---|---|---|---|
| sum | FPANVerifier `add444`: 31 gates, 13 TwoSum + 18 Fast2Sum (132 operations); the error outputs of four Fast2Sum gates are read by no later gate | the same 31 gates, those four as plain sums $b + h$, $e + f$, $e + g$, $d + e$ (124 operations) | the four limbs are the same values: the published check covers them |
| product, form 1 | FPANVerifier `mul444`: all ten TwoProd, 33 gates all TwoSum or Fast2Sum; its "bound" lines list twelve terms whose magnitude it bounds (`e01 e10 p02 p11 p20 e02 e11 e20 p03 p12 p21 p30`), the four errors of level 3 not computed | MultiFloats.jl's: six TwoProd, four products of level 3 as `prod`, 11 TwoSum, 10 Fast2Sum, 12 plain sums where the error is one of those bounded terms (124 operations) | the same values as MultiFloats.jl; covered by the published bound as far as its "bound" lines are what MultiFloats.jl drops (*argued*, read in the two files) |
| product, form 2 | none | the four level-3 products and three sums as one chain `prod(x2,y1)`, `fma(x1,y2,.)`, `fma(x3,y0,.)`, `fma(x0,y3,.)` (121 operations) | fewer roundings; not covered by any check |
| square | MultiFloats.jl `mfsqr`, no published bound | the same, doublings as `prod(a, 2)` (93 operations) | not covered by any check |
| model | no underflow, no overflow, no special values (SELTZO: unbounded exponents); MultiFloats.jl treats $\pm\infty$ as NaN | gradual underflow; the full forms with the two-limb fix-up (`add_2_2_full`, `mul_2_2_full`): $\pm\infty$ and NaN as IEEE does them on the heads | the underflow term and the specials are Kairn's own |

Published bounds (*from the literature*, leading order): sum $8u^4\rho + O(u^5\rho)$, product
$256u^4\rho + O(u^5\rho)$. FPANVerifier's README now warns that its lemma system is being
redesigned, "causing some temporary regressions in the strength of the results that FPANVerifier
can prove": the published bounds may not be reproducible by the tool's current version.

## 3. The checks (Part A.2)

All *measured*, exactly. Ratios are $|z - v| / (u^4\rho)$.

**Exhaustive, the window model** (`exh4 win`, `results/exh/win_*.txt`): no underflow; $x_0 \in [1,
2)$; for the sum every $y$ with $|y_0| \le x_0$ (the sum is symmetric), $y_0 = 0$ or $|y_0| \ge
2^{lo}$; for products $y_0 \in [1, 2)$ (sign and scale apart); every later limb zero or of exponent
within $G$ binades below the largest allowed, every significand and sign that keeps the invariant;
with a stride $s$, every $s$-th first operand (in the order of enumeration) against every second
operand (the square: every $s$-th operand).
In all, $1.18 \cdot 10^{11}$ cases: not normalized 0, above the published bound 0, $v = 0$ with $z
\ne 0$ 0.

Largest ratio (cases):

| $p$, $G$, every $s$-th first operand | sum | product form 1 | product form 2 | square |
|---|---|---|---|---|
| 2, 4 | 1.19 ($2.6 \cdot 10^{9}$) | 3.67 ($7.6 \cdot 10^{7}$) | 3.67 ($7.6 \cdot 10^{7}$) | 2.13 ($8.7 \cdot 10^{3}$) |
| 3, 2 | 1.46 ($1.2 \cdot 10^{10}$) | 7.63 ($3.0 \cdot 10^{8}$) | 7.63 ($3.0 \cdot 10^{8}$) | 3.38 ($1.7 \cdot 10^{4}$) |
| 3, 3 |  | 7.63 ($3.3 \cdot 10^{9}$) | 7.63 ($3.3 \cdot 10^{9}$) | 3.38 ($5.7 \cdot 10^{4}$) |
| 3, 3, 8 | 1.26 ($1.9 \cdot 10^{10}$) |  |  |  |
| 4, 1 | 1.72 ($4.6 \cdot 10^{10}$) | 6.55 ($1.1 \cdot 10^{9}$) | 8.13 ($1.1 \cdot 10^{9}$) | 5.62 ($3.3 \cdot 10^{4}$) |
| 4, 2, 64 |  | 7.12 ($1.1 \cdot 10^{9}$) | 7.01 ($1.1 \cdot 10^{9}$) |  |
| 4, 2, 256 | 1.22 ($1.3 \cdot 10^{10}$) |  |  |  |
| 5, 1, 64 |  | 10.15 ($4.3 \cdot 10^{9}$) | 10.38 ($4.3 \cdot 10^{9}$) | 4.62 ($8.2 \cdot 10^{3}$) |
| 5, 1, 2048 | 1.21 ($6.7 \cdot 10^{9}$) |  |  |  |
| 6, 1 |  |  |  | 8.22 ($8.4 \cdot 10^{6}$) |

**With underflow** (`exh4 fmt`, `results/exh/fmt_*.txt`): every pair of normalized expansions of
the format $p = 3$, $e_{\min} = -14$ (gradual underflow), heads zero or of magnitude in $[2^{-1},
2)$, the first positive (24152 expansions): sum, product of either form $1.17 \cdot 10^9$ cases
each, square 24152; not normalized 0, above the published bound 0; largest ratios: sum 1.20,
products 7.63 (both forms), square 3.38. The later limbs reach the subnormal range, but at $p = 3$
the products' bound $256u^4\rho$ is far above $\eta$ there, so these runs check the invariant under
underflow more than the underflow term (which the binary32 runs below do).

**Random, more bits** (`exh4 rand`, `results/exh/rand_*.txt`, the window model, seed $p$): at $p =
3, 4, 5, 6, 7, 8, 10, 12$, $2 \cdot 10^8$ sums (gaps up to $\min(2p, 12)$ binades) and $10^8$
products of each form and squares (gaps up to $\min(12 - p, p)$, at least 1) per precision, $4.0
\cdot 10^9$ cases in all: not normalized 0, above the published bound 0. Largest ratios over the
precisions: sum 2.00 (rising from 1.46 at $p = 3$ to 1.998 at $p = 12$, so the sum's constant
tends to 2), product form 1 9.32, form 2 10.66, square 9.43. At $p = 10$ and 12 some roundings of
later products fell below the emulated format's normal range (counted as "rounded-below-normal",
up to $9.5 \cdot 10^5$ of $10^8$); those cases passed too.

**Binary32 and binary64** (`hw4`, `results/hw/`, seed 17): $2 \cdot 10^6$ cases per kernel,
format and stratum (uniform, close exponents, cancellation, ties, near underflow, near overflow;
$9.6 \cdot 10^7$ in all), and a hill climb on the error (200 restarts of 20000 steps per kernel and
format): not normalized 0, above the published bound 0, the maxima taken where $\rho \ge
2^{4p+4}\eta$ (away from underflow). Largest ratios, random and climb: sum 2.0 and 2.0; product
form 1 6.6 and 9.4; form 2 6.4 and 11.0; square 8.0 and 10.1 (binary64; binary32 alike away from
underflow).

**Underflow.** Near underflow the products have an absolute error term. The oracle
(`oracle/kairn-oracle check` with `claims/expansion4.json`, on 4800 hardware lines,
`results/oracle/hw_lines.txt`) passes the sum, and finds the products' claims without an underflow
term false on 80 binary32 lines (76 in the "under" stratum, 4 "uniform" lines with tiny products);
on all of them $(|z - v| - 256u^4\rho)/\eta \le 1.27$. The binary32 climbs drive the ratio to $7
\cdot 10^3$ (product), $10^6$ (form 2), $6 \cdot 10^7$ (square) at $\rho \approx 2^{-72}$ to
$2^{-80}$, where the products of later limbs fall below $\eta$; in absolute terms those errors
are small ($0.67\eta$ for the square's, $0.46\eta$ for form 2's, recomputed exactly by
`py/nets4.py`). **For binary32 that region is large**: full four-limb accuracy needs $\rho \ge 2^{e_{\min} + 4p} = 2^{-30}$ (binary64:
$2^{-810}$). A statement for the products must carry a term $c\,\eta$ ($c = 2$ would cover what
was seen), as the two-limb product's does. *Later* (step E1, `tests/experimental/check.cpp`): a hill
climb on the excess beyond $256u^4\rho$ found $3.50\eta$ for the product (form 2) and $2.00\eta$
for the square, so $c = 2$ is too small; the library claims $5\eta$ and $3\eta$, $\eta/2$ for each
rounding of a product (ten in form 2, six in the square), the count that gives the two-limb
product its proved $\frac{3}{2}\eta$. The same step found differences whose exact result is
finite, as small as $0.50\Omega$, and whose network overflows at an intermediate step, giving an
infinite result: the library claims a finite sum or difference only for operands up to
$2^{e_{\max}-2}$ in magnitude. The sum has no underflow term (*argued*: every rounding
of the sum network rounds a sum of two numbers of the format, exact when subnormal, the argument of
the two-limb sum's `Transfer.v`; *measured*: no error above the bound near underflow).

**Overflow and special values** (*measured*, `results/partb/*checkb_rn_*.txt`, $4 \cdot 10^5$ cases
per kernel and stratum, both formats, GCC 13, Clang 18, Apple clang): with the full forms' fix-up
(`cpp/rn4.hpp`), no result is infinite or NaN while $\rho \le \Omega$ (the least $\rho/\Omega$
among non-finite results is $1.00001$); an infinite or NaN operand gives the IEEE result of the
heads' operation, later limbs zero (NaN behind a NaN head). The cores alone (`hw4`, no fix-up) give
non-finite limbs in 7% (sum) to 39% (square) of the "over" cases, whose heads lie within four
binades of the overflow threshold, as the two-limb cores do.

**The instrumented runs** (`exh4 gates`, `results/exh/gates_*.txt`): for each Fast2Sum gate, the
cases where $|b| > |a|$ ($a \ne 0$), and where also the exponent of $b$ exceeds that of $a$, and
where the gate is inexact; for each dropped sum, its largest rounding error and the largest $|a +
b|/\rho$.

| run | cases | Fast2Sum gates with $\vert b\vert > \vert a\vert$ (times) | exponent larger / inexact | dropped errors, largest each, over $u^4\rho$ (their sum) |
|---|---|---|---|---|
| sum, $p = 3$, $G = 2$ | $1.2 \cdot 10^{10}$ | 1, 2, 3, 4, 6 (768751, 1355775, 66858, 2241534, 3894) | 0 / 0 | 1.46, 0.93, 0.79, 0.88 (4.05) |
| sum, $p = 4$, $G = 1$, $s = 16$ | $2.9 \cdot 10^9$ | the same five | 0 / 0 | 0.88, 0.97, 0.89, 0.94 (3.67) |
| sum, $p = 5$, $G = 1$, $s = 4096$ | $3.3 \cdot 10^9$ | the same five | 0 / 0 | 0.59, 0.97, 0.70, 0.97 (3.22) |
| product form 1, $p = 3$, $G = 2$ | $3.0 \cdot 10^8$ | none of 10 | 0 / 0 | twelve, largest 3.18 (17.7) |
| product form 2, $p = 3$, $G = 2$ | $3.0 \cdot 10^8$ | none of 10 | 0 / 0 | nine, largest 3.18 (13.6) |
| square, $p = 4$, $G = 1$ | 33320 | none of 9 | 0 / 0 | five, largest 3.52 (10.9) |

So the sum's gates 1, 2, 3, 4 and 6 need the exponent form of Fast2Sum (`Fast2Sum_mag_exact`),
the others and all the products' only $|b| \le |a|$; and the sum of the dropped errors' maxima
stays under half the published constant, so a proof that bounds each dropped error separately and
adds the bounds would lose little in the constant. But the first dropped sum, $b + h$, can be as
large as $\rho$ itself (then it is exact): a bound on its error must know when it is exact, which
is the case analysis of O2 (section 4).

**Violations of the invariant or of the published bounds: none**, so there is no smallest failing
case to give.

## 4. The proof route (Part A.3)

`rocq/E4Net.v` (333 lines) and `rocq/E4Add.v` (208 lines), compiled with Rocq 9.0.1 + Flocq 4.2.2
against the library's `proofs/theories` (as `Kairn`) and `proofs/gen` (as `Kairn.Gen`), about two
seconds each. `Print Assumptions` shows only the standard axioms of the real numbers
(`classic`, `functional_extensionality_dep`, `sig_forall_dec`, `sig_not_dec`) for every
*machine-checked* theorem below, and in addition the three admitted obligations for
`add_4_4_correct`.

- `E4Net.v`: a network is a list of gates on registers (`TS i j` TwoSum, `FS i j` Fast2Sum, `PL i
  j` a sum whose error goes to an accumulator `d`), TwoSum and Fast2Sum being the generated model's
  (`proofs/gen/Model.v`). *Machine-checked*: `Fast2Sum_mag_exact`, Fast2Sum is exact when
  $\mathrm{mag}\,b \le \mathrm{mag}\,a$ (the textbook condition, Handbook of Floating-Point
  Arithmetic, section 4.3; Flocq and the library had only $|b| \le |a|$), gradual underflow
  included; `run_value`, for every network and precision $\ge 2$, the registers plus `d` keep their
  value when every Fast2Sum gate meets `fs_ok` ($a = 0$, $b = 0$, $|b| \le |a|$, or
  $\mathrm{mag}\,b \le \mathrm{mag}\,a$).
- `E4Add.v`: `add44_gates`, the sum of `cpp/nets4.hpp` gate for gate; `normalized_4`;
  `add_4_4_spec pmin c`, the statement in the form of `add_2_2_spec` (normalized result, $|z - v|
  \le c(p)\,u^4\rho$); *machine-checked*: `add_4_4_value` (result + dropped errors $= x + y$ under
  O1), `add_4_4_correct_from` (the statement from O1, O2, O3), `add_4_4_correct` (the statement
  at $p \ge 3$, $c = 8$, from the admitted obligations).

**Admitted** (all in this directory, none in the library; step E2 later proved the first three
gates of O1 in separate files, [section 9](#9-step-e2-the-first-gates-of-the-sum-machine-checked)):

| lemma | file | what | evidence |
|---|---|---|---|
| `add_4_4_O1` | `rocq/E4Add.v` | every Fast2Sum gate of the sum meets `fs_ok`, $p \ge 3$ | the instrumented runs |
| `add_4_4_O2` | `rocq/E4Add.v` | the dropped errors are at most $8u^4\rho$, $p \ge 3$ | the published bound; the runs |
| `add_4_4_O3` | `rocq/E4Add.v` | the result is normalized, $p \ge 3$ | the published claim; the runs |

**The stuck goals.** O1 is fourteen goals of the form "after the gates before it, the operands of
Fast2Sum gate $k$ meet `fs_ok`": each needs the magnitudes and exponents of the registers through
the network; gates 1, 2, 3, 4 and 6 need the exponent form (their $|b|$ exceeds $|a|$ in the runs),
the others may manage with $|b| \le |a|$. Gate 1 alone (the heads' sum against the second limbs'
sum) has a short argument (*argued*): with $M$ and $m$ the larger and smaller of
$\mathrm{ulp}(x_0)$, $\mathrm{ulp}(y_0)$, the second limbs give $|s_1| \le M$; if $|x_0 + y_0| \ge M$
then $|s_0| \ge |s_1|$; otherwise the heads cancel, $x_0 + y_0$ is a nonzero multiple of $m$ (or
zero), $M \le 2m$, so $|s_1| \le \mathrm{RN}(1.5m) < 2m \le 2^{\mathrm{mag}\,s_0}$. In Rocq, about
150 to 250 lines with the zero, subnormal and symmetric cases; the later gates' arguments depend on
more registers and are longer. O2 is the core: the dropped errors are small relative to $\rho$
only because of cancellation patterns; the first dropped sum $b + h$ can be as large as $\rho$ itself ($|a + b| /
\rho$ reaches 1 in the runs), so a per-gate "$u$ times its result" bound, the method of the
library's round-up excess proofs, gives at best a bound relative to $|x| + |y|$, not to $\rho$.
O3 needs the same case analysis. FPANVerifier proves the bound by a search over abstract cases
(SELTZO: sign, exponent, leading and trailing bits), run per format by an SMT-style procedure;
the library has no counterpart, and reproducing it means either a hand proof of that case
analysis or a checker of the abstraction verified in Rocq.

**Minimum precision**: no failure at $p = 2$ in the windows run; the statement is made from $p =
3$ (the two-limb sum's minimum). **Constant**: 8 is the published leading-order constant; the
largest ratio seen is 2.0 (1.72 in the exhaustive runs), and the sum of the four dropped errors'
maxima 4.05 at $p = 3$, 3.67 at $p = 4$, 3.22 at $p = 5$. A
constant reachable by the library's method (each rounding bounded by $u$ times its result, errors
carried down) would be in the thousands and relative to $|x| + |y|$ (the round-up sum's analogue:
$D_4 = 66176$, `proofs/theories/UpwardKRealSumExcess.v`). **Float and double**: one argument in
$p$, as for two limbs; nothing measured depends on the format beyond the underflow range.

**The cost measured**: the frame (gates, programs, value theorem, reduction) took about 1.5 hours
of an agent's run, 440 lines; `Fast2Sum_mag_exact` (100 lines with its helpers) under an hour,
compiled at the first attempt; the network's obligations were not reached. The obligations are
where the cost lies: the frame and the textbook lemma are mechanical, O1 to O3 are not.

## 5. Verdict and cost (Part A.4)

**Feasible, with a looser constant if it must be proved; the published constant only as a tested
claim within the plan.** Costs in agent-days (one agent's run from brief to landed branch),
against the plan's 30 to 40:

| route | sum | product (both forms) | square | IEEE layer, type, tests | total | risk |
|---|---|---|---|---|---|---|
| tested only: claims `unverified`, the oracle and these runs in CI | 1 | 1 | 1 | 8 to 11 | 10 to 14 | low |
| proved, constant relative to $\vert x\vert + \vert y\vert$ (the method of the round-up excess proofs), the published ones tested | 6 to 10 | 10 to 16 | 4 to 6 | 8 to 11 | 28 to 43 | medium |
| proved at the published constants by hand | 12 to 20 | 20 to 35 | 8 to 15 | 8 to 11 | 48 to 81 | high |
| proved through a verified SELTZO checker | 20 to 35 (the checker, once) | 3 to 6 | 3 to 6 | 8 to 11 | 34 to 58 | very high (the checker's search may not finish in Rocq) |

*Argued*, calibrated on the size of the library's two-limb and round-up proofs, the upward-k
probe's estimates (`experiments/upward-k/README.md`) and the frame built here. What would change
it: a proof of gate 1 and of one dropped error by hand in under a day each would move the second
row down; a failed attempt at O2 for the sum would rule out the third.

## 6. Part B: a four-limb number rounding upward against one rounding to nearest

### 6.1 The two prototypes

**The round-up number** (`cpp/ru4.hpp`): one upper expansion per value. Its networks are lane u of
the library's proved interval kernels, translated by `py/lane.py` from `gen/kernels/upward_add_4.kernel`
and `upward_mul_4.kernel` (read only) into `cpp/ru4_gen.hpp`, the guard behind a branch as the
library prints it:

- sum: `upward_add_4`, lane u (85 operations, 43 selects or comparisons on the path without the
  guard), then the specials of a number (an infinite or NaN head sum is the result);
- difference: $x + \mathrm{neg}(y)$;
- product: `mul_k` on the operands the interval's case table gives for two points: $(x, y)$ when
  both are $\ge 0$, $(x, -\mathrm{neg}(y))$, $(\mathrm{neg}(x), -y)$, $(\mathrm{neg}(x),
  \mathrm{neg}(y))$ for the other signs (87 operations, 25 selects); the slow path where the
  leading product is not below $\Omega$: the greatest rounded product of the heads' corners;
- square: `mul_k` on $(|x|, |x|)$, $|x| = x$ or $\mathrm{neg}(x)$ (the interval's square is
  `mul_k` too, not a square network);
- **negation**: the negation of an upper expansion has positive tails and is not one; the interval
  never meets this (it stores both bounds), a number does. `cpp/neg4.hpp` is a new network: the
  greedy upper expansion of $-x$, the remainder kept exactly as a nonpositive number plus the
  positive tails, folded when exact (tested as $\mathrm{RU} = \mathrm{RD}$), each limb the
  rounded-up remainder (31 operations per step, branch-free).

**The nearest number** (`cpp/rn4.hpp`): Part A's sum, product form 2 and square, the two-limb full
kernels' fix-up; negation exact (limb by limb).

### 6.2 Their checks (*measured*)

`cpp/negru.cpp` (`results/partb/*_negru.txt`): the negation, exhaustive at $p = 3$ to 6 (windows of
$3.5 \cdot 10^4$ to $1.7 \cdot 10^7$ expansions, both signs) and $2 \cdot 10^7$ random cases each
in binary32 and binary64: never below $-x$, always an upper expansion, excess at most $2u^4|x|$.

`cpp/checkb.cpp` (`results/partb/*_checkb_*.txt`, $4 \cdot 10^5$ cases per operation and stratum,
binary32 and binary64, Apple clang, GCC 13 and Clang 18 with `-frounding-math`): results below the
exact one (round-up) 0, not normalized or not upper expansions 0, special values wrong 0, non-finite
while $\rho \le \Omega$ 0.

| largest error, binary64 | nearest | round-up |
|---|---|---|
| sum, over $u^4\rho$ | 0.23 | $1.2 \cdot 10^{34}$ (heavy cancellation) |
| sum, over $u^4(\vert x\vert + \vert y\vert)$ | 0.23 | 1.99 |
| difference, over $u^4(\vert x\vert + \vert y\vert)$ | 0.18 | 3.84 |
| product, over $u^4\rho$ | 3.2 | 80 |
| square, over $u^4\rho$ | 5.2 | 42 |
| negation, over $u^4\rho$ | 0 | 2 |

(Binary32 alike: round-up product 83, square 43; nearest 3.0 and 3.6.) The round-up sum's excess
has the form of the library's real-model theorem (`gadd_excess` in
`proofs/theories/UpwardKRealSumExcess.v`, $p \ge 4$): at most $64u^4\rho + 66176u^5(|x| + |y|)$;
measured, the second part stays below $10^{-16}u^4(|x| + |y|)$ in the cancellation stratum, so a
sum loses relative accuracy only when its operands cancel by more than about $p - 16$ bits. A
**difference** is worse: $x - y = x + \mathrm{neg}(y)$ adds the negation's excess, up to
$2u^4|y|$, so under cancellation the round-up difference keeps only about $u^4(|x| + |y|)$ in
absolute terms (seen: $1.0\,u^4(|x| + |y|)$, that is $10^{191}u^4\rho$, in the cancellation
stratum), and even on uniform random operands its error reached $2 \cdot 10^4 u^4\rho$ (nearest:
$0.18$).

### 6.3 Speed

`bench/` (*measured*): each operation in a loop of 512 on arrays (throughput), as a chain of 512
dependent operations (latency), a Horner evaluation of degree 8 (8 products and 8 sums), a 3x3
determinant (9 products, 5 sums or differences); operands random, heads of either sign in
$[2^{-4}, 2^4)$; the minimum of 300 samples (the median is in the files). Round-up three ways: the
mode set once around the loop (`kairn::upward::Scope`), set and restored around each operation
with `Scope`, and with the register-only scope of the library's array functions. The nearest
loops are compiled without `-frounding-math`, the round-up ones with it.

**Nanoseconds per operation, binary64** (Horner: per evaluation; determinant: per determinant):

| binary64, ns, the mode set once around the loop | M3 Max nearest | M3 Max round-up | ratio | EPYC GCC 13 nearest | EPYC GCC 13 round-up | ratio | EPYC Clang 18 ratio |
|---|---|---|---|---|---|---|---|
| sum, many independent (throughput) | 10.5 | 11.2 | 1.07 | 29.8 | 26.8 | 0.90 | 1.03 |
| sum, each waiting for the last (latency) | 33.1 | 28.7 | 0.87 | 47.5 | 38.0 | 0.80 | 1.16 |
| product, throughput, operands of either sign | 9.9 | 31.2 | **3.14** | 29.6 | 56.3 | **1.90** | **2.15** |
| product, throughput, both operands positive | 9.9 | 11.1 | 1.11 | 29.6 | 46.8 | 1.58 | 1.24 |
| product, latency (positive chain) | 32.5 | 36.3 | 1.11 | 47.3 | 50.2 | 1.06 | 1.44 |
| square, throughput | 8.3 | 23.0 | **2.77** | 35.5 | 55.7 | 1.57 | 1.81 |
| negation, throughput | 0.3 | 12.8 | (40) | 2.7 | 29.8 | (11) | (16) |
| Horner, degree 8 (16 operations) | 463 | 652 | **1.41** | 637 | 1216 | **1.91** | **2.04** |
| determinant 3x3 (14 operations) | 209 | 595 | **2.84** | 506 | 1211 | **2.39** | **2.68** |

**Switching the rounding mode around each operation** (the "mixed" case: a program that sets the
mode for every call, as a round-up number would have to if the mode were not set once around a
loop):

| binary64, ns | M3 Max nearest | M3 Max, mode set per operation (`Scope`; the register scope costs the same) | EPYC GCC nearest | EPYC GCC, `Scope` per operation | EPYC GCC, register scope per operation | EPYC Clang, `Scope` / register scope |
|---|---|---|---|---|---|---|
| sum, throughput | 10.5 | 47.7 (4.5x) | 29.8 | 69.2 (2.3x) | 34.6 (1.2x) | 178 (5.5x) / 39.8 (1.2x) |
| product, throughput, either sign | 9.9 | 86.3 (8.7x) | 29.6 | 101 (3.4x) | 83.0 (2.8x) | 106 (3.3x) / 72.7 (2.3x) |
| Horner, degree 8 | 463 | 1039 (2.2x) | 637 | 1452 (2.3x) | 1202 (1.9x) | 3544 (5.8x) / 1483 (2.4x) |
| determinant 3x3 | 209 | 1151 (5.5x) | 506 | 1904 (3.8x) | 1565 (3.1x) | 2175 (4.1x) / 1604 (3.1x) |

Per operation, setting and restoring the mode costs about 15 to 55 ns on the M3 Max with either
scope (writing FPCR); on the EPYC 15 to 145 ns with `Scope` (it calls `fesetround`) and 0 to 28 ns
with the register scope (MXCSR only).

**Which mode wins, by how much, how sure.** Nearest wins or ties everywhere; round-up is never
clearly faster. **Sums: a tie** (0.8 to 1.2; the round-up sum network has 85 operations against 124, but more
selects). **Products and squares: nearest wins**, by 1.1 (M3, positive operands) to about 3 times
(M3, operands of either sign), because the round-up product must negate a negative operand (a
31-operation network per limb step, 13 to 30 ns) and branch on the signs (mispredicted half the time
on random signs). **Whole computations: nearest wins by 1.4 to 2.2 times for Horner and 2.4 to 3.0
times for the determinant.** **Switching the mode per operation** costs a further 15 to 145 ns per
operation: a round-up number is only competitive inside a loop that sets the mode once.
*How sure*: the M3 Max was quiet (load average about 3), the minimum of 300 samples; with and
without the vectorizer the ratios agree within 0.11 (the negation aside), and binary32 within 0.15
of binary64. The EPYC was loaded (load average 86 to 90 on 128 hardware threads, by other users and
by this probe's own exhaustive runs on the other socket); the benchmark ran twice, the minimum of
300 samples, each time pinned to one core (the second time, the table's, to a core whose sibling
thread was idle): the ratios of Horner and the determinant agree within 10% between the runs,
those of single operations less well (up to 40%, once a factor 1.8 on a binary32 sum)
(`results/partb/bench_linux-*` and `bench_linux2-*`). On the EPYC binary32 products are somewhat
worse for round-up (1.7 to 2.9) than binary64. What could change the picture: the round-up product
was written straight from the interval kernels, not tuned (sign-specialized product networks, or a
point stored with its negation as a degenerate interval, which needs no negation network at twice
the storage, would narrow the product's gap); nothing comparable is left to gain in the nearest
networks.

### 6.4 What a round-up number would still need, and what is already proved

*Machine-checked* in the library for four limbs: the interval kernels' upper-bound theorems in the
IEEE model (`proofs/theories/IeeeUpward4Sum.v`, `IeeeUpward4Mul.v`, `IeeeUpward4Sqr.v`), their
real-model excess bounds (`UpwardKRealSumExcess.v`: $D_4 = 66176$; `UpwardKRealMulExcess4.v`,
`UpwardKRealMulExcessLimbs.v`: $10752u^4\rho$ under a condition on the limbs, $p \ge 7$). The
number's sum is lane u of the interval sum of two points, so its upper bound is that theorem; its
product's lanes are those the interval's case table uses, so the product's bound follows once the
negation is proved. Missing: the negation network's theorem (upper bound, upper expansion; *argued*
in `cpp/neg4.hpp`, *measured* above): 3 to 4; the number's dispatch and its special values in the
IEEE model: 3 to 4; the type, the generated listings and tests: 4 to 6. **About 10 to 15
agent-days** (*argued*), against 28 to 81 for a proved nearest number (section 5).

## 7. How to rerun

```sh
# from experiments/expansion4/cpp (hw4: drop -mfma on arm64)
c++ -std=c++20 -O2 -pthread -o exh4 exh4.cpp && ./run_exh.sh 48          # results/exh (hours)
c++ -std=c++20 -O2 -mfma -ffp-contract=off -o hw4 hw4.cpp && ./run_hw.sh 8 # results/hw
./run_partb_checks.sh <tag> [c++]                                         # results/partb, Part B checks
# the oracle on completed lines (exh4 lines ..., hw4 lines ...):
#   oracle/kairn-oracle check --claims experiments/expansion4/claims/expansion4.json FILES
# Part B speed, from experiments/expansion4/bench
./build.sh <outdir> [c++] [vec|novec] && <outdir>/bench4 300 512
./run_bench_linux.sh <builddir> <clang++> [core] [tag]                     # Linux: GCC and Clang, vec and novec, pinned
# the generated lanes, from experiments/expansion4
python3 py/lane.py > cpp/ru4_gen.hpp
# the exact operations of kairn/experimental/expansion4.hpp (S1), exhaustive in formats of 2 to 5 bits
python3 py/exact_ops.py                                                    # about 15 seconds
# Rocq: since step E4 the proofs are in proofs/ (make -C proofs builds and audits them); what is left
# here, from experiments/expansion4/rocq with proofs/ built, in the order of _CoqProject:
#   rocq compile $(grep '^-[QR]' _CoqProject) E4Gate12.v   (then E4Check.v)
# step E2, from experiments/expansion4 (results/e2):
#   c++ -std=c++20 -O2 -o e2rel cpp/e2rel.cpp && ./e2rel 5 2000000 3 1
#   c++ -std=c++20 -O2 -o e2crit cpp/e2crit.cpp && ./e2crit 5 2000000 0 50
#   c++ -std=c++20 -O2 -o e2tail cpp/e2tail.cpp && ./e2tail 5 2000000 3 5
#   c++ -std=c++17 -O2 -o e2dl cpp/e2dl.cpp && python3 py/e2emit.py 5 10 crit p.txt && ./e2dl p.txt
#   python3 py/e2levels.py
# steps E3 and E4, from experiments/expansion4: the certificate files proofs/theories/certs/ again
# (make -C proofs checks them; --check compares with the committed ones instead of writing them)
#   cpp/run_e3.sh <work dir> 8
#   cpp/run_e3.sh --check <work dir> 8
#   python3 py/e3sound.py 5 2000           # optional: the clauses on random runs at precision 5
#   (from the repository's root) python3 experiments/expansion4/py/e3listing.py gen/kernels/add_4_4.kernel
```

## 8. Sources and licences

- D. K. Zhang and A. Aiken, branch-free algorithms for extended-precision floating-point
  arithmetic, SC'25 (the networks); D. K. Zhang and A. Aiken, automatic verification of
  floating-point accumulation networks, CAV 2025 (the SELTZO abstraction, FPANVerifier); D. K.
  Zhang, PhD thesis, Stanford University, 2025.
- MultiFloats.jl (github.com/dzhang314/MultiFloats.jl, commit 39cebe5f) and FPANVerifier
  (github.com/dzhang314/FPANVerifier, commit 20f327dc; read again at commit d2a053d3 for step E3,
  ideas only): MIT licence, copyright David K. Zhang; the notice is reproduced in `cpp/nets4.hpp`.
- J.-M. Muller et al., Handbook of Floating-Point Arithmetic, 2nd ed., Birkhäuser 2018 (Fast2Sum,
  section 4.3).
- The library's own: `experiments/upward-k/README.md` (the round-up networks; the ball, section 9;
  the sum's and the product's excess proofs, sections 16 and 17), `proofs/theories/EFT.v`, `Normalized.v`, `Transfer.v`.

## 9. Step E2: the first gates of the sum, machine-checked

Step E2 (2026-12-14, the owner's go of that day) set out to prove the sum `add_4_4` and the
difference `sub_4_4` with a looser constant. **It did not close**: of the three obligations of
section 4, O1 (every Fast2Sum gate exact) is proved for the first three of the fourteen gates; O2 and
O3 are not proved. What follows is what was proved, what was found, and why the rest is larger
than the plan's 6 to 10 agent-days for the sum.

### 9.1 Machine-checked

Rocq 9.0.1, Flocq 4.2.2, the library's model (`proofs/gen/Model.v`: rounding to nearest, ties to
even, gradual underflow, every `emin`). `rocq/E4Check.v` prints the axioms of each theorem: the
library's four (`classic`, `functional_extensionality_dep`, `sig_forall_dec`, `sig_not_dec`), no
other; no `Admitted` in `E4Net.v`, `E4Gate5.v`, `E4Gate10.v`, `E4Gate12.v`.

| theorem | file | says | precision |
|---|---|---|---|
| `fs_exact_grid` | `E4Gate5.v` | Fast2Sum (a, b) is exact when a is a nonzero multiple of 2^k and \|b\| < 2^(k+1) | >= 2 |
| `add_4_4_gate5_exact`, `sub_4_4_gate5_exact` | `E4Gate5.v` | the first Fast2Sum of `add_4_4` (and of `sub_4_4`), `fast_two_sum (RN(x0+y0)) (RN(x1+y1))`, is exact for normalized operands | >= 2 |
| `add_4_4_gate10_exact` | `E4Gate10.v` | the second, `fast_two_sum cv1 dv1`, is exact | >= 3 |
| `add_4_4_gate12_exact` | `E4Gate12.v` | the third, `fast_two_sum av1 cv2`, is exact | >= 3 |

The value theorems (`gate5_exact`, `gate10_exact`, `gate12_exact`) hold under a weaker hypothesis
than normalization: each limb at most half an ulp of the limb before it (`halfulp`; normalized limbs
satisfy it, `normalized_halfulp`). The arguments: the error of a sum is a multiple of 2^g, g the
coarsest grid of the summands; the limbs of level i are at most half an ulp of the level above; a
case analysis on whether the heads, then the second limbs, cancel (exponents of their last places
within one binade, or not). Gate 10 needs precision 3: at precision 2 a bound 7/8 2^E is not a number
of the format and its rounding can reach 2^E. Sizes: 230, 430 and 110 lines; about one, two and one
half hours of an agent each.

### 9.2 What was found (*measured*, `results/e2/`)

- **One condition explains O1.** At every one of the fourteen Fast2Sum gates the second operand b
  is below twice the lowest set bit of the first, \|b\| < 2^(v(a)+1) (v the 2-adic valuation), the
  condition of `fs_exact_grid`: 2·10^6 cases at each of p = 3, 4, 6, 8, 12, with normalized
  operands and with half-ulp operands, no exception (`crit.txt`). The usual condition \|b\| <= \|a\|
  fails at gates 5, 10, 12, 13 and 19 (`crit.txt`, the full run; `relations_p5.txt` gives every
  relation between registers at every step). With limbs only below one ulp of the limb before
  (not half), the condition fails at the same five gates (the network is still exact there, by a
  representable sum): the proofs use normalization's half ulp.
- **The last four gates change nothing** (Fast2Sum of a pair already normalized, 4·10^6 cases,
  `tail.txt`): the result is (av4, bv8, RN(cv9 + dv9), its error). The second and third limbs are
  moved by the sums before (bv8 != bv7 in 0.1% of cases) but **never from a tie**: a proof of the
  result's normalization (O3) must carry the parity of ties-to-even through three gates (a tie of
  bv6 makes bv6, then bv7, even, which leaves the margin bv8 needs). Five arbitrary numbers with the
  pairwise relations seen before the tail are not always normalized by it (up to 0.04% of cases,
  `chain.txt`, `cpp/e2chain.cpp`), so O3 depends on the history of the network, not only on the
  relations before the tail.
- **An abstraction is not enough at this level of detail.** `py/e2abs.py` describes each value by
  its magnitude, valuation, closed bound and second bit, and each sum and rounding by about thirty
  sound rules; `cpp/e2dl.cpp` (a CDCL solver for difference constraints) derives the gate condition
  from them at gates 5, 15, 24, 28, 29, 30, 31 (p = 5, 24, 53; assuming the earlier gates exact), and
  finds models of the abstraction at gates 10, 12, 13, 19, 22, 25, 26 (`abstraction.txt`). Each model
  inspected was spurious through a rounding at a binade boundary or a tie: the information
  FPANVerifier's SELTZO abstraction keeps (leading and trailing bit patterns). Gates 10 and 12 were
  then proved by hand (9.1).
- **O2 in the looser form is cheap once O1 holds** (*argued*, `py/e2levels.py`, not
  machine-checked): with every Fast2Sum exact, the four dropped errors total at most
  c(p)·u⁴·(\|x0\| + \|y0\|), c(5) = 5.51, c(11) = 4.02, c(p) -> 4, by bounding each register by its
  level (each error at most u times its sum and at most each operand).

### 9.3 Why the rest is larger, and what it would take

The remaining eleven gates each need the grid of their first operand and the size of their second,
computed through the gates before them, with a case analysis on cancellation at each level; their
operands depend on up to twenty-six earlier gates. Gate 12 was short because its second operand is
an error of an error of its first; most others are not of that form. O3 adds the parity argument
above. Then the IEEE model (overflow, infinities, NaN; the finite range below 2^(emax-2)) as for
two limbs. *Argued* estimates, calibrated on gates 5, 10, 12:

| part | agent-days |
|---|---|
| O1, the eleven remaining gates, by hand | 6 to 12 |
| O3, the result normalized (parity through the tail) | 3 to 6 |
| O2 in the form c u⁴ (\|x\| + \|y\|), given O1 | 1 |
| the IEEE model, generated statements, binary32 and binary64 instances, audit | 3 to 5 |
| **the sum and the difference** | **13 to 24** |

Alternative: a verified abstraction (SELTZO's, in Rocq, with a certificate checker run by `vm_compute`)
would cost 15 to 25 agent-days once and then serve the product and the square too; hand proofs do
not scale to the product's 121 operations. Step E3 built it and closed the sum
([section 10](#10-step-e3-a-checked-abstraction-and-the-sum-proved)).

## 10. Step E3: a checked abstraction, and the sum proved

Step E3 (2026-12-14, the owner's decision of that day: build the abstraction tool) built a checker,
in Rocq, that proves facts about a whole network from a certificate found by an untrusted solver,
and validated it on the sum. **It closed in the real-number model**: `add_4_4` and `sub_4_4` are
*machine-checked* (O1, O2 and O3 of section 4) from precision 18, with the constant 16 / (1 - 2u).
Nothing is wired into the library: no generated statement, no IEEE layer, no change to
`proofs/` or `gen/`; the kernels' status stays `unverified` (the owner's decision: the owner makes
that change). Why the wiring was not started: section 10.6. (Step E4, [section
11](#11-step-e4-compact-certificates-and-the-sum-landed), moved these files into `proofs/theories/`
under new names, section 1's table, and wired them in; the names below are those of step E3.)

### 10.1 The theorems

In plain words: for every precision p >= 18 and every `emin` (rounding to nearest, ties to even,
gradual underflow, no overflow: the library's real model), if x = x0 + x1 + x2 + x3 and y are
normalized four-limb numbers (each limb a number of the format and xi = RN(xi + xi+1)), then the
network `add_4_4` as written (13 TwoSum, 14 Fast2Sum, 4 plain sums) returns a normalized z with

    |z - (x + y)| <= 16 / (1 - 2u) * u^4 * |x + y|,       u = 2^-p,

and every one of its Fast2Sum gates is exact on the way; the same for `sub_4_4`, the sum with -y
(as `gen/kernels/sub_4_4.kernel` defines it). In Rocq (`rocq/E3Top.v`; the statement
`add_4_4_spec` is `rocq/E4Add.v`'s, of the form of the library's `add_2_2_spec`):

```coq
Theorem add_4_4_proved : add_4_4_spec 18 (fun p => 16 / (1 - 2 * u p)).
Theorem sub_4_4_proved : sub_4_4_spec 18 (fun p => 16 / (1 - 2 * u p)).
```

`rocq/E3Check.v` prints their axioms: the library's four (`classic`,
`functional_extensionality_dep`, `sig_forall_dec`, `sig_not_dec`), no other, so no `Admitted` in
their cone (the obligations admitted in `E4Add.v` are not used: the theorems are assembled by
`add_4_4_correct_from` from O1, O2, O3 proved in `E3Top.v`). The checker's soundness theorem
`refutes_sound` uses no axiom at all.

How the constant comes: four certificates bound the four dropped errors by 2^(M(z0) - 4p) times 4,
2, 1 and 1 (M the exponent, 2^(M-1) <= |z0| < 2^M), so their sum is at most 16 u^4 |z0|; the result
being normalized, |z1| <= u |z0|, |z2| <= u |z1|, |z3| <= u |z2|, so |x + y| >= (1 - 2u) |z0|.

### 10.2 How it works

1. **The abstraction.** Each real number of the run is an *object*: the eight limbs and, for each
   of the 31 gates, its exact sum c = a + b, its rounding s = RN(c) and its error e = c - s (101
   objects). Each object is described by seven integers (`rocq/E3Defs.v`): zero or not, sign, the
   exponent M, the 2-adic valuation V (the lowest set bit), and three that see binade boundaries:
   H (the least H with |x| <= 2^H), N (the size of 2^M - |x|) and L (the size of |x| - 2^(M-1)).
2. **The clauses.** `rocq/E3Gen.v` writes, gate by gate, about 46,000 clauses over these integers
   (809 variables, 14,316 distinct constraints): each clause is a disjunction of constraints
   sigma(x) - sigma(y) <= c0 + c1 p. They say what a sum does to the seven integers, and what a
   rounding does: exact or not, rounding up across a power of two, a tie (then the result is even),
   rounding down, absorption of a small operand. `rocq/E3Bridge.v` proves that **every clause
   holds** for the integers of any real run, at every precision from 3 and every `emin`
   (`base_sound`, from the rule lemmas of `E3Facts1.v` and `E3Facts2.v`):

   ```coq
   (* emin prec, 3 <= prec, sigma with sigma 0 = 0, val : N -> R the values of the objects *)
   Theorem base_sound : inputs_ok 0 -> inputs_ok 4 -> Forall gate_ok add44_gates_o ->
     Forall csem base_cls.
   ```

   (`inputs_ok`: the limbs normalized; `gate_ok`: each gate's three objects are a + b, its rounding,
   its error; `csem`: the clause holds for sigma at precision p.) This is the soundness of the
   abstract domain, against `proofs/gen/Model.v`'s operations.
3. **A goal and its certificate.** A goal is negated and added to the clauses, e.g. "Fast2Sum gate
   13 has a = 0 or b = 0 or M(b) <= V(a) + 1". An untrusted solver (`cpp/e3sat.cpp`: CDCL with a
   difference-logic theory, its weights compared as p grows) finds that no integers satisfy them
   all, and writes a certificate: theory steps (a cycle of constraints whose weight is negative for
   every p from some pmin) and propagation steps with hints (as in LRAT). `rocq/E3Dl.v` checks
   the certificate; its soundness is a theorem (`check_sound`), and `rocq/E3Ref.v` states it for a
   goal:

   ```coq
   Theorem refutes_sound : forall cs pmin gs cert p sigma, refutes cs pmin gs cert = true ->
     (pmin <= p)%Z -> Forall (csem p sigma) cs -> ~ Forall (csem p sigma) gs.
   ```

   Each `rocq/E3Chk_NAME.v` (generated) proves `refutes base_cls pmin goal cert = true` by running
   the checker in Rocq's virtual machine (`vm_cast_no_check`).
4. **The network.** In the abstraction every Fast2Sum is a TwoSum (its error computed exactly).
   `rocq/E3Run.v` proves that the real run equals that run when each Fast2Sum gate meets
   mag(b) <= mag(a) or a = 0 or b = 0 (`run_ts`, from E4Net.v's `Fast2Sum_mag_exact`), and that
   integers satisfying every object's description exist (`sigma_exists`). The 14 goals `crit`
   give M(b) <= V(a) + 1, hence mag(b) <= mag(a), at every Fast2Sum gate: O1. The 3 goals `o3`
   give each result limb absorbing the next, z_i = RN(z_i + z_i+1): O3. The 4 goals `o2r` bound the
   dropped errors: O2.

**Trusted**: the statement (`add_4_4_spec`, `normalized_4`, the network `add44_gates` and its
semantics `E4Net.run`; the network was transcribed by hand in step P4 from `cpp/nets4.hpp`, and
`py/e3listing.py` finds it computing the same results as the listing of
`gen/kernels/add_4_4.kernel` on 200,000 random binary64 cases, *measured*, not proved), Rocq's
kernel and its virtual machine (`vm_compute` is part of Rocq's trusted code; it adds no axiom,
`Print Assumptions` checks that), and the four axioms. **Not trusted**: the clause generator in
Python (`py/e3gen.py`), the solver, the converters (`py/e3cert2v.py`, `py/e3mkchk.py`) and the
Rocq clause generator `E3Gen.v` itself (every clause it writes is proved true, `base_sound`): an
error in any of them makes a check fail, it cannot make a false theorem.

**Ties and binade boundaries.** Step E2's abstraction had spurious models at gates 10, 12, 13, 19,
22, 25 and 26, each through a tie or a rounding at a binade boundary. This one refutes all
fourteen gates: the attributes H, N and L tell a power of two, a number just below a power of two,
and a tie (the exact sum halfway between two neighbours, then the result's last bit is 0) from the
other cases. Getting there took several rounds of finding a model, reading it, and adding a sound
rule (sums with a power of two, the case of an operand absorbed into the binade below, sums with a
zero operand, the grid of a rounding); `py/e3sound.py` tests every clause on random runs at small
precisions before any proof.

**Prior work.** The approach is that of D. K. Zhang and A. Aiken's FPANVerifier and its SELTZO
abstraction (automatic verification of floating-point accumulation networks, CAV 2025;
github.com/dzhang314/FPANVerifier, MIT licence, read at commit d2a053d3): describe each number by its
sign, exponent and leading and trailing bit runs, and search for a contradiction. Only ideas are
reused, no code: FPANVerifier checks its lemmas per format with an SMT solver (for given
precisions); here the attributes and rules are this project's own, every rule is proved for every
precision and every `emin`, and a Rocq-checked certificate replaces the trust in the solver.

### 10.3 Weaker than the two-limb statements (flagged)

- **Precision 18 and up**, not 3: o3_1's certificate needs p >= 18 (its cycles' constants), the
  other twenty need at most 16. Float (24) and double (53) are covered; binary16 (11) is not. The
  owner said on 2026-12-09 that only float and double will be used, accepting a minimum precision
  of at most 24 bits (recorded then for the four-limb round-up product; used here the same way).
- **The constant 16 / (1 - 2u)**, against the published 8 (FPANVerifier's leading-order constant,
  which `gen/kernels/add_4_4.kernel` claims, unverified) and 2.0 the largest seen
  ([section 3](#3-the-checks-part-a2)). The bound is relative to |x + y|, as the two-limb
  `add_2_2` (3 / (1 - 4u) u^2 |x + y|) is: no weakening there, and no excluded range in the
  real model (gradual underflow included, every `emin`).
- **The real model only**: no overflow, infinities or NaN yet; the IEEE layer (section 10.6) would
  add a range condition as the two-limb kernels have (operands at most 2^(emax-2)).
- **The virtual machine is trusted** (the two-limb proofs use none).

### 10.4 Times (*measured*)

Rocq 9.0.1 in the project's container, a shared Linux machine of 128 cores under a load of 45 to
80 (other users):

| part | files | time |
|---|---|---|
| the tool: `E3Dl`, `E3Defs`, `E3Facts1`, `E3Facts2`, `E3Gen`, `E3Cert`, `E3Goals`, `E3Sem`, `E3Ref` | 9 | 19 s in all (`E3Facts2` 6.4 s, the longest) |
| the bridge `E3Bridge.v` (`base_sound`) | 1 | 30 s |
| the run `E3Run.v` | 1 | 2.0 s |
| the certificates' data, `certs/D_*.v` (about 120 MB) | 250 | 5,300 s of processor time (1.5 h); 3 min 40 s on 32 processes; at most 79 s and 1.2 GB a file |
| the 21 checks `E3Chk_*.v` (virtual machine) | 21 | 206 s of processor time; 5.9 to 27.9 s and at most 1.0 GB each |
| the theorems `E3Top.v`, the axioms `E3Check.v` | 2 | 5.9 s; 107 s (`Print Assumptions` walks the certificates), 1.9 GB |

Finding the 21 certificates (`cpp/run_e3.sh`): 2 min 40 s on 8 cores of an Apple M3 Max (920 s of
processor time); the run is deterministic (the same certificates byte for byte, rerun). Most of the
Rocq time is parsing the certificates' numbers (about 150 µs each), not checking them.

### 10.5 The product and the square: what they need, revised estimate (*argued*)

The tool is built for reuse: objects, attributes, the sum and rounding rules and their proofs, the
checker and the run equivalence are generic; only the gate list and the goals are the sum's. The
product `mul_4_4` (121 operations in form 2, FMA chains and TwoProd) needs:

- **rules for exact products** (zero, sign, M(ab) in {M(a) + M(b) - 1, M(a) + M(b)}, V(ab) =
  V(a) + V(b); H, N, L only bounded) and their proofs; an FMA's rounding then reuses the rounding
  rules unchanged (they need only the attributes of the exact value);
- **the underflow term**: TwoProd's error is exact only when V(a) + V(b) >= emin; the abstraction
  needs `emin` as a variable and the error bound becomes c u^4 |xy| + c' eta (eta = 2^emin), so O2
  splits into a relative and an absolute part;
- **size**: about 360 objects against 101, so about three times the clauses; the sum's hardest goal
  took 160,000 conflicts and expect five to twenty times that, with new spurious models to rule out
  (the sum needed several rounds of rules); certificates would reach 0.5 to 2 GB in the present text
  encoding, so **a compact certificate encoding comes first** (it also decides the sum's wiring,
  section 10.6).

Estimate: compact certificates 1 to 3 agent-days; product rules and their proofs 3 to 5; the
product network in the tool (generator, run equivalence with FMA gates) 2 to 4; solving and new
rules 2 to 6 (the widest range: whether the abstraction refutes every goal is known only by
trying); assembly with the underflow term 1 to 2: **the product 9 to 20 agent-days, the square 2 to
4 more** (93 operations, the same rules). The IEEE layer and wiring add 3 to 5 per kernel family,
as estimated in section 9.3. These replace section 9.3's 15 to 25 for the tool and both kernels,
since the tool now exists.

### 10.6 Why the wiring was not started

The decision of 2026-12-14 was to go on, once the sum closed, to the IEEE layer and the project
wiring (the generated statement, `proofs/`, the audit, the binary32 and binary64 instances). That
needs a decision this step cannot make alone: the proof rests on about 120 MB of generated
certificate files (1.5 h of processor time to compile). The options: commit them (the repository
grows by 120 MB per version of the network), regenerate them in each proof build (Python and a C++
solver in the proof build, about 15 min of processor time more, and the 1.5 h of compiling), or
first make the certificates compact (one to three agent-days; the parsing cost is per number, so a
binary encoding decoded in the virtual machine should cut most of it). The IEEE layer itself would
follow the two-limb route (a range condition on the operands, then `Transfer.v`), 3 to 5
agent-days.

## 11. Step E4: compact certificates, and the sum landed

Step E4 (2026-12-15) followed the owner's decisions of that day, taken in the question dialog after
step E3: (1) make the certificates compact first; (2) Rocq's virtual machine in the trusted base is
accepted, to be documented on the guarantees page; (3) the order: the compact certificates, then the
sum and the difference landed (the IEEE layer and the wiring), then the product, then the square.
This step did (1) and the landing of the sum and the difference; the product and the square are not
started. What landed is in the library, `proofs/` and `gen/` (the proofs page, "The four-limb
sum"); this section says how it was done and what it cost.

### 11.1 The compact certificates

A certificate of step E3 was the solver's output as Rocq text: every step with its hints, the
clauses it uses by unit propagation, about 120 MB for the 21 goals. The compact form drops the
hints, which a decoder finds again by unit propagation (a propagation over watched literals, as the
solver's), and codes what is left with an adaptive binary range coder: the kind of each step, its
clause or its cycle of constraints, each number by its length and its bits, each with a context of
its own. The result is a string of 6-bit symbols (the characters `0` to `o`), in
`proofs/theories/certs/Add44Cert_NAME.v`, one file per goal: 12.9 MB for the 21 (9.8 MB compressed
by git), against about 120 MB (*measured*). The writers are untrusted: `cpp/e3pack.cpp` (the packer,
from the solver's certificate) and `py/e3mkcert.py` (the Rocq file); `cpp/run_e3.sh` runs the whole
chain, and `cpp/run_e3.sh --check DIR J` makes the 21 files again and compares them with the
committed ones (on 21 processes of the shared Linux machine, 5 min 18 s and 1,794 s of processor
time: the same bytes, *measured*).

In each file, as step E4 landed it (step E4b replaced this form: [section
11.5](#115-step-e4b-the-certificates-checked-as-decoded)), `DlDecode.decode` (untrusted, in Rocq,
with the kernel's primitive strings, arrays and
63-bit integers) writes the full certificate out in Rocq's virtual machine, as a plain list of steps
(`Definition cert_NAME := Eval vm_compute in ...`), and the lemma checks that list with the proved
checker (`vm_cast_no_check`). The string and the decoder do not occur in the lemma's proof, so its
assumptions are still the four axioms of the library: had the proof run the decoder itself, `Print
Assumptions` would have listed 18 primitives of the kernel as well (`PrimInt63.add`,
`PrimArray.get`, `PrimString.get`, ...; *measured* on `crit22`).

### 11.2 The landing

- **The network from the description.** The gate list of the abstraction (`Add44Value.v`,
  `add44_gates`) is tied to the generated model by proofs, not by tests: `NetProg.v` runs a gate
  list symbolically over registers, and `Add44.v` proves that `Model.add_4_4`, printed by
  `kairn-gen` from `gen/kernels/add_4_4.kernel`, is the run of `add44_gates` (`add_4_4_grun`),
  then the generated statements `Statements.add_4_4_spec` and `sub_4_4_spec`; `IeeeAdd44.v` proves
  that the generated program `IeeeModel.add_4_4_prog` is the compiled gate list (`add_compile`, by
  computation). `py/e3listing.py`'s random comparison is no longer the link.
- **The IEEE layer** (`IeeeAdd44.v`), for every precision from 18 and every `emax`: if the four
  output limbs are finite, every value of the program is finite and equal to the real model's
  (`add_4_4_ieee_bridge`; through `IeeeBridge.run_sim` and the cones of the four limbs: 13 values
  reach only the later limbs, so the leading limb alone does not do); the claims then hold
  (`add_4_4_ieee_correct`); and if the leading limbs of the operands are at most $2^{e_{\max}-2}$
  (Flocq's $e_{\max}$: $2^{1022}$ for binary64), every value is finite (`add_4_4_ieee_finite`): the
  sum of the magnitudes of the registers grows by at most $2^{e_{\max}-p}$ per gate (a TwoSum and
  an exact Fast2Sum keep the sum of their operands, a rounding adds at most half of that), and 31
  gates stay below the overflow threshold from $p \ge 8$. The same for `sub_4_4`. The instances
  at binary64 and binary32 are in `proofs/audit/HandAudit.v`.
- **The header.** The fix-up of the sum and the difference tests the four limbs of the network's
  result (`all_finite`), not the leading one: a result it returns as finite is then the proved one.
- **Status.** `add_4_4` and `sub_4_4` have the status proved in `gen/claims.json`, with the
  constant $\frac{16}{1-2u}$ and the minimum precision 18; the header stays experimental, PARTLY
  VERIFIED, because `mul_4_4` and `sqr_4` are not.

### 11.3 What it costs (*measured*)

Rocq 9.0.1 in the project's container on the shared Linux machine (128 cores, a load of 25 to 70
from other users):

| part | files | time |
|---|---|---|
| the tool and the run (`DlCheck`, `AbsAttr`, `AbsFacts1`, `AbsFacts2`, `AbsClauses`, `AbsSem`, `AbsSound`, `AbsRefute`, `DlDecode`, `Add44Run`) | 10 | 44 s in all (`AbsSound` 30 s) |
| the certificates, `certs/Add44Cert_*.v` (12.9 MB) | 21 | 8,708 s of processor time (2.4 h); from 9.4 s (the smallest) to 2,368 s and 12.7 GB (`o3_1`); 1,458 s and 9.4 GB (`crit24`), 1,688 s and 7.6 GB (`o3_0`), the others at most 633 s and 5.0 GB |
| the network and the theorems (`Add44Net`, `Add44Value`, `Add44Gate5`, `Add44Gate10`, `NetProg`, `Add44Top`, `Add44`) | 7 | 11 s |
| the IEEE layer `IeeeAdd44.v` | 1 | 15 s, 1.7 GB |
| the audit: `Print Assumptions` of each theorem that rests on the certificates walks them (`Audit.v`, `IeeeAudit.v`, `HandAudit.v`); the negative control `BadCertificate.v` | 4 | about 260 s more (94, 88 and 79 s); 36 s |

The whole build without the audit: 10,696 s of processor time on 20 processes (40 min), against
2,651 s (16 min on 24) before. Where a certificate's time goes (*measured* on `crit28`, 156 s in
the build): 35 s decoding in the virtual machine (the unit propagation that finds the hints again),
about 100 s writing the decoded certificate out as a term (reading the machine's result back, then
the kernel's type check of a term of millions of nodes), 6 s checking it. The text form of step E3
cost 5,506 s (at most 1.2 GB a file, 250 files that run in parallel); this form costs more, in one
file per goal: the written-out term is the same certificate, and reading it back costs more than
parsing its text did.

### 11.4 Not met, and the options

The targets of the step were a few MB and minutes of processor time, with the four axioms alone
in the theorems' assumptions. Reached: 12.9 MB, and 2.4 hours more; the four axioms alone. Two
options, measured on the same 21 certificates, for the owner:

- **The decoder in the proof** (`Lemma NAME_ok : exists c, refutes ... c = true. Proof. exists
  (decode ... data). vm_cast_no_check (eq_refl true). Qed.`): nothing is written out; 1,338 s of
  processor time in all, at most 286 s and 1.9 GB a file. But the decoder's primitive integers,
  arrays and strings are then in the proof, and `Print Assumptions` lists 18 primitives of Rocq's
  kernel beside the four axioms (`PrimInt63.int`, `PrimInt63.add`, ..., `PrimArray.get`,
  `PrimString.get`): they are implemented in the kernel and its virtual machine, already in the
  trusted base by decision (2), but the audit would have to allow them for these theorems.
- **The form landed**: the four axioms alone, at 2.4 hours of processor time; on the CI's runner
  (four processors, 16 GB) the certificates must be built one at a time, which takes the proofs
  workflow from about half an hour to about three hours.

In the landed form the time is that of writing out the full certificate, whatever the encoding of
the committed string: a smaller string would not make it faster. The owner chose the first option
on 2026-12-16 (section 11.5).

### 11.5 Step E4b: the certificates checked as decoded

Step E4b (2026-12-16) followed the owner's decisions of that day, taken in the question dialog after
step E4: (1) **"fast check, wider trust"**: each certificate is checked as decoded (the first option
of section 11.4), and the audit of the theorems that rest on the certificates may list Rocq's
built-in primitives beside the four axioms, on an explicit allow-list per theorem, documented;
(2) **the statement as proved is acceptable**: the result finite when the leading limbs of the
operands are at most 2^(emax-2), never a wrong finite value above; the minimum precision 18; and the
testing that enumerates small formats reduced as step E4 reduced it (the decisions log, row of
2026-12-15, (h)).

- **The form.** Each file `proofs/theories/certs/Add44Cert_NAME.v` defines `cert_NAME := decode
  (intern base_cls GOAL) data_NAME`, a term that is not computed when it is defined, and proves
  `exists c, refutes base_cls pmin GOAL c = true` by `exists cert_NAME. vm_cast_no_check (eq_refl
  true)`: the virtual machine runs the decoder and the checker in one computation when Rocq's
  kernel checks the proof, and nothing is written out. `py/e3mkcert.py` writes this form; the
  strings are those of step E4, byte for byte, and `cpp/run_e3.sh --check` makes the 21 files
  again and finds them identical (*measured*: on 12 processes of the shared Linux machine, 4 min and 1,485 s
  of processor time). `DlDecode.chunks`, which only the written-out form
  used, is gone.
- **What is trusted, exactly.** The decoder is now in the proof, and with it the primitives it uses:
  `Print Assumptions add_4_4_correct` lists, beside the four axioms, `PrimInt63.int`, `add`, `sub`,
  `mul`, `eqb`, `ltb`, `land`, `lor`, `lxor`, `lsl`, `lsr`, `PrimString.string`, `length`, `get`,
  `PrimArray.array`, `make`, `get`, `set` (*measured*; the same 18 for each of the seven theorems
  that rest on the certificates). They are no axioms of a library: each is a type or an operation
  declared with `Primitive`, computed by Rocq's kernel and its virtual machine. So the trusted base
  of `add_4_4` and `sub_4_4` is Rocq's kernel, its virtual machine (trusted since decision (2) of
  step E4), the implementation of these primitives in both, and the four axioms. The decoder
  itself is not trusted: the soundness theorem of the checker (`refutes_sound`) covers whatever
  list the decoder returns, since that list is what the virtual machine checks; a wrong decoding
  makes the build fail.
- **The audit** (`proofs/audit/audit.py`; nothing else of the audit changed): `CERTIFICATE_PRIMITIVES`
  names the 18 primitives; `CERTIFICATE_THEOREMS` names, per audit file, the seven theorems that
  depend on them (`add_4_4_correct`, `sub_4_4_correct` in `gen/Audit.v`; `add_4_4_ieee_correct`,
  `sub_4_4_ieee_correct` in `gen/IeeeAudit.v`; `IeeeAdd44.add_4_4_ieee_finite`,
  `IeeeAdd44.sub_4_4_ieee_finite`, `add_sub_4_4_binary64_binary32` in `audit/HandAudit.v`; the
  bridges `add_4_4_ieee_bridge` and `sub_4_4_ieee_bridge` rest on no certificate and keep the four
  axioms) and the two theorems of the negative control; every other theorem keeps
  `allowed_axioms.txt` alone; a listed theorem with any other assumption is rejected; a listed name
  that its audit file does not audit (`MISSING`), or whose theorem depends on none of the
  primitives (`UNNEEDED`), fails the audit, so that the list names exactly the theorems that need
  it and cannot outlive them; the report marks each allowed primitive `primitive`. A fourth negative control,
  `proofs/audit/BadPrimitives.v` (the Makefile's `audit-primitives`): three theorems with the same
  two primitives, `PrimInt63.int` and `PrimInt63.add`; the one listed is accepted, the one listed
  that also uses an axiom not allowed is rejected, the one not listed is rejected, and the target
  fails unless the check fails and gives these three verdicts. `audit/BadCertificate.v` checks `cert_NAME`
  directly. The reference pages of `add_4_4` and `sub_4_4` name the primitives, read from the
  script (`docs/tools/reference.py`).
- **The cost** (*measured*, the same machine and container as section 11.3, under a load of 30 to
  60 from other users):

  | part | step E4 (written out) | step E4b (checked as decoded) |
  |---|---|---|
  | the 21 certificates, processor time | 8,708 to 9,514 s | 1,358 s |
  | the largest certificate | 2,368 to 2,869 s, 12.7 GB (`o3_1`) | 288 s (`o3_1`); at most 1.9 GB (`crit24`) |
  | the smallest | 9.4 s | 9.2 s (`crit5`) |
  | the IEEE layer `IeeeAdd44.v` | 15 s, 1.7 GB | 11 s, 0.5 GB |
  | the whole build, 246 files, processor time | 10,696 s | 3,373 s |

  The whole build and the audit on four processes (`make -j4`, as the CI's runner has), run side by
  side: 2,762 s (46 min) and 5,176 s of processor time, against 2,384 s (40 min) and 3,621 s for
  the commit before step E3's files came in (`main` at version 0.10.0), so a sixth more time and
  43% more processor time. The certificates now run in parallel with the rest; the audit, which
  runs its files one after the other, is most of the difference in time. The largest memory of
  the build, 11.2 GB, is that of a file of the round-up interval (`IeeeIntervalConvert2.v`), the
  same before.
- **The CI.** The proofs workflow keeps its one step: the serial step of the certificates that
  the form of step E4 needed is not needed. On version 0.11.0, which the sum joined to land, the
  same side-by-side run (four processes each, under a load of 60 to 90) took 3,962 s (66 min) and
  7,588 s of processor time, against 3,446 s (57 min) and 5,396 s for 0.11.0: 15% more time and 41%
  more processor time, the largest memory 11.2 GB in both, and the text scan counts 260 files. The
  build and audit of 0.11.0 took 28.6 minutes on the hosted runner; 15% more gives about 33
  minutes, and 41% more on a run as slow as the slowest seen (34.3 against 26.6 minutes for two
  commits of one day at version 0.10.0), the bound if the runner's time grew as the processor time,
  about 52. The limit is 70 minutes, that bound and a third more.
