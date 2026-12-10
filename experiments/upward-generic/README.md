# The round-up interval proved for every number of limbs: a feasibility probe (step K1)

**EXPERIMENT. Nothing here is part of the library or of its build** (`make -C proofs` and CMake
do not see this directory). It asks whether the round-up interval of k limbs
(`include/kairn/upward2.hpp`, `include/kairn/upward4.hpp`, proved per size by walking printed
listings) can be proved sound for
*every* k by one IEEE-level theorem by induction, with the code for any `K` generated from the same
description, as the owner decided on 2026-12-10 ("proved for every k, probe first"; "any k at
compile time"; "containment only for now" for the product's width; first scope: scalar add, sub,
mul, square, operations with a plain number, array functions, `float` as well as `double`).

Every claim carries one label: *machine-checked* (a Rocq 9.0.1 + Flocq 4.2.2 theorem in `rocq/`,
its axioms printed by `rocq/GenAudit.v`), *Admitted* (stated in Rocq, not proved: listed in
[The Admitted](#the-admitted)), *measured* (computed by a program here, on the cases said), or
*argued* (prose).

## 0. The answer in short

1. **The sum is proved for every k.** One theorem, by induction on lists, for every k >= 2 and
   every precision, specials and overflow included: the interval sum, difference and sum with a
   number of the generic model contain the exact range, return a valid state, are empty exactly
   when an operand is, and bound the range by Omega when bounded (*machine-checked*:
   `GenSumKernel.upward_add_k_correct`, `upward_sub_k_correct`,
   `GenSumNum.upward_add_num_k_correct`; no `Admitted`; axioms those of
   `proofs/audit/allowed_axioms.txt`): about 1270 lines of proof over a 520-line model, under 7 s
   to check on an AMD EPYC 7452. The invariant is the four-limb proof's direct argument made
   explicit ([2](#2-can-it-be-proved-by-induction)).
2. **The product is stated, not proved.** The generic model of the product and the square is
   written (`GenDefs.upward_mul_k`, `upward_sqr_k`), their soundness for every k is stated
   (`GenMul.upward_mul_k_spec`, `upward_sqr_k_spec`), and the lane lemma it needs, with the
   magnitude lemma under it, is *Admitted* with its exact statement. The only part that depends
   on k is that magnitude bound, in the lanes whose operands have heads >= 0; it gives a minimum
   precision of about log2(3 k^3) + 1 bits (9 at k = 4, 12 at k = 8, 15 at k = 16, at most 24 up
   to k = 140) (*argued*), within the owner's 24-bit limit. Estimate: 4 to 6 agent-days for the
   lane, 2 to 3 more for the interval product and square.
3. **The generic model is the shipped one at four limbs.** Evaluated inside Rocq on the same
   operands, the generic model at k = 4 and the shipped `Upward4Model` give the same IEEE numbers
   for the sum, difference, product and square on every one of 70 000 cases, and for the sum
   with a number on every state drawn (*measured*, `rocq/GenCheck*.v`). It is not *proved* equal:
   that would take one walk per kernel, and is not needed since the owner keeps the shipped
   kernels at K = 2 and 4. At k = 2 the generic sum is a different (tighter) network than the
   shipped two-limb sum.
4. **C++ for any K.** See [3](#3-generated-code-for-any-k), [4](#4-tests) and [5](#5-speed).
5. **Cost.** See [6](#6-cost-the-plan).

## Files

| File | What |
|---|---|
| `rocq/GenDefs.v` | The generic IEEE model: the blocks, the sum, the guard, the specials, the product lane (`mul_k_lead`), the interval kernels `upward_add_k`, `upward_sub_k`, `upward_neg_k`, `upward_add_num_k`, `upward_mul_k`, `upward_sqr_k`, as functions over lists, operation for operation `gen/kairn_gen/upward_k.py`. |
| `rocq/GenSum.v` | The sum's network for every k: the invariant and one lemma per block (cascade, levels, renormalization, guard). |
| `rocq/GenSumKernel.v` | One lane on all values (`add_lane_ok`); the statements and theorems of the interval sum and difference for every k. |
| `rocq/GenSumNum.v` | The sum with a number for every k. |
| `rocq/GenMul.v` | The statements of the product and the square for every k; the product lane and its magnitude lemma, *Admitted*. |
| `rocq/GenAudit.v` | `Print Assumptions` of each theorem. |
| `rocq/GenCheckBase.v`, `GenCheck4.v`, `GenCheckMul.v`, `GenCheckNear.v`, `GenCheckShow.v` | The comparisons of the generic model with the shipped one (question 1). |
| `rocq/build.sh`, `rocq/_CoqProject` | How to check them (from a copy of `proofs/`; see `build.sh`). |
| `cpp/` | The prototype header and its tests and benchmark (questions 3 to 5). |

## 1. A generic IEEE statement

**The model** (`rocq/GenDefs.v`). Floats are Flocq's `binary_float prec emax`, the operations
those of the generated models (`IeeeUpwardOperations.v`: `add_ru` ... `fms_ru`, rounded upward
with overflow; `min_nl`, `max_nl`, `le0` as variables given by their properties). A state of k
limbs is two lists, `XU` (the upper bound's limbs) and `XN` (the negated lower bound's), as the
four-limb model's arguments are bound-major. Each block of `upward_k.py` is a function, each loop
a structural recursion: `two_sum`, `two_sum_nonpos`, `rusum_*`, the cascade of the heads `casc`
(recursive in its length), the levels `gather`, the renormalization `renorm` (recursive in k), the
test, the guard `safe_n` (recursive in its number of passes, `max(1, k - 2)`), the clamp and the
specials; for the product `mterm`, `eterm`, `level`, `levels`, `chain`, `renorm_mul`,
`mul_k_lead`, the case table, `lexmax` and the slow path. Departures from the description, each
said in the file's header: the two lanes of an interval are two applications of one lane
function; a select whose mask is one boolean for a whole state selects the list; the sum with a
number computes with actual +0 limbs where the description folds a symbolic zero at trace time.

**The statements** have the shape of the generated four-limb statements
(`proofs/gen/Upward4Statements.v`) over lists of one length k >= 2, with the lengths of the
results added:

```coq
Definition upward_add_k_spec : Prop :=
  forall prec emax ... (min_nl_ok_ : min_nl_ok prec emax min_nl) (max_nl_ok_ : ...),
  forall (k : nat) (XU XN YU YN : list (binary_float prec emax)),
  (2 <= k)%nat -> length XU = k -> length XN = k -> length YU = k -> length YN = k ->
  upward_k XU XN -> upward_k YU YN ->
  let '(ZU, ZN) := GenDefs.upward_add_k prec emax ... XU XN YU YN in
  let X := in_upward_k XU XN in let Y := in_upward_k YU YN in
  length ZU = k /\ length ZN = k /\ upward_k ZU ZN /\
  (upward_empty_k ZU ZN <-> upward_empty_k XU XN \/ upward_empty_k YU YN) /\
  (forall x y : R, X x -> Y y -> in_upward_k ZU ZN (x + y)) /\
  (upward_bounded_k ZU ZN -> forall z : R, range_2 Rplus X Y z -> Rabs z <= omega prec emax).
```

`upward_k` is the library's vocabulary for every length (`IeeeUpwardVocabularyK.v`): the empty
state (NaN heads), or two bounds each an upper expansion (finite limbs, every pair an upper pair,
zeros after a head of magnitude Omega) or +infinity followed by zeros. So the statement covers the
special values (empty operands, unbounded operands, the whole line) and overflow (a result above
Omega is +infinity). The same shape: `upward_sub_k_spec`, `upward_add_num_k_spec` (with
`in_number_1 t`), `upward_mul_k_spec` and `upward_sqr_k_spec` (with the hypothesis
`prec_min_mul k <= prec` in place of the four-limb `4 <= prec`).

**At k = 4.** `upward_add_k_spec` at k = 4 is `upward_add_4_spec` word for word but for the
model: lists `[xu0; xu1; xu2; xu3]` for the variables, and `GenDefs.upward_add_k` for
`Upward4Model.upward_add_4`. So it implies the shipped statement exactly when the two models are
equal at k = 4, a lemma per kernel that this probe does **not** prove. Computing it is out of
reach (the shipped outputs have 10^14 to 10^15 nodes once every `let` is inlined:
`docs/developer/design/upward-k.md`, "Linking each size to the generic definitions"); a proof
would walk the listing as `proofs/theories/IeeeUpward4*Walk.v` do, a few hundred lines per
kernel.
What the probe measured instead (`rocq/GenCheck*.v`, both models run by `vm_compute` on a
format of 4 bits and emax 8, the results compared IEEE number by IEEE number, any NaN equal to
any NaN):

| Kernel, k = 4 | Limbs drawn one by one (mostly not states) | Near-canonical states |
|---|---|---|
| sum | 0 of 20 000 differ | 0 of 5 000 |
| difference | 0 of 20 000 | 0 of 5 000 |
| sum with a number | **813 of 20 000** | 0 of 5 000 |
| product | 0 of 5 000 | 0 of 5 000 |
| square | 0 of 5 000 | 0 of 5 000 |
| **two-limb sum, k = 2** | **4 047 of 20 000** | **2 583 of 5 000** |

The near-canonical draw takes the guard's fast path in 4 994 of 5 000 sums; the draw limb by limb
mostly takes the renormalization passes, so both paths are compared. The sum with a number
differs only on operands that are not states (the first: a NaN as the second limb of the lower
bound), where the shipped kernel leaves out the operations on its folded zeros and the generic
one does not: on states the two agree, as both are proved sound. The owner keeps the shipped
kernels at K = 2 and 4 (decision 26), so the generic theorem need not imply the shipped ones; the
table says the generic model is a faithful transcription of the description.

**At k = 2.** The generic sum is not the shipped two-limb sum: the description's `add_k` gathers
k - 1 levels exactly, the shipped `add_r` one fewer, and the shipped two-limb statements are
written in another vocabulary (`upward_2`, pairs). The generic statement at k = 2 is a theorem
about a different, proved kernel, and does not imply `upward_add_2_spec`. Their results differ on
half the near-canonical states; on the first (`GenCheckShow.v`), the generic upper bound is the
exact sum 12.890625 and the shipped one 12.953125.

## 2. Can it be proved by induction?

**Yes for the sum**, and more simply than at four limbs. The invariant, carried by induction on
the lists (`rocq/GenSum.v`):

> a list of floats is a *candidate above S* when every limb is finite, every limb after the head
> is at most 0, the sum of the limbs is at least S, and its last pair (a, b) is normalized,
> RU(a + b) = a, whenever a > -Omega.

It is the four-limb proof's direct argument (`IeeeUpward4SumLane.cand`, design page
`docs/developer/design/upward-k.md`, "The sums: a direct argument on all values") with its length
made a parameter. Every block keeps it and moves the total up; the blocks of fixed size are those
of the four-limb proof (`IeeeUpward4SumSteps.v`, reused as they are), and what is recursive gets
one lemma each, by induction:

| Lemma (`GenSum.v`) | What | Induction on |
|---|---|---|
| `casc_ok` | the cascade of the heads: with b the head of the smaller magnitude, `T0 - acc <= b + n - prev <= 0` at every step, so every term is at most 0 and they add up to at least x0 + y0 | its length |
| `heads_ok` | two_sum and the cascade (the exactness of RU(a - s), by Fast2Sum or Sterbenz, as at four limbs) | none |
| `gather_ok` | the levels, their errors carried down | the levels |
| `renorm_ts_ok`, `renorm_np_ok`, `vsum_ok` | the renormalization: k limbs, later ones at most 0, the total moved up, the last pair normalized by construction | k, the terms |
| `guard_ok` | the guard: any number of passes keeps a candidate, the fallback is one, and a candidate whose test passed is normalized pair by pair when its head is above -Omega | the passes |

Then `GenSumKernel.add_lane_ok` (one lane on all values: NaN, +infinity, overflow, the
candidate's clamp into a bound by `IeeeUpward4SumSteps.specials_k`), the guard's select on both
lanes equal to the per-lane guard (`upward_add_k_lanes`), and the interval theorems by the
library's `IeeeUpwardKFacts.upwardk_binary_facts` and `upwardk_number_facts`.

The facts special to four limbs and how they scale:

- *the number of passes of the guard* (2 at k = 4, `max(1, k - 2)`): no role in soundness;
  `guard_ok` holds for any number of passes. It only sets how often the fallback is taken.
- *the cascade's length* (3 at k = 4, k - 1): any length (`casc_ok`).
- *the precision*: none for the sums, as at four limbs (every theorem holds for every `prec`
  and `emax` with `prec < emax`).
- *the product's magnitude constant* (`IeeeUpward4MulSteps.plus_products`, from precision 4): the
  only fact that grows with k ([the product](#the-product)).

### The product

Not proved. `rocq/GenMul.v` states, over the generic model, the two facts the four-limb proof
establishes for its listing (`IeeeUpward4MulLane.mul4_lane_full`), *Admitted*:

```coq
Theorem product_lane_ok : forall P Q : list float,
  length P = length Q -> (2 <= length P)%nat -> (prec_min_mul (length P) <= prec)%Z ->
  Forall (fun a => finite a) P -> Forall (fun a => finite a) Q ->
  plus_kind_k P Q \/ minus_kind_k P Q ->
  fst (product_lane P Q) = false ->
  length (snd (product_lane P Q)) = length P /\
  upward_bound_k (snd (product_lane P Q)) /\
  xle (XFin (val_k P * val_k Q)) (xval_k (snd (product_lane P Q))) = true.

Lemma plus_network_magnitude : forall P Q : list float, ... plus_kind_k P Q ->
  flt (fabs (mul_ru (nth 0 P pzero) (nth 0 Q pzero))) cmax = true ->
  let z := snd (mul_k_lead P Q) in Forall (fun a => finite a) z /\ val (hd pzero z) <= Om.
```

What it needs. The argument is the sum's: every block of the product's network (the products and
their errors by `fms`, the levels with `two_sum_nonpos`, `two_sum3_any` and `two_sum`, the chain
of `fma`, `renorm_mul` with `fast_two_sum` at the top) keeps finite values, later values at most
0, and moves the total up; that part is mechanical at the sum's rate. What is new is finiteness:
a value rounded upward is finite when its exact value is at most Omega. In a *minus* lane
(P <= 0, Q >= 0 limb by limb, the lanes where the product is at most 0) every value after the
leading product is at most 0, so nothing more is needed. In a *plus* lane (heads >= 0, later limbs
at most 0 and each at most r = 2^(1-p) times the one before, the limbs of upper expansions) the
products of two later limbs are positive. The four-limb proof bounds each against
U = 2^(emax - p) from precision 4. For k limbs (*argued*): |p_i| <= r^i p0 and |q_j| <= r^j q0
with p0 q0 <= T = 2^emax, so the exact positive products add up to at most 2 U r / (1 - r)^2,
about U / 3 from precision 4; what grows with k is the rounding upward of the M(k) operations
that carry them, each at most a factor (1 + r) and an absolute 2^emin, so they stay below U when
(1 + r)^M(k) <= 3, that is p >= log2 M(k) + 1. M(k), the operations of one lane of
`mul_k_lead`, is 111 at k = 4, 466 at k = 6 and 1197 at k = 8, below 3 k^3. Hence the hypothesis
`prec_min_mul k = log2(3 k^3) + 1`: 9 at k = 4, 11 at k = 6, 12 at k = 8, 15 at k = 16, 18 at
k = 32, at most 24 up to k = 140. A sufficient condition: the four-limb proof, which bounds each
product on its own, needs 4, and a careful proof may lower the formula. **Flagged and recorded:**
the generic product, as stated, needs a minimum precision growing like 3 log2 k; `float` (24 bits)
and `double` (53) are above it at every size that matters.

Then the interval product and square for every k are the four-limb proofs
(`IeeeUpward4Mul.v`, `IeeeUpward4Sqr.v`, `IeeeUpward4MulSpecial.v`: the case table, `lexmax`, the
slow path), whose arguments do not depend on k, rewritten over lists.

## 3. Generated code for any K

**Today** (*argued*, from `gen/`): `gen/kairn_gen/upward_k.py` is written with Python loops over
the limbs, but it is *traced* at one K into a straight-line listing per kernel
(`gen/kernels/upward_*_4.kernel`); one printer writes the listing as the Rocq model
(`proofs/gen/Upward4Model.v`, one `ulet` per statement), others as C++
(`include/kairn/gen/upward4.hpp`, one intrinsic or scalar operation per statement). The trusted step is that a printed statement
means the same in Rocq and in C++, one operation at a time; there are no loops to trust, and the
proofs walk the printed chain. That cannot give *any* K: each K is a new listing, a new model and
a new walk, and the walks grow with the listing (477 statements for the four-limb sum, 1499 for
the product).

**Proposed: one description with its loops kept, printed twice.** The networks use few shapes of
iteration, all visible in `rocq/GenDefs.v`, which is what such a printer would emit:

| Shape | In the networks | Rocq (as `GenDefs.v`) | C++ (as the prototype) |
|---|---|---|---|
| map, zip over the limbs | the later limbs' `two_sum_nonpos`, the selects of the case table, the clamp | `map`, `zipw` | a `for` over `0..K` on `std::array` |
| left fold | `rusum_left`, the levels' chains (`tsn_from`, `ts_from`, `ts3_from`), the chain of `fma` | `Fixpoint` on the list | a `for` with an accumulator |
| right fold | `rusum_bottom`, the renormalization's pass (`vsum`, `vsum_m`) | `Fixpoint` on the list | a `for` downwards |
| recursion on k | the cascade, the renormalization (k, then k - 1, ...), the guard's passes | `Fixpoint` on `nat` | a `for` over the passes, or a recursive `template` |
| index-generated lists | the products `p_i q_(j-i)` of a level, `chain_pairs` | `map`, `seq`, `flat_map` | a `for` with `constexpr` bounds |
| straight-line blocks | `two_sum`, `fast_two_sum`, `two_sum3`, the specials | `Definition` | an inline function, as today |

A small description layer with these constructs (a few hundred lines of Python beside
`upward_k.py`) would be printed to Rocq `Fixpoint`s and `Definition`s, replacing the hand-written
`GenDefs.v` with the proofs unchanged, and to one C++ `template <class T, int K>`. **The trusted
base grows**: besides "one statement means the same in Rocq and in C++", each construct above
must mean the same in its two printed forms (a `for` over a `std::array` with compile-time bounds
against a `Fixpoint` over a list: the order of evaluation, the bounds, the indices). It is a fixed,
small set, audited once and not per kernel; a differential check makes printer mistakes visible:
traced at K = 2..8, the template must give the listings of `upward_k.py` operation for operation,
and run, the per-size kernels' results bit for bit (the prototype already does the latter at
K = 4, [4](#4-tests)). Two alternatives, both worse: printing C++ from the Rocq functions
(an extraction-like printer, a larger trusted step), or tracing every K the library offers into a
listing and walking each (no "any K", a walk per kernel and size).

**The prototype** (`cpp/upward_generic.hpp`) is that template written by hand from `upward_k.py`
(K a template parameter, the networks over a policy of two-lane operations: SSE2 with FMA, NEON,
or two scalar numbers of `double`, `float` or an emulated tiny format). *Pending.* The C++ prototype (`cpp/`) was still being written and measured by a separate agent when this README was committed; its header, tests and benchmark are not yet part of this commit, and this section is to be completed from its report.

## 4. Tests

The Rocq-side comparisons are in [1](#1-a-generic-ieee-statement). *Pending.* The C++ prototype (`cpp/`) was still being written and measured by a separate agent when this README was committed; its header, tests and benchmark are not yet part of this commit, and this section is to be completed from its report.

## 5. Speed

*Pending.* The C++ prototype (`cpp/`) was still being written and measured by a separate agent when this README was committed; its header, tests and benchmark are not yet part of this commit, and this section is to be completed from its report.

## 6. Cost: the plan

To reach the owner's first scope (scalar add, sub, mul, square, operations with a plain number,
array functions, `float` and `double`, for every K >= 2 other than 2 and 4, proved for every k).
Agent-days are of an Opus agent at the rate of this probe (the sum's 1270 lines of proof and the
model took about one); tokens are a rough figure, not measured (about 10 to 20 million per
agent-day, mostly the cached context of the proofs read).

| Step | What | Agent-days | Risk |
|---|---|---|---|
| G1 | The product lane for every k (`GenMul.product_lane_ok`, `plus_network_magnitude`): the levels, the chain and `renorm_mul` by induction with the four-limb blocks (`IeeeUpward4MulSteps.tsa_block`, `fhead_block`, the sum's), the minus lanes first (every value at most 0, no magnitude), then the plus lanes with the magnitude bound | 4 to 6 | the magnitude bound through the levels is the one new argument; if it costs more than argued, a larger `prec_min_mul` (still far below 24 bits) is the fallback. At k = 2 the description's product ends with `fast_two_sum`, whose pair is normalized only under Fast2Sum's condition: prove from k = 3 (K = 2 keeps its own kernel) |
| G2 | The interval product and square for every k: the case table, `lexmax`, the slow path (`IeeeUpward4Mul.v`, `IeeeUpward4Sqr.v`, `IeeeUpward4MulSpecial.v` over lists; their arguments do not depend on k) | 2 to 3 | low |
| G3 | The product by a number: its model (`P` times `(abs t, +0, ...)`, the lanes exchanged for t < 0, as the prototype computes it) and its proof (a minus or plus lane of G1) | 1 to 2 | low |
| G4 | One description, two printers ([3](#3-generated-code-for-any-k)): the description's blocks written once with explicit loops and recursion on k, printed to the Rocq model (replacing the hand-written `GenDefs.v`, the proofs unchanged) and to the C++ template; a check that the printed template, traced at K = 2..8, gives the listings of `upward_k.py` | 3 to 5 | the trusted printers grow by loops and indexing; the owner has to accept that |
| G5 | The type `Interval<T, K>` for every K in `include/`, K = 2 and 4 dispatching to the shipped kernels, the other K to the printed template; the operators, the number operations, `float` (after step F1) | 2 to 3 | compile time and code size at large K (measured in [5](#5-speed)) |
| G6 | The array functions for every K | 1 to 2 | low |
| G7 | Tests (tiny formats exhaustively at K = 3..8, binary64 and binary32 at random, every K against the per-size listings), the audit of the new theorems, documentation | 2 to 3 | CI time: the generic proofs check in seconds, unlike the per-size walks |
| | **Total** | **15 to 24** | roughly 150 to 500 million tokens |

What cannot be done, or not this way:

- **One theorem that also covers the shipped two-limb kernels.** The generic sum at k = 2 is a
  different network (and a different vocabulary); the shipped two-limb kernels keep their own
  proofs, as decided.
- **The generic theorem implying the shipped four-limb statements** without one walk per kernel
  (a few hundred lines each): the models agree on every case measured, but computation cannot
  compare them. Not needed while K = 4 keeps its kernels.
- **A width bound for the generic product**: not attempted (decision 27).
- **The product at any precision**: the generic statement needs about log2(3 k^3) + 1 bits (the
  four-limb one needs 4); fine for `float` and `double`, recorded.
- **What no proof here covers**, as today: that the compiler keeps the rounding mode, the
  barriers and the operations as printed (the shipped kernels' trusted step).

## The Admitted

Only in this directory, by design:

| Where | What | Why |
|---|---|---|
| `rocq/GenMul.v`, `plus_network_magnitude` | the magnitude of a plus lane of the product (finite values, head at most Omega) under `prec_min_mul k <= prec` | the part of the product that depends on k ([the product](#the-product)) |
| `rocq/GenMul.v`, `product_lane_ok` | one lane of the product is a bound above P Q | the product's network not yet walked by the induction |

`rocq/GenAudit.v` prints, for `upward_add_k_correct`, `upward_sub_k_correct` and
`upward_add_num_k_correct`, exactly the four axioms of `proofs/audit/allowed_axioms.txt` that the
library's theorems use (`ClassicalDedekindReals.sig_not_dec`, `sig_forall_dec`,
`FunctionalExtensionality.functional_extensionality_dep`, `Classical_Prop.classic`), and for
`product_lane_ok` itself.

## Runs

The Rocq files, on an AMD EPYC 7452 (Rocq 9.0.1, Flocq 4.2.2, `sh build.sh` from a copy of
`proofs/` whose dependencies were built first):

| Run | Last line(s) |
|---|---|
| `sh build.sh` (GenDefs, GenSum, GenSumKernel, GenSumNum, GenMul, GenAudit) | 1.27 s, 3.63 s, 1.96 s, 2.12 s, 0.85 s, 4.06 s; `GenAudit.v`: the four allowed axioms for each of the three theorems, `GenMul.product_lane_ok` for the product lane |
| `sh build.sh GenCheck4.v` | `(0, None)`, `(0, None)`, `(813, Some 967050983)`, `(4047, Some 4)`; 697 s |
| `sh build.sh GenCheckMul.v` | `(0, None)`, `(0, None)`; 131 s |
| `sh build.sh GenCheckNear.v` | `(4994, Some 11)` (the sums taking the fast path), then `(0, None)` five times, then `(2583, Some 1966956721)`; 324 s |
| `sh build.sh GenCheckShow.v` | the three first disagreements, printed |

The C++ runs: pending (see [3](#3-generated-code-for-any-k)).

## Surprises

- The generic sum needed less than the four-limb one: neither the guard's number of passes nor
  the cascade's length plays a role in soundness, and the fixed-size blocks of the four-limb proof
  were reused as they are. About 1270 lines prove every k, against about 2400 for the four-limb
  sums' lane, walk and kernels.
- The generic model, transcribed by hand into recursion, computes the shipped four-limb kernels'
  results bit for bit on every case drawn, the product's case table and slow path included.
- The sum with a number differs from the shipped kernel on operands that are not states (813 of
  20 000 drawn limb by limb), from the description's symbolic zeros: harmless, both proved on states.
- At k = 2 the description's generic sum is not the shipped two-limb sum and is sometimes tighter;
  and the description's product at k = 2 ends with `fast_two_sum`, whose last pair is normalized
  only under Fast2Sum's condition (a generic product theorem from k = 3, or that condition).
