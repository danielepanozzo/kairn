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
4. **C++ for any K.** Proposed: the description written once with its loops kept (maps, folds,
   recursion on k, index-generated lists), printed to the Rocq model and to one C++ template; the
   trusted base grows by that fixed set of constructs ([3](#3-generated-code-for-any-k)). A
   prototype template written by hand (`cpp/upward_generic.hpp`, any K >= 2 at compile time,
   register and two-number forms, `double` and `float`) gives the description's own results bit for
   bit at K = 2..8, the shipped four-limb kernels' bit for bit on 2 million cases per kernel, and
   passes the exact oracle (validity, emptiness, containment, the bound by Omega) on 70.7 billion
   exhaustive cases of tiny formats at K = 3..5, 4.8 billion random ones at K = 3..8 and 2 million
   per kernel in binary64 and binary32 at K = 2..8. The only failures are products at precision 1
   from K = 4, far below the stated bound; precision 2 passes at every K tested
   (*measured*, [4](#4-tests)).
   At K = 2 it is tighter than the shipped two-limb sum on 27% of random binary64 cases and never
   looser; its products equal the shipped two-limb ones bit for bit.
5. **Speed.** At K = 4 the template runs at the shipped kernels' speed for the sum and the square
   (the product: 0.98 to 1.06 on an AMD EPYC 7452, 1.45 on an Apple M3 Max; the operations with a
   number 1.1 to 2.0, their +0 limbs not folded); the time follows the operation count, about K^2 for the
   sums and K^3 for the products: K = 8 costs 3.4 to 4 times K = 4 for a sum, 8 to 15 times for a
   product (*measured*, [5](#5-speed)).
6. **Cost.** 16 to 25 agent-days to the owner's first scope. The C++ tests changed the plan
   little: a day more for the array forms (not prototyped), the tests split by K, and three
   requirements for the printer (compile-time expansion, a description generic in K, optionally
   the folded +0 limbs) ([6](#6-cost-the-plan)).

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
| `cpp/` | The prototype template `upward_generic.hpp`, the emulated tiny formats, the checkers (exact oracle on tiny formats and on binary64 and binary32, the description's own evaluation, the shipped kernels), the benchmark, the code-size tools; `cpp/README.md` (questions 3 to 5). |
| `results/` | The logs of the C++ runs ([Runs](#runs)). |
| `GENERATOR.md`, `printed/` | Step G4: the description `gen/kairn_gen/upward_generic.desc` printed by `python3 gen/kairn-gen generic` as the Rocq model (`printed/GenDefs.v`, equal to `rocq/GenDefs.v` by conversion, the proofs compiled on it unchanged) and as the C++ template for any K (`printed/upward_generic_printed.hpp`, the prototype's results bit for bit); what must be trusted, the checks, the measurements, the proposed placement. |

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

**The prototype** (`cpp/upward_generic.hpp`, about 1000 lines) is that template written by hand
from `upward_k.py`: `ug::Kernels<O, K>` (add, sub, neg, add_num, mul, mul_special, mul_num, sqr)
over the networks `ug::Net<O>` (two_sum ... lexmax), K a template parameter where the module has
its constant K, the same operations, operand order and statement order. The policy `O` gives the
operations on a pair (lane 0 the upper bound's limb, lane 1 the negated lower bound's):
`RegOps`, one register of two doubles as the shipped kernels print them (SSE2 with FMA on x86-64,
NEON on arm64), or `NumbersOps<A>`, two scalar numbers of `A` = `double`, `float` (the hardware
under the rounding mode upward) or the emulated tiny formats of `cpp/tiny.hpp`. Barriers as the
shipped kernels (inputs, outputs, sign changes and products feeding a sum). Two departures, both
in the header: add_num and mul_num compute with actual +0 limbs, as the Rocq model does, where the
description folds its symbolic zero at trace time (the two agree in value and state; in bits on
every case run); and a select whose mask is one scalar test (the guard's "both lanes pass", the
product's case table, the slow paths) is a C++ conditional, the fallbacks cold functions. One
difference of form from the shipped listing, not of values: the product chooses its operands P and
Q by such conditionals on the case flags and runs one product network, where the shipped kernel
prints one branch per case, each with its own copy of the network. Details, build and runs:
`cpp/README.md`.

*Loops* (*measured*, `cpp/codesize.py`: the cycles of each kernel's control-flow graph in the
disassembly). A first version wrote the loops over limbs as `for` loops with constant bounds and
an unroll pragma: Apple clang left loops, `memcpy` calls and spills in the products (at K = 4 three
loops in `mul`, 122 stack accesses against the shipped kernel's 52, and 1.83 times its time; 21
loops at K = 6), because the lengths of the product's lists were counters, constant only after an
unrolling the compiler declined. The version here expands every loop at compile time (`each<B, E>`,
a template recursion, every list length a constant expression): with Clang (Apple clang 21 on the
Mac, Clang 18 on the EPYC) no kernel has a loop at any K = 3..8; with GCC 13 `mul` and the cold path of `mul_num` keep one cycle at every K,
which is not a loop over limbs (no counter: a path through the tests of the product's case table
back to a block of products, laid out by GCC), and GCC lays out the shipped four-limb `mul` the same
way (two such cycles). A printer (step G4) should therefore emit compile-time expansion, not `for`
loops.

*Code size and compile time* (*measured*, the register form, the seven kernels at one K in one
object): with Apple clang 21, 0.28 s at K = 3 to 0.76 s at K = 8, `mul` 3.3 KB at K = 4 (the
shipped one 5.5 KB) and 27 KB at K = 8; with Clang 18 on the EPYC, 1.0 s to 3.1 s, `mul` 3.7 KB
(shipped 6.4 KB) and 30 KB; with GCC 13, 1.3 s to 8.1 s, `mul` 3.7 KB at K = 4 (shipped 9.0 KB)
and 34 KB at K = 8. The product's spills grow with K (at K = 8 about 1350 to 2000 stack accesses
in `mul` on x86-64: the registers do not hold the products of a level); the shipped `mul` is the
larger at K = 4 because of its copy of the network per case.

*Array forms* (*argued*; not in the prototype). The shipped functions on arrays
(`upward_add_4_arrays` ...) run the same network over four intervals per AVX2 register (two per
NEON register), the upper and lower bounds in separate registers, every select per element, and
when the guard's test fails for any element (`all_lanes`) they run the scalar kernel on each of the
four. The template's networks are written over a policy, so an array form is one more policy
(a pair of wide registers, the masks per element, "both lanes pass" becoming "all elements pass")
and a loop with that scalar fallback; the networks do not change. Not built or measured here: an
item of G6.

*`float`* (*measured* in the two-number form). The template runs on `float` as on `double`
(`NumbersOps<HardArith<float>>`); binary32 is checked against the exact oracle at K = 2..8
([4](#4-tests)). The register forms here are for `double`; a register form for `float` is one more
policy, and `float` in the shipped two- and four-limb kernels is step F1, not duplicated here. The
product's stated precision bound `prec_min_mul K` is at most 24 up to K = 140, so the stated
theorem covers `float` at every K the library would offer.

## 4. Tests

The Rocq-side comparisons are in [1](#1-a-generic-ieee-statement). The C++ prototype is checked
(*measured*, `cpp/`, every log in `results/`) against an exact oracle, against the description and
against the shipped kernels. The oracle (`cpp/check_tiny.cpp`, `cpp/check_b64.cpp`) checks the four
conclusions of the statements on canonical operands: I1 the result is a valid state
(`upward_k`), I2 it is empty exactly when an operand is, I3 every exact result on members is a
member (infinite bounds included), I5' a bounded result has the exact range within
[-Omega, Omega]; values are exact integers in units of the smallest subnormal (128-bit for the
products), so the oracle itself does no rounding.

| Check | Cases | Result |
|---|---|---|
| The emulated formats (`cpp/tiny.hpp`) against the description's interpreter (`gen/kairn_gen/interp.py`) | every datum, pair and triple of five formats of 1 to 4 bits: 1.9 million operations | 0 mismatches (both machines) |
| The template against the description's own evaluation (`upward_k.py` evaluated on `interp.Machine` at the same K), bit for bit | K = 2..8, five formats of 1 to 5 bits, 200 random states per kernel: 56 000 cases | 0 mismatches; add_num and mul_num also against the description's folded kernels: 0 differences in value or state, none in bits |
| Exact oracle, tiny formats, **exhaustive**: every canonical state (zeros of every sign, every empty state; the largest formats with +0 later limbs), every pair, every number t of the format | K = 3: seven formats up to 3 bits (32.3 billion cases); K = 4: six formats up to 2 bits (33.3 billion); K = 5: four formats up to 2 bits (5.2 billion) | 0 failures but at K = 4 and precision 1 (below) |
| Exact oracle, tiny formats, **random** in classes: random admissible limbs, the tightest expansions of random values, the specials, deep cancellation, products near overflow | K = 3..8, five formats of 2, 3, 5, 8 and 11 bits, 20 million cases per kernel (960 million per K) | 0 failures in 4.8 billion cases, precision 2 included at every K |
| Exact oracle, the products below the stated precision | K = 3..8, precision 1 to 6, two maximal exponents each, 10 million cases per kernel | failures only at precision 1: from K = 5 at emax 20, mul and sqr (137 125 to 267 547 and 496 298 to 815 353 of 10 million); none at precision 2 to 6 at any K; none at K = 3 |
| Exact oracle, binary64 (register and two-number forms) and binary32 (two-number form), under the rounding mode upward | K = 2..8: 2 million cases per kernel, K, type and form on the AMD EPYC 7452, 200 000 on the Apple M3 Max | 0 failures |
| The shipped four-limb kernels (`kairn/upward4.hpp`), bit for bit | the same binary64 cases, both forms, both machines | 0 differences in bits for every kernel, add_num and mul_num included |
| The shipped two-limb kernels (`kairn/upward2.hpp`) | the same, K = 2 | add and sub differ on 27% of the cases (539 253 of 2 million), add_num on 14%: the template always tighter, never looser; neg, mul, mul_num, sqr, mul_special identical in bits |

**The only failures** are the products at precision 1 from four limbs (below), outside the shipped
theorem's hypothesis (`4 <= prec`) and far below the generic statement's `prec_min_mul 4 = 9`.
At four limbs, exhaustively on the format of 1 bit and emax 5 (Omega = 16), `mul` fails on 1 029 939 of
6.7 billion pairs (I1 and I3; I2 on 10 577) and `sqr` on 225 of 82 144 states. The smallest case:
the square of x = [-1.125, 0] (N = (2, -1/2, -1/4, -1/8), U = (0, 0, 0, 0)) gives an upper bound
NaN: in the description's own evaluation the error terms, each rounded up at one bit, reach
Omega, the renormalization's RU(4 + 16) overflows to +infinity and infinity minus infinity is NaN.
The template is the description bit for bit, so the shipped four-limb listing computes the same at
that precision. K = 3 passes every pair at precision 1 (up to emax 5).

**The precision the products need, measured.** Below the stated bound nothing fails until
precision 1: K = 3 passes at precision 1 everywhere (exhaustively up to emax 5, and in 10 million
random cases at emax 3 and 20), K = 4 to 8 fail at precision 1 (K = 4 exhaustively at emax 5, K = 5
to 8 in the random draws at emax 20, every failure an upper or lower bound NaN, I1 and I3) and pass
at precision 2 to 6 (the smallest failing cases of each K are in `results/tiny_precision_linux.log`).
The smallest precision without a failure found is 1 at K = 3 and 2 at K = 4 to 8, where the generic statement assumes `prec_min_mul K` = 8, 9, 10, 11, 12, 12 and the
four-limb theorem 4: the stated bound is a sufficient condition with a wide margin, as argued in
[the product](#the-product) (it bounds each rounding by a worst case), and a careful proof could
lower it; `float` and `double` are far above both.

## 5. Speed

*Measured* (`cpp/bench.cpp`): the register form, one interval at a time, ns per operation, the
least of 7 runs; *throughput* `z[i] = x[i] op y[i]` over 1024 positive intervals, *latency* a chain
`z = z op y[i]`; the ratio is to the shipped four-limb kernel (`kairn/upward4.hpp`, same form) on
the same machine. Before timing, the K = 4 template and the shipped kernels are compared on the
operands (bit for bit for add, mul, sqr; by value for add_num and mul_num).

Throughput, an Apple M3 Max (Apple clang 21, NEON):

| | add | mul | sqr | add_num | mul_num |
|---|---|---|---|---|---|
| shipped K = 4 | 14.3 | 14.4 | 21.3 | 12.6 | 10.1 |
| template K = 3 | 7.8 (0.55) | 9.0 (0.63) | 8.7 (0.41) | 8.0 (0.64) | 5.9 (0.59) |
| template K = 4 | 14.2 (1.00) | 20.8 (1.45) | 21.8 (1.03) | 14.8 (1.18) | 15.7 (1.56) |
| template K = 6 | 30.8 (2.17) | 79.4 (5.52) | 80.4 (3.78) | 30.6 (2.43) | 74.5 (7.42) |
| template K = 8 | 56.5 (3.97) | 214.0 (14.9) | 222.6 (10.5) | 55.4 (4.41) | 202.9 (20.2) |

Throughput, an AMD EPYC 7452 (GCC 13, SSE2 with FMA; a shared machine, noisier):

| | add | mul | sqr | add_num | mul_num |
|---|---|---|---|---|---|
| shipped K = 4 | 27.2 | 40.4 | 45.1 | 24.3 | 23.8 |
| template K = 3 | 15.2 (0.56) | 11.6 (0.29) | 13.7 (0.31) | 16.4 (0.68) | 10.8 (0.46) |
| template K = 4 | 27.1 (1.00) | 39.3 (0.98) | 43.4 (0.97) | 29.0 (1.20) | 38.0 (1.60) |
| template K = 6 | 54.2 (2.00) | 131.7 (3.27) | 139.4 (3.09) | 55.7 (2.29) | 125.8 (5.30) |
| template K = 8 | 91.4 (3.37) | 356.5 (8.83) | 358.6 (7.95) | 92.0 (3.79) | 339.7 (14.3) |

Latency (the logs, `results/bench_*.log`) gives the same picture, the K = 4 template's `mul` at
1.05 (Mac) and 1.00 (EPYC) of the shipped one. With Clang 18 on the EPYC
(`results/bench_linux_clang.log`) the K = 4 template's throughput ratios are 1.01 (add), 1.06
(mul), 1.02 (sqr), 1.14 (add_num), 1.98 (mul_num), and K = 8's 3.61, 10.4, 8.72, 3.68, 15.0; a second
GCC run after the tests (`results/bench_linux_gcc_again.log`) is within 4% of the first. What the
tables say:

- **At K = 4 the template is the shipped kernel's speed** for add and sqr everywhere, and for mul
  on the EPYC (0.98 with GCC, 1.06 with Clang 18); on the Mac its `mul` takes 1.45 times the
  shipped one in throughput (1.05 in latency), the same operations bit for bit: most likely the
  template's selects of P and Q on the case flags, where the shipped kernel branches once per case
  (its code 1.7 times larger), *argued*. add_num and mul_num take 1.2 and 1.6 times (up to 2.0 with
  Clang 18): the work on the +0 limbs that the shipped kernels fold away (33 and 47 more statements
  of 215 and 196, `results/opcount.log`).
- **The time follows the operation count.** The sums grow like K^2 (83, 178, 309 rounded
  operations per lane at K = 4, 6, 8: times 2.1 and 3.7; measured 2.0 to 2.2 and 3.4 to 4.0), the
  products like K^3 (85, 323, 797: times 3.8 and 9.4; measured 3.3 to 3.8 and 9.1 to 10.3 for
  mul). Against the shipped K = 4, K = 8 costs 3.4 to 4 times for a sum, 8 to 15 times for a
  product (20 for mul_num on the Mac).
- K = 3 costs about half of K = 4, the products a third on the EPYC.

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
| G3 | The product by a number: its model (`P` times `(abs t, +0, ...)`, the lanes exchanged for t < 0, as the prototype computes it) and its proof (a minus or plus lane of G1) | 1 to 2 | low. The +0 limbs cost 1.2 (sum) and 1.6 (product) times the folded kernels at K = 4 ([5](#5-speed)); printing the folded networks instead needs a lemma that folding keeps value and state (a zero's sign may change): about half a day more, optional |
| G4 | One description, two printers ([3](#3-generated-code-for-any-k)): the description's blocks written once with explicit loops and recursion on k, printed to the Rocq model (replacing the hand-written `GenDefs.v`, the proofs unchanged) and to the C++ template; a check that the printed template, traced at K = 2..8, gives the listings of `upward_k.py` | 3 to 5 | the trusted printers grow by loops and indexing; the owner has to accept that. Measured by the prototype: the C++ printer must expand the loops at compile time (`for` loops with an unroll pragma left loops and spills in the products, 1.8 times slower at K = 4), and `upward_k.py` fixes three names at four limbs (`K`, the default of `out_names`, `_special_call`; rebound in memory to evaluate it at other K): to be made generic |
| G5 | The type `Interval<T, K>` for every K in `include/`, K = 2 and 4 dispatching to the shipped kernels, the other K to the printed template; the operators, the number operations, `float` (after step F1) | 2 to 3 | low: the seven kernels at K = 8 compile in 0.8 s (Apple clang 21), 3 s (Clang 18) and 8 s (GCC 13), `mul` 27 to 34 KB ([3](#3-generated-code-for-any-k)) |
| G6 | The array functions for every K: a policy of wide registers (the masks per element, the scalar kernel as fallback, as the shipped array forms), not prototyped here | 2 to 3 | medium: not built or measured by this probe |
| G7 | Tests (the prototype's: the exact oracle on tiny formats and on binary64 and binary32, the description's own evaluation, the shipped kernels), the audit of the new theorems, documentation | 2 to 3 | CI time: the generic proofs check in seconds, unlike the per-size walks; the tests must be split by K (Clang 18 had not finished compiling the tiny-format checker, K = 2..8 in one unit, after 14 minutes on the shared machine and was stopped; GCC 13 compiled it) |
| | **Total** | **16 to 25** | roughly 150 to 500 million tokens |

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

The C++ runs (`cpp/README.md` says how to build and run them; every log in `results/`), on an
Apple M3 Max (Apple clang 21, NEON) and on an AMD EPYC 7452 (GCC 13 unless said, Clang 18;
SSE2 with FMA; at most 32 threads):

| Run | Machine | Last line(s) |
|---|---|---|
| `run_crosscheck.sh` | both | `... 0 mismatches` for each of the five formats (`tiny_crosscheck_*.log`) |
| `run_pycheck.sh BIN 200` | Mac | `pycheck done: status 0`; 35 runs of `1600 cases, 0 mismatches` |
| `run_b64.sh BIN T 200000` | Mac | `check_b64 done: 0 failed` (both builds), `run_b64 done: status 0` |
| `run_b64.sh BIN 32 2000000` | EPYC | the same (`b64_linux_gcc.log`) |
| `run_tiny.sh BIN 32 exhaustive` | EPYC | `run_tiny exhaustive done`; 17 runs, 16 with `0 failed`, `K=4 fp:1:-3:4 exhaustive done: 26994161280 cases, 1030164 failed` (precision 1) |
| `run_tiny.sh BIN 32 random` | EPYC | `run_tiny random done`; 30 runs of `160000000 cases, 0 failed` |
| `run_tiny.sh BIN 32 precision` | EPYC | `run_tiny precision done`; 72 runs, 68 with `0 failed`, the four others precision 1 at emax 20 and K = 5..8 (`40000000 cases, 633423 failed` to `1082900 failed`) |
| `bench` | Mac; EPYC with GCC, Clang 18, GCC again | `bench done` (`bench_*.log`) |
| `run_codesize.sh` | Mac; EPYC with GCC and Clang 18 | `codesize done: status 0` (`codesize_*.log`) |
| `opcount.py` | | the table of `opcount.log` |

The template printed from the description (step G4, [GENERATOR.md](GENERATOR.md)), each result
also compared bit for bit with the prototype's (logs `printed_*`):

| Run | Machine | Last line(s) |
|---|---|---|
| `printed/check_rocq.sh` (Rocq 9.0.1) | EPYC | `check_rocq done`; `47 definitions of the printed model are the hand-written ones`; the proofs on the printed model as above (`printed_rocq_linux.log`) |
| `check_b64_printed 100000` | Mac | `printed template: 16800000 cases, 0 differ from the prototype`, `check_b64 done: 0 failed` |
| `check_tiny_printed random K P EMAX 200000`, K = 3..8, three formats | Mac | 18 runs of `1600000 cases, 0 failed`; `28800000 cases, 0 differ from the prototype` |
| `bench_printed`, `run_codesize.sh ... -DUG_PRINTED` | Mac | `bench done`, `codesize done: status 0` |
| `kairn-gen test -k test_upward_generic` (Clang 18 and GCC 13, K = 2..5) | EPYC | `Ran 21 tests in 190.763s`, `OK (skipped=3)` (`printed_tests_linux.log`) |
| `kairn-gen test --full -k TemplateK7 -k TemplateK8` (Clang 18) | EPYC | `Ran 4 tests in 352.200s`, `OK` |
| `kairn-gen test --full -k test_upward_generic` (Clang 18 and GCC 13) | EPYC | 25 tests passed (the 12 of `test_upward_generic.py`, K = 2..7 with both compilers), then stopped while GCC compiled K = 8 |
| `check_b64_printed 500000` (Clang 18) | EPYC | `printed template: 84000000 cases, 0 differ from the prototype`, `check_b64 done: 0 failed` |
| `run_codesize.sh ... -DUG_PRINTED`, and the prototype's again (Clang 18, GCC 13) | EPYC | `codesize done: status 0` four times (`printed_codesize_linux_*.log`) |
| `bench_printed` (Clang 18, the machine shared) | EPYC | `bench done` |

The first version of the template (`for` loops with an unroll pragma) is kept only in its logs,
`bench_mac_first_version.log` and `codesize_mac_first_version.log`.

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
- In C++ the same holds: at K = 2 the template's sum is tighter than the shipped two-limb sum on
  27% of random binary64 cases (the generic sum keeps the error of e + t, carried to the last
  level, where `upward_add_2` rounds RU(e + t)) and never looser, while its products, square and
  negation are the shipped two-limb ones bit for bit.
- The loops the compiler is asked to unroll are not reliably unrolled: with `for` loops and an
  unroll pragma Apple clang kept loops, `memcpy` calls and spills in the products (1.8 times the
  shipped `mul` at K = 4). Expanding every loop at compile time removed them; a printer for any K
  must do the same.
- The description is not yet generic in K: to evaluate `upward_k.py` at K other than 4 the check
  had to rebind, in memory, three names fixed at four limbs: the constant `K`, the default of
  `out_names` (taken at import) and `_special_call`, which calls the four-limb description
  `upward_mul_special_4`.
- The products need far less precision than stated: nothing fails at precision 2 up to K = 8, and
  K = 3 passes even at precision 1, where the generic statement assumes 8 to 12 bits for K = 3..8
  and the four-limb theorem 4. The failures at precision 1 are all NaN bounds from an error term
  rounded up to Omega and then overflowing.
- At K = 4 the template's `mul` is 1.45 times the shipped kernel on the Mac but 0.98 to 1.06 on the
  EPYC with the same operations, so the form the printer gives the case table (selects of the
  operands, or a branch per case with a copy of the network) matters on one machine and not the
  other.
