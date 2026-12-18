(* Audit of the theorems that the generated audits do not list.

   proofs/gen/Audit.v lists the theorem of every real-model statement, and
   proofs/gen/IeeeAudit.v the theorem of the IEEE-model statement of every kernel of the
   extended domain (the kernels with an ieee_theorem line), then the theorem of every
   other generated IEEE-model statement that a description names, then the theorem of the
   two executions of every kernel of proofs/gen/IeeeWith.v (K_two_executions_spec). This
   file lists the rest:

   - theorems about generated statements that no kernel description names: the IEEE-model
     statements of the kernels of the finite domain of Milestone 1 and of the first
     building blocks of Milestone 2, printed in proofs/gen/IeeeStatements.v
     (K_ieee_bridge_spec: the bridge to the real model; K_ieee_spec: correctness;
     K_ieee_finite_spec and K_ieee_finite_result_spec: no overflow below a threshold).
     A description can name the first two (ieee_bridge_theorem, ieee_spec_theorem), and
     those of the steps of the folds do, with the theorems of the leading limbs
     (ieee_lead_theorem) and of the folds in the IEEE model (ieee_theorem):
     proofs/gen/IeeeAudit.v lists these, and this file no longer does. The descriptions
     of the kernels of Milestone 1 and of the first building blocks do not name theirs
     yet, and nothing names the theorem of a threshold;
   - theorems whose statements are written by hand because the generator does not print
     them: two_sum in the IEEE model (the exact condition under which its error term is
     finite is not a claim), the guard (an operation, not a kernel), the threshold of
     mul_pow2_2 for a scalar that is not a power of two, the threshold of add_2_2 at half
     the range (its claim has a quarter), and statements that say more
     about a kernel than its generated statement does (the parts of a split, the
     exactness of mul_pow2_2, further bounds on radd and rmul);
   - the theorems of summation, which are about no single kernel and have no generated
     statement: the tree theorem, the bounds of a sum and of a dot product in the two
     orders of a loop, and the kernels to which they apply;
   - the lemmas of the first building blocks of Milestone 2 that are not generated
     statements: what the directed sums and products return in more detail than their
     claims say, the error of a rounded product and the sign of the error term of
     two_prod, what mul_dir_1 returns beside its generated statements, the rectangle
     lemma of the product of intervals, the two executions of a product, and the lemmas
     of the two executions of the 68 kernels whose C++ computes an operation otherwise in
     constant evaluation (the thirty whose only fused operations are products, and 38
     without a product that compute a guard or times_inf: the operations of constant
     evaluation against those of run time, the listings of proofs/gen/IeeeWith.v against the
     generated kernels, and in lockstep), whose theorems proofs/gen/IeeeAudit.v checks
     against their generated statements; and, for two_prod and its entry form
     two_prod_entry, which are constexpr through their variant, that Dekker's product in
     constant evaluation and TwoProd at run time give the same values when the error term of
     the first is finite and the product is exact, with the statements written by hand
     (two_prod_two_executions_exact_spec, two_prod_entry_two_executions_exact_spec);
   - what is proved of the interval kernels of Milestone 2 and of the conversions of a
     ball beside their generated statements, which the generated audits list: for the
     conversions of a ball, the lemmas their theorems rest on; for the interval kernels
     with bounds
     of one limb, the statements written by hand that say more or say it in another form
     (the special cases of the constructor, the negation as an exact image, the product
     in the least and the greatest of four products of bounds) and the lemmas about the
     bounds of the exact range of an operation; for the bounds of two limbs in the real
     model (a sum, a difference and a product moved outward by a bound of their own
     error), the same bounds in the values of the kernel and with the constants of the
     closed form by name, and the lemmas they rest on; and for the sum of two intervals
     with bounds of two limbs in the IEEE model, its finite cores, when they are finite,
     and its statement with the constants of the closed form by name; for the exact
     interval kernels of stage B1 (the negation and the constructor of two limbs, the hulls
     and the intersections), the hull and the intersection of intervals of extended real
     numbers and the lemmas that carry them to limbs and to 2-limb values; for the
     difference of two intervals of two limbs, the sum with the negated operand; for the
     conversions between an interval and a ball of one limb, the midpoint of a bounded
     interval over the real numbers and on limbs, and the cases of a canonical interval; and
     for the product of two intervals of two limbs, the finite core of the directed product,
     the facts of each product of bounds, and the statements with the constants by name; for
     the predicates, comparisons and relations of intervals of stage B2, each relation on the
     bounds as extended real numbers and the facts about members it rests on; for those of
     balls of one limb, a ball as an interval of extended real numbers, the exact pairs of
     two_sum_ord and their comparisons, and each kernel as a boolean of the bounds; for the
     ball of one limb from an interval and the split of a ball, the rest of a halving and a
     point plus a ball; for the signs and the split of a ball of two limbs and its interval,
     the ball as an interval of extended real numbers and the interval as a sum; for the
     comparisons of balls of two limbs, the distance of the centers by add_ball_2_2 and the
     directed bounds the kernels compute from it; for the midpoint, the radius, the ball and
     the split of an interval of two limbs, the half of a 2-limb number, the midpoint and
     each side of the radius of a bounded interval, and the point of the split; for the
     point that a ball of two limbs contains, the radius of add_ball_2_2, a point against the
     whole line, and the lower bound of the distance;
   - the theorems about the folds that have no generated statement: that a fold of the
     model with overflow is the fold of the real model whenever its result is finite
     (theories/FoldTransfer.v), what holds of the bound kernels beyond their generated
     statements (theories/BoundKernels.v), that the exported bound covers the error
     of each fold in each order (theories/FoldGuarantee.v), and what
     theories/IeeeFolds.v proves of the generated models of the folds in the IEEE model
     beyond their generated statements: the two facts about one application of each
     step, a fold of such steps with its finish, and the state after every element in
     the sequential order;
   - the arithmetic of the steps of the maps (theories/MapSteps.v), beside their theorems,
     which proofs/gen/Audit.v lists: the error of a product followed by a sum, and its
     three instances, with the constants of the steps of axpy;
   - the lemmas of theories/Folds.v about a loop that writes an array, beside the
     theorems of the maps (theories/FoldMaps.v), which the descriptions of the maps
     name and proofs/gen/Audit.v lists;
   - the folds of maxima, beside the theorems of their generated statements, which the
     generated audits list: the lemma of theories/Folds.v they rest on, that a
     combination which is associative and commutative on the states of a loop makes the
     lane order return the state of the sequential order; in the real model
     (theories/FoldNorm.v), that the two orders return the same state, what that state
     is, and the facts about a normalized pair behind the bound of two limbs; in the
     IEEE model (theories/IeeeFoldNorm.v), that the two orders return the same result
     and the same flag on every input, the statements of the sequential order with the
     elements as finite normalized pairs, and when the flag is true, the first and the
     last also as the generated statements F_orders_ieee_spec and F_flag_ieee_spec, whose
     theorems the description of the fold names and proofs/gen/IeeeAudit.v lists;
   - the convolutions (theories/FoldConv.v), beside their theorems, which
     proofs/gen/Audit.v lists: what the terms of a coefficient are, which the generated
     statements name and do not describe, how many there are, and that one answer of
     the bound kernel of the dot product covers every coefficient; three of these also as
     the generated statements conv_terms_eq_spec, conv_terms_count_spec and
     conv_terms_length_spec, whose theorems the descriptions of the convolutions name
     (terms_theorem) and proofs/gen/Audit.v lists;
   - the accumulator, beside the theorems of the generated statements of its eight
     kernels, which the generated audits list: the lemmas of its radius
     (theories/AccKernels.v, IeeeAccKernels.v), and what a user of the accumulator relies
     on, whose statements are written by hand (theories/Accumulator.v in the real model,
     theories/IeeeAccumulator.v in the IEEE model): for any history of add, add_product
     and merge, the bound of the sum of magnitudes, the error of the running sum in the
     form of the statement of dot_k, and the error within the radius of error_bound();
   - the ball vectors bv_add_k, bv_sub_k and bv_scale_k in the IEEE model, beside the
     theorems of their generated statements, which proofs/gen/IeeeAudit.v lists: the lemmas
     of theories/IeeeBv.v those theorems put together, V1 to V4 of each ball vector in both
     orders, and that the lane order returns what the sequential order returns;
   - the negation and the constructor of a ball vector, beside the theorems of their
     generated statements, which the generated audits list (the leading limbs of the two
     steps of the extended domain, neg_2 and bv_center_2, among them: their descriptions name
     them with ieee_lead_theorem): the lemmas of theories/BvNegMake.v and IeeeBvNegMake.v the
     theorems rest on;
   - the scaling of a ball vector by a power of two, beside the theorems of its generated
     statements, which the generated audits list: the lemmas of theories/BvPow2.v and
     IeeeBvPow2.v the theorems rest on;
   - the product of two ball vectors, beside the theorems of the generated statements of its
     radius kernel and of the folds in the real model, which proofs/gen/Audit.v lists: the
     lemmas of theories/BvConv.v they rest on, and in the IEEE model the lemmas of
     theories/IeeeBvConv.v beside the theorem of the finish bv_conv_finish, which
     proofs/gen/IeeeAudit.v lists: V1 to V3 of both products, and, from
     theories/IeeeBvConvFinite.v and IeeeBvConvFinite2.v, V4 of bv_conv_1 and of bv_conv_2
     and the lemmas they rest on, beside the theorems of their generated statements
     bv_conv_k_ieee_spec, which proofs/gen/IeeeAudit.v lists;
   - the round-up interval (docs/developer/design/upward.md), beside the theorems of the
     generated statements of its 24 kernels, which proofs/gen/UpwardAudit.v lists: the facts
     of its vocabulary (theories/IeeeUpwardVocabulary.v), the two machine forms of its maximum
     and what every maximum with the property max_nl_ok computes (IeeeUpwardMax.v), the sum
     and the product rounded upward on all values (IeeeUpwardOps.v), what the seed and the
     maxima of its products compute (IeeeUpwardProduct.v), the exact ranges of its operations
     and the shapes of its arithmetic statements (IeeeUpwardRange.v), and the lemmas the
     theorems of its kernels rest on beside those (IeeeUpwardArith.v, IeeeUpwardExact.v,
     IeeeUpwardPredicates.v);
   - the round-up interval of two limbs (docs/developer/design/upward-multi.md), beside the
     theorems of the generated statements (proofs/gen/Upward2Statements.v) of its 21 kernels,
     which proofs/gen/Upward2Audit.v lists, in blocks: the operations its listings add, with the
     two machine forms of the minimum and what every minimum with the property min_nl_ok computes
     (IeeeUpwardMax.v), the difference and the fused operations rounded upward on all values,
     the constant Omega and the upward chain (IeeeUpwardOps2.v), and the comparisons and the
     tests of bits as instances of sign_ok and same_ok (IeeeUpwardBits.v); its proofs in the
     real model, the probes of experiments/upward2/proofs/ moved into the library with the
     interval kernels added (Upward2RealSum.v, Upward2RealDefs.v, Upward2RealOrder.v,
     Upward2RealPairMul.v, Upward2RealMulBranch.v, Upward2RealExcess.v,
     Upward2RealSumKernels.v, Upward2RealMulKernels.v); the bridge from the real model to
     the IEEE model for straight-line programs rounded upward, with its three demonstrations
     (IeeeBridgeUp.v); the glue of one generated kernel, upward_add_2, to the bridge and
     the real model (IeeeUpward2Glue.v); the lemmas the theorems of the sum family rest on
     (IeeeUpward2SumMag.v, IeeeUpward2SumLane.v, IeeeUpward2SumFacts.v, IeeeUpward2Sum.v);
     what the conversion from the default interval of two limbs computes and the lemmas of its
     claim (IeeeUpward2Exact.v); the lemmas the theorems of the products rest on: their slow
     path as the one-limb product on the heads (IeeeUpward2MulSpecial.v), one lane of the
     products (IeeeUpward2MulLane.v), the product (IeeeUpward2Mul.v), the product by a number
     (IeeeUpward2MulNumSpecial.v, IeeeUpward2MulNumLane.v, IeeeUpward2MulNum.v), the
     square (IeeeUpward2Sqr.v) and the product of the functions on arrays
     (IeeeUpward2MulSel2.v); the machine forms' proofs of the two properties that the
     statements of the square and of the product on arrays assume besides the others
     (max_nl_nan_ok, the maximum of two NaNs a NaN, in IeeeUpwardMax.v; same_refl_ok, same a a
     true for every a that is not a NaN, in IeeeUpwardBits.v; upward-multi.md, decisions 10 and
     11), which narrow the functions those two statements cover, not the code;
   - the round-up interval of k limbs, for every k (docs/developer/design/upward-k.md, "Every
     number of limbs"), beside the theorems of the generated statements
     (proofs/gen/UpwardKStatements.v) of its seven kernels, which proofs/gen/UpwardKAudit.v
     lists: the lemmas they rest on (IeeeUpwardKSumNet.v, IeeeUpwardKSum.v, UpwardKMulSums.v,
     IeeeUpwardKMulNet.v, IeeeUpwardKMulLane.v, IeeeUpwardKMul.v), the product lane
     product_lane_ok among them;
   - the sum and the difference of four limbs, add_4_4 and sub_4_4 (theories/IeeeAdd44.v),
     beside the theorems of their generated statements, which proofs/gen/Audit.v and
     IeeeAudit.v list: no overflow below a threshold (K_ieee_finite_spec), and the theorems
     of both kernels at binary64 and binary32 with the precision condition discharged.

   Same form as the generated audits: for every theorem, a silent definition that fails
   to compile unless the theorem has the stated type, then the axioms it depends on, for
   the audit script to compare with the allow-list. Nothing else is printed. *)
From Kairn.Gen Require Import Statements IeeeStatements.
From Kairn Require Import IeeeVocabulary IeeeEFT IeeeAdd22 IeeeMul22 IeeeMore IeeeSub IeeeFinite.
From Kairn Require Import IeeeAdd22Top.
From Kairn Require Import Split Directed MulPow2.
From Kairn Require Import Guard IeeeOps.
From Kairn Require Import Folds Summation SummationKernels.
From Kairn Require Import DirectedSum DirectedProd BallPow2 Rectangle IeeeProduct.
From Kairn Require Import IeeeDirected IeeeDirectedProd IeeeEntry.
From Kairn Require Import IeeeTwoExecutions.
From Kairn Require Import StepKernels FoldTransfer BoundKernels FoldGuarantee.
From Kairn Require Import MapSteps.
From Kairn Require Import IeeeFolds.
From Kairn Require Import FoldNorm IeeeFoldNorm FoldConv.

(* The IEEE model: error-free transformations (two_sum_ieee_spec is written by hand, in
   theories/IeeeEFT.v). *)
Definition fast_two_sum_ieee_audit : fast_two_sum_ieee_spec := fast_two_sum_ieee_correct.
Print Assumptions fast_two_sum_ieee_correct.

Definition two_prod_ieee_audit : two_prod_ieee_spec := two_prod_ieee_correct.
Print Assumptions two_prod_ieee_correct.

Definition two_sum_ieee_audit : two_sum_ieee_spec := two_sum_ieee_correct.
Print Assumptions two_sum_ieee_correct.

(* The IEEE model: add_2_2. *)
Definition add_2_2_ieee_bridge_audit : add_2_2_ieee_bridge_spec := add_2_2_ieee_bridge.
Print Assumptions add_2_2_ieee_bridge.

Definition add_2_2_ieee_audit : add_2_2_ieee_spec := add_2_2_ieee_correct.
Print Assumptions add_2_2_ieee_correct.

Definition add_2_2_ieee_finite_audit : add_2_2_ieee_finite_spec := add_2_2_ieee_finite.
Print Assumptions add_2_2_ieee_finite.

(* The IEEE model: add_2_2 with leading limbs below half the range, 2^(emax - 1) (statements
   written by hand, in theories/IeeeAdd22Top.v: the claim of the kernel has a quarter). *)
Definition add_2_2_ieee_finite_half_audit : add_2_2_ieee_finite_half_spec :=
  add_2_2_ieee_finite_half.
Print Assumptions add_2_2_ieee_finite_half.

Definition add_2_2_ieee_finite_half_values_audit : add_2_2_ieee_finite_half_values_spec :=
  add_2_2_ieee_finite_half_values.
Print Assumptions add_2_2_ieee_finite_half_values.

(* The lemmas they rest on: a tie rounds to the even neighbor; a number within less than half
   a gap of the largest number rounds to it; the numbers of the format below 2^(emax - 1), and
   the tail of a pair whose leading limb is one of them; the tail of a pair whose leading limb
   is the number just below a power of two, strictly below half the gap, with its two
   instances; rounding below the midpoint above half the largest number; and that every value
   of the real model is below 2^emax. Then add_2_2 with a second operand (0, 0), and with a
   leading limb that is not finite. *)
Print Assumptions rnd_tie.
Print Assumptions rnd_near_Omega.
Print Assumptions rnd_near_top.
Print Assumptions lt_H_le_half_Omega.
Print Assumptions below_half_Omega.
Print Assumptions tail_below_H.
Print Assumptions tail_pred_pow2_strict.
Print Assumptions tail_half_Omega_strict.
Print Assumptions tail_Omega_strict.
Print Assumptions rnd_below_half_mid.
Print Assumptions add_2_2_range_half.
Print Assumptions add_2_2_values_finite_half.
Print Assumptions add_2_2_zero_run.
Print Assumptions add_2_2_zero_right.
Print Assumptions add_2_2_lead_not_finite.

(* The IEEE model: mul_2_2. *)
Definition mul_2_2_ieee_bridge_audit : mul_2_2_ieee_bridge_spec := mul_2_2_ieee_bridge.
Print Assumptions mul_2_2_ieee_bridge.

Definition mul_2_2_ieee_audit : mul_2_2_ieee_spec := mul_2_2_ieee_correct.
Print Assumptions mul_2_2_ieee_correct.

Definition mul_2_2_ieee_finite_audit : mul_2_2_ieee_finite_spec := mul_2_2_ieee_finite.
Print Assumptions mul_2_2_ieee_finite.

(* The IEEE model: add_2_1, mul_2_1, add_fast_2_2 (bridge and correctness). *)
Definition add_2_1_ieee_bridge_audit : add_2_1_ieee_bridge_spec := add_2_1_ieee_bridge.
Print Assumptions add_2_1_ieee_bridge.

Definition add_2_1_ieee_audit : add_2_1_ieee_spec := add_2_1_ieee_correct.
Print Assumptions add_2_1_ieee_correct.

Definition mul_2_1_ieee_bridge_audit : mul_2_1_ieee_bridge_spec := mul_2_1_ieee_bridge.
Print Assumptions mul_2_1_ieee_bridge.

Definition mul_2_1_ieee_audit : mul_2_1_ieee_spec := mul_2_1_ieee_correct.
Print Assumptions mul_2_1_ieee_correct.

Definition add_fast_2_2_ieee_bridge_audit : add_fast_2_2_ieee_bridge_spec :=
  add_fast_2_2_ieee_bridge.
Print Assumptions add_fast_2_2_ieee_bridge.

Definition add_fast_2_2_ieee_audit : add_fast_2_2_ieee_spec := add_fast_2_2_ieee_correct.
Print Assumptions add_fast_2_2_ieee_correct.

(* split (real model): what the two parts are, beyond their sum. *)
Definition split_parts_audit : split_parts_spec := split_parts.
Print Assumptions split_parts.

Definition split_products_audit : split_products_spec := split_products.
Print Assumptions split_products.

(* mul_pow2_2 (real model): exactness when neither product is rounded in the subnormal
   range. *)
Definition mul_pow2_2_exact_audit : mul_pow2_2_exact_spec := mul_pow2_2_exact.
Print Assumptions mul_pow2_2_exact.

(* radd and rmul (real model): the result is a number of the format, strictly above the
   exact value, and the excess relative to the exact value. *)
Definition radd_facts_audit : radd_facts_spec := radd_facts.
Print Assumptions radd_facts.

Definition rmul_facts_audit : rmul_facts_spec := rmul_facts.
Print Assumptions rmul_facts.

(* Further bounds on radd and rmul, stated in theories/Directed.v. *)
Print Assumptions radd_excess_max.
Print Assumptions rmul_excess_max.
Print Assumptions radd_excess_sharp.
Print Assumptions rmul_excess_sharp.
Print Assumptions radd_excess_ulp_result.
Print Assumptions rmul_excess_ulp_result.

(* The guard: in the real model it returns a number of the format unchanged; in the IEEE
   model it keeps the value and the finiteness of its operand. *)
Definition guard_real_audit : guard_real_spec := guard_real.
Print Assumptions guard_real.

Definition guard_ieee_audit : guard_ieee_spec := guard_ieee.
Print Assumptions guard_ieee.

(* The IEEE model: sub_2_2, sub_2_1, sub_1_2, mul_pow2_2 (bridge and correctness). *)
Definition sub_2_2_ieee_bridge_audit : sub_2_2_ieee_bridge_spec := sub_2_2_ieee_bridge.
Print Assumptions sub_2_2_ieee_bridge.

Definition sub_2_2_ieee_audit : sub_2_2_ieee_spec := sub_2_2_ieee_correct.
Print Assumptions sub_2_2_ieee_correct.

Definition sub_2_1_ieee_bridge_audit : sub_2_1_ieee_bridge_spec := sub_2_1_ieee_bridge.
Print Assumptions sub_2_1_ieee_bridge.

Definition sub_2_1_ieee_audit : sub_2_1_ieee_spec := sub_2_1_ieee_correct.
Print Assumptions sub_2_1_ieee_correct.

Definition sub_1_2_ieee_bridge_audit : sub_1_2_ieee_bridge_spec := sub_1_2_ieee_bridge.
Print Assumptions sub_1_2_ieee_bridge.

Definition sub_1_2_ieee_audit : sub_1_2_ieee_spec := sub_1_2_ieee_correct.
Print Assumptions sub_1_2_ieee_correct.

Definition mul_pow2_2_ieee_bridge_audit : mul_pow2_2_ieee_bridge_spec := mul_pow2_2_ieee_bridge.
Print Assumptions mul_pow2_2_ieee_bridge.

Definition mul_pow2_2_ieee_audit : mul_pow2_2_ieee_spec := mul_pow2_2_ieee_correct.
Print Assumptions mul_pow2_2_ieee_correct.

(* The IEEE model: no overflow below a threshold, the other kernels
   (mul_pow2_2_ieee_finite_any_spec, for any finite scalar, is written by hand in
   theories/IeeeFinite.v). *)
Definition add_2_2_ieee_finite_result_audit : add_2_2_ieee_finite_result_spec :=
  add_2_2_ieee_finite_result.
Print Assumptions add_2_2_ieee_finite_result.

Definition add_fast_2_2_ieee_finite_audit : add_fast_2_2_ieee_finite_spec :=
  add_fast_2_2_ieee_finite.
Print Assumptions add_fast_2_2_ieee_finite.

Definition add_fast_2_2_ieee_finite_result_audit : add_fast_2_2_ieee_finite_result_spec :=
  add_fast_2_2_ieee_finite_result.
Print Assumptions add_fast_2_2_ieee_finite_result.

Definition sub_2_2_ieee_finite_audit : sub_2_2_ieee_finite_spec := sub_2_2_ieee_finite.
Print Assumptions sub_2_2_ieee_finite.

Definition sub_2_2_ieee_finite_result_audit : sub_2_2_ieee_finite_result_spec :=
  sub_2_2_ieee_finite_result.
Print Assumptions sub_2_2_ieee_finite_result.

Definition add_2_1_ieee_finite_audit : add_2_1_ieee_finite_spec := add_2_1_ieee_finite.
Print Assumptions add_2_1_ieee_finite.

Definition add_2_1_ieee_finite_result_audit : add_2_1_ieee_finite_result_spec :=
  add_2_1_ieee_finite_result.
Print Assumptions add_2_1_ieee_finite_result.

Definition sub_2_1_ieee_finite_audit : sub_2_1_ieee_finite_spec := sub_2_1_ieee_finite.
Print Assumptions sub_2_1_ieee_finite.

Definition sub_2_1_ieee_finite_result_audit : sub_2_1_ieee_finite_result_spec :=
  sub_2_1_ieee_finite_result.
Print Assumptions sub_2_1_ieee_finite_result.

Definition sub_1_2_ieee_finite_audit : sub_1_2_ieee_finite_spec := sub_1_2_ieee_finite.
Print Assumptions sub_1_2_ieee_finite.

Definition sub_1_2_ieee_finite_result_audit : sub_1_2_ieee_finite_result_spec :=
  sub_1_2_ieee_finite_result.
Print Assumptions sub_1_2_ieee_finite_result.

Definition mul_2_1_ieee_finite_audit : mul_2_1_ieee_finite_spec := mul_2_1_ieee_finite.
Print Assumptions mul_2_1_ieee_finite.

Definition mul_pow2_2_ieee_finite_audit : mul_pow2_2_ieee_finite_spec := mul_pow2_2_ieee_finite.
Print Assumptions mul_pow2_2_ieee_finite.

Definition mul_pow2_2_ieee_finite_any_audit : mul_pow2_2_ieee_finite_any_spec :=
  mul_pow2_2_ieee_finite_any.
Print Assumptions mul_pow2_2_ieee_finite_any.

(* Summation: the two orders of a loop over arrays as functions on lists, and a loop
   that writes an array: the list it writes, entry by entry, and its mask in the two
   orders (theories/Folds.v); then the tree theorem, its closed forms, and the bounds of
   the two orders (theories/Summation.v). Real arithmetic about an addition of which only
   an error bound is known; no kernel is named. *)
Print Assumptions lane_nth.
Print Assumptions fold_lanes_short.
Print Assumptions fold_seq_map.
Print Assumptions fold_lanes_map.
Print Assumptions Forall2_map_r.
Print Assumptions Forall2_map_r_inv.
Print Assumptions map_entries.
Print Assumptions Forall2_map_nth.
Print Assumptions fold_seq_and.
Print Assumptions fold_lanes_and.
Print Assumptions height_le_leaves.
Print Assumptions pow_minus_1_le_gamma.
Print Assumptions div_one_minus_le.
Print Assumptions tree_sum_general.
Print Assumptions tree_sum.
Print Assumptions tree_sum_tau.
Print Assumptions tree_sum_weighted.
Print Assumptions tree_sum_approx.
Print Assumptions tree_sum_approx_gamma.
Print Assumptions fold_seq_tree_zero.
Print Assumptions fold_lanes_tree_zero.
Print Assumptions fold_seq_tree.
Print Assumptions fold_lanes_tree.
Print Assumptions fold_seq_sum.
Print Assumptions fold_lanes_sum_height.
Print Assumptions fold_lanes_sum.
Print Assumptions fold_seq_sum_gamma.
Print Assumptions fold_lanes_sum_gamma.
Print Assumptions fold_seq_sum_approx.
Print Assumptions fold_lanes_sum_approx.
Print Assumptions fold_seq_weighted.
Print Assumptions fold_lanes_weighted.

(* The additions and the product of Kairn in the summation theorems, and the sums and
   dot products of one and two limbs in the two orders (theories/SummationKernels.v). *)
Print Assumptions add_1_1_adds.
Print Assumptions add_1_1_zero.
Print Assumptions add_2_2_adds.
Print Assumptions add_2_2_zero.
Print Assumptions add_2_2_zero_l.
Print Assumptions add_2_2_zero_r.
Print Assumptions add_fast_2_2_adds.
Print Assumptions add_fast_2_2_zero.
Print Assumptions add_fast_2_2_zero_l.
Print Assumptions add_fast_2_2_zero_r.
Print Assumptions mul_2_2_leaf.
Print Assumptions fused_add_tau.
Print Assumptions fused_add_weighted.
Print Assumptions sum_1_seq.
Print Assumptions sum_1_lanes.
Print Assumptions sum_2_seq.
Print Assumptions sum_2_lanes.
Print Assumptions sum_fast_2_seq.
Print Assumptions sum_fast_2_lanes.
Print Assumptions dot_2_seq.
Print Assumptions dot_2_lanes.
Print Assumptions dot_2_seq_gamma.
Print Assumptions dot_2_lanes_gamma.
Print Assumptions dot_1_seq.
Print Assumptions dot_1_lanes.
Print Assumptions dot_1_seq_gamma.
Print Assumptions dot_1_lanes_gamma.

(* Milestone 2, real model. The theorems of the generated statements of the building
   blocks are listed by proofs/gen/Audit.v; these are the lemmas beside them: what the
   last lines of a directed sum compute, and the error term of two_sum_ord
   (theories/DirectedSum.v). *)
Print Assumptions two_sum_ord_facts.
Print Assumptions two_sum_ord_error.
Print Assumptions down_of_normalized.
Print Assumptions up_of_normalized.

(* Rounding a product down and up (theories/DirectedProd.v): when the error of a rounded
   product is a number of the format, the sign of the error term of two_prod, what
   mul_down_1 and mul_up_1 return for every positive precision and every tie rule, and
   mul_dir_1 as the pair of the two, with which of the two values each output is (its
   generated statement is listed by proofs/gen/Audit.v). *)
Print Assumptions mult_error_multiple.
Print Assumptions mult_multiple_eta.
Print Assumptions mult_error_format.
Print Assumptions mult_error_format_pred.
Print Assumptions mult_error_format_pred_even.
Print Assumptions mult_error_format_ge.
Print Assumptions two_prod_error_sign.
Print Assumptions two_prod_error_pos.
Print Assumptions two_prod_error_neg.
Print Assumptions two_prod_error_exact.
Print Assumptions two_prod_error_exact_large.
Print Assumptions two_prod_error_exact_pred.
Print Assumptions two_prod_error_zero.
Print Assumptions two_prod_error_zero_iff.
Print Assumptions two_prod_sign.
Print Assumptions up_mul_down_1_0_eq.
Print Assumptions mul_down_1_facts.
Print Assumptions mul_up_1_facts.
Print Assumptions mul_down_1_cases.
Print Assumptions mul_up_1_cases.
Print Assumptions mul_dir_1_eq.
Print Assumptions mul_dir_1_cases.

(* The product of two intervals (theories/Rectangle.v): the rectangle lemma on extended
   real numbers, the minimum of four lower bounds and the maximum of four upper bounds,
   and the same on limbs for the selections of interval_mul_1. *)
Print Assumptions rectangle.
Print Assumptions rectangle_lower_bound.
Print Assumptions rectangle_upper_bound.
Print Assumptions member_nonempty.
Print Assumptions nonempty_member.
Print Assumptions select_lt_xmin.
Print Assumptions select_lt_xmax.
Print Assumptions interval_mul_lower.
Print Assumptions interval_mul_upper.

(* The two executions of a product in the IEEE model (theories/IeeeProduct.v): the plain
   product and the fused product with a zero addend. The last two by their qualified names:
   theories/IeeeTwoExecutions.v, imported after, has theorems of the same names. *)
Print Assumptions mult_prod_xval.
Print Assumptions mult_prod_nan.
Print Assumptions mult_prod_eq.
Print Assumptions mult_prod_zero.
Print Assumptions mult_prod_same.
Print Assumptions succ_mult_prod.
Print Assumptions IeeeProduct.rmul_two_executions.
Print Assumptions IeeeProduct.mul_1_1_two_executions.

(* The two executions of the kernels whose only fused operations are products
   (theories/IeeeTwoExecutions.v). Limbs of the same value: equal, two zeros or two NaN,
   and what they share. *)
Print Assumptions same_value_iff.
Print Assumptions same_finite.
Print Assumptions same_nan.
Print Assumptions same_val.

(* The value of the result of each operation, as a function of the values of its
   operands, on all operands. *)
Print Assumptions xval_add.
Print Assumptions xval_sub.
Print Assumptions xval_prod.
Print Assumptions xval_mult.
Print Assumptions xval_abs.
Print Assumptions xval_times_inf.

(* Each operation is compatible with "same value", with any NaN on either side. *)
Print Assumptions same_add.
Print Assumptions same_sub.
Print Assumptions same_prod.
Print Assumptions same_mult.
Print Assumptions same_mult_prod.
Print Assumptions same_prod_mult.
Print Assumptions same_abs.
Print Assumptions same_neg.
Print Assumptions same_succ.
Print Assumptions same_pred.
Print Assumptions same_times_inf.
Print Assumptions same_guard.
Print Assumptions same_guard_operand.
Print Assumptions same_lt.
Print Assumptions same_le.
Print Assumptions same_eq.
Print Assumptions same_select.
Print Assumptions same_cnan.
Print Assumptions mult_prod_products.

(* The operations of constant evaluation (proofs/gen/IeeeWith.v: prod_ce, guard_ce,
   times_inf_ce), each against its form of run time, on every operand. *)
Print Assumptions xval_times_inf_ce.
Print Assumptions same_times_inf_ce.
Print Assumptions same_guard_ce.
Print Assumptions same_prod_ce.
Print Assumptions prod_ce_products.
Print Assumptions guard_ce_unary.
Print Assumptions times_inf_ce_unary.

(* Each listing of proofs/gen/IeeeWith.v is the generated definition at the operations of
   run time: the fused product, and the guard and times_inf of IeeeOperations.v. *)
Print Assumptions mul_1_1_with_prod.
Print Assumptions axpy_entry_step_1_with_prod.
Print Assumptions axpy_step_1_with_prod.
Print Assumptions interval_mid_rad_1_with_prod.
Print Assumptions interval_to_ball_1_with_prod.
Print Assumptions ball_from_interval_1_with_prod.
Print Assumptions ball_from_interval_2_with_prod.
Print Assumptions ball_hull_1_with_prod.
Print Assumptions ball_intersection_1_with_prod.
Print Assumptions ball_mul_pow2_1_with_prod.
Print Assumptions ball_mul_pow2_1_full_with_prod.
Print Assumptions bound_dot_1_with_prod.
Print Assumptions bound_dot_2_with_prod.
Print Assumptions bound_sum_1_with_prod.
Print Assumptions bound_sum_2_with_prod.
Print Assumptions bv_mul_pow2_radius_with_prod.
Print Assumptions bv_mul_pow2_step_1_with_prod.
Print Assumptions interval_split_1_with_prod.
Print Assumptions mul_pow2_step_1_with_prod.
Print Assumptions rmul_with_prod.
Print Assumptions scale_step_1_with_prod.
Print Assumptions split_with_prod.
Print Assumptions two_prod_dekker_with_prod.
Print Assumptions mul_pow2_2_with_prod.
Print Assumptions ball_mul_pow2_2_with_prod.
Print Assumptions ball_mul_pow2_2_full_with_prod.
Print Assumptions bv_mul_pow2_step_2_with_prod.
Print Assumptions interval_split_2_with_prod.
Print Assumptions mul_pow2_2_full_with_prod.
Print Assumptions mul_pow2_step_2_with_prod.
Print Assumptions acc_add_1_with_prod.
Print Assumptions add_down_entry_with_prod.
Print Assumptions add_entry_step_1_with_prod.
Print Assumptions add_up_entry_with_prod.
Print Assumptions ball_contains_point_1_with_prod.
Print Assumptions ball_make_1_with_prod.
Print Assumptions bv_center_entry_1_with_prod.
Print Assumptions bv_make_radius_with_prod.
Print Assumptions fast_two_sum_entry_with_prod.
Print Assumptions interval_make_1_with_prod.
Print Assumptions make_2_with_prod.
Print Assumptions radd_entry_with_prod.
Print Assumptions sub_down_entry_with_prod.
Print Assumptions sub_entry_step_1_with_prod.
Print Assumptions sub_up_entry_with_prod.
Print Assumptions sum_abs_entry_step_1_with_prod.
Print Assumptions sum_entry_step_1_with_prod.
Print Assumptions two_sum_entry_with_prod.
Print Assumptions acc_add_2_with_prod.
Print Assumptions add_2_1_with_prod.
Print Assumptions add_2_1_full_with_prod.
Print Assumptions add_2_2_full_with_prod.
Print Assumptions add_entry_step_2_with_prod.
Print Assumptions add_fast_2_2_full_with_prod.
Print Assumptions ball_make_2_with_prod.
Print Assumptions ball_make_2_entry_with_prod.
Print Assumptions interval_make_2_entry_with_prod.
Print Assumptions make_2_limbs_with_prod.
Print Assumptions bv_center_entry_2_with_prod.
Print Assumptions sub_1_2_with_prod.
Print Assumptions sub_1_2_full_with_prod.
Print Assumptions sub_2_1_with_prod.
Print Assumptions sub_2_1_full_with_prod.
Print Assumptions sub_2_2_full_with_prod.
Print Assumptions sub_entry_step_2_with_prod.
Print Assumptions sum_abs_entry_step_2_with_prod.
Print Assumptions sum_entry_step_2_with_prod.
Print Assumptions sum_fast_entry_step_2_with_prod.

(* The kernels of IeeeModel.v without a product that the listings call: operands of the
   same value give outputs of the same value, and the same mask. *)
Print Assumptions fast_two_sum_same.
Print Assumptions add_1_1_same.
Print Assumptions two_sum_same.
Print Assumptions two_sum_ord_same.
Print Assumptions add_up_1_same.
Print Assumptions add_down_1_same.
Print Assumptions sub_up_1_same.
Print Assumptions sub_down_1_same.
Print Assumptions ball_to_interval_1_same.
Print Assumptions interval_hull_1_same.
Print Assumptions add_2_2_same.
Print Assumptions lt_2_2_same.
Print Assumptions le_2_2_same.
Print Assumptions abs_2_same.
Print Assumptions le_2_1_same.
Print Assumptions radd_same.
Print Assumptions sub_1_1_same.
Print Assumptions sub_2_2_same.
Print Assumptions add_fast_2_2_same.

(* Two products of the same value (and two guards, or two forms of times_inf, of the same
   value), on operands of the same value, give outputs of the same value and the same
   masks. *)
Print Assumptions split_same.
Print Assumptions two_prod_dekker_same.
Print Assumptions mul_pow2_2_same.
Print Assumptions mul_pow2_2_full_same.
Print Assumptions ball_mul_pow2_1_same.
Print Assumptions ball_mul_pow2_1_full_same.
Print Assumptions ball_mul_pow2_2_same.
Print Assumptions ball_mul_pow2_2_full_same.
Print Assumptions mul_1_1_same.
Print Assumptions axpy_entry_step_1_same.
Print Assumptions axpy_step_1_same.
Print Assumptions interval_mid_rad_1_same.
Print Assumptions interval_to_ball_1_same.
Print Assumptions ball_from_interval_1_same.
Print Assumptions ball_from_interval_2_same.
Print Assumptions ball_hull_1_same.
Print Assumptions ball_intersection_1_same.
Print Assumptions bound_dot_1_same.
Print Assumptions bound_dot_2_same.
Print Assumptions bound_sum_1_same.
Print Assumptions bound_sum_2_same.
Print Assumptions bv_mul_pow2_radius_same.
Print Assumptions bv_mul_pow2_step_1_same.
Print Assumptions interval_split_1_same.
Print Assumptions mul_pow2_step_1_same.
Print Assumptions rmul_same.
Print Assumptions scale_step_1_same.
Print Assumptions bv_mul_pow2_step_2_same.
Print Assumptions interval_split_2_same.
Print Assumptions mul_pow2_step_2_same.
Print Assumptions acc_add_1_same.
Print Assumptions add_down_entry_same.
Print Assumptions add_entry_step_1_same.
Print Assumptions add_up_entry_same.
Print Assumptions ball_contains_point_1_same.
Print Assumptions ball_make_1_same.
Print Assumptions bv_center_entry_1_same.
Print Assumptions bv_make_radius_same.
Print Assumptions fast_two_sum_entry_same.
Print Assumptions interval_make_1_same.
Print Assumptions make_2_same.
Print Assumptions radd_entry_same.
Print Assumptions sub_down_entry_same.
Print Assumptions sub_entry_step_1_same.
Print Assumptions sub_up_entry_same.
Print Assumptions sum_abs_entry_step_1_same.
Print Assumptions sum_entry_step_1_same.
Print Assumptions two_sum_entry_same.
Print Assumptions acc_add_2_same.
Print Assumptions add_2_1_same.
Print Assumptions add_2_1_full_same.
Print Assumptions add_2_2_full_same.
Print Assumptions add_entry_step_2_same.
Print Assumptions add_fast_2_2_full_same.
Print Assumptions ball_make_2_same.
Print Assumptions ball_make_2_entry_same.
Print Assumptions interval_make_2_entry_same.
Print Assumptions make_2_limbs_same.
Print Assumptions bv_center_entry_2_same.
Print Assumptions sub_1_2_same.
Print Assumptions sub_1_2_full_same.
Print Assumptions sub_2_1_same.
Print Assumptions sub_2_1_full_same.
Print Assumptions sub_2_2_full_same.
Print Assumptions sub_entry_step_2_same.
Print Assumptions sum_abs_entry_step_2_same.
Print Assumptions sum_entry_step_2_same.
Print Assumptions sum_fast_entry_step_2_same.

(* two_prod, constexpr through its variant: Dekker's product in constant evaluation against
   TwoProd at run time (theories/IeeeTwoExecutions.v). The same values when the error term of
   constant evaluation is finite and the product is exact; the statement is written by hand. *)
Print Assumptions prod_ce_finite_inv.
Print Assumptions prod_ce_val.
Print Assumptions splitter_val.
Print Assumptions dekker_ce_model.
Definition two_prod_two_executions_exact_audit : two_prod_two_executions_exact_spec :=
  two_prod_two_executions_exact.
Print Assumptions two_prod_two_executions_exact.
(* two_prod_entry, the entry form that kairn::two_prod calls, has the same variant: the same
   statement, with TwoProd at run time on the guarded operands. *)
Definition two_prod_entry_two_executions_exact_audit : two_prod_entry_two_executions_exact_spec :=
  two_prod_entry_two_executions_exact.
Print Assumptions two_prod_entry_two_executions_exact.

(* Scaling a ball by a power of two (theories/BallPow2.v): the radius and the two claims
   for a center whose scaled value is exact when its test says so. *)
Print Assumptions ball_pow2_radius.

(* Milestone 2, IEEE model: the statements of the finite domain that no kernel
   description names (two_sum_ord and fast_two_sum_entry on finite operands). *)
Definition two_sum_ord_ieee_audit : two_sum_ord_ieee_spec := two_sum_ord_ieee_correct.
Print Assumptions two_sum_ord_ieee_correct.

Definition fast_two_sum_entry_ieee_audit : fast_two_sum_entry_ieee_spec :=
  fast_two_sum_entry_ieee_correct.
Print Assumptions fast_two_sum_entry_ieee_correct.

(* The directed sums in the IEEE model (theories/IeeeDirected.v, theories/IeeeEntry.v):
   the lemmas beside the theorems that proofs/gen/IeeeAudit.v lists. The neighbors of the
   infinities, the directed roundings of the format with overflow on a real number,
   two_sum_ord and the directed sums on finite operands and with an operand that is not
   finite, and the guard on extended real numbers. *)
Print Assumptions pred_pinf.
Print Assumptions succ_ninf.
Print Assumptions pred_ninf.
Print Assumptions xrd_real.
Print Assumptions xru_real.
Print Assumptions two_sum_ord_ieee_finite.
Print Assumptions two_sum_ord_ieee_nonfinite.
Print Assumptions add_down_1_ieee_finite.
Print Assumptions add_up_1_ieee_finite.
Print Assumptions add_down_1_ieee_nonfinite.
Print Assumptions add_up_1_ieee_nonfinite.
Print Assumptions xval_guard.
Print Assumptions guard_nonneg.

(* The directed products in the IEEE model (theories/IeeeDirectedProd.v), likewise:
   mul_down_1 and mul_up_1 on finite operands and with an operand that is not finite, and
   mul_dir_1: the listing as the two directed products with the literal zero for a zero
   factor, the test of that factor, and the enclosure of a product of bounds. *)
Print Assumptions mul_down_1_ieee_finite.
Print Assumptions mul_up_1_ieee_finite.
Print Assumptions mul_down_1_ieee_nonfinite.
Print Assumptions mul_up_1_ieee_nonfinite.
Print Assumptions xval_prod_nonfinite.
Print Assumptions mul_dir_1_ieee_eq.
Print Assumptions zero_factor_test.
Print Assumptions mul_dir_1_ieee_encloses.

(* The interval kernels with bounds of one limb, in the IEEE model
   (theories/IeeeInterval1.v, with the vocabulary of theories/IeeeIntervalVocabulary.v):
   the theorems of their generated statements are listed by proofs/gen/IeeeAudit.v. Here,
   what is stated by hand beside them: the two special cases of the constructor, the
   negation in the form "the result is the exact image, bounded exactly when the operand
   is", and the product without its tightness; then the lemmas they rest on: a set of
   real numbers has one lower bound and one upper bound, the bounds of the set of the
   members of an interval, the bounds of the exact range of a negation, of a sum and of
   a difference, and the last five lines that the sum, the difference and the product
   share. *)
From Kairn Require Import IeeeIntervalVocabulary IeeeInterval1.
Print Assumptions interval_make_1_reversed.
Print Assumptions interval_make_1_equal_infinities.
Print Assumptions interval_neg_1_exact.
Print Assumptions interval_mul_1_enclosure.
Print Assumptions range_lower_unique.
Print Assumptions range_upper_unique.
Print Assumptions range_member_lower.
Print Assumptions range_member_upper.
Print Assumptions range_neg_lower.
Print Assumptions range_neg_upper.
Print Assumptions range_add_lower.
Print Assumptions range_add_upper.
Print Assumptions range_sub_lower.
Print Assumptions range_sub_upper.
Print Assumptions interval_tail.

(* The bounds of two limbs, in the real model (theories/Directed2.v): the theorems of
   their generated statements are listed by proofs/gen/Audit.v. Here, the lemmas they
   rest on and the statements written by hand beside them: add_ball_2_2 and mul_ball_2_2
   are the ball kernels with radii zero; one rounding to nearest from above, the radius
   from above and the closed form of the outward move; the rule of the zero sum; the form
   in which the listings compute the second limb of a lower bound; and the directed sums,
   differences and product, in the values of the kernel and with the constants of the
   closed form by name. *)
From Kairn Require Import Directed2.
Print Assumptions add_ball_2_2_eq.
Print Assumptions mul_ball_2_2_eq.
Print Assumptions rnd_upper.
Print Assumptions rnd_upper_normal.
Print Assumptions radius_upper.
Print Assumptions outward_closed.
Print Assumptions add_2_2_zero_sum.
Print Assumptions RD_as_opp_RU.
Print Assumptions sub_down_1_as_add_up_1.
Print Assumptions outward_down.
Print Assumptions outward_up.
Print Assumptions add_down_2_2_values.
Print Assumptions add_up_2_2_values.
Print Assumptions add_down_2_2_outward.
Print Assumptions add_up_2_2_outward.
Print Assumptions sub_down_2_2_values.
Print Assumptions sub_up_2_2_values.
Print Assumptions sub_down_2_2_outward.
Print Assumptions sub_up_2_2_outward.
Print Assumptions mul_dir_2_2_values.
Print Assumptions mul_dir_2_2_outward.

(* The tightness of the product of intervals of one limb (theories/IeeeInterval1.v): the
   two outputs of mul_dir_1 against the directed roundings of a product of bounds, the
   bounds of the exact range of a product, and the bounds of the result against them. *)
Print Assumptions mul_dir_1_lower.
Print Assumptions mul_dir_1_upper.
Print Assumptions range_mul_lower.
Print Assumptions range_mul_upper.
Print Assumptions interval_mul_1_tight.
Print Assumptions interval_mul_1_tight_range.

(* The sum of two intervals with bounds of two limbs, in the IEEE model
   (theories/IeeeInterval2.v): the theorem of its generated statement is listed by
   proofs/gen/IeeeAudit.v. Here, the lemmas it rests on: the finite cores add_ball_2_2,
   add_down_2_2 and add_up_2_2, whose finite result is that of the real model; the two
   constants of the radius from above, and the cores finite when the exact sum is within
   a quarter of the range; the last lines of the listing; the bounds of the exact range;
   and the statement itself in two forms written by hand: I1 to I3 alone, and I1 to I5
   with the constants of the closed form by name. *)
From Kairn Require Import IeeeInterval2.
Print Assumptions add_ball_2_2_ieee_core.
Print Assumptions add_down_2_2_ieee_core.
Print Assumptions add_up_2_2_ieee_core.
Print Assumptions E_add_2_le_eighth.
Print Assumptions H_add_le_tiny.
Print Assumptions add_ball_2_2_ieee_small.
Print Assumptions add_down_2_2_ieee_small.
Print Assumptions add_up_2_2_ieee_small.
Print Assumptions interval_tail_2.
Print Assumptions range_add_2_lower.
Print Assumptions range_add_2_upper.
Print Assumptions interval_add_2_enclosure.
Print Assumptions interval_add_2_all.

(* The conversions of a ball, in the IEEE model (theories/IeeeBallConvert.v): the bounds
   of a ball as numbers of T, the narrowing of a ball of two limbs and the ball made from
   an interval of two values of T. The theorems of the generated statements of the six
   kernels are listed by proofs/gen/IeeeAudit.v. Here, the lemmas they rest on: the
   bounds of a segment and of the whole line; the center of a ball of two limbs rounded
   down and up; two roundings, each within the gap of the format; the radius of the
   narrowed ball, finite within a quarter of the range; halving a number of the format,
   and doubling it back; and the finite ball made from a bounded interval. *)
From Kairn Require Import IeeeBallConvert.
Print Assumptions range_segment_lower.
Print Assumptions range_segment_upper.
Print Assumptions range_line_lower.
Print Assumptions range_line_upper.
Print Assumptions to_down_2_le.
Print Assumptions to_up_2_ge.
Print Assumptions two_gaps.
Print Assumptions radd_small.
Print Assumptions half_error.
Print Assumptions half_inexact_small.
Print Assumptions format_double.
Print Assumptions half_of_bound.
Print Assumptions ball_from_interval_2_eq.
Print Assumptions ball_from_interval_2_finite.

(* The exact interval kernels of stage B1, in the IEEE model (theories/IeeeIntervalExact.v):
   the negation and the constructor of an interval of two limbs, and the hulls and the
   intersections of intervals of one and of two limbs. The theorems of their generated
   statements are listed by proofs/gen/IeeeAudit.v. Here, the lemmas they rest on: the hull
   and the intersection of two intervals of extended real numbers; a canonical interval of
   two limbs and its emptiness, by what its bounds stand for; the selection of a 2-limb
   value by lt_2_2; the negated interval of two limbs; and the four kernels of the set
   operations for any limbs that stand for the minimum and the maximum of the bounds. *)
From Kairn Require Import IeeeIntervalExact.
Print Assumptions xhull.
Print Assumptions xinter.
Print Assumptions interval_2_iff.
Print Assumptions select_lt_2_xmin.
Print Assumptions select_lt_2_xmax.
Print Assumptions xval_2_neg.
Print Assumptions interval_neg_2_facts.
Print Assumptions interval_neg_2_all.
Print Assumptions interval_make_2_all.
Print Assumptions hull_1_of.
Print Assumptions intersection_1_of.
Print Assumptions hull_2_of.
Print Assumptions intersection_2_of.

(* The difference of two intervals with bounds of two limbs, in the IEEE model
   (theories/IeeeIntervalSub2.v): the theorem of its generated statement is listed by
   proofs/gen/IeeeAudit.v. Here, the lemmas it rests on: the directed differences are the
   directed sums on the negated operand, the listing is interval_add_2 on the negated
   operand, the exact range of the difference is that of the sum, and the statement with the
   constants of the closed form by name. *)
From Kairn Require Import IeeeIntervalSub2.
Print Assumptions sub_down_2_2_as_add.
Print Assumptions sub_up_2_2_as_add.
Print Assumptions sub_test.
Print Assumptions interval_sub_2_as_add.
Print Assumptions range_sub_2_as_add.
Print Assumptions interval_sub_2_all.

(* The conversions between an interval and a ball of one limb, the midpoint and the radius of
   an interval and its split, in the IEEE model (theories/IeeeIntervalConvert.v). The theorems
   of their generated statements are listed by proofs/gen/IeeeAudit.v. Here, the lemmas they
   rest on: the cases of a canonical interval of one limb; the bounds of the members of a
   ball; the halvings that are exact; the error of the rounded sum of the halves, and its
   distance to the bounds; the rounding up of the larger of two numbers; the two selects
   that move the midpoint into the interval; the midpoint and the radius of a bounded
   interval; and the four statements written with the names of this file. *)
From Kairn Require Import IeeeIntervalConvert.
Print Assumptions interval_1_cases.
Print Assumptions ball_1_bounds.
Print Assumptions half_exact_large.
Print Assumptions mid_error.
Print Assumptions mid_above.
Print Assumptions mid_below.
Print Assumptions RU_max.
Print Assumptions clamp_facts.
Print Assumptions prod_half.
Print Assumptions sub_up_value.
Print Assumptions mid_rad_bounded.
Print Assumptions interval_mid_rad_1_eq.
Print Assumptions ball_to_interval_1_all.
Print Assumptions interval_mid_rad_1_all.
Print Assumptions interval_to_ball_1_all.
Print Assumptions interval_split_1_all.

(* The product of two intervals with bounds of two limbs, in the IEEE model
   (theories/IeeeIntervalMul2.v): the theorems of the generated statements of mul_ext_2_2 and
   interval_mul_2 are listed by proofs/gen/IeeeAudit.v. Here, the lemmas they rest on: the
   bound of the least and of the greatest of four values; the constants of the closed form
   (E at most 1/8, A at most 1, B nonnegative); the finite core of mul_ball_2_2 and
   mul_dir_2_2, and the core finite within a quarter of the range; the sign of a normalized
   pair and the product with an infinite factor; the facts of a product of bounds; and the
   two statements with the constants by name. *)
From Kairn Require Import IeeeIntervalMul2.
Print Assumptions below_mono.
Print Assumptions min_tight.
Print Assumptions max_tight.
Print Assumptions xmin4_mono.
Print Assumptions xmax4_mono.
Print Assumptions xmul0_xmul.
Print Assumptions E_mul_2_le_eighth.
Print Assumptions mul_rel_bounds.
Print Assumptions mul_abs_ge_0.
Print Assumptions mul_ball_2_2_ieee_core.
Print Assumptions mul_dir_2_2_ieee_core.
Print Assumptions mul_dir_2_2_ieee_small.
Print Assumptions normalized_sign.
Print Assumptions xval_2_lead_class.
Print Assumptions xmul_2_lead.
Print Assumptions mul_ext_2_2_all.
Print Assumptions mul_ext_2_2_small.
Print Assumptions mul_ext_corner.
Print Assumptions interval_mul_2_of.
Print Assumptions interval_mul_2_all.

(* The predicates, the three-valued comparisons and the relations of IEEE 1788 of intervals of
   one and of two limbs, in the IEEE model (theories/IeeeIntervalPredicates.v): the theorems of
   their generated statements are listed by proofs/gen/IeeeAudit.v. Here, the lemmas they rest
   on: the order of the extended real numbers; the members of a nonempty interval below or
   above a number, and of two nonempty intervals in every choice; each relation on the bounds
   as extended real numbers; and the tests of the leading limb of a canonical 2-limb value. *)
From Kairn Require Import IeeeIntervalPredicates.
Print Assumptions xeq_eq.
Print Assumptions xeq_refl.
Print Assumptions xlt_le.
Print Assumptions xlt_le_trans.
Print Assumptions xle_lt_trans.
Print Assumptions xlt_false_le.
Print Assumptions xle_false_lt.
Print Assumptions xupper_lt.
Print Assumptions xupper_le.
Print Assumptions xlower_gt.
Print Assumptions xlower_ge.
Print Assumptions xlower_ge_x.
Print Assumptions xupper_le_x.
Print Assumptions xinterval_ne_l.
Print Assumptions xinterval_ne_r.
Print Assumptions xall_lt.
Print Assumptions xall_le.
Print Assumptions xall_ne_common.
Print Assumptions xall_ne.
Print Assumptions xempty.
Print Assumptions xentire.
Print Assumptions xsubset.
Print Assumptions xpositive.
Print Assumptions xnegative.
Print Assumptions xzero.
Print Assumptions xless.
Print Assumptions xless_equal.
Print Assumptions xequal.
Print Assumptions xrel_equal.
Print Assumptions xopen.
Print Assumptions xinterior.
Print Assumptions xdisjoint.
Print Assumptions xcontains.
Print Assumptions lead_tests.
Print Assumptions interval_1_parts.
Print Assumptions interval_2_parts.

(* The predicates and the three-valued comparisons of balls of one limb, in the IEEE model
   (theories/IeeeBallPredicates.v): the theorems of their generated statements are listed by
   proofs/gen/IeeeAudit.v. Here, the lemmas they rest on: the statement of a three-valued
   comparison from its cases; a canonical ball as an interval of extended real numbers; the
   sum of two numbers by two_sum_ord as an exact pair or its overflow, and the comparisons of
   such pairs; the pairs led by a NaN or +infinity; the relations on the bounds of a ball that
   is not finite; and each kernel as a boolean of the bounds of the balls. *)
From Kairn Require Import IeeeBallPredicates.
Print Assumptions trit_from.
Print Assumptions xlohi_fin.
Print Assumptions xlohi_whole.
Print Assumptions xlohi_nan.
Print Assumptions ball_1_states.
Print Assumptions xball_1.
Print Assumptions ball_pair_1.
Print Assumptions two_sum_ord_fst.
Print Assumptions tso_pair_of.
Print Assumptions overflow_order.
Print Assumptions overflow_big.
Print Assumptions tso_pair_small.
Print Assumptions xval_2_lead_fin.
Print Assumptions lt_2_2_xval.
Print Assumptions le_2_2_xval.
Print Assumptions le_2_1_xval.
Print Assumptions pair_cmp.
Print Assumptions pair_cmp_r.
Print Assumptions pair_top.
Print Assumptions rnd_abs.
Print Assumptions abs_pair.
Print Assumptions pair_le_2_1.
Print Assumptions xadd_nan_r.
Print Assumptions xadd_inf_l.
Print Assumptions xval_nonfin.
Print Assumptions abs_nonfin.
Print Assumptions nonfin_lt_2_2.
Print Assumptions nonfin_le_2_2.
Print Assumptions nonfin_le_2_1.
Print Assumptions tso_zero.
Print Assumptions ball_1_fin_r.
Print Assumptions xlohi_cases.
Print Assumptions radius_cases.
Print Assumptions radii_special.
Print Assumptions special_rels.
Print Assumptions ball_positive_1_bool.
Print Assumptions ball_negative_1_bool.
Print Assumptions ball_zero_1_bool.
Print Assumptions ball_contains_point_1_bool.
Print Assumptions ball_contains_ball_1_bool.
Print Assumptions special_nonfin.
Print Assumptions radii_cases.
Print Assumptions ball_less_1_bools.
Print Assumptions ball_less_equal_1_bools.
Print Assumptions ball_equal_1_bools.

(* The ball of one limb made from an interval of two numbers and the split of a ball of one
   limb, in the IEEE model (theories/IeeeBallSets.v): the theorems of their generated
   statements are listed by proofs/gen/IeeeAudit.v. Here, the lemmas they rest on: the rest of
   a halving is a number of the format, a point plus a ball contains the shifted ball, and the
   two statements in the names of this file. *)
From Kairn Require Import IeeeBallSets.
Print Assumptions half_rest_format.
Print Assumptions point_plus.
Print Assumptions ball_from_interval_1_all.
Print Assumptions ball_split_1_all.

(* The signs and the split of a ball of two limbs, and the interval of a ball of two limbs, in
   the IEEE model (theories/IeeeBallPredicates2.v, theories/IeeeBallConvert2.v): the theorems of
   their generated statements are listed by proofs/gen/IeeeAudit.v. Here, the lemmas they rest
   on: a canonical ball of two limbs as an interval of extended real numbers, each sign as a
   boolean of its bounds, a point plus a ball of two limbs, the split in the names of the file,
   and ball_to_interval_2 as interval_add_2 of [c, c] and [-r, r]. *)
From Kairn Require Import IeeeBallPredicates2 IeeeBallConvert2.
Print Assumptions ball_2_canonical.
Print Assumptions ball_2_states.
Print Assumptions xlohi_2_fin.
Print Assumptions xlohi_2_whole.
Print Assumptions xlohi_2_nan.
Print Assumptions xball_2.
Print Assumptions ball_positive_2_bool.
Print Assumptions ball_negative_2_bool.
Print Assumptions ball_zero_2_bool.
Print Assumptions point_plus_2.
Print Assumptions ball_split_2_all.
Print Assumptions ball_to_interval_2_as_add.

(* The comparisons of balls of two limbs, in the IEEE model (theories/IeeeBallCompare2.v): the
   theorems of their generated statements are listed by proofs/gen/IeeeAudit.v. Here, the
   lemmas they rest on: the distance of two centers by add_ball_2_2 and its bound; the directed
   operations on finite values; the bounds of the distance that the comparisons compute; the
   sum of the radii; each kernel's answers as facts about the real values; and the relations on
   the bounds of balls that are not finite. *)
From Kairn Require Import IeeeBallCompare2.
Print Assumptions dist_2.
Print Assumptions add_up_1_ge.
Print Assumptions to_down_2_below.
Print Assumptions to_up_2_above.
Print Assumptions nonneg_lt_fin.
Print Assumptions nonneg_le_fin.
Print Assumptions radius_2_nonneg.
Print Assumptions ball_2_fin_r.
Print Assumptions bounds_dl_ml.
Print Assumptions radii_sum_2.
Print Assumptions ball_less_2_facts.
Print Assumptions ball_less_equal_2_facts.
Print Assumptions xlohi_2_cases.
Print Assumptions special_rels_2.
Print Assumptions special_nonfin_2.
Print Assumptions abs_upper_2_any.
Print Assumptions abs_upper_2_ge.
Print Assumptions ball_contains_ball_2_facts.
Print Assumptions ball_equal_2_facts.

(* The midpoint and a radius of an interval of two limbs, its ball and its split, in the IEEE
   model (theories/IeeeIntervalConvert2.v): the theorems of their generated statements are
   listed by proofs/gen/IeeeAudit.v. Here, what they rest on and what says more: the constants;
   the cases of a canonical interval of two limbs and the tests of the listings; the half of a
   2-limb number, over the real numbers and on limbs; the two selects that move a value into
   an interval, and the midpoint of a bounded interval; the distance by add_ball_2_2 with its
   relative bound, a side of the radius, when it is finite, and the radius; each listing with
   its cores named; the statement of the midpoint and the radius with the midpoint of a
   bounded interval as a normalized pair, in the form the proof of the ball uses (the generated
   statement says that the midpoint is canonical); the statement of the ball; and the point of
   the split, on extended real numbers and on limbs. *)
From Kairn Require Import IeeeIntervalConvert2.
Print Assumptions rel2_le.
Print Assumptions two_eta_le.
Print Assumptions interval_2_cases.
Print Assumptions tests_2.
Print Assumptions halve_real.
Print Assumptions halve_facts.
Print Assumptions clamp2_facts.
Print Assumptions mid_core2_bounded.
Print Assumptions dist_2_rel.
Print Assumptions to_up_2_nonneg.
Print Assumptions radd_not_lt_pinf.
Print Assumptions side_facts.
Print Assumptions side_small.
Print Assumptions rad_core2_facts.
Print Assumptions rad_core2_small.
Print Assumptions interval_mid_rad_2_eq.
Print Assumptions interval_mid_rad_2_all.
Print Assumptions interval_to_ball_2_all.
Print Assumptions xsplit_point.
Print Assumptions split_point.
Print Assumptions interval_split_2_eq.
Print Assumptions interval_split_2_all.

(* Whether a ball of two limbs contains a point, in the IEEE model
   (theories/IeeeBallContains2.v): the theorem of its generated statement is listed by
   proofs/gen/IeeeAudit.v. Here, the lemmas it rests on: the error bound of add_ball_2_2 is
   finite when the sum is; a finite point against a center (+-0, +-0), and a point that is not
   finite; a NaN through abs_upper_2 and radd, and their results when no operand is a NaN; the
   rounding down of the magnitude of a finite pair; the lower bound of the distance that the
   listing computes; and the answers of the kernel as facts about the real values, by the
   state of the ball. *)
From Kairn Require Import IeeeBallContains2.
Print Assumptions add_ball_radius_fin.
Print Assumptions point_zero_center.
Print Assumptions point_not_finite.
Print Assumptions abs_upper_2_nan.
Print Assumptions abs_upper_2_not_nan.
Print Assumptions radd_nan_l.
Print Assumptions radd_not_nan.
Print Assumptions xru_fin_not_ninf.
Print Assumptions to_down_2_abs_fin.
Print Assumptions lower_bound_2.
Print Assumptions ball_contains_point_2_facts.
Print Assumptions trit_certain.

(* The hull and the intersection of two balls, with a center of one limb and of two, in the
   IEEE model (theories/IeeeBallHull.v): the theorems of their generated statements are listed
   by proofs/gen/IeeeAudit.v. Here, the lemmas they rest on: the tests of the radii of a
   canonical ball, the whole line is not empty, the empty ball of two NaN constants, the ball
   of a canonical interval contains its members, an empty interval of two limbs has none; and
   the four statements in the names of this file. *)
From Kairn Require Import IeeeBallHull.
Print Assumptions radius_tests_1.
Print Assumptions radius_tests_2.
Print Assumptions whole_not_empty_1.
Print Assumptions whole_not_empty_2.
Print Assumptions empty_ball_cnan_1.
Print Assumptions to_ball_1_members.
Print Assumptions empty_2_no_member.
Print Assumptions to_ball_2_members.
Print Assumptions ball_hull_1_all.
Print Assumptions ball_intersection_1_all.
Print Assumptions ball_hull_2_all.
Print Assumptions ball_intersection_2_all.

(* A fold in two models (theories/FoldTransfer.v): lists only, no real number. *)
Print Assumptions fold_seq_transfer.
Print Assumptions fold_seq_transfer_prefix.
Print Assumptions fold_lanes_transfer.

(* The bound kernels (theories/BoundKernels.v): everything that holds of each, 0 <= g
   included, which the generated statements do not have. *)
Print Assumptions bound_sum_1_facts.
Print Assumptions bound_sum_2_facts.
Print Assumptions bound_dot_1_facts.
Print Assumptions bound_dot_2_facts.

(* The exported bound covers the error of the fold (theories/FoldGuarantee.v), for each
   fold of proofs/gen/FoldModel.v and each order. *)
Print Assumptions gamma_le_real.
Print Assumptions sum_1_seq_bound.
Print Assumptions sum_1_lanes_bound.
Print Assumptions sum_1_entry_seq_bound.
Print Assumptions sum_1_entry_lanes_bound.
Print Assumptions sum_abs_1_entry_seq_bound.
Print Assumptions sum_abs_1_entry_lanes_bound.
Print Assumptions sum_2_seq_bound.
Print Assumptions sum_2_lanes_bound.
Print Assumptions sum_2_entry_seq_bound.
Print Assumptions sum_2_entry_lanes_bound.
Print Assumptions sum_abs_2_entry_seq_bound.
Print Assumptions sum_abs_2_entry_lanes_bound.
Print Assumptions sum_fast_2_seq_bound.
Print Assumptions sum_fast_2_lanes_bound.
Print Assumptions sum_fast_2_entry_seq_bound.
Print Assumptions sum_fast_2_entry_lanes_bound.
Print Assumptions dot_1_seq_bound.
Print Assumptions dot_1_lanes_bound.
Print Assumptions dot_1_entry_seq_bound.
Print Assumptions dot_1_entry_lanes_bound.
Print Assumptions dot_2_seq_bound.
Print Assumptions dot_2_lanes_bound.
Print Assumptions dot_2_entry_seq_bound.
Print Assumptions dot_2_entry_lanes_bound.

(* What theories/IeeeFolds.v proves beyond the generated statements of the folds in the IEEE
   model, written by hand about the same generated models. (The theorems of the generated
   statements themselves, F_seq_ieee_correct and F_lanes_ieee_correct, K_ieee_lead, and
   K_ieee_bridge and K_ieee_correct of the steps, are named by the descriptions and
   listed by proofs/gen/IeeeAudit.v.) The steps: a leading limb that is not finite stays
   not finite, and from finite operands a finite leading limb gives the values of the
   real model. *)
Print Assumptions add_1_1_dead.
Print Assumptions add_1_1_live.
Print Assumptions sum_entry_step_1_dead.
Print Assumptions sum_entry_step_1_live.
Print Assumptions sum_abs_entry_step_1_dead.
Print Assumptions sum_abs_entry_step_1_live.
Print Assumptions dot_step_1_dead.
Print Assumptions dot_step_1_live.
Print Assumptions dot_entry_step_1_dead.
Print Assumptions dot_entry_step_1_live.
Print Assumptions add22i_lead.
Print Assumptions add22i_live.
Print Assumptions addfast22i_lead.
Print Assumptions addfast22i_live.
Print Assumptions mul22i_lead.
Print Assumptions mul22i_live.
Print Assumptions sum_2_entry_step_ieee_live.
Print Assumptions sum_fast_2_entry_step_ieee_live.
Print Assumptions abs2i_lead.
Print Assumptions abs2i_live.
Print Assumptions sum_abs_2_entry_step_ieee_dead.
Print Assumptions sum_abs_2_entry_step_ieee_live.
Print Assumptions dot_2_step_ieee_dead.
Print Assumptions dot_2_step_ieee_live.
Print Assumptions dot_2_entry_step_ieee_dead.
Print Assumptions dot_2_entry_step_ieee_live.

(* A fold of such steps with its finish, for one and two limbs and both orders. *)
Print Assumptions seq_1.
Print Assumptions lanes_1.
Print Assumptions seq_2.
Print Assumptions lanes_2.

(* Each fold in the sequential order, with what its generated statement does not say: the
   state after every element was finite (and a normalized pair, for two limbs). *)
Print Assumptions sum_1_seq_ieee_facts.
Print Assumptions sum_1_entry_seq_ieee_facts.
Print Assumptions sum_abs_1_entry_seq_ieee_facts.
Print Assumptions dot_1_seq_ieee_facts.
Print Assumptions dot_1_entry_seq_ieee_facts.
Print Assumptions sum_2_seq_ieee_facts.
Print Assumptions sum_2_entry_seq_ieee_facts.
Print Assumptions sum_abs_2_entry_seq_ieee_facts.
Print Assumptions sum_fast_2_seq_ieee_facts.
Print Assumptions sum_fast_2_entry_seq_ieee_facts.
Print Assumptions dot_2_seq_ieee_facts.
Print Assumptions dot_2_entry_seq_ieee_facts.

(* The steps of the maps (theories/MapSteps.v): the theorems of their generated statements
   are listed by proofs/gen/Audit.v; these are the lemmas beside them. A product within
   em |X| + tm of X, then a sum of relative error ea, is within
   (ea (1 + em) + em) (|X| + |Y|) + (1 + ea) tm of X + Y; the three instances have the
   constants that the steps of axpy claim; and the relative error of add_2_2 is at most
   3/32 from precision 3. *)
Print Assumptions axpy_compose.
Print Assumptions rel_add_2_2_le.
Print Assumptions axpy_step_1_arith.
Print Assumptions axpy_step_2_arith.
Print Assumptions axpy_step_2_1_arith.

(* A combination that is associative and commutative on the states of a loop
   (theories/Folds.v): lists only. The sequential order is the combination of the images
   of the elements, and the lane order returns its state, for every number of lanes; the
   second theorem is the case of a step that is the combination after a function of the
   element. *)
Print Assumptions fold_seq_combined.
Print Assumptions fold_lanes_aci_step.
Print Assumptions fold_lanes_aci.

(* The folds of maxima in the real model (theories/FoldNorm.v): the theorems of their
   generated statements are listed by proofs/gen/Audit.v; these are beside them. The two
   orders return the same state; the final state is the largest magnitude (of the leading
   limbs, for two limbs) with a true mask; a normalized pair is below the successor of
   the magnitude of its leading limb, and a number of the format above the pair is above
   that limb; and the bound of two limbs on the two largest magnitudes, the first
   inequality strictly. *)
Print Assumptions norm_upper_1_lanes_seq.
Print Assumptions norm_upper_2_lanes_seq.
Print Assumptions norm_upper_1_seq_value.
Print Assumptions norm_upper_2_seq_value.
Print Assumptions normalized_2_abs_lt_succ.
Print Assumptions normalized_2_lead_le.
Print Assumptions norm_upper_2_bound.
Print Assumptions norm_upper_2_strict.

(* The folds of maxima in the IEEE model (theories/IeeeFoldNorm.v): the theorems of the
   generated statements of the finishes and of the folds are listed by
   proofs/gen/IeeeAudit.v; these are beside them. The lane order returns the state, the
   result and the flag of the sequential order on every list, NaN and infinities
   included; the sequential order with what its generated statement does not say (for two
   limbs, the elements are finite normalized pairs); and the flag is true exactly when
   every element is finite (one limb), or every leading limb is finite and the step up
   from the final state is (two limbs). *)
Print Assumptions norm_upper_1_lanes_seq_state.
Print Assumptions norm_upper_2_lanes_seq_state.
Print Assumptions norm_upper_1_lanes_seq_ieee.
Print Assumptions norm_upper_2_lanes_seq_ieee.
Print Assumptions norm_upper_1_seq_ieee_facts.
Print Assumptions norm_upper_2_seq_ieee_facts.
Print Assumptions norm_upper_1_seq_ieee_flag.
Print Assumptions norm_upper_2_seq_ieee_flag.

(* The last two of these facts are also the generated statements F_orders_ieee_spec and
   F_flag_ieee_spec of proofs/gen/IeeeFoldStatements.v, whose theorems (those of
   IeeeFoldNorm.v with the variables of its section bound) the descriptions name with the
   ieee_theorem of the fold: proofs/gen/IeeeAudit.v lists them. *)

(* The convolutions (theories/FoldConv.v): the theorems of their generated statements are
   listed by proofs/gen/Audit.v; these are beside them. The terms of coefficient j, the
   list conv_terms xs ys j of proofs/gen/FoldModel.v: they satisfy the requirements of
   the coefficients of the two polynomials; there are at most min (n_x, n_y) of them, at
   least one, and min (j + 1, n_x) - (j - (n_y - 1)) with at least one y; term k is
   (x_i, y_(j-i)) with i = j - (n_y - 1) + k, and the list is exactly those pairs in
   increasing i. A statement in the form of a convolution's, read index by index. And the
   exported bound of the dot product, for a count of at least min (n_x, n_y), on every
   coefficient. *)
Print Assumptions conv_terms_Forall.
Print Assumptions conv_terms_length_eq.
Print Assumptions conv_terms_length.
Print Assumptions conv_terms_count.
Print Assumptions conv_terms_nonempty.
Print Assumptions conv_terms_nth.
Print Assumptions conv_terms_eq.

(* Three of them are also the generated statements of proofs/gen/FoldStatements.v,
   conv_terms_eq_spec, conv_terms_count_spec and conv_terms_length_spec, whose theorems the
   convolutions name (terms_theorem): proofs/gen/Audit.v lists them. *)
Print Assumptions Forall2_seq_nth.
Print Assumptions conv_1_bound.
Print Assumptions conv_2_bound.
Print Assumptions conv_2_entry_bound.

(* The accumulator (theories/AccKernels.v, IeeeAccKernels.v, Accumulator.v,
   IeeeAccumulator.v). The theorems of the generated statements of its eight kernels are
   listed by proofs/gen/Audit.v and IeeeAudit.v; these are beside them. The lemmas of the
   radius: one rounding to nearest in the normal range loses at most a factor 1 + u, the
   last three lines of the listing, everything acc_radius_1 gives in the real model (its
   bound on r holds whatever the mask), and in the IEEE model a finite constant has its
   value, a finite r is the real model's, a finite r was computed from finite g and t, and a
   true mask means a finite sum of magnitudes. Then what a user of the accumulator relies
   on, for any history of add, add_product and merge (a tree): the sum of magnitudes bounds
   the true one (acc_k_mags, acc_2_terms_mags), the running sum is the value of a tree of
   the summation theorem (tree1_facts, tree2_facts) and within the statement of dot_k for n
   terms (acc_k_error), and within g sum |terms| + t <= r when both masks are true
   (acc_k_chain, acc_k_bound); and the same in the IEEE model, where a finite final
   state is the real model's (run1i_real, run2i_real), a finite t of bound_dot_k too
   (bound_dot_k_real), and acc_k_ieee_bound is acc_k_bound on the values. *)
From Kairn Require Import AccKernels IeeeAccKernels Accumulator IeeeAccumulator.
Print Assumptions rnd_lower_normal.
Print Assumptions acc_tail.
Print Assumptions acc_radius_1_facts.
Print Assumptions const_of_val.
Print Assumptions acc_radius_1_real.
Print Assumptions acc_pow_le_poly.
Print Assumptions acc_1_mags.
Print Assumptions leads_1.
Print Assumptions tree1_facts.
Print Assumptions acc_1_error.
Print Assumptions acc_1_chain.
Print Assumptions acc_1_bound.
Print Assumptions acc_2_mags.
Print Assumptions acc_2_terms_leads.
Print Assumptions acc_2_terms_mags.
Print Assumptions tree2_facts.
Print Assumptions acc_2_error.
Print Assumptions acc_2_chain.
Print Assumptions acc_2_bound.
Print Assumptions run1i_real.
Print Assumptions bound_dot_1_real.
Print Assumptions acc_radius_1_inputs.
Print Assumptions acc_radius_1_ok_finite.
Print Assumptions acc_1_ieee_bound.
Print Assumptions run2i_real.
Print Assumptions bound_dot_2_real.
Print Assumptions acc_2_ieee_bound.

(* The ball vectors in the IEEE model (theories/IeeeBv.v): the theorems of their generated
   statements are listed by proofs/gen/IeeeAudit.v; these are the lemmas they put together:
   for each, the lane order returns what the sequential order returns, and V1 to V4 in both
   orders. *)
From Kairn Require Import IeeeBv.
Print Assumptions bv_add_1_lanes_seq_ieee.
Print Assumptions bv_add_1_seq_ieee_v1.
Print Assumptions bv_add_1_seq_ieee_v2.
Print Assumptions bv_add_1_seq_ieee_v3.
Print Assumptions bv_add_1_seq_ieee_v4.
Print Assumptions bv_add_1_lanes_ieee_v1.
Print Assumptions bv_add_1_lanes_ieee_v2.
Print Assumptions bv_add_1_lanes_ieee_v3.
Print Assumptions bv_add_1_lanes_ieee_v4.
Print Assumptions bv_sub_1_lanes_seq_ieee.
Print Assumptions bv_sub_1_seq_ieee_v1.
Print Assumptions bv_sub_1_seq_ieee_v2.
Print Assumptions bv_sub_1_seq_ieee_v3.
Print Assumptions bv_sub_1_seq_ieee_v4.
Print Assumptions bv_sub_1_lanes_ieee_v1.
Print Assumptions bv_sub_1_lanes_ieee_v2.
Print Assumptions bv_sub_1_lanes_ieee_v3.
Print Assumptions bv_sub_1_lanes_ieee_v4.
Print Assumptions bv_scale_1_lanes_seq_ieee.
Print Assumptions bv_scale_1_seq_ieee_v1.
Print Assumptions bv_scale_1_seq_ieee_v2.
Print Assumptions bv_scale_1_seq_ieee_v3.
Print Assumptions bv_scale_1_seq_ieee_v4.
Print Assumptions bv_scale_1_lanes_ieee_v1.
Print Assumptions bv_scale_1_lanes_ieee_v2.
Print Assumptions bv_scale_1_lanes_ieee_v3.
Print Assumptions bv_scale_1_lanes_ieee_v4.
Print Assumptions bv_add_2_lanes_seq_ieee.
Print Assumptions bv_add_2_seq_ieee_v1.
Print Assumptions bv_add_2_seq_ieee_v2.
Print Assumptions bv_add_2_seq_ieee_v3.
Print Assumptions bv_add_2_seq_ieee_v4.
Print Assumptions bv_add_2_lanes_ieee_v1.
Print Assumptions bv_add_2_lanes_ieee_v2.
Print Assumptions bv_add_2_lanes_ieee_v3.
Print Assumptions bv_add_2_lanes_ieee_v4.
Print Assumptions bv_sub_2_lanes_seq_ieee.
Print Assumptions bv_sub_2_seq_ieee_v1.
Print Assumptions bv_sub_2_seq_ieee_v2.
Print Assumptions bv_sub_2_seq_ieee_v3.
Print Assumptions bv_sub_2_seq_ieee_v4.
Print Assumptions bv_sub_2_lanes_ieee_v1.
Print Assumptions bv_sub_2_lanes_ieee_v2.
Print Assumptions bv_sub_2_lanes_ieee_v3.
Print Assumptions bv_sub_2_lanes_ieee_v4.
Print Assumptions bv_scale_2_lanes_seq_ieee.
Print Assumptions bv_scale_2_seq_ieee_v1.
Print Assumptions bv_scale_2_seq_ieee_v2.
Print Assumptions bv_scale_2_seq_ieee_v3.
Print Assumptions bv_scale_2_seq_ieee_v4.
Print Assumptions bv_scale_2_lanes_ieee_v1.
Print Assumptions bv_scale_2_lanes_ieee_v2.
Print Assumptions bv_scale_2_lanes_ieee_v3.
Print Assumptions bv_scale_2_lanes_ieee_v4.

(* The negation and the constructor of a ball vector (theories/BvNegMake.v,
   IeeeBvNegMake.v): the theorems of their generated statements are listed by the generated
   audits (the leading limbs of neg_2 and bv_center_2, the steps of bv_neg_2 and bv_make_2,
   among them: their descriptions name them with ieee_lead_theorem); these are beside them. In
   the real model, that the radius kernel of the constructor returns the radius given and that
   the ball of a negated center is exactly the image of the operand's ball; in the IEEE
   model, the radius kernel of the constructor, the result of each fold in closed form (a
   finite ball vector, or the whole space), and that the lane order returns what the
   sequential order returns. *)
From Kairn Require Import BvNegMake IeeeBvNegMake.
Print Assumptions bv_make_radius_value.
Print Assumptions neg_ball_image.
Print Assumptions make_radius_ieee.
Print Assumptions bv_neg_1_result.
Print Assumptions bv_neg_2_result.
Print Assumptions bv_make_1_result.
Print Assumptions bv_make_2_result.
Print Assumptions bv_neg_1_lanes_seq_ieee.
Print Assumptions bv_neg_2_lanes_seq_ieee.
Print Assumptions bv_make_1_lanes_seq_ieee.
Print Assumptions bv_make_2_lanes_seq_ieee.

(* The scaling of a ball vector by a power of two (theories/BvPow2.v, IeeeBvPow2.v): the
   theorems of the generated statements are listed by the generated audits; these are
   beside them. In the real model, the condition of exactness on a product, that the mask
   of a step is true exactly when its products are zero or above the smallest normal number
   (and that the rounding is then exact), that the radius kernel does not depend on m and
   what it gives at c = 2^n, that c times a ball is the ball of c times its center, and the
   containment of a scaled member; in the IEEE model, a list lemma on forallb, that a step
   on finite operands with a finite center is the real model's (masks included) and its
   leading limb, the radius kernel, the result of each fold in closed form and its flag
   under the conditions of V4, and that the lane order returns what the sequential order
   returns. *)
From Kairn Require Import BvPow2 IeeeBvPow2.
Print Assumptions BvPow2.cond_mul.
Print Assumptions BvPow2.step_mask_1.
Print Assumptions BvPow2.step_mask_2.
Print Assumptions BvPow2.radius_any_m.
Print Assumptions BvPow2.radius_facts.
Print Assumptions BvPow2.pow2_ball_image.
Print Assumptions BvPow2.pow2_member.
Print Assumptions IeeeBvPow2.forallb_map_ext.
Print Assumptions IeeeBvPow2.step_1_values.
Print Assumptions IeeeBvPow2.step_2_values.
Print Assumptions IeeeBvPow2.step_1_lead.
Print Assumptions IeeeBvPow2.step_2_lead.
Print Assumptions IeeeBvPow2.real_radius_eq.
Print Assumptions IeeeBvPow2.radius_ieee.
Print Assumptions IeeeBvPow2.bv_mul_pow2_1_result.
Print Assumptions IeeeBvPow2.bv_mul_pow2_1_finite.
Print Assumptions IeeeBvPow2.record_2_seq.
Print Assumptions IeeeBvPow2.bv_mul_pow2_2_result.
Print Assumptions IeeeBvPow2.bv_mul_pow2_2_finite.
Print Assumptions IeeeBvPow2.bv_mul_pow2_1_lanes_seq_ieee.
Print Assumptions IeeeBvPow2.bv_mul_pow2_2_lanes_seq_ieee.

(* The product of two ball vectors (theories/BvConv.v, IeeeBvConv.v): the theorems of the
   generated statements of conv_radius and of bv_conv_k in the real model are listed by
   proofs/gen/Audit.v; these are beside them. In the real model, the claim of conv_radius
   with its hypotheses written out, one rounding in the normal range, the requirement
   at_most(g, 1) that a true mask of bound_dot_k gives, the facts of the count rounded up,
   lists related entry by entry, the terms of a coefficient of members, the product and the
   sum of products of members against those of the centers, and the bound of a coefficient
   of members. In the IEEE model (the theorem of the generated statement of bv_conv_finish is
   listed by proofs/gen/IeeeAudit.v), what bv_conv_finish returns, in the form of its
   statement; and, for the IEEE-model statements of the folds, that the radius kernel on
   nonnegative operands is nonnegative, +infinity or a NaN, and when finite the real
   model's, the same of the count and of the bound, lists related entry by entry, and V1 to V3
   of bv_conv_1 and bv_conv_2 (bv_conv_k_ieee_v1, _v2, _v3), each a clause of the generated
   statement bv_conv_k_ieee_spec, with what they rest on (bv_conv_k_parts). The theorems of the
   generated statements bv_conv_k_ieee_spec are listed by proofs/gen/IeeeAudit.v. *)
From Kairn Require Import BvConv IeeeBvConv.
Print Assumptions BvConv.rnd_lower_normal_conv.
Print Assumptions BvConv.conv_radius_facts.
Print Assumptions BvConv.bound_dot_1_at_most.
Print Assumptions BvConv.bound_dot_2_at_most.
Print Assumptions BvConv.count_facts.
Print Assumptions BvConv.Forall2_firstn_l.
Print Assumptions BvConv.Forall2_skipn_l.
Print Assumptions BvConv.Forall2_rev_l.
Print Assumptions BvConv.Forall2_combine_l.
Print Assumptions BvConv.conv_terms_Forall2.
Print Assumptions BvConv.Forall2_Forall_r.
Print Assumptions BvConv.member_product.
Print Assumptions BvConv.sum_members.
Print Assumptions BvConv.sumR_le_count.
Print Assumptions BvConv.coef_bound.
Print Assumptions IeeeBvConv.bv_conv_finish_facts.
Print Assumptions IeeeBvConv.up_const_cases.
Print Assumptions IeeeBvConv.conv_radius_ieee.
Print Assumptions IeeeBvConv.count_ieee.
Print Assumptions IeeeBvConv.up_nonneg.
Print Assumptions IeeeBvConv.bound_dot_1_nonneg.
Print Assumptions IeeeBvConv.bound_dot_2_nonneg.
Print Assumptions IeeeBvConv.combine_map_map.
Print Assumptions IeeeBvConv.conv_terms_map.
Print Assumptions IeeeBvConv.Forall2_flip_map_with.
Print Assumptions IeeeBvConv.Forall2_join.
Print Assumptions IeeeBvConv.Forall2_all_map.
Print Assumptions IeeeBvConv.Forall2_map_l_intro.
Print Assumptions IeeeBvConv.canonical_1_finite.
Print Assumptions IeeeBvConv.Forall2_Forall_l.
Print Assumptions IeeeBvConv.conv_1_length.
Print Assumptions IeeeBvConv.bv_conv_1_parts.
Print Assumptions IeeeBvConv.bv_conv_1_ieee_v1.
Print Assumptions IeeeBvConv.bv_conv_1_ieee_v2.
Print Assumptions IeeeBvConv.bv_conv_1_ieee_v3.
Print Assumptions IeeeBvConv.canonical_2_finite.
Print Assumptions IeeeBvConv.conv_2_length.
Print Assumptions IeeeBvConv.record_2_lead.
Print Assumptions IeeeBvConv.bv_conv_2_parts.
Print Assumptions IeeeBvConv.bv_conv_2_ieee_v1.
Print Assumptions IeeeBvConv.bv_conv_2_ieee_v2.
Print Assumptions IeeeBvConv.bv_conv_2_ieee_v3.

(* V4 of bv_conv_1 in the IEEE model, and the lemmas it rests on (theories/IeeeBvConvFinite.v),
   beside the theorem of its generated statement, bv_conv_1_ieee_correct, which the description
   names and proofs/gen/IeeeAudit.v lists. *)
From Kairn Require Import IeeeBvConvFinite.
Print Assumptions IeeeBvConvFinite.bv_conv_1_ieee_v4.
Print Assumptions IeeeBvConvFinite.maxl_attained.
Print Assumptions IeeeBvConvFinite.emax_gt.
Print Assumptions IeeeBvConvFinite.uu_bounds.
Print Assumptions IeeeBvConvFinite.ee_bounds.
Print Assumptions IeeeBvConvFinite.Q_ge_8.
Print Assumptions IeeeBvConvFinite.top_Q.
Print Assumptions IeeeBvConvFinite.inv_2u_le.
Print Assumptions IeeeBvConvFinite.ee_2u.
Print Assumptions IeeeBvConvFinite.inrange_of.
Print Assumptions IeeeBvConvFinite.rnd_up.
Print Assumptions IeeeBvConvFinite.rnd_nonneg.
Print Assumptions IeeeBvConvFinite.RU_up.
Print Assumptions IeeeBvConvFinite.RU_nonneg.
Print Assumptions IeeeBvConvFinite.rnd_bound.
Print Assumptions IeeeBvConvFinite.pow_1u.
Print Assumptions IeeeBvConvFinite.RU_bound.
Print Assumptions IeeeBvConvFinite.mul_le.
Print Assumptions IeeeBvConvFinite.range_le.
Print Assumptions IeeeBvConvFinite.fma_ok.
Print Assumptions IeeeBvConvFinite.prod_ok.
Print Assumptions IeeeBvConvFinite.add_ok.
Print Assumptions IeeeBvConvFinite.const_ok.
Print Assumptions IeeeBvConvFinite.count_exact.
Print Assumptions IeeeBvConvFinite.E1_bounds.
Print Assumptions IeeeBvConvFinite.bound_dot_1_given.
Print Assumptions IeeeBvConvFinite.dot_1_forward.
Print Assumptions IeeeBvConvFinite.sumabs_scaled.
Print Assumptions IeeeBvConvFinite.coef_prefix.
Print Assumptions IeeeBvConvFinite.conv_1_mask_true.
Print Assumptions IeeeBvConvFinite.conv_radius_given.
Print Assumptions IeeeBvConvFinite.maxl_values.
Print Assumptions IeeeBvConvFinite.P_bound.
Print Assumptions IeeeBvConvFinite.bv_conv_1_finite_parts.

(* V4 of bv_conv_2 in the IEEE model under its restated condition on the count, and the lemmas it
   rests on (theories/IeeeBvConvFinite2.v), beside the theorem of its generated statement,
   bv_conv_2_ieee_correct, which the description names and proofs/gen/IeeeAudit.v lists:
   add_2_2 finite when both leading limbs are at most 5/4 2^(emax - 2), the count, the bound,
   the dot product of two limbs of every coefficient and the radius bounded below the largest
   number. *)
From Kairn Require Import IeeeBvConvFinite2.
Print Assumptions IeeeBvConvFinite2.add_2_2_range_wide.
Print Assumptions IeeeBvConvFinite2.add_2_2_values_finite_wide.
Print Assumptions IeeeBvConvFinite2.sumabs_scaled_2.
Print Assumptions IeeeBvConvFinite2.P_bound_K.
Print Assumptions IeeeBvConvFinite2.ee_2u_eq.
Print Assumptions IeeeBvConvFinite2.ee_split.
Print Assumptions IeeeBvConvFinite2.four_u2.
Print Assumptions IeeeBvConvFinite2.count_parts.
Print Assumptions IeeeBvConvFinite2.count_bounded.
Print Assumptions IeeeBvConvFinite2.bound_dot_2_given.
Print Assumptions IeeeBvConvFinite2.dot_step_2_forward.
Print Assumptions IeeeBvConvFinite2.dot_2_forward.
Print Assumptions IeeeBvConvFinite2.coef_prefix_2.
Print Assumptions IeeeBvConvFinite2.conv_2_mask_true.
Print Assumptions IeeeBvConvFinite2.conv_radius_given_2.
Print Assumptions IeeeBvConvFinite2.P_bound_2.
Print Assumptions IeeeBvConvFinite2.bv_conv_2_finite_parts.
Print Assumptions IeeeBvConvFinite2.bv_conv_2_ieee_v4.

(* The round-up interval, beside the theorems of the generated statements of its 24 kernels,
   which proofs/gen/UpwardAudit.v lists. Its vocabulary (theories/IeeeUpwardVocabulary.v): the
   extended real number of a limb, canonical states and their lanes, members, the default
   interval with the same members, and the members of a number of the program. *)
From Kairn Require Import IeeeUpwardVocabulary.
Print Assumptions IeeeUpwardVocabulary.upward_xmember_xnonempty.
Print Assumptions IeeeUpwardVocabulary.upward_xnonempty_xmember.
Print Assumptions IeeeUpwardVocabulary.upward_xle_opp_l.
Print Assumptions IeeeUpwardVocabulary.upward_xval_nan.
Print Assumptions IeeeUpwardVocabulary.upward_xval_inf.
Print Assumptions IeeeUpwardVocabulary.upward_xval_finite.
Print Assumptions IeeeUpwardVocabulary.upward_xval_real.
Print Assumptions IeeeUpwardVocabulary.upward_xval_cases.
Print Assumptions IeeeUpwardVocabulary.upward_nonempty_lanes.
Print Assumptions IeeeUpwardVocabulary.upward_nonempty_lane_values.
Print Assumptions IeeeUpwardVocabulary.upward_1_not_ninf.
Print Assumptions IeeeUpwardVocabulary.upward_1_nan.
Print Assumptions IeeeUpwardVocabulary.upward_1_nan_iff.
Print Assumptions IeeeUpwardVocabulary.upward_1_not_nan.
Print Assumptions IeeeUpwardVocabulary.upward_empty_not_nonempty.
Print Assumptions IeeeUpwardVocabulary.upward_nonempty_not_empty.
Print Assumptions IeeeUpwardVocabulary.upward_bounded_nonempty.
Print Assumptions IeeeUpwardVocabulary.in_upward_1_iff.
Print Assumptions IeeeUpwardVocabulary.upward_empty_no_member.
Print Assumptions IeeeUpwardVocabulary.in_upward_nonempty.
Print Assumptions IeeeUpwardVocabulary.upward_nonempty_member.
Print Assumptions IeeeUpwardVocabulary.upward_whole.
Print Assumptions IeeeUpwardVocabulary.upward_interval_same.
Print Assumptions IeeeUpwardVocabulary.interval_1_empty_iff.
Print Assumptions IeeeUpwardVocabulary.interval_nonempty_bounds.
Print Assumptions IeeeUpwardVocabulary.in_number_1_finite.
Print Assumptions IeeeUpwardVocabulary.in_number_1_not_finite.
Print Assumptions IeeeUpwardVocabulary.in_number_1_member.
Print Assumptions IeeeUpwardVocabulary.in_number_1_xmember.

(* Its maximum (theories/IeeeUpwardMax.v): the order of the extended real numbers by cases,
   the two machine forms (max_sel_ok, MAXPD; max_num_ok, FMAXNM) with the property max_nl_ok,
   and what every maximum with the property computes. *)
From Kairn Require Import IeeeUpwardMax.
Print Assumptions IeeeUpwardMax.upward_xle_refl.
Print Assumptions IeeeUpwardMax.upward_xlt_xle.
Print Assumptions IeeeUpwardMax.upward_xlt_false_xle.
Print Assumptions IeeeUpwardMax.upward_xle_xlt_false.
Print Assumptions IeeeUpwardMax.upward_xle_xlt_eq.
Print Assumptions IeeeUpwardMax.upward_nan_dec.
Print Assumptions IeeeUpwardMax.upward_not_nan_xval.
Print Assumptions IeeeUpwardMax.upward_not_nan_false.
Print Assumptions IeeeUpwardMax.max_sel_props.
Print Assumptions IeeeUpwardMax.max_sel_ok.
Print Assumptions IeeeUpwardMax.upward_zero_dec.
Print Assumptions IeeeUpwardMax.max_num_max_sel.
Print Assumptions IeeeUpwardMax.max_num_zeros.
Print Assumptions IeeeUpwardMax.max_num_ok.
Print Assumptions IeeeUpwardMax.max_nl_nan.
Print Assumptions IeeeUpwardMax.max_nl_not_nan.
Print Assumptions IeeeUpwardMax.max_nl_xval.
Print Assumptions IeeeUpwardMax.max_nl_xkeep.

(* The sum and the product rounded upward on all values (theories/IeeeUpwardOps.v): the value
   of the result, from Flocq's Bplus_correct and Bmult_correct with mode_UP and their overflow;
   when it is a NaN and when -infinity; the lanes of canonical states; the lower bound of a lane
   n; and the other operations of the listings on canonical states. *)
From Kairn Require Import IeeeUpwardOps.
Print Assumptions IeeeUpwardOps.xadd_opp.
Print Assumptions IeeeUpwardOps.xmul_opp_l.
Print Assumptions IeeeUpwardOps.xmul_opp_r.
Print Assumptions IeeeUpwardOps.xmul0_opp_l.
Print Assumptions IeeeUpwardOps.xmul0_opp_r.
Print Assumptions IeeeUpwardOps.xadd_nan_iff.
Print Assumptions IeeeUpwardOps.xmul_nan_iff.
Print Assumptions IeeeUpwardOps.xadd_ninf.
Print Assumptions IeeeUpwardOps.RU_opp.
Print Assumptions IeeeUpwardOps.xrd_opp.
Print Assumptions IeeeUpwardOps.xru_opp.
Print Assumptions IeeeUpwardOps.upward_lane_lower.
Print Assumptions IeeeUpwardOps.xru_nan.
Print Assumptions IeeeUpwardOps.xru_ninf.
Print Assumptions IeeeUpwardOps.xru_nonreal.
Print Assumptions IeeeUpwardOps.overflow_mantissa.
Print Assumptions IeeeUpwardOps.overflow_up_neg.
Print Assumptions IeeeUpwardOps.ru_overflow_nonzero.
Print Assumptions IeeeUpwardOps.ru_result_xval.
Print Assumptions IeeeUpwardOps.Rlt_bool_mult.
Print Assumptions IeeeUpwardOps.sign_of_value.
Print Assumptions IeeeUpwardOps.add_ru_finite.
Print Assumptions IeeeUpwardOps.add_ru_nonfinite.
Print Assumptions IeeeUpwardOps.add_ru_xval.
Print Assumptions IeeeUpwardOps.mul_ru_finite.
Print Assumptions IeeeUpwardOps.xval_finite_nonzero.
Print Assumptions IeeeUpwardOps.xval_zero.
Print Assumptions IeeeUpwardOps.xval_nan_constr.
Print Assumptions IeeeUpwardOps.mul_ru_nonfinite.
Print Assumptions IeeeUpwardOps.xmul_nonfinite.
Print Assumptions IeeeUpwardOps.mul_ru_xval.
Print Assumptions IeeeUpwardOps.xval_zero_iff.
Print Assumptions IeeeUpwardOps.xval_infinite_iff.
Print Assumptions IeeeUpwardOps.add_ru_nan_cases.
Print Assumptions IeeeUpwardOps.mul_ru_nan_cases.
Print Assumptions IeeeUpwardOps.add_ru_nan_l.
Print Assumptions IeeeUpwardOps.add_ru_nan_r.
Print Assumptions IeeeUpwardOps.mul_ru_nan_l.
Print Assumptions IeeeUpwardOps.mul_ru_nan_r.
Print Assumptions IeeeUpwardOps.add_ru_ninf.
Print Assumptions IeeeUpwardOps.mul_ru_ninf.
Print Assumptions IeeeUpwardOps.add_ru_not_ninf.
Print Assumptions IeeeUpwardOps.mul_ru_finite_not_ninf.
Print Assumptions IeeeUpwardOps.upward_nonempty_lane.
Print Assumptions IeeeUpwardOps.upward_lane_xval.
Print Assumptions IeeeUpwardOps.add_ru_lane.
Print Assumptions IeeeUpwardOps.upward_add_lanes.
Print Assumptions IeeeUpwardOps.add_ru_lower.
Print Assumptions IeeeUpwardOps.mul_ru_lower.
Print Assumptions IeeeUpwardOps.cnan_nan.
Print Assumptions IeeeUpwardOps.unord_nan_l.
Print Assumptions IeeeUpwardOps.unord_nan_r.
Print Assumptions IeeeUpwardOps.unord_not_nan.
Print Assumptions IeeeUpwardOps.unord_state.
Print Assumptions IeeeUpwardOps.unord_states.
Print Assumptions IeeeUpwardOps.xval_abs.
Print Assumptions IeeeUpwardOps.whole_mul_test.

(* Its products (theories/IeeeUpwardProduct.v): the greatest of the roundings as the rounding of
   the greatest, what the seed and the maxima compute, the case analysis of the candidates
   dropped as NaN, and the two lanes of upward_mul_1 and of upward_mul_num_1. *)
From Kairn Require Import IeeeUpwardProduct.
Print Assumptions IeeeUpwardProduct.xisnan_true.
Print Assumptions IeeeUpwardProduct.xkeep_nan.
Print Assumptions IeeeUpwardProduct.xkeep_num.
Print Assumptions IeeeUpwardProduct.xseed_num.
Print Assumptions IeeeUpwardProduct.xmax_not_nan.
Print Assumptions IeeeUpwardProduct.xmin_not_nan.
Print Assumptions IeeeUpwardProduct.xopp_not_nan.
Print Assumptions IeeeUpwardProduct.xmul0_not_nan.
Print Assumptions IeeeUpwardProduct.xmul_cases0.
Print Assumptions IeeeUpwardProduct.xgreatest4_xmax.
Print Assumptions IeeeUpwardProduct.xgreatest4_opp_xmin.
Print Assumptions IeeeUpwardProduct.xgreatest2_xmax.
Print Assumptions IeeeUpwardProduct.xru_not_nan.
Print Assumptions IeeeUpwardProduct.xru_xmax.
Print Assumptions IeeeUpwardProduct.max_nl_xru.
Print Assumptions IeeeUpwardProduct.unord_self.
Print Assumptions IeeeUpwardProduct.seed_xval.
Print Assumptions IeeeUpwardProduct.step_xval.
Print Assumptions IeeeUpwardProduct.fold4_floats.
Print Assumptions IeeeUpwardProduct.fold2_floats.
Print Assumptions IeeeUpwardProduct.xseed_step.
Print Assumptions IeeeUpwardProduct.xkeep_step.
Print Assumptions IeeeUpwardProduct.fold4_value.
Print Assumptions IeeeUpwardProduct.fold2_value.
Print Assumptions IeeeUpwardProduct.xlane_not_nan.
Print Assumptions IeeeUpwardProduct.upward_nonempty_xlane.
Print Assumptions IeeeUpwardProduct.fold_ok_mul_u.
Print Assumptions IeeeUpwardProduct.fold_ok_mul_n.
Print Assumptions IeeeUpwardProduct.fold_ok_mul_num_u.
Print Assumptions IeeeUpwardProduct.fold_ok_mul_num_n.
Print Assumptions IeeeUpwardProduct.xmul0_opp_opp.
Print Assumptions IeeeUpwardProduct.lanes_not_nan.
Print Assumptions IeeeUpwardProduct.corners_not_nan.
Print Assumptions IeeeUpwardProduct.upward_mul_lane_u.
Print Assumptions IeeeUpwardProduct.upward_mul_lane_n.
Print Assumptions IeeeUpwardProduct.number_value.
Print Assumptions IeeeUpwardProduct.upward_mul_num_lane_u.
Print Assumptions IeeeUpwardProduct.upward_mul_num_lane_n.

(* The exact ranges of its operations on states, and the shapes of the statements of its
   arithmetic kernels (theories/IeeeUpwardRange.v). *)
From Kairn Require Import IeeeUpwardRange.
Print Assumptions IeeeUpwardRange.range_2_ext.
Print Assumptions IeeeUpwardRange.xmin_idem.
Print Assumptions IeeeUpwardRange.xmax_idem.
Print Assumptions IeeeUpwardRange.upward_range_add.
Print Assumptions IeeeUpwardRange.upward_range_sub.
Print Assumptions IeeeUpwardRange.upward_range_neg.
Print Assumptions IeeeUpwardRange.upward_range_mul.
Print Assumptions IeeeUpwardRange.number_nonempty.
Print Assumptions IeeeUpwardRange.number_range_ext.
Print Assumptions IeeeUpwardRange.upward_range_add_num.
Print Assumptions IeeeUpwardRange.upward_range_mul_num.
Print Assumptions IeeeUpwardRange.upward_range_add_whole.
Print Assumptions IeeeUpwardRange.upward_nonzero_member.
Print Assumptions IeeeUpwardRange.upward_range_mul_whole.
Print Assumptions IeeeUpwardRange.upward_bounded_values.
Print Assumptions IeeeUpwardRange.xmin_real.
Print Assumptions IeeeUpwardRange.xmax_real.
Print Assumptions IeeeUpwardRange.upward_range_add_real.
Print Assumptions IeeeUpwardRange.upward_range_sub_real.
Print Assumptions IeeeUpwardRange.upward_range_mul_real.
Print Assumptions IeeeUpwardRange.upward_range_add_num_real.
Print Assumptions IeeeUpwardRange.upward_range_mul_num_real.
Print Assumptions IeeeUpwardRange.upward_arith_facts.
Print Assumptions IeeeUpwardRange.upward_binary_facts.
Print Assumptions IeeeUpwardRange.upward_number_facts.

(* The lemmas the theorems of its kernels rest on beside those above: the state [0, 0] told
   apart, and the lanes of x times the whole line for an empty x (theories/IeeeUpwardArith.v);
   the sign changes of the comparisons, of the maximum and of the minimum of extended real
   numbers, two states as empty or nonempty, the bounds of a set with the members of a state,
   and the hull with an empty operand and of two nonempty ones (IeeeUpwardExact.v); the shape
   of the three-valued comparisons (IeeeUpwardPredicates.v). *)
From Kairn Require Import IeeeUpwardArith.
Print Assumptions IeeeUpwardArith.upward_zero_pair_dec.
Print Assumptions IeeeUpwardArith.whole_mul_nan.
From Kairn Require Import IeeeUpwardExact.
Print Assumptions IeeeUpwardExact.upward_xlt_opp.
Print Assumptions IeeeUpwardExact.upward_xle_opp.
Print Assumptions IeeeUpwardExact.upward_xeq_opp.
Print Assumptions IeeeUpwardExact.upward_xlt_opp_swap.
Print Assumptions IeeeUpwardExact.upward_xlt_0_opp.
Print Assumptions IeeeUpwardExact.upward_xeq_opp_0.
Print Assumptions IeeeUpwardExact.upward_xeq_opp_ninf.
Print Assumptions IeeeUpwardExact.upward_xmax_opp.
Print Assumptions IeeeUpwardExact.upward_xmax_comm.
Print Assumptions IeeeUpwardExact.upward_xopp_xmax.
Print Assumptions IeeeUpwardExact.upward_xlt_nan_r.
Print Assumptions IeeeUpwardExact.upward_xle_nan_r.
Print Assumptions IeeeUpwardExact.upward_xeq_nan_r.
Print Assumptions IeeeUpwardExact.upward_xlt_pinf_xeq.
Print Assumptions IeeeUpwardExact.upward_states_cases.
Print Assumptions IeeeUpwardExact.upward_empty_xval.
Print Assumptions IeeeUpwardExact.upward_bounds_of.
Print Assumptions IeeeUpwardExact.upward_hull_empty_l.
Print Assumptions IeeeUpwardExact.upward_hull_empty_r.
Print Assumptions IeeeUpwardExact.upward_hull_nonempty.
From Kairn Require Import IeeeUpwardPredicates.
Print Assumptions IeeeUpwardPredicates.upward_trit_none.
Print Assumptions IeeeUpwardPredicates.upward_trit_exclusive.

(* The operations of the two-limb kernels of the round-up interval (docs/developer/design/
   upward-multi.md, "The operations of the IR" and "The minimum and the tests of bits"): the two
   machine forms of the minimum and what every minimum with the property min_nl_ok computes
   (theories/IeeeUpwardMax.v); the difference and the fused operations rounded upward on all
   values, their NaN and -infinity cases, the constant Omega and the test of the listings
   against it, and the upward chain (IeeeUpwardOps2.v); the IEEE comparisons and arm64's tests
   of bits as instances of sign_ok and same_ok, what they answer on zeros and NaNs, and what
   every test with the property says (IeeeUpwardBits.v). *)
Print Assumptions IeeeUpwardMax.min_sel_props.
Print Assumptions IeeeUpwardMax.min_sel_ok.
Print Assumptions IeeeUpwardMax.min_num_min_sel.
Print Assumptions IeeeUpwardMax.min_num_zeros.
Print Assumptions IeeeUpwardMax.min_num_ok.
Print Assumptions IeeeUpwardMax.min_nl_nan.
Print Assumptions IeeeUpwardMax.min_nl_not_nan.
Print Assumptions IeeeUpwardMax.min_nl_xval.
Print Assumptions IeeeUpwardMax.min_nl_xkeep.
From Kairn Require Import IeeeUpwardOps2.
Print Assumptions IeeeUpwardOps2.xopp_nan_iff.
Print Assumptions IeeeUpwardOps2.xopp_inf_iff.
Print Assumptions IeeeUpwardOps2.xopp_inf_negb.
Print Assumptions IeeeUpwardOps2.xopp_nonreal.
Print Assumptions IeeeUpwardOps2.xadd_nonreal_l.
Print Assumptions IeeeUpwardOps2.xadd_nonreal_r.
Print Assumptions IeeeUpwardOps2.xle_fin_iff.
Print Assumptions IeeeUpwardOps2.xval_nonreal.
Print Assumptions IeeeUpwardOps2.upward_nan_finite.
Print Assumptions IeeeUpwardOps2.sub_ru_finite.
Print Assumptions IeeeUpwardOps2.sub_ru_nonfinite.
Print Assumptions IeeeUpwardOps2.sub_ru_xval.
Print Assumptions IeeeUpwardOps2.fma_ru_finite.
Print Assumptions IeeeUpwardOps2.fma_ru_nonfinite.
Print Assumptions IeeeUpwardOps2.xfma_nonfinite.
Print Assumptions IeeeUpwardOps2.fma_ru_xval.
Print Assumptions IeeeUpwardOps2.fms_ru_fma.
Print Assumptions IeeeUpwardOps2.fms_ru_xval.
Print Assumptions IeeeUpwardOps2.fms_ru_finite.
Print Assumptions IeeeUpwardOps2.sub_ru_nan_cases.
Print Assumptions IeeeUpwardOps2.fma_ru_nan_cases.
Print Assumptions IeeeUpwardOps2.fms_ru_nan_cases.
Print Assumptions IeeeUpwardOps2.sub_ru_ninf.
Print Assumptions IeeeUpwardOps2.fma_ru_ninf.
Print Assumptions IeeeUpwardOps2.fms_ru_ninf.
Print Assumptions IeeeUpwardOps2.sub_ru_not_ninf.
Print Assumptions IeeeUpwardOps2.fma_ru_not_ninf.
Print Assumptions IeeeUpwardOps2.fms_ru_not_ninf.
Print Assumptions IeeeUpwardOps2.cmax_finite.
Print Assumptions IeeeUpwardOps2.cmax_val.
Print Assumptions IeeeUpwardOps2.cmax_xval.
Print Assumptions IeeeUpwardOps2.lt_abs_cmax.
Print Assumptions IeeeUpwardOps2.big_cases.
Print Assumptions IeeeUpwardOps2.upper_of_iff.
Print Assumptions IeeeUpwardOps2.upper_of_not_nan.
Print Assumptions IeeeUpwardOps2.upper_of_not_ninf.
Print Assumptions IeeeUpwardOps2.upper_of_le.
Print Assumptions IeeeUpwardOps2.upper_of_pinf.
Print Assumptions IeeeUpwardOps2.upward_chain.
Print Assumptions IeeeUpwardOps2.add_ru_chain.
Print Assumptions IeeeUpwardOps2.sub_ru_chain.
Print Assumptions IeeeUpwardOps2.mul_ru_chain.
Print Assumptions IeeeUpwardOps2.fma_ru_chain.
Print Assumptions IeeeUpwardOps2.fms_ru_chain.
Print Assumptions IeeeUpwardOps2.add_ru_upper.
Print Assumptions IeeeUpwardOps2.sub_ru_upper.
Print Assumptions IeeeUpwardOps2.fma_ru_upper.
From Kairn Require Import IeeeUpwardBits.
Print Assumptions IeeeUpwardBits.upward_xle_xlt_0.
Print Assumptions IeeeUpwardBits.upward_xeq_iff.
Print Assumptions IeeeUpwardBits.upward_nonzero_cases.
Print Assumptions IeeeUpwardBits.le0_cmp_xval.
Print Assumptions IeeeUpwardBits.lt0_cmp_xval.
Print Assumptions IeeeUpwardBits.lt0_cmp_ok.
Print Assumptions IeeeUpwardBits.le0_cmp_ok.
Print Assumptions IeeeUpwardBits.lt0_bits_ok.
Print Assumptions IeeeUpwardBits.le0_bits_ok.
Print Assumptions IeeeUpwardBits.le0_cmp_zero.
Print Assumptions IeeeUpwardBits.le0_cmp_nan.
Print Assumptions IeeeUpwardBits.lt0_cmp_zero.
Print Assumptions IeeeUpwardBits.lt0_cmp_nan.
Print Assumptions IeeeUpwardBits.le0_bits_zero.
Print Assumptions IeeeUpwardBits.le0_bits_nan.
Print Assumptions IeeeUpwardBits.lt0_bits_zero.
Print Assumptions IeeeUpwardBits.lt0_bits_nan.
Print Assumptions IeeeUpwardBits.sign_ok_cases.
Print Assumptions IeeeUpwardBits.same_cmp_xval.
Print Assumptions IeeeUpwardBits.same_cmp_ok.
Print Assumptions IeeeUpwardBits.same_bits_eq.
Print Assumptions IeeeUpwardBits.same_bits_refl.
Print Assumptions IeeeUpwardBits.upward_xval_inj.
Print Assumptions IeeeUpwardBits.same_bits_ok.
Print Assumptions IeeeUpwardBits.same_cmp_zeros.
Print Assumptions IeeeUpwardBits.same_cmp_nan_l.
Print Assumptions IeeeUpwardBits.same_cmp_nan_r.
Print Assumptions IeeeUpwardBits.same_bits_zeros.
Print Assumptions IeeeUpwardBits.same_ok_cases.

(* The round-up interval of two limbs in the real model (docs/developer/design/upward-multi.md),
   which has no generated statement yet: the sum of two pairs and its excess
   (theories/Upward2RealSum.v); the order of upper-normalized pairs (Upward2RealOrder.v); the
   product of two pairs, the case table of the interval product and the product's excess
   (Upward2RealPairMul.v, Upward2RealMulBranch.v, Upward2RealExcess.v); and the interval kernels
   built on them with their width bounds: the sum, the negation, the difference, the sum with a
   number, the width and the radius (Upward2RealSumKernels.v), the product in the form of its
   listing, the product by a number and the square (Upward2RealMulKernels.v). *)
From Kairn Require Upward2RealSum Upward2RealDefs Upward2RealOrder Upward2RealPairMul.
From Kairn Require Upward2RealMulBranch Upward2RealExcess.
From Kairn Require Upward2RealSumKernels Upward2RealMulKernels.
Print Assumptions Upward2RealSum.upper_normalized_iff.
Print Assumptions Upward2RealSum.fast2sum_first_exact.
Print Assumptions Upward2RealSum.sub_up_exact.
Print Assumptions Upward2RealSum.two_sum_upper.
Print Assumptions Upward2RealSum.two_sum_error.
Print Assumptions Upward2RealSum.two_sum_normalized.
Print Assumptions Upward2RealSum.fast_two_sum_upper.
Print Assumptions Upward2RealSum.fast_two_sum_normalized.
Print Assumptions Upward2RealSum.fast_two_sum_error.
Print Assumptions Upward2RealSum.two_sum_nonpos_upper.
Print Assumptions Upward2RealSum.two_sum_nonpos_normalized.
Print Assumptions Upward2RealSum.two_sum_nonpos_error.
Print Assumptions Upward2RealSum.add_r_upper.
Print Assumptions Upward2RealSum.add_r_normalized.
Print Assumptions Upward2RealSum.add_r_correct.
Print Assumptions Upward2RealSum.add_lean_upper.
Print Assumptions Upward2RealSum.add_lean_normalized.
Print Assumptions Upward2RealSum.add_num_lane_upper.
Print Assumptions Upward2RealSum.add_num_lane_normalized.
Print Assumptions Upward2RealSum.two_sum_nonpos_exact.
Print Assumptions Upward2RealSum.add_r_excess.
Print Assumptions Upward2RealOrder.upper_normalized_order.
Print Assumptions Upward2RealOrder.upper_normalized_unique.
Print Assumptions Upward2RealOrder.lexmax_correct.
Print Assumptions Upward2RealOrder.upper_normalized_sign.
Print Assumptions Upward2RealPairMul.fast2sum_up_exact.
Print Assumptions Upward2RealPairMul.fast_two_sum_upper.
Print Assumptions Upward2RealPairMul.fast_two_sum_normalized.
Print Assumptions Upward2RealPairMul.fast_two_sum_error.
Print Assumptions Upward2RealPairMul.pair_mul_upper.
Print Assumptions Upward2RealPairMul.pair_mul_normalized.
Print Assumptions Upward2RealPairMul.pair_mul_correct.
Print Assumptions Upward2RealPairMul.pair_mul_tight.
Print Assumptions Upward2RealMulBranch.mul_branch_nonneg.
Print Assumptions Upward2RealMulBranch.mul_branch_zero_zero.
Print Assumptions Upward2RealMulBranch.mul_branch_correct.
Print Assumptions Upward2RealExcess.pair_mul_excess.
Print Assumptions Upward2RealSumKernels.add_2_correct.
Print Assumptions Upward2RealSumKernels.add_2_excess.
Print Assumptions Upward2RealSumKernels.add_2_width.
Print Assumptions Upward2RealSumKernels.neg_2_correct.
Print Assumptions Upward2RealSumKernels.sub_2_correct.
Print Assumptions Upward2RealSumKernels.sub_2_width.
Print Assumptions Upward2RealSumKernels.add_num_lane_eq.
Print Assumptions Upward2RealSumKernels.add_num_2_correct.
Print Assumptions Upward2RealSumKernels.add_num_2_excess.
Print Assumptions Upward2RealSumKernels.add_num_2_width.
Print Assumptions Upward2RealSumKernels.width_2_ge.
Print Assumptions Upward2RealSumKernels.width_2_bounds.
Print Assumptions Upward2RealSumKernels.radius_2_bounds.
Print Assumptions Upward2RealMulKernels.le0_spec_le0.
Print Assumptions Upward2RealMulKernels.mul_table_by_eq.
Print Assumptions Upward2RealMulKernels.mul_branch_eq.
Print Assumptions Upward2RealMulKernels.mul_branch_by_correct.
Print Assumptions Upward2RealMulKernels.mul_table_by_correct.
Print Assumptions Upward2RealMulKernels.mul_table_by_width.
Print Assumptions Upward2RealMulKernels.mul_branch_width.
Print Assumptions Upward2RealMulKernels.mul_2_branch.
Print Assumptions Upward2RealMulKernels.mul_2_correct.
Print Assumptions Upward2RealMulKernels.mul_2_width.
Print Assumptions Upward2RealMulKernels.mul_num_lane_eq.
Print Assumptions Upward2RealMulKernels.mul_num_by_correct.
Print Assumptions Upward2RealMulKernels.mul_num_by_width.
Print Assumptions Upward2RealMulKernels.mul_num_2_correct.
Print Assumptions Upward2RealMulKernels.mul_num_2_width.
Print Assumptions Upward2RealMulKernels.sqr_by_correct.
Print Assumptions Upward2RealMulKernels.sqr_by_width.
Print Assumptions Upward2RealMulKernels.sqr_2_correct.
Print Assumptions Upward2RealMulKernels.sqr_2_width.

(* The bridge from the real model to the IEEE model for straight-line programs rounded upward
   (theories/IeeeBridgeUp.v): the bridge, its form for every answer of the tests on zeros, the
   reading of its results, the tests that do not consult the oracle on a real number that is
   not zero, the operations rounded up in range, and the three demonstrations. *)
From Kairn Require Import IeeeBridgeUp.
Print Assumptions IeeeBridgeUp.bridge_up.
Print Assumptions IeeeBridgeUp.bridge_up_forall.
Print Assumptions IeeeBridgeUp.bridge_up_finite.
Print Assumptions IeeeBridgeUp.bridge_read.
Print Assumptions IeeeBridgeUp.bridge_read_x.
Print Assumptions IeeeBridgeUp.bridge_read_mask.
Print Assumptions IeeeBridgeUp.urel_inputs.
Print Assumptions IeeeBridgeUp.ustepR_le0_real.
Print Assumptions IeeeBridgeUp.ustepR_lt0_real.
Print Assumptions IeeeBridgeUp.ustepR_same_real.
Print Assumptions IeeeBridgeUp.bu_add_ru_in.
Print Assumptions IeeeBridgeUp.bu_sub_ru_in.
Print Assumptions IeeeBridgeUp.bu_mul_ru_in.
Print Assumptions IeeeBridgeUp.bu_fma_ru_in.
Print Assumptions IeeeBridgeUp.bu_fms_ru_in.
Print Assumptions IeeeBridgeUp.two_sum_ru_bridge.
Print Assumptions IeeeBridgeUp.fast_two_sum_ru_bridge.
Print Assumptions IeeeBridgeUp.abs_sel_bridge.

(* The glue between a generated two-limb kernel and the bridge rounded upward, on one worked
   example (theories/IeeeUpward2Glue.v): upward_add_2 of proofs/gen/Upward2Model.v is a run of
   the bridge's program, and in range its outputs have the values of the real-model function
   add_2 (Upward2RealSumKernels.v), to which add_2_correct then applies. *)
From Kairn Require Import IeeeUpward2Glue.
Print Assumptions IeeeUpward2Glue.upward_add_2_run.
Print Assumptions IeeeUpward2Glue.upward_add_2_bridge.
Print Assumptions IeeeUpward2Glue.upward_add_2_real.

(* The lemmas the theorems of the two-limb sum family rest on, beside those theorems, which
   proofs/gen/Upward2Audit.v lists: the magnitudes of a lane's run in range
   (theories/IeeeUpward2SumMag.v), the lanes of the sum in the IEEE model on all values
   (IeeeUpward2SumLane.v), and the shared lemma of the five conclusions of a two-limb arithmetic
   statement with its forms for two states, a state and a number, and one state, the exact
   ranges of -x and x + t (IeeeUpward2SumFacts.v); and the width and up(1/2) of the width and
   the radius (IeeeUpward2Sum.v). *)
From Kairn Require Import IeeeUpward2SumMag IeeeUpward2SumLane IeeeUpward2SumFacts.
From Kairn Require Import IeeeUpward2Sum.
Print Assumptions IeeeUpward2SumMag.add_lane_mag.
Print Assumptions IeeeUpward2SumMag.add_num_lane_mag.
Print Assumptions IeeeUpward2SumLane.upward_add_2_lanes.
Print Assumptions IeeeUpward2SumLane.add_lane_nan.
Print Assumptions IeeeUpward2SumLane.add_lane_bound.
Print Assumptions IeeeUpward2SumLane.upward_add_2_in_range.
Print Assumptions IeeeUpward2SumLane.upward_sub_2_add.
Print Assumptions IeeeUpward2SumLane.upward_width_2_lane.
Print Assumptions IeeeUpward2SumLane.upward_add_num_2_lanes.
Print Assumptions IeeeUpward2SumLane.add_num_lane_nan.
Print Assumptions IeeeUpward2SumLane.add_num_lane_bound.
Print Assumptions IeeeUpward2SumLane.add_num_core_real.
Print Assumptions IeeeUpward2SumLane.add_num_lane_in_range.
Print Assumptions IeeeUpward2SumFacts.upward2_arith_facts.
Print Assumptions IeeeUpward2SumFacts.upward2_binary_facts.
Print Assumptions IeeeUpward2SumFacts.upward2_number_facts.
Print Assumptions IeeeUpward2SumFacts.upward2_unary_facts.
Print Assumptions IeeeUpward2SumFacts.upward2_bounded_pairs.
Print Assumptions IeeeUpward2SumFacts.upward2_bounded_members.
Print Assumptions IeeeUpward2SumFacts.upward2_range_neg.
Print Assumptions IeeeUpward2SumFacts.upward2_range_add_num.
Print Assumptions IeeeUpward2SumFacts.upward2_range_add_whole.
Print Assumptions IeeeUpward2Sum.upward2_width_unbounded.
Print Assumptions IeeeUpward2Sum.upward2_width_lane.
Print Assumptions IeeeUpward2Sum.upward2_up_half.

(* What the conversion from the default interval of two limbs computes, beside its generated
   statement, whose theorem proofs/gen/Upward2Audit.v checks with those of the other kernels of
   theories/IeeeUpward2Exact.v and IeeeUpward2Predicates.v: for each bound v of the default type,
   when RU(v) is below Omega in magnitude, the pair (RU(v), RU(v - RU(v))), the least upper pair
   whose value is at least v (upward_from_interval_2_pairs); and the lemmas over the real numbers
   it and the bound of the claim rest on: the excess of the second limb rounded upward, at most
   2 u^2 |v|, that of a head +-Omega, at most 4 u^2 |v| and at precision 1 only, and the least
   upper pair. *)
From Kairn Require IeeeUpward2Exact.
Print Assumptions IeeeUpward2Exact.upward_from_interval_2_pairs.
Print Assumptions IeeeUpward2Exact.u2_excess_two_sum.
Print Assumptions IeeeUpward2Exact.u2_excess_top.
Print Assumptions IeeeUpward2Exact.u2_least.

(* The first lemma of the proofs of the two-limb products: the generated model of their slow
   path, upward_mul_special_2, is the one-limb product upward_mul_1 of proofs/gen/UpwardModel.v
   on the heads, its two second limbs +0 (theories/IeeeUpward2MulSpecial.v). *)
From Kairn Require IeeeUpward2MulSpecial.
Print Assumptions IeeeUpward2MulSpecial.upward_mul_special_2_one_limb.

(* The lemmas the theorems of the two-limb products rest on, beside those theorems, which
   proofs/gen/Upward2Audit.v lists: for the slow path (theories/IeeeUpward2MulSpecial.v), the
   heads of a canonical state of two limbs as a canonical state of one limb around it, and a
   canonical state of one limb padded with second limbs +0 as one of two limbs; for one lane of
   the products (theories/IeeeUpward2MulLane.v), the head of a lane of each kind in the real model
   and the kinds' operands, the leading product that passes the test, the fast-path lemma's
   general part, a lane in range as the real model's pair_mul, and the listings' lexmax of two
   upper pairs with heads >= 0; for the product upward_mul_2 (theories/IeeeUpward2Mul.v), the
   generated function in five pieces, the selected row as the real model's table, the heads on
   ok, the lanes on ok and on okz, the five conclusions from the real model's, and the
   fast-path lemma. *)
Print Assumptions IeeeUpward2MulSpecial.upward2_heads_1.
Print Assumptions IeeeUpward2MulSpecial.upward2_pad_1.
From Kairn Require IeeeUpward2MulLane IeeeUpward2Mul.
Print Assumptions IeeeUpward2MulLane.lane_head.
Print Assumptions IeeeUpward2MulLane.lane_plus_nonneg.
Print Assumptions IeeeUpward2MulLane.lane_kind_up_or_neg.
Print Assumptions IeeeUpward2MulLane.notbig_mul.
Print Assumptions IeeeUpward2MulLane.heads_product_not_big.
Print Assumptions IeeeUpward2MulLane.mul_lane_real.
Print Assumptions IeeeUpward2MulLane.lexmax_real.
Print Assumptions IeeeUpward2Mul.mul2_eq.
Print Assumptions IeeeUpward2Mul.sel_facts.
Print Assumptions IeeeUpward2Mul.ok_heads.
Print Assumptions IeeeUpward2Mul.two_lanes.
Print Assumptions IeeeUpward2Mul.ok_lanes.
Print Assumptions IeeeUpward2Mul.okz_lanes.
Print Assumptions IeeeUpward2Mul.mul2_finish.
Print Assumptions IeeeUpward2Mul.fast_path.
Print Assumptions IeeeUpward2Mul.mul2_main.

(* The product of a state of two limbs by a number (theories/IeeeUpward2MulNum*.v), beside its
   generated statement, whose theorem proofs/gen/Upward2Audit.v checks: the number padded to a
   state for the slow path, the fast-path lemma of the products in its general form
   (heads_product_not_big: any second limbs small against their heads; the lemma on two upper
   pairs above is its corollary), one lane of the fast path in range and the generated function
   as its two lanes. *)
From Kairn Require IeeeUpward2MulNumSpecial IeeeUpward2MulNumLane IeeeUpward2MulNum.
Print Assumptions IeeeUpward2MulNumSpecial.number_state.
Print Assumptions IeeeUpward2MulNumLane.heads_product_not_big.
Print Assumptions IeeeUpward2MulNumLane.num_lane_chain.
Print Assumptions IeeeUpward2MulNumLane.num_lane_ok.
Print Assumptions IeeeUpward2MulNumLane.upward_mul_num_2_lanes.
Print Assumptions IeeeUpward2MulNum.num_swap_facts.

(* The two properties that the statements of the square and of the product of the functions on
   arrays assume besides those of every statement (docs/developer/design/upward-multi.md,
   decisions 10 and 11), of every machine form: a NaN from the maximum of two NaNs
   (theories/IeeeUpwardMax.v: MAXPD, FMAXNM), true from the test of equality on one operand
   twice that is not a NaN (theories/IeeeUpwardBits.v: the IEEE comparison, the test of equal
   bits). *)
Print Assumptions IeeeUpwardMax.max_sel_nan_ok.
Print Assumptions IeeeUpwardMax.max_num_nan_ok.
Print Assumptions IeeeUpwardBits.same_cmp_refl_ok.
Print Assumptions IeeeUpwardBits.same_bits_refl_ok.

(* The square upward_sqr_2 (theories/IeeeUpward2Sqr.v), beside its generated statement: the
   generated function as its two lanes or the slow path, the listing's lexmax of the two bounds
   (whose greater head may be a zero), the heads on ok, the pairs M and m of the two lanes, the
   lanes on ok, the five conclusions from the real model's, and the fast-path lemma. *)
From Kairn Require IeeeUpward2Sqr.
Print Assumptions IeeeUpward2Sqr.sqr_eq.
Print Assumptions IeeeUpward2Sqr.lexmax_real_gen.
Print Assumptions IeeeUpward2Sqr.sqr_heads.
Print Assumptions IeeeUpward2Sqr.sqr_M.
Print Assumptions IeeeUpward2Sqr.sq_k_facts.
Print Assumptions IeeeUpward2Sqr.sqr_lanes.
Print Assumptions IeeeUpward2Sqr.sqr_finish.
Print Assumptions IeeeUpward2Sqr.sqr_fast_path.
Print Assumptions IeeeUpward2Sqr.sqr_main.

(* The product of the functions on arrays upward_mul_sel2_2 (theories/IeeeUpward2MulSel2.v), beside
   its generated statement: the corners the masks choose, in the real numbers; the generated
   function in three pieces; one candidate (its head as p + w rounded up with overflow, a lane
   whose leading product and head pass the test, the candidate's facts); the listing's lexmax of
   two candidates whatever the signs of their heads (with same_refl_ok); the five conclusions;
   the four candidates assembled; and the fast path. *)
From Kairn Require IeeeUpward2MulSel2.
Print Assumptions IeeeUpward2MulSel2.upper_corner.
Print Assumptions IeeeUpward2MulSel2.lower_corner.
Print Assumptions IeeeUpward2MulSel2.corners_sel2.
Print Assumptions IeeeUpward2MulSel2.sel2_eq.
Print Assumptions IeeeUpward2MulSel2.lane_w.
Print Assumptions IeeeUpward2MulSel2.lane_ok.
Print Assumptions IeeeUpward2MulSel2.cand_facts.
Print Assumptions IeeeUpward2MulSel2.lexmax_real_refl.
Print Assumptions IeeeUpward2MulSel2.lexmax_pair.
Print Assumptions IeeeUpward2MulSel2.sel2_finish.
Print Assumptions IeeeUpward2MulSel2.assemble.
Print Assumptions IeeeUpward2MulSel2.ok_case.
Print Assumptions IeeeUpward2MulSel2.sel2_main.

(* Round-up expansions of k limbs, for every k, in the real model (theories/UpwardKReal.v and the
   files below): the sum add_k (UpwardKRealSum.v); the invariant, the signs of the head, the
   truncation, one list per value and the order of canonical lists, lexmax and its listing's form
   (UpwardKRealInvariant.v); the repaired product mul_k, with the errors of two_sum3 and the
   counting of its terms (UpwardKRealMul.v); the test, the fallback, the guarded sum and product,
   the sign tests of the case table and the greater of two guarded candidates
   (UpwardKRealGuard.v); the instances at two limbs (add_r, pair_mul, lexmax) and four
   (UpwardKRealInstances.v). *)
From Kairn Require UpwardKReal UpwardKRealSum UpwardKRealInvariant UpwardKRealMul.
From Kairn Require UpwardKRealGuard UpwardKRealInstances.
Print Assumptions UpwardKRealSum.add_k_upper.
Print Assumptions UpwardKRealSum.add_k_length.
Print Assumptions UpwardKRealSum.add_k_format.
Print Assumptions UpwardKRealSum.add_k_last.
Print Assumptions UpwardKRealSum.add_k_tail_nonpos.
Print Assumptions UpwardKRealInvariant.pairs_strong.
Print Assumptions UpwardKRealInvariant.strong_pairs.
Print Assumptions UpwardKRealInvariant.canonical_strong.
Print Assumptions UpwardKRealInvariant.head_round.
Print Assumptions UpwardKRealInvariant.head_nonpos_iff.
Print Assumptions UpwardKRealInvariant.head_sign.
Print Assumptions UpwardKRealInvariant.tail_nonpos.
Print Assumptions UpwardKRealInvariant.truncate.
Print Assumptions UpwardKRealInvariant.canonical_unique.
Print Assumptions UpwardKRealInvariant.lexlt_iff.
Print Assumptions UpwardKRealInvariant.lexmax_value.
Print Assumptions UpwardKRealInvariant.lexmax_canonical.
Print Assumptions UpwardKRealInvariant.lexmax_sel_eq.
Print Assumptions UpwardKRealInvariant.lexmax_sel_value.
Print Assumptions UpwardKRealMul.two_sum3_err_nonpos.
Print Assumptions UpwardKRealMul.levels_chain_perm.
Print Assumptions UpwardKRealMul.levels_chain_sum.
Print Assumptions UpwardKRealMul.mul_k_upper.
Print Assumptions UpwardKRealMul.mul_k_length.
Print Assumptions UpwardKRealMul.mul_k_format.
Print Assumptions UpwardKRealMul.mul_k_last.
Print Assumptions UpwardKRealMul.mul_k_tail_nonpos.
Print Assumptions UpwardKRealGuard.test_pairs.
Print Assumptions UpwardKRealGuard.pairs_test.
Print Assumptions UpwardKRealGuard.fallback_two_correct.
Print Assumptions UpwardKRealGuard.safe_n_correct.
Print Assumptions UpwardKRealGuard.safe_correct.
Print Assumptions UpwardKRealGuard.safe_n_canonical.
Print Assumptions UpwardKRealGuard.gadd_correct.
Print Assumptions UpwardKRealGuard.gmul_correct.
Print Assumptions UpwardKRealGuard.gmul_opp_l.
Print Assumptions UpwardKRealGuard.le0_canonical.
Print Assumptions UpwardKRealGuard.lexmax_sel_upper.
Print Assumptions UpwardKRealGuard.zero_zero_guarded.
Print Assumptions UpwardKRealInstances.add_k_2_is_add_r.
Print Assumptions UpwardKRealInstances.mul_k_2_is_pair_mul.
Print Assumptions UpwardKRealInstances.lexmax_sel_2_is_lexmax.
Print Assumptions UpwardKRealInstances.gadd_2.
Print Assumptions UpwardKRealInstances.gmul_2.
Print Assumptions UpwardKRealInstances.add_r_from_generic.
Print Assumptions UpwardKRealInstances.pair_mul_from_generic.
Print Assumptions UpwardKRealInstances.guarded_add_4.
Print Assumptions UpwardKRealInstances.guarded_mul_4.

(* The link of one lane of the four-limb products to the guarded generic product of the real model
   (IeeeUpward4MulGlue.v, mul4_lane: the lane's statements, each an equation, compute gmul 2 P Q),
   block by block with UpwardKRealUnfold.v; stage 2 rests on it (docs/developer/design/upward-k.md,
   "Linking each size to the generic definitions"). *)
From Kairn Require IeeeUpward4MulGlue.
Print Assumptions IeeeUpward4MulGlue.mul4_lane.

(* The four-limb round-up interval in the IEEE model, beside the theorems of its generated
   statements, which proofs/gen/Upward4Audit.v lists. The link of the listings of the sums to the
   generic definitions in the real model (theories/IeeeUpward4Glue.v): a lane of upward_add_4,
   of upward_sub_4 and of upward_add_num_4 is the guarded generic sum gadd 3, the width the head
   of one, the radius that head times up(1/2); and the steps of the bridge of each operation
   on finite operands. The blocks of the direct argument of the sums, for any number of limbs
   where they are lists (IeeeUpward4SumSteps.v), the lanes of the two listings on all values
   (IeeeUpward4SumLane.v), the kernels' lanes after the walk, the difference's on the lanes of y
   exchanged (IeeeUpward4SumWalk.v), and up(1/2) for every precision (IeeeUpward4Sum.v). *)
From Kairn Require IeeeUpward4Glue IeeeUpward4SumSteps IeeeUpward4SumLane IeeeUpward4SumWalk.
From Kairn Require IeeeUpward4Sum.
Print Assumptions IeeeUpward4Glue.add4_lane.
Print Assumptions IeeeUpward4Glue.add_num4_lane.
Print Assumptions IeeeUpward4Glue.sub4_lane.
Print Assumptions IeeeUpward4Glue.width4_lane.
Print Assumptions IeeeUpward4Glue.radius4_lane.
Print Assumptions IeeeUpward4Glue.g_add.
Print Assumptions IeeeUpward4Glue.g_sub.
Print Assumptions IeeeUpward4Glue.g_min.
Print Assumptions IeeeUpward4Glue.g_max.
Print Assumptions IeeeUpward4Glue.g_abs.
Print Assumptions IeeeUpward4Glue.g_le.
Print Assumptions IeeeUpward4Glue.g_lt.
Print Assumptions IeeeUpward4Glue.g_eq.
Print Assumptions IeeeUpward4Glue.g_sel.
Print Assumptions IeeeUpward4SumSteps.ts_w.
Print Assumptions IeeeUpward4SumSteps.fts_w.
Print Assumptions IeeeUpward4SumSteps.addn_block.
Print Assumptions IeeeUpward4SumSteps.casc_block.
Print Assumptions IeeeUpward4SumSteps.test_pair.
Print Assumptions IeeeUpward4SumSteps.test2.
Print Assumptions IeeeUpward4SumSteps.ru_pairs_upper.
Print Assumptions IeeeUpward4SumSteps.specials_k.
Print Assumptions IeeeUpward4SumLane.add4_lane_ieee.
Print Assumptions IeeeUpward4SumLane.add_num4_lane_ieee.
Print Assumptions IeeeUpward4SumWalk.upward_add_4_lanes.
Print Assumptions IeeeUpward4SumWalk.upward_sub_4_lanes.
Print Assumptions IeeeUpward4SumWalk.upward_add_num_4_lanes.
Print Assumptions IeeeUpward4Sum.up_half_4.

(* The passes of the guarded sum of k limbs, for every k, in the real model: a pass on a list
   with the invariant is exact, and is canonical or a shift; with P_hyp, k - 2 passes suffice and
   the fallback is never reached; aligned lists are renormalized exactly into canonical ones
   (UpwardKRealPasses.v). The sum's network gives P_hyp for canonical operands, every k >= 3 and
   every m, under 4 <= prec and 2k + 1 <= 2^prec (UpwardKRealPassesNet.v). *)
From Kairn Require UpwardKRealPasses UpwardKRealPassesNet.
Print Assumptions UpwardKRealPasses.carry_chain.
Print Assumptions UpwardKRealPasses.pass_step.
Print Assumptions UpwardKRealPasses.passes_suffice.
Print Assumptions UpwardKRealPasses.safe_from_P.
Print Assumptions UpwardKRealPasses.gadd_from_P.
Print Assumptions UpwardKRealPasses.vsum_cr.
Print Assumptions UpwardKRealPasses.vsum_aligned.
Print Assumptions UpwardKRealPasses.renorm_aligned.
Print Assumptions UpwardKRealPasses.renorm_zero_head.
Print Assumptions UpwardKRealPasses.top_P.
Print Assumptions UpwardKRealPassesNet.heads_ok.
Print Assumptions UpwardKRealPassesNet.zipw_ok.
Print Assumptions UpwardKRealPassesNet.gather_lev.
Print Assumptions UpwardKRealPassesNet.lev_aligned.
Print Assumptions UpwardKRealPassesNet.head_mult.
Print Assumptions UpwardKRealPassesNet.add_k_P.
Print Assumptions UpwardKRealPassesNet.gadd_k_passes.

(* The excess of the guarded sum of k limbs, for every k >= 3, in the real model: the MIXED bound
   2^(k+2) u^k |v| + D_k u^(k+1) (|x| + |y|), no term for underflow, for m >= k - 1 and under
   4 <= prec and 2k + 1 <= 2^prec; its corollaries relative to the operands, to the result, and the
   width of an interval sum of two lanes (UpwardKRealSumExcess.v). *)
From Kairn Require UpwardKRealSumExcess.
Print Assumptions UpwardKRealSumExcess.err_rel.
Print Assumptions UpwardKRealSumExcess.RU_rel.
Print Assumptions UpwardKRealSumExcess.canon_geo.
Print Assumptions UpwardKRealSumExcess.casc_exact.
Print Assumptions UpwardKRealSumExcess.heads_exact.
Print Assumptions UpwardKRealSumExcess.gather_main.
Print Assumptions UpwardKRealSumExcess.renorm_excess.
Print Assumptions UpwardKRealSumExcess.renorm_top_excess.
Print Assumptions UpwardKRealSumExcess.excess_algebra.
Print Assumptions UpwardKRealSumExcess.add_k_excess_rho.
Print Assumptions UpwardKRealSumExcess.gadd_excess.
Print Assumptions UpwardKRealSumExcess.gadd_excess_mixed.
Print Assumptions UpwardKRealSumExcess.gadd_excess_operands.
Print Assumptions UpwardKRealSumExcess.gadd_excess_result.
Print Assumptions UpwardKRealSumExcess.gadd_width.
Print Assumptions UpwardKRealSumExcess.sum_D_3.
Print Assumptions UpwardKRealSumExcess.sum_D_4.

(* The excess of the guarded product of three and four limbs, in the real model, above a
   threshold (k >= 6 is false, k = 5 not proved): the blocks and the renormalizations
   (UpwardKRealMulExcess.v); the result canonical (no pass) and the excess at most 88 rho^3 and
   640 rho^4 times the heads' product (mul3_core, mul4_core); relative to the value, 768 u^3 |v|
   and 10752 u^4 |v|, in the three lanes of the case table, and the interval's width
   (UpwardKRealMulExcess3.v, UpwardKRealMulExcess4.v); the same under a condition on the limbs
   of the operands instead of a threshold on the result, at every size of the result
   (UpwardKRealMulExcessLimbs.v). *)
From Kairn Require UpwardKRealMulExcess UpwardKRealMulExcess3 UpwardKRealMulExcess4.
From Kairn Require UpwardKRealMulExcessLimbs.
Print Assumptions UpwardKRealMulExcess.prod_pair.
Print Assumptions UpwardKRealMulExcess.ts_spec.
Print Assumptions UpwardKRealMulExcess.tsn_spec.
Print Assumptions UpwardKRealMulExcess.ts3_spec.
Print Assumptions UpwardKRealMulExcess.top_exact.
Print Assumptions UpwardKRealMulExcess.rchain_err.
Print Assumptions UpwardKRealMulExcess.rsum_err.
Print Assumptions UpwardKRealMulExcess.renorm3.
Print Assumptions UpwardKRealMulExcess.renorm4.
Print Assumptions UpwardKRealMulExcess3.mul3_net.
Print Assumptions UpwardKRealMulExcess3.mul3_core.
Print Assumptions UpwardKRealMulExcess3.mul3_gen.
Print Assumptions UpwardKRealMulExcess3.mul3_width_first.
Print Assumptions UpwardKRealMulExcess3.mul3_width_mirror.
Print Assumptions UpwardKRealMulExcess3.mul3_width_oppl.
Print Assumptions UpwardKRealMulExcess3.mul3_lane.
Print Assumptions UpwardKRealMulExcess3.mul3_width.
Print Assumptions UpwardKRealMulExcess3.mul3_width_zero.
Print Assumptions UpwardKRealMulExcess4.mul4_net.
Print Assumptions UpwardKRealMulExcess4.mul4_core.
Print Assumptions UpwardKRealMulExcess4.mul4_gen.
Print Assumptions UpwardKRealMulExcess4.mul4_width_first.
Print Assumptions UpwardKRealMulExcess4.mul4_width_mirror.
Print Assumptions UpwardKRealMulExcess4.mul4_width_oppl.
Print Assumptions UpwardKRealMulExcess4.mul4_lane.
Print Assumptions UpwardKRealMulExcess4.mul4_width.
Print Assumptions UpwardKRealMulExcess4.mul4_width_zero.
Print Assumptions UpwardKRealMulExcessLimbs.limbs3_mirror.
Print Assumptions UpwardKRealMulExcessLimbs.limbs3_oppl.
Print Assumptions UpwardKRealMulExcessLimbs.limbs4_mirror.
Print Assumptions UpwardKRealMulExcessLimbs.limbs4_oppl.
Print Assumptions UpwardKRealMulExcessLimbs.mul3_limbs.
Print Assumptions UpwardKRealMulExcessLimbs.mul3_limbs_width.
Print Assumptions UpwardKRealMulExcessLimbs.mul3_limbs_zero.
Print Assumptions UpwardKRealMulExcessLimbs.mul4_limbs.
Print Assumptions UpwardKRealMulExcessLimbs.mul4_limbs_width.
Print Assumptions UpwardKRealMulExcessLimbs.mul4_limbs_zero.

(* The round-up interval of k limbs in the IEEE model, for every k (docs/developer/design/upward-k.md,
   "Every number of limbs"), beside the theorems of its generated statements, which
   proofs/gen/UpwardKAudit.v lists: the blocks of the sum's network by induction (cascade, levels,
   renormalization, guard: IeeeUpwardKSumNet.v) and its lane on all values (IeeeUpwardKSum.v); the
   finite sums of the product's levels and chain (UpwardKMulSums.v), the network of one lane of
   the product (IeeeUpwardKMulNet.v), the precision condition and the product lane on the two kinds
   of lanes (IeeeUpwardKMulLane.v), and the parts of the interval product, square and product by a
   number (IeeeUpwardKMul.v). *)
From Kairn Require IeeeUpwardKSumNet IeeeUpwardKSum UpwardKMulSums IeeeUpwardKMulNet.
From Kairn Require IeeeUpwardKMulLane IeeeUpwardKMul.
Print Assumptions IeeeUpwardKSumNet.casc_ok.
Print Assumptions IeeeUpwardKSumNet.gather_ok.
Print Assumptions IeeeUpwardKSumNet.vsum_ok.
Print Assumptions IeeeUpwardKSumNet.guard_ok.
Print Assumptions IeeeUpwardKSum.add_lane_ok.
Print Assumptions IeeeUpwardKSum.upward_add_k_lanes.
Print Assumptions UpwardKMulSums.levels_chain_product.
Print Assumptions IeeeUpwardKMulNet.levels_ok.
Print Assumptions IeeeUpwardKMulNet.chain_ok.
Print Assumptions IeeeUpwardKMulNet.renorm_mul_ok.
Print Assumptions IeeeUpwardKMulNet.mul_k_lead_ok.
Print Assumptions IeeeUpwardKMulLane.prec_min_mul_of.
Print Assumptions IeeeUpwardKMulLane.prec_min_mul_spec.
Print Assumptions IeeeUpwardKMulLane.kind_bounds.
Print Assumptions IeeeUpwardKMulLane.plus_network_magnitude.
Print Assumptions IeeeUpwardKMulLane.product_lane_ok.
Print Assumptions IeeeUpwardKMul.lane_ok.
Print Assumptions IeeeUpwardKMul.row_ok_k.
Print Assumptions IeeeUpwardKMul.lexmax_ok.
Print Assumptions IeeeUpwardKMul.special_ok.
Print Assumptions IeeeUpwardKMul.mul_k_main.
Print Assumptions IeeeUpwardKMul.sqr_k_main.
Print Assumptions IeeeUpwardKMul.num_k_main.

(* The sum and the difference of four limbs in the IEEE model (proofs/theories/IeeeAdd44.v),
   beside their bridge and correctness theorems, which proofs/gen/IeeeAudit.v lists: no overflow
   below a threshold (K_ieee_finite_spec of proofs/gen/IeeeStatements.v, which no description
   names), and the theorems of both kernels at binary64 (prec = 53, emax = 1024) and binary32
   (prec = 24, emax = 128), where the precision condition, 18 <= prec, is discharged. Their
   proofs rest on the certificates of proofs/theories/certs/, decoded and checked by Rocq's virtual
   machine (docs/proofs/index.md, "The four-limb sum"), so that their assumptions include the
   primitives that audit/audit.py allows to these three names alone (CERTIFICATE_THEOREMS); the
   instances are gathered in one definition, so that their assumptions are printed once. *)
From Stdlib Require Import ZArith.
From Kairn Require IeeeAdd44.

Definition add_4_4_ieee_finite_audit : add_4_4_ieee_finite_spec := IeeeAdd44.add_4_4_ieee_finite.
Print Assumptions IeeeAdd44.add_4_4_ieee_finite.

Definition sub_4_4_ieee_finite_audit : sub_4_4_ieee_finite_spec := IeeeAdd44.sub_4_4_ieee_finite.
Print Assumptions IeeeAdd44.sub_4_4_ieee_finite.

Definition add_sub_4_4_binary64_binary32 :=
  (fun nan_plus nan_minus nan_opp nan_fma =>
     (IeeeAdd44.add_4_4_ieee_bridge 53%Z 1024%Z eq_refl eq_refl nan_plus nan_minus nan_opp nan_fma
        (proj1 (Z.leb_le 18 53) eq_refl),
      IeeeAdd44.add_4_4_ieee_correct 53%Z 1024%Z eq_refl eq_refl nan_plus nan_minus
        (proj1 (Z.leb_le 18 53) eq_refl),
      IeeeAdd44.add_4_4_ieee_finite 53%Z 1024%Z eq_refl eq_refl nan_plus nan_minus nan_opp nan_fma
        (proj1 (Z.leb_le 18 53) eq_refl),
      IeeeAdd44.sub_4_4_ieee_bridge 53%Z 1024%Z eq_refl eq_refl nan_plus nan_minus nan_opp nan_fma
        (proj1 (Z.leb_le 18 53) eq_refl),
      IeeeAdd44.sub_4_4_ieee_correct 53%Z 1024%Z eq_refl eq_refl nan_plus nan_minus nan_opp
        (proj1 (Z.leb_le 18 53) eq_refl),
      IeeeAdd44.sub_4_4_ieee_finite 53%Z 1024%Z eq_refl eq_refl nan_plus nan_minus nan_opp nan_fma
        (proj1 (Z.leb_le 18 53) eq_refl)),
   fun nan_plus nan_minus nan_opp nan_fma =>
     (IeeeAdd44.add_4_4_ieee_bridge 24%Z 128%Z eq_refl eq_refl nan_plus nan_minus nan_opp nan_fma
        (proj1 (Z.leb_le 18 24) eq_refl),
      IeeeAdd44.add_4_4_ieee_correct 24%Z 128%Z eq_refl eq_refl nan_plus nan_minus
        (proj1 (Z.leb_le 18 24) eq_refl),
      IeeeAdd44.add_4_4_ieee_finite 24%Z 128%Z eq_refl eq_refl nan_plus nan_minus nan_opp nan_fma
        (proj1 (Z.leb_le 18 24) eq_refl),
      IeeeAdd44.sub_4_4_ieee_bridge 24%Z 128%Z eq_refl eq_refl nan_plus nan_minus nan_opp nan_fma
        (proj1 (Z.leb_le 18 24) eq_refl),
      IeeeAdd44.sub_4_4_ieee_correct 24%Z 128%Z eq_refl eq_refl nan_plus nan_minus nan_opp
        (proj1 (Z.leb_le 18 24) eq_refl),
      IeeeAdd44.sub_4_4_ieee_finite 24%Z 128%Z eq_refl eq_refl nan_plus nan_minus nan_opp nan_fma
        (proj1 (Z.leb_le 18 24) eq_refl))).
Print Assumptions add_sub_4_4_binary64_binary32.

(* The quotients and the square root of two limbs (docs/developer/design/divsqrt.md): the
   theorems of their thresholds, which no description names (K_ieee_finite_spec: with finite
   operands, a nonzero divisor, |x| <= 2^(emax-1) and |x/y| <= 2^(emax-1), every limb of the
   result is finite; for the square root, with a positive operand, always). *)
From Kairn Require Import IeeeDiv21 IeeeDiv22 IeeeSqrt2.

Definition div_2_1_ieee_finite_audit : div_2_1_ieee_finite_spec := div_2_1_ieee_finite.
Print Assumptions div_2_1_ieee_finite.

Definition div_2_1_entry_ieee_finite_audit : div_2_1_entry_ieee_finite_spec :=
  div_2_1_entry_ieee_finite.
Print Assumptions div_2_1_entry_ieee_finite.

Definition div_2_2_ieee_finite_audit : div_2_2_ieee_finite_spec := div_2_2_ieee_finite.
Print Assumptions div_2_2_ieee_finite.

Definition div_1_2_ieee_finite_audit : div_1_2_ieee_finite_spec := div_1_2_ieee_finite.
Print Assumptions div_1_2_ieee_finite.

Definition sqrt_2_ieee_finite_audit : sqrt_2_ieee_finite_spec := sqrt_2_ieee_finite.
Print Assumptions sqrt_2_ieee_finite.

(* The division and the square root of a ball and of a round-up interval, of one limb and of
   two, as compositions of proved kernels (theories/IeeeComposed.v, stage S3): no generated
   statement, one theorem for each, stated in the file. *)
From Kairn Require Import IeeeComposed.
Print Assumptions ball_div_1_contains.
Print Assumptions ball_sqrt_1_contains.
Print Assumptions ball_div_2_contains.
Print Assumptions ball_sqrt_2_contains.
Print Assumptions upward_div_1_contains.
Print Assumptions upward_sqrt_1_contains.
Print Assumptions upward_div_2_contains.
Print Assumptions upward_sqrt_2_contains.
