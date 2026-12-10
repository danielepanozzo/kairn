(* The product and the square of the round-up interval of k limbs, in the IEEE model, for every
   k: the statements only (experiments/upward-generic/README.md, questions 1 and 2).

   upward_mul_k_spec and upward_sqr_k_spec are the generated four-limb statements over lists, on
   GenDefs.upward_mul_k and upward_sqr_k (which GenCheckMul.v finds equal to the shipped four-limb
   kernels on every case it draws). The sum (GenSum.v, GenSumKernel.v) is proved for every k
   without an Admitted; the product is not: this file states, over GenDefs.product_lane, the two
   facts that the four-limb proof (proofs/theories/IeeeUpward4MulLane.v, mul4_lane_full)
   establishes for its listing, so that the remaining work has exact targets, and leaves them
   Admitted:
   - product_lane_ok: a lane whose operands are of the plus kind (heads >= 0, later limbs <= 0
     and each at most r = 2^(1-prec) times the one before, as the limbs of upper expansions
     are) or of the minus kind (P <= 0 and Q >= 0 limb by limb), whose leading product passes
     the overflow test, is a bound above the product P Q (the generic mul4_lane_full);
   - plus_network_magnitude: the one fact of the plus kind that depends on k. In a plus lane the
     products of two later limbs are positive; the four-limb proof bounds them one by one against
     U = 2^(emax - prec) (IeeeUpward4MulSteps.plus_products, from precision 4) so that every
     value of the levels and the head line RU(p + v) stay at most Omega. For k limbs the
     exact products of two later limbs add up to at most
       2 U r / (1 - r)^2                   (|p_i| <= r^i p0, |q_j| <= r^j q0, p0 q0 <= T = 2^emax),
     about U / 3 from precision 4; what grows with k is the rounding upward of the operations
     that carry them: M(k) roundings, each at most a factor (1 + r) and an absolute 2^emin, so
     the computed positive values stay below U when (1 + r)^M(k) <= 3 roughly, that is when
     prec >= log2 M(k) + 1. M(k) counts the operations of one lane of mul_k_lead (the number of
     operations of upward_k.py's lane: 111 at k = 4, 466 at k = 6, 1197 at k = 8, growing like
     k^3). The statements take prec >= log2(3 k^3) + 1 (prec_min_mul, 3 k^3 above those
     counts): 9 at k = 4, 11 at k = 6, 12 at k = 8, 15 at k = 16, 18 at k = 32, at most 24 up
     to k = 140: within float's 24 bits at every size that matters (the owner's ruling: a
     minimum precision of at most 24 bits is acceptable, flagged and recorded). A sufficient
     condition only: the four-limb proof, which bounds each product on its own, needs precision
     4; the proof may lower it.
   Why they are not proved here: the generic proof of the product is the sum's (GenSum.v: every
   block moves the total up and keeps its later values at most 0) on a longer network (levels
   with three-term sums two_sum3_any, the chain of fma, renorm_mul with fast_two_sum at the top),
   plus the magnitude argument above carried through every level; at the sum's rate (about 1100
   lines for the sum) that is about 2000 to 2500 lines, beyond this probe's budget. *)
From Stdlib Require Import Reals ZArith List Bool Lia Lra.
From Flocq Require Import Core Binary.
From Kairn Require Import IeeeVocabulary IeeeIntervalVocabulary IeeeUpwardVocabulary.
From Kairn Require Import IeeeUpwardVocabularyK IeeeUpwardOperations.
From Kairn Require IeeeOperations.
From UG Require GenDefs.
Import ListNotations.
Open Scope R_scope.

(* The minimum precision of the products at k limbs: to be fixed by the proof of
   plus_network_magnitude (about log2 of the operation count of one lane, plus 1; the count is
   below 3 k^3 for k = 4, 6, 8). At k = 4 it gives 9 where the shipped proof needs 4. *)
Definition prec_min_mul (k : nat) : Z := (Z.log2_up (Z.of_nat (3 * k * k * k)) + 1)%Z.

(** * The statements of the interval kernels, for every k (question 1) *)

(* The shape of upward_mul_4_spec over lists of one length k >= 2, with the precision condition
   prec_min_mul k in place of 4 <= prec. Stated, not proved (the product lane below is
   Admitted). *)
Definition upward_mul_k_spec : Prop :=
  forall (prec emax : Z) (prec_gt_0_ : Prec_gt_0 prec)
         (prec_lt_emax_ : BinarySingleNaN.Prec_lt_emax prec emax)
         (nan_plus nan_minus nan_mult : nan2 prec emax) (nan_fma : nan3 prec emax)
         (nan_opp nan_abs : nan1 prec emax)
         (nan_const : {x : binary_float prec emax | is_nan prec emax x = true})
         (min_nl max_nl : binary_float prec emax -> binary_float prec emax -> binary_float prec emax)
         (min_nl_ok_ : min_nl_ok prec emax min_nl) (max_nl_ok_ : max_nl_ok prec emax max_nl)
         (le0 : binary_float prec emax -> bool) (le0_ok_ : sign_ok prec emax le0),
  forall (k : nat) (XU XN YU YN : list (binary_float prec emax)),
  (2 <= k)%nat -> (prec_min_mul k <= prec)%Z ->
  length XU = k -> length XN = k -> length YU = k -> length YN = k ->
  upward_k XU XN -> upward_k YU YN ->
  let '(ZU, ZN) := GenDefs.upward_mul_k prec emax nan_plus nan_minus nan_mult nan_fma nan_opp
                     nan_abs nan_const min_nl max_nl le0 XU XN YU YN in
  let X := in_upward_k XU XN in
  let Y := in_upward_k YU YN in
  length ZU = k /\ length ZN = k /\
  upward_k ZU ZN /\
  (upward_empty_k ZU ZN <-> upward_empty_k XU XN \/ upward_empty_k YU YN) /\
  (forall x y : R, X x -> Y y -> in_upward_k ZU ZN (x * y)) /\
  (upward_bounded_k ZU ZN -> forall z : R, range_2 Rmult X Y z -> Rabs z <= omega prec emax).

Definition upward_sqr_k_spec : Prop :=
  forall (prec emax : Z) (prec_gt_0_ : Prec_gt_0 prec)
         (prec_lt_emax_ : BinarySingleNaN.Prec_lt_emax prec emax)
         (nan_plus nan_minus nan_mult : nan2 prec emax) (nan_fma : nan3 prec emax)
         (nan_opp nan_abs : nan1 prec emax)
         (nan_const : {x : binary_float prec emax | is_nan prec emax x = true})
         (min_nl max_nl : binary_float prec emax -> binary_float prec emax -> binary_float prec emax)
         (min_nl_ok_ : min_nl_ok prec emax min_nl) (max_nl_ok_ : max_nl_ok prec emax max_nl)
         (le0 : binary_float prec emax -> bool) (le0_ok_ : sign_ok prec emax le0),
  forall (k : nat) (XU XN : list (binary_float prec emax)),
  (2 <= k)%nat -> (prec_min_mul k <= prec)%Z ->
  length XU = k -> length XN = k -> upward_k XU XN ->
  let '(ZU, ZN) := GenDefs.upward_sqr_k prec emax nan_plus nan_minus nan_mult nan_fma nan_opp
                     nan_abs nan_const min_nl max_nl le0 XU XN in
  let X := in_upward_k XU XN in
  length ZU = k /\ length ZN = k /\
  upward_k ZU ZN /\
  (upward_empty_k ZU ZN <-> upward_empty_k XU XN) /\
  (forall x : R, X x -> in_upward_k ZU ZN (x * x)) /\
  (upward_bounded_k ZU ZN ->
   forall z : R, range_1 (fun x : R => x * x) X z -> Rabs z <= omega prec emax).

(** * The product lane (question 2) *)

Section GenMul.
Variable prec emax : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.
Context {prec_lt_emax_ : BinarySingleNaN.Prec_lt_emax prec emax}.

Notation float := (binary_float prec emax).
Notation nan_of := {x : float | is_nan prec emax x = true}.
Variable nan_plus nan_minus nan_mult : float -> float -> nan_of.
Variable nan_fma : float -> float -> float -> nan_of.
Variable nan_opp nan_abs : float -> nan_of.
Variable min_nl max_nl : float -> float -> float.
Hypothesis min_ok : IeeeUpwardOperations.min_nl_ok prec emax min_nl.
Hypothesis max_ok : IeeeUpwardOperations.max_nl_ok prec emax max_nl.

Notation Om := (omega prec emax).
Notation U := (bpow radix2 (emax - prec)).
Notation r := (bpow radix2 (1 - prec)).
Notation pzero := (IeeeOperations.pzero prec emax).
Notation fabs := (IeeeOperations.abs prec emax nan_abs).
Notation flt := (IeeeOperations.lt prec emax).
Notation cmax := (IeeeUpwardOperations.cmax prec emax).
Notation mul_ru := (IeeeUpwardOperations.mul_ru prec emax nan_mult).

Local Notation product_lane :=
  (GenDefs.product_lane prec emax nan_plus nan_minus nan_mult nan_fma nan_opp nan_abs min_nl max_nl).
Local Notation mul_k_lead :=
  (GenDefs.mul_k_lead prec emax nan_plus nan_minus nan_mult nan_fma nan_opp nan_abs min_nl max_nl).

(* Later limbs at most 0, each at most r times the one before in magnitude. *)
Fixpoint ratio_tail (prev : R) (l : list float) : Prop :=
  match l with
  | [] => True
  | a :: l' => val a <= 0 /\ Rabs (val a) <= r * prev /\ ratio_tail (Rabs (val a)) l'
  end.

Definition plus_kind_k (P Q : list float) : Prop :=
  match P, Q with
  | p0 :: ps, q0 :: qs => 0 <= val p0 /\ 0 <= val q0 /\ ratio_tail (val p0) ps /\ ratio_tail (val q0) qs
  | _, _ => False
  end.

Definition minus_kind_k (P Q : list float) : Prop :=
  Forall (fun a => val a <= 0) P /\ Forall (fun a => 0 <= val a) Q.

(* The magnitude of a plus lane: where the leading product passes the overflow test, every value
   of the network is finite and the head of its result at most Omega, what the four-limb proof
   gets from plus_products (products_plus, levels4, renorm4). The proof would go through the
   levels: the positive values of each level (products of two later limbs, the chain) add up to
   at most U, which the precision condition gives. *)
Lemma plus_network_magnitude : forall P Q : list float,
  length P = length Q -> (2 <= length P)%nat -> (prec_min_mul (length P) <= prec)%Z ->
  Forall (fun a => finite a) P -> Forall (fun a => finite a) Q -> plus_kind_k P Q ->
  flt (fabs (mul_ru (nth 0 P pzero) (nth 0 Q pzero))) cmax = true ->
  let z := snd (mul_k_lead P Q) in
  Forall (fun a => finite a) z /\ val (hd pzero z) <= Om.
Admitted.

(* The generic mul4_lane_full. *)
Theorem product_lane_ok : forall P Q : list float,
  length P = length Q -> (2 <= length P)%nat -> (prec_min_mul (length P) <= prec)%Z ->
  Forall (fun a => finite a) P -> Forall (fun a => finite a) Q ->
  plus_kind_k P Q \/ minus_kind_k P Q ->
  fst (product_lane P Q) = false ->
  length (snd (product_lane P Q)) = length P /\
  upward_bound_k (snd (product_lane P Q)) /\
  xle (XFin (val_k P * val_k Q)) (xval_k (snd (product_lane P Q))) = true.
Admitted.

End GenMul.
