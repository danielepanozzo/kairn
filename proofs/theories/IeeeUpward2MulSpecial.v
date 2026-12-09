(* The slow path of the two-limb products of the round-up interval, upward_mul_special_2
   (gen/kernels/upward_mul_special_2.kernel; docs/developer/design/upward-multi.md, "The product,
   two limbs", decision 9), in the IEEE model: the theorem of its generated statement,
   upward_mul_special_2_correct.

   The listing of upward_mul_special_2 is the one-limb product upward_mul_1 of the round-up
   interval written out statement for statement on the first limbs (the heads) of the two
   states, followed by two second limbs +0; the generator's tests check that the listing is the
   one-limb listing with its names (gen/tests/test_upward2.py,
   test_the_slow_path_is_the_one_limb_product). So its generated model is the one-limb generated
   model on the heads, padded with +0, by computation (upward_mul_special_2_one_limb, proved by
   reflexivity): the two models take the same variables in the same order (nan_mult, nan_opp,
   nan_const, max_nl), and no step differs.

   The theorem of the slow path's generated statement (upward_mul_special_2_spec: I1 to I3 and
   I5', no distance to the exact range) follows from the one-limb theorem
   IeeeUpwardArith.upward_mul_1_correct on the heads:
   - the heads of a canonical state of two limbs are a canonical state of one limb, empty exactly
     when the state is, around every member of the state (upward2_heads_1: those of the empty set
     are NaNs, those of a nonempty state are its bounds rounded outward, IeeeUpward2Facts.
     upward_2_heads);
   - a canonical state of one limb padded with second limbs +0 is a canonical state of two limbs
     with the same emptiness, members and boundedness (upward2_pad_1: a finite head or +infinity
     followed by +0 is a bound of two limbs, IeeeUpward2Exact.u2_bound_single);
   - so the result is canonical (I1), empty exactly when the heads of an operand are, that is when
     an operand is (I2), and contains the product of every member of x and every member of y, a
     member of the heads (I3); a bounded result has finite heads, at most Omega in magnitude,
     around every such product (I5').
   For every precision, every choice of the NaN each operation returns and every max_nl with
   max_nl_ok, as the statement says. *)
From Stdlib Require Import Reals ZArith Bool Lra.
From Flocq Require Import Core Binary.
From Kairn Require Import IeeeVocabulary IeeeIntervalVocabulary IeeeInterval1.
From Kairn Require Import IeeeUpwardOperations IeeeUpwardVocabulary IeeeUpwardVocabulary2.
From Kairn Require Import IeeeUpwardExact IeeeUpwardArith IeeeUpward2Facts IeeeUpward2Exact.
From Kairn Require IeeeOperations.
From Kairn.Gen Require Import UpwardStatements Upward2Statements.
From Kairn.Gen Require UpwardModel Upward2Model.
Open Scope R_scope.

(* The slow path is the one-limb product on the heads, its two second limbs +0. *)
Lemma upward_mul_special_2_one_limb :
  forall (prec emax : Z) (prec_gt_0_ : Prec_gt_0 prec)
         (prec_lt_emax_ : BinarySingleNaN.Prec_lt_emax prec emax)
         (nan_mult : nan2 prec emax) (nan_opp : nan1 prec emax)
         (nan_const : {x : binary_float prec emax | is_nan prec emax x = true})
         (max_nl : binary_float prec emax -> binary_float prec emax -> binary_float prec emax)
         (xuh xul xnh xnl yuh yul ynh ynl : binary_float prec emax),
  Upward2Model.upward_mul_special_2 prec emax nan_mult nan_opp nan_const max_nl
    xuh xul xnh xnl yuh yul ynh ynl =
  let '(zu, zn) :=
    UpwardModel.upward_mul_1 prec emax nan_mult nan_opp nan_const max_nl xuh xnh yuh ynh in
  (zu, IeeeOperations.pzero prec emax, zn, IeeeOperations.pzero prec emax).
Proof.
reflexivity.
Qed.

Section MulSpecial.
Variable prec emax : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.
Context {prec_lt_emax_ : BinarySingleNaN.Prec_lt_emax prec emax}.

Notation float := (binary_float prec emax).
Notation xv := (@xval prec emax).
Notation pzero := (IeeeOperations.pzero prec emax).

(* The heads of a canonical state of two limbs are a canonical state of one limb, empty exactly
   when the state is, which contains every member of the state. *)
Lemma upward2_heads_1 :
  forall uh ul nh nl : float, upward_2 uh ul nh nl ->
  upward_1 uh nh /\ (upward_empty_2 uh ul nh nl <-> upward_empty_1 uh nh) /\
  (forall x : R, in_upward_2 uh ul nh nl x -> in_upward_1 uh nh x).
Proof.
intros uh ul nh nl C. split; [|split].
- destruct C as [[Nu [Nn _]]|N].
  + left. split; assumption.
  + right. exact (proj2 (proj2 (proj2 (proj2 (upward_2_heads prec emax uh ul nh nl N))))).
- split.
  + intros [Nu [Nn _]]. split; assumption.
  + intros [Nu _]. exact (proj2 (upward_2_empty_iff prec emax uh ul nh nl C) Nu).
- intros x K. assert (N := in_upward_2_nonempty prec emax uh ul nh nl x C K).
  destruct (upward_2_heads prec emax uh ul nh nl N) as [_ [_ [L1 [L2 _]]]].
  destruct K as [K1 K2].
  split; [exact (xle_trans _ _ _ L1 K1)|exact (xle_trans _ _ _ K2 L2)].
Qed.

(* A canonical state of one limb with +0 after each lane is a canonical state of two limbs, with
   the same emptiness, the same members and the same boundedness. *)
Lemma upward2_pad_1 :
  forall u n : float, upward_1 u n ->
  upward_2 u pzero n pzero /\ (upward_empty_2 u pzero n pzero <-> upward_empty_1 u n) /\
  (forall x : R, in_upward_2 u pzero n pzero x <-> in_upward_1 u n x) /\
  (upward_bounded_2 u pzero n pzero <-> upward_bounded_1 u n).
Proof.
intros u n C. assert (Z := upward2_pzero_zero prec emax).
assert (M : forall x : R, in_upward_2 u pzero n pzero x <-> in_upward_1 u n x).
{ intros x. unfold in_upward_2, in_upward_1. rewrite 2!(u2_xval_2_pzero prec emax). tauto. }
assert (B : upward_bounded_2 u pzero n pzero <-> upward_bounded_1 u n)
  by (split; intros K; exact K).
destruct C as [[Nu Nn]|N].
- assert (EZ : upward_empty_2 u pzero n pzero)
    by (split; [exact Nu|split; [exact Nn|split; right; exact Z]]).
  refine (conj (or_introl EZ) (conj _ (conj M B))).
  split; intros _; [split; assumption|exact EZ].
- assert (Bn : xlt (XInf true) (xv n) = true).
  { destruct N as [_ [N2 _]]. change (XInf true) with (xopp (XInf false)).
    rewrite <- (xopp_involutive (xv n)). rewrite upward_xlt_opp. exact N2. }
  assert (NZ : upward_nonempty_2 u pzero n pzero).
  { split; [exact (u2_bound_single prec emax u (proj2 (proj2 N)))|].
    split; [exact (u2_bound_single prec emax n Bn)|].
    rewrite 2!(u2_xval_2_pzero prec emax). exact N. }
  refine (conj (or_intror NZ) (conj _ (conj M B))).
  split; intros K.
  + elim (upward_empty_not_nonempty_2 prec emax _ _ _ _ K NZ).
  + elim (upward_empty_not_nonempty prec emax _ _ K N).
Qed.

End MulSpecial.

Theorem upward_mul_special_2_correct : upward_mul_special_2_spec.
Proof.
intros prec emax Hp He nan_mult nan_opp nan_const max_nl Hm
  xuh xul xnh xnl yuh yul ynh ynl CX CY.
rewrite (upward_mul_special_2_one_limb prec emax Hp He).
destruct (upward2_heads_1 prec emax xuh xul xnh xnl CX) as [HX [EX MX]].
destruct (upward2_heads_1 prec emax yuh yul ynh ynl CY) as [HY [EY MY]].
pose proof (upward_mul_1_correct prec emax Hp He nan_mult nan_opp nan_const max_nl Hm
              xuh xnh yuh ynh HX HY) as K.
destruct (UpwardModel.upward_mul_1 prec emax nan_mult nan_opp nan_const max_nl xuh xnh yuh ynh)
  as [zu zn].
destruct K as [CZ [EZ [IZ _]]].
destruct (upward2_pad_1 prec emax zu zn CZ) as [C2 [E2 [M2 B2]]].
cbv beta iota zeta.
split; [exact C2|split; [|split]].
- (* I2: the heads of an operand are empty exactly when it is *)
  revert E2 EZ EX EY. tauto.
- (* I3: a product of members is a product of members of the heads *)
  intros x y Kx Ky. apply M2. exact (IZ x y (MX x Kx) (MY y Ky)).
- (* I5': the finite heads of the result are around every product of members *)
  intros [Fu Fn] z [x [y [Kx [Ky E]]]]. subst z.
  destruct (IZ x y (MX x Kx) (MY y Ky)) as [K1 K2].
  rewrite (upward_xval_finite prec emax zn Fn) in K1. cbn [xopp] in K1.
  rewrite (upward_xval_finite prec emax zu Fu) in K2.
  apply upward2_xle_fin in K1. apply upward2_xle_fin in K2.
  generalize (upward2_val_omega prec emax zu) (upward2_val_omega prec emax zn). intros P Q.
  apply Rabs_le. lra.
Qed.
