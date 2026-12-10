(* The slow path of the four-limb products of the round-up interval, upward_mul_special_4
   (gen/kernels/upward_mul_special_4.kernel; docs/developer/design/upward-k.md, "The products' slow
   path"), in the IEEE model: the theorem of its generated statement,
   upward_mul_special_4_correct.

   The listing of upward_mul_special_4 is the one-limb product upward_mul_1 of the round-up
   interval written out statement for statement on the heads of the two states, followed by three
   later limbs +0 per bound, as upward_mul_special_2 is at two limbs. So its generated model is the
   one-limb generated model on the heads, padded with +0, by computation
   (upward_mul_special_4_one_limb, proved by reflexivity).

   The theorem of the generated statement (upward_mul_special_4_spec: I1 to I3 and I5') follows
   from the one-limb theorem IeeeUpwardArith.upward_mul_1_correct on the heads, with the two facts
   over lists of IeeeUpward4MulFacts.v, for every number of limbs:
   - the heads of a canonical state are a canonical state of one limb, empty exactly when the state
     is, around every member of the state (uk_heads_1: the limbs after a head are <= 0);
   - a canonical state of one limb padded with +0 is a canonical state with the same emptiness,
     members and boundedness (uk_pad_1);
   so the result is canonical (I1), empty exactly when an operand is (I2), contains the product of
   every member of x and every member of y (I3), and a bounded result has finite heads, at most
   Omega in magnitude, around every such product (I5'). For every precision, every choice of the
   NaN each operation returns and every max_nl with max_nl_ok, as the statement says. *)
From Stdlib Require Import Reals ZArith List Bool Lra.
From Flocq Require Import Core Binary.
From Kairn Require Import IeeeVocabulary IeeeIntervalVocabulary IeeeInterval1.
From Kairn Require Import IeeeUpwardOperations IeeeUpwardVocabulary IeeeUpwardVocabulary2.
From Kairn Require Import IeeeUpwardVocabularyK IeeeUpwardExact IeeeUpwardArith IeeeUpward2Facts.
From Kairn Require Import IeeeUpward4MulFacts.
From Kairn Require IeeeOperations.
From Kairn.Gen Require Import Upward4Statements.
From Kairn.Gen Require UpwardModel Upward4Model.
Import ListNotations.
Open Scope R_scope.

(* The slow path is the one-limb product on the heads, its later limbs +0. *)
Lemma upward_mul_special_4_one_limb :
  forall (prec emax : Z) (prec_gt_0_ : Prec_gt_0 prec)
         (prec_lt_emax_ : BinarySingleNaN.Prec_lt_emax prec emax)
         (nan_mult : nan2 prec emax) (nan_opp : nan1 prec emax)
         (nan_const : {x : binary_float prec emax | is_nan prec emax x = true})
         (max_nl : binary_float prec emax -> binary_float prec emax -> binary_float prec emax)
         (xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 yu0 yu1 yu2 yu3 yn0 yn1 yn2 yn3 : binary_float prec emax),
  Upward4Model.upward_mul_special_4 prec emax nan_mult nan_opp nan_const max_nl
    xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 yu0 yu1 yu2 yu3 yn0 yn1 yn2 yn3 =
  let '(zu, zn) :=
    UpwardModel.upward_mul_1 prec emax nan_mult nan_opp nan_const max_nl xu0 xn0 yu0 yn0 in
  (zu, IeeeOperations.pzero prec emax, IeeeOperations.pzero prec emax,
   IeeeOperations.pzero prec emax, zn, IeeeOperations.pzero prec emax,
   IeeeOperations.pzero prec emax, IeeeOperations.pzero prec emax).
Proof.
reflexivity.
Qed.

Theorem upward_mul_special_4_correct : upward_mul_special_4_spec.
Proof.
intros prec emax Hp He nan_mult nan_opp nan_const max_nl Hm
  xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 yu0 yu1 yu2 yu3 yn0 yn1 yn2 yn3 CX CY.
rewrite (upward_mul_special_4_one_limb prec emax Hp He).
destruct (uk_heads_1 prec emax xu0 xn0 [xu1; xu2; xu3] [xn1; xn2; xn3] CX) as [HX [EX MX]].
destruct (uk_heads_1 prec emax yu0 yn0 [yu1; yu2; yu3] [yn1; yn2; yn3] CY) as [HY [EY MY]].
pose proof (upward_mul_1_correct prec emax Hp He nan_mult nan_opp nan_const max_nl Hm
              xu0 xn0 yu0 yn0 HX HY) as K.
destruct (UpwardModel.upward_mul_1 prec emax nan_mult nan_opp nan_const max_nl xu0 xn0 yu0 yn0)
  as [zu zn].
destruct K as [CZ [EZ [IZ _]]].
destruct (uk_pad_1 prec emax zu zn 3 CZ) as [C4 [E4 [M4 B4]]].
cbn [repeat] in C4, E4, M4, B4.
cbv beta iota zeta.
split; [exact C4|split; [|split]].
- (* I2: the heads of an operand are empty exactly when it is *)
  revert E4 EZ EX EY. tauto.
- (* I3: a product of members is a product of members of the heads *)
  intros x y Kx Ky. apply M4. exact (IZ x y (MX x Kx) (MY y Ky)).
- (* I5': the finite heads of the result are around every product of members *)
  intros [Fu Fn] z [x [y [Kx [Ky E]]]]. subst z.
  destruct (IZ x y (MX x Kx) (MY y Ky)) as [K1 K2].
  rewrite (upward_xval_finite prec emax zn Fn) in K1. cbn [xopp] in K1.
  rewrite (upward_xval_finite prec emax zu Fu) in K2.
  apply upward2_xle_fin in K1. apply upward2_xle_fin in K2.
  generalize (upward2_val_omega prec emax zu) (upward2_val_omega prec emax zn). intros P Q.
  apply Rabs_le. lra.
Qed.
