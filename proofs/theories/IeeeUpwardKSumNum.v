(* The sum of the round-up interval of k limbs and a number t, in the IEEE model, for EVERY
   k >= 2 (docs/developer/design/upward-k.md, "Every number of limbs"): the model computes the sum
   with the expansions (t, +0, ..., +0) and (-t, +0, ..., +0), which are bounds when t is finite,
   so the interval sum (IeeeUpwardKSum.add_lane_ok) gives it; a t that is not finite is the whole
   line. The theorem is the generated statement upward_add_num_k_spec
   (proofs/gen/UpwardKStatements.v). *)
From Stdlib Require Import Reals ZArith List Bool Lia Lra.
From Flocq Require Import Core Binary.
From Kairn Require Import IeeeVocabulary IeeeExt IeeeDirected IeeeInterval1 IeeeIntervalVocabulary.
From Kairn Require Import IeeeUpwardVocabulary IeeeUpwardVocabulary2 IeeeUpwardVocabularyK.
From Kairn Require Import IeeeUpwardMax IeeeUpwardOps IeeeUpwardKFacts.
From Kairn Require IeeeOperations IeeeUpwardOperations IeeeUpward4SumSteps IeeeUpward4SumLane.
From Kairn.Gen Require UpwardKModel.
From Kairn.Gen Require Import UpwardKStatements.
From Kairn Require IeeeUpwardKSumNet IeeeUpwardKSum.
Import ListNotations.
Open Scope R_scope.

Section Num.
Variable prec emax : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.
Context {prec_lt_emax_ : BinarySingleNaN.Prec_lt_emax prec emax}.

Notation float := (binary_float prec emax).
Notation nan_of := {x : float | is_nan prec emax x = true}.
Variable nan_plus nan_minus : float -> float -> nan_of.
Variable nan_opp nan_abs : float -> nan_of.
Variable min_nl max_nl : float -> float -> float.
Hypothesis min_ok : IeeeUpwardOperations.min_nl_ok prec emax min_nl.
Hypothesis max_ok : IeeeUpwardOperations.max_nl_ok prec emax max_nl.
Local Set Default Proof Using "All".

Notation Om := (omega prec emax).
Notation add_ru := (IeeeUpwardOperations.add_ru prec emax nan_plus).
Notation pzero := (IeeeOperations.pzero prec emax).
Notation pinf := (IeeeOperations.pinf prec emax).
Notation fneg := (IeeeOperations.neg prec emax nan_opp).
Local Notation S4 x := (x prec emax _ _ nan_plus nan_minus nan_abs min_nl max_nl min_ok max_ok) (only parsing).

(* (t, +0, ..., +0) is a bound of t, for a finite t. *)
Lemma bound_num : forall (t : float) n, finite t ->
  upward_bound_k (t :: repeat pzero n) /\ xval_k (t :: repeat pzero n) = XFin (val t).
Proof.
intros t n F.
assert (M : map (fun a : float => if negb (Rlt_bool (Rabs (val t)) Om) then pzero else a) (repeat pzero n)
            = repeat pzero n).
{ clear. induction n as [|n IH]; [reflexivity|]. cbn [repeat map]. rewrite IH.
  destruct (negb _); reflexivity. }
destruct (S4 IeeeUpward4SumSteps.specials_k (val t) t (repeat pzero n) _ F
            (S4 IeeeUpwardKSumNet.fins_zeros n) (S4 IeeeUpwardKSumNet.nps_zeros n)
            ltac:(rewrite (S4 IeeeUpwardKSumNet.vk_cons), (S4 IeeeUpwardKSumNet.vk_zeros); lra)
            (fun _ => S4 IeeeUpwardKSumNet.ru_pairs_zeros t n) eq_refl) as [B _].
rewrite M in B. split; [exact B|].
rewrite (xval_k_fin prec emax t _ F), (S4 IeeeUpwardKSumNet.vk_cons), (S4 IeeeUpwardKSumNet.vk_zeros). f_equal. ring.
Qed.

Lemma zeros_true : forall (l : list float), Forall (fun a => zero a) (map (fun _ => pzero) l).
Proof. induction l; constructor; [exists false; reflexivity|assumption]. Qed.

(* As proofs/theories/IeeeUpward4Sum.v (nf_finite, nf_nonfinite): the test of a t not finite. *)
Lemma nf_finite : forall t : float, finite t ->
  negb (IeeeOperations.lt prec emax (IeeeOperations.abs prec emax nan_abs t) pinf) = false.
Proof.
intros t F. rewrite (lt_xval prec emax), (xval_abs prec emax nan_abs), (upward_xval_finite prec emax t F).
reflexivity.
Qed.

Lemma nf_nonfinite : forall t : float, ~ finite t ->
  negb (IeeeOperations.lt prec emax (IeeeOperations.abs prec emax nan_abs t) pinf) = true.
Proof.
intros t F. rewrite (lt_xval prec emax), (xval_abs prec emax nan_abs).
destruct (upward_xval_cases prec emax t) as [[_ V]|[[s [_ V]]|[K _]]]; [rewrite V; reflexivity| |elim (F K)].
rewrite V. destruct s; reflexivity.
Qed.

End Num.

Lemma empty_of_lanes_k : forall (prec emax : Z) (zu zn : binary_float prec emax) zus zns,
  nan zu /\ Forall (fun a => zero a) zus -> nan zn /\ Forall (fun a => zero a) zns ->
  upward_empty_k (zu :: zus) (zn :: zns).
Proof.
intros prec emax zu zn zus zns [Nu Zu] [Nn Zn]. split; [exact Nu|]. split; [exact Nn|].
split; eapply Forall_impl; try eassumption; intros a Z; right; exact Z.
Qed.

Theorem upward_add_num_k_correct : upward_add_num_k_spec.
Proof.
intros prec emax Hp He nan_plus nan_minus nan_opp nan_abs min_nl max_nl Hmin Hmax k XU XN t
  Hk LXU LXN CX.
unfold UpwardKModel.upward_add_num_k. cbv zeta. rewrite LXU.
rewrite (IeeeUpwardKSum.upward_add_k_lanes prec emax nan_plus nan_minus nan_abs min_nl max_nl Hmin Hmax).
set (tu := t :: repeat (IeeeOperations.pzero prec emax) (Nat.pred k)).
set (tn := IeeeOperations.neg prec emax nan_opp t :: repeat (IeeeOperations.pzero prec emax) (Nat.pred k)).
assert (Ltu : length tu = k) by (unfold tu; cbn [length]; rewrite repeat_length; lia).
assert (Ltn : length tn = k) by (unfold tn; cbn [length]; rewrite repeat_length; lia).
destruct (IeeeUpwardKSum.add_lane_ok prec emax nan_plus nan_minus nan_abs min_nl max_nl Hmin Hmax XU tu
            ltac:(lia) ltac:(lia)) as [LU [NU BU]].
destruct (IeeeUpwardKSum.add_lane_ok prec emax nan_plus nan_minus nan_abs min_nl max_nl Hmin Hmax XN tn
            ltac:(lia) ltac:(lia)) as [LN [NN BN]].
revert LU NU BU LN NN BN.
generalize (UpwardKModel.add_lane prec emax nan_plus nan_minus nan_abs min_nl max_nl XU tu)
           (UpwardKModel.add_lane prec emax nan_plus nan_minus nan_abs min_nl max_nl XN tn).
intros ZU ZN LU NU BU LN NN BN.
destruct XU as [|xu xus]; [cbn in LXU; lia|]. destruct XN as [|xn xns]; [cbn in LXN; lia|].
destruct ZU as [|zu zus]; [cbn in LU; lia|]. destruct ZN as [|zn zns]; [cbn in LN; lia|].
cbv beta iota zeta. cbn [hd] in *.
destruct (is_finite prec emax t) eqn:Ft.
- (* a finite t: x + (t, 0, ...) and (-t, 0, ...), lane by lane *)
  assert (FT : finite t) by exact Ft.
  rewrite (nf_finite prec emax nan_plus nan_minus nan_opp nan_abs min_nl max_nl Hmin Hmax t FT). cbv beta iota. rewrite !map_id.
  set (nt := IeeeOperations.neg prec emax nan_opp t) in *.
  assert (Xn : xval nt = XFin (- val t)).
  { unfold nt. rewrite (xval_neg prec emax nan_opp), (upward_xval_finite prec emax t FT).
    reflexivity. }
  destruct (upward_xval_real prec emax nt _ Xn) as [FN VN].
  destruct (bound_num prec emax nan_plus nan_minus nan_opp nan_abs min_nl max_nl Hmin Hmax t (Nat.pred k) FT) as [Btu Etu].
  destruct (bound_num prec emax nan_plus nan_minus nan_opp nan_abs min_nl max_nl Hmin Hmax nt (Nat.pred k) FN) as [Btn Etn].
  split; [cbn [length] in *; lia|]. split; [cbn [length] in *; lia|].
  apply (upwardk_number_facts prec emax Rplus xu xn t zu zn xus xns zus zns
           (xadd (xopp (xval_k (xn :: xns))) (xval t)) (xadd (xval_k (xu :: xus)) (xval t)) CX).
  + intros [Nu [Nn _]].
    exact (empty_of_lanes_k prec emax _ _ _ _ (NU (or_introl Nu)) (NN (or_introl Nn))).
  + intros NX. pose proof NX as [Bxu [Bxn _]].
    destruct (upwardk_range_add_num prec emax xu xn t _ _ NX FT) as [L U].
    destruct (BU Bxu Btu) as [Bu Lu]. destruct (BN Bxn Btn) as [Bn Ln].
    assert (Etu' : xval_k tu = XFin (val t)) by exact Etu.
    assert (Etn' : xval_k tn = XFin (- val t)) by (rewrite <- VN; exact Etn).
    rewrite Etu' in Lu. rewrite Etn' in Ln.
    split; [exact L|split; [exact U|split; [exact Bu|split; [exact Bn|split]]]].
    * rewrite (upward_xval_finite prec emax t FT).
      replace (XFin (val t)) with (xopp (XFin (- val t)))
        by (cbn [xopp]; rewrite Ropp_involutive; reflexivity).
      rewrite xadd_opp. apply xle_opp. exact Ln.
    * rewrite (upward_xval_finite prec emax t FT). exact Lu.
- (* t infinite or a NaN: x + the whole line, +infinity on both lanes (a NaN for an empty x) *)
  assert (NF : ~ finite t) by (unfold finite; rewrite Ft; discriminate).
  rewrite (nf_nonfinite prec emax nan_plus nan_minus nan_opp nan_abs min_nl max_nl Hmin Hmax t NF). cbv beta iota.
  split; [cbn [length] in *; rewrite length_map; lia|].
  split; [cbn [length] in *; rewrite length_map; lia|].
  apply (upwardk_number_facts prec emax Rplus xu xn t _ _ xus xns _ _ (XInf true) (XInf false) CX).
  + intros [Nu [Nn _]].
    split; [apply add_ru_nan_l; exact Nu|].
    split; [apply add_ru_nan_l; exact Nn|].
    split; eapply Forall_impl; try apply (zeros_true prec emax nan_plus nan_minus nan_opp nan_abs min_nl max_nl Hmin Hmax); intros a Z; right; exact Z.
  + intros NX. destruct (upwardk_range_add_whole prec emax xu xn t _ _ NX NF) as [L U].
    pose proof NX as [Bxu [Bxn _]].
    assert (Pu : IeeeUpwardOperations.add_ru prec emax nan_plus xu (IeeeOperations.pinf prec emax) =
                 IeeeOperations.pinf prec emax).
    { apply (IeeeUpward4SumLane.add_ru_pinf_r prec emax nan_plus nan_minus nan_abs min_nl max_nl Hmin Hmax);
        [reflexivity
        |exact (IeeeUpward4SumLane.bound_k_not_nan prec emax nan_plus nan_minus nan_abs min_nl max_nl Hmin Hmax _ _ Bxu)
        |exact (IeeeUpward4SumLane.bound_k_not_ninf prec emax nan_plus nan_minus nan_abs min_nl max_nl Hmin Hmax _ _ Bxu)]. }
    assert (Pn : IeeeUpwardOperations.add_ru prec emax nan_plus xn (IeeeOperations.pinf prec emax) =
                 IeeeOperations.pinf prec emax).
    { apply (IeeeUpward4SumLane.add_ru_pinf_r prec emax nan_plus nan_minus nan_abs min_nl max_nl Hmin Hmax);
        [reflexivity
        |exact (IeeeUpward4SumLane.bound_k_not_nan prec emax nan_plus nan_minus nan_abs min_nl max_nl Hmin Hmax _ _ Bxn)
        |exact (IeeeUpward4SumLane.bound_k_not_ninf prec emax nan_plus nan_minus nan_abs min_nl max_nl Hmin Hmax _ _ Bxn)]. }
    rewrite Pu, Pn.
    split; [exact L|split; [exact U|]].
    split; [right; split; [reflexivity|apply (zeros_true prec emax nan_plus nan_minus nan_opp nan_abs min_nl max_nl Hmin Hmax)]|].
    split; [right; split; [reflexivity|apply (zeros_true prec emax nan_plus nan_minus nan_opp nan_abs min_nl max_nl Hmin Hmax)]|].
    split; reflexivity.
Qed.
