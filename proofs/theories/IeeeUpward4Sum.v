(* The four-limb sums in the IEEE model: upward_add_4_correct, upward_sub_4_correct,
   upward_width_4_correct, upward_radius_4_correct and upward_add_num_4_correct
   (docs/developer/design/upward-k.md, "The IEEE layer at four limbs"), for every precision and
   every emax.

   The lanes of each function after the walk are those of IeeeUpward4SumWalk.v; the width and the
   radius call upward_add_4 on (x, (xn, xu)) and take the head of its upper lane, which is at
   least the width (the head of a bound is at least its value), and the radius multiplies it by
   up(1/2), at least 1/2 for every precision (up_half_4). The statements' four conclusions come
   from IeeeUpwardKFacts.v (upwardk_binary_facts, upwardk_number_facts) with the exact ranges of
   IeeeInterval1.v, as at two limbs (IeeeUpward2Sum.v). *)
From Stdlib Require Import Reals ZArith List Bool Lia Lra.
From Flocq Require Import Core Binary.
From Kairn Require Import IeeeVocabulary IeeeIntervalVocabulary IeeeInterval1 IeeeDirected IeeeExt.
From Kairn Require Import IeeeUpwardVocabulary IeeeUpwardVocabulary2 IeeeUpwardVocabularyK.
From Kairn Require Import IeeeUpwardOps Ulet IeeeUpwardKFacts IeeeUpward4SumWalk.
From Kairn Require IeeeOps IeeeOperations IeeeUpwardOperations IeeeUpwardOps2.
From Kairn.Gen Require Import Upward4Statements.
From Kairn.Gen Require Upward4Model.
Import ListNotations.
Open Scope R_scope.

(** * Facts on the results *)

Lemma rle_bool_inv : forall x y : R, Rle_bool x y = true -> x <= y.
Proof.
intros x y E. revert E. destruct (Rle_bool_spec x y) as [H|H]; intros E; [exact H|discriminate E].
Qed.

Section Facts.
Variable prec emax : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.
Context {prec_lt_emax_ : BinarySingleNaN.Prec_lt_emax prec emax}.
Notation float := (binary_float prec emax).
Notation nan_of := {x : float | is_nan prec emax x = true}.
Notation pinf := (IeeeOperations.pinf prec emax).

Lemma empty_of_lanes :
  forall zu0 zu1 zu2 zu3 zn0 zn1 zn2 zn3 : float,
  nan zu0 /\ zero zu1 /\ zero zu2 /\ zero zu3 -> nan zn0 /\ zero zn1 /\ zero zn2 /\ zero zn3 ->
  upward_empty_k [zu0; zu1; zu2; zu3] [zn0; zn1; zn2; zn3].
Proof.
intros zu0 zu1 zu2 zu3 zn0 zn1 zn2 zn3 [N0 [Z1 [Z2 Z3]]] [M0 [W1 [W2 W3]]].
split; [exact N0|]. split; [exact M0|].
split; (constructor; [right; assumption|constructor; [right; assumption|constructor; [right; assumption|constructor]]]).
Qed.

Lemma pinf_zeros_bound :
  forall z1 z2 z3 : float, zero z1 -> zero z2 -> zero z3 -> upward_bound_k [pinf; z1; z2; z3].
Proof.
intros z1 z2 z3 Z1 Z2 Z3. right. split; [reflexivity|].
constructor; [exact Z1|constructor; [exact Z2|constructor; [exact Z3|constructor]]].
Qed.

(* A bound of an operand that is not bounded is +infinity: so is the bound of a sum above it. *)
Lemma unbounded_head :
  forall (x0 y0 z0 : float) xs ys zs,
  upward_bound_k (x0 :: xs) -> upward_bound_k (y0 :: ys) -> ~ (finite x0 /\ finite y0) ->
  upward_bound_k (z0 :: zs) ->
  xle (xadd (xval_k (x0 :: xs)) (xval_k (y0 :: ys))) (xval_k (z0 :: zs)) = true ->
  z0 = infinity prec emax false.
Proof.
intros x0 y0 z0 xs ys zs Bx By NB Bz L.
assert (A : xadd (xval_k (x0 :: xs)) (xval_k (y0 :: ys)) = XInf false).
{ destruct (upward_bound_k_cases prec emax x0 xs Bx) as [[Ux [Ex _]]|[_ [_ [Ex _]]]];
    destruct (upward_bound_k_cases prec emax y0 ys By) as [[Uy [Ey _]]|[_ [_ [Ey _]]]];
    rewrite Ex, Ey; try reflexivity.
  exfalso. apply NB.
  split; [exact (proj1 (upper_exp_finite prec emax _ _ Ux))|exact (proj1 (upper_exp_finite prec emax _ _ Uy))]. }
rewrite A in L.
destruct (upward_bound_k_cases prec emax z0 zs Bz) as [[_ [Ez _]]|[E _]]; [|exact E].
rewrite Ez in L. discriminate L.
Qed.

(* The select on a number t that is not finite. *)
Lemma nf_finite :
  forall (nan_abs : float -> nan_of) (t : float), finite t ->
  negb (IeeeOperations.lt prec emax (IeeeOperations.abs prec emax nan_abs t) pinf) = false.
Proof.
intros nan_abs t F. rewrite (lt_xval prec emax), (xval_abs prec emax nan_abs), (upward_xval_finite prec emax t F).
reflexivity.
Qed.

Lemma nf_nonfinite :
  forall (nan_abs : float -> nan_of) (t : float), ~ finite t ->
  negb (IeeeOperations.lt prec emax (IeeeOperations.abs prec emax nan_abs t) pinf) = true.
Proof.
intros nan_abs t F. rewrite (lt_xval prec emax), (xval_abs prec emax nan_abs).
destruct (upward_xval_cases prec emax t) as [[_ V]|[[s [_ V]]|[K _]]]; [rewrite V; reflexivity| |elim (F K)].
rewrite V. destruct s; reflexivity.
Qed.

(* up(1/2): finite, at least 1/2. *)
Lemma up_half_4 :
  finite (Upward4Model.up_half prec emax) /\ 1 / 2 <= val (Upward4Model.up_half prec emax).
Proof.
assert (He' : (prec < emax)%Z) by exact prec_lt_emax_.
assert (Hp' : (0 < prec)%Z) by exact prec_gt_0_.
assert (F1 : generic_format radix2 (FLT_exp (3 - emax - prec) prec) 1).
{ change 1 with (bpow radix2 0). apply generic_format_bpow. unfold FLT_exp. apply Z.max_lub; lia. }
assert (L1 : 1 < bpow radix2 emax) by (change 1 with (bpow radix2 0); apply bpow_lt; lia).
destruct (IeeeOps.const_of_RU prec emax (1 / 2) 1 ltac:(lra) ltac:(lra) F1 L1) as [Fh [Vh _]].
unfold Upward4Model.up_half. split; [exact Fh|]. unfold val. rewrite Vh.
destruct (round_UP_pt radix2 (FLT_exp (3 - emax - prec) prec) (1 / 2)) as [_ [G _]]. exact G.
Qed.

End Facts.

(** * The statements *)

Theorem upward_add_4_correct : upward_add_4_spec.
Proof.
intros prec emax Hp He nan_plus nan_minus nan_abs min_nl max_nl Hmin Hmax
  xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 yu0 yu1 yu2 yu3 yn0 yn1 yn2 yn3 CX CY.
generalize (upward_add_4_lanes prec emax nan_plus nan_minus nan_abs min_nl max_nl Hmin Hmax
              xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 yu0 yu1 yu2 yu3 yn0 yn1 yn2 yn3 _ eq_refl).
destruct (Upward4Model.upward_add_4 prec emax nan_plus nan_minus nan_abs min_nl max_nl
            xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 yu0 yu1 yu2 yu3 yn0 yn1 yn2 yn3)
  as [[[[[[[zu0 zu1] zu2] zu3] zn0] zn1] zn2] zn3].
intros [[NU BU] [NN BN]]. cbv beta iota zeta.
apply (upwardk_binary_facts prec emax Rplus xu0 xn0 yu0 yn0 zu0 zn0
         [xu1; xu2; xu3] [xn1; xn2; xn3] [yu1; yu2; yu3] [yn1; yn2; yn3] [zu1; zu2; zu3] [zn1; zn2; zn3]
         (xadd (xopp (xval_k [xn0; xn1; xn2; xn3])) (xopp (xval_k [yn0; yn1; yn2; yn3])))
         (xadd (xval_k [xu0; xu1; xu2; xu3]) (xval_k [yu0; yu1; yu2; yu3])) CX CY).
- (* an empty operand: NaN heads, later limbs zeros *)
  intros EXY.
  assert (Nu : nan xu0 \/ nan yu0) by (destruct EXY as [[N _]|[N _]]; [left|right]; exact N).
  assert (Nn : nan xn0 \/ nan yn0) by (destruct EXY as [[_ [N _]]|[_ [N _]]]; [left|right]; exact N).
  exact (empty_of_lanes prec emax _ _ _ _ _ _ _ _ (NU Nu) (NN Nn)).
- (* nonempty operands: each lane a bound above the exact bound on its side *)
  intros NX NY. pose proof NX as [Bxu [Bxn Xx]]. pose proof NY as [Byu [Byn Xy]].
  destruct (BU Bxu Byu) as [Bu Lu]. destruct (BN Bxn Byn) as [Bn Ln].
  split; [exact (range_add_lower _ _ _ _ Xx Xy)|].
  split; [exact (range_add_upper _ _ _ _ Xx Xy)|].
  split; [exact Bu|split; [exact Bn|split; [|exact Lu]]].
  rewrite xadd_opp. apply xle_opp. exact Ln.
Qed.

Theorem upward_sub_4_correct : upward_sub_4_spec.
Proof.
intros prec emax Hp He nan_plus nan_minus nan_abs min_nl max_nl Hmin Hmax
  xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 yu0 yu1 yu2 yu3 yn0 yn1 yn2 yn3 CX CY.
generalize (upward_sub_4_lanes prec emax nan_plus nan_minus nan_abs min_nl max_nl Hmin Hmax
              xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 yu0 yu1 yu2 yu3 yn0 yn1 yn2 yn3 _ eq_refl).
destruct (Upward4Model.upward_sub_4 prec emax nan_plus nan_minus nan_abs min_nl max_nl
            xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 yu0 yu1 yu2 yu3 yn0 yn1 yn2 yn3)
  as [[[[[[[zu0 zu1] zu2] zu3] zn0] zn1] zn2] zn3].
intros [[NU BU] [NN BN]]. cbv beta iota zeta.
apply (upwardk_binary_facts prec emax Rminus xu0 xn0 yu0 yn0 zu0 zn0
         [xu1; xu2; xu3] [xn1; xn2; xn3] [yu1; yu2; yu3] [yn1; yn2; yn3] [zu1; zu2; zu3] [zn1; zn2; zn3]
         (xadd (xopp (xval_k [xn0; xn1; xn2; xn3])) (xopp (xval_k [yu0; yu1; yu2; yu3])))
         (xadd (xval_k [xu0; xu1; xu2; xu3]) (xval_k [yn0; yn1; yn2; yn3])) CX CY).
- intros EXY.
  assert (Nu : nan xu0 \/ nan yn0) by (destruct EXY as [[N _]|[_ [N _]]]; [left|right]; exact N).
  assert (Nn : nan xn0 \/ nan yu0) by (destruct EXY as [[_ [N _]]|[N _]]; [left|right]; exact N).
  exact (empty_of_lanes prec emax _ _ _ _ _ _ _ _ (NU Nu) (NN Nn)).
- intros NX NY. pose proof NX as [Bxu [Bxn Xx]]. pose proof NY as [Byu [Byn Xy]].
  destruct (BU Bxu Byn) as [Bu Lu]. destruct (BN Bxn Byu) as [Bn Ln].
  split; [exact (range_sub_lower _ _ _ _ Xx Xy)|].
  split; [generalize (range_sub_upper _ _ _ _ Xx Xy); rewrite xopp_involutive; intros K; exact K|].
  split; [exact Bu|split; [exact Bn|split; [|exact Lu]]].
  rewrite xadd_opp. apply xle_opp. exact Ln.
Qed.

Theorem upward_width_4_correct : upward_width_4_spec.
Proof.
intros prec emax Hp He nan_plus nan_minus nan_abs min_nl max_nl Hmin Hmax
  xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 CX.
cbv zeta. cbv beta delta [Upward4Model.upward_width_4 ulet].
generalize (upward_add_4_lanes prec emax nan_plus nan_minus nan_abs min_nl max_nl Hmin Hmax
              xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 xn0 xn1 xn2 xn3 xu0 xu1 xu2 xu3 _ eq_refl).
destruct (Upward4Model.upward_add_4 prec emax nan_plus nan_minus nan_abs min_nl max_nl
            xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 xn0 xn1 xn2 xn3 xu0 xu1 xu2 xu3)
  as [[[[[[[wu0 wu1] wu2] wu3] wn0] wn1] wn2] wn3].
intros [[NU BU] _]. cbv beta iota.
split; [|split].
- intros [Nu _]. exact (proj1 (NU (or_introl Nu))).
- intros [Bxu [Bxn _]] NB. destruct (BU Bxu Bxn) as [Bw Lw].
  exact (unbounded_head prec emax xu0 xn0 wu0 _ _ _ Bxu Bxn NB Bw Lw).
- intros [Bxu [Bxn _]] [Fu Fn]. cbv zeta. destruct (BU Bxu Bxn) as [Bw Lw].
  rewrite (xval_k_fin prec emax _ _ Fu), (xval_k_fin prec emax _ _ Fn) in Lw. cbn [xadd] in Lw.
  exact (xle_trans _ _ _ Lw (upward_bound_k_head_le prec emax _ _ Bw)).
Qed.

Theorem upward_radius_4_correct : upward_radius_4_spec.
Proof.
intros prec emax Hp He nan_plus nan_minus nan_mult nan_abs min_nl max_nl Hmin Hmax
  xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 CX.
cbv zeta. cbv beta delta [Upward4Model.upward_radius_4 ulet].
generalize (upward_add_4_lanes prec emax nan_plus nan_minus nan_abs min_nl max_nl Hmin Hmax
              xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 xn0 xn1 xn2 xn3 xu0 xu1 xu2 xu3 _ eq_refl).
destruct (Upward4Model.upward_add_4 prec emax nan_plus nan_minus nan_abs min_nl max_nl
            xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 xn0 xn1 xn2 xn3 xu0 xu1 xu2 xu3)
  as [[[[[[[wu0 wu1] wu2] wu3] wn0] wn1] wn2] wn3].
intros [[NU BU] _]. cbv beta iota.
destruct (up_half_4 prec emax) as [Fh Vh].
set (h := Upward4Model.up_half prec emax) in *.
(* +infinity times up(1/2) *)
assert (Ei : IeeeUpwardOperations.mul_ru prec emax nan_mult (infinity prec emax false) h
             = infinity prec emax false).
{ apply (upward_xval_inf prec emax).
  rewrite (mul_ru_xval prec emax nan_mult), (upward_xval_finite prec emax h Fh).
  change (xval (infinity prec emax false)) with (XInf false). cbn [xmul].
  rewrite Req_bool_false by (intros K; lra). rewrite Rlt_bool_false by lra. reflexivity. }
split; [|split].
- intros [Nu _]. apply (mul_ru_nan_l prec emax nan_mult). exact (proj1 (NU (or_introl Nu))).
- intros [Bxu [Bxn _]] NB. destruct (BU Bxu Bxn) as [Bw Lw].
  rewrite (unbounded_head prec emax xu0 xn0 wu0 _ _ _ Bxu Bxn NB Bw Lw). exact Ei.
- intros [Bxu [Bxn Xx]] [Fu Fn]. cbv zeta. destruct (BU Bxu Bxn) as [Bw Lw].
  rewrite (xval_k_fin prec emax _ _ Fu), (xval_k_fin prec emax _ _ Fn) in Lw, Xx. cbn [xadd] in Lw.
  assert (W0 : 0 <= val_k [xu0; xu1; xu2; xu3] + val_k [xn0; xn1; xn2; xn3]).
  { destruct Xx as [K _]. cbn [xopp xle] in K. apply rle_bool_inv in K. lra. }
  destruct (upward_bound_k_cases prec emax wu0 [wu1; wu2; wu3] Bw) as [[Uw [Ew _]]|[Ew _]].
  2:{ rewrite Ew, Ei. reflexivity. }
  rewrite Ew in Lw. cbn [xle] in Lw. apply rle_bool_inv in Lw.
  assert (Hw := upper_exp_le_head prec emax _ _ Uw).
  destruct (upper_exp_finite prec emax _ _ Uw) as [Fw _].
  destruct (IeeeUpwardOps2.mul_ru_chain prec emax nan_mult wu0 h Fw Fh) as [_ C].
  destruct (proj1 (IeeeUpwardOps2.upper_of_iff prec emax _ _) C) as [E|[Fr Lr]].
  + rewrite E. reflexivity.
  + rewrite (upward_xval_finite prec emax _ Fr). cbn [xle]. apply Rle_bool_true.
    assert (P : 0 <= val wu0) by lra.
    assert (M : val wu0 * (1 / 2) <= val wu0 * val h) by (apply Rmult_le_compat_l; lra).
    lra.
Qed.

Theorem upward_add_num_4_correct : upward_add_num_4_spec.
Proof.
intros prec emax Hp He nan_plus nan_minus nan_opp nan_abs min_nl max_nl Hmin Hmax
  xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 t CX.
generalize (upward_add_num_4_lanes prec emax nan_plus nan_minus nan_opp nan_abs min_nl max_nl Hmin Hmax
              xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 t _ eq_refl).
cbv zeta.
destruct (Upward4Model.upward_add_num_4 prec emax nan_plus nan_minus nan_opp nan_abs min_nl max_nl
            xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 t)
  as [[[[[[[zu0 zu1] zu2] zu3] zn0] zn1] zn2] zn3].
intros [[NU [IU BU]] [NN [IN BN]]]. cbv beta iota zeta.
destruct (is_finite prec emax t) eqn:Ft.
- (* a finite t: x + [t, t], lane by lane *)
  assert (FT : finite t) by exact Ft.
  rewrite (nf_finite prec emax nan_abs t FT) in BU, BN.
  set (nt := IeeeOperations.neg prec emax nan_opp t) in *.
  assert (Xn : xval nt = XFin (- val t)).
  { unfold nt. rewrite (xval_neg prec emax nan_opp), (upward_xval_finite prec emax t FT).
    reflexivity. }
  destruct (upward_xval_real prec emax nt _ Xn) as [FN VN].
  apply (upwardk_number_facts prec emax Rplus xu0 xn0 t zu0 zn0
           [xu1; xu2; xu3] [xn1; xn2; xn3] [zu1; zu2; zu3] [zn1; zn2; zn3]
           (xadd (xopp (xval_k [xn0; xn1; xn2; xn3])) (xval t)) (xadd (xval_k [xu0; xu1; xu2; xu3]) (xval t))
           CX).
  + intros [Nu [Nn _]]. exact (empty_of_lanes prec emax _ _ _ _ _ _ _ _ (NU Nu) (NN Nn)).
  + intros NX. pose proof NX as [Bxu [Bxn _]].
    destruct (upwardk_range_add_num prec emax xu0 xn0 t _ _ NX FT) as [L U].
    destruct (BU eq_refl FT Bxu) as [Bu Lu]. destruct (BN eq_refl FN Bxn) as [Bn Ln].
    split; [exact L|split; [exact U|split; [exact Bu|split; [exact Bn|split]]]].
    * rewrite Xn in Ln. rewrite (upward_xval_finite prec emax t FT).
      replace (XFin (val t)) with (xopp (XFin (- val t)))
        by (cbn [xopp]; rewrite Ropp_involutive; reflexivity).
      rewrite xadd_opp. apply xle_opp. exact Ln.
    * exact Lu.
- (* t infinite or a NaN: x + the whole line, +infinity on both lanes *)
  assert (NF : ~ finite t) by (unfold finite; rewrite Ft; discriminate).
  rewrite (nf_nonfinite prec emax nan_abs t NF) in IU, IN.
  apply (upwardk_number_facts prec emax Rplus xu0 xn0 t zu0 zn0
           [xu1; xu2; xu3] [xn1; xn2; xn3] [zu1; zu2; zu3] [zn1; zn2; zn3] (XInf true) (XInf false) CX).
  + intros [Nu [Nn _]]. exact (empty_of_lanes prec emax _ _ _ _ _ _ _ _ (NU Nu) (NN Nn)).
  + intros NX. destruct (upwardk_range_add_whole prec emax xu0 xn0 t _ _ NX NF) as [L U].
    pose proof NX as [Bxu [Bxn _]].
    destruct (IU eq_refl Bxu) as [Eu [Z1 [Z2 Z3]]]. destruct (IN eq_refl Bxn) as [En [W1 [W2 W3]]].
    subst zu0 zn0.
    split; [exact L|split; [exact U|]].
    split; [exact (pinf_zeros_bound prec emax _ _ _ Z1 Z2 Z3)|].
    split; [exact (pinf_zeros_bound prec emax _ _ _ W1 W2 W3)|].
    split; reflexivity.
Qed.
