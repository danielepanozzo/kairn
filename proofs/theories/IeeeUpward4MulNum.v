(* The product of a state of four limbs of the round-up interval and a number, upward_mul_num_4
   (gen/kernels/upward_mul_num_4.kernel; docs/developer/design/upward-k.md, "The products: the
   sums' direct argument"), in the IEEE model: the theorem of its generated statement,
   upward_mul_num_4_correct, at every precision.

   The walk (IeeeUpward4MulNumWalk.upward_mul_num_4_parts) gives the result in pieces: lane 0
   multiplies the upper bound of x by |t|, lane 1 the lower bound, the two exchanged for t < 0; the
   test ok of the two leading products chooses between the lanes and the slow path. Here:
   - on ok: both leading products are finite, so |t| and both heads of x are; x is then nonempty
     with two upper expansions as bounds, whose limbs after the head are at most 0, which is what
     the lane lemma asks (IeeeUpward4MulNumLane.num4_lane_full); the lanes are above x t and above
     -(x t) on all of x (num_lanes), and the four conclusions follow (num_bounds, the shared lemma
     IeeeUpwardKFacts.upwardk_arith_facts with only the bounds of the range it uses);
   - otherwise the result is the slow path's, on x and t padded to a state (number_state_4, as
     IeeeUpward2MulNumSpecial.number_state at two limbs), whose theorem
     (IeeeUpward4MulSpecial.upward_mul_special_4_correct) gives the statement.

   The helpers of IeeeUpward4Mul.v used here do not depend on its sign test; they are taken with
   the IEEE comparison with +0 (IeeeUpwardOperations.le0_cmp, sign_ok by IeeeUpwardBits). *)
From Stdlib Require Import Reals ZArith List Bool Lia Lra Psatz.
From Flocq Require Import Core Binary.
From Kairn Require Import IeeeVocabulary IeeeIntervalVocabulary IeeeInterval1 IeeeDirected IeeeExt.
From Kairn Require Import IeeeUpwardVocabulary IeeeUpwardVocabulary2 IeeeUpwardVocabularyK.
From Kairn Require Import IeeeUpwardExact IeeeUpwardKFacts IeeeUpward2Facts.
From Kairn Require IeeeOperations IeeeUpwardOperations IeeeOps IeeeUpwardBits.
From Kairn Require IeeeUpward4MulWalk IeeeUpward4MulNumWalk IeeeUpward4MulSpecial IeeeUpward4Mul.
From Kairn.Gen Require Import Upward4Statements.
From Kairn.Gen Require Upward4Model.
Import ListNotations.
Open Scope R_scope.

Section MulNum4.
Variable prec emax : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.
Context {prec_lt_emax_ : BinarySingleNaN.Prec_lt_emax prec emax}.

Notation float := (binary_float prec emax).
Notation nan_of := {x : float | is_nan prec emax x = true}.
Variable nan_plus nan_minus nan_mult : float -> float -> nan_of.
Variable nan_fma : float -> float -> float -> nan_of.
Variable nan_opp nan_abs : float -> nan_of.
Variable nan_const : nan_of.
Variable min_nl max_nl : float -> float -> float.
Hypothesis min_ok : IeeeUpwardOperations.min_nl_ok prec emax min_nl.
Hypothesis max_ok : IeeeUpwardOperations.max_nl_ok prec emax max_nl.
Local Set Default Proof Using "All".

Notation Om := (omega prec emax).
Notation xv := (@xval prec emax).
Notation pzero := (IeeeOperations.pzero prec emax).
Notation pinf := (IeeeOperations.pinf prec emax).
Notation fneg := (IeeeOperations.neg prec emax nan_opp).
Notation fabs := (IeeeOperations.abs prec emax nan_abs).
Notation flt := (IeeeOperations.lt prec emax).
Notation feq := (IeeeOperations.eq prec emax).
Notation tot := (IeeeUpward4MulWalk.tot prec emax).

(* The helpers of the product's proof, with the IEEE comparison with +0 as the sign test. *)
Local Notation le0c := (IeeeUpwardOperations.le0_cmp prec emax).
Local Notation le0c_ok := (IeeeUpwardBits.le0_cmp_ok prec emax).
Local Notation xval_tot := (IeeeUpward4Mul.xval_tot prec emax nan_plus nan_minus nan_mult
  nan_fma nan_opp nan_abs nan_const min_nl max_nl min_ok max_ok le0c le0c_ok).
Local Notation rle_inv := (IeeeUpward4Mul.rle_inv prec emax nan_plus nan_minus nan_mult
  nan_fma nan_opp nan_abs nan_const min_nl max_nl min_ok max_ok le0c le0c_ok).
Local Notation small_fin := (IeeeUpward4Mul.small_fin prec emax nan_plus nan_minus nan_mult
  nan_fma nan_opp nan_abs nan_const min_nl max_nl min_ok max_ok le0c le0c_ok).
Local Notation exp4_of := (IeeeUpward4Mul.exp4_of prec emax nan_plus nan_minus nan_mult
  nan_fma nan_opp nan_abs nan_const min_nl max_nl min_ok max_ok le0c le0c_ok).
Local Notation state_exps := (IeeeUpward4Mul.state_exps prec emax nan_plus nan_minus nan_mult
  nan_fma nan_opp nan_abs nan_const min_nl max_nl min_ok max_ok le0c le0c_ok).
Local Notation nonempty_le := (IeeeUpward4Mul.nonempty_le prec emax nan_plus nan_minus nan_mult
  nan_fma nan_opp nan_abs nan_const min_nl max_nl min_ok max_ok le0c le0c_ok).

(** * The number padded to a state *)

(* The number t of the slow path padded as the listing does it: (t, +0, +0, +0) and
   (-t, +0, +0, +0) for a finite t (+0 for -t when t is a zero), (+inf, +0, +0, +0) twice, the
   whole line, otherwise: a nonempty state that has every member of in_number_1 t. *)
Lemma number_state_4 :
  forall t : float,
  let tu := if flt (fabs t) pinf then t else pinf in
  let tn := if flt (fabs t) pinf then (if feq t pzero then pzero else fneg t) else pinf in
  upward_nonempty_k [tu; pzero; pzero; pzero] [tn; pzero; pzero; pzero] /\
  (forall s : R, in_number_1 t s -> in_upward_k [tu; pzero; pzero; pzero] [tn; pzero; pzero; pzero] s).
Proof.
intros t tu tn. unfold tu, tn. clear tu tn.
assert (Z := upward2_pzero_zero prec emax).
assert (Zs : Forall (fun a => zero a) [pzero; pzero; pzero])
  by (constructor; [exact Z|constructor; [exact Z|constructor; [exact Z|constructor]]]).
rewrite (IeeeOps.lt_abs_pinf prec emax nan_abs t).
destruct (is_finite prec emax t) eqn:Ft.
- (* [t, t]: the bounds (t, +0, +0, +0) and (-t, +0, +0, +0) *)
  set (mt := if feq t pzero then pzero else fneg t).
  assert (Vt : xv t = XFin (val t)) by exact (upward_xval_finite prec emax t Ft).
  assert (Vm : xv mt = XFin (- val t)).
  { unfold mt. rewrite (eq_xval prec emax), Vt.
    change (xv pzero) with (XFin 0). cbn [xeq].
    destruct (Req_bool_spec (val t) 0) as [E|E].
    - change (xv pzero) with (XFin 0). rewrite E. f_equal. ring.
    - rewrite (xval_neg prec emax nan_opp), Vt. reflexivity. }
  destruct (upward_xval_real prec emax mt _ Vm) as [Fm _].
  assert (Em : val mt = - val t).
  { rewrite (upward_xval_finite prec emax mt Fm) in Vm. injection Vm as E. exact E. }
  assert (Bt : upward_bound_k [t; pzero; pzero; pzero])
    by (left; exact (upper_exp_zeros prec emax t _ Ft Zs)).
  assert (Bm : upward_bound_k [mt; pzero; pzero; pzero])
    by (left; exact (upper_exp_zeros prec emax mt _ Fm Zs)).
  assert (Xt : xval_k [t; pzero; pzero; pzero] = XFin (val t)).
  { rewrite (xval_k_fin prec emax _ _ Ft). f_equal. unfold val_k. cbn [fold_right].
    change (val pzero) with 0. ring. }
  assert (Xm : xopp (xval_k [mt; pzero; pzero; pzero]) = XFin (val t)).
  { rewrite (xval_k_fin prec emax _ _ Fm). cbn [xopp]. f_equal. unfold val_k. cbn [fold_right].
    change (val pzero) with 0. rewrite Em. ring. }
  split.
  + split; [exact Bt|split; [exact Bm|]]. rewrite Xt, Xm.
    split; [cbn; apply Rle_bool_true; apply Rle_refl|split; reflexivity].
  + intros s K. rewrite (K Ft). unfold in_upward_k, xmember. rewrite Xt, Xm.
    split; cbn; apply Rle_bool_true; apply Rle_refl.
- (* the whole line: (+inf, +0, +0, +0) twice *)
  assert (Bi : upward_bound_k [pinf; pzero; pzero; pzero]) by exact (upward_bound_k_inf prec emax _ Zs).
  assert (Xi : xval_k [pinf; pzero; pzero; pzero] = XInf false) by reflexivity.
  split.
  + split; [exact Bi|split; [exact Bi|]]. rewrite Xi.
    split; [reflexivity|split; reflexivity].
  + intros s _. unfold in_upward_k, xmember. rewrite Xi. split; reflexivity.
Qed.

(** * The fast path *)

Lemma num_sign :
  forall t : float, finite t ->
  (flt t pzero = true -> val t < 0) /\ (flt t pzero = false -> 0 <= val t).
Proof.
intros t F. rewrite (lt_xval prec emax), (upward_xval_finite prec emax t F).
change (xv pzero) with (XFin 0). cbn [xlt].
destruct (Rlt_bool_spec (val t) 0) as [L|L]; split; intros K; try discriminate K; lra.
Qed.

(* The members of a nonempty state with finite heads lie between its two values. *)
Lemma members_between :
  forall xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 : float, finite xu0 -> finite xn0 ->
  forall x : R, in_upward_k [xu0; xu1; xu2; xu3] [xn0; xn1; xn2; xn3] x ->
  - tot xn0 xn1 xn2 xn3 <= x <= tot xu0 xu1 xu2 xu3.
Proof.
intros xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 Fu Fn x [K1 K2].
rewrite (xval_tot _ _ _ _ Fn) in K1. rewrite (xval_tot _ _ _ _ Fu) in K2.
cbn [xopp xle] in K1, K2. apply rle_inv in K1. apply rle_inv in K2. lra.
Qed.

(* A nonempty state x, a nonempty set T, two bounds of the result, one above every x t and one
   whose negation is below every x t: the four conclusions (IeeeUpwardKFacts.upwardk_arith_facts
   uses only these bounds of the range). *)
Lemma num_bounds :
  forall (xu xn zu zn : float) (xus xns zus zns : list float) (T : R -> Prop) (VU VN : R),
  upward_nonempty_k (xu :: xus) (xn :: xns) -> (exists t0 : R, T t0) ->
  upward_bound_k (zu :: zus) -> upward_bound_k (zn :: zns) ->
  xle (XFin VU) (xval_k (zu :: zus)) = true -> xle (XFin VN) (xval_k (zn :: zns)) = true ->
  (forall x t' : R, in_upward_k (xu :: xus) (xn :: xns) x -> T t' -> - VN <= x * t' <= VU) ->
  upward_k (zu :: zus) (zn :: zns) /\
  (upward_empty_k (zu :: zus) (zn :: zns) <-> upward_empty_k (xu :: xus) (xn :: xns)) /\
  (forall x t' : R, in_upward_k (xu :: xus) (xn :: xns) x -> T t' ->
   in_upward_k (zu :: zus) (zn :: zns) (x * t')) /\
  (upward_bounded_k (zu :: zus) (zn :: zns) ->
   forall z : R, range_2 Rmult (in_upward_k (xu :: xus) (xn :: xns)) T z -> Rabs z <= Om).
Proof.
intros xu xn zu zn xus xns zus zns T VU VN NX [t0 Ht0] Bu Bn Lu Ln C.
assert (I3 : forall x t' : R, in_upward_k (xu :: xus) (xn :: xns) x -> T t' ->
             in_upward_k (zu :: zus) (zn :: zns) (x * t')).
{ intros x t' Hx Ht. destruct (C x t' Hx Ht) as [C1 C2]. split.
  - apply (xle_trans _ (XFin (- VN))).
    + change (XFin (- VN)) with (xopp (XFin VN)). apply xle_opp. exact Ln.
    + cbn [xle]. apply Rle_bool_true. exact C1.
  - apply (xle_trans _ (XFin VU)); [cbn [xle]; apply Rle_bool_true; exact C2|exact Lu]. }
destruct (upward_nonempty_k_member prec emax _ _ _ _ NX) as [x0 Hx0].
assert (NZ : upward_nonempty_k (zu :: zus) (zn :: zns)).
{ split; [exact Bu|split; [exact Bn|]]. exact (xmember_nonempty _ _ _ (I3 x0 t0 Hx0 Ht0)). }
assert (I1 : upward_k (zu :: zus) (zn :: zns)) by (right; exact NZ).
split; [exact I1|split; [|split; [exact I3|]]].
- split; intros E; exfalso.
  + exact (upward_empty_not_nonempty_k prec emax _ _ _ _ E NZ).
  + exact (upward_empty_not_nonempty_k prec emax _ _ _ _ E NX).
- intros HB z [x [t' [Hx [Ht E]]]]. subst z.
  exact (upward_k_bounded_members prec emax _ _ _ _ I1 HB (x * t') (I3 x t' Hx Ht)).
Qed.

(* The two lanes bound x t on all of x: above by P0 |t|, below by -(P1 |t|), P0 and P1 the
   bounds of x exchanged for t < 0. *)
Lemma num_lanes :
  forall (b : bool) (U N : R) (v : R),
  - N <= U -> (b = true -> v < 0) -> (b = false -> 0 <= v) ->
  forall x : R, - N <= x <= U ->
  x * v <= (if b then N else U) * Rabs v /\ - ((if b then U else N) * Rabs v) <= x * v.
Proof.
intros b U N v L Bn Bp x [Hl Hu]. destruct b.
- specialize (Bn eq_refl). rewrite (Rabs_left _ Bn). split; nra.
- specialize (Bp eq_refl). rewrite (Rabs_pos_eq _ Bp). split; nra.
Qed.

(** * The fast path and the slow path *)

Lemma num4_main :
  forall (xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 t zu0 zu1 zu2 zu3 zn0 zn1 zn2 zn3 : float),
  upward_k [xu0; xu1; xu2; xu3] [xn0; xn1; xn2; xn3] ->
  IeeeUpward4MulNumWalk.num4_parts prec emax nan_mult nan_opp nan_abs nan_const max_nl
    (flt t pzero) xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 t zu0 zu1 zu2 zu3 zn0 zn1 zn2 zn3 ->
  let X := in_upward_k [xu0; xu1; xu2; xu3] [xn0; xn1; xn2; xn3] in
  let T := in_number_1 t in
  upward_k [zu0; zu1; zu2; zu3] [zn0; zn1; zn2; zn3] /\
  (upward_empty_k [zu0; zu1; zu2; zu3] [zn0; zn1; zn2; zn3] <->
   upward_empty_k [xu0; xu1; xu2; xu3] [xn0; xn1; xn2; xn3]) /\
  (forall x t' : R, X x -> T t' -> in_upward_k [zu0; zu1; zu2; zu3] [zn0; zn1; zn2; zn3] (x * t')) /\
  (upward_bounded_k [zu0; zu1; zu2; zu3] [zn0; zn1; zn2; zn3] ->
   forall z : R, range_2 Rmult X T z -> Rabs z <= omega prec emax).
Proof.
intros xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 t zu0 zu1 zu2 zu3 zn0 zn1 zn2 zn3 CX W.
unfold IeeeUpward4MulNumWalk.num4_parts in W. cbv zeta in W.
destruct W as [ok [fu0 [fu1 [fu2 [fu3 [fn0 [fn1 [fn2 [fn3
  [su0 [su1 [su2 [su3 [sn0 [sn1 [sn2 [sn3 W]]]]]]]]]]]]]]]]].
destruct W as [Eok [Esp [Lfu [Lfn [Ezu0 [Ezn0 [Ezu1 [Ezn1 [Ezu2 [Ezn2 [Ezu3 Ezn3]]]]]]]]]]].
destruct ok; cbv iota in Ezu0, Ezn0, Ezu1, Ezn1, Ezu2, Ezn2, Ezu3, Ezn3;
  subst zu0 zn0 zu1 zn1 zu2 zn2 zu3 zn3; cbv zeta.
- (* the two lanes *)
  symmetry in Eok. apply negb_true_iff in Eok. apply orb_false_iff in Eok.
  destruct Eok as [Su Sn]. apply negb_false_iff in Su. apply negb_false_iff in Sn.
  destruct (small_fin _ _ Su) as [Fpu Fta]. destruct (small_fin _ _ Sn) as [Fpn _].
  assert (Ft : finite t).
  { unfold finite in Fta |- *. rewrite (IeeeOps.abs_finite prec emax nan_abs) in Fta. exact Fta. }
  assert (Vta : val (fabs t) = Rabs (val t)) by exact (IeeeOps.abs_val prec emax nan_abs t).
  assert (Pta : 0 <= val (fabs t)) by (rewrite Vta; apply Rabs_pos).
  assert (Fx : finite xu0 /\ finite xn0)
    by (revert Fpu Fpn; destruct (flt t pzero); intros Fpu Fpn; split; assumption).
  destruct Fx as [Fxu Fxn].
  destruct (state_exps _ _ _ _ _ _ _ _ CX (or_introl Fxu) (or_introl Fxu) (or_introl Fxn))
    as [NX [Uxu Uxn]].
  destruct (exp4_of _ _ _ _ Uxu) as [Fu0 [Fu1 [Fu2 [Fu3 [Nu1 [Nu2 [Nu3 _]]]]]]].
  destruct (exp4_of _ _ _ _ Uxn) as [Fn0 [Fn1 [Fn2 [Fn3 [Nn1 [Nn2 [Nn3 _]]]]]]].
  assert (Lx := nonempty_le _ _ _ _ _ _ _ _ NX Fxu Fxn).
  destruct (num_sign t Ft) as [Sneg Spos].
  assert (TB := num_lanes (flt t pzero) (tot xu0 xu1 xu2 xu3) (tot xn0 xn1 xn2 xn3) (val t) Lx
                  Sneg Spos).
  assert (K : exists VU VN : R,
            finite fu0 /\ upward_bound_k [fu0; fu1; fu2; fu3] /\
            xle (XFin VU) (xval_k [fu0; fu1; fu2; fu3]) = true /\
            finite fn0 /\ upward_bound_k [fn0; fn1; fn2; fn3] /\
            xle (XFin VN) (xval_k [fn0; fn1; fn2; fn3]) = true /\
            VU = (if flt t pzero then tot xn0 xn1 xn2 xn3 else tot xu0 xu1 xu2 xu3) * Rabs (val t) /\
            VN = (if flt t pzero then tot xu0 xu1 xu2 xu3 else tot xn0 xn1 xn2 xn3) * Rabs (val t)).
  { clear TB Sneg Spos. revert Su Sn Lfu Lfn. destruct (flt t pzero); intros Su Sn Lfu Lfn.
    - destruct (Lfu Fn0 Fn1 Fn2 Fn3 Fta Pta Nn1 Nn2 Nn3 Su) as [Gu [Bu Ku]].
      destruct (Lfn Fu0 Fu1 Fu2 Fu3 Fta Pta Nu1 Nu2 Nu3 Sn) as [Gn [Bn Kn]].
      rewrite Vta in Ku, Kn.
      exists (tot xn0 xn1 xn2 xn3 * Rabs (val t)), (tot xu0 xu1 xu2 xu3 * Rabs (val t)).
      repeat (split; [assumption|]). split; reflexivity.
    - destruct (Lfu Fu0 Fu1 Fu2 Fu3 Fta Pta Nu1 Nu2 Nu3 Su) as [Gu [Bu Ku]].
      destruct (Lfn Fn0 Fn1 Fn2 Fn3 Fta Pta Nn1 Nn2 Nn3 Sn) as [Gn [Bn Kn]].
      rewrite Vta in Ku, Kn.
      exists (tot xu0 xu1 xu2 xu3 * Rabs (val t)), (tot xn0 xn1 xn2 xn3 * Rabs (val t)).
      repeat (split; [assumption|]). split; reflexivity. }
  destruct K as [VU [VN [_ [Bu [Ku [_ [Bn [Kn [EU EN]]]]]]]]].
  apply (num_bounds _ _ _ _ _ _ _ _ (in_number_1 t) VU VN NX
           (ex_intro _ (val t) (fun _ => eq_refl)) Bu Bn Ku Kn).
  intros x t' Hx Ht. rewrite (Ht Ft).
  destruct (TB x (members_between _ _ _ _ _ _ _ _ Fxu Fxn x Hx)) as [A B].
  rewrite EU, EN. split; lra.
- (* the slow path *)
  pose proof (number_state_4 t) as NS. cbv zeta in NS. destruct NS as [NT MT].
  generalize (IeeeUpward4MulSpecial.upward_mul_special_4_correct prec emax prec_gt_0_
                prec_lt_emax_ nan_mult nan_opp nan_const max_nl max_ok
                xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 _ _ _ _ _ _ _ _ CX (or_intror NT)).
  rewrite <- Esp. cbv beta iota zeta. intros [I1 [I2 [I3 I5]]].
  split; [exact I1|split; [|split]].
  + split; intros H.
    * destruct (proj1 I2 H) as [H'|H']; [exact H'|].
      exfalso. exact (upward_empty_not_nonempty_k prec emax _ _ _ _ H' NT).
    * apply I2. left. exact H.
  + intros x t' Hx Ht. exact (I3 x t' Hx (MT t' Ht)).
  + intros B z [x [t' [Hx [Ht E]]]]. apply (I5 B z).
    exists x, t'. split; [exact Hx|split; [exact (MT t' Ht)|exact E]].
Qed.

End MulNum4.

Theorem upward_mul_num_4_correct : upward_mul_num_4_spec.
Proof.
intros prec emax Hp He nan_plus nan_minus nan_mult nan_fma nan_opp nan_abs nan_const min_nl max_nl
  Hmin Hmax xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 t CX.
generalize (IeeeUpward4MulNumWalk.upward_mul_num_4_parts prec emax nan_plus nan_minus nan_mult
              nan_fma nan_opp nan_abs nan_const min_nl max_nl Hmin Hmax
              xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 t _ eq_refl).
destruct (Upward4Model.upward_mul_num_4 prec emax nan_plus nan_minus nan_mult nan_fma nan_opp
            nan_abs nan_const min_nl max_nl xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 t)
  as [[[[[[[zu0 zu1] zu2] zu3] zn0] zn1] zn2] zn3].
intros W. cbv beta iota in W. cbv beta iota zeta.
exact (num4_main prec emax nan_plus nan_minus nan_mult nan_fma nan_opp nan_abs nan_const min_nl
         max_nl Hmin Hmax xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 t
         zu0 zu1 zu2 zu3 zn0 zn1 zn2 zn3 CX W).
Qed.
