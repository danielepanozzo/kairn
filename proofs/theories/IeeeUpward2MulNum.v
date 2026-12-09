(* The two-limb product by a number of the round-up interval, upward_mul_num_2
   (gen/kernels/upward_mul_num_2.kernel: mul_num_r of the experimental header of 0.5.0), in
   Flocq's IEEE model on all values: the theorem of its generated statement.

   Main theorem:
   - upward_mul_num_2_correct : upward_mul_num_2_spec, from precision 7: I1 (the result is a
     state), I2 (empty exactly when x is), I3 (it has x t for every member x of the state and
     every member t of the number, the whole line for a t that is infinite or a NaN), I4' (for a
     bounded x and a finite t, when the exact range of x t has its bounds lo and hi within
     2^(emax-1) in magnitude: the result is bounded and each of its bounds is within
     40 u^2 |v| + 8 eta of the exact bound v on its side) and I5' (a bounded result has every
     member of the exact range within Omega).

   The proof follows the listing (IeeeUpward2MulNumLane.upward_mul_num_2_lanes): lane 0
   multiplies by |t| the bound of x that gives the upper bound of x t (the upper bound of x for
   t >= 0, the lower one negated for t < 0), lane 1 the other; when no leading product of a lane
   is big (ok) the result is the two lanes, otherwise the slow path upward_mul_special_2 on x and
   the number padded to a state.
   - The fast path. ok makes the leading products finite, so the heads and t are finite: x is
     bounded and nonempty (num_fast_inputs). Each lane is then an upper pair at least its exact
     product V (IeeeUpward2MulNumLane.num_lane_ok), which needs V > -Omega: the two exact
     products have a sum >= 0 (x is nonempty) and each is at most its leading product, below
     Omega. The exact products are the two bounds of the range (num_swap_facts), so I1 to I3 and
     I5' follow, and I4' is the real model's bound of one lane of pair_mul by (|t|, 0)
     (Upward2RealMulKernels.lane_upper and lane_lower, through mul_num_lane_eq).
   - The slow path. upward_mul_special_2 on x and the number padded to a state
     (IeeeUpward2MulNumSpecial.number_state, a nonempty state with every member of the number)
     gives I1, I2, I3 and I5' (IeeeUpward2MulSpecial.upward_mul_special_2_correct, the theorem
     of the slow path's generated statement). It has no width bound, and needs none: under the
     hypotheses of I4' each lane's exact product is within 2^(emax-1) (it is a bound of the
     range), so by the fast-path lemma (IeeeUpward2MulNumLane.heads_product_not_big) no leading
     product is big and the slow path is not taken. *)
From Stdlib Require Import Reals ZArith Lia Lra Psatz Bool.
From Flocq Require Import Core Binary.
From Kairn.Gen Require Import Statements.
From Kairn Require Import IeeeVocabulary IeeeIntervalVocabulary IeeeInterval1 IeeeDirected IeeeExt.
From Kairn Require Import IeeeUpwardVocabulary IeeeUpwardVocabulary2 IeeeUpwardOps.
From Kairn Require Import IeeeUpward2Facts IeeeUpward2MulNumSpecial IeeeUpward2MulNumLane.
From Kairn Require IeeeOperations IeeeUpwardOperations IeeeOps IeeeUpward2SumFacts.
From Kairn Require IeeeUpward2MulSpecial.
From Kairn Require Upward2RealDefs Upward2RealSum Upward2RealSumKernels Upward2RealPairMul.
From Kairn Require Upward2RealMulKernels.
From Kairn.Gen Require Import Upward2Statements.
From Kairn.Gen Require Upward2Model.
Open Scope R_scope.

Section MulNum.
Variable prec emax : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.
Context {prec_lt_emax_ : BinarySingleNaN.Prec_lt_emax prec emax}.

Notation float := (binary_float prec emax).
Notation nan_of := {x : float | is_nan prec emax x = true}.
Variable nan_mult : float -> float -> nan_of.
Variable nan_abs : float -> nan_of.

Notation emin := (3 - emax - prec)%Z.
Notation fexp := (FLT_exp emin prec).
Notation format := (generic_format radix2 fexp).
Notation Om := (omega prec emax).
Notation xv := (@xval prec emax).
Notation xv2 := (@xval_2 prec emax).
Notation pzero := (IeeeOperations.pzero prec emax).
Notation cmax := (IeeeUpwardOperations.cmax prec emax).
Notation mul_ru := (IeeeUpwardOperations.mul_ru prec emax nan_mult).
Notation flt := (IeeeOperations.lt prec emax).
Notation fabs := (IeeeOperations.abs prec emax nan_abs).

(** * The members of a bounded state, and the sign of t *)

Lemma num_in_x :
  forall xuh xul xnh xnl : float, finite xuh -> finite xnh ->
  forall v : R,
  in_upward_2 xuh xul xnh xnl v <-> - (val xnh + val xnl) <= v <= val xuh + val xul.
Proof.
intros xuh xul xnh xnl Fu Fn v. unfold in_upward_2, xmember.
rewrite (IeeeUpward2SumFacts.upward2_xval_fin prec emax xuh xul Fu),
  (IeeeUpward2SumFacts.upward2_xval_fin prec emax xnh xnl Fn).
cbn [xopp xle].
split; [intros [K1 K2]; apply Rle_bool_inv in K1; apply Rle_bool_inv in K2; lra|].
intros [K1 K2]. split; apply Rle_bool_true; lra.
Qed.

Lemma num_tneg :
  forall t : float, finite t ->
  (flt t pzero = true -> val t < 0) /\ (flt t pzero = false -> 0 <= val t).
Proof.
intros t F. rewrite (lt_xval prec emax), (upward_xval_finite prec emax t F).
change (xv pzero) with (XFin 0). cbn [xlt].
destruct (Rlt_bool_spec (val t) 0) as [L|L]; split; intros K; try discriminate K; lra.
Qed.

Lemma num_abs :
  forall t : float, finite t -> finite (fabs t) /\ val (fabs t) = Rabs (val t).
Proof.
intros t F. split.
- unfold finite. rewrite (IeeeOps.abs_finite prec emax nan_abs). exact F.
- exact (IeeeOps.abs_val prec emax nan_abs t).
Qed.

(* The two lanes of a bounded nonempty x and a finite t: their pairs are upper pairs, their
   exact products bound x t from above and from below (the second negated), and each is x t at
   an end of x. *)
Lemma num_swap_facts :
  forall xuh xul xnh xnl t : float,
  upward_nonempty_2 xuh xul xnh xnl -> upward_bounded_2 xuh xul xnh xnl -> finite t ->
  forall b : bool, (b = true -> val t < 0) -> (b = false -> 0 <= val t) ->
  let P0 := if b then xnh else xuh in
  let L0 := if b then xnl else xul in
  let P1 := if b then xuh else xnh in
  let L1 := if b then xul else xnl in
  let m0 := if b then - (val xnh + val xnl) else val xuh + val xul in
  let m1 := if b then val xuh + val xul else - (val xnh + val xnl) in
  upper_pair P0 L0 /\ upper_pair P1 L1 /\
  (forall x : R, in_upward_2 xuh xul xnh xnl x ->
   x * val t <= (val P0 + val L0) * Rabs (val t) /\
   - ((val P1 + val L1) * Rabs (val t)) <= x * val t) /\
  in_upward_2 xuh xul xnh xnl m0 /\ m0 * val t = (val P0 + val L0) * Rabs (val t) /\
  in_upward_2 xuh xul xnh xnl m1 /\ m1 * val t = - ((val P1 + val L1) * Rabs (val t)).
Proof.
intros xuh xul xnh xnl t N B Ft b Bn Bp P0 L0 P1 L1 m0 m1.
destruct (IeeeUpward2SumFacts.upward2_bounded_pairs prec emax _ _ _ _ (or_intror N) B)
  as [Pu Pn].
destruct B as [Fu Fn].
assert (NE : - (val xnh + val xnl) <= val xuh + val xul).
{ destruct N as [_ [_ [K _]]].
  rewrite (IeeeUpward2SumFacts.upward2_xval_fin prec emax xuh xul Fu),
    (IeeeUpward2SumFacts.upward2_xval_fin prec emax xnh xnl Fn) in K.
  cbn [xopp xle] in K. apply Rle_bool_inv in K. exact K. }
assert (IX := num_in_x xuh xul xnh xnl Fu Fn).
unfold P0, L0, P1, L1, m0, m1. clear P0 L0 P1 L1 m0 m1.
destruct b.
- specialize (Bn eq_refl). rewrite (Rabs_left _ Bn).
  split; [exact Pn|split; [exact Pu|split; [|split; [|split; [|split]]]]].
  + intros x Hx. apply IX in Hx. split; nra.
  + apply IX. lra.
  + ring.
  + apply IX. lra.
  + ring.
- specialize (Bp eq_refl). rewrite (Rabs_pos_eq _ Bp).
  split; [exact Pu|split; [exact Pn|split; [|split; [|split; [|split]]]]].
  + intros x Hx. apply IX in Hx. split; nra.
  + apply IX. lra.
  + ring.
  + apply IX. lra.
  + ring.
Qed.

(** * The fast path *)

(* ok: the heads and t are finite, so x is bounded and nonempty. *)
Lemma num_fast_inputs :
  forall xuh xul xnh xnl t : float, upward_2 xuh xul xnh xnl ->
  forall b : bool,
  flt (fabs (mul_ru (if b then xnh else xuh) (fabs t))) cmax = true ->
  flt (fabs (mul_ru (if b then xuh else xnh) (fabs t))) cmax = true ->
  finite t /\ upward_bounded_2 xuh xul xnh xnl /\ upward_nonempty_2 xuh xul xnh xnl.
Proof.
intros xuh xul xnh xnl t CX b K0 K1.
destruct (p_step prec emax nan_mult nan_abs _ _ K0) as [F0 [Ft _]].
destruct (p_step prec emax nan_mult nan_abs _ _ K1) as [F1 _].
assert (FH : finite xuh /\ finite xnh) by (destruct b; split; assumption).
destruct FH as [Fu Fn].
split; [unfold finite in Ft |- *; rewrite (IeeeOps.abs_finite prec emax nan_abs) in Ft; exact Ft|].
split; [split; assumption|].
destruct CX as [[Nu _]|N]; [|exact N].
elim (IeeeUpward2SumFacts.upward2_nan_not_finite prec emax xuh Nu Fu).
Qed.


(* Each exact product of a lane whose leading product passes the test is below Omega: it is at
   most the leading product (the second limb is at most 0 and a >= 0). *)
Lemma num_lead_lt :
  forall ph pl a : float, upper_pair ph pl -> 0 <= val a ->
  flt (fabs (mul_ru ph a)) cmax = true -> (val ph + val pl) * val a < Om.
Proof.
intros ph pl a P A0 K.
destruct (p_step prec emax nan_mult nan_abs ph a K) as [_ [_ [_ [Bp [_ Vp]]]]].
assert (G := Upward2RealSum.RU_ge emin prec (val ph * val a)).
assert (L := upper_pair_l_nonpos prec emax ph pl P).
rewrite <- Vp in G. apply Rabs_def2 in Bp. nra.
Qed.

(* A number of the format is a pair with a small (zero) second limb. *)
Lemma num_small_zero : forall v : R, Upward2RealPairMul.small_tail prec v 0.
Proof.
intros v. unfold Upward2RealPairMul.small_tail, Statements.u. rewrite Rabs_R0.
apply Rmult_le_pos; [|apply Rabs_pos]. generalize (bpow_gt_0 radix2 (- prec)). lra.
Qed.

Lemma num_small_pair :
  forall h l : float, upper_pair h l -> Upward2RealPairMul.small_tail prec (val h) (val l).
Proof.
intros h l P.
exact (proj1 (Upward2RealPairMul.small_tail_upper_normalized emin prec (val h) (val l)
                (upper_pair_normalized prec emax h l P))).
Qed.

End MulNum.

(** * The theorem *)

Theorem upward_mul_num_2_correct : upward_mul_num_2_spec.
Proof.
intros prec emax Hp He nan_plus nan_minus nan_mult nan_fma nan_opp nan_abs nan_const max_nl Mok
  Hp7 xuh xul xnh xnl t CX.
rewrite (upward_mul_num_2_lanes prec emax nan_plus nan_minus nan_mult nan_fma nan_opp nan_abs
           nan_const max_nl).
cbv zeta.
assert (EA : 40 * bpow radix2 (- prec) ^ 2 = 40 * (Statements.u prec * Statements.u prec))
  by (unfold Statements.u; ring).
assert (EB : bpow radix2 (ieee_emin prec emax) = Statements.eta (3 - emax - prec))
  by reflexivity.
rewrite EA, EB. clear EA EB.
assert (Mem : forall m t' : R,
          in_upward_2 xuh xul xnh xnl m -> in_number_1 t t' ->
          range_2 Rmult (in_upward_2 xuh xul xnh xnl) (in_number_1 t) (m * t')).
{ intros m t' Hm Ht. exists m, t'. split; [exact Hm|split; [exact Ht|reflexivity]]. }
destruct (andb
            (IeeeOperations.lt prec emax
               (IeeeOperations.abs prec emax nan_abs
                  (IeeeUpwardOperations.mul_ru prec emax nan_mult
                     (if IeeeOperations.lt prec emax t (IeeeOperations.pzero prec emax)
                      then xnh else xuh)
                     (IeeeOperations.abs prec emax nan_abs t)))
               (IeeeUpwardOperations.cmax prec emax))
            (IeeeOperations.lt prec emax
               (IeeeOperations.abs prec emax nan_abs
                  (IeeeUpwardOperations.mul_ru prec emax nan_mult
                     (if IeeeOperations.lt prec emax t (IeeeOperations.pzero prec emax)
                      then xuh else xnh)
                     (IeeeOperations.abs prec emax nan_abs t)))
               (IeeeUpwardOperations.cmax prec emax))) eqn:OK.
- (* the fast path: the two lanes *)
  apply andb_true_iff in OK. destruct OK as [K0 K1].
  set (b := IeeeOperations.lt prec emax t (IeeeOperations.pzero prec emax)) in *.
  destruct (num_fast_inputs prec emax nan_mult nan_abs xuh xul xnh xnl t CX b K0 K1)
    as [Ft [BX NX]].
  set (a := IeeeOperations.abs prec emax nan_abs t) in *.
  set (P0 := if b then xnh else xuh) in *. set (L0 := if b then xnl else xul) in *.
  set (P1 := if b then xuh else xnh) in *. set (L1 := if b then xul else xnl) in *.
  destruct (num_tneg prec emax t Ft) as [Bn Bp].
  destruct (num_abs prec emax nan_abs t Ft) as [Fa Va]. fold a in Fa, Va.
  destruct (num_swap_facts prec emax xuh xul xnh xnl t NX BX Ft b Bn Bp)
    as [Q0 [Q1 [Sx [M0 [E0 [M1 E1]]]]]].
  fold P0 L0 P1 L1 in Q0, Q1, Sx, E0, E1.
  rewrite <- Va in Sx, E0, E1.
  assert (A0 : 0 <= val a) by (rewrite Va; apply Rabs_pos).
  assert (Lt0 := num_lead_lt prec emax nan_mult nan_abs P0 L0 a Q0 A0 K0).
  assert (Lt1 := num_lead_lt prec emax nan_mult nan_abs P1 L1 a Q1 A0 K1).
  assert (Sum : 0 <= (val P0 + val L0) * val a + (val P1 + val L1) * val a).
  { destruct (Sx _ M0) as [S0 S1]. lra. }
  assert (HV0 : - omega prec emax < (val P0 + val L0) * val a) by lra.
  assert (HV1 : - omega prec emax < (val P1 + val L1) * val a) by lra.
  destruct (num_lane_ok prec emax nan_plus nan_minus nan_mult nan_fma nan_opp nan_abs Hp7
              P0 L0 a Q0 Fa A0 K0 HV0) as [U0 [W0 [R0 R0']]].
  destruct (num_lane_ok prec emax nan_plus nan_minus nan_mult nan_fma nan_opp nan_abs Hp7
              P1 L1 a Q1 Fa A0 K1 HV1) as [U1 [W1 [R1 R1']]].
  rewrite (Upward2RealMulKernels.mul_num_lane_eq (3 - emax - prec) prec) in R0, R0', R1, R1'.
  cbv beta iota.
  set (h0 := fst (num_lane prec emax nan_plus nan_minus nan_mult nan_fma nan_opp P0 L0 a)) in *.
  set (l0 := snd (num_lane prec emax nan_plus nan_minus nan_mult nan_fma nan_opp P0 L0 a)) in *.
  set (h1 := fst (num_lane prec emax nan_plus nan_minus nan_mult nan_fma nan_opp P1 L1 a)) in *.
  set (l1 := snd (num_lane prec emax nan_plus nan_minus nan_mult nan_fma nan_opp P1 L1 a)) in *.
  pose proof U0 as [Fh0 _]. pose proof U1 as [Fh1 _].
  assert (IZ := num_in_x prec emax h0 l0 h1 l1 Fh0 Fh1).
  assert (NZ : upward_nonempty_2 h0 l0 h1 l1).
  { split; [left; exact U0|split; [left; exact U1|]].
    rewrite (upper_pair_xval_2 prec emax h0 l0 U0), (upper_pair_xval_2 prec emax h1 l1 U1).
    split; [|split; reflexivity]. cbn [xopp]. apply upward2_xle_fin. lra. }
  assert (I3 : forall x t' : R, in_upward_2 xuh xul xnh xnl x -> in_number_1 t t' ->
                 in_upward_2 h0 l0 h1 l1 (x * t')).
  { intros x t' Hx Ht. rewrite (Ht Ft). apply IZ. destruct (Sx x Hx) as [S0 S1]. lra. }
  split; [right; exact NZ|split; [|split; [exact I3|split]]].
  + split; intros K.
    * elim (upward_empty_not_nonempty_2 prec emax _ _ _ _ K NZ).
    * elim (upward_empty_not_nonempty_2 prec emax _ _ _ _ K NX).
  + intros _ _ lo hi [Hlo _] [Hhi _] _ _.
    split; [split; assumption|split].
    * assert (K := Hlo _ (Mem _ _ M1 (in_number_1_member prec emax t))).
      rewrite E1 in K. apply upward2_xle_fin in K.
      rewrite R1, R1'.
      apply (Upward2RealMulKernels.lane_lower (3 - emax - prec) prec Hp7);
        [apply Upward2RealMulKernels.un_up; exact (upper_pair_normalized prec emax P1 L1 Q1)
        |apply Upward2RealMulKernels.un_up;
         apply (Upward2RealSumKernels.number_normalized (3 - emax - prec) prec);
         apply (upward2_val_format prec emax)
        |rewrite Rplus_0_r; exact K].
    * assert (K := Hhi _ (Mem _ _ M0 (in_number_1_member prec emax t))).
      rewrite E0 in K. apply upward2_xle_fin in K.
      rewrite R0, R0'.
      apply (Upward2RealMulKernels.lane_upper (3 - emax - prec) prec Hp7);
        [apply Upward2RealMulKernels.un_up; exact (upper_pair_normalized prec emax P0 L0 Q0)
        |apply Upward2RealMulKernels.un_up;
         apply (Upward2RealSumKernels.number_normalized (3 - emax - prec) prec);
         apply (upward2_val_format prec emax)
        |rewrite Rplus_0_r; exact K].
  + intros BZ z [x [t' [Hx [Ht Ez]]]]. subst z.
    apply (IeeeUpward2SumFacts.upward2_bounded_members prec emax _ _ _ _ (or_intror NZ) BZ).
    exact (I3 x t' Hx Ht).
- (* the slow path: upward_mul_special_2 on x and the number padded to a state *)
  destruct (number_state prec emax nan_opp nan_abs t) as [NY IY].
  generalize (IeeeUpward2MulSpecial.upward_mul_special_2_correct prec emax Hp He nan_mult nan_opp
                nan_const max_nl Mok
                xuh xul xnh xnl _ _ _ _ CX (or_intror NY)).
  destruct (Upward2Model.upward_mul_special_2 prec emax nan_mult nan_opp nan_const max_nl
              xuh xul xnh xnl _ (IeeeOperations.pzero prec emax) _
              (IeeeOperations.pzero prec emax))
    as [[[suh sul] snh] snl].
  cbv beta iota zeta. intros [I1 [I2 [I3 I5]]].
  split; [exact I1|split; [|split; [|split]]].
  + split; intros K.
    * apply I2 in K. destruct K as [K|K]; [exact K|].
      elim (upward_empty_not_nonempty_2 prec emax _ _ _ _ K NY).
    * apply I2. left. exact K.
  + intros x t' Hx Ht. apply I3; [exact Hx|apply IY; exact Ht].
  + intros BX Ft lo hi [Hlo _] [Hhi _] Blo Bhi. exfalso.
    set (b := IeeeOperations.lt prec emax t (IeeeOperations.pzero prec emax)) in *.
    set (a := IeeeOperations.abs prec emax nan_abs t) in *.
    assert (NX := IeeeUpward2SumFacts.upward2_bounded_nonempty prec emax _ _ _ _ CX BX).
    destruct (num_tneg prec emax t Ft) as [Bn Bp].
    destruct (num_abs prec emax nan_abs t Ft) as [Fa Va]. fold a in Fa, Va.
    destruct (num_swap_facts prec emax xuh xul xnh xnl t NX BX Ft b Bn Bp)
      as [Q0 [Q1 [_ [M0 [E0 [M1 E1]]]]]].
    rewrite <- Va in E0, E1.
    assert (Lo0 := Hlo _ (Mem _ _ M0 (in_number_1_member prec emax t))).
    assert (Hi0 := Hhi _ (Mem _ _ M0 (in_number_1_member prec emax t))).
    assert (Lo1 := Hlo _ (Mem _ _ M1 (in_number_1_member prec emax t))).
    assert (Hi1 := Hhi _ (Mem _ _ M1 (in_number_1_member prec emax t))).
    rewrite E0 in Lo0, Hi0. rewrite E1 in Lo1, Hi1.
    apply upward2_xle_fin in Lo0, Hi0, Lo1, Hi1.
    apply Rabs_le_inv in Blo, Bhi.
    assert (K0 := heads_product_not_big prec emax nan_mult nan_abs Hp7 _ a _ 0
                    (proj1 Q0) Fa (num_small_pair prec emax _ _ Q0) (num_small_zero prec _)
                    ltac:(rewrite Rplus_0_r; apply Rabs_le; lra)).
    assert (K1 := heads_product_not_big prec emax nan_mult nan_abs Hp7 _ a _ 0
                    (proj1 Q1) Fa (num_small_pair prec emax _ _ Q1) (num_small_zero prec _)
                    ltac:(rewrite Rplus_0_r; apply Rabs_le; lra)).
    rewrite K0, K1 in OK. simpl in OK. discriminate OK.
  + intros BZ z [x [t' [Hx [Ht Ez]]]]. apply I5; [exact BZ|].
    exists x, t'. split; [exact Hx|split; [apply IY; exact Ht|exact Ez]].
Qed.
