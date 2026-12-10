(* The conversion of the default interval of two limbs (rounding to nearest) to the four-limb
   round-up interval in the IEEE model, on all values (docs/developer/design/upward-k.md, "The
   other kernels" and "Stage 1"): upward_from_interval_4_correct establishes the generated
   statement upward_from_interval_4_spec of proofs/gen/Upward4Statements.v about the generated
   model upward_from_interval_4 of proofs/gen/Upward4Model.v, for every precision and every emax,
   with the outward tightness A = 16 u^4, B = 0 of the statement. The proof follows the two-limb
   one (IeeeUpward2Exact.v, upward_from_interval_2_correct), with four limbs.

   Each bound v (the upper bound, and the lower bound negated) is peeled lane by lane: z0 = RU(v),
   then three steps, each the first two operations of Fast2Sum on the larger and the smaller of
   two numbers in magnitude (selected by the listing) rounded upward, and the rounding upward of
   the rest: with r0 = v and r_(i+1) = r_i - z_i, z_i = RU(r_i). What is proved:
   - fi_shrink: a sum r of two numbers of the format is exact (RU(r) = r) below 2^(emin + p), and
     otherwise RU(r) - r is below ulp(r) <= 2u |r|: so |r_(i+1)| <= 2u |r_i|, and the excess
     RU(r_3) - r_3 = z0 + z1 + z2 + z3 - v is at most (2u)^4 |v| = 16 u^4 |v|;
   - fi_step_real, fi_step: one step in the IEEE model, on finite operands a, b with a + b within
     Omega: s = RU(a + b), the difference d = big - s exact (Fast2Sum's first step,
     Upward2RealSum.fast2sum_first_exact), within Omega, so that d + small = a + b - s, a number
     between -Omega and 0, and e = RU(a + b - s);
   - fi_lane_correct: one lane, on a finite input or +infinity followed by a zero: a bound of
     four limbs at or above the input; (+infinity, 0, 0, 0) above Omega, the head with zeros when
     it is +-Omega (the listing's select on |z0| < Omega), and otherwise (z0, z1, z2, z3), an
     upper expansion (each z_i = RU(r_i) is RU(z_i + z_(i+1)), since r_i <= z_i + z_(i+1) <= z_i,
     and |z_i| < Omega for i >= 1). Within 2^(emax - 1) the head is finite and the excess at
     most 16 u^4 |v| (when the head is +-Omega only at precision 1, where 16 u^4 = 1:
     fi_excess_top). *)
From Stdlib Require Import Reals ZArith Bool List Lia Lra.
From Flocq Require Import Core Binary Plus_error.
From Kairn Require Import IeeeVocabulary IeeeExt IeeeDirected IeeeIntervalVocabulary IeeeInterval1.
From Kairn Require Import IeeeIntervalExact IeeeIntervalConvert2.
From Kairn Require Import IeeeUpwardVocabulary IeeeUpwardVocabulary2 IeeeUpwardVocabularyK.
From Kairn Require Import IeeeUpwardOps IeeeUpwardOps2 IeeeUpwardExact IeeeUpward2Facts.
From Kairn Require Import IeeeUpwardKFacts IeeeUpward2Exact IeeeUpward4Glue UletWalk.
From Kairn Require IeeeOperations IeeeUpwardOperations Upward2RealSum Ulet.
From Kairn.Gen Require Import Upward4Statements.
From Kairn.Gen Require Upward4Model.
Import ListNotations.
Open Scope R_scope.

(** * In the real model *)

Section FIReal.
Variable emin prec : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.

Notation fexp := (FLT_exp emin prec).
Notation format := (generic_format radix2 fexp).
Notation ru := (round radix2 fexp Zceil).

Lemma fi_two_u_le_1 : 2 * bpow radix2 (- prec) <= 1.
Proof.
change 2 with (bpow radix2 1). rewrite <- bpow_plus.
replace 1 with (bpow radix2 0) by reflexivity.
apply bpow_le. generalize prec_gt_0_. unfold Prec_gt_0. lia.
Qed.

(* A sum of two numbers of the format, rounded upward: exact below 2^(emin + p), and otherwise
   within ulp(r) <= 2u |r|. *)
Lemma fi_shrink :
  forall r x y : R, format x -> format y -> r = x + y ->
  r - ru r = 0 \/ Rabs (r - ru r) < 2 * bpow radix2 (- prec) * Rabs r.
Proof.
intros r x y Fx Fy E.
destruct (Rle_or_lt (Rabs r) (bpow radix2 (prec + emin))) as [S|L].
- left. assert (Fr : format r).
  { rewrite E. apply (FLT_format_plus_small radix2 emin prec); [exact Fx|exact Fy|].
    rewrite <- E. exact S. }
  rewrite (round_generic radix2 fexp Zceil r Fr). ring.
- right.
  assert (Hr : r <> 0).
  { intros K. rewrite K, Rabs_R0 in L. generalize (bpow_gt_0 radix2 (prec + emin)). lra. }
  assert (U1 := error_lt_ulp radix2 fexp Zceil r Hr).
  assert (Bm : bpow radix2 (emin + prec - 1) <= Rabs r).
  { apply Rle_trans with (bpow radix2 (prec + emin)); [apply bpow_le; lia|lra]. }
  assert (U2 := ulp_FLT_le radix2 emin prec r Bm).
  assert (E2 : 2 * bpow radix2 (- prec) = bpow radix2 (1 - prec)).
  { replace (1 - prec)%Z with (1 + - prec)%Z by ring. rewrite bpow_plus. reflexivity. }
  rewrite <- Rabs_Ropp. replace (- (r - ru r)) with (ru r - r) by ring.
  rewrite E2. rewrite (Rmult_comm (bpow radix2 (1 - prec))). lra.
Qed.

Lemma fi_shrink_le :
  forall r x y : R, format x -> format y -> r = x + y ->
  Rabs (r - ru r) <= 2 * bpow radix2 (- prec) * Rabs r.
Proof.
intros r x y Fx Fy E.
destruct (fi_shrink r x y Fx Fy E) as [K|K]; [|lra].
rewrite K, Rabs_R0. apply Rmult_le_pos; [|apply Rabs_pos].
generalize (bpow_ge_0 radix2 (- prec)). lra.
Qed.

(* One step: big and small in magnitude, s = RU(big + small) within Omega in magnitude. *)
Lemma fi_step_real :
  forall big small O : R, format big -> format small -> Rabs small <= Rabs big ->
  - O <= big <= O -> - O <= small <= O -> - O <= big + small <= O -> format O ->
  format (big - ru (big + small)) /\ - O <= big - ru (big + small) <= O /\
  - O <= big + small - ru (big + small) <= 0.
Proof.
intros big small O Fb Fs A Rb Rs R FO.
assert (FD : format (ru (big + small) - big))
  by exact (Upward2RealSum.fast2sum_first_exact emin prec Zceil big small Fb Fs A).
assert (FD' : format (big - ru (big + small))).
{ replace (big - ru (big + small)) with (- (ru (big + small) - big)) by ring.
  apply generic_format_opp. exact FD. }
assert (Up : big + small <= ru (big + small)) by exact (proj1 (proj2 (round_UP_pt radix2 fexp _))).
assert (So : ru (big + small) <= O)
  by (apply (round_le_generic radix2 fexp Zceil); [exact FO|lra]).
split; [exact FD'|].
destruct (Rle_or_lt small 0) as [K|K].
- (* small <= 0: big + small <= big, so RU(big + small) <= big *)
  assert (K2 : ru (big + small) <= big)
    by (apply (round_le_generic radix2 fexp Zceil); [exact Fb|lra]).
  split; split; lra.
- destruct (Rle_or_lt 0 big) as [K3|K3].
  + split; split; lra.
  + (* big < 0 < small <= |big|: big + small <= 0, so RU(big + small) <= 0 *)
    assert (K4 : big + small <= 0).
    { rewrite (Rabs_left big) in A by exact K3. rewrite (Rabs_pos_eq small) in A by lra. lra. }
    assert (K5 : ru (big + small) <= 0)
      by (apply (round_le_generic radix2 fexp Zceil); [apply generic_format_0|exact K4]).
    split; split; lra.
Qed.

End FIReal.

(** * In the IEEE model *)

Section FI4.
Variable prec emax : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.
Context {prec_lt_emax_ : BinarySingleNaN.Prec_lt_emax prec emax}.

Notation float := (binary_float prec emax).
Notation nan_of := {x : float | is_nan prec emax x = true}.
Variable nan_plus nan_minus : float -> float -> nan_of.
Variable nan_opp nan_abs : float -> nan_of.
Variable nan_const : nan_of.

Notation emin := (3 - emax - prec)%Z.
Notation fexp := (FLT_exp emin prec).
Notation format := (generic_format radix2 fexp).
Notation ru := (round radix2 fexp Zceil).
Notation xv := (@xval prec emax).
Notation xv2 := (@xval_2 prec emax).
Notation Om := (omega prec emax).
Notation pinf := (IeeeOperations.pinf prec emax).
Notation pzero := (IeeeOperations.pzero prec emax).
Notation cmax := (IeeeUpwardOperations.cmax prec emax).
Notation fabs := (IeeeOperations.abs prec emax nan_abs).
Notation fle := (IeeeOperations.le prec emax).
Notation flt := (IeeeOperations.lt prec emax).
Notation add_ru := (IeeeUpwardOperations.add_ru prec emax nan_plus).
Notation sub_ru := (IeeeUpwardOperations.sub_ru prec emax nan_minus).
Notation u4 := (16 * bpow radix2 (- prec) ^ 4).

Lemma fi_xru_val :
  forall (v : float) (t : R), xv v = xru prec emax (XFin t) -> - Om <= t <= Om ->
  finite v /\ val v = ru t.
Proof.
intros v t E R. rewrite (xru_in prec emax t R) in E. exact (upward_xval_real prec emax v _ E).
Qed.

(* One step of the peel, in the IEEE model. *)
Lemma fi_step :
  forall (a b s m1 m2 : float) (m3 : bool) (big small d e : float),
  finite a -> finite b -> - Om <= val a + val b <= Om ->
  s = add_ru a b -> m1 = fabs b -> m2 = fabs a -> m3 = fle m1 m2 ->
  big = (if m3 then a else b) -> small = (if m3 then b else a) ->
  d = sub_ru big s -> e = add_ru d small ->
  finite s /\ val s = ru (val a + val b) /\
  finite d /\ finite small /\ val d + val small = val a + val b - val s /\
  - Om <= val a + val b - val s <= 0 /\
  finite e /\ val e = ru (val a + val b - val s).
Proof.
intros a b s m1 m2 m3 big small d e Fa Fb R Es E1 E2 E3 Eb Esm Ed Ee.
assert (Op := upward2_omega_pos prec emax).
destruct (fi_xru_val s (val a + val b)
            ltac:(rewrite Es; exact (add_ru_finite prec emax nan_plus a b Fa Fb)) R) as [Fs Vs].
destruct (g_abs _ _ E1 Fb) as [F1 V1]. destruct (g_abs _ _ E2 Fa) as [F2 V2].
assert (B3 := g_le _ _ _ E3 F1 F2). rewrite V1, V2 in B3. rewrite B3 in Eb, Esm. clear E3 B3.
assert (K : finite big /\ finite small /\ val big + val small = val a + val b /\
            Rabs (val small) <= Rabs (val big)).
{ revert Eb Esm. destruct (Rle_bool_spec (Rabs (val b)) (Rabs (val a))) as [L|L];
    intros Eb Esm; subst big small.
  - split; [exact Fa|split; [exact Fb|split; [reflexivity|exact L]]].
  - split; [exact Fb|split; [exact Fa|split; [ring|lra]]]. }
clear Eb Esm. destruct K as [Fbig [Fsm [Ebs Abs]]].
rewrite <- Ebs in R, Vs |- *.
destruct (fi_step_real emin prec (val big) (val small) Om (upward2_val_format prec emax big)
            (upward2_val_format prec emax small) Abs (upward2_val_omega prec emax big)
            (upward2_val_omega prec emax small) R (upward2_format_omega prec emax))
  as [FD [RD RE]].
rewrite <- Vs in FD, RD, RE.
assert (Vd : xv d = XFin (val big - val s)).
{ rewrite Ed, (sub_ru_finite prec emax nan_minus big s Fbig Fs).
  change (B2R prec emax big - B2R prec emax s) with (val big - val s).
  rewrite (xru_in prec emax _ RD). f_equal. exact (round_generic radix2 fexp Zceil _ FD). }
destruct (upward_xval_real prec emax d _ Vd) as [Fd Vdv].
assert (Sd : val d + val small = val big + val small - val s) by (rewrite Vdv; ring).
destruct (fi_xru_val e (val d + val small)
            ltac:(rewrite Ee; exact (add_ru_finite prec emax nan_plus d small Fd Fsm))
            ltac:(rewrite Sd; generalize Op; lra)) as [Fe Ve].
rewrite Sd in Ve.
split; [exact Fs|split; [exact Vs|split; [exact Fd|split; [exact Fsm|split; [exact Sd|]]]]].
split; [exact RE|split; [exact Fe|exact Ve]].
Qed.

(* The head +-Omega within 2^(emax - 1): only at precision 1, where RU(v) - v <= ulp(v) <= |v| =
   16 u^4 |v| (as IeeeUpward2Exact.u2_excess_top for 4 u^2). *)
Lemma fi_excess_top :
  forall b : R, Rabs (ru b) = Om -> Rabs b <= bpow radix2 (emax - 1) ->
  ru b - b <= u4 * Rabs b.
Proof.
intros b A B.
assert (OL := u2_Om_le prec emax).
assert (Op := upward2_omega_pos prec emax).
assert (FO := upward2_format_omega prec emax).
assert (Pp : (0 < prec)%Z) by (generalize prec_gt_0_; unfold Prec_gt_0; lia).
assert (Pe : (prec < emax)%Z) by (generalize prec_lt_emax_; unfold BinarySingleNaN.Prec_lt_emax; lia).
assert (Hb : b <= ru b) by exact (proj1 (proj2 (round_UP_pt radix2 fexp b))).
assert (Pq : 0 <= u4 * Rabs b)
  by (apply Rmult_le_pos; [apply Rmult_le_pos; [lra|apply pow_le, bpow_ge_0]|apply Rabs_pos]).
destruct (Rle_or_lt 0 (ru b)) as [S|S].
2: { rewrite Rabs_left in A by exact S. apply Rabs_le_inv in B. lra. }
rewrite Rabs_pos_eq in A by exact S.
assert (Pb : 0 < b).
{ destruct (Rle_or_lt b 0) as [K|K]; [exfalso|exact K].
  assert (K2 : ru b <= 0)
    by (apply (round_le_generic radix2 fexp Zceil); [apply generic_format_0|exact K]).
  lra. }
assert (P1 : (prec <= 1)%Z).
{ destruct (Z.le_gt_cases prec 1) as [K|K]; [exact K|exfalso].
  assert (F2 : format (bpow radix2 (emax - 1)))
    by (apply generic_format_FLT_bpow; try exact prec_gt_0_; lia).
  assert (K2 : ru b <= bpow radix2 (emax - 1)).
  { apply (round_le_generic radix2 fexp Zceil); [exact F2|]. apply Rabs_le_inv in B. lra. }
  assert (K3 : bpow radix2 (emax - 1) < Om).
  { unfold omega.
    assert (E2 : bpow radix2 (1 + (emax - 1)) = 2 * bpow radix2 (emax - 1))
      by (rewrite bpow_plus; reflexivity).
    replace (1 + (emax - 1))%Z with emax in E2 by ring.
    assert (bpow radix2 (emax - prec) < bpow radix2 (emax - 1)) by (apply bpow_lt; lia).
    lra. }
  lra. }
assert (Bm : bpow radix2 (3 - emax - prec + prec - 1) <= Rabs b).
{ rewrite Rabs_pos_eq by lra.
  destruct (Rle_or_lt (bpow radix2 (3 - emax - prec + prec - 1)) b) as [K|K]; [exact K|exfalso].
  assert (F2 : format (bpow radix2 (3 - emax - prec + prec - 1)))
    by (apply generic_format_FLT_bpow; try exact prec_gt_0_; lia).
  assert (K2 : ru b <= bpow radix2 (3 - emax - prec + prec - 1))
    by (apply (round_le_generic radix2 fexp Zceil); [exact F2|lra]).
  assert (K3 : bpow radix2 (3 - emax - prec + prec - 1) < bpow radix2 (emax - 1))
    by (apply bpow_lt; lia).
  lra. }
assert (U1 := error_le_ulp radix2 fexp Zceil b).
assert (U2 := ulp_FLT_le radix2 (3 - emax - prec) prec b Bm).
assert (U3 : bpow radix2 (1 - prec) <= u4).
{ replace u4 with (bpow radix2 (4 + - prec + - prec + - prec + - prec)).
  - apply bpow_le. lia.
  - rewrite 4!bpow_plus. change (bpow radix2 4) with 16. ring. }
assert (U4 : Rabs b * bpow radix2 (1 - prec) <= u4 * Rabs b).
{ rewrite (Rmult_comm u4 (Rabs b)). apply Rmult_le_compat_l; [apply Rabs_pos|exact U3]. }
assert (U5 : ru b - b <= Rabs (ru b - b)) by apply Rle_abs.
lra.
Qed.

(* A finite head with zeros after it. *)
Lemma fi_bound_zeros :
  forall s : float, finite s -> upward_bound_k [s; pzero; pzero; pzero] /\
  val_k [s; pzero; pzero; pzero] = val s /\ xval_k [s; pzero; pzero; pzero] = XFin (val s).
Proof.
intros s Fs. assert (Z := upward2_pzero_zero prec emax).
assert (Zs : Forall (fun b => zero b) [pzero; pzero; pzero]) by (repeat constructor; exact Z).
assert (V : val_k [s; pzero; pzero; pzero] = val s)
  by (rewrite val_k_cons, (val_k_zeros prec emax _ Zs); ring).
split; [left; exact (upper_exp_zeros prec emax s _ Fs Zs)|split; [exact V|]].
rewrite (xval_k_fin prec emax s _ Fs), V. reflexivity.
Qed.

(* One lane of the listing: the bound v = a0 + a1 (the upper bound, or the lower bound negated)
   peeled into four limbs. *)
Lemma fi_lane_correct :
  forall (a0 a1 pe1 pe2 pe3 : float) (pe4 : bool) (pe5 pe6 pe7 pe8 pe9 pe10 : float) (pe11 : bool)
         (pe12 pe13 pe14 pe15 pe16 pe17 : float) (pe18 : bool) (pe19 pe20 pe21 pe22 cl1 : float)
         (cl2 cl3 : bool) (cl4 cl5 cl6 : float),
  u2_fi_input prec emax a0 a1 ->
  pe1 = add_ru a0 a1 -> pe2 = fabs a1 -> pe3 = fabs a0 -> pe4 = fle pe2 pe3 ->
  pe5 = (if pe4 then a0 else a1) -> pe6 = (if pe4 then a1 else a0) ->
  pe7 = sub_ru pe5 pe1 -> pe8 = add_ru pe7 pe6 ->
  pe9 = fabs pe6 -> pe10 = fabs pe7 -> pe11 = fle pe9 pe10 ->
  pe12 = (if pe11 then pe7 else pe6) -> pe13 = (if pe11 then pe6 else pe7) ->
  pe14 = sub_ru pe12 pe8 -> pe15 = add_ru pe14 pe13 ->
  pe16 = fabs pe13 -> pe17 = fabs pe14 -> pe18 = fle pe16 pe17 ->
  pe19 = (if pe18 then pe14 else pe13) -> pe20 = (if pe18 then pe13 else pe14) ->
  pe21 = sub_ru pe19 pe15 -> pe22 = add_ru pe21 pe20 ->
  cl1 = fabs pe1 -> cl2 = flt cl1 cmax -> cl3 = negb cl2 ->
  cl4 = (if cl3 then pzero else pe8) -> cl5 = (if cl3 then pzero else pe15) ->
  cl6 = (if cl3 then pzero else pe22) ->
  upward_bound_k [pe1; cl4; cl5; cl6] /\
  xle (xv2 a0 a1) (xval_k [pe1; cl4; cl5; cl6]) = true /\
  (finite pe1 -> finite a0 /\ val a0 + val a1 <= Om) /\
  (finite a0 -> Rabs (val a0 + val a1) <= bpow radix2 (emax - 1) ->
   finite pe1 /\ val_k [pe1; cl4; cl5; cl6] - (val a0 + val a1) <= u4 * Rabs (val a0 + val a1)).
Proof.
intros a0 a1 pe1 pe2 pe3 pe4 pe5 pe6 pe7 pe8 pe9 pe10 pe11 pe12 pe13 pe14 pe15 pe16 pe17 pe18
  pe19 pe20 pe21 pe22 cl1 cl2 cl3 cl4 cl5 cl6 I
  Epe1 Epe2 Epe3 Epe4 Epe5 Epe6 Epe7 Epe8 Epe9 Epe10 Epe11 Epe12 Epe13 Epe14 Epe15 Epe16 Epe17
  Epe18 Epe19 Epe20 Epe21 Epe22 Ecl1 Ecl2 Ecl3 Ecl4 Ecl5 Ecl6.
assert (OL := u2_Om_le prec emax).
assert (Op := upward2_omega_pos prec emax).
assert (FO := upward2_format_omega prec emax).
(* the clamp: the later limbs zeros when the head is not a finite number below Omega *)
assert (CL : flt (fabs pe1) cmax = false -> cl4 = pzero /\ cl5 = pzero /\ cl6 = pzero).
{ intros K. subst cl1. rewrite K in Ecl2. subst cl2. cbn [negb] in Ecl3. subst cl3.
  subst cl4 cl5 cl6. now split. }
destruct I as [[F0 [F1 _]]|[E0 [sz Ez]]].
2: { (* (+inf, a zero): (+inf, 0, 0, 0) *)
  subst a0 a1.
  assert (Ei : add_ru (infinity prec emax false) (B754_zero prec emax sz) = pinf)
    by (destruct sz; reflexivity).
  rewrite Ei in Epe1. subst pe1.
  destruct (CL ltac:(apply (big_cases prec emax nan_abs); right; left; exists false; reflexivity))
    as [-> [-> ->]].
  assert (Zs : Forall (fun b => zero b) [pzero; pzero; pzero])
    by (repeat constructor; exact (upward2_pzero_zero prec emax)).
  split; [exact (upward_bound_k_inf prec emax _ Zs)|].
  split; [reflexivity|].
  split; [intros K; discriminate K|].
  intros K. discriminate K. }
(* finite limbs, of value v *)
set (v := val a0 + val a1) in *.
assert (Vs : xv pe1 = xru prec emax (XFin v)) by (rewrite Epe1; exact (add_ru_finite prec emax nan_plus a0 a1 F0 F1)).
assert (Xv : xv2 a0 a1 = XFin v) by exact (u2_xval_2_fin prec emax a0 a1 F0).
rewrite Xv.
assert (Hvu : v <= ru v) by exact (proj1 (proj2 (round_UP_pt radix2 fexp v))).
destruct (Rlt_le_dec Om v) as [Hb1|Hb1].
- (* v > Omega: (+inf, 0, 0, 0) *)
  rewrite (u2_xru prec emax), (Rlt_bool_true _ _ Hb1) in Vs.
  apply (upward_xval_inf prec emax) in Vs. clear Epe1. subst pe1.
  destruct (CL ltac:(apply (big_cases prec emax nan_abs); right; left; exists false; reflexivity))
    as [-> [-> ->]].
  assert (Zs : Forall (fun b => zero b) [pzero; pzero; pzero])
    by (repeat constructor; exact (upward2_pzero_zero prec emax)).
  split; [exact (upward_bound_k_inf prec emax _ Zs)|].
  split; [reflexivity|].
  split; [intros K; discriminate K|].
  intros _ K. exfalso. apply Rabs_le_inv in K. lra.
- destruct (Rlt_le_dec v (- Om)) as [Hb2|Hb2].
  + (* v < -Omega: (-Omega, 0, 0, 0) *)
    rewrite (u2_xru prec emax), (Rlt_bool_false _ _ Hb1), (Rlt_bool_true _ _ Hb2) in Vs.
    destruct (upward_xval_real prec emax pe1 _ Vs) as [Fs Vsv].
    destruct (CL ltac:(apply (big_cases prec emax nan_abs); right; right; split;
                         [exact Fs|rewrite Vsv, Rabs_Ropp, Rabs_pos_eq; lra]))
      as [-> [-> ->]].
    destruct (fi_bound_zeros pe1 Fs) as [B [V X]].
    split; [exact B|].
    split; [rewrite X; apply upward2_xle_fin; lra|].
    split; [intros _; split; [exact F0|exact Hb1]|].
    intros _ K. exfalso. apply Rabs_le_inv in K. lra.
  + (* -Omega <= v <= Omega: pe1 = RU(v) *)
    destruct (fi_step a0 a1 pe1 pe2 pe3 pe4 pe5 pe6 pe7 pe8 F0 F1 (conj Hb2 Hb1)
                Epe1 Epe2 Epe3 Epe4 Epe5 Epe6 Epe7 Epe8)
      as [Fs [Vsv [F7 [F6 [S1 [R1 [F8 V8]]]]]]].
    fold v in Vsv, S1, R1, V8.
    assert (Os := upward2_val_omega prec emax pe1).
    destruct (Req_dec (Rabs (val pe1)) Om) as [Hs|Hs].
    * (* |RU(v)| = Omega: (RU(v), 0, 0, 0) *)
      destruct (CL ltac:(apply (big_cases prec emax nan_abs); right; right; split; [exact Fs|exact Hs]))
        as [-> [-> ->]].
      destruct (fi_bound_zeros pe1 Fs) as [B [V X]].
      split; [exact B|].
      split; [rewrite X; apply upward2_xle_fin; lra|].
      split; [intros _; split; [exact F0|exact Hb1]|].
      intros _ K. split; [exact Fs|]. rewrite V, Vsv.
      apply fi_excess_top; [rewrite <- Vsv; exact Hs|exact K].
    * (* |RU(v)| < Omega: the three steps *)
      assert (Hs' : Rabs (val pe1) < Om).
      { destruct (Rle_lt_or_eq_dec _ _ (Rabs_le _ _ Os)) as [K|K]; [exact K|elim Hs; exact K]. }
      assert (Bg : flt (fabs pe1) cmax = true).
      { apply (lt_abs_cmax prec emax nan_abs). split; [exact Fs|exact Hs']. }
      subst cl1. rewrite Bg in Ecl2. subst cl2. cbn [negb] in Ecl3. subst cl3.
      subst cl4 cl5 cl6.
      (* the rests r1, r2, r3, each a sum of two numbers of the format *)
      set (r1 := v - val pe1) in *.
      assert (R1' : - Om <= val pe7 + val pe6 <= Om) by (rewrite S1; lra).
      destruct (fi_step pe7 pe6 pe8 pe9 pe10 pe11 pe12 pe13 pe14 pe15 F7 F6 R1'
                  Epe8 Epe9 Epe10 Epe11 Epe12 Epe13 Epe14 Epe15)
        as [_ [_ [F14 [F13 [S2 [R2 [F15 V15]]]]]]].
      rewrite S1 in S2, R2, V15.
      set (r2 := r1 - val pe8) in *.
      assert (R2' : - Om <= val pe14 + val pe13 <= Om) by (rewrite S2; lra).
      destruct (fi_step pe14 pe13 pe15 pe16 pe17 pe18 pe19 pe20 pe21 pe22 F14 F13 R2'
                  Epe15 Epe16 Epe17 Epe18 Epe19 Epe20 Epe21 Epe22)
        as [_ [_ [F21 [F20 [S3 [R3 [F22 V22]]]]]]].
      rewrite S2 in S3, R3, V22.
      set (r3 := r2 - val pe15) in *.
      (* the shrinking rests *)
      assert (Fm := upward2_val_format prec emax).
      assert (TU := fi_two_u_le_1 prec).
      assert (Sh1 := fi_shrink emin prec v (val a0) (val a1) (Fm a0) (Fm a1) eq_refl).
      assert (Sh2 := fi_shrink emin prec r1 (val pe7) (val pe6) (Fm pe7) (Fm pe6) (eq_sym S1)).
      assert (Sh3 := fi_shrink emin prec r2 (val pe14) (val pe13) (Fm pe14) (Fm pe13) (eq_sym S2)).
      assert (Sh4 := fi_shrink_le emin prec r3 (val pe21) (val pe20) (Fm pe21) (Fm pe20) (eq_sym S3)).
      rewrite <- Vsv in Sh1. fold r1 in Sh1. rewrite <- V8 in Sh2. fold r2 in Sh2.
      rewrite <- V15 in Sh3. fold r3 in Sh3. rewrite <- V22 in Sh4.
      assert (Q : 0 <= 2 * bpow radix2 (- prec)) by (generalize (bpow_ge_0 radix2 (- prec)); lra).
      assert (A1 : Rabs r1 <= 2 * bpow radix2 (- prec) * Rabs v).
      { destruct Sh1 as [K|K]; [rewrite K, Rabs_R0; apply Rmult_le_pos; [exact Q|apply Rabs_pos]|lra]. }
      assert (A2 : Rabs r2 <= 2 * bpow radix2 (- prec) * Rabs r1).
      { destruct Sh2 as [K|K]; [rewrite K, Rabs_R0; apply Rmult_le_pos; [exact Q|apply Rabs_pos]|lra]. }
      assert (A3 : Rabs r3 <= 2 * bpow radix2 (- prec) * Rabs r2).
      { destruct Sh3 as [K|K]; [rewrite K, Rabs_R0; apply Rmult_le_pos; [exact Q|apply Rabs_pos]|lra]. }
      (* |r1|, |r2| below Omega: the limbs z1, z2 above -Omega *)
      assert (Av : Rabs v <= Om) by (apply Rabs_le; lra).
      assert (L1 : Rabs r1 < Om).
      { destruct Sh1 as [K|K]; [rewrite K, Rabs_R0; exact Op|].
        apply Rlt_le_trans with (1 := K).
        apply Rle_trans with (Rabs v); [|exact Av].
        rewrite <- (Rmult_1_l (Rabs v)) at 2. apply Rmult_le_compat_r; [apply Rabs_pos|exact TU]. }
      assert (L2 : Rabs r2 < Om).
      { destruct Sh2 as [K|K]; [rewrite K, Rabs_R0; exact Op|].
        apply Rlt_le_trans with (1 := K).
        apply Rle_trans with (Rabs r1); [|lra].
        rewrite <- (Rmult_1_l (Rabs r1)) at 2. apply Rmult_le_compat_r; [apply Rabs_pos|exact TU]. }
      (* the limbs: each the rest rounded up, at most 0 after the head *)
      assert (RUp := fun t => proj1 (proj2 (round_UP_pt radix2 fexp t))).
      assert (Z8 : val pe8 <= 0)
        by (rewrite V8; apply (round_le_generic radix2 fexp Zceil); [apply generic_format_0|lra]).
      assert (Z15 : val pe15 <= 0)
        by (rewrite V15; apply (round_le_generic radix2 fexp Zceil); [apply generic_format_0|lra]).
      assert (Z22 : val pe22 <= 0)
        by (rewrite V22; apply (round_le_generic radix2 fexp Zceil); [apply generic_format_0|lra]).
      assert (G8 := RUp r1). rewrite <- V8 in G8.
      assert (G15 := RUp r2). rewrite <- V15 in G15.
      assert (G22 := RUp r3). rewrite <- V22 in G22.
      (* each pair upper-normalized: r_i <= z_i + z_(i+1) <= z_i = RU(r_i) *)
      assert (P : forall (z w : float) (r : R), val z = ru r -> r <= val z + val w ->
                  val w <= 0 -> ru (val z + val w) = val z).
      { intros z w r Ez K1 K2.
        assert (S := Upward2RealSum.RU_sandwich emin prec r (val z + val w) K1
                       ltac:(rewrite <- Ez; lra)).
        transitivity (ru r); [exact S|symmetry; exact Ez]. }
      assert (UP0 : upper_pair pe1 pe8).
      { split; [exact Fs|split; [exact F8|split]].
        - apply (P pe1 pe8 v Vsv); [unfold r1 in G8; lra|exact Z8].
        - intros K. lra. }
      assert (UP1 : upper_pair pe8 pe15).
      { split; [exact F8|split; [exact F15|split]].
        - apply (P pe8 pe15 r1 V8); [unfold r2 in G15; lra|exact Z15].
        - intros K. exfalso. assert (K1 : r1 <= val pe8) by exact G8.
          rewrite Rabs_left1 in K by exact Z8. apply Rabs_lt_inv in L1. lra. }
      assert (UP2 : upper_pair pe15 pe22).
      { split; [exact F15|split; [exact F22|split]].
        - apply (P pe15 pe22 r2 V15); [unfold r3 in G22; lra|exact Z22].
        - intros K. exfalso. assert (K1 : r2 <= val pe15) by exact G15.
          rewrite Rabs_left1 in K by exact Z15. apply Rabs_lt_inv in L2. lra. }
      assert (Vk : val_k [pe1; pe8; pe15; pe22] = v + (val pe22 - r3)).
      { rewrite 4!val_k_cons, val_k_nil. unfold r3, r2, r1. ring. }
      split.
      { left. split; [|split].
        - repeat constructor; assumption.
        - exact (conj UP0 (conj UP1 (conj UP2 I))).
        - intros K. exfalso. lra. }
      split; [rewrite (xval_k_fin prec emax pe1 _ Fs), Vk; apply upward2_xle_fin; lra|].
      split; [intros _; split; [exact F0|exact Hb1]|].
      intros _ _. split; [exact Fs|]. rewrite Vk.
      (* the excess RU(r3) - r3 <= 2u |r3| <= (2u)^4 |v| *)
      assert (E4 : u4 = (2 * bpow radix2 (- prec)) * (2 * bpow radix2 (- prec)) *
                        (2 * bpow radix2 (- prec)) * (2 * bpow radix2 (- prec))) by ring.
      rewrite E4. set (q := 2 * bpow radix2 (- prec)) in *.
      assert (X4 : val pe22 - r3 <= q * Rabs r3).
      { rewrite <- Rabs_Ropp in Sh4. replace (- (r3 - val pe22)) with (val pe22 - r3) in Sh4 by ring.
        generalize (Rle_abs (val pe22 - r3)). lra. }
      assert (M3 : q * Rabs r3 <= q * (q * Rabs r2)) by (apply Rmult_le_compat_l; [exact Q|exact A3]).
      assert (M2 : q * (q * Rabs r2) <= q * (q * (q * Rabs r1))).
      { apply Rmult_le_compat_l; [exact Q|]. apply Rmult_le_compat_l; [exact Q|exact A2]. }
      assert (M1 : q * (q * (q * Rabs r1)) <= q * (q * (q * (q * Rabs v)))).
      { apply Rmult_le_compat_l; [exact Q|]. apply Rmult_le_compat_l; [exact Q|].
        apply Rmult_le_compat_l; [exact Q|exact A1]. }
      replace (q * q * q * q * Rabs v) with (q * (q * (q * (q * Rabs v)))) by ring.
      lra.
Qed.

End FI4.

Theorem upward_from_interval_4_correct : upward_from_interval_4_spec.
Proof.
intros prec emax Hp He nan_plus nan_minus nan_opp nan_abs nan_const xl0 xl1 xu0 xu1 C.
remember (Upward4Model.upward_from_interval_4 prec emax nan_plus nan_minus nan_opp nan_abs
            nan_const xl0 xl1 xu0 xu1) as r eqn:EK.
symmetry in EK. revert EK.
cbv beta delta [Upward4Model.upward_from_interval_4].
walk_ulet.
intros <-. cbv beta iota zeta.
subst zu0 zu1 zu2 zu3 zn0 zn1 zn2 zn3 em hhu hlu.
destruct C as [E|N].
- (* the empty set: xl0 = +inf, NaNs *)
  assert (El0 := proj1 E).
  assert (Em : IeeeOperations.eq prec emax xl0 (IeeeOperations.pinf prec emax) = true)
    by (rewrite El0; reflexivity).
  rewrite Em. cbv iota.
  assert (Cn := cnan_nan prec emax nan_const).
  assert (EZ : upward_empty_k
                 [IeeeOperations.cnan prec emax nan_const; IeeeOperations.cnan prec emax nan_const;
                  IeeeOperations.cnan prec emax nan_const; IeeeOperations.cnan prec emax nan_const]
                 [IeeeOperations.cnan prec emax nan_const; IeeeOperations.cnan prec emax nan_const;
                  IeeeOperations.cnan prec emax nan_const; IeeeOperations.cnan prec emax nan_const]).
  { split; [exact Cn|split; [exact Cn|split;
      repeat first [apply Forall_nil|apply Forall_cons; [left; exact Cn|]]]]. }
  refine (conj (or_introl EZ) (conj _ (conj _ (conj _ _)))).
  + split; intros _; [exact E|exact EZ].
  + intros x [K _]. rewrite El0 in K. cbn in K. discriminate K.
  + intros [Fl _]. rewrite El0 in Fl. discriminate Fl.
  + intros [Fu _]. exfalso. exact (upwardk_nan_not_finite prec emax _ Cn Fu).
- (* a nonempty interval: each bound peeled *)
  destruct (u2_fi_inputs prec emax nan_opp xl0 xl1 xu0 xu1 N) as [Iu [In Em]].
  rewrite Em. cbv iota.
  rewrite <- Ehhn, <- Ehln in In.
  destruct (fi_lane_correct prec emax nan_plus nan_minus nan_abs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Iu
           Epe1u Epe2u Epe3u Epe4u Epe5u Epe6u Epe7u Epe8u Epe9u Epe10u Epe11u Epe12u Epe13u Epe14u Epe15u Epe16u Epe17u Epe18u Epe19u Epe20u Epe21u Epe22u Ecl1u Ecl2u Ecl3u Ecl4u Ecl5u Ecl6u) as [Bu [Lu [Ru4 Ru3]]].
  destruct (fi_lane_correct prec emax nan_plus nan_minus nan_abs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ In
           Epe1n Epe2n Epe3n Epe4n Epe5n Epe6n Epe7n Epe8n Epe9n Epe10n Epe11n Epe12n Epe13n Epe14n Epe15n Epe16n Epe17n Epe18n Epe19n Epe20n Epe21n Epe22n Ecl1n Ecl2n Ecl3n Ecl4n Ecl5n Ecl6n) as [Bn [Ln [Rn4 Rn3]]].
  rewrite Ehhn, Ehln, (xval_2_neg prec emax nan_opp) in Ln.
  assert (Ln' : xle (xopp (xval_k [pe1n; cl4n; cl5n; cl6n])) (xval_2 xl0 xl1) = true).
  { rewrite <- (xopp_involutive (xval_2 xl0 xl1)), upward_xle_opp. exact Ln. }
  assert (N' := N). destruct N' as [Cl [Cu [X1 [X2 X3]]]].
  assert (NZ : upward_nonempty_k [pe1u; cl4u; cl5u; cl6u] [pe1n; cl4n; cl5n; cl6n]).
  { split; [exact Bu|split; [exact Bn|]].
    split; [exact (xle_trans _ _ _ Ln' (xle_trans _ _ _ X1 Lu))|split].
    - destruct (upward_bound_k_gt_ninf prec emax _ _ Bn) as [_ G].
      change (XInf false) with (xopp (XInf true)). rewrite upward_xlt_opp. exact G.
    - exact (proj2 (upward_bound_k_gt_ninf prec emax _ _ Bu)). }
  refine (conj (or_intror NZ) (conj _ (conj _ (conj _ _)))).
  + split; intros K.
    * elim (upward_empty_not_nonempty_k prec emax _ _ _ _ K NZ).
    * elim (nonempty_not_empty_2 prec emax _ _ _ _ N K).
  + intros x [K1 K2]. split; [exact (xle_trans _ _ _ Ln' K1)|exact (xle_trans _ _ _ K2 Lu)].
  + intros [Fl Fu] lo hi L H Blo Bhi.
    destruct (upward2_xbounds_of (range_1 (fun x : R => x) (in_interval_2 xl0 xl1 xu0 xu1)) _ _
                (conj X1 (conj X2 X3)) (upward2_range_id (in_interval_2 xl0 xl1 xu0 xu1))
                _ _ L H) as [El Eh].
    rewrite (u2_xval_2_fin prec emax xl0 xl1 Fl) in El. injection El as El.
    rewrite (u2_xval_2_fin prec emax xu0 xu1 Fu) in Eh. injection Eh as Eh.
    destruct (Ru3 Fu ltac:(unfold val; rewrite Eh; exact Bhi)) as [Fsu Xu].
    assert (Fnl : finite hhn).
    { rewrite Ehhn. unfold finite. rewrite (u2_neg_finite prec emax nan_opp). exact Fl. }
    assert (Vn : val hhn + val hln = - lo).
    { rewrite Ehhn, Ehln. unfold val. rewrite 2!(u2_neg_val prec emax nan_opp). lra. }
    assert (Bn' : Rabs (val hhn + val hln) <= bpow radix2 (emax - 1))
      by (rewrite Vn, Rabs_Ropp; exact Blo).
    destruct (Rn3 Fnl Bn') as [Fsn Xn].
    rewrite Vn, Rabs_Ropp in Xn. unfold val in Xu. rewrite Eh in Xu.
    split; [split; [exact Fsu|exact Fsn]|]. split; lra.
  + intros [Fsu Fsn] z K. apply (proj1 (upward2_range_id _ _)) in K.
    destruct (Ru4 Fsu) as [Fu Hu]. destruct (Rn4 Fsn) as [Fnl Hn].
    assert (Fl : finite xl0).
    { rewrite Ehhn in Fnl. unfold finite in *. rewrite (u2_neg_finite prec emax nan_opp) in Fnl.
      exact Fnl. }
    rewrite Ehhn, Ehln in Hn. unfold val in Hu, Hn. rewrite 2!(u2_neg_val prec emax nan_opp) in Hn.
    destruct K as [K1 K2].
    rewrite (u2_xval_2_fin prec emax xl0 xl1 Fl) in K1.
    rewrite (u2_xval_2_fin prec emax xu0 xu1 Fu) in K2.
    apply upward2_xle_fin in K1. apply upward2_xle_fin in K2.
    apply Rabs_le. split; lra.
Qed.
