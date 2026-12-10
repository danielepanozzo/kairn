(* The steps of the four-limb sums in the IEEE model, on all values: one operation rounded
   upward, and the blocks of the sums' listings (gen/kernels/upward_add_4.kernel), each as a
   lemma over IEEE floats (docs/developer/design/upward-k.md, "The IEEE layer at four limbs").

   An operation rounded upward of finite operands whose exact result t is at most Omega is
   finite, at least t, at most every number of the format that is at least t and at least
   -Omega (IeeeUpward2SumLane.ru_step), and it is RU(t) as soon as t > -2^emax (ustep): between
   -2^emax and -Omega both the IEEE operation and RU give -Omega. Such an operation is "clean":
   the real model computes the same value. Below -2^emax the IEEE result is -Omega, above the
   value of the real model. U = 2^(emax - prec) is the ulp of the top binade: RU(t) < t + U
   when t is above -2^emax and at most Omega (ru_lt).

   The blocks, with what holds on ALL finite operands (the sign of the error, the upward chain)
   and what holds when the block is clean (the values of the real model, and the error above
   -U):
   - ts_block: two_sum, s = RU(a + b) and the minimum of the two errors computed both ways;
   - fts_block: two_sum_nonpos, the minimum and the maximum of two numbers at most 0, then
     Fast2Sum's two operations;
   - addn_block: the sum of two numbers at most 0;
   - casc_block: the cascade of the heads (gen/kairn_gen/upward_k.py, heads): the difference
     between the operand of larger magnitude and s is exact (Fast2Sum's first step when s is
     RU(a + b), Sterbenz's lemma when s is -Omega below -2^emax), so the two later errors it
     computes are at most 0. *)
From Stdlib Require Import Reals ZArith List Bool Lia Lra.
From Flocq Require Import Core Binary Sterbenz.
From Kairn Require Import IeeeVocabulary IeeeExt IeeeDirected IeeeInterval1.
From Kairn Require Import IeeeUpwardVocabulary IeeeUpwardVocabulary2 IeeeUpwardVocabularyK.
From Kairn Require Import IeeeUpwardMax IeeeUpwardOps.
From Kairn Require IeeeOperations IeeeUpwardOperations IeeeUpwardOps2.
From Kairn Require Upward2RealSum UpwardKRealInvariant IeeeUpward2SumLane IeeeUpward4Glue.
Import ListNotations.
Open Scope R_scope.

Section Steps.
Variable prec emax : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.
Context {prec_lt_emax_ : BinarySingleNaN.Prec_lt_emax prec emax}.

Notation float := (binary_float prec emax).
Notation nan_of := {x : float | is_nan prec emax x = true}.
Variable nan_plus nan_minus : float -> float -> nan_of.
Variable nan_abs : float -> nan_of.
Variable min_nl max_nl : float -> float -> float.
Hypothesis min_ok : IeeeUpwardOperations.min_nl_ok prec emax min_nl.
Hypothesis max_ok : IeeeUpwardOperations.max_nl_ok prec emax max_nl.
(* Every lemma takes all the variables above, in this order: one signature for the lanes. *)
Local Set Default Proof Using "All".

Notation emin := (3 - emax - prec)%Z.
Notation fexp := (FLT_exp emin prec).
Notation format := (generic_format radix2 fexp).
Notation RUf := (round radix2 fexp Zceil).
Notation Om := (omega prec emax).
Notation xv := (@xval prec emax).
Notation add_ru := (IeeeUpwardOperations.add_ru prec emax nan_plus).
Notation sub_ru := (IeeeUpwardOperations.sub_ru prec emax nan_minus).
Notation fabs := (IeeeOperations.abs prec emax nan_abs).
Notation fle := (IeeeOperations.le prec emax).
Notation feq := (IeeeOperations.eq prec emax).
Notation pzero := (IeeeOperations.pzero prec emax).
Notation add_up := (Upward2RealSum.add_up emin prec).
Notation sub_up := (Upward2RealSum.sub_up emin prec).
Notation U := (bpow radix2 (emax - prec)).
Notation T := (bpow radix2 emax).

(** * Constants *)

Lemma prec_pos : (0 < prec)%Z.
Proof. exact prec_gt_0_. Qed.

Lemma prec_emax : (prec < emax)%Z.
Proof. exact prec_lt_emax_. Qed.

Lemma Om_U : Om + U = T.
Proof. unfold omega. ring. Qed.

Lemma U_pos : 0 < U.
Proof. apply bpow_gt_0. Qed.

Lemma U_le_half : 2 * U <= T.
Proof.
generalize prec_pos; intros P.
replace T with (bpow radix2 1 * bpow radix2 (emax - 1)) by (rewrite <- bpow_plus; f_equal; lia).
change (bpow radix2 1) with 2.
apply Rmult_le_compat_l; [lra|]. apply bpow_le. lia.
Qed.

Lemma Om_pos : 0 < Om.
Proof. generalize Om_U U_pos U_le_half; lra. Qed.

Lemma format_Om : format Om.
Proof.
assert (E : Om = pred radix2 fexp T).
{ rewrite pred_bpow. unfold FLT_exp. rewrite Z.max_l by (generalize prec_emax prec_pos; lia).
  generalize Om_U; lra. }
rewrite E. refine (generic_format_pred radix2 fexp T _).
apply generic_format_bpow. unfold FLT_exp. generalize prec_emax prec_pos; lia.
Qed.

Lemma format_mOm : format (- Om).
Proof. apply generic_format_opp. exact format_Om. Qed.

Lemma val_fmt : forall a : float, format (val a).
Proof. intros a. apply generic_format_B2R. Qed.

Lemma val_Om : forall a : float, - Om <= val a <= Om.
Proof. intros a. exact (b2r_Omega prec emax a). Qed.

(* A number of the format below 2^emax in magnitude is at most Omega in magnitude. *)
Lemma fmt_lt_T : forall f, format f -> Rabs f < T -> Rabs f <= Om.
Proof.
intros f F H.
assert (P : Rabs f <= pred radix2 fexp T).
{ refine (pred_ge_gt radix2 fexp (Rabs f) T (generic_format_abs radix2 fexp f F) _ H).
  apply generic_format_bpow. unfold FLT_exp. generalize prec_emax prec_pos; lia. }
rewrite pred_bpow in P. unfold FLT_exp in P.
rewrite Z.max_l in P by (generalize prec_emax prec_pos; lia).
generalize Om_U; lra.
Qed.

Lemma RU_ge_mOm : forall t, - T < t -> - Om <= RUf t.
Proof.
intros t H.
assert (G := Upward2RealSum.RU_ge emin prec t).
destruct (Rle_or_lt 0 (RUf t)) as [P|N]; [generalize Om_pos; lra|].
assert (A : Rabs (RUf t) <= Om).
{ apply fmt_lt_T; [apply (Upward2RealSum.RU_fmt emin prec)|]. rewrite Rabs_left by exact N. lra. }
rewrite Rabs_left in A by exact N. lra.
Qed.

Lemma RU_le_Om : forall t, t <= Om -> RUf t <= Om.
Proof. intros t H. apply (Upward2RealSum.RU_least emin prec); [exact format_Om | exact H]. Qed.

Lemma ulp_le_U : forall t, t <> 0 -> Rabs t < T -> ulp radix2 fexp t <= U.
Proof.
intros t Z H.
rewrite ulp_neq_0 by exact Z. apply bpow_le. unfold cexp, FLT_exp.
assert (M := mag_le_bpow radix2 t emax Z H).
generalize prec_emax prec_pos; lia.
Qed.

(* The gap of the rounding upward below 2^emax. *)
Lemma ru_lt : forall t, - T < t -> t <= Om -> RUf t < t + U.
Proof.
intros t H1 H2.
assert (A : Rabs t < T) by (apply Rabs_def1; generalize Om_U U_pos; lra).
destruct (Req_dec t 0) as [Z|Z].
- subst t. rewrite round_0 by apply valid_rnd_UP. generalize U_pos; lra.
- assert (E := error_lt_ulp radix2 fexp Zceil t Z).
  assert (L := ulp_le_U t Z A).
  apply Rabs_lt_inv in E. lra.
Qed.

(** * One operation rounded upward *)

Lemma ustep :
  forall (z : float) (t : R), xv z = xru prec emax (XFin t) -> t <= Om ->
  finite z /\ t <= val z /\
  (forall g : R, format g -> - Om <= g -> t <= g -> val z <= g) /\
  (- T < t -> val z = RUf t).
Proof.
intros z t E Ht.
destruct (IeeeUpward2SumLane.ru_step prec emax z t E Ht) as [F [L [G R]]].
split; [exact F|]. split; [exact L|]. split; [exact G|].
intros Ht'. destruct (Rlt_or_le (- Om) (val z)) as [C|C]; [now apply R|].
assert (Vz : val z = - Om) by (generalize (val_Om z); lra).
assert (R1 : RUf t <= - Om).
{ apply (Upward2RealSum.RU_least emin prec); [exact format_mOm | lra]. }
generalize (RU_ge_mOm t Ht'). lra.
Qed.

Lemma uadd :
  forall z a b : float, z = add_ru a b -> finite a -> finite b -> val a + val b <= Om ->
  finite z /\ val a + val b <= val z /\
  (forall g : R, format g -> - Om <= g -> val a + val b <= g -> val z <= g) /\
  (- T < val a + val b -> val z = add_up (val a) (val b)).
Proof.
intros z a b -> Fa Fb K. apply ustep; [exact (add_ru_finite prec emax nan_plus a b Fa Fb)|exact K].
Qed.

Lemma usub :
  forall z a b : float, z = sub_ru a b -> finite a -> finite b -> val a - val b <= Om ->
  finite z /\ val a - val b <= val z /\
  (forall g : R, format g -> - Om <= g -> val a - val b <= g -> val z <= g) /\
  (- T < val a - val b -> val z = sub_up (val a) (val b)).
Proof.
intros z a b -> Fa Fb K. apply ustep; [|exact K].
exact (IeeeUpwardOps2.sub_ru_finite prec emax nan_minus a b Fa Fb).
Qed.

Lemma umin : forall z a b : float, z = min_nl a b -> finite a -> finite b ->
  finite z /\ val z = Rmin (val a) (val b).
Proof. exact (IeeeUpward2SumLane.min_step prec emax min_nl min_ok). Qed.

Lemma umax : forall z a b : float, z = max_nl a b -> finite a -> finite b ->
  finite z /\ val z = Rmax (val a) (val b).
Proof. exact (IeeeUpward2SumLane.max_step prec emax max_nl max_ok). Qed.

(** * The blocks *)

(* two_sum: s = RU(a + b), e = min(RU(RU(a - s) + b), RU(RU(b - s) + a)). *)
Lemma ts_block :
  forall a b s d1 e1 d2 e2 e : float,
  s = add_ru a b -> d1 = sub_ru a s -> e1 = add_ru d1 b -> d2 = sub_ru b s ->
  e2 = add_ru d2 a -> e = min_nl e1 e2 ->
  finite a -> finite b -> val a + val b <= Om ->
  (finite s /\ finite d1 /\ finite e1 /\ finite d2 /\ finite e2 /\ finite e) /\
  val a + val b <= val s /\
  (forall g : R, format g -> - Om <= g -> val a + val b <= g -> val s <= g) /\
  val e <= 0 /\ val a + val b - val s <= val e /\
  (- T < val a + val b ->
   val s = add_up (val a) (val b) /\ val d1 = sub_up (val a) (val s) /\
   val e1 = add_up (val d1) (val b) /\ val d2 = sub_up (val b) (val s) /\
   val e2 = add_up (val d2) (val a) /\ val e = Rmin (val e1) (val e2) /\
   val s < val a + val b + U /\ - U < val e).
Proof.
intros a b s d1 e1 d2 e2 e Es Ed1 Ee1 Ed2 Ee2 Ee Fa Fb K.
destruct (uadd s a b Es Fa Fb K) as [Fs [Ls [Gs Rs]]].
assert (Ka : - Om <= val a <= Om) by apply val_Om.
assert (Kb : - Om <= val b <= Om) by apply val_Om.
destruct (usub d1 a s Ed1 Fa Fs ltac:(lra)) as [Fd1 [Ld1 [Gd1 Rd1]]].
assert (D1 : val d1 <= - val b).
{ apply Gd1; [apply generic_format_opp, val_fmt | lra | lra]. }
destruct (uadd e1 d1 b Ee1 Fd1 Fb ltac:(generalize Om_pos; lra)) as [Fe1 [Le1 [Ge1 Re1]]].
assert (E1 : val e1 <= 0).
{ apply Ge1; [apply generic_format_0 | generalize Om_pos; lra | lra]. }
destruct (usub d2 b s Ed2 Fb Fs ltac:(lra)) as [Fd2 [Ld2 [Gd2 Rd2]]].
assert (D2 : val d2 <= - val a).
{ apply Gd2; [apply generic_format_opp, val_fmt | lra | lra]. }
destruct (uadd e2 d2 a Ee2 Fd2 Fa ltac:(generalize Om_pos; lra)) as [Fe2 [Le2 [Ge2 Re2]]].
assert (E2 : val e2 <= 0).
{ apply Ge2; [apply generic_format_0 | generalize Om_pos; lra | lra]. }
destruct (umin e e1 e2 Ee Fe1 Fe2) as [Fe Ve].
split; [tauto|]. split; [exact Ls|]. split; [exact Gs|].
assert (Mn : Rmin (val e1) (val e2) <= 0) by (apply Rmin_case; lra).
assert (Mg : val a + val b - val s <= Rmin (val e1) (val e2)) by (apply Rmin_case; lra).
split; [rewrite Ve; exact Mn|]. split; [rewrite Ve; exact Mg|].
intros Ht. assert (Vs := Rs Ht).
assert (Gap : val s < val a + val b + U).
{ rewrite Vs. apply ru_lt; [exact Ht | exact K]. }
assert (UT := Om_U).
split; [exact Vs|].
split; [apply Rd1; lra|]. split; [apply Re1; lra|].
split; [apply Rd2; lra|]. split; [apply Re2; lra|].
split; [exact Ve|]. split; [exact Gap|]. rewrite Ve. lra.
Qed.

(* two_sum_nonpos: m = min(a, b), M = max(a, b), s = RU(m + M), e = RU(RU(m - s) + M), on two
   numbers at most 0. *)
Lemma fts_block :
  forall a b m M s d e : float,
  m = min_nl a b -> M = max_nl a b -> s = add_ru m M -> d = sub_ru m s -> e = add_ru d M ->
  finite a -> finite b -> val a <= 0 -> val b <= 0 ->
  (finite m /\ finite M /\ finite s /\ finite d /\ finite e) /\
  val m = Rmin (val a) (val b) /\ val M = Rmax (val a) (val b) /\
  val s <= 0 /\ val a + val b <= val s /\ (- Om < val s -> - Om < val a + val b) /\
  val e <= 0 /\ val a + val b - val s <= val e /\
  (- T < val a + val b ->
   val s = add_up (val m) (val M) /\ val d = sub_up (val m) (val s) /\
   val e = add_up (val d) (val M) /\ val s < val a + val b + U /\ - U < val e).
Proof.
intros a b m M s d e Em EM Es Ed Ee Fa Fb Na Nb.
destruct (umin m a b Em Fa Fb) as [Fm Vm].
destruct (umax M a b EM Fa Fb) as [FM VM].
assert (S : val m + val M = val a + val b) by (rewrite Vm, VM; apply Upward2RealSum.Rmin_Rmax_sum).
assert (Nm : val m <= 0) by (rewrite Vm; apply Rmin_case; lra).
assert (NM : val M <= 0) by (rewrite VM; apply Rmax_case; lra).
assert (Op := Om_pos).
destruct (uadd s m M Es Fm FM ltac:(lra)) as [Fs [Ls [Gs Rs]]].
assert (Sn : val s <= 0) by (apply Gs; [apply generic_format_0 | lra | lra]).
assert (KM : - Om <= val M <= Om) by apply val_Om.
destruct (usub d m s Ed Fm Fs ltac:(lra)) as [Fd [Ld [Gd Rd]]].
assert (D : val d <= - val M) by (apply Gd; [apply generic_format_opp, val_fmt | lra | lra]).
destruct (uadd e d M Ee Fd FM ltac:(lra)) as [Fe [Le [Ge Re]]].
assert (En : val e <= 0) by (apply Ge; [apply generic_format_0 | lra | lra]).
split; [tauto|]. split; [exact Vm|]. split; [exact VM|].
split; [exact Sn|]. split; [lra|].
split.
{ intros Hs. destruct (Rlt_or_le (- Om) (val a + val b)) as [C|C]; [exact C|].
  assert (S1 : val s <= - Om) by (apply Gs; [exact format_mOm | lra | lra]). lra. }
split; [exact En|]. split; [lra|].
intros Ht.
assert (Vs : val s = add_up (val m) (val M)) by (apply Rs; lra).
assert (Gap : val s < val a + val b + U).
{ rewrite Vs. unfold Upward2RealSum.add_up. rewrite S. apply ru_lt; [exact Ht | lra]. }
assert (UT := Om_U). assert (UP := U_pos).
split; [exact Vs|]. split; [apply Rd; lra|]. split; [apply Re; lra|].
split; [exact Gap|]. lra.
Qed.

(* The sum of two numbers at most 0. *)
Lemma addn_block :
  forall v a b : float, v = add_ru a b -> finite a -> finite b -> val a <= 0 -> val b <= 0 ->
  finite v /\ val v <= 0 /\ val a + val b <= val v /\
  (- T < val a + val b -> val v = add_up (val a) (val b)).
Proof.
intros v a b Ev Fa Fb Na Nb. assert (Op := Om_pos).
destruct (uadd v a b Ev Fa Fb ltac:(lra)) as [Fv [Lv [Gv Rv]]].
split; [exact Fv|]. split; [apply Gv; [apply generic_format_0 | lra | lra]|].
split; [exact Lv | exact Rv].
Qed.

(* A sum with a number at most 0 is at most the other operand (the head line). *)
Lemma head_mono :
  forall a b s : float, val b <= 0 -> val a + val b <= val s ->
  (forall g : R, format g -> - Om <= g -> val a + val b <= g -> val s <= g) ->
  val s <= val a.
Proof.
intros a b s Nb _ G. apply G; [apply val_fmt | apply val_Om | lra].
Qed.

(* The cascade of the heads: with s, e the two_sum of the heads a, b (s finite), big and small
   the heads of larger and smaller magnitude (selected by |b| <= |a|), d = RU(big - s),
   c = RU(d - e), f = RU(small + c), g = RU(c - f), h = RU(small + g): f and h are at most 0,
   because big - s is exact. *)
Lemma casc_block :
  forall (a b s e : float) (ab bb : float) (le : bool) (big small d c f g h : float),
  finite a -> finite b -> finite s -> finite e ->
  val a + val b <= Om -> val a + val b <= val s ->
  (forall g : R, format g -> - Om <= g -> val a + val b <= g -> val s <= g) ->
  (- T < val a + val b -> val s = add_up (val a) (val b)) ->
  val e <= 0 -> val a + val b - val s <= val e ->
  ab = fabs b -> bb = fabs a -> le = fle ab bb ->
  big = (if le then a else b) -> small = (if le then b else a) ->
  d = sub_ru big s -> c = sub_ru d e -> f = add_ru small c -> g = sub_ru c f -> h = add_ru small g ->
  (finite ab /\ finite bb /\ finite big /\ finite small /\ finite d /\ finite c /\ finite f /\
   finite g /\ finite h) /\
  val ab = Rabs (val b) /\ val bb = Rabs (val a) /\ le = Rle_bool (val ab) (val bb) /\
  val big = (if le then val a else val b) /\ val small = (if le then val b else val a) /\
  val f <= 0 /\ val h <= 0 /\ val a + val b <= val s + val e + val f + val h /\
  (- T < val a + val b ->
   val d = sub_up (val big) (val s) /\ val c = sub_up (val d) (val e) /\
   val f = add_up (val small) (val c) /\ val g = sub_up (val c) (val f) /\
   val h = add_up (val small) (val g) /\ - U < val f /\ - U < val h).
Proof.
intros a b s e ab bb le big small d c f g h Fa Fb Fs Fe K Ls Gs Rs Ne Le
  Eab Ebb Ele Ebig Esmall Ed Ec Ef Eg Eh.
destruct (IeeeUpward4Glue.g_abs ab b Eab Fb) as [Fab Vab].
destruct (IeeeUpward4Glue.g_abs bb a Ebb Fa) as [Fbb Vbb].
assert (Vle := IeeeUpward4Glue.g_le le ab bb Ele Fab Fbb).
destruct (IeeeUpward4Glue.g_sel big le a b Ebig Fa Fb) as [Fbig Vbig].
destruct (IeeeUpward4Glue.g_sel small le b a Esmall Fb Fa) as [Fsmall Vsmall].
assert (Op := Om_pos). assert (UT := Om_U). assert (UP := U_pos). assert (UH := U_le_half).
assert (Ka := val_Om a). assert (Kb := val_Om b).
assert (BS : val big + val small = val a + val b /\ Rabs (val small) <= Rabs (val big)).
{ rewrite Vbig, Vsmall. rewrite Vle, Vab, Vbb.
  destruct (Rle_bool_spec (Rabs (val b)) (Rabs (val a))) as [C|C]; split; lra. }
destruct BS as [Sbs Mbs].
assert (Ksm : - Om <= val small <= Om) by apply val_Om.
assert (Kbg : - Om <= val big <= Om) by apply val_Om.
(* big - s is exact: Fast2Sum's first step when s = RU(a + b), Sterbenz's lemma when s is
   -Omega below -2^emax *)
assert (X : format (val big - val s)).
{ destruct (Rlt_or_le (- T) (val a + val b)) as [C|C].
  - rewrite (Rs C). unfold Upward2RealSum.add_up. rewrite <- Sbs.
    replace (val big - RUf (val big + val small)) with (- (RUf (val big + val small) - val big)) by ring.
    apply generic_format_opp.
    apply (Upward2RealSum.fast2sum_first_exact emin prec Zceil); try apply val_fmt; exact Mbs.
  - assert (Vs : val s = - Om).
    { assert (S1 : val s <= - Om) by (apply Gs; [exact format_mOm | lra | lra]).
      generalize (val_Om s). lra. }
    assert (Nb : val big <= - (T / 2)).
    { destruct (Rle_or_lt 0 (val big)) as [P|P].
      - rewrite (Rabs_pos_eq (val big)) in Mbs by exact P. apply Rabs_le_inv in Mbs. lra.
      - rewrite (Rabs_left (val big)) in Mbs by exact P. apply Rabs_le_inv in Mbs. lra. }
    rewrite Vs. replace (val big - - Om) with (Om - - val big) by ring.
    apply sterbenz.
    all: first [typeclasses eauto | exact format_Om | apply generic_format_opp, val_fmt | lra]. }
assert (Kd : val big - val s <= Om) by lra.
destruct (usub d big s Ed Fbig Fs Kd) as [Fd [Ld [Gd Rd]]].
assert (Dt : - T < val big - val s).
{ destruct (Rlt_or_le (- T) (val a + val b)) as [C|C].
  - assert (G2 : val s < val a + val b + U) by (rewrite (Rs C); apply ru_lt; lra). lra.
  - assert (Vs : val s = - Om).
    { assert (S1 : val s <= - Om) by (apply Gs; [exact format_mOm | lra | lra]).
      generalize (val_Om s). lra. }
    lra. }
assert (Dm : - Om <= val big - val s).
{ assert (A : Rabs (val big - val s) <= Om) by (apply fmt_lt_T; [exact X | apply Rabs_def1; lra]).
  apply Rabs_le_inv in A. lra. }
assert (Vd : val d = val big - val s).
{ apply Rle_antisym; [apply Gd; [exact X | exact Dm | lra] | exact Ld]. }
destruct (usub c d e Ec Fd Fe ltac:(lra)) as [Fc [Lc [Gc Rc]]].
assert (C1 : val c <= - val small) by (apply Gc; [apply generic_format_opp, val_fmt | lra | lra]).
destruct (uadd f small c Ef Fsmall Fc ltac:(lra)) as [Ff [Lf [Gf Rf]]].
assert (F1 : val f <= 0) by (apply Gf; [apply generic_format_0 | lra | lra]).
destruct (usub g c f Eg Fc Ff ltac:(lra)) as [Fg [Lg [Gg Rg]]].
assert (G1 : val g <= - val small) by (apply Gg; [apply generic_format_opp, val_fmt | lra | lra]).
destruct (uadd h small g Eh Fsmall Fg ltac:(lra)) as [Fh [Lh [Gh Rh]]].
assert (H1 : val h <= 0) by (apply Gh; [apply generic_format_0 | lra | lra]).
split; [tauto|]. split; [exact Vab|]. split; [exact Vbb|]. split; [exact Vle|].
split; [exact Vbig|]. split; [exact Vsmall|]. split; [exact F1|]. split; [exact H1|].
split; [lra|].
intros Ht.
assert (G2 : val s < val a + val b + U) by (rewrite (Rs Ht); apply ru_lt; lra).
assert (Vd' : val d = sub_up (val big) (val s)) by (apply Rd; lra).
assert (Vc : val c = sub_up (val d) (val e)) by (apply Rc; lra).
assert (Vf : val f = add_up (val small) (val c)) by (apply Rf; lra).
assert (Vg : val g = sub_up (val c) (val f)) by (apply Rg; lra).
assert (Vh : val h = add_up (val small) (val g)) by (apply Rh; lra).
split; [exact Vd'|]. split; [exact Vc|]. split; [exact Vf|]. split; [exact Vg|].
split; [exact Vh|]. split; lra.
Qed.

(** * The pairs of a candidate *)

Lemma ulp_le_Om : forall x, Rabs x <= Om -> ulp radix2 fexp x <= U.
Proof.
intros x H. assert (Op := Om_pos). assert (UT := Om_U). assert (UP := U_pos).
apply Rle_trans with (ulp radix2 fexp Om).
- refine (ulp_le radix2 fexp x Om _). rewrite (Rabs_pos_eq Om) by lra. exact H.
- apply ulp_le_U; [lra|]. rewrite Rabs_pos_eq by lra. lra.
Qed.

(* Below a number h of the format within Omega, the next one is at least h - U. *)
Lemma pred_gap : forall h, format h -> Rabs h <= Om -> h - U <= pred radix2 fexp h.
Proof.
intros h F A.
destruct (Rlt_or_le 0 h) as [P|N].
- assert (E := pred_plus_ulp radix2 fexp h P F).
  assert (L : ulp radix2 fexp (pred radix2 fexp h) <= U).
  { apply ulp_le_Om.
    assert (G0 := pred_ge_0 radix2 fexp h P F). assert (Le := pred_le_id radix2 fexp h).
    rewrite Rabs_pos_eq by exact G0. rewrite Rabs_pos_eq in A by lra. lra. }
  lra.
- assert (E : pred radix2 fexp h = h - ulp radix2 fexp (- h)).
  { replace h with (- - h) at 1 by ring. rewrite pred_opp.
    rewrite succ_eq_pos by lra. ring. }
  assert (L : ulp radix2 fexp (- h) <= U) by (apply ulp_le_Om; rewrite Rabs_Ropp; exact A).
  lra.
Qed.

(* A pair (h, l), l at most 0, whose test RU(h + l) = h passes in the IEEE model (v = h for
   v the IEEE sum, b the IEEE comparison), with h above -Omega: the sum is above -Omega, so the
   IEEE sum is RU(h + l), and l is above -U. *)
Lemma test_pair :
  forall (v h l : float) (b : bool),
  v = add_ru h l -> b = IeeeOperations.eq prec emax v h -> b = true ->
  finite h -> finite l -> val l <= 0 -> - Om < val h ->
  RUf (val h + val l) = val h /\ - U < val l.
Proof.
intros v h l b Ev Eb Bt Fh Fl Nl Hh.
assert (Kh := val_Om h). assert (Op := Om_pos). assert (UT := Om_U). assert (UP := U_pos).
destruct (uadd v h l Ev Fh Fl ltac:(lra)) as [Fv [Lv [Gv Rv]]].
assert (Vb := IeeeUpward4Glue.g_eq b v h Eb Fv Fh).
rewrite Bt in Vb. destruct (Req_bool_spec (val v) (val h)) as [Q|Q]; [|discriminate].
assert (Ht : - Om < val h + val l).
{ destruct (Rlt_or_le (- Om) (val h + val l)) as [C|C]; [exact C|].
  assert (S1 : val v <= - Om) by (apply Gv; [exact format_mOm | lra | lra]). lra. }
assert (R : RUf (val h + val l) = val h).
{ transitivity (val v); [symmetry; apply Rv; lra | exact Q]. }
split; [exact R|].
assert (N := proj1 (UpwardKRealInvariant.unorm_iff emin prec (val h) (val l) (val_fmt h)) (eq_sym R)).
assert (G := pred_gap (val h) (val_fmt h) ltac:(apply Rabs_le; lra)).
lra.
Qed.

(* The last pair of a candidate, a two_sum_nonpos (fts_block) or a two_sum (ts_block) that is
   clean: upper-normalized by construction (Upward2RealSum). *)
Lemma fts_unorm :
  forall a b m M s d e : float,
  val m = Rmin (val a) (val b) -> val M = Rmax (val a) (val b) ->
  val s = add_up (val m) (val M) -> val d = sub_up (val m) (val s) -> val e = add_up (val d) (val M) ->
  RUf (val s + val e) = val s.
Proof.
intros a b m M s d e Vm VM Vs Vd Ve.
assert (N := Upward2RealSum.two_sum_nonpos_normalized emin prec (val a) (val b) (val_fmt a) (val_fmt b)).
unfold Upward2RealSum.two_sum_nonpos, Upward2RealSum.fast_two_sum in N. cbn [fst snd] in N.
unfold Upward2RealSum.upper_normalized in N.
rewrite <- Vm, <- VM, <- Vs, <- Vd, <- Ve in N. symmetry. exact N.
Qed.

Lemma ts_unorm :
  forall a b s d1 e1 d2 e2 e : float,
  val s = add_up (val a) (val b) -> val d1 = sub_up (val a) (val s) ->
  val e1 = add_up (val d1) (val b) -> val d2 = sub_up (val b) (val s) ->
  val e2 = add_up (val d2) (val a) -> val e = Rmin (val e1) (val e2) ->
  RUf (val s + val e) = val s.
Proof.
intros a b s d1 e1 d2 e2 e Vs Vd1 Ve1 Vd2 Ve2 Ve.
assert (N := Upward2RealSum.two_sum_normalized emin prec (val a) (val b) (val_fmt b)).
unfold Upward2RealSum.two_sum in N. cbn [fst snd] in N.
unfold Upward2RealSum.upper_normalized in N.
rewrite <- Vs, <- Vd1, <- Ve1, <- Vd2, <- Ve2, <- Ve in N. symmetry. exact N.
Qed.

(* An upper-normalized pair (h, l) with h within Omega: l is above -U. *)
Lemma unorm_gap : forall h l : float, RUf (val h + val l) = val h -> - U < val l.
Proof.
intros h l R.
assert (N := proj1 (UpwardKRealInvariant.unorm_iff emin prec (val h) (val l) (val_fmt h)) (eq_sym R)).
assert (G := pred_gap (val h) (val_fmt h) ltac:(apply Rabs_le; apply val_Om)).
lra.
Qed.

(** * The blocks, as a lane uses them *)

Lemma sum_le_Om : forall a b : float, val b <= 0 -> val a + val b <= Om.
Proof. intros a b N. generalize (val_Om a). lra. Qed.

(* A two-sum on all values: finite, its error at most 0, the total moved up, the sum at most
   Omega, and at most a when b is at most 0 (the head line). When the sum is above -Omega, the
   operands' sum is too, so the block is clean and its pair is upper-normalized. *)
Lemma ts_w :
  forall a b s d1 e1 d2 e2 e : float,
  s = add_ru a b -> d1 = sub_ru a s -> e1 = add_ru d1 b -> d2 = sub_ru b s ->
  e2 = add_ru d2 a -> e = min_nl e1 e2 ->
  finite a -> finite b -> val a + val b <= Om ->
  finite s /\ finite e /\ val e <= 0 /\ val a + val b <= val s + val e /\ val s <= Om /\
  (val b <= 0 -> val s <= val a) /\
  (- Om < val s -> RUf (val s + val e) = val s).
Proof.
intros a b s d1 e1 d2 e2 e Es Ed1 Ee1 Ed2 Ee2 Ee Fa Fb K.
destruct (ts_block a b s d1 e1 d2 e2 e Es Ed1 Ee1 Ed2 Ee2 Ee Fa Fb K)
  as [[Fs [_ [_ [_ [_ Fe]]]]] [Ls [Gs [Ne [Le Cl]]]]].
assert (Op := Om_pos). assert (UT := Om_U). assert (UP := U_pos).
split; [exact Fs|]. split; [exact Fe|]. split; [exact Ne|]. split; [lra|].
split; [apply Gs; [exact format_Om | lra | lra]|].
split; [intros Nb; exact (head_mono a b s Nb Ls Gs)|].
intros Hs.
assert (Ht : - T < val a + val b).
{ destruct (Rlt_or_le (- Om) (val a + val b)) as [C|C]; [lra|].
  assert (S1 : val s <= - Om) by (apply Gs; [exact format_mOm | lra | lra]). lra. }
destruct (Cl Ht) as [Vs [Vd1 [Ve1 [Vd2 [Ve2 [Ve _]]]]]].
exact (ts_unorm a b s d1 e1 d2 e2 e Vs Vd1 Ve1 Vd2 Ve2 Ve).
Qed.

(* A two_sum_nonpos on all values, the same way. *)
Lemma fts_w :
  forall a b m M s d e : float,
  m = min_nl a b -> M = max_nl a b -> s = add_ru m M -> d = sub_ru m s -> e = add_ru d M ->
  finite a -> finite b -> val a <= 0 -> val b <= 0 ->
  finite s /\ finite e /\ val s <= 0 /\ val e <= 0 /\ val a + val b <= val s + val e /\
  (- Om < val s -> RUf (val s + val e) = val s).
Proof.
intros a b m M s d e Em EM Es Ed Ee Fa Fb Na Nb.
destruct (fts_block a b m M s d e Em EM Es Ed Ee Fa Fb Na Nb)
  as [[_ [_ [Fs [_ Fe]]]] [Vm [VM [Ns [Ls [Ts [Ne [Le Cl]]]]]]]].
split; [exact Fs|]. split; [exact Fe|]. split; [exact Ns|]. split; [exact Ne|]. split; [lra|].
intros Hs. assert (Ht : - T < val a + val b) by (generalize (Ts Hs) Om_U U_pos; lra).
destruct (Cl Ht) as [Vs [Vd [Ve _]]].
exact (fts_unorm a b m M s d e Vm VM Vs Vd Ve).
Qed.

(* The test of two consecutive pairs (UpwardKReal.test on three limbs), passed in the IEEE
   model, with a first limb above -Omega: both pairs are upper-normalized, and the third limb is
   above -Omega. *)
Lemma test2 :
  forall (c0 c1 c2 t1 t3 : float) (b2 b4 b5 : bool),
  t1 = add_ru c0 c1 -> b2 = feq t1 c0 -> t3 = add_ru c1 c2 -> b4 = feq t3 c1 -> b5 = andb b2 b4 ->
  b5 = true -> finite c0 -> finite c1 -> finite c2 -> val c1 <= 0 -> val c2 <= 0 -> - Om < val c0 ->
  RUf (val c0 + val c1) = val c0 /\ RUf (val c1 + val c2) = val c1 /\ - Om < val c2.
Proof.
intros c0 c1 c2 t1 t3 b2 b4 b5 E1 E2 E3 E4 E5 B F0 F1 F2 N1 N2 H0.
rewrite E5 in B. apply andb_prop in B. destruct B as [B2 B4].
assert (UO : U <= Om) by (generalize U_le_half Om_U; lra).
destruct (test_pair t1 c0 c1 b2 E1 E2 B2 F0 F1 N1 H0) as [R1 G1].
destruct (test_pair t3 c1 c2 b4 E3 E4 B4 F1 F2 N2 ltac:(lra)) as [R2 G2].
split; [exact R1|]. split; [exact R2|]. lra.
Qed.

(** * A head and its later limbs after the specials, for any number of limbs *)

Fixpoint ru_pairs (l : list float) : Prop :=
  match l with
  | a :: ((b :: _) as t) => RUf (val a + val b) = val a /\ ru_pairs t
  | _ => True
  end.

Lemma val_k_nonpos : forall t : list float, Forall (fun a => val a <= 0) t -> val_k t <= 0.
Proof.
induction t as [|a t IH]; intros N; unfold val_k in *; cbn [fold_right] in *; [lra|].
inversion N as [|? ? Na Nt]; subst. specialize (IH Nt). lra.
Qed.

Lemma upper_pair_nonpos : forall h l : float, upper_pair h l -> val l <= 0.
Proof.
intros h l [_ [_ [E _]]].
assert (G := Upward2RealSum.RU_ge emin prec (val h + val l)).
unfold ru_real, ieee_emin in E. lra.
Qed.

(* Pairs normalized in the real model, from a first limb strictly within Omega and later limbs
   at most 0: upper pairs (each later limb is above -U, so within Omega too). *)
Lemma ru_pairs_upper :
  forall (l : list float) (a : float), - Om < val a < Om ->
  Forall (fun c => finite c) (a :: l) -> Forall (fun c => val c <= 0) l -> ru_pairs (a :: l) ->
  upper_pairs (a :: l).
Proof.
induction l as [|b l IH]; intros a Ha Fl Nl P; [exact I|].
inversion Fl as [|? ? Fa Fl']; subst. inversion Fl' as [|? ? Fb _]; subst.
inversion Nl as [|? ? Nb Nl']; subst.
destruct P as [Pab P'].
split.
- split; [exact Fa|]. split; [exact Fb|]. split.
  + unfold ru_real, ieee_emin. exact Pab.
  + intros E. assert (A : Rabs (val a) < Om) by (apply Rabs_def1; lra). lra.
- apply IH; [|exact Fl'|exact Nl'|exact P'].
  assert (G := unorm_gap a b Pab). generalize U_le_half Om_U Om_pos; lra.
Qed.

Lemma upper_pairs_zeros :
  forall (t : list float) (h : float), finite h -> upper_pairs (h :: map (fun _ => pzero) t).
Proof.
induction t as [|a t IH]; intros h Fh; [exact I|].
cbn [map]. split; [|apply IH; reflexivity].
split; [exact Fh|]. split; [reflexivity|]. split.
- unfold ru_real, ieee_emin. change (val pzero) with 0. rewrite Rplus_0_r.
  apply (Upward2RealSum.RU_id emin prec). apply val_fmt.
- intros _. reflexivity.
Qed.

(* The specials of a lane on a finite head h and later limbs t: the limbs kept when the head is
   strictly within Omega, else zeros. On limbs above the exact value X, at most 0, normalized
   when the head is above -Omega, the result is a bound above X. *)
Lemma specials_k :
  forall (X : R) (h : float) (t : list float) (c : bool),
  finite h -> Forall (fun a => finite a) t -> Forall (fun a => val a <= 0) t ->
  X <= val_k (h :: t) -> (- Om < val h -> ru_pairs (h :: t)) ->
  c = negb (Rlt_bool (Rabs (val h)) Om) ->
  upward_bound_k (h :: map (fun a => if c then pzero else a) t) /\
  xle (XFin X) (xval_k (h :: map (fun a => if c then pzero else a) t)) = true.
Proof.
intros X h t c Fh Ft Nt HX P Ec.
assert (Kh := val_Om h). assert (St := val_k_nonpos t Nt).
assert (Vk : val_k (h :: t) = val h + val_k t) by reflexivity.
destruct (Rlt_bool_spec (Rabs (val h)) Om) as [Q|Q]; cbn [negb] in Ec; subst c.
- assert (M : map (fun a : float => if false then pzero else a) t = t).
  { clear. induction t as [|a t IH]; [reflexivity|]. cbn [map]. rewrite IH. reflexivity. }
  rewrite M. assert (Q' := Rabs_def2 _ _ Q). split.
  + left. split; [constructor; assumption|]. split.
    * apply ru_pairs_upper; [lra|constructor; assumption|exact Nt|apply P; lra].
    * intros E. lra.
  + unfold xval_k. unfold finite in Fh. rewrite Fh. cbn [xle]. apply Rle_bool_true. exact HX.
- change (map (fun a : float => if true then pzero else a) t) with (map (fun _ : float => pzero) t).
  split.
  + left. split; [|split; [apply upper_pairs_zeros; exact Fh|]].
    * constructor; [exact Fh|]. clear. induction t as [|a t IH]; constructor; [reflexivity|exact IH].
    * intros _. clear. induction t as [|a t IH]; constructor; [exists false; reflexivity|exact IH].
  + unfold xval_k. unfold finite in Fh. rewrite Fh. cbn [xle]. apply Rle_bool_true.
    assert (Z : val_k (map (fun _ : float => pzero) t) = 0).
    { clear. induction t as [|a t IH]; [reflexivity|].
      unfold val_k in *. cbn [map fold_right] in *. rewrite IH. change (val pzero) with 0. ring. }
    assert (Vz : val_k (h :: map (fun _ : float => pzero) t) = val h + val_k (map (fun _ => pzero) t))
      by reflexivity.
    rewrite Vz, Z. lra.
Qed.

(* The first limbs of an upper expansion: finite, the later ones at most 0. *)
Lemma upper_exp_4 :
  forall a b c d : float, upper_exp [a; b; c; d] ->
  finite a /\ finite b /\ finite c /\ finite d /\ val b <= 0 /\ val c <= 0 /\ val d <= 0.
Proof.
intros a b c d [F [[P1 [P2 [P3 _]]] _]].
inversion F as [|? ? Fa F1]; subst. inversion F1 as [|? ? Fb F2]; subst.
inversion F2 as [|? ? Fc F3]; subst. inversion F3 as [|? ? Fd _]; subst.
split; [exact Fa|]. split; [exact Fb|]. split; [exact Fc|]. split; [exact Fd|].
split; [exact (upper_pair_nonpos _ _ P1)|].
split; [exact (upper_pair_nonpos _ _ P2)|exact (upper_pair_nonpos _ _ P3)].
Qed.

End Steps.
