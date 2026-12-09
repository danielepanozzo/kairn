(* One lane of the two-limb sum family in the IEEE model, on all values
   (docs/developer/design/upward-multi.md, "How they are to be proved"): the steps "out of range
   and special values" (directly in IEEE, by the upward chain) and "in range" (through the bridge
   rounded upward and the real model) of the kernels upward_add_2, upward_sub_2, upward_width_2,
   upward_radius_2 (one lane of upward_add_2 each) and upward_add_num_2.

   A lane of upward_add_2 adds two bounds (a, al) and (b, bl) of the operands on the same side:
   the upper bounds on lane 0, the negated lower bounds on lane 1. Its listing is the core, 25
   operations rounded upward and minima (add_core: two_sum, two_sum_nonpos, c, two_sum, w,
   two_sum), then the specials (specials: the head +infinity when the heads' sum s is +infinity,
   the second limb 0 when the head is not below Omega in magnitude). upward_add_2_lanes: the
   generated function is the two lanes, by computation. A lane of upward_add_num_2 adds the
   number t (lane 0) or -t (lane 1) to a bound: its core is two_sum, c, two_sum (add_num_core),
   followed by the same specials, then by the select on a number t that is not finite
   (upward_add_num_2_lanes).

   What is proved, for every precision and every emax (the in-range lemmas from precision 6):
   - ru_step, add_step, sub_step: an operation rounded up of finite operands whose exact result
     t is at most Omega is finite, at least t, at most every number of the format at least t
     and at least -Omega, and is RU(t) when it is above -Omega (IeeeDirected.xru_real: below
     -Omega the IEEE result is -Omega, where the real model's RU(t) is below -Omega);
   - add_core_ok, add_num_core_ok: on finite bounds whose heads' sum is at most Omega, the core
     is finite, its pair (h, l) is above the exact sum, l <= 0, and h = RU(h + l) when
     h > -Omega: every error term is the rounding of a quantity at most a number of the format,
     which bounds it, and the second limb l is between v + w - h and 0 (the chain of
     Upward2RealSum.add_r_upper, here with the IEEE operations);
   - add_lane_bound, add_num_lane_bound: on two bounds (an upper pair, or +infinity followed
     by a zero), the lane returns a bound whose value is at least the sum of theirs: the core's
     pair, or (h, 0) when |h| = Omega, or (+infinity, 0) when an operand is +infinity or the
     heads' sum overflows; add_lane_nan, add_num_lane_nan: a NaN head gives a NaN head and the
     second limb +0;
   - upward_add_2_in_range, add_num_lane_in_range: on bounded operands whose exact bounds are
     at most 2^(emax-1) in magnitude, the lemma of magnitudes (IeeeUpward2SumMag.v) gives the
     hypotheses of the bridge (IeeeUpward2Glue.upward_add_2_bridge; for the sum with a number,
     the bridge's operations in range IeeeBridgeUp.bu_add_ru_in and bu_sub_ru_in, one operation
     at a time: add_num_core_real), so the outputs are the real model's
     (Upward2RealSumKernels.v), whose excess is at most 64 u^2 |v| + 16 eta (add_r_lane_excess,
     add_num_lane_excess);
   - upward_sub_2_add, upward_width_2_lane: the difference and the width as the sum's lanes;
     bound_le_head: the value of a bound is at most its head's. *)
From Stdlib Require Import Reals ZArith List Bool Lia Lra.
From Flocq Require Import Core Binary.
From Kairn.Gen Require Import Statements.
From Kairn Require Import IeeeVocabulary IeeeExt IeeeDirected IeeeInterval1.
From Kairn Require Import IeeeUpwardVocabulary IeeeUpwardVocabulary2 IeeeUpwardMax IeeeUpwardOps.
From Kairn Require IeeeOperations IeeeUpwardOperations IeeeUpwardOps2 IeeeUpwardBits.
From Kairn Require IeeeBridgeUp Upward2RealSum Upward2RealDefs Upward2RealSumKernels.
From Kairn Require Import IeeeUpward2Glue IeeeUpward2SumMag.
From Kairn.Gen Require Upward2Model.
Import ListNotations.
Open Scope R_scope.

Section Lanes.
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

Notation emin := (3 - emax - prec)%Z.
Notation fexp := (FLT_exp emin prec).
Notation format := (generic_format radix2 fexp).
Notation RUf := (round radix2 fexp Zceil).
Notation Om := (omega prec emax).
Notation xv := (@xval prec emax).
Notation pzero := (IeeeOperations.pzero prec emax).
Notation pinf := (IeeeOperations.pinf prec emax).
Notation cmax := (IeeeUpwardOperations.cmax prec emax).
Notation add_ru := (IeeeUpwardOperations.add_ru prec emax nan_plus).
Notation sub_ru := (IeeeUpwardOperations.sub_ru prec emax nan_minus).
Notation feq := (IeeeOperations.eq prec emax).
Notation flt := (IeeeOperations.lt prec emax).
Notation fabs := (IeeeOperations.abs prec emax nan_abs).
Notation fneg := (IeeeOperations.neg prec emax nan_opp).

(** * The listings, lane by lane *)

(* The specials of the sum's listing: siu, zuh, mau, mku, mbu, zul. *)
Definition specials (s h l : float) : float * float :=
  let si := feq s pinf in
  let zh := if si then pinf else h in
  let ma := fabs zh in
  let mk := flt ma cmax in
  let mb := negb mk in
  let zl := if mb then pzero else l in
  (zh, zl).

(* The core of one lane of upward_add_2: the heads' sum s, and the result (h, l) before the
   specials. *)
Definition add_core (a al b bl : float) : float * float * float :=
  let s := add_ru a b in
  let ar1 := sub_ru a s in
  let at1 := add_ru ar1 b in
  let ar2 := sub_ru b s in
  let at2 := add_ru ar2 a in
  let e := min_nl at1 at2 in
  let lo := min_nl al bl in
  let hi := max_nl al bl in
  let t := add_ru lo hi in
  let br := sub_ru lo t in
  let f := add_ru br hi in
  let c := add_ru e t in
  let v := add_ru s c in
  let cr1 := sub_ru s v in
  let ct1 := add_ru cr1 c in
  let cr2 := sub_ru c v in
  let ct2 := add_ru cr2 s in
  let g := min_nl ct1 ct2 in
  let w := add_ru f g in
  let h := add_ru v w in
  let dr1 := sub_ru v h in
  let dt1 := add_ru dr1 w in
  let dr2 := sub_ru w h in
  let dt2 := add_ru dr2 v in
  let l := min_nl dt1 dt2 in
  (s, h, l).

Definition add_lane (a al b bl : float) : float * float :=
  let '(s, h, l) := add_core a al b bl in specials s h l.

(* The generated function is its two lanes. *)
Lemma upward_add_2_lanes :
  forall xuh xul xnh xnl yuh yul ynh ynl : float,
  Upward2Model.upward_add_2 prec emax nan_plus nan_minus nan_abs min_nl max_nl
    xuh xul xnh xnl yuh yul ynh ynl =
  (fst (add_lane xuh xul yuh yul), snd (add_lane xuh xul yuh yul),
   fst (add_lane xnh xnl ynh ynl), snd (add_lane xnh xnl ynh ynl)).
Proof.
intros. cbv [Upward2Model.upward_add_2 add_lane add_core specials fst snd]. reflexivity.
Qed.

(** * Limbs *)

Lemma fin_not_nan : forall a : float, finite a -> ~ nan a.
Proof. intros [s|s|s pl H|s m e H] F N; unfold nan, finite in *; simpl in *; discriminate. Qed.

Lemma val_fmt : forall a : float, format (val a).
Proof. intros a. apply generic_format_B2R. Qed.

Lemma val_Om : forall a : float, - Om <= val a <= Om.
Proof. intros a. exact (b2r_Omega prec emax a). Qed.

Lemma Om_pos : 0 < Om.
Proof.
unfold omega. assert (P : (0 < prec)%Z) by exact prec_gt_0_.
generalize (bpow_lt radix2 (emax - prec) emax ltac:(lia)). lra.
Qed.

Lemma xval_2_fin : forall h l : float, finite h -> xval_2 h l = XFin (val h + val l).
Proof. intros h l F. unfold finite in F. unfold xval_2. rewrite F. reflexivity. Qed.

Lemma xval_2_nan : forall h l : float, nan h -> xval_2 h l = XNaN.
Proof. intros [s|s|s pl H|s m e H] l N; unfold nan in N; simpl in N; try discriminate; reflexivity. Qed.

Lemma xval_2_pinf : forall l : float, xval_2 pinf l = XInf false.
Proof. intros l. reflexivity. Qed.

(* The bound (+infinity, +0). *)
Lemma pinf_bound : upward_bound_2 pinf pzero.
Proof. right. split; [reflexivity|]. exists false. reflexivity. Qed.

(* The second limb of an upper pair is at most 0. *)
Lemma upper_pair_l : forall h l : float, upper_pair h l -> val l <= 0.
Proof.
intros h l [_ [_ [E _]]].
assert (G := Upward2RealSum.RU_ge emin prec (val h + val l)).
unfold ru_real, ieee_emin in E. lra.
Qed.

(* An upper pair in the real model's vocabulary (Upward2RealSum.v and Upward2RealDefs.v). *)
Lemma upper_pair_sum :
  forall h l : float, upper_pair h l -> Upward2RealSum.upper_normalized emin prec (val h) (val l).
Proof. intros h l [_ [_ [E _]]]. unfold Upward2RealSum.upper_normalized. symmetry. exact E. Qed.

Lemma upper_pair_defs :
  forall h l : float, upper_pair h l -> Upward2RealDefs.upper_normalized emin prec (val h) (val l).
Proof.
intros h l P. split; [apply val_fmt|split; [apply val_fmt|]].
destruct P as [_ [_ [E _]]]. exact E.
Qed.

(* The value of a bound: +infinity, or the real number h + l. *)
Lemma bound_xval :
  forall h l : float, upward_bound_2 h l ->
  (h = pinf /\ xval_2 h l = XInf false) \/
  (upper_pair h l /\ xval_2 h l = XFin (val h + val l)).
Proof.
intros h l [P|[E _]].
- right. split; [exact P|]. apply xval_2_fin. exact (proj1 P).
- left. subst h. split; reflexivity.
Qed.

Lemma bound_not_nan : forall h l : float, upward_bound_2 h l -> ~ nan h.
Proof.
intros h l [[F _]|[E _]].
- now apply fin_not_nan.
- subst h. intros N. discriminate N.
Qed.

(** * One operation rounded up, finite operands, no overflow *)

Lemma ru_step :
  forall (z : float) (t : R), xv z = xru prec emax (XFin t) -> t <= Om ->
  finite z /\ t <= val z /\
  (forall g : R, format g -> - Om <= g -> t <= g -> val z <= g) /\
  (- Om < val z -> val z = RUf t).
Proof.
intros z t E Ht. rewrite (xru_real prec emax) in E.
change (IeeeBridge.Omega prec emax) with Om in E.
rewrite (Rlt_bool_false Om t Ht) in E.
revert E. destruct (Rlt_bool_spec t (- Om)) as [C|C]; intros E;
  destruct (upward_xval_real prec emax z _ E) as [F V]; rewrite V; (split; [exact F|]).
- split; [lra|]. split; [intros g _ Hg _; exact Hg|]. intros K. lra.
- split; [apply (Upward2RealSum.RU_ge emin prec)|]. split.
  + intros g Fg _ Hg. apply (Upward2RealSum.RU_least emin prec); assumption.
  + intros _. reflexivity.
Qed.

Lemma add_step :
  forall z a b : float, z = add_ru a b -> finite a -> finite b -> val a + val b <= Om ->
  finite z /\ val a + val b <= val z /\
  (forall g : R, format g -> - Om <= g -> val a + val b <= g -> val z <= g) /\
  (- Om < val z -> val z = RUf (val a + val b)).
Proof.
intros z a b -> Fa Fb K. apply ru_step; [exact (add_ru_finite prec emax nan_plus a b Fa Fb)|exact K].
Qed.

Lemma sub_step :
  forall z a b : float, z = sub_ru a b -> finite a -> finite b -> val a - val b <= Om ->
  finite z /\ val a - val b <= val z /\
  (forall g : R, format g -> - Om <= g -> val a - val b <= g -> val z <= g) /\
  (- Om < val z -> val z = RUf (val a - val b)).
Proof.
intros z a b -> Fa Fb K. apply ru_step; [|exact K].
exact (IeeeUpwardOps2.sub_ru_finite prec emax nan_minus a b Fa Fb).
Qed.

Lemma min_step :
  forall z a b : float, z = min_nl a b -> finite a -> finite b ->
  finite z /\ val z = Rmin (val a) (val b).
Proof.
intros z a b -> Fa Fb.
destruct (proj2 (min_ok a b (fin_not_nan b Fb)) (fin_not_nan a Fa)) as [[E|E] [La Lb]];
  rewrite E in *; rewrite (upward_xval_finite prec emax a Fa) in *;
  rewrite (upward_xval_finite prec emax b Fb) in *; cbn [xle] in La, Lb;
  apply Rle_bool_inv in La; apply Rle_bool_inv in Lb.
- split; [exact Fa|]. symmetry. now apply Rmin_left.
- split; [exact Fb|]. symmetry. now apply Rmin_right.
Qed.

Lemma max_step :
  forall z a b : float, z = max_nl a b -> finite a -> finite b ->
  finite z /\ val z = Rmax (val a) (val b).
Proof.
intros z a b -> Fa Fb.
destruct (proj2 (max_ok a b (fin_not_nan b Fb)) (fin_not_nan a Fa)) as [[E|E] [La Lb]];
  rewrite E in *; rewrite (upward_xval_finite prec emax a Fa) in *;
  rewrite (upward_xval_finite prec emax b Fb) in *; cbn [xle] in La, Lb;
  apply Rle_bool_inv in La; apply Rle_bool_inv in Lb.
- split; [exact Fa|]. symmetry. now apply Rmax_left.
- split; [exact Fb|]. symmetry. now apply Rmax_right.
Qed.

(** * The specials *)

Lemma specials_inf : forall h l : float, specials pinf h l = (pinf, pzero).
Proof.
intros h l. unfold specials. cbv beta zeta.
assert (E : feq pinf pinf = true) by (rewrite (eq_xval prec emax); reflexivity).
rewrite E. cbv beta iota.
assert (K : flt (fabs pinf) cmax = false).
{ destruct (flt (fabs pinf) cmax) eqn:K; [|reflexivity].
  apply (IeeeUpwardOps2.lt_abs_cmax prec emax nan_abs) in K. destruct K as [K _]. discriminate K. }
rewrite K. reflexivity.
Qed.

Lemma specials_fin :
  forall s h l : float, finite s -> finite h ->
  specials s h l = (h, if Rlt_bool (Rabs (val h)) Om then l else pzero).
Proof.
intros s h l Fs Fh. unfold specials. cbv beta zeta.
assert (E : feq s pinf = false)
  by (rewrite (eq_xval prec emax), (upward_xval_finite prec emax s Fs); reflexivity).
rewrite E. cbv beta iota.
destruct (flt (fabs h) cmax) eqn:K.
- apply (IeeeUpwardOps2.lt_abs_cmax prec emax nan_abs) in K. destruct K as [_ K].
  rewrite (Rlt_bool_true _ _ K). reflexivity.
- assert (Q : ~ Rabs (val h) < Om).
  { intros Q. rewrite (proj2 (IeeeUpwardOps2.lt_abs_cmax prec emax nan_abs h) (conj Fh Q)) in K.
    discriminate K. }
  rewrite Rlt_bool_false by lra. reflexivity.
Qed.

Lemma specials_nan :
  forall s h l : float, nan s -> nan h ->
  nan (fst (specials s h l)) /\ snd (specials s h l) = pzero.
Proof.
intros s h l Ns Nh. unfold specials. cbv beta zeta.
assert (E : feq s pinf = false)
  by (rewrite (eq_xval prec emax), (proj2 (upward_xval_nan prec emax s) Ns); reflexivity).
rewrite E. cbv beta iota.
assert (K : flt (fabs h) cmax = false).
{ destruct (flt (fabs h) cmax) eqn:K; [|reflexivity].
  apply (IeeeUpwardOps2.lt_abs_cmax prec emax nan_abs) in K. destruct K as [K _].
  elim (fin_not_nan h K Nh). }
rewrite K. split; [exact Nh|reflexivity].
Qed.

(* The result of the specials on a finite s and a pair (h, l) from a core: a bound at least the
   exact sum X. *)
Lemma specials_bound :
  forall (X : R) (s h l : float), finite s -> finite h -> finite l ->
  X <= val h + val l -> val l <= 0 -> (- Om < val h -> RUf (val h + val l) = val h) ->
  upward_bound_2 (fst (specials s h l)) (snd (specials s h l)) /\
  xle (XFin X) (xval_2 (fst (specials s h l)) (snd (specials s h l))) = true.
Proof.
intros X s h l Fs Fh Fl HX Hl Nh.
rewrite (specials_fin s h l Fs Fh). cbn [fst snd]. rewrite (xval_2_fin _ _ Fh).
assert (Bh := val_Om h).
destruct (Rlt_bool_spec (Rabs (val h)) Om) as [Q|Q].
- assert (Q' := Rabs_def2 _ _ Q). split.
  + left. split; [exact Fh|split; [exact Fl|split]].
    * unfold ru_real, ieee_emin. apply Nh. lra.
    * intros E. lra.
  + cbn [xle]. apply Rle_bool_true. exact HX.
- assert (Fh' := val_fmt h). split.
  + left. split; [exact Fh|split; [reflexivity|split]].
    * unfold ru_real, ieee_emin. change (val pzero) with 0. rewrite Rplus_0_r.
      apply (Upward2RealSum.RU_id emin prec). exact Fh'.
    * intros _. reflexivity.
  + cbn [xle]. apply Rle_bool_true. change (val pzero) with 0. lra.
Qed.

(** * One lane of the sum *)

Theorem add_chain :
  forall a al b bl : float,
  finite a -> finite al -> finite b -> finite bl -> val al <= 0 -> val bl <= 0 ->
  val a + val b <= Om ->
  forall s ar1 at1 ar2 at2 e lo hi t br f c v cr1 ct1 cr2 ct2 g w h dr1 dt1 dr2 dt2 l : float,
  s = add_ru a b -> ar1 = sub_ru a s -> at1 = add_ru ar1 b -> ar2 = sub_ru b s ->
  at2 = add_ru ar2 a -> e = min_nl at1 at2 -> lo = min_nl al bl -> hi = max_nl al bl ->
  t = add_ru lo hi -> br = sub_ru lo t -> f = add_ru br hi -> c = add_ru e t ->
  v = add_ru s c -> cr1 = sub_ru s v -> ct1 = add_ru cr1 c -> cr2 = sub_ru c v ->
  ct2 = add_ru cr2 s -> g = min_nl ct1 ct2 -> w = add_ru f g -> h = add_ru v w ->
  dr1 = sub_ru v h -> dt1 = add_ru dr1 w -> dr2 = sub_ru w h -> dt2 = add_ru dr2 v ->
  l = min_nl dt1 dt2 ->
  finite s /\ finite h /\ finite l /\
  (val a + val al) + (val b + val bl) <= val h + val l /\ val l <= 0 /\
  (- Om < val h -> RUf (val h + val l) = val h).
Proof.
intros a al b bl Fa Fal Fb Fbl Lal Lbl K
  s ar1 at1 ar2 at2 e lo hi t br f c v cr1 ct1 cr2 ct2 g w h dr1 dt1 dr2 dt2 l
  Es Ear1 Eat1 Ear2 Eat2 Ee Elo Ehi Et Ebr Ef Ec Ev Ecr1 Ect1 Ecr2 Ect2 Eg Ew Eh
  Edr1 Edt1 Edr2 Edt2 El.
assert (P := Om_pos).
assert (F0 : format 0) by apply generic_format_0.
assert (Fo : forall x : float, format (- val x)) by (intros x; apply generic_format_opp, val_fmt).
assert (Ba := val_Om a). assert (Bb := val_Om b).
(* two_sum(a, b) *)
destruct (add_step s a b Es Fa Fb K) as [Fs [S1 _]].
assert (Bs := val_Om s).
destruct (sub_step ar1 a s Ear1 Fa Fs ltac:(lra)) as [Far1 [A1 [A2 _]]].
assert (A3 : val ar1 <= - val b) by (apply A2; [apply Fo|lra|lra]).
destruct (add_step at1 ar1 b Eat1 Far1 Fb ltac:(lra)) as [Fat1 [T1 [T2 _]]].
assert (T3 : val at1 <= 0) by (apply T2; [exact F0|lra|lra]).
destruct (sub_step ar2 b s Ear2 Fb Fs ltac:(lra)) as [Far2 [A4 [A5 _]]].
assert (A6 : val ar2 <= - val a) by (apply A5; [apply Fo|lra|lra]).
destruct (add_step at2 ar2 a Eat2 Far2 Fa ltac:(lra)) as [Fat2 [T4 [T5 _]]].
assert (T6 : val at2 <= 0) by (apply T5; [exact F0|lra|lra]).
destruct (min_step e at1 at2 Ee Fat1 Fat2) as [Fe Ve].
assert (E1 : val e <= 0) by (rewrite Ve; generalize (Rmin_l (val at1) (val at2)); lra).
assert (E2 : val a + val b - val s <= val e) by (rewrite Ve; apply Rmin_glb; lra).
(* two_sum_nonpos(al, bl) *)
destruct (min_step lo al bl Elo Fal Fbl) as [Flo Vlo].
destruct (max_step hi al bl Ehi Fal Fbl) as [Fhi Vhi].
assert (LH : val lo + val hi = val al + val bl)
  by (rewrite Vlo, Vhi; apply Upward2RealSum.Rmin_Rmax_sum).
assert (Hi0 : val hi <= 0) by (rewrite Vhi; apply Rmax_lub; lra).
assert (Bhi := val_Om hi).
destruct (add_step t lo hi Et Flo Fhi ltac:(lra)) as [Ft [T7 [T8 _]]].
assert (T9 : val t <= 0) by (apply T8; [exact F0|lra|lra]).
destruct (sub_step br lo t Ebr Flo Ft ltac:(lra)) as [Fbr [B1 [B2 _]]].
assert (B3 : val br <= - val hi) by (apply B2; [apply Fo|lra|lra]).
destruct (add_step f br hi Ef Fbr Fhi ltac:(lra)) as [Ff [F1 [F2 _]]].
assert (F3 : val f <= 0) by (apply F2; [exact F0|lra|lra]).
(* c, then (v, g) = two_sum(s, c) *)
destruct (add_step c e t Ec Fe Ft ltac:(lra)) as [Fc [C1 [C2 _]]].
assert (C3 : val c <= 0) by (apply C2; [exact F0|lra|lra]).
assert (Bc := val_Om c).
destruct (add_step v s c Ev Fs Fc ltac:(lra)) as [Fv [V1 _]].
assert (Bv := val_Om v).
destruct (sub_step cr1 s v Ecr1 Fs Fv ltac:(lra)) as [Fcr1 [R1 [R2 _]]].
assert (R3 : val cr1 <= - val c) by (apply R2; [apply Fo|lra|lra]).
destruct (add_step ct1 cr1 c Ect1 Fcr1 Fc ltac:(lra)) as [Fct1 [K1 [K2 _]]].
assert (K3 : val ct1 <= 0) by (apply K2; [exact F0|lra|lra]).
destruct (sub_step cr2 c v Ecr2 Fc Fv ltac:(lra)) as [Fcr2 [R4 [R5 _]]].
assert (R6 : val cr2 <= - val s) by (apply R5; [apply Fo|lra|lra]).
destruct (add_step ct2 cr2 s Ect2 Fcr2 Fs ltac:(lra)) as [Fct2 [K4 [K5 _]]].
assert (K6 : val ct2 <= 0) by (apply K5; [exact F0|lra|lra]).
destruct (min_step g ct1 ct2 Eg Fct1 Fct2) as [Fg Vg].
assert (G1 : val g <= 0) by (rewrite Vg; generalize (Rmin_l (val ct1) (val ct2)); lra).
assert (G2 : val s + val c - val v <= val g) by (rewrite Vg; apply Rmin_glb; lra).
(* w, then (h, l) = two_sum(v, w) *)
destruct (add_step w f g Ew Ff Fg ltac:(lra)) as [Fw [W1 [W2 _]]].
assert (W3 : val w <= 0) by (apply W2; [exact F0|lra|lra]).
assert (Bw := val_Om w).
destruct (add_step h v w Eh Fv Fw ltac:(lra)) as [Fh [H1 [_ H3]]].
assert (Bh := val_Om h).
destruct (sub_step dr1 v h Edr1 Fv Fh ltac:(lra)) as [Fdr1 [D1 [D2 _]]].
assert (D3 : val dr1 <= - val w) by (apply D2; [apply Fo|lra|lra]).
destruct (add_step dt1 dr1 w Edt1 Fdr1 Fw ltac:(lra)) as [Fdt1 [D4 [D5 _]]].
assert (D6 : val dt1 <= 0) by (apply D5; [exact F0|lra|lra]).
destruct (sub_step dr2 w h Edr2 Fw Fh ltac:(lra)) as [Fdr2 [D7 [D8 _]]].
assert (D9 : val dr2 <= - val v) by (apply D8; [apply Fo|lra|lra]).
destruct (add_step dt2 dr2 v Edt2 Fdr2 Fv ltac:(lra)) as [Fdt2 [D10 [D11 _]]].
assert (D12 : val dt2 <= 0) by (apply D11; [exact F0|lra|lra]).
destruct (min_step l dt1 dt2 El Fdt1 Fdt2) as [Fl Vl].
assert (L1 : val l <= 0) by (rewrite Vl; generalize (Rmin_l (val dt1) (val dt2)); lra).
assert (L2 : val v + val w - val h <= val l) by (rewrite Vl; apply Rmin_glb; lra).
split; [exact Fs|split; [exact Fh|split; [exact Fl|split; [lra|split; [exact L1|]]]]].
intros Q. assert (Hv := H3 Q).
assert (S : RUf (val h + val l) = RUf (val v + val w)).
{ apply (Upward2RealSum.RU_sandwich emin prec); [lra|]. rewrite <- Hv. lra. }
rewrite S. symmetry. exact Hv.
Qed.

Lemma add_core_ok :
  forall a al b bl : float,
  finite a -> finite al -> finite b -> finite bl -> val al <= 0 -> val bl <= 0 ->
  val a + val b <= Om ->
  let '(s, h, l) := add_core a al b bl in
  finite s /\ finite h /\ finite l /\
  (val a + val al) + (val b + val bl) <= val h + val l /\ val l <= 0 /\
  (- Om < val h -> RUf (val h + val l) = val h).
Proof.
intros a al b bl Fa Fal Fb Fbl Lal Lbl K.
exact (add_chain a al b bl Fa Fal Fb Fbl Lal Lbl K _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
         eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl
         eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl
         eq_refl eq_refl eq_refl eq_refl eq_refl).
Qed.

(* An operand +infinity, or a heads' sum that overflows: the lane is (+infinity, +0). *)
Lemma add_lane_pinf :
  forall a al b bl : float, add_ru a b = pinf -> add_lane a al b bl = (pinf, pzero).
Proof.
intros a al b bl E. unfold add_lane, add_core. cbv beta zeta iota.
rewrite E. apply specials_inf.
Qed.

Theorem add_lane_nan :
  forall a al b bl : float, nan a \/ nan b ->
  nan (fst (add_lane a al b bl)) /\ snd (add_lane a al b bl) = pzero.
Proof.
intros a al b bl N.
assert (Ns : nan (add_ru a b)).
{ destruct N as [N|N]; [now apply add_ru_nan_l|now apply add_ru_nan_r]. }
unfold add_lane, add_core. cbv beta zeta iota.
apply specials_nan; [exact Ns|]. apply add_ru_nan_l. apply add_ru_nan_l. exact Ns.
Qed.

(* The sum of two bounds that are not NaN: +infinity when one is. *)
Lemma add_ru_pinf_l :
  forall a b : float, a = pinf -> ~ nan b -> b <> infinity prec emax true -> add_ru a b = pinf.
Proof.
intros a b -> Nb Mb. apply (upward_xval_inf prec emax).
rewrite (add_ru_xval prec emax nan_plus).
destruct (upward_xval_cases prec emax b) as [[N _]|[[sb [Eb V]]|[_ V]]].
- elim (Nb N).
- rewrite V. destruct sb; [elim (Mb Eb)|reflexivity].
- rewrite V. reflexivity.
Qed.

Lemma add_ru_pinf_r :
  forall a b : float, b = pinf -> ~ nan a -> a <> infinity prec emax true -> add_ru a b = pinf.
Proof.
intros a b -> Na Ma. apply (upward_xval_inf prec emax).
rewrite (add_ru_xval prec emax nan_plus).
destruct (upward_xval_cases prec emax a) as [[N _]|[[sa [Ea V]]|[_ V]]].
- elim (Na N).
- rewrite V. destruct sa; [elim (Ma Ea)|reflexivity].
- rewrite V. reflexivity.
Qed.

Lemma bound_not_ninf : forall h l : float, upward_bound_2 h l -> h <> infinity prec emax true.
Proof.
intros h l [[F _]|[E _]] K.
- subst h. unfold finite in F. simpl in F. discriminate F.
- rewrite K in E. discriminate E.
Qed.

(* The value of +infinity is above every value that is not NaN. *)
Lemma xle_pinf : forall v : xreal, v <> XNaN -> xle v (XInf false) = true.
Proof. intros [|[|]|r] N; try reflexivity. elim N. reflexivity. Qed.

Lemma xadd_bounds_not_nan :
  forall a al b bl : float, upward_bound_2 a al -> upward_bound_2 b bl ->
  xadd (xval_2 a al) (xval_2 b bl) <> XNaN.
Proof.
intros a al b bl Ba Bb.
destruct (bound_xval a al Ba) as [[_ Ea]|[_ Ea]]; destruct (bound_xval b bl Bb) as [[_ Eb]|[_ Eb]];
  rewrite Ea, Eb; discriminate.
Qed.

Theorem add_lane_bound :
  forall a al b bl : float,
  upward_bound_2 a al -> upward_bound_2 b bl ->
  upward_bound_2 (fst (add_lane a al b bl)) (snd (add_lane a al b bl)) /\
  xle (xadd (xval_2 a al) (xval_2 b bl))
      (xval_2 (fst (add_lane a al b bl)) (snd (add_lane a al b bl))) = true.
Proof.
intros a al b bl Ba Bb.
assert (NN := xadd_bounds_not_nan a al b bl Ba Bb).
assert (Pinf : add_ru a b = pinf ->
               upward_bound_2 (fst (add_lane a al b bl)) (snd (add_lane a al b bl)) /\
               xle (xadd (xval_2 a al) (xval_2 b bl))
                   (xval_2 (fst (add_lane a al b bl)) (snd (add_lane a al b bl))) = true).
{ intros E. rewrite (add_lane_pinf a al b bl E). cbn [fst snd].
  split; [exact pinf_bound|]. rewrite xval_2_pinf. now apply xle_pinf. }
destruct (bound_xval a al Ba) as [[Ea _]|[Pa Va]].
{ apply Pinf. apply add_ru_pinf_l; [exact Ea|exact (bound_not_nan b bl Bb)|exact (bound_not_ninf b bl Bb)]. }
destruct (bound_xval b bl Bb) as [[Eb _]|[Pb Vb]].
{ apply Pinf. apply add_ru_pinf_r; [exact Eb|exact (bound_not_nan a al Ba)|exact (bound_not_ninf a al Ba)]. }
pose proof Pa as [Fa [Fal _]]. pose proof Pb as [Fb [Fbl _]].
destruct (Rle_or_lt (val a + val b) Om) as [K|K].
2:{ apply Pinf. apply (upward_xval_inf prec emax).
    rewrite (add_ru_finite prec emax nan_plus a b Fa Fb), (xru_real prec emax).
    change (IeeeBridge.Omega prec emax) with Om. rewrite Rlt_bool_true; [reflexivity|exact K]. }
assert (C := add_core_ok a al b bl Fa Fal Fb Fbl (upper_pair_l a al Pa) (upper_pair_l b bl Pb) K).
rewrite Va, Vb. cbn [xadd].
unfold add_lane. revert C. destruct (add_core a al b bl) as [[s h] l].
intros [Fs [Fh [Fl [X [Ll Nh]]]]].
exact (specials_bound _ s h l Fs Fh Fl X Ll Nh).
Qed.

(** * In range: the bridge and the real model *)

Theorem upward_add_2_in_range :
  (6 <= prec)%Z ->
  forall xuh xul xnh xnl yuh yul ynh ynl : float,
  upper_pair xuh xul -> upper_pair xnh xnl -> upper_pair yuh yul -> upper_pair ynh ynl ->
  Rabs ((val xuh + val xul) + (val yuh + val yul)) <= bpow radix2 (emax - 1) ->
  Rabs ((val xnh + val xnl) + (val ynh + val ynl)) <= bpow radix2 (emax - 1) ->
  let '(zuh, zul, znh, znl) :=
    Upward2Model.upward_add_2 prec emax nan_plus nan_minus nan_abs min_nl max_nl
      xuh xul xnh xnl yuh yul ynh ynl in
  finite zuh /\ finite znh /\
  (val zuh + val zul) - ((val xuh + val xul) + (val yuh + val yul))
    <= 64 * (bpow radix2 (- prec)) ^ 2 * Rabs ((val xuh + val xul) + (val yuh + val yul))
       + 16 * bpow radix2 (ieee_emin prec emax) /\
  (val znh + val znl) - ((val xnh + val xnl) + (val ynh + val ynl))
    <= 64 * (bpow radix2 (- prec)) ^ 2 * Rabs ((val xnh + val xnl) + (val ynh + val ynl))
       + 16 * bpow radix2 (ieee_emin prec emax).
Proof.
intros Hp xuh xul xnh xnl yuh yul ynh ynl Pxu Pxn Pyu Pyn Ru Rn.
pose proof Pxu as [Fxuh [Fxul _]]. pose proof Pxn as [Fxnh [Fxnl _]].
pose proof Pyu as [Fyuh [Fyul _]]. pose proof Pyn as [Fynh [Fynl _]].
destruct (add_lane_mag prec emax Hp (val xuh) (val xul) (val yuh) (val yul)
            (val_fmt xuh) (val_fmt xul) (val_fmt yuh) (val_fmt yul)
            (upper_pair_sum xuh xul Pxu) (upper_pair_sum yuh yul Pyu)
            (Rabs_le _ _ (val_Om xuh)) (Rabs_le _ _ (val_Om yuh)) Ru) as [Bu Hu].
destruct (add_lane_mag prec emax Hp (val xnh) (val xnl) (val ynh) (val ynl)
            (val_fmt xnh) (val_fmt xnl) (val_fmt ynh) (val_fmt ynl)
            (upper_pair_sum xnh xnl Pxn) (upper_pair_sum ynh ynl Pyn)
            (Rabs_le _ _ (val_Om xnh)) (Rabs_le _ _ (val_Om ynh)) Rn) as [Bn Hn].
pose proof (upward_add_2_bridge prec emax nan_plus nan_minus nan_abs min_nl max_nl min_ok max_ok
              xuh xul xnh xnl yuh yul ynh ynl Fxuh Fxul Fxnh Fxnl Fyuh Fyul Fynh Fynl Bu Bn) as Hb.
cbv zeta in Hb. revert Hb.
destruct (Upward2Model.upward_add_2 prec emax nan_plus nan_minus nan_abs min_nl max_nl
            xuh xul xnh xnl yuh yul ynh ynl) as [[[zuh zul] znh] znl].
cbv beta iota. intros [F1 [_ [F3 [_ [V1 [V2 [V3 V4]]]]]]].
cbn [Upward2RealSumKernels.add_2 Upward2RealDefs.lane0 Upward2RealDefs.lane1
     Upward2RealDefs.hreg Upward2RealDefs.lreg] in V1, V2, V3, V4.
rewrite (Rlt_bool_true _ _ Hu) in V2. rewrite (Rlt_bool_true _ _ Hn) in V4.
rewrite V1, V2, V3, V4.
assert (Q : forall p : Z, bpow radix2 (- p) ^ 2 = Statements.u p * Statements.u p)
  by (intros p; unfold Statements.u; ring).
rewrite Q. change (bpow radix2 (ieee_emin prec emax)) with (Statements.eta emin).
split; [exact F1|split; [exact F3|split]].
- apply (Upward2RealSumKernels.add_r_lane_excess emin prec Hp);
    apply upper_pair_defs; assumption.
- apply (Upward2RealSumKernels.add_r_lane_excess emin prec Hp);
    apply upper_pair_defs; assumption.
Qed.

(** * The kernels built on one lane of the sum *)

(* upward_sub_2 is upward_add_2 of x and of y with its bounds exchanged (neg_r(y)), and
   upward_width_2 and upward_radius_2 read the upper lane of upward_add_2 of x and of x with its
   bounds exchanged: the lane of xuh xul and xnh xnl. *)
Lemma upward_sub_2_add :
  forall xuh xul xnh xnl yuh yul ynh ynl : float,
  Upward2Model.upward_sub_2 prec emax nan_plus nan_minus nan_abs min_nl max_nl
    xuh xul xnh xnl yuh yul ynh ynl =
  Upward2Model.upward_add_2 prec emax nan_plus nan_minus nan_abs min_nl max_nl
    xuh xul xnh xnl ynh ynl yuh yul.
Proof. intros. reflexivity. Qed.

Lemma upward_width_2_lane :
  forall xuh xul xnh xnl : float,
  Upward2Model.upward_width_2 prec emax nan_plus nan_minus nan_abs min_nl max_nl xuh xul xnh xnl =
  fst (add_lane xuh xul xnh xnl).
Proof.
intros. unfold Upward2Model.upward_width_2. rewrite upward_add_2_lanes. reflexivity.
Qed.

(* The value of a bound is at most that of its head: its second limb is at most 0. *)
Lemma bound_le_head : forall h l : float, upward_bound_2 h l -> xle (xval_2 h l) (xv h) = true.
Proof.
intros h l B. destruct (bound_xval h l B) as [[E V]|[P V]].
- rewrite V. subst h. reflexivity.
- rewrite V, (upward_xval_finite prec emax h (proj1 P)). cbn [xle]. apply Rle_bool_true.
  generalize (upper_pair_l h l P). lra.
Qed.

(** * One lane of the sum with a number *)

(* The core of one lane of upward_add_num_2: the bound (a, al) plus the number tt (t on lane 0,
   -t on lane 1): (s, e) = two_sum(a, tt), c = RU(e + al), (h, l) = two_sum(s, c). *)
Definition add_num_core (a al tt : float) : float * float * float :=
  let s := add_ru a tt in
  let ar1 := sub_ru a s in
  let at1 := add_ru ar1 tt in
  let ar2 := sub_ru tt s in
  let at2 := add_ru ar2 a in
  let e := min_nl at1 at2 in
  let c := add_ru e al in
  let h := add_ru s c in
  let br1 := sub_ru s h in
  let bt1 := add_ru br1 c in
  let br2 := sub_ru c h in
  let bt2 := add_ru br2 s in
  let l := min_nl bt1 bt2 in
  (s, h, l).

Definition add_num_lane (a al tt : float) : float * float :=
  let '(s, h, l) := add_num_core a al tt in specials s h l.

(* The generated function: the two lanes on a finite t, and the select on a t that is not. *)
Lemma upward_add_num_2_lanes :
  forall xuh xul xnh xnl t : float,
  Upward2Model.upward_add_num_2 prec emax nan_plus nan_minus nan_opp nan_abs min_nl
    xuh xul xnh xnl t =
  if is_finite prec emax t then
    (fst (add_num_lane xuh xul t), snd (add_num_lane xuh xul t),
     fst (add_num_lane xnh xnl (fneg t)), snd (add_num_lane xnh xnl (fneg t)))
  else (add_ru xuh pinf, pzero, add_ru xnh pinf, pzero).
Proof.
intros. cbv [Upward2Model.upward_add_num_2 add_num_lane add_num_core specials fst snd].
rewrite (IeeeOps.lt_abs_pinf prec emax nan_abs t).
destruct (is_finite prec emax t); reflexivity.
Qed.

Theorem add_num_chain :
  forall a al tt : float,
  finite a -> finite al -> finite tt -> val al <= 0 -> val a + val tt <= Om ->
  forall s ar1 at1 ar2 at2 e c h br1 bt1 br2 bt2 l : float,
  s = add_ru a tt -> ar1 = sub_ru a s -> at1 = add_ru ar1 tt -> ar2 = sub_ru tt s ->
  at2 = add_ru ar2 a -> e = min_nl at1 at2 -> c = add_ru e al -> h = add_ru s c ->
  br1 = sub_ru s h -> bt1 = add_ru br1 c -> br2 = sub_ru c h -> bt2 = add_ru br2 s ->
  l = min_nl bt1 bt2 ->
  finite s /\ finite h /\ finite l /\
  (val a + val al) + val tt <= val h + val l /\ val l <= 0 /\
  (- Om < val h -> RUf (val h + val l) = val h).
Proof.
intros a al tt Fa Fal Ft Lal K s ar1 at1 ar2 at2 e c h br1 bt1 br2 bt2 l
  Es Ear1 Eat1 Ear2 Eat2 Ee Ec Eh Ebr1 Ebt1 Ebr2 Ebt2 El.
assert (P := Om_pos).
assert (F0 : format 0) by apply generic_format_0.
assert (Fo : forall x : float, format (- val x)) by (intros x; apply generic_format_opp, val_fmt).
assert (Ba := val_Om a). assert (Bt := val_Om tt). assert (Bal := val_Om al).
(* two_sum(a, tt) *)
destruct (add_step s a tt Es Fa Ft K) as [Fs [S1 _]].
assert (Bs := val_Om s).
destruct (sub_step ar1 a s Ear1 Fa Fs ltac:(lra)) as [Far1 [A1 [A2 _]]].
assert (A3 : val ar1 <= - val tt) by (apply A2; [apply Fo|lra|lra]).
destruct (add_step at1 ar1 tt Eat1 Far1 Ft ltac:(lra)) as [Fat1 [T1 [T2 _]]].
assert (T3 : val at1 <= 0) by (apply T2; [exact F0|lra|lra]).
destruct (sub_step ar2 tt s Ear2 Ft Fs ltac:(lra)) as [Far2 [A4 [A5 _]]].
assert (A6 : val ar2 <= - val a) by (apply A5; [apply Fo|lra|lra]).
destruct (add_step at2 ar2 a Eat2 Far2 Fa ltac:(lra)) as [Fat2 [T4 [T5 _]]].
assert (T6 : val at2 <= 0) by (apply T5; [exact F0|lra|lra]).
destruct (min_step e at1 at2 Ee Fat1 Fat2) as [Fe Ve].
assert (E1 : val e <= 0) by (rewrite Ve; generalize (Rmin_l (val at1) (val at2)); lra).
assert (E2 : val a + val tt - val s <= val e) by (rewrite Ve; apply Rmin_glb; lra).
(* c, then (h, l) = two_sum(s, c) *)
destruct (add_step c e al Ec Fe Fal ltac:(lra)) as [Fc [C1 [C2 _]]].
assert (C3 : val c <= 0) by (apply C2; [exact F0|lra|lra]).
assert (Bc := val_Om c).
destruct (add_step h s c Eh Fs Fc ltac:(lra)) as [Fh [H1 [_ H3]]].
assert (Bh := val_Om h).
destruct (sub_step br1 s h Ebr1 Fs Fh ltac:(lra)) as [Fbr1 [D1 [D2 _]]].
assert (D3 : val br1 <= - val c) by (apply D2; [apply Fo|lra|lra]).
destruct (add_step bt1 br1 c Ebt1 Fbr1 Fc ltac:(lra)) as [Fbt1 [D4 [D5 _]]].
assert (D6 : val bt1 <= 0) by (apply D5; [exact F0|lra|lra]).
destruct (sub_step br2 c h Ebr2 Fc Fh ltac:(lra)) as [Fbr2 [D7 [D8 _]]].
assert (D9 : val br2 <= - val s) by (apply D8; [apply Fo|lra|lra]).
destruct (add_step bt2 br2 s Ebt2 Fbr2 Fs ltac:(lra)) as [Fbt2 [D10 [D11 _]]].
assert (D12 : val bt2 <= 0) by (apply D11; [exact F0|lra|lra]).
destruct (min_step l bt1 bt2 El Fbt1 Fbt2) as [Fl Vl].
assert (L1 : val l <= 0) by (rewrite Vl; generalize (Rmin_l (val bt1) (val bt2)); lra).
assert (L2 : val s + val c - val h <= val l) by (rewrite Vl; apply Rmin_glb; lra).
split; [exact Fs|split; [exact Fh|split; [exact Fl|split; [lra|split; [exact L1|]]]]].
intros Q. assert (Hv := H3 Q).
assert (S : RUf (val h + val l) = RUf (val s + val c)).
{ apply (Upward2RealSum.RU_sandwich emin prec); [lra|]. rewrite <- Hv. lra. }
rewrite S. symmetry. exact Hv.
Qed.

Lemma add_num_core_ok :
  forall a al tt : float,
  finite a -> finite al -> finite tt -> val al <= 0 -> val a + val tt <= Om ->
  let '(s, h, l) := add_num_core a al tt in
  finite s /\ finite h /\ finite l /\
  (val a + val al) + val tt <= val h + val l /\ val l <= 0 /\
  (- Om < val h -> RUf (val h + val l) = val h).
Proof.
intros a al tt Fa Fal Ft Lal K.
exact (add_num_chain a al tt Fa Fal Ft Lal K _ _ _ _ _ _ _ _ _ _ _ _ _
         eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl
         eq_refl eq_refl eq_refl).
Qed.

Lemma add_num_lane_pinf :
  forall a al tt : float, add_ru a tt = pinf -> add_num_lane a al tt = (pinf, pzero).
Proof.
intros a al tt E. unfold add_num_lane, add_num_core. cbv beta zeta iota.
rewrite E. apply specials_inf.
Qed.

Theorem add_num_lane_nan :
  forall a al tt : float, nan a ->
  nan (fst (add_num_lane a al tt)) /\ snd (add_num_lane a al tt) = pzero.
Proof.
intros a al tt N.
assert (Ns : nan (add_ru a tt)) by now apply add_ru_nan_l.
unfold add_num_lane, add_num_core. cbv beta zeta iota.
apply specials_nan; [exact Ns|]. apply add_ru_nan_l. exact Ns.
Qed.

Theorem add_num_lane_bound :
  forall a al tt : float,
  upward_bound_2 a al -> finite tt ->
  upward_bound_2 (fst (add_num_lane a al tt)) (snd (add_num_lane a al tt)) /\
  xle (xadd (xval_2 a al) (XFin (val tt)))
      (xval_2 (fst (add_num_lane a al tt)) (snd (add_num_lane a al tt))) = true.
Proof.
intros a al tt Ba Ft.
assert (NN : xadd (xval_2 a al) (XFin (val tt)) <> XNaN).
{ destruct (bound_xval a al Ba) as [[_ Ea]|[_ Ea]]; rewrite Ea; discriminate. }
assert (Pinf : add_ru a tt = pinf ->
               upward_bound_2 (fst (add_num_lane a al tt)) (snd (add_num_lane a al tt)) /\
               xle (xadd (xval_2 a al) (XFin (val tt)))
                   (xval_2 (fst (add_num_lane a al tt)) (snd (add_num_lane a al tt))) = true).
{ intros E. rewrite (add_num_lane_pinf a al tt E). cbn [fst snd].
  split; [exact pinf_bound|]. rewrite xval_2_pinf. now apply xle_pinf. }
destruct (bound_xval a al Ba) as [[Ea _]|[Pa Va]].
{ apply Pinf. apply add_ru_pinf_l; [exact Ea|exact (fin_not_nan tt Ft)|].
  intros E. subst tt. unfold finite in Ft. simpl in Ft. discriminate Ft. }
pose proof Pa as [Fa [Fal _]].
destruct (Rle_or_lt (val a + val tt) Om) as [K|K].
2:{ apply Pinf. apply (upward_xval_inf prec emax).
    rewrite (add_ru_finite prec emax nan_plus a tt Fa Ft), (xru_real prec emax).
    change (IeeeBridge.Omega prec emax) with Om. rewrite Rlt_bool_true; [reflexivity|exact K]. }
assert (C := add_num_core_ok a al tt Fa Fal Ft (upper_pair_l a al Pa) K).
rewrite Va. cbn [xadd].
unfold add_num_lane. revert C. destruct (add_num_core a al tt) as [[s h] l].
intros [Fs [Fh [Fl [X [Ll Nh]]]]].
exact (specials_bound _ s h l Fs Fh Fl X Ll Nh).
Qed.

(* In range: every operation of the lane is the real model's (IeeeBridgeUp.bu_add_ru_in,
   bu_sub_ru_in), so the lane is Upward2RealSum.add_num_lane. *)
Lemma add_in :
  forall a b : float, finite a -> finite b ->
  Rabs (Statements.RU emin prec (val a + val b)) < bpow radix2 emax ->
  finite (add_ru a b) /\ val (add_ru a b) = Statements.RU emin prec (val a + val b).
Proof.
intros a b Fa Fb K. apply (upward_xval_real prec emax).
exact (IeeeBridgeUp.bu_add_ru_in prec emax nan_plus a b Fa Fb K).
Qed.

Lemma sub_in :
  forall a b : float, finite a -> finite b ->
  Rabs (Statements.RU emin prec (val a - val b)) < bpow radix2 emax ->
  finite (sub_ru a b) /\ val (sub_ru a b) = Statements.RU emin prec (val a - val b).
Proof.
intros a b Fa Fb K. apply (upward_xval_real prec emax).
exact (IeeeBridgeUp.bu_sub_ru_in prec emax nan_minus a b Fa Fb K).
Qed.

Theorem add_num_core_real :
  forall a al tt : float, finite a -> finite al -> finite tt ->
  below_emax emax (add_num_lane_rounded emin prec (val a) (val al) (val tt)) ->
  let '(s, h, l) := add_num_core a al tt in
  finite s /\ finite h /\ finite l /\
  val h = fst (Upward2RealSum.add_num_lane emin prec (val a) (val al) (val tt)) /\
  val l = snd (Upward2RealSum.add_num_lane emin prec (val a) (val al) (val tt)).
Proof.
intros a al tt Fa Fal Ft B.
unfold below_emax, add_num_lane_rounded in B. cbv zeta in B.
apply Forall_cons_iff in B as [B1 B]. apply Forall_cons_iff in B as [B2 B].
apply Forall_cons_iff in B as [B3 B]. apply Forall_cons_iff in B as [B4 B].
apply Forall_cons_iff in B as [B5 B]. apply Forall_cons_iff in B as [B6 B].
apply Forall_cons_iff in B as [B7 B]. apply Forall_cons_iff in B as [B8 B].
apply Forall_cons_iff in B as [B9 B]. apply Forall_cons_iff in B as [B10 B].
apply Forall_cons_iff in B as [B11 _].
unfold add_num_core. cbv zeta.
destruct (add_in a tt Fa Ft B1) as [Fs Vs].
rewrite <- Vs in B2, B3, B4, B5, B6, B7, B8, B9, B10, B11.
destruct (sub_in a (add_ru a tt) Fa Fs B2) as [Far1 Var1].
rewrite <- Var1 in B3, B6, B7, B8, B9, B10, B11.
destruct (add_in _ tt Far1 Ft B3) as [Fat1 Vat1].
destruct (sub_in tt (add_ru a tt) Ft Fs B4) as [Far2 Var2].
rewrite <- Var2 in B5, B6, B7, B8, B9, B10, B11.
destruct (add_in _ a Far2 Fa B5) as [Fat2 Vat2].
destruct (min_step _ _ _ eq_refl Fat1 Fat2) as [Fe Ve].
rewrite <- Vat1, <- Vat2, <- Ve in B6, B7, B8, B9, B10, B11.
destruct (add_in _ al Fe Fal B6) as [Fc Vc].
rewrite <- Vc in B7, B8, B9, B10, B11.
destruct (add_in _ _ Fs Fc B7) as [Fh Vh].
rewrite <- Vh in B8, B9, B10, B11.
destruct (sub_in _ _ Fs Fh B8) as [Fbr1 Vbr1].
rewrite <- Vbr1 in B9.
destruct (add_in _ _ Fbr1 Fc B9) as [Fbt1 Vbt1].
destruct (sub_in _ _ Fc Fh B10) as [Fbr2 Vbr2].
rewrite <- Vbr2 in B11.
destruct (add_in _ _ Fbr2 Fs B11) as [Fbt2 Vbt2].
destruct (min_step _ _ _ eq_refl Fbt1 Fbt2) as [Fl Vl].
split; [exact Fs|split; [exact Fh|split; [exact Fl|split]]].
- rewrite Vh, Vc, Ve, Vat1, Vat2, Var1, Var2, Vs. reflexivity.
- rewrite Vl, Vbt1, Vbt2, Vbr1, Vbr2, Vh, Vc, Ve, Vat1, Vat2, Var1, Var2, Vs. reflexivity.
Qed.

Theorem add_num_lane_in_range :
  (6 <= prec)%Z ->
  forall a al tt : float, upper_pair a al -> finite tt ->
  Rabs ((val a + val al) + val tt) <= bpow radix2 (emax - 1) ->
  finite (fst (add_num_lane a al tt)) /\
  (val (fst (add_num_lane a al tt)) + val (snd (add_num_lane a al tt)))
    - ((val a + val al) + val tt)
    <= 64 * (bpow radix2 (- prec)) ^ 2 * Rabs ((val a + val al) + val tt)
       + 16 * bpow radix2 (ieee_emin prec emax).
Proof.
intros Hp a al tt Pa Ft R.
pose proof Pa as [Fa [Fal _]].
destruct (add_num_lane_mag prec emax Hp (val a) (val al) (val tt)
            (val_fmt a) (val_fmt al) (val_fmt tt) (upper_pair_sum a al Pa)
            (Rabs_le _ _ (val_Om a)) (Rabs_le _ _ (val_Om tt)) R) as [B Hm].
assert (C := add_num_core_real a al tt Fa Fal Ft B).
unfold add_num_lane. revert C. destruct (add_num_core a al tt) as [[s h] l].
intros [Fs [Fh [Fl [Vh Vl]]]].
rewrite (specials_fin s h l Fs Fh). cbn [fst snd].
rewrite <- Vh in Hm. rewrite (Rlt_bool_true _ _ Hm).
split; [exact Fh|]. rewrite Vh, Vl.
assert (Q : forall p : Z, bpow radix2 (- p) ^ 2 = Statements.u p * Statements.u p)
  by (intros p; unfold Statements.u; ring).
rewrite Q. change (bpow radix2 (ieee_emin prec emax)) with (Statements.eta emin).
apply (Upward2RealSumKernels.add_num_lane_excess emin prec Hp);
  [apply upper_pair_defs; exact Pa|apply val_fmt].
Qed.

End Lanes.
