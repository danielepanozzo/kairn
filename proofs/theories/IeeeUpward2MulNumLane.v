(* One lane of the two-limb product by a number of the round-up interval, upward_mul_num_2
   (gen/kernels/upward_mul_num_2.kernel; docs/developer/design/upward-multi.md, "The product,
   two limbs"), in the IEEE model on all values; and the fast-path lemma of the products.

   A lane of the listing multiplies a bound (ph, pl) of the state by a = |t|:
     p = RU(ph a), e = RU(ph a - p) (fms), c = RU(pl a), w = RU(e + c),
     h = RU(p + w), r = RU(p - h), l = RU(r + w)
   (num_lane); the generated function is the two lanes (lane 0 on the bound that gives the upper
   bound of x t, lane 1 on the other) when no leading product p is big, and the slow path,
   upward_mul_special_2 on x and the number padded to a state, otherwise
   (upward_mul_num_2_lanes, by computation).

   Main theorems:
   - heads_product_not_big, the products' fast-path lemma, its general part: for two floats ph
     and qh with second limbs pl and ql small against them (|pl| <= 2 u |ph|, |ql| <= 2 u |qh|:
     Upward2RealPairMul.small_tail, which upper pairs and their negations have), from precision
     7, if the exact product (ph + pl)(qh + ql) is at most 2^(emax-1) in magnitude then the
     product of the heads rounded upward, mul_ru ph qh, is finite and below Omega in magnitude:
     the test `big` of the listings is false on it. The argument: |ph qh| (1 - 2u)^2 is at most
     |(ph + pl)(qh + ql)| <= H = 2^(emax-1), so |ph qh| <= H + 4 eps with eps = 2^(emax-p), and
     rounding up adds less than eps below 2^emax; H + 5 eps < Omega = 2 H - eps from p >= 4.
     The design page tests this fact and finds it false at precisions 1 and 2; the statements
     ask p >= 7, which this proof uses (u <= 1/128) without needing as much.
   - num_lane_chain: a lane whose leading product p is finite and below Omega in magnitude, on
     an upper pair (ph, pl) and a finite a >= 0 whose exact product V = (ph + pl) a is above
     -Omega: every operation is in range (its exact value within Omega in magnitude), so every
     limb is the rounding up of the real model's (Upward2RealMulKernels.mul_num_lane), the
     result (h, l) is an upper pair, and h + l >= V.
   - ok_lane: a lane whose p passes the test (finite, below Omega in magnitude) has finite
     operands, and p = RU(ph a) with ph a within Omega in magnitude (p_step).
   The magnitudes, with eps = 2^(emax-p) and M = 2^emax: ph a is within Omega; ph a - p is in
   [-Omega, 0] (p >= ph a, and p <= 0 when ph a < 0); |pl a| <= 2 u |ph a| <= 2 eps; so
   e + c is in [-3 eps, 0]; p + w is at most p < Omega and at least V > -Omega; p - h is in
   [0, -w]; r + w in [w, 0]. *)
From Stdlib Require Import Reals ZArith Lia Lra Psatz.
From Flocq Require Import Core Binary.
From Kairn.Gen Require Import Statements.
From Kairn Require Import IeeeVocabulary IeeeExt IeeeDirected IeeeInterval1.
From Kairn Require Import IeeeUpwardVocabulary IeeeUpwardVocabulary2 IeeeUpwardOps.
From Kairn Require Import IeeeUpward2Facts.
From Kairn Require IeeeOperations IeeeUpwardOperations IeeeOps IeeeUpwardOps2.
From Kairn Require Upward2RealDefs Upward2RealSum Upward2RealPairMul Upward2RealMulKernels.
From Kairn.Gen Require Upward2Model.
Open Scope R_scope.

Section NumLane.
Variable prec emax : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.
Context {prec_lt_emax_ : BinarySingleNaN.Prec_lt_emax prec emax}.

Notation float := (binary_float prec emax).
Notation nan_of := {x : float | is_nan prec emax x = true}.
Variable nan_plus nan_minus nan_mult : float -> float -> nan_of.
Variable nan_fma : float -> float -> float -> nan_of.
Variable nan_opp nan_abs : float -> nan_of.
Variable nan_const : nan_of.
Variable max_nl : float -> float -> float.

Notation emin := (3 - emax - prec)%Z.
Notation fexp := (FLT_exp emin prec).
Notation format := (generic_format radix2 fexp).
Notation RUf := (round radix2 fexp Zceil).
Notation Om := (omega prec emax).
Notation M := (bpow radix2 emax).
Notation H := (bpow radix2 (emax - 1)).
Notation eps := (bpow radix2 (emax - prec)).
Notation uu := (bpow radix2 (- prec)).
Notation xv := (@xval prec emax).
Notation pzero := (IeeeOperations.pzero prec emax).
Notation pinf := (IeeeOperations.pinf prec emax).
Notation cmax := (IeeeUpwardOperations.cmax prec emax).
Notation add_ru := (IeeeUpwardOperations.add_ru prec emax nan_plus).
Notation sub_ru := (IeeeUpwardOperations.sub_ru prec emax nan_minus).
Notation mul_ru := (IeeeUpwardOperations.mul_ru prec emax nan_mult).
Notation fms_ru := (IeeeUpwardOperations.fms_ru prec emax nan_opp nan_fma).
Notation flt := (IeeeOperations.lt prec emax).
Notation feq := (IeeeOperations.eq prec emax).
Notation fabs := (IeeeOperations.abs prec emax nan_abs).
Notation fneg := (IeeeOperations.neg prec emax nan_opp).

(** * The constants *)

Lemma nl_eps_pos : 0 < eps.
Proof. apply bpow_gt_0. Qed.

Lemma nl_Om_M : Om = M - eps.
Proof. reflexivity. Qed.

Lemma nl_H_M : M = 2 * H.
Proof. change 2 with (bpow radix2 1). rewrite <- bpow_plus. f_equal. ring. Qed.

Lemma nl_eps_M : (4 <= prec)%Z -> 16 * eps <= M.
Proof.
intros Hp.
assert (E : M = eps * bpow radix2 prec) by (rewrite <- bpow_plus; f_equal; ring).
assert (K : 16 <= bpow radix2 prec) by (change 16 with (bpow radix2 4); apply bpow_le; lia).
rewrite E. generalize nl_eps_pos. nra.
Qed.

Lemma nl_uM : uu * M = eps.
Proof. rewrite <- bpow_plus. f_equal. ring. Qed.

Lemma nl_u_pos : 0 < uu.
Proof. apply bpow_gt_0. Qed.

Lemma nl_u_le : (7 <= prec)%Z -> uu <= / 128.
Proof. intros Hp. change (/ 128) with (bpow radix2 (-7)). apply bpow_le. lia. Qed.

Lemma nl_Om_pos : 0 < Om.
Proof. exact (upward2_omega_pos prec emax). Qed.

Lemma nl_val_Om : forall a : float, - Om <= val a <= Om.
Proof. exact (upward2_val_omega prec emax). Qed.

Lemma nl_val_fmt : forall a : float, format (val a).
Proof. exact (upward2_val_format prec emax). Qed.

(* Rounding up below 2^emax adds less than eps. *)
Lemma nl_RU_gap : forall z : R, Rabs z < M -> RUf z < z + eps.
Proof.
intros z Hz.
assert (G := Upward2RealSum.RU_ge emin prec z).
destruct (Req_dec z 0) as [Z|Z].
- subst z. rewrite round_0 by auto with typeclass_instances. generalize nl_eps_pos. lra.
- assert (E := error_lt_ulp radix2 fexp Zceil z Z).
  rewrite ulp_neq_0 in E by exact Z.
  assert (K : (cexp radix2 fexp z <= emax - prec)%Z).
  { unfold cexp, FLT_exp. assert (Mz := mag_le_bpow radix2 z emax Z Hz).
    generalize prec_lt_emax_ prec_gt_0_. unfold BinarySingleNaN.Prec_lt_emax, Prec_gt_0.
    intros P Q. lia. }
  assert (B := bpow_le radix2 _ _ K).
  rewrite Rabs_pos_eq in E by lra. lra.
Qed.

(** * One operation rounded up, in range *)

Lemma ru_in : forall (z : float) (t : R), xv z = xru prec emax (XFin t) -> - Om <= t <= Om ->
  finite z /\ val z = RUf t.
Proof.
intros z t E B. rewrite (xru_in prec emax) in E by exact B.
exact (upward_xval_real prec emax z _ E).
Qed.

(* A finite result below Omega in magnitude: the exact value is within Omega, and the result its
   rounding up. *)
Lemma ru_fin_lt :
  forall (z : float) (t : R), xv z = xru prec emax (XFin t) -> finite z -> Rabs (val z) < Om ->
  - Om <= t <= Om /\ val z = RUf t.
Proof.
intros z t E F B. rewrite (xru_real prec emax) in E.
change (IeeeBridge.Omega prec emax) with Om in E.
rewrite (upward_xval_finite prec emax z F) in E.
revert E. destruct (Rlt_bool_spec Om t) as [C|C]; intros E; [discriminate E|].
revert E. destruct (Rlt_bool_spec t (- Om)) as [D|D]; intros E; injection E; intros K.
- rewrite K in B. rewrite Rabs_Ropp, Rabs_pos_eq in B by (left; exact nl_Om_pos). lra.
- split; [lra|exact K].
Qed.

(** * The test of the leading products *)

(* A product rounded up that passes the test: finite operands, and the rounding up of the exact
   product, which is within Omega in magnitude. *)
Lemma p_step :
  forall a b : float, flt (fabs (mul_ru a b)) cmax = true ->
  finite a /\ finite b /\ finite (mul_ru a b) /\ Rabs (val (mul_ru a b)) < Om /\
  - Om <= val a * val b <= Om /\ val (mul_ru a b) = RUf (val a * val b).
Proof.
intros a b K. apply (IeeeUpwardOps2.lt_abs_cmax prec emax nan_abs) in K. destruct K as [F B].
assert (Fab : finite a /\ finite b).
{ destruct (IeeeOps.finite_dec prec emax a) as [Fa|Fa];
    [destruct (IeeeOps.finite_dec prec emax b) as [Fb|Fb]|].
  - split; assumption.
  - exfalso. assert (E := mul_ru_nonfinite prec emax nan_mult a b (or_intror Fb)).
    rewrite (upward_xval_finite prec emax _ F) in E.
    exact (xmul_nonfinite prec emax a b (or_intror Fb) _ (eq_sym E)).
  - exfalso. assert (E := mul_ru_nonfinite prec emax nan_mult a b (or_introl Fa)).
    rewrite (upward_xval_finite prec emax _ F) in E.
    exact (xmul_nonfinite prec emax a b (or_introl Fa) _ (eq_sym E)). }
destruct Fab as [Fa Fb].
destruct (ru_fin_lt _ _ (mul_ru_finite prec emax nan_mult a b Fa Fb) F B) as [R V].
split; [exact Fa|split; [exact Fb|split; [exact F|split; [exact B|split; [exact R|exact V]]]]].
Qed.

(* The arithmetic of the fast-path lemma: (1 - 2u) x <= X, (1 - 2u) y <= Y and X Y <= H give
   x y <= H + 4 eps, with eps = 2 u H and u <= 1/128. *)
Lemma nl_heads_mag :
  forall u h e x y X Y : R, 0 < u -> u <= / 128 -> u * h * 2 = e ->
  0 <= x -> 0 <= y -> (1 - 2 * u) * x <= X -> (1 - 2 * u) * y <= Y -> X * Y <= h ->
  x * y <= h + 4 * e.
Proof.
intros u h e x y X Y U0 U1 UH X0 Y0 Mx My B.
assert (A1 : 0 <= (1 - 2 * u) * x) by (apply Rmult_le_pos; lra).
assert (A2 : 0 <= (1 - 2 * u) * y) by (apply Rmult_le_pos; lra).
assert (K1 : ((1 - 2 * u) * x) * ((1 - 2 * u) * y) <= h).
{ apply Rle_trans with (2 := B). apply Rmult_le_compat; assumption. }
assert (Q : 0 <= x * y) by (apply Rmult_le_pos; assumption).
assert (K2 : (1 - 4 * u) * (x * y) <= h).
{ apply Rle_trans with (2 := K1).
  replace ((1 - 2 * u) * x * ((1 - 2 * u) * y)) with ((1 - 2 * u) * (1 - 2 * u) * (x * y))
    by ring.
  apply Rmult_le_compat_r; [exact Q|nra]. }
assert (K3 : x * y <= 2 * h) by nra.
assert (K4 : u * (x * y) <= u * (2 * h)) by (apply Rmult_le_compat_l; lra).
nra.
Qed.

(* The fast-path lemma of the products, its general part: when the exact product of two pairs
   whose second limbs are small is at most 2^(emax-1) in magnitude, the product of their heads
   rounded upward passes the test. *)
Theorem heads_product_not_big :
  (7 <= prec)%Z ->
  forall (ph qh : float) (pl ql : R), finite ph -> finite qh ->
  Upward2RealPairMul.small_tail prec (val ph) pl ->
  Upward2RealPairMul.small_tail prec (val qh) ql ->
  Rabs ((val ph + pl) * (val qh + ql)) <= H ->
  flt (fabs (mul_ru ph qh)) cmax = true.
Proof.
intros Hp ph qh pl ql Fp Fq Tp Tq B.
unfold Upward2RealPairMul.small_tail, Statements.u in Tp, Tq.
assert (U0 := nl_u_pos). assert (U1 := nl_u_le Hp).
assert (E0 := nl_eps_pos). assert (EM := nl_eps_M ltac:(lia)). assert (HM := nl_H_M).
assert (UH : uu * H * 2 = eps).
{ rewrite <- nl_uM, HM. ring. }
assert (Mx : (1 - 2 * uu) * Rabs (val ph) <= Rabs (val ph + pl)).
{ generalize (Rabs_triang_inv (val ph) (- pl)). rewrite Rabs_Ropp.
  replace (val ph - - pl) with (val ph + pl) by ring. intros K. lra. }
assert (My : (1 - 2 * uu) * Rabs (val qh) <= Rabs (val qh + ql)).
{ generalize (Rabs_triang_inv (val qh) (- ql)). rewrite Rabs_Ropp.
  replace (val qh - - ql) with (val qh + ql) by ring. intros K. lra. }
rewrite Rabs_mult in B.
assert (Pq : Rabs (val ph * val qh) <= H + 4 * eps).
{ rewrite Rabs_mult.
  exact (nl_heads_mag uu H eps _ _ _ _ U0 U1 UH (Rabs_pos _) (Rabs_pos _) Mx My B). }
assert (Bq : - Om <= val ph * val qh <= Om).
{ apply Rabs_le_inv. rewrite nl_Om_M. lra. }
assert (Vq : xv (mul_ru ph qh) = xru prec emax (XFin (val ph * val qh)))
  by exact (mul_ru_finite prec emax nan_mult ph qh Fp Fq).
destruct (ru_in _ _ Vq Bq) as [F V].
apply (IeeeUpwardOps2.lt_abs_cmax prec emax nan_abs). split; [exact F|].
rewrite V. apply Rabs_lt.
assert (G := Upward2RealSum.RU_ge emin prec (val ph * val qh)).
assert (Pq' := Rabs_le_inv _ _ Pq).
destruct (Rle_or_lt 0 (val ph * val qh)) as [S|S].
- assert (Gap : RUf (val ph * val qh) < val ph * val qh + eps).
  { apply nl_RU_gap. rewrite Rabs_pos_eq by exact S. lra. }
  rewrite nl_Om_M. split; lra.
- assert (Np := Upward2RealSum.RU_nonpos emin prec (val ph * val qh) ltac:(lra)).
  rewrite nl_Om_M. split; lra.
Qed.

(** * One lane *)

Definition num_lane (ph pl a : float) : float * float :=
  let p := mul_ru ph a in
  let e := fms_ru ph a p in
  let c := mul_ru pl a in
  let w := add_ru e c in
  let h := add_ru p w in
  let r := sub_ru p h in
  let l := add_ru r w in
  (h, l).

Theorem num_lane_chain :
  (7 <= prec)%Z ->
  forall ph pl a : float, upper_pair ph pl -> finite a -> 0 <= val a ->
  forall p e c w h r l : float,
  p = mul_ru ph a -> e = fms_ru ph a p -> c = mul_ru pl a -> w = add_ru e c ->
  h = add_ru p w -> r = sub_ru p h -> l = add_ru r w ->
  finite p -> Rabs (val p) < Om -> - Om < (val ph + val pl) * val a ->
  upper_pair h l /\ (val ph + val pl) * val a <= val h + val l /\
  val h = fst (Upward2RealMulKernels.mul_num_lane emin prec (val ph) (val pl) (val a)) /\
  val l = snd (Upward2RealMulKernels.mul_num_lane emin prec (val ph) (val pl) (val a)).
Proof.
intros Hp ph pl a Pp Fa A0 p e c w h r l Ep Ee Ec Ew Eh Er El Fp Bp HV.
pose proof Pp as [Fph [Fpl _]].
assert (Lnp := upper_pair_l_nonpos prec emax ph pl Pp).
assert (Tl : Rabs (val pl) <= 2 * uu * Rabs (val ph)).
{ destruct (Upward2RealPairMul.small_tail_upper_normalized emin prec (val ph) (val pl)
              (upper_pair_normalized prec emax ph pl Pp)) as [T _].
  exact T. }
assert (U0 := nl_u_pos). assert (U1 := nl_u_le Hp).
assert (E0 := nl_eps_pos). assert (EM := nl_eps_M ltac:(lia)). assert (uM := nl_uM).
assert (O0 := nl_Om_pos). assert (OM := nl_Om_M).
assert (F0 : format 0) by apply generic_format_0.
(* p = RU(ph a) *)
assert (Vp0 : xv p = xru prec emax (XFin (val ph * val a)))
  by (rewrite Ep; exact (mul_ru_finite prec emax nan_mult ph a Fph Fa)).
destruct (ru_fin_lt p _ Vp0 Fp Bp) as [Bpa Vp].
assert (Gp : val ph * val a <= val p) by (rewrite Vp; apply (Upward2RealSum.RU_ge emin prec)).
assert (Bp' := Rabs_def2 _ _ Bp).
assert (Gp2 : val p < val ph * val a + eps).
{ rewrite Vp. apply nl_RU_gap. apply Rabs_le in Bpa. lra. }
assert (Apa : Rabs (val ph * val a) <= Om) by (apply Rabs_le; exact Bpa).
(* e = RU(ph a - p) *)
assert (Ve0 : xv e = xru prec emax (XFin (val ph * val a - val p))).
{ rewrite Ee. exact (IeeeUpwardOps2.fms_ru_finite prec emax nan_opp nan_fma ph a p Fph Fa Fp). }
assert (Be : - Om <= val ph * val a - val p <= Om).
{ split; [|lra].
  destruct (Rle_or_lt 0 (val ph * val a)) as [S|S]; [lra|].
  assert (Np : val p <= 0)
    by (rewrite Vp; apply (Upward2RealSum.RU_nonpos emin prec); lra).
  lra. }
destruct (ru_in e _ Ve0 Be) as [Fe Ve].
assert (Ge : val ph * val a - val p <= val e)
  by (rewrite Ve; apply (Upward2RealSum.RU_ge emin prec)).
assert (Le : val e <= 0) by (rewrite Ve; apply (Upward2RealSum.RU_nonpos emin prec); lra).
(* c = RU(pl a) *)
assert (Tla : Rabs (val pl * val a) <= 2 * eps).
{ rewrite Rabs_mult, (Rabs_pos_eq (val a) A0).
  apply Rle_trans with (2 * uu * Rabs (val ph) * val a); [apply Rmult_le_compat_r; lra|].
  replace (2 * uu * Rabs (val ph) * val a) with (2 * uu * Rabs (val ph * val a))
    by (rewrite Rabs_mult, (Rabs_pos_eq (val a) A0); ring).
  rewrite <- uM. assert (Q : Rabs (val ph * val a) <= M) by lra.
  assert (Q2 : uu * Rabs (val ph * val a) <= uu * M) by (apply Rmult_le_compat_l; lra).
  lra. }
assert (Tla' := Rabs_le_inv _ _ Tla).
assert (Lpa : val pl * val a <= 0) by nra.
assert (Vc0 : xv c = xru prec emax (XFin (val pl * val a)))
  by (rewrite Ec; exact (mul_ru_finite prec emax nan_mult pl a Fpl Fa)).
destruct (ru_in c _ Vc0 ltac:(split; lra)) as [Fc Vc].
assert (Gc : val pl * val a <= val c) by (rewrite Vc; apply (Upward2RealSum.RU_ge emin prec)).
assert (Lc : val c <= 0) by (rewrite Vc; apply (Upward2RealSum.RU_nonpos emin prec); lra).
(* w = RU(e + c) *)
assert (Vw0 : xv w = xru prec emax (XFin (val e + val c)))
  by (rewrite Ew; exact (add_ru_finite prec emax nan_plus e c Fe Fc)).
destruct (ru_in w _ Vw0 ltac:(split; lra)) as [Fw Vw].
assert (Gw : val e + val c <= val w) by (rewrite Vw; apply (Upward2RealSum.RU_ge emin prec)).
assert (Lw : val w <= 0) by (rewrite Vw; apply (Upward2RealSum.RU_nonpos emin prec); lra).
(* h = RU(p + w) *)
assert (Vh0 : xv h = xru prec emax (XFin (val p + val w)))
  by (rewrite Eh; exact (add_ru_finite prec emax nan_plus p w Fp Fw)).
destruct (ru_in h _ Vh0 ltac:(split; lra)) as [Fh Vh].
assert (Gh : val p + val w <= val h) by (rewrite Vh; apply (Upward2RealSum.RU_ge emin prec)).
assert (Lh : val h <= val p)
  by (rewrite Vh; apply (Upward2RealSum.RU_least emin prec); [apply nl_val_fmt|lra]).
(* r = RU(p - h) *)
assert (Vr0 : xv r = xru prec emax (XFin (val p - val h)))
  by (rewrite Er; exact (IeeeUpwardOps2.sub_ru_finite prec emax nan_minus p h Fp Fh)).
destruct (ru_in r _ Vr0 ltac:(split; lra)) as [Fr Vr].
assert (Gr : val p - val h <= val r) by (rewrite Vr; apply (Upward2RealSum.RU_ge emin prec)).
assert (Lr : val r <= - val w).
{ rewrite Vr. apply (Upward2RealSum.RU_least emin prec); [|lra].
  apply generic_format_opp. apply nl_val_fmt. }
(* l = RU(r + w) *)
assert (Vl0 : xv l = xru prec emax (XFin (val r + val w)))
  by (rewrite El; exact (add_ru_finite prec emax nan_plus r w Fr Fw)).
destruct (ru_in l _ Vl0 ltac:(split; lra)) as [Fl Vl].
assert (Gl : val r + val w <= val l) by (rewrite Vl; apply (Upward2RealSum.RU_ge emin prec)).
assert (Ll : val l <= 0) by (rewrite Vl; apply (Upward2RealSum.RU_nonpos emin prec); lra).
(* the conclusions *)
assert (Up : (val ph + val pl) * val a <= val p + val w) by nra.
split; [|split; [nra|split]].
- split; [exact Fh|split; [exact Fl|split]].
  + unfold ru_real, ieee_emin.
    change (round radix2 (FLT_exp (3 - emax - prec) prec) Zceil (val h + val l))
      with (RUf (val h + val l)).
    rewrite Vh. apply (Upward2RealSum.RU_sandwich emin prec); [lra|]. rewrite <- Vh. lra.
  + intros K. exfalso.
    assert (Q : Rabs (val h) < Om) by (apply Rabs_def1; lra).
    change (omega prec emax) with Om in K. lra.
- unfold Upward2RealMulKernels.mul_num_lane, Upward2RealDefs.fast_two_sum, Upward2RealDefs.add_up,
    Upward2RealDefs.sub_up, Upward2RealDefs.mul_up, Upward2RealDefs.fma_up, Upward2RealDefs.neg,
    Statements.RU.
  cbv zeta. cbn [fst].
  rewrite Vh, Vw, Ve, Vc, Vp. unfold Rminus. reflexivity.
- unfold Upward2RealMulKernels.mul_num_lane, Upward2RealDefs.fast_two_sum, Upward2RealDefs.add_up,
    Upward2RealDefs.sub_up, Upward2RealDefs.mul_up, Upward2RealDefs.fma_up, Upward2RealDefs.neg,
    Statements.RU.
  cbv zeta. cbn [snd].
  rewrite Vl, Vr, Vh, Vw, Ve, Vc, Vp. unfold Rminus. reflexivity.
Qed.

Corollary num_lane_ok :
  (7 <= prec)%Z ->
  forall ph pl a : float, upper_pair ph pl -> finite a -> 0 <= val a ->
  flt (fabs (mul_ru ph a)) cmax = true -> - Om < (val ph + val pl) * val a ->
  upper_pair (fst (num_lane ph pl a)) (snd (num_lane ph pl a)) /\
  (val ph + val pl) * val a <= val (fst (num_lane ph pl a)) + val (snd (num_lane ph pl a)) /\
  val (fst (num_lane ph pl a)) =
    fst (Upward2RealMulKernels.mul_num_lane emin prec (val ph) (val pl) (val a)) /\
  val (snd (num_lane ph pl a)) =
    snd (Upward2RealMulKernels.mul_num_lane emin prec (val ph) (val pl) (val a)).
Proof.
intros Hp ph pl a Pp Fa A0 K HV.
destruct (p_step ph a K) as [_ [_ [Fp [Bp _]]]].
exact (num_lane_chain Hp ph pl a Pp Fa A0 _ _ _ _ _ _ _
         eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl Fp Bp HV).
Qed.

(** * The generated function *)

Lemma upward_mul_num_2_lanes :
  forall xuh xul xnh xnl t : float,
  Upward2Model.upward_mul_num_2 prec emax nan_plus nan_minus nan_mult nan_fma nan_opp nan_abs
    nan_const max_nl xuh xul xnh xnl t =
  let P0 := if flt t pzero then xnh else xuh in
  let L0 := if flt t pzero then xnl else xul in
  let P1 := if flt t pzero then xuh else xnh in
  let L1 := if flt t pzero then xul else xnl in
  let tu := if flt (fabs t) pinf then t else pinf in
  let tn := if flt (fabs t) pinf then (if feq t pzero then pzero else fneg t) else pinf in
  if andb (flt (fabs (mul_ru P0 (fabs t))) cmax) (flt (fabs (mul_ru P1 (fabs t))) cmax) then
    (fst (num_lane P0 L0 (fabs t)), snd (num_lane P0 L0 (fabs t)),
     fst (num_lane P1 L1 (fabs t)), snd (num_lane P1 L1 (fabs t)))
  else
    Upward2Model.upward_mul_special_2 prec emax nan_mult nan_opp nan_const max_nl
      xuh xul xnh xnl tu pzero tn pzero.
Proof.
intros. cbv [Upward2Model.upward_mul_num_2 num_lane fst snd].
destruct (Upward2Model.upward_mul_special_2 prec emax nan_mult nan_opp nan_const max_nl
            xuh xul xnh xnl _ pzero _ pzero) as [[[suh sul] snh] snl].
destruct (flt (fabs (mul_ru (if flt t pzero then xnh else xuh) (fabs t))) cmax);
  destruct (flt (fabs (mul_ru (if flt t pzero then xuh else xnh) (fabs t))) cmax);
  reflexivity.
Qed.

End NumLane.
