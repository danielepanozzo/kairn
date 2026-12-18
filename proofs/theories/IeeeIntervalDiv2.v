(* The quotient of two intervals with bounds of two limbs, in the IEEE model, on all values:
   interval_div_2 (stage S3 of docs/developer/design/operation-list-plan.md; the design is
   docs/developer/design/enclosure-divsqrt.md, "Two limbs").

   The listing. Each bound is the quotient of a bound of X by a bound of Y, the two chosen by
   their signs as in interval_div_1 (IeeeIntervalDiv1.v), on the leading limbs: a canonical
   2-limb value has the sign of its leading limb. The quotient n / d of two finite bounds is
   div_2_2 (JMP17 Algorithm 17 with Algorithm 9; IeeeDiv22.v), w = (w0, w1), whose error is
   at most B = c |v| + eta + 2 eta / |d0| with c = (15 + 56 u) u^2 and v = n / d. The
   owner's decision of 2026-12-17, "Widen by the proved bound": w is moved outward by a
   number e of the format that is at least B, computed from |w0| and d0 by roundings to
   nearest of nonnegative numbers,

       q = RN(N / m) 4u with m = min(|d0|, 4u),  t = RN(|w0| C + q),  e = RN(t G + N),

   with C = (1 + u) c and G = 1 / ((1 - u)^3 (1 - c)) rounded up and N = eta / (2u) the
   smallest normal number (the constants of the listing; no constant and no operation of the
   radius is subnormal: N / m is normal and finite, its product by 4u exact, and q is
   RN(2 eta / |d0|) for |d0| < 4u and N above, where 2 eta / |d0| <= N). Then the lower bound is w0 + RD(w1 - e) and the upper
   one w0 + RU(w1 + e), each renormalized by two_sum_ord, as mul_dir_2_2 does with its
   radius (Directed2.v, outward_down and outward_up). A zero dividend gives 0 exactly, an
   infinite operand the quotient of IEEE 754 of the leading limbs (an infinity or a zero)
   with second limb +0, and a moved bound that is not finite the infinity on its side.

   What is proved (interval_div_2_correct, the generated statement of
   proofs/gen/IeeeStatements.v), for canonical operands, from precision 7 (that of
   div_2_2):
     I1  the result Z is canonical;
     I2  Z is empty exactly when the exact range is: an operand empty, or Y = [0, 0];
     I3  x / y is a member of Z for every member x of X and every member y <> 0 of Y,
         unbounded operands included;
     I4  for bounded operands, with lo and hi the bounds of the exact range: when each
         finite bound of X is zero or at least T = 2^(2 prec) eta in magnitude
         (dividend_large) and Z is bounded, lo - zl <= A |lo| + B and zu - hi <= A |hi| + B,
         A and B the constants of the claim (REL and ABS below, about 36 u^2 and 4 N in
         binary64 and binary32); and for a nonempty range an infinite bound of the range is
         that bound of Z;
     I5  for bounded operands with a nonempty range, Z is bounded when every member of the
         range and every member of X is at most 2^(emax - 1) in magnitude.

   The proofs.
   - The radius (radius_lower, radius_upper, outward_dist): a rounding to nearest of x >= 0
     is between (1 - u) x - eta / 2 and (1 + u) x + eta / 2 (rnd_err_le); q is between
     (1 - u) Q - eta / 2 and (1 + u) Q + eta / 2 + N, Q = 2 eta / |d0| (oq_spec). From below,
     with G (1 - u)^3 (1 - c) >= 1, C >= (1 + u) c and N (1 - u)^4 (1 - c) >= 4 eta, e (1 - c)
     is at least (1 + u) c |w0| + 2 eta / |d0| + eta, and that is at least B (1 - c) because
     |v| <= (|w| + eta + 2 eta / |d0|) / (1 - c) and |w| <= (1 + u) |w0| (err_le_radius;
     the three negative terms eta / 2 of the roundings are paid by the 4 eta that N exceeds,
     with G <= 2). From above, e <= (1 + u)^2 G C |w0| + (1 + u)^3 G Q + the terms in eta and
     N, and the
     outward step moves by at most 2 e + max(eta, 2 u (u |w0| + e)). With
     |w0| <= ((1 + c) |v| + eta + Q) / (1 - u) and, when |n| >= T, Q = 2 eta / |d0| <=
     2 (1 + u) u^2 |v| (|d| <= (1 + u) |d0| and eta = u^2 T), that is the claim's
     A |v| + B; the claim writes G, C and H with the bound RU(x) <= x (1 + 2 u) + eta
     (Directed2.ru_gap), and the N above q with the H of the radius.
   - Finiteness: with |n| <= 2^(emax - 1) and |v| <= 2^(emax - 1), w0 is finite
     (div_2_2_core), |w0| <= 17/4 2^(emax - 3), and e and |w1| are far below 2^(emax - 4);
     then the two last sums are finite (add_up_1_small, two_sum_ord_small).
   - The selection of the bounds is that of interval_div_1 on the leading limbs; with the
     signs of the 2-limb values (lead_sign) the bounds of the exact range are those of
     IeeeIntervalDiv1.v (range_lower_A and the others, on the extended values of the 2-limb
     bounds), and result_of_range_g turns them into I1 to I5. *)
From Stdlib Require Import Reals ZArith Bool Lia Lra Psatz Classical_Prop.
From Flocq Require Import Core Binary Mult_error.
From Kairn.Gen Require Import Model Statements IeeeStatements.
From Kairn Require Import Format Normalized IeeeBridge IeeeVocabulary IeeeOps IeeeExt.
From Kairn Require Import IeeeBallFinite IeeeDirected IeeeIntervalVocabulary IeeeInterval1.
From Kairn Require Import IeeeInterval2 IeeeDivSqrtOps IeeeDiv22 IeeeIntervalDiv1.
From Kairn Require Directed2 IeeeIntervalMul2 Ball2 IeeeOperations BallPow2.
From Kairn.Gen Require IeeeModel.
Open Scope R_scope.

Section IeeeIntervalDiv2.
Variable prec emax : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.
Context {prec_lt_emax_ : BinarySingleNaN.Prec_lt_emax prec emax}.

Notation float := (binary_float prec emax).
Notation nan_of := {x : float | is_nan prec emax x = true}.
Variable nan_plus : float -> float -> nan_of.
Variable nan_minus : float -> float -> nan_of.
Variable nan_opp : float -> nan_of.
Variable nan_abs : float -> nan_of.
Variable nan_fma : float -> float -> float -> nan_of.
Variable nan_div : float -> float -> nan_of.

Hypothesis prec_ge_7 : (7 <= prec)%Z.

Notation emin := (3 - emax - prec)%Z.
Notation fexp := (FLT_exp emin prec).
Notation format := (generic_format radix2 fexp).
Notation rnd := (round radix2 fexp (Znearest tie_even)).
Notation fin x := (is_finite prec emax x = true).
Notation b2r := (B2R prec emax).
Notation neg := (IeeeOperations.neg prec emax nan_opp).
Notation fabs := (IeeeOperations.abs prec emax nan_abs).
Notation fma := (IeeeOperations.fma prec emax nan_fma).
Notation fdiv := (IeeeOperations.div prec emax nan_div).
Notation flt := (IeeeOperations.lt prec emax).
Notation fle := (IeeeOperations.le prec emax).
Notation feq := (IeeeOperations.eq prec emax).
Notation pzero := (IeeeOperations.pzero prec emax).
Notation pinf := (IeeeOperations.pinf prec emax).
Notation ninf := (B754_infinity prec emax true).
Notation const_of := (IeeeOperations.const_of prec emax).
Notation xv := (@xval prec emax).
Notation xv2 := (@xval_2 prec emax).
Notation Om := (Omega prec emax).
Notation two_sum_ord := (IeeeModel.two_sum_ord prec emax nan_plus nan_minus nan_abs).
Notation add_up_1 := (IeeeModel.add_up_1 prec emax nan_plus nan_minus nan_abs).
Notation div_2_2 := (IeeeModel.div_2_2 prec emax nan_plus nan_minus nan_opp nan_fma nan_div).
Notation interval_div_2 :=
  (IeeeModel.interval_div_2 prec emax nan_plus nan_minus nan_opp nan_abs nan_fma nan_div).
Notation k1 := (IeeeModel.up_interval_div_2_1 prec emax).
Notation k2 := (IeeeModel.up_interval_div_2_2 prec emax).
Notation k4 := (IeeeModel.up_interval_div_2_4 prec emax).
Notation Nc := (IeeeModel.up_ball_mul_pow2_1_0 prec emax).
Notation Nr := (bpow radix2 (emin + prec - 1)).
Notation prod := (IeeeOperations.prod prec emax nan_fma).
Notation uu := (u prec).
Notation et := (eta emin).
Notation H2 := (bpow radix2 (emax - 1)).
Notation M := (bpow radix2 (emax - 3)).
Notation T := (bpow radix2 (2 * prec) * eta emin).

Let Hprec : (0 < prec)%Z.
Proof. exact prec_gt_0_. Qed.
Let Hemax : (prec < emax)%Z.
Proof. exact prec_lt_emax_. Qed.

(** * The constants *)

(* c, and the expressions that the listing rounds up. *)
Definition cq : R := (15 + 56 * uu) * uu ^ 2.
Definition Cx : R := (1 + uu) * (15 + 56 * uu) * uu ^ 2.
Definition Gx : R := 1 / ((1 - uu) ^ 3 * (1 - cq)).
Definition Hx : R := 4 * et / ((1 - uu) ^ 4 * (1 - cq)).

(* The bound RU(x) <= x (1 + 2 u) + eta that the claim writes in place of RU(x). *)
Definition plus_up (x : R) : R := x * (1 + 2 * uu) + et.

(* The constants of the claim, for constants G, C, H of the radius. *)
Definition A1 (G C : R) : R := 2 * (1 + uu) ^ 3 * G * C + 2 * uu ^ 2.
Definition GAM (G H : R) : R :=
  (1 + uu) ^ 2 * G * et / 2 + (1 + uu) * G * et / 2 + (1 + uu) * H + et / 2.
Definition REL (G C : R) : R :=
  A1 G C * (1 + cq) / (1 - uu) + (A1 G C / (1 - uu) + 2 * (1 + uu) ^ 4 * G) * 2 * (1 + uu) * uu ^ 2.
Definition ABS (G C H : R) : R := A1 G C * et / (1 - uu) + 2 * (1 + uu) * GAM G H + et.

Definition RELp : R := REL (plus_up Gx) (plus_up Cx).
(* The H of the claim: that of the radius, N, and the N above q, through G (radius_upper). *)
Definition HN (G : R) : R := plus_up Nr + (1 + uu) * G * Nr.
Definition ABSp : R := ABS (plus_up Gx) (plus_up Cx) (HN (plus_up Gx)).

Lemma u_small : 0 < uu <= / 128.
Proof.
split; [apply bpow_gt_0|]. unfold u. change (/ 128) with (bpow radix2 (-7)). apply bpow_le. lia.
Qed.

Lemma eta_pos : 0 < et.
Proof. apply bpow_gt_0. Qed.

Lemma eta_small : et <= / 4096.
Proof. unfold eta. change (/ 4096) with (bpow radix2 (-12)). apply bpow_le. lia. Qed.

Lemma cq_small : 0 <= cq <= / 1024.
Proof.
destruct u_small as [U0 U1]. unfold cq.
assert (Q : 0 <= uu ^ 2 <= / 16384).
{ replace (uu ^ 2) with (uu * uu) by ring. split; [nra|].
  apply Rle_trans with (/ 128 * / 128); [apply Rmult_le_compat; lra|lra]. }
assert (A : 15 <= 15 + 56 * uu <= 16) by lra.
split; [apply Rmult_le_pos; lra|].
apply Rle_trans with (16 * / 16384); [apply Rmult_le_compat; lra|lra].
Qed.

Lemma Cx_eq : Cx = (1 + uu) * cq.
Proof. unfold Cx, cq. ring. Qed.

Lemma Cx_small : 0 <= Cx <= / 512.
Proof.
destruct u_small as [U0 U1]. destruct cq_small as [C0 C1]. rewrite Cx_eq.
split; [apply Rmult_le_pos; lra|].
apply Rle_trans with (2 * / 1024); [apply Rmult_le_compat; lra|lra].
Qed.

(* (1 - u)^k (1 - c) is between 1/2 and 1 for k <= 4. *)
Lemma den_bounds :
  forall k : nat, (k <= 4)%nat -> / 2 <= (1 - uu) ^ k * (1 - cq) <= 1.
Proof.
intros k Hk. destruct u_small as [U0 U1]. destruct cq_small as [C0 C1].
assert (P : (127 / 128) ^ k <= (1 - uu) ^ k <= 1).
{ split.
  - apply pow_incr. lra.
  - assert (K := pow_incr (1 - uu) 1 k ltac:(lra)). rewrite pow1 in K. exact K. }
assert (P4 : (127 / 128) ^ 4 <= (127 / 128) ^ k).
{ destruct k as [|[|[|[|[|k]]]]]; [cbn [pow]; lra..|lia]. }
assert (E4 : (127 / 128) ^ 4 = 260144641 / 268435456) by (simpl; field).
split.
- apply Rle_trans with ((127 / 128) ^ 4 * (1 - / 1024)); [rewrite E4; lra|].
  apply Rmult_le_compat; lra.
- assert (K : (1 - uu) ^ k * (1 - cq) <= 1 * 1).
  { apply Rmult_le_compat; [apply pow_le; lra|lra|exact (proj2 P)|lra]. }
  lra.
Qed.

Lemma Gx_bounds : 1 <= Gx <= 2 /\ Gx * ((1 - uu) ^ 3 * (1 - cq)) = 1.
Proof.
destruct (den_bounds 3 ltac:(lia)) as [D0 D1]. unfold Gx.
split; [split|].
- unfold Rdiv. rewrite Rmult_1_l. rewrite <- Rinv_1. apply Rinv_le_contravar; lra.
- unfold Rdiv. rewrite Rmult_1_l. replace 2 with (/ / 2) by (field). apply Rinv_le_contravar; lra.
- unfold Rdiv. rewrite Rmult_1_l. apply Rinv_l. apply Rgt_not_eq. lra.
Qed.

Lemma Hx_bounds : 4 * et <= Hx <= 8 * et /\ Hx * ((1 - uu) ^ 4 * (1 - cq)) = 4 * et.
Proof.
destruct (den_bounds 4 ltac:(lia)) as [D0 D1]. assert (e0 := eta_pos). unfold Hx.
assert (I0 : 1 <= / ((1 - uu) ^ 4 * (1 - cq))).
{ rewrite <- Rinv_1. apply Rinv_le_contravar; lra. }
assert (I1 : / ((1 - uu) ^ 4 * (1 - cq)) <= 2).
{ replace 2 with (/ / 2) by field. apply Rinv_le_contravar; lra. }
split; [split|]; unfold Rdiv.
- rewrite <- (Rmult_1_r (4 * et)) at 1. apply Rmult_le_compat_l; lra.
- apply Rle_trans with (4 * et * 2); [apply Rmult_le_compat_l; lra|lra].
- rewrite Rmult_assoc, Rinv_l; [ring|apply Rgt_not_eq; lra].
Qed.

(* N, the smallest normal number, eta / (2u): above H. *)
Lemma Nr_2u : Nr * (2 * uu) = et.
Proof. unfold eta, u. change 2 with (bpow radix2 1). rewrite <- 2!bpow_plus. f_equal; ring. Qed.

Lemma Nr_eq : Nr = et / (2 * uu).
Proof.
assert (U0 : 0 < uu) by apply bpow_gt_0. rewrite <- Nr_2u. field. apply Rgt_not_eq. lra.
Qed.

Lemma Nr_small : 0 < Nr <= / 64.
Proof.
split; [apply bpow_gt_0|]. change (/ 64) with (bpow radix2 (-6)). apply bpow_le. lia.
Qed.

Lemma Hx_le_Nr : Hx <= Nr.
Proof.
destruct Hx_bounds as [[_ H8] _]. destruct u_small as [U0 U1].
apply Rle_trans with (1 := H8). rewrite <- Nr_2u.
assert (N0 : 0 < Nr) by apply bpow_gt_0. nra.
Qed.

(* A rounding up of x >= 0: at least x, at most x (1 + 2 u) + eta, and at most a number of
   the format above x. *)
Lemma RU_bounds :
  forall x : R, 0 <= x -> x <= RU emin prec x <= plus_up x.
Proof.
intros x Hx. destruct u_small as [U0 _]. assert (e0 := eta_pos).
destruct (Directed2.ru_gap emin prec x) as [G0 G1].
split; [lra|]. unfold plus_up.
rewrite Rabs_pos_eq in G1 by exact Hx.
apply Rle_trans with (x + Rmax et (2 * uu * x)); [lra|].
apply Rmax_case_strong; intros _; nra.
Qed.

Lemma format_bpow_e : forall e : Z, (emin <= e)%Z -> format (bpow radix2 e).
Proof. intros e He. apply generic_format_bpow. unfold FLT_exp. lia. Qed.

(* The four constants of the listing, as numbers of the format: 4u, C, G and N. *)
Lemma k4_spec : fin k4 /\ b2r k4 = bpow radix2 (2 - prec) /\ nonneg_ext k4.
Proof.
assert (E : 4 * uu = bpow radix2 (2 - prec)).
{ unfold u. replace (2 - prec)%Z with (2 + - prec)%Z by ring. rewrite bpow_plus. reflexivity. }
assert (F : format (4 * uu)) by (rewrite E; apply format_bpow_e; lia).
assert (L : 4 * uu < bpow radix2 emax) by (rewrite E; apply bpow_lt; lia).
destruct u_small as [U0 _].
change k4 with (const_of (round radix2 fexp Zceil (4 * uu))).
destruct (const_of_RU prec emax (4 * uu) (4 * uu) ltac:(lra) (Rle_refl _) F L) as [K [V N]].
rewrite (round_generic radix2 fexp Zceil (4 * uu) F) in K, V, N |- *. rewrite <- E.
split; [exact K|split; [exact V|exact N]].
Qed.

Lemma Nc_spec : fin Nc /\ b2r Nc = Nr /\ nonneg_ext Nc.
Proof.
assert (F : format Nr) by (apply format_bpow_e; lia).
assert (L : Nr < bpow radix2 emax) by (apply bpow_lt; lia).
assert (P : 0 <= Nr) by apply bpow_ge_0.
unfold IeeeModel.up_ball_mul_pow2_1_0. rewrite (BallPow2.up_ball_mul_pow2_1_0_eq emin prec).
destruct (const_of_RU prec emax Nr Nr P (Rle_refl _) F L) as [K [V N]].
unfold RU in K, V, N. rewrite (round_generic radix2 fexp Zceil Nr F) in K, V, N.
split; [exact K|split; [exact V|exact N]].
Qed.

Lemma k1_spec : fin k1 /\ b2r k1 = RU emin prec Cx /\ nonneg_ext k1.
Proof.
destruct Cx_small as [C0 C1].
assert (F : format (bpow radix2 (-9))) by (apply format_bpow_e; lia).
assert (L : bpow radix2 (-9) < bpow radix2 emax) by (apply bpow_lt; lia).
change k1 with (const_of (round radix2 fexp Zceil Cx)).
apply (const_of_RU prec emax Cx (bpow radix2 (-9)) C0); [|exact F|exact L].
change (bpow radix2 (-9)) with (/ 512). exact C1.
Qed.

Lemma k2_spec : fin k2 /\ b2r k2 = RU emin prec Gx /\ nonneg_ext k2.
Proof.
destruct Gx_bounds as [[G0 G1] _].
assert (F : format (bpow radix2 1)) by (apply format_bpow_e; lia).
assert (L : bpow radix2 1 < bpow radix2 emax) by (apply bpow_lt; lia).
change k2 with (const_of (round radix2 fexp Zceil Gx)).
apply (const_of_RU prec emax Gx (bpow radix2 1)); [lra| |exact F|exact L].
change (bpow radix2 1) with 2. exact G1.
Qed.

(* The values of the constants, from below and from above. *)
Lemma consts_values :
  Cx <= RU emin prec Cx <= / 512 /\ RU emin prec Cx <= plus_up Cx /\
  Gx <= RU emin prec Gx <= 2 /\ RU emin prec Gx <= plus_up Gx.
Proof.
destruct Cx_small as [C0 C1]. destruct Gx_bounds as [[G0 G1] _].
destruct (RU_bounds Cx C0) as [Ca Cb]. destruct (RU_bounds Gx ltac:(lra)) as [Ga Gb].
split; [split; [exact Ca|]|split; [exact Cb|split; [split; [exact Ga|]|exact Gb]]].
- apply (RU_le prec emax); [|exact C1]. change (/ 512) with (bpow radix2 (-9)). apply format_bpow_e; lia.
- apply (RU_le prec emax); [|exact G1]. change 2 with (bpow radix2 1). apply format_bpow_e; lia.
Qed.

(** * The radius, in the real numbers *)

(* A rounding to nearest of x >= 0, from below and from above. *)
Lemma rnd_lower : forall x : R, 0 <= x -> (1 - uu) * x - et / 2 <= rnd x.
Proof.
intros x Hx. generalize (rnd_err_le prec emax x). rewrite (Rabs_pos_eq x Hx).
intros K. apply Rabs_le_inv in K. lra.
Qed.

Lemma rnd_upper : forall x : R, 0 <= x -> rnd x <= (1 + uu) * x + et / 2.
Proof.
intros x Hx. generalize (rnd_err_le prec emax x). rewrite (Rabs_pos_eq x Hx).
intros K. apply Rabs_le_inv in K. lra.
Qed.

Lemma rnd_nonneg : forall x : R, 0 <= x -> 0 <= rnd x.
Proof. intros x Hx. apply (rnd_pos prec emax). exact Hx. Qed.

(* The error of w is at most the bound e when e (1 - c) is at least (1 + u) c |w0| + eta + Q. *)
Lemma err_le_radius :
  forall w0 w1 v Q e : R,
  normalized_2 emin prec w0 w1 -> 0 <= Q ->
  Rabs (w0 + w1 - v) <= cq * Rabs v + et + Q ->
  cq * (1 + uu) * Rabs w0 + et + Q <= e * (1 - cq) ->
  Rabs (w0 + w1 - v) <= e.
Proof.
intros w0 w1 v Q e N Q0 B L.
destruct cq_small as [C0 C1]. destruct u_small as [U0 U1].
assert (Tl := normalized_2_tail_rel emin prec w0 w1 N).
assert (Tw : Rabs (w0 + w1) <= (1 + uu) * Rabs w0).
{ apply Rle_trans with (1 := Rabs_triang w0 w1). lra. }
assert (Tv : Rabs v <= Rabs (w0 + w1) + Rabs (w0 + w1 - v)).
{ replace v with ((w0 + w1) - (w0 + w1 - v)) at 1 by ring.
  apply Rle_trans with (1 := Rabs_triang _ _). rewrite Rabs_Ropp. lra. }
set (D := Rabs (w0 + w1 - v)) in *.
assert (K1 : cq * Rabs v <= cq * ((1 + uu) * Rabs w0 + D)).
{ apply Rmult_le_compat_l; lra. }
assert (K2 : D * (1 - cq) <= e * (1 - cq)) by nra.
apply (Rmult_le_reg_r (1 - cq)); [lra|exact K2].
Qed.

(* From below: e (1 - c) >= (1 + u) c W + eta + Q. *)
Lemma radius_lower :
  forall W Q q C G H : R,
  0 <= W -> 0 <= Q -> 0 <= q -> (1 - uu) * Q - et / 2 <= q -> Cx <= C -> Gx <= G <= 2 -> Hx <= H ->
  cq * (1 + uu) * W + et + Q <= rnd (rnd (W * C + q) * G + H) * (1 - cq).
Proof.
intros W Q q C G H W0 Q0 q0 ql0 HC [HG1 HG2] HH.
destruct cq_small as [c0 c1]. destruct u_small as [U0 U1]. assert (e0 := eta_pos).
destruct Gx_bounds as [[Gx1 Gx2] EG]. destruct Hx_bounds as [[Hx1 Hx2] EH].
assert (C0 : 0 <= C) by (generalize Cx_small; lra).
set (a := 1 - uu). set (D := 1 - cq).
assert (a0 : 127 / 128 <= a <= 1) by (unfold a; lra).
assert (D0 : 1023 / 1024 <= D <= 1) by (unfold D; lra).
fold a D in EG, EH.
(* G a^3 D >= 1, H a^4 D >= 4 eta *)
assert (KG : 1 <= G * (a ^ 3 * D)).
{ rewrite <- EG. apply Rmult_le_compat_r; [|exact HG1]. apply Rmult_le_pos; [apply pow_le|]; lra. }
assert (KH : 4 * et <= H * (a ^ 4 * D)).
{ rewrite <- EH. apply Rmult_le_compat_r; [|exact HH]. apply Rmult_le_pos; [apply pow_le|]; lra. }
assert (KC : (1 + uu) * cq <= C) by (rewrite <- Cx_eq; exact HC).
set (t := rnd (W * C + q)). set (e := rnd (t * G + H)).
assert (ql : a * Q - et / 2 <= q) by exact ql0.
assert (WC0 : 0 <= W * C) by (apply Rmult_le_pos; lra).
assert (t0 : 0 <= t) by (apply rnd_nonneg; lra).
assert (tl : a * (W * C + q) - et / 2 <= t) by (apply rnd_lower; lra).
assert (G0 : 0 <= G) by lra.
assert (tG0 : 0 <= t * G) by (apply Rmult_le_pos; lra).
assert (el : a * (t * G + H) - et / 2 <= e) by (apply rnd_lower; lra).
(* e D >= D a G t + D a H - D eta / 2 *)
assert (S1 : D * (a * (t * G + H) - et / 2) <= D * e) by (apply Rmult_le_compat_l; lra).
(* t G >= G (a (W C + q) - eta / 2) *)
assert (S2 : G * (a * (W * C + q) - et / 2) <= G * t) by (apply Rmult_le_compat_l; lra).
(* the terms, one by one *)
assert (A2 : 0 <= a ^ 2) by (apply pow_le; lra).
assert (A3 : a ^ 3 = a ^ 2 * a) by ring.
assert (KG2 : 1 <= G * (a ^ 2 * D)).
{ apply Rle_trans with (1 := KG). rewrite A3.
  replace (G * (a ^ 2 * a * D)) with (G * (a ^ 2 * D) * a) by ring.
  assert (Z : 0 <= G * (a ^ 2 * D)) by (apply Rmult_le_pos; [lra|apply Rmult_le_pos; lra]).
  assert (K := Rmult_le_compat_l (G * (a ^ 2 * D)) a 1 Z (proj2 a0)). lra. }
assert (P1 : (1 + uu) * cq * W <= D * a * (G * (a * (W * C)))).
{ replace (D * a * (G * (a * (W * C)))) with (G * (a ^ 2 * D) * (W * C)) by ring.
  assert (J : (1 + uu) * cq * W <= W * C).
  { replace ((1 + uu) * cq * W) with (W * ((1 + uu) * cq)) by ring.
    apply Rmult_le_compat_l; lra. }
  assert (K := Rmult_le_compat 1 (G * (a ^ 2 * D)) (W * C) (W * C) ltac:(lra) WC0 KG2 (Rle_refl _)).
  lra. }
assert (P2 : Q - G * (a ^ 2 * D) * (et / 2) <= D * a * (G * (a * q))).
{ replace (D * a * (G * (a * q))) with (G * (a ^ 2 * D) * q) by ring.
  assert (Z : 0 <= G * (a ^ 2 * D)) by lra.
  assert (K := Rmult_le_compat_l (G * (a ^ 2 * D)) _ _ Z ql).
  replace (G * (a ^ 2 * D) * (a * Q - et / 2))
    with (G * (a ^ 3 * D) * Q - G * (a ^ 2 * D) * (et / 2)) in K by ring.
  assert (K' := Rmult_le_compat_r Q 1 (G * (a ^ 3 * D)) Q0 KG). lra. }
assert (P3 : 4 * et <= D * a * H).
{ apply Rle_trans with (1 := KH).
  assert (H0 : 0 <= H) by lra.
  assert (DaH : 0 <= D * a * H) by (apply Rmult_le_pos; [apply Rmult_le_pos|]; lra).
  assert (K := pow_incr a 1 3 ltac:(lra)). rewrite pow1 in K.
  assert (K2 := Rmult_le_compat_l (D * a * H) _ _ DaH K).
  replace (H * (a ^ 4 * D)) with (D * a * H * a ^ 3) by ring. lra. }
assert (N1 : G * (a ^ 2 * D) * (et / 2) <= et).
{ assert (K : a ^ 2 * D <= 1).
  { assert (K1 : a ^ 2 <= 1) by (assert (K2 := pow_incr a 1 2 ltac:(lra)); rewrite pow1 in K2; exact K2).
    assert (K3 := Rmult_le_compat (a ^ 2) 1 D 1 A2 ltac:(lra) K1 (proj2 D0)). lra. }
  assert (K4 := Rmult_le_compat G 2 (a ^ 2 * D) 1 ltac:(lra) ltac:(apply Rmult_le_pos; lra) HG2 K).
  assert (K5 := Rmult_le_compat_r (et / 2) _ _ ltac:(lra) K4). lra. }
assert (Da : 0 <= D * a <= 1).
{ split; [apply Rmult_le_pos; lra|].
  assert (K := Rmult_le_compat D 1 a 1 ltac:(lra) ltac:(lra) (proj2 D0) (proj2 a0)). lra. }
assert (N2 : D * a * G * (et / 2) <= et).
{ assert (K := Rmult_le_compat (D * a) 1 G 2 (proj1 Da) G0 (proj2 Da) HG2).
  assert (K5 := Rmult_le_compat_r (et / 2) _ _ ltac:(lra) K). lra. }
assert (N3 : D * (et / 2) <= et / 2).
{ assert (K := Rmult_le_compat_r (et / 2) _ _ ltac:(lra) (proj2 D0)). lra. }
assert (S3 := Rmult_le_compat_l (D * a) _ _ (proj1 Da) S2).
lra.
Qed.

(* From above, for q at most (1 + u) Q + eta / 2 + X:
   e <= (1 + u)^2 G C W + (1 + u)^3 G Q + GAM G (H + (1 + u) G X). *)
Lemma radius_upper :
  forall W Q q X C G H : R,
  0 <= W -> 0 <= Q -> 0 <= q -> 0 <= X -> q <= (1 + uu) * Q + et / 2 + X ->
  0 <= C -> 0 <= G -> 0 <= H ->
  rnd (rnd (W * C + q) * G + H)
  <= (1 + uu) ^ 2 * G * C * W + (1 + uu) ^ 3 * G * Q + GAM G (H + (1 + uu) * G * X).
Proof.
intros W Q q X C G H W0 Q0 q0 X0 qu C0 G0 H0.
destruct u_small as [U0 U1]. assert (e0 := eta_pos).
set (t := rnd (W * C + q)).
assert (WC0 : 0 <= W * C) by (apply Rmult_le_pos; lra).
assert (t0 : 0 <= t) by (apply rnd_nonneg; lra).
assert (tu : t <= (1 + uu) * (W * C + q) + et / 2) by (apply rnd_upper; lra).
assert (tG0 : 0 <= t * G) by (apply Rmult_le_pos; lra).
assert (eu := rnd_upper (t * G + H) ltac:(lra)).
apply Rle_trans with (1 := eu). unfold GAM.
assert (K : t * G <= ((1 + uu) * (W * C + q) + et / 2) * G) by (apply Rmult_le_compat_r; lra).
assert (K2 : q * G <= ((1 + uu) * Q + et / 2 + X) * G) by (apply Rmult_le_compat_r; lra).
assert (P : 0 <= 1 + uu) by lra.
assert (K3 : (1 + uu) * (t * G) <= (1 + uu) * (((1 + uu) * (W * C + q) + et / 2) * G))
  by (apply Rmult_le_compat_l; lra).
assert (K4 : (1 + uu) * (1 + uu) * (q * G) <= (1 + uu) * (1 + uu) * (((1 + uu) * Q + et / 2 + X) * G))
  by (apply Rmult_le_compat_l; nra).
replace ((1 + uu) ^ 2) with ((1 + uu) * (1 + uu)) by ring.
replace ((1 + uu) ^ 3) with ((1 + uu) * (1 + uu) * (1 + uu)) by ring.
nra.
Qed.

(* The distance of the moved bound, 2 e + max(eta, 2 u (u W + e)), as the claim states it, with
   W = |w0| <= ((1 + c) |v| + eta + Q) / (1 - u) and Q <= 2 (1 + u) u^2 |v|. *)
Lemma outward_dist :
  forall W Q V e G C H : R,
  0 <= W -> 0 <= Q -> 0 <= V -> 0 <= e -> 0 <= G -> 0 <= C -> 0 <= H ->
  e <= (1 + uu) ^ 2 * G * C * W + (1 + uu) ^ 3 * G * Q + GAM G H ->
  W * (1 - uu) <= (1 + cq) * V + et + Q ->
  Q <= 2 * (1 + uu) * uu ^ 2 * V ->
  2 * e + Rmax et (2 * uu * (uu * W + e)) <= REL G C * V + ABS G C H.
Proof.
intros W Q V e G C H W0 Q0 V0 e0 G0 C0 H0 Be BW BQ.
destruct u_small as [U0 U1]. destruct cq_small as [c0 c1]. assert (et0 := eta_pos).
assert (Mx : Rmax et (2 * uu * (uu * W + e)) <= et + 2 * uu ^ 2 * W + 2 * uu * e).
{ apply Rmax_case_strong; intros _; [nra|]. replace (uu ^ 2) with (uu * uu) by ring. nra. }
set (a := 1 - uu).
assert (a0 : 0 < a) by (unfold a; lra).
assert (Wb : W <= ((1 + cq) * V + et + Q) / a).
{ apply (Rmult_le_reg_r a); [exact a0|]. unfold Rdiv. rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra.
  exact BW. }
set (A := A1 G C).
assert (A0 : 0 <= A).
{ unfold A, A1. apply Rplus_le_le_0_compat; [|apply Rmult_le_pos; [lra|apply pow_le; lra]].
  apply Rmult_le_pos; [apply Rmult_le_pos; [apply Rmult_le_pos; [lra|apply pow_le; lra]|]|]; lra. }
(* 2 e + max(...) <= A W + 2 (1 + u)^4 G Q + 2 (1 + u) GAM + eta *)
assert (S1 : 2 * e + Rmax et (2 * uu * (uu * W + e))
             <= A * W + 2 * (1 + uu) ^ 4 * G * Q + 2 * (1 + uu) * GAM G H + et).
{ assert (K : 2 * (1 + uu) * e
              <= 2 * (1 + uu) * ((1 + uu) ^ 2 * G * C * W + (1 + uu) ^ 3 * G * Q + GAM G H))
    by (apply Rmult_le_compat_l; lra).
  unfold A, A1. replace (2 * (1 + uu) ^ 3 * G * C * W)
    with (2 * (1 + uu) * ((1 + uu) ^ 2 * G * C * W)) by ring.
  replace (2 * (1 + uu) ^ 4 * G * Q) with (2 * (1 + uu) * ((1 + uu) ^ 3 * G * Q)) by ring.
  nra. }
(* A W <= A ((1 + c) V + eta + Q) / a *)
assert (S2 : A * W <= A * (((1 + cq) * V + et + Q) / a)) by (apply Rmult_le_compat_l; lra).
(* Q <= 2 (1 + u) u^2 V *)
set (K4 := A / a + 2 * (1 + uu) ^ 4 * G).
assert (K40 : 0 <= K4).
{ unfold K4. apply Rplus_le_le_0_compat.
  - unfold Rdiv. apply Rmult_le_pos; [exact A0|apply Rlt_le; apply Rinv_0_lt_compat; lra].
  - apply Rmult_le_pos; [apply Rmult_le_pos; [lra|apply pow_le; lra]|lra]. }
assert (S3 : K4 * Q <= K4 * (2 * (1 + uu) * uu ^ 2 * V)) by (apply Rmult_le_compat_l; lra).
unfold REL, ABS. fold A.
replace (A * (((1 + cq) * V + et + Q) / a))
  with (A * (1 + cq) / a * V + A * et / a + A / a * Q) in S2 by (field; apply Rgt_not_eq; lra).
unfold K4 in S3. unfold a in *.
replace ((A / (1 - uu) + 2 * (1 + uu) ^ 4 * G) * 2 * (1 + uu) * uu ^ 2 * V)
  with ((A / (1 - uu) + 2 * (1 + uu) ^ 4 * G) * (2 * (1 + uu) * uu ^ 2 * V)) by ring.
lra.
Qed.

(* The constants of the claim do not decrease with G, C and H. *)
Lemma REL_ABS_mono :
  forall G C H G' C' H' : R,
  0 <= G <= G' -> 0 <= C <= C' -> 0 <= H <= H' ->
  REL G C <= REL G' C' /\ ABS G C H <= ABS G' C' H'.
Proof.
intros G C H G' C' H' [G0 G1] [C0 C1] [H0 H1].
destruct u_small as [U0 U1]. destruct cq_small as [c0 c1]. assert (e0 := eta_pos).
assert (P3 : 0 <= (1 + uu) ^ 3) by (apply pow_le; lra).
assert (P4 : 0 <= (1 + uu) ^ 4) by (apply pow_le; lra).
assert (P2 : 0 <= (1 + uu) ^ 2) by (apply pow_le; lra).
assert (U2 : 0 <= uu ^ 2) by (apply pow_le; lra).
assert (I : 0 < / (1 - uu)) by (apply Rinv_0_lt_compat; lra).
assert (GC : G * C <= G' * C') by (apply Rmult_le_compat; lra).
assert (A : A1 G C <= A1 G' C').
{ unfold A1. replace (2 * (1 + uu) ^ 3 * G * C) with (2 * (1 + uu) ^ 3 * (G * C)) by ring.
  replace (2 * (1 + uu) ^ 3 * G' * C') with (2 * (1 + uu) ^ 3 * (G' * C')) by ring.
  assert (K : 2 * (1 + uu) ^ 3 * (G * C) <= 2 * (1 + uu) ^ 3 * (G' * C'))
    by (apply Rmult_le_compat_l; lra). lra. }
assert (A0 : 0 <= A1 G C).
{ unfold A1. replace (2 * (1 + uu) ^ 3 * G * C) with (2 * (1 + uu) ^ 3 * (G * C)) by ring.
  assert (K : 0 <= G * C) by (apply Rmult_le_pos; lra). nra. }
split.
- unfold REL, Rdiv.
  assert (K1 : A1 G C * (1 + cq) * / (1 - uu) <= A1 G' C' * (1 + cq) * / (1 - uu))
    by (apply Rmult_le_compat_r; [lra|]; apply Rmult_le_compat_r; lra).
  assert (K2 : A1 G C * / (1 - uu) <= A1 G' C' * / (1 - uu)) by (apply Rmult_le_compat_r; lra).
  assert (K3 : 2 * (1 + uu) ^ 4 * G <= 2 * (1 + uu) ^ 4 * G') by (apply Rmult_le_compat_l; lra).
  assert (K5 : 0 <= 2 * (1 + uu) * uu ^ 2) by (apply Rmult_le_pos; lra).
  assert (K6 : 0 <= A1 G C * / (1 - uu) + 2 * (1 + uu) ^ 4 * G).
  { apply Rplus_le_le_0_compat; [apply Rmult_le_pos; lra|apply Rmult_le_pos; lra]. }
  replace ((A1 G C * / (1 - uu) + 2 * (1 + uu) ^ 4 * G) * 2 * (1 + uu) * uu ^ 2)
    with ((A1 G C * / (1 - uu) + 2 * (1 + uu) ^ 4 * G) * (2 * (1 + uu) * uu ^ 2)) by ring.
  replace ((A1 G' C' * / (1 - uu) + 2 * (1 + uu) ^ 4 * G') * 2 * (1 + uu) * uu ^ 2)
    with ((A1 G' C' * / (1 - uu) + 2 * (1 + uu) ^ 4 * G') * (2 * (1 + uu) * uu ^ 2)) by ring.
  assert (K7 : (A1 G C * / (1 - uu) + 2 * (1 + uu) ^ 4 * G) * (2 * (1 + uu) * uu ^ 2)
               <= (A1 G' C' * / (1 - uu) + 2 * (1 + uu) ^ 4 * G') * (2 * (1 + uu) * uu ^ 2))
    by (apply Rmult_le_compat_r; lra).
  lra.
- unfold ABS, GAM, Rdiv.
  assert (K1 : A1 G C * et * / (1 - uu) <= A1 G' C' * et * / (1 - uu))
    by (apply Rmult_le_compat_r; [lra|]; apply Rmult_le_compat_r; lra).
  assert (K2 : (1 + uu) ^ 2 * G * et <= (1 + uu) ^ 2 * G' * et)
    by (apply Rmult_le_compat_r; [lra|]; apply Rmult_le_compat_l; lra).
  assert (K3 : (1 + uu) * G * et <= (1 + uu) * G' * et)
    by (apply Rmult_le_compat_r; [lra|]; apply Rmult_le_compat_l; lra).
  assert (K4 : (1 + uu) * H <= (1 + uu) * H') by (apply Rmult_le_compat_l; lra).
  assert (K5 : 0 <= 2 * (1 + uu)) by lra.
  set (g := (1 + uu) ^ 2 * G * et * / 2 + (1 + uu) * G * et * / 2 + (1 + uu) * H + et * / 2).
  set (g' := (1 + uu) ^ 2 * G' * et * / 2 + (1 + uu) * G' * et * / 2 + (1 + uu) * H' + et * / 2).
  assert (K6 : g <= g') by (unfold g, g'; lra).
  assert (K7 : 2 * (1 + uu) * g <= 2 * (1 + uu) * g') by (apply Rmult_le_compat_l; lra).
  lra.
Qed.

Lemma A1_nonneg : forall G C : R, 0 <= G -> 0 <= C -> 0 <= A1 G C.
Proof.
intros G C G0 C0. destruct u_small as [U0 U1]. unfold A1.
assert (P3 : 0 <= (1 + uu) ^ 3) by (apply pow_le; lra).
assert (U2 : 0 <= uu ^ 2) by (apply pow_le; lra).
assert (K : 0 <= 2 * (1 + uu) ^ 3 * G * C)
  by (apply Rmult_le_pos; [apply Rmult_le_pos; [apply Rmult_le_pos|]|]; lra).
lra.
Qed.

Lemma plus_up_nonneg : forall x : R, 0 <= x -> 0 <= plus_up x.
Proof.
intros x Hx. destruct u_small as [U0 _]. assert (e0 := eta_pos). unfold plus_up.
assert (K : 0 <= x * (1 + 2 * uu)) by (apply Rmult_le_pos; lra). lra.
Qed.

Lemma RELp_ABSp_nonneg : 0 <= RELp /\ 0 <= ABSp.
Proof.
destruct u_small as [U0 U1]. destruct cq_small as [c0 c1]. assert (e0 := eta_pos).
destruct Cx_small as [C0 _]. destruct Gx_bounds as [[G0 _] _]. destruct Hx_bounds as [[H0 _] _].
assert (Gp := plus_up_nonneg Gx ltac:(lra)). assert (Cp := plus_up_nonneg Cx C0).
assert (Hp : 0 <= HN (plus_up Gx)).
{ destruct Nr_small as [Nr0 _]. unfold HN.
  assert (K := plus_up_nonneg Nr ltac:(lra)).
  assert (K' : 0 <= (1 + uu) * plus_up Gx * Nr) by (apply Rmult_le_pos; [apply Rmult_le_pos|]; lra).
  lra. }
assert (A := A1_nonneg _ _ Gp Cp).
assert (I : 0 < / (1 - uu)) by (apply Rinv_0_lt_compat; lra).
assert (P2 : 0 <= (1 + uu) ^ 2) by (apply pow_le; lra).
assert (P4 : 0 <= (1 + uu) ^ 4) by (apply pow_le; lra).
assert (U2 : 0 <= uu ^ 2) by (apply pow_le; lra).
unfold RELp, ABSp, REL, ABS, GAM, Rdiv. split.
- apply Rplus_le_le_0_compat.
  + apply Rmult_le_pos; [apply Rmult_le_pos; lra|lra].
  + apply Rmult_le_pos; [|lra]. apply Rmult_le_pos; [|lra]. apply Rmult_le_pos; [|lra].
    apply Rplus_le_le_0_compat; [apply Rmult_le_pos; lra|].
    apply Rmult_le_pos; [lra|exact Gp].
- assert (K1 : 0 <= A1 (plus_up Gx) (plus_up Cx) * et * / (1 - uu))
    by (apply Rmult_le_pos; [apply Rmult_le_pos|]; lra).
  assert (K2 : 0 <= (1 + uu) ^ 2 * plus_up Gx * et * / 2)
    by (apply Rmult_le_pos; [apply Rmult_le_pos; [apply Rmult_le_pos|]|]; lra).
  assert (K3 : 0 <= (1 + uu) * plus_up Gx * et * / 2)
    by (apply Rmult_le_pos; [apply Rmult_le_pos; [apply Rmult_le_pos|]|]; lra).
  assert (K4 : 0 <= (1 + uu) * HN (plus_up Gx)) by (apply Rmult_le_pos; lra).
  set (g := (1 + uu) ^ 2 * plus_up Gx * et * / 2 + (1 + uu) * plus_up Gx * et * / 2
            + (1 + uu) * HN (plus_up Gx) + et * / 2).
  assert (K5 : 0 <= 2 * (1 + uu) * g) by (apply Rmult_le_pos; unfold g; lra).
  lra.
Qed.

(** * The radius, in the IEEE model *)

Lemma lt_abs_pinf : forall x : float, flt (fabs x) pinf = is_finite prec emax x.
Proof.
intros x. rewrite (lt_pinf_xval prec emax).
destruct (finite_dec prec emax x) as [F|F].
- assert (Fa : fin (fabs x)) by now rewrite (abs_finite prec emax nan_abs).
  rewrite (xval_fin prec emax _ Fa), F. reflexivity.
- rewrite F. assert (Fa : is_finite prec emax (fabs x) = false) by now rewrite (abs_finite prec emax nan_abs).
  destruct (nonneg_ext_cases prec emax (fabs x) (abs_nonneg prec emax nan_abs x)) as [N|[I|[[sg K]|[m [e [B K]]]]]].
  + unfold xval. rewrite Fa, N. reflexivity.
  + rewrite I. reflexivity.
  + rewrite K in Fa. discriminate Fa.
  + rewrite K in Fa. discriminate Fa.
Qed.

(* The term of the radius in eta / m, with no subnormal number: q = RN(N / b) K with
   b = min(m, K), K = 2^j and N = eta / (2u), for a number m >= eta. N / b is between N / K and
   N / eta = 2^(prec - 1), so it is normal and finite, and its product by K is exact; q is
   RN(N / m) K, within (1 - u) and (1 + u) of N K / m up to eta / 2, for m < K, and N for
   m >= K, where N K / m <= N. *)
Definition oqg (kc m : float) : float := prod (fdiv Nc (if flt m kc then m else kc)) kc.

Lemma oqg_spec :
  forall (j : Z) (kc m : float), (emin <= j)%Z -> (j <= 2 - prec)%Z ->
  fin kc -> b2r kc = bpow radix2 j -> fin m -> et <= b2r m ->
  fin (oqg kc m) /\ nonneg_ext (oqg kc m) /\ 0 <= b2r (oqg kc m) <= 2 /\
  (1 - uu) * (Nr * bpow radix2 j / b2r m) - et / 2 <= b2r (oqg kc m) /\
  b2r (oqg kc m) <= (1 + uu) * (Nr * bpow radix2 j / b2r m) + et / 2 + Nr.
Proof.
intros j kc m Ej1 Ej2 Fk Vk Fm Em.
destruct Nc_spec as [FN [VN _]]. destruct u_small as [U0 U1]. assert (e0 := eta_pos).
destruct Nr_small as [N0 N1].
assert (K0 : 0 < bpow radix2 j) by apply bpow_gt_0.
assert (E4 : 4 * uu = bpow radix2 (2 - prec)).
{ unfold u. replace (2 - prec)%Z with (2 + - prec)%Z by ring. rewrite bpow_plus. reflexivity. }
assert (K4 : bpow radix2 j <= 4 * uu) by (rewrite E4; apply bpow_le; exact Ej2).
assert (Ke : et <= bpow radix2 j) by (unfold eta; apply bpow_le; exact Ej1).
(* the divisor, min(m, K) *)
assert (Bf : fin (if flt m kc then m else kc) /\
             et <= b2r (if flt m kc then m else kc) <= bpow radix2 j /\
             b2r (if flt m kc then m else kc) <= b2r m /\
             (b2r (if flt m kc then m else kc) = b2r m \/
              b2r (if flt m kc then m else kc) = bpow radix2 j /\ bpow radix2 j <= b2r m)).
{ rewrite (lt_finite prec emax m kc Fm Fk), Vk.
  destruct (Rlt_bool_spec (b2r m) (bpow radix2 j)) as [L|L]; cbv iota.
  - split; [exact Fm|]. split; [lra|]. split; [lra|]. left; reflexivity.
  - rewrite Vk. split; [exact Fk|]. split; [lra|]. split; [lra|]. right; lra. }
set (b := if flt m kc then m else kc) in *.
destruct Bf as [Fb [[Eb BK] [Bm Bc]]].
assert (Zb : b2r b <> 0) by lra.
destruct (div_spec prec emax nan_div Nc b FN Fb Zb) as [S1 S2].
rewrite VN in S1, S2.
set (x := Nr / b2r b) in *.
(* N / K and N / eta, numbers of the format *)
assert (ENK : Nr / bpow radix2 j = bpow radix2 (emin + prec - 1 - j)).
{ unfold Rdiv. rewrite <- bpow_opp, <- bpow_plus. f_equal; ring. }
assert (ENE : Nr / et = bpow radix2 (prec - 1)).
{ unfold eta, Rdiv. rewrite <- bpow_opp, <- bpow_plus. f_equal; ring. }
assert (FNK : format (Nr / bpow radix2 j)) by (rewrite ENK; apply format_bpow_e; lia).
assert (xl : Nr / bpow radix2 j <= x).
{ unfold x, Rdiv. apply Rmult_le_compat_l; [lra|]. apply Rinv_le_contravar; lra. }
assert (xu : x <= Nr / et).
{ unfold x, Rdiv. apply Rmult_le_compat_l; [lra|]. apply Rinv_le_contravar; lra. }
assert (x0 : 0 <= x).
{ unfold x, Rdiv. apply Rmult_le_pos; [lra|]. apply Rlt_le, Rinv_0_lt_compat. lra. }
assert (rl := round_le radix2 fexp (Znearest tie_even) _ _ xl).
rewrite (round_generic radix2 fexp (Znearest tie_even) _ FNK) in rl.
assert (ru : rnd x <= bpow radix2 (prec - 1)).
{ apply (rnd_le_format prec emax); [apply format_bpow_e; lia|]. rewrite <- ENE. exact xu. }
assert (r0 : 0 <= rnd x) by (apply rnd_nonneg; exact x0).
assert (Ir : IeeeBridge.inrange emax (rnd x)).
{ unfold IeeeBridge.inrange. rewrite Rabs_pos_eq by exact r0.
  apply Rle_lt_trans with (1 := ru). apply bpow_lt. lia. }
assert (Fr : fin (fdiv Nc b)) by (apply S1; exact Ir).
assert (Vr : b2r (fdiv Nc b) = rnd x) by exact (S2 Fr).
(* the product by K is exact *)
assert (Fx : format (rnd x * bpow radix2 j)).
{ apply mult_bpow_exact_FLT; [apply generic_format_round; auto with typeclass_instances|].
  assert (Mg : (emin + prec - j <= mag radix2 (rnd x))%Z).
  { apply mag_ge_bpow. rewrite Rabs_pos_eq by exact r0.
    replace (emin + prec - j - 1)%Z with (emin + prec - 1 - j)%Z by ring. rewrite <- ENK. exact rl. }
  lia. }
assert (q2 : rnd x * bpow radix2 j <= 2).
{ apply Rle_trans with (bpow radix2 (prec - 1) * bpow radix2 (2 - prec)).
  - apply Rmult_le_compat; [lra|lra|exact ru|rewrite <- E4; exact K4].
  - rewrite <- bpow_plus. replace (prec - 1 + (2 - prec))%Z with 1%Z by ring.
    change (bpow radix2 1) with 2. lra. }
assert (q0 : 0 <= rnd x * bpow radix2 j) by (apply Rmult_le_pos; lra).
assert (Ip : IeeeBridge.inrange emax (rnd (b2r (fdiv Nc b) * b2r kc + b2r pzero))).
{ rewrite Vr, Vk. change (b2r pzero) with 0. rewrite Rplus_0_r.
  rewrite (round_generic radix2 fexp (Znearest tie_even) _ Fx).
  unfold IeeeBridge.inrange. rewrite Rabs_pos_eq by exact q0.
  apply Rle_lt_trans with (1 := q2). change 2 with (bpow radix2 1). apply bpow_lt. lia. }
assert (Fz : fin pzero) by reflexivity.
destruct (fma_fin prec emax nan_fma _ _ _ Fr Fk Fz Ip) as [Fp Vp].
rewrite Vr, Vk in Vp. change (b2r pzero) with 0 in Vp. rewrite Rplus_0_r in Vp.
rewrite (round_generic radix2 fexp (Znearest tie_even) _ Fx) in Vp.
assert (Eo : oqg kc m = fma (fdiv Nc b) kc pzero) by reflexivity.
rewrite Eo. split; [exact Fp|].
split; [apply (nonneg_ext_finite prec emax); [exact Fp|rewrite Vp; exact q0]|].
rewrite Vp. split; [split; [exact q0|exact q2]|].
assert (L1 := rnd_lower x x0).
assert (L2 : ((1 - uu) * x - et / 2) * bpow radix2 j <= rnd x * bpow radix2 j)
  by (apply Rmult_le_compat_r; lra).
assert (Qx : Nr * bpow radix2 j / b2r m <= x * bpow radix2 j).
{ unfold x, Rdiv. replace (Nr * / b2r b * bpow radix2 j) with (Nr * bpow radix2 j * / b2r b) by ring.
  apply Rmult_le_compat_l; [apply Rmult_le_pos; lra|]. apply Rinv_le_contravar; lra. }
assert (L3 : (1 - uu) * (Nr * bpow radix2 j / b2r m) <= (1 - uu) * (x * bpow radix2 j))
  by (apply Rmult_le_compat_l; lra).
assert (L4 : et / 2 * bpow radix2 j <= et / 2).
{ rewrite <- (Rmult_1_r (et / 2)) at 2. apply Rmult_le_compat_l; lra. }
assert (Q0 : 0 <= Nr * bpow radix2 j / b2r m).
{ unfold Rdiv. apply Rmult_le_pos; [apply Rmult_le_pos; lra|]. apply Rlt_le, Rinv_0_lt_compat. lra. }
split; [lra|].
destruct Bc as [Bc|[Bc _]].
- assert (U2 := rnd_upper x x0).
  assert (U3 : rnd x * bpow radix2 j <= ((1 + uu) * x + et / 2) * bpow radix2 j)
    by (apply Rmult_le_compat_r; lra).
  assert (Ex : x * bpow radix2 j = Nr * bpow radix2 j / b2r m) by (unfold x; rewrite Bc; unfold Rdiv; ring).
  assert (K5 : (1 + uu) * (x * bpow radix2 j) = (1 + uu) * (Nr * bpow radix2 j / b2r m)) by (rewrite Ex; reflexivity).
  assert (K6 : 0 <= (1 + uu) * (Nr * bpow radix2 j / b2r m)) by (apply Rmult_le_pos; lra).
  lra.
- assert (Ex : x = Nr / bpow radix2 j) by (unfold x; rewrite Bc; reflexivity).
  rewrite Ex, (round_generic radix2 fexp (Znearest tie_even) _ FNK).
  replace (Nr / bpow radix2 j * bpow radix2 j) with Nr by (field; lra).
  assert (K6 : 0 <= (1 + uu) * (Nr * bpow radix2 j / b2r m)) by (apply Rmult_le_pos; lra).
  lra.
Qed.

(* The q of the listing, from the divisor: oqg with K = 4u, so that N K / |d0| = 2 eta / |d0|. *)
Definition oq (d0 : float) : float := oqg k4 (fabs d0).

Lemma oq_spec :
  forall d0 : float, fin d0 -> b2r d0 <> 0 ->
  fin (oq d0) /\ nonneg_ext (oq d0) /\ 0 <= b2r (oq d0) <= 2 /\
  (1 - uu) * (2 * et / Rabs (b2r d0)) - et / 2 <= b2r (oq d0) /\
  b2r (oq d0) <= (1 + uu) * (2 * et / Rabs (b2r d0)) + et / 2 + Nr.
Proof.
intros d0 F Z. destruct k4_spec as [F4 [V4 _]].
assert (Fa : fin (fabs d0)) by now rewrite (abs_finite prec emax nan_abs).
assert (Va : b2r (fabs d0) = Rabs (b2r d0)) by apply (abs_val prec emax nan_abs).
assert (Ed := eta_le_abs prec emax (b2r d0) (b2r_format prec emax d0) Z).
assert (E : Nr * bpow radix2 (2 - prec) = 2 * et).
{ unfold eta. rewrite <- bpow_plus. replace (emin + prec - 1 + (2 - prec))%Z with (emin + 1)%Z by ring.
  rewrite bpow_plus. change (bpow radix2 1) with 2. ring. }
destruct (oqg_spec (2 - prec) k4 (fabs d0) ltac:(lia) ltac:(lia) F4 V4 Fa ltac:(rewrite Va; exact Ed))
  as [Fo [No [Bo [Lo Uo]]]].
rewrite Va, E in Lo, Uo.
unfold oq. split; [exact Fo|split; [exact No|split; [exact Bo|split; [exact Lo|exact Uo]]]].
Qed.

(* The radius of the listing: e = RN(RN(|w0| C + q) G + N). *)
Definition wrad (w0 d0 : float) : float := fma (fma (fabs w0) k1 (oq d0)) k2 Nc.

Lemma wrad_spec :
  forall w0 d0 : float, fin d0 -> b2r d0 <> 0 ->
  nonneg_ext (wrad w0 d0) /\
  (fin (wrad w0 d0) -> fin w0 /\
   b2r (wrad w0 d0) = rnd (rnd (Rabs (b2r w0) * RU emin prec Cx + b2r (oq d0))
                           * RU emin prec Gx + Nr)).
Proof.
intros w0 d0 F Z. destruct (oq_spec d0 F Z) as [Fo [No _]].
destruct k1_spec as [F1 [V1 N1]]. destruct k2_spec as [F2 [V2 N2]]. destruct Nc_spec as [F3 [V3 N3]].
destruct (fma_nonneg prec emax nan_fma _ _ _ (abs_nonneg prec emax nan_abs w0) N1 No) as [Nt Et].
destruct (fma_nonneg prec emax nan_fma _ _ _ Nt N2 N3) as [Ne Ee].
unfold wrad. split; [exact Ne|]. intros Fe.
destruct (Ee Fe) as [Ft [_ [_ E1]]]. destruct (Et Ft) as [Fa [_ [_ E2]]].
split; [now rewrite (abs_finite prec emax nan_abs) in Fa|].
rewrite E1, E2, (abs_val prec emax nan_abs), V1, V2, V3. reflexivity.
Qed.

Lemma M_facts : 32 <= M /\ bpow radix2 emax = 8 * M /\ H2 = 4 * M /\ bpow radix2 (emax - 4) = M / 2.
Proof.
split; [change 32 with (bpow radix2 5); apply bpow_le; lia|].
split; [replace emax with (emax - 3 + 3)%Z at 1 by ring; rewrite bpow_plus; change (bpow radix2 3) with 8; ring|].
split; [replace (emax - 1)%Z with (emax - 3 + 2)%Z by ring; rewrite bpow_plus; change (bpow radix2 2) with 4; ring|].
replace (emax - 3)%Z with (emax - 4 + 1)%Z by ring. rewrite bpow_plus. change (bpow radix2 1) with 2. field.
Qed.

(* Below 8 M = 2^emax in |w0|, the radius is finite and at most |w0| / 128 + 5. *)
Lemma wrad_small :
  forall w0 d0 : float, fin w0 -> fin d0 -> b2r d0 <> 0 -> Rabs (b2r w0) <= 8 * M ->
  fin (wrad w0 d0) /\ 0 <= b2r (wrad w0 d0) <= Rabs (b2r w0) / 128 + 5.
Proof.
intros w0 d0 Fw Fd Zd Bw.
destruct (oq_spec d0 Fd Zd) as [Fo [_ [[O0 O2] _]]].
destruct k1_spec as [F1 [V1 _]]. destruct k2_spec as [F2 [V2 _]]. destruct Nc_spec as [F3 [V3 _]].
destruct consts_values as [[C1 C2] [_ [[G1 G2] _]]].
destruct Cx_small as [Cx0 _]. destruct Gx_bounds as [[Gx0 _] _]. destruct Nr_small as [Nr0 Nr1].
destruct u_small as [U0 U1]. assert (e0 := eta_pos). assert (e1 := eta_small).
destruct M_facts as [M32 [Top _]].
set (W := Rabs (b2r w0)) in *. assert (W0 : 0 <= W) by apply Rabs_pos.
set (C := RU emin prec Cx) in *. set (G := RU emin prec Gx) in *.
set (o := b2r (oq d0)) in *.
assert (Fa : fin (fabs w0)) by now rewrite (abs_finite prec emax nan_abs).
assert (Va : b2r (fabs w0) = W) by apply (abs_val prec emax nan_abs).
assert (Ct : W * C <= W / 512).
{ unfold Rdiv. apply Rmult_le_compat_l; [exact W0|]. lra. }
assert (Ct0 : 0 <= W * C) by (apply Rmult_le_pos; lra).
assert (Tu := rnd_upper (W * C + o) ltac:(lra)).
assert (T0 := rnd_nonneg (W * C + o) ltac:(lra)).
assert (Tb : rnd (W * C + o) <= (1 + uu) * (W / 512 + 2) + et / 2).
{ apply Rle_trans with (1 := Tu).
  assert (K : (1 + uu) * (W * C + o) <= (1 + uu) * (W / 512 + 2)) by (apply Rmult_le_compat_l; lra).
  lra. }
assert (Tb' : (1 + uu) * (W / 512 + 2) <= 129 / 128 * (W / 512 + 2)).
{ apply Rmult_le_compat_r; [unfold Rdiv in *; lra|lra]. }
assert (It : IeeeBridge.inrange emax (rnd (b2r (fabs w0) * b2r k1 + b2r (oq d0)))).
{ unfold IeeeBridge.inrange. rewrite Va, V1. fold C o. rewrite Rabs_pos_eq by exact T0. rewrite Top.
  unfold Rdiv in *. lra. }
destruct (fma_fin prec emax nan_fma _ _ _ Fa F1 Fo It) as [Ft Et].
rewrite Va, V1 in Et. fold C o in Et.
set (t := fma (fabs w0) k1 (oq d0)) in *.
assert (tG : b2r t * G <= ((1 + uu) * (W / 512 + 2) + et / 2) * 2).
{ rewrite Et. apply Rmult_le_compat; lra. }
assert (tG0 : 0 <= b2r t * G) by (rewrite Et; apply Rmult_le_pos; lra).
assert (Eu := rnd_upper (b2r t * G + Nr) ltac:(lra)).
assert (E0 := rnd_nonneg (b2r t * G + Nr) ltac:(lra)).
assert (Eb : (1 + uu) * (b2r t * G + Nr) <= 129 / 128 * (((1 + uu) * (W / 512 + 2) + et / 2) * 2 + / 64)).
{ apply Rmult_le_compat; lra. }
assert (Ie : IeeeBridge.inrange emax (rnd (b2r t * b2r k2 + b2r Nc))).
{ unfold IeeeBridge.inrange. rewrite V2, V3. fold G. rewrite Rabs_pos_eq by exact E0. rewrite Top.
  unfold Rdiv in *. lra. }
destruct (fma_fin prec emax nan_fma _ _ _ Ft F2 F3 Ie) as [Fe Ee].
unfold wrad. fold t. split; [exact Fe|]. rewrite Ee, V2, V3. fold G.
split; [exact E0|]. unfold Rdiv in *. lra.
Qed.

(* |RU(x)| <= B when |x| <= B and B is a number of the format. *)
Lemma RU_abs_le :
  forall x B : R, format B -> Rabs x <= B -> Rabs (RU emin prec x) <= B.
Proof.
intros x B FB Hx. apply Rabs_le_inv in Hx. apply Rabs_le. split.
- apply Rle_trans with x; [lra|]. unfold RU.
  destruct (round_UP_pt radix2 fexp x) as [_ [L _]]. exact L.
- apply (RU_le prec emax); [exact FB|lra].
Qed.

(* The quotient of two finite bounds: what div_2_2 and the radius are. *)
Lemma bound_core :
  forall n0 n1 d0 d1 : float, fin n0 -> fin n1 -> fin d0 -> fin d1 ->
  normalized_2 emin prec (b2r n0) (b2r n1) -> normalized_2 emin prec (b2r d0) (b2r d1) ->
  b2r d0 <> 0 ->
  forall w0 w1 : float, div_2_2 n0 n1 d0 d1 = (w0, w1) ->
  (fin (wrad w0 d0) ->
   fin w0 /\ fin w1 /\ normalized_2 emin prec (b2r w0) (b2r w1) /\ 0 <= b2r (wrad w0 d0) /\
   Rabs (b2r w0 + b2r w1 - (b2r n0 + b2r n1) / (b2r d0 + b2r d1)) <= b2r (wrad w0 d0) /\
   (T <= Rabs (b2r n0 + b2r n1) ->
    2 * b2r (wrad w0 d0) + Rmax et (2 * uu * (uu * Rabs (b2r w0) + b2r (wrad w0 d0)))
    <= RELp * Rabs ((b2r n0 + b2r n1) / (b2r d0 + b2r d1)) + ABSp)) /\
  (Rabs (b2r n0 + b2r n1) <= H2 -> Rabs ((b2r n0 + b2r n1) / (b2r d0 + b2r d1)) <= H2 ->
   fin w0 /\ fin w1 /\ fin (wrad w0 d0) /\ Rabs (b2r w0) <= 17 / 4 * M /\
   Rabs (b2r w1) + b2r (wrad w0 d0) <= M / 2).
Proof.
intros n0 n1 d0 d1 Fn0 Fn1 Fd0 Fd1 Nn Nd Zd w0 w1 Ew.
generalize (div_2_2_core prec emax nan_plus nan_minus nan_opp nan_fma nan_div prec_ge_7 n0 n1 d0 d1).
rewrite Ew. intros [_ K]. destruct (K Fn0 Fn1 Fd0 Fd1 Zd Nn Nd) as [Corr [Thr _]]. clear K.
destruct u_small as [U0 U1]. destruct cq_small as [c0 c1]. assert (e0 := eta_pos). assert (e1 := eta_small).
destruct consts_values as [[C1 C2] [C3 [[G1 G2] G3]]].
destruct Cx_small as [Cx0 _]. destruct Gx_bounds as [[Gx0 _] _]. destruct Nr_small as [Nr0 _].
destruct M_facts as [M32 [Top [EH2 _]]].
set (N := b2r n0 + b2r n1). set (D := b2r d0 + b2r d1). set (v := N / D).
assert (Ad0 : 0 < Rabs (b2r d0)) by (apply Rabs_pos_lt; exact Zd).
assert (Ed := eta_le_abs prec emax (b2r d0) (b2r_format prec emax d0) Zd).
assert (TD := normalized_2_tail_rel emin prec _ _ Nd).
assert (AD : Rabs D <= (1 + uu) * Rabs (b2r d0)) by (apply Rle_trans with (1 := Rabs_triang _ _); lra).
set (Q := 2 * et / Rabs (b2r d0)).
assert (Q0 : 0 <= Q) by (unfold Q, Rdiv; apply Rmult_le_pos; [lra|apply Rlt_le, Rinv_0_lt_compat; lra]).
assert (Q2 : Q <= 2).
{ apply (Rmult_le_reg_r (Rabs (b2r d0))); [lra|]. unfold Q, Rdiv.
  rewrite Rmult_assoc, Rinv_l by (apply Rgt_not_eq; lra). lra. }
assert (Bw : forall F : fin w0, Rabs (b2r w0 + b2r w1 - v) <= cq * Rabs v + et + Q).
{ intros F. destruct (Corr F) as [_ [_ B]]. unfold cq, Q. fold N D v in B. lra. }
(* |w0| (1 - u) <= |w| <= (1 + c) |v| + eta + Q *)
assert (Wb : forall F : fin w0, Rabs (b2r w0) * (1 - uu) <= (1 + cq) * Rabs v + et + Q).
{ intros F. destruct (Corr F) as [_ [Nw _]]. assert (B := Bw F).
  assert (Tw := normalized_2_tail_rel emin prec _ _ Nw).
  assert (L : Rabs (b2r w0) <= Rabs (b2r w0 + b2r w1) + Rabs (b2r w1)).
  { replace (b2r w0) with ((b2r w0 + b2r w1) + - b2r w1) at 1 by ring.
    apply Rle_trans with (1 := Rabs_triang _ _). rewrite Rabs_Ropp. lra. }
  assert (L2 : Rabs (b2r w0 + b2r w1) <= Rabs v + Rabs (b2r w0 + b2r w1 - v)).
  { replace (b2r w0 + b2r w1) with (v + (b2r w0 + b2r w1 - v)) at 1 by ring. apply Rabs_triang. }
  assert (K : cq * Rabs v + et + Q + Rabs v = (1 + cq) * Rabs v + et + Q) by ring.
  lra. }
split.
- intros Fe. destruct (wrad_spec w0 d0 Fd0 Zd) as [Ne Ee]. destruct (Ee Fe) as [Fw0 Ve].
  destruct (Corr Fw0) as [Fw1 [Nw _]].
  assert (Pe : 0 <= b2r (wrad w0 d0)) by exact (nonneg_ext_fin prec emax _ Ne Fe).
  set (W := Rabs (b2r w0)) in *. assert (W0 : 0 <= W) by apply Rabs_pos.
  destruct (oq_spec d0 Fd0 Zd) as [_ [_ [[q0 _] [ql qu]]]].
  fold Q in ql, qu.
  assert (Low := radius_lower W Q (b2r (oq d0)) (RU emin prec Cx) (RU emin prec Gx) Nr W0 Q0 q0 ql
                   C1 (conj G1 G2) Hx_le_Nr).
  rewrite <- Ve in Low.
  assert (Err : Rabs (b2r w0 + b2r w1 - v) <= b2r (wrad w0 d0)).
  { apply (err_le_radius (b2r w0) (b2r w1) v Q); [exact Nw|exact Q0|exact (Bw Fw0)|]. exact Low. }
  split; [exact Fw0|split; [exact Fw1|split; [exact Nw|split; [exact Pe|split; [exact Err|]]]]].
  intros LN.
  assert (Up := radius_upper W Q (b2r (oq d0)) Nr (RU emin prec Cx) (RU emin prec Gx) Nr W0 Q0 q0
                  ltac:(lra) qu ltac:(lra) ltac:(lra) ltac:(lra)).
  rewrite <- Ve in Up.
  assert (HN0 : 0 <= Nr + (1 + uu) * RU emin prec Gx * Nr).
  { assert (K : 0 <= (1 + uu) * RU emin prec Gx * Nr) by (apply Rmult_le_pos; [apply Rmult_le_pos|]; lra).
    lra. }
  assert (HNle : Nr + (1 + uu) * RU emin prec Gx * Nr <= HN (plus_up Gx)).
  { unfold HN.
    assert (K1 : (1 + uu) * RU emin prec Gx * Nr <= (1 + uu) * plus_up Gx * Nr).
    { apply Rmult_le_compat_r; [lra|]. apply Rmult_le_compat_l; lra. }
    assert (K2 : 0 <= Nr * uu) by (apply Rmult_le_pos; lra).
    unfold plus_up at 1. lra. }
  (* Q <= 2 (1 + u) u^2 |v| *)
  assert (QV : Q <= 2 * (1 + uu) * uu ^ 2 * Rabs v).
  { assert (DZ : D <> 0).
    { intros K. apply Zd. exact (proj1 (normalized_2_value_zero emin prec _ _ Nd) K). }
    assert (AD0 : 0 < Rabs D) by (apply Rabs_pos_lt; exact DZ).
    assert (Ev : Rabs v = Rabs N / Rabs D) by (unfold v, Rdiv; rewrite Rabs_mult, Rabs_inv; reflexivity).
    assert (Eu : uu ^ 2 * T = et).
    { unfold u, eta. rewrite <- Rmult_assoc. replace (bpow radix2 (- prec) ^ 2) with (bpow radix2 (- prec) * bpow radix2 (- prec)) by ring.
      rewrite <- 2!bpow_plus. replace (- prec + - prec + 2 * prec)%Z with 0%Z by ring. change (bpow radix2 0) with 1. ring. }
    rewrite Ev. unfold Q.
    apply (Rmult_le_reg_r (Rabs (b2r d0) * Rabs D)); [apply Rmult_lt_0_compat; lra|].
    unfold Rdiv. replace (2 * et * / Rabs (b2r d0) * (Rabs (b2r d0) * Rabs D)) with (2 * et * Rabs D)
      by (field; apply Rgt_not_eq; lra).
    replace (2 * (1 + uu) * uu ^ 2 * (Rabs N * / Rabs D) * (Rabs (b2r d0) * Rabs D))
      with (2 * uu ^ 2 * Rabs N * ((1 + uu) * Rabs (b2r d0))) by (field; apply Rgt_not_eq; lra).
    assert (U2 : 0 <= uu ^ 2) by (apply pow_le; lra).
    assert (K1 : 2 * uu ^ 2 * T <= 2 * uu ^ 2 * Rabs N) by (apply Rmult_le_compat_l; lra).
    assert (K2 : 2 * uu ^ 2 * T * Rabs D <= 2 * uu ^ 2 * Rabs N * ((1 + uu) * Rabs (b2r d0))).
    { apply Rmult_le_compat; [|apply Rabs_pos|exact K1|exact AD].
      apply Rmult_le_pos; [lra|apply Rmult_le_pos; [apply bpow_ge_0|lra]]. }
    replace (2 * uu ^ 2 * T * Rabs D) with (2 * (uu ^ 2 * T) * Rabs D) in K2 by ring. rewrite Eu in K2. lra. }
  assert (Dist := outward_dist W Q (Rabs v) (b2r (wrad w0 d0)) (RU emin prec Gx) (RU emin prec Cx)
                    (Nr + (1 + uu) * RU emin prec Gx * Nr) W0 Q0 (Rabs_pos v) Pe ltac:(lra) ltac:(lra)
                    HN0 Up (Wb Fw0) QV).
  destruct (REL_ABS_mono (RU emin prec Gx) (RU emin prec Cx) (Nr + (1 + uu) * RU emin prec Gx * Nr)
              (plus_up Gx) (plus_up Cx) (HN (plus_up Gx)) ltac:(lra) ltac:(lra) (conj HN0 HNle)) as [R1 R2].
  assert (K := Rmult_le_compat_r (Rabs v) _ _ (Rabs_pos v) R1).
  unfold RELp, ABSp. lra.
- intros HN HV.
  assert (Fw0 : fin w0) by exact (Thr HN HV).
  destruct (Corr Fw0) as [Fw1 [Nw _]].
  assert (W8 := Wb Fw0).
  assert (Wle : Rabs (b2r w0) <= 17 / 4 * M).
  { assert (K : (1 + cq) * Rabs v <= 1025 / 1024 * (4 * M)) by (rewrite <- EH2; apply Rmult_le_compat; lra || (apply Rabs_pos)).
    assert (K2 : Rabs (b2r w0) * (127 / 128) <= Rabs (b2r w0) * (1 - uu))
      by (apply Rmult_le_compat_l; [apply Rabs_pos|lra]).
    lra. }
  destruct (wrad_small w0 d0 Fw0 Fd0 Zd ltac:(lra)) as [Fe [E0 E1]].
  assert (Tw := normalized_2_tail_rel emin prec _ _ Nw).
  assert (K : uu * Rabs (b2r w0) <= / 128 * Rabs (b2r w0)) by (apply Rmult_le_compat_r; [apply Rabs_pos|lra]).
  split; [exact Fw0|split; [exact Fw1|split; [exact Fe|split; [exact Wle|]]]].
  unfold Rdiv in *. lra.
Qed.

(** * One bound *)

(* The lower and the upper bound of the listing, from a dividend n and a divisor d. *)
Definition low_2 (n0 n1 d0 d1 : float) : float * float :=
  let '(w0, w1) := div_2_2 n0 n1 d0 d1 in
  let '(c0, c1) := two_sum_ord w0 (neg (add_up_1 (wrad w0 d0) (neg w1))) in
  (if feq n0 pzero then pzero
   else if andb (flt (fabs n0) pinf) (flt (fabs d0) pinf)
        then (if flt (fabs c0) pinf then c0 else neg pinf) else fdiv n0 d0,
   if feq n0 pzero then pzero
   else if andb (flt (fabs n0) pinf) (flt (fabs d0) pinf)
        then (if flt (fabs c0) pinf then c1 else pzero) else pzero).

Definition high_2 (n0 n1 d0 d1 : float) : float * float :=
  let '(w0, w1) := div_2_2 n0 n1 d0 d1 in
  let '(c0, c1) := two_sum_ord w0 (add_up_1 w1 (wrad w0 d0)) in
  (if feq n0 pzero then pzero
   else if andb (flt (fabs n0) pinf) (flt (fabs d0) pinf)
        then (if flt (fabs c0) pinf then c0 else pinf) else fdiv n0 d0,
   if feq n0 pzero then pzero
   else if andb (flt (fabs n0) pinf) (flt (fabs d0) pinf)
        then (if flt (fabs c0) pinf then c1 else pzero) else pzero).

Lemma neg_pinf : neg pinf = ninf.
Proof. reflexivity. Qed.

Lemma canonical_inf_zero : forall s : bool, canonical_2 (B754_infinity prec emax s) pzero.
Proof. intros s. right; left. split; [now exists s|now exists false]. Qed.

Lemma xv2_inf : forall (s : bool) (x1 : float), xv2 (B754_infinity prec emax s) x1 = XInf s.
Proof. intros s x1. reflexivity. Qed.

Lemma xv2_pzero : xv2 pzero pzero = XFin 0.
Proof.
rewrite (xval_2_fin prec emax pzero pzero eq_refl). change (b2r pzero) with 0. now rewrite Rplus_0_r.
Qed.

Lemma div_inf_num :
  forall (s : bool) (d : float), fin d -> b2r d <> 0 ->
  fdiv (B754_infinity prec emax s) d = B754_infinity prec emax (xorb s (Bsign prec emax d)).
Proof.
intros s d Fd Zd. destruct d as [sd|sd|sd pd Hd|sd md ed Hd]; try discriminate Fd.
- elim Zd. reflexivity.
- destruct s, sd; reflexivity.
Qed.

(* The operands of one bound: canonical, not NaN, a divisor that is not zero, not both infinite.
   What a finite operand is. *)
Lemma operand_finite :
  forall x0 x1 : float, canonical_2 x0 x1 -> fin x0 ->
  fin x1 /\ normalized_2 emin prec (b2r x0) (b2r x1) /\ xv2 x0 x1 = XFin (b2r x0 + b2r x1).
Proof.
intros x0 x1 C F.
destruct (canonical_cases prec emax x0 x1 C) as [[_ [F1 [N [_ [_ E]]]]]|[[s [s' [E0 _]]]|[N _]]].
- exact (conj F1 (conj N E)).
- rewrite E0 in F. discriminate F.
- exfalso. destruct x0; discriminate.
Qed.

Lemma operand_infinite :
  forall x0 x1 : float, canonical_2 x0 x1 -> ~ nan x0 -> is_finite prec emax x0 = false ->
  exists s : bool, x0 = B754_infinity prec emax s /\ xv2 x0 x1 = XInf s.
Proof.
intros x0 x1 C N F.
destruct (canonical_cases prec emax x0 x1 C) as [[F0 _]|[[s [s' [E0 [_ [_ [_ E]]]]]]|[K _]]].
- rewrite F0 in F. discriminate F.
- exists s. exact (conj E0 E).
- elim (N K).
Qed.

Lemma lead_nonzero :
  forall x0 x1 : float, canonical_2 x0 x1 -> fin x0 -> xv2 x0 x1 <> XFin 0 -> b2r x0 <> 0.
Proof.
intros x0 x1 C F Z K. apply Z. destruct (operand_finite x0 x1 C F) as [_ [N E]]. rewrite E.
rewrite (normalized_2_zero emin prec _ _ N K), K. f_equal; ring.
Qed.

(* The value of a quotient whose dividend is zero, by a divisor that is not a NaN. *)
Lemma xdiv_zero_l :
  forall d0 d1 : float, canonical_2 d0 d1 -> ~ nan d0 -> xdiv (XFin 0) (xv2 d0 d1) = XFin 0.
Proof.
intros d0 d1 C N.
destruct (canonical_cases prec emax d0 d1 C) as [[_ [_ [_ [_ [_ E]]]]]|[[s [s' [_ [_ [_ [_ E]]]]]]|[K _]]].
- rewrite E. cbn [xdiv]. f_equal. unfold Rdiv. ring.
- rewrite E. reflexivity.
- elim (N K).
Qed.

Lemma low_2_spec :
  forall n0 n1 d0 d1 : float,
  canonical_2 n0 n1 -> canonical_2 d0 d1 -> ~ nan n0 -> ~ nan d0 ->
  xv2 d0 d1 <> XFin 0 -> fin n0 \/ fin d0 ->
  canonical_2 (fst (low_2 n0 n1 d0 d1)) (snd (low_2 n0 n1 d0 d1)) /\
  xle (xv2 (fst (low_2 n0 n1 d0 d1)) (snd (low_2 n0 n1 d0 d1))) (xdiv (xv2 n0 n1) (xv2 d0 d1)) = true /\
  (fin n0 -> fin d0 -> fin (fst (low_2 n0 n1 d0 d1)) ->
   (b2r n0 + b2r n1 = 0 \/ T <= Rabs (b2r n0 + b2r n1)) ->
   (b2r n0 + b2r n1) / (b2r d0 + b2r d1)
   - (b2r (fst (low_2 n0 n1 d0 d1)) + b2r (snd (low_2 n0 n1 d0 d1)))
   <= RELp * Rabs ((b2r n0 + b2r n1) / (b2r d0 + b2r d1)) + ABSp) /\
  (fin n0 -> fin d0 -> Rabs (b2r n0 + b2r n1) <= H2 ->
   Rabs ((b2r n0 + b2r n1) / (b2r d0 + b2r d1)) <= H2 -> fin (fst (low_2 n0 n1 d0 d1))).
Proof.
intros n0 n1 d0 d1 Cn Cd Nn Nd Zd F.
assert (Hp2 : (2 <= prec)%Z) by lia. assert (Hp3 : (3 <= prec)%Z) by lia.
destruct RELp_ABSp_nonneg as [R0 A0].
unfold low_2.
destruct (div_2_2 n0 n1 d0 d1) as [w0 w1] eqn:Ew.
set (g := neg (add_up_1 (wrad w0 d0) (neg w1))).
generalize (two_sum_ord_ieee_nonfinite prec emax nan_plus nan_minus nan_abs w0 g)
           (two_sum_ord_ieee_finite prec emax nan_plus nan_minus nan_abs Hp2 w0 g)
           (fun Fw Fg K => two_sum_ord_small prec emax nan_plus nan_minus nan_abs Hp3 w0 g Fw Fg K).
destruct (two_sum_ord w0 g) as [c0 c1] eqn:Ec. intros TN TF TS. cbn [fst snd].
destruct (feq n0 pzero) eqn:Z.
{ (* a zero dividend: 0 *)
  destruct (IeeeIntervalMul2.xval_2_zero prec emax n0 n1 Cn (eq_pzero_zero prec emax n0 Z)) as [En [_ Vn]].
  rewrite xv2_pzero, En, (xdiv_zero_l d0 d1 Cd Nd).
  split; [apply canonical_2_zero; now exists false|].
  split; [cbn [xle]; apply Rle_bool_true; lra|].
  split; [|intros; reflexivity].
  intros _ _ _ _. rewrite Vn. change (b2r pzero) with 0. unfold Rdiv. rewrite Rmult_0_l, Rabs_R0. lra. }
assert (Zn : ~ zero n0) by (intros K; rewrite (zero_eq_pzero prec emax n0 K) in Z; discriminate Z).
rewrite 2!lt_abs_pinf.
destruct (finite_dec prec emax n0) as [Fn0|Fn0].
2: { (* an infinite dividend: the infinity of IEEE 754 *)
  destruct (operand_infinite n0 n1 Cn Nn Fn0) as [s [En0 En]].
  assert (Fd0 : fin d0) by (destruct F as [K|K]; [rewrite K in Fn0; discriminate Fn0|exact K]).
  destruct (operand_finite d0 d1 Cd Fd0) as [Fd1 [ND Ed]].
  assert (Zd0 := lead_nonzero d0 d1 Cd Fd0 Zd).
  rewrite Fn0. cbn [andb].
  rewrite En, Ed, En0, (div_inf_num s d0 Fd0 Zd0), xv2_inf. cbn [xdiv].
  rewrite (sign_val prec emax d0 Fd0 Zd0),
          <- (proj1 (IeeeIntervalMul2.normalized_sign prec emax _ _ ND Zd0)).
  split; [apply canonical_inf_zero|].
  split; [destruct (xorb s (Rlt_bool (b2r d0 + b2r d1) 0)); reflexivity|].
  split; intros K; discriminate K. }
destruct (operand_finite n0 n1 Cn Fn0) as [Fn1 [NN En]].
assert (Zn0 : b2r n0 <> 0) by (intros K; apply Zn; exact (zero_inv prec emax n0 Fn0 K)).
destruct (finite_dec prec emax d0) as [Fd0|Fd0].
2: { (* an infinite divisor: 0 *)
  destruct (operand_infinite d0 d1 Cd Nd Fd0) as [s [Ed0 Ed]].
  rewrite Fn0, Fd0. cbn [andb].
  assert (Zq : zero (fdiv n0 d0)) by (rewrite Ed0; exact (div_inf_den prec emax nan_div n0 s Fn0)).
  destruct (IeeeIntervalMul2.xval_2_zero prec emax _ pzero (canonical_2_zero prec emax _ Zq) Zq) as [Eq _].
  rewrite Eq, En, Ed. cbn [xdiv xle].
  split; [exact (canonical_2_zero prec emax _ Zq)|].
  split; [apply Rle_bool_true; lra|].
  split; intros _ K; discriminate K. }
destruct (operand_finite d0 d1 Cd Fd0) as [Fd1 [ND Ed]].
assert (Zd0 := lead_nonzero d0 d1 Cd Fd0 Zd).
rewrite Fn0, Fd0. cbn [andb].
assert (NZ : b2r n0 + b2r n1 <> 0).
{ intros K. apply Zn0. exact (proj1 (normalized_2_value_zero emin prec _ _ NN) K). }
destruct (bound_core n0 n1 d0 d1 Fn0 Fn1 Fd0 Fd1 NN ND Zd0 w0 w1 Ew) as [Core Small].
set (v := (b2r n0 + b2r n1) / (b2r d0 + b2r d1)) in *.
rewrite En, Ed. cbn [xdiv].
destruct (wrad_spec w0 d0 Fd0 Zd0) as [Ne _].
rewrite lt_abs_pinf. destruct (finite_dec prec emax c0) as [Fc0|Fc0]; rewrite ?Fc0.
- (* a finite moved bound *)
  assert (Fwg : fin w0 /\ fin g).
  { destruct (finite_dec prec emax w0) as [Fw|Fw]; [destruct (finite_dec prec emax g) as [Fg|Fg]|].
    - exact (conj Fw Fg).
    - exfalso. destruct (TN (or_intror Fg)) as [E _]. rewrite (xval_fin prec emax c0 Fc0) in E.
      exact (xadd_not_fin prec emax w0 g _ (or_intror Fg) (eq_sym E)).
    - exfalso. destruct (TN (or_introl Fw)) as [E _]. rewrite (xval_fin prec emax c0 Fc0) in E.
      exact (xadd_not_fin prec emax w0 g _ (or_introl Fw) (eq_sym E)). }
  destruct Fwg as [Fw0 Fg].
  assert (Fa : fin (add_up_1 (wrad w0 d0) (neg w1))).
  { unfold g in Fg. now rewrite (IeeeExt.neg_finite prec emax nan_opp) in Fg. }
  destruct (add_up_1_fin_inv prec emax nan_plus nan_minus nan_abs Hp2 _ _ Fa) as [Fe Fnw].
  destruct (Core Fe) as [_ [Fw1 [Nw [Pe [Err Dist]]]]].
  assert (Ea := add_up_1_value prec emax nan_plus nan_minus nan_abs Hp2 _ _ Fe Fnw (or_introl Pe) Fa).
  rewrite (IeeeExt.neg_value prec emax nan_opp) in Ea.
  assert (Eg : b2r g = - Model.add_up_1 emin prec tie_even (b2r (wrad w0 d0)) (- b2r w1)).
  { unfold g. rewrite (IeeeExt.neg_value prec emax nan_opp), Ea. reflexivity. }
  destruct (TF Fw0 Fg) as [TF1 _]. destruct (TF1 Fc0) as [Fc1 Ev].
  rewrite Eg in Ev.
  generalize (Directed2.outward_down emin prec Hp2 (b2r w0) (b2r w1) (b2r (wrad w0 d0)) v Nw
                (b2r_format prec emax _) Pe Err).
  cbv zeta. rewrite <- Ev. cbn [fst snd]. intros [Nc [_ [Lv Tight]]].
  split; [left; exact (conj Fc0 (conj Fc1 Nc))|].
  rewrite (xval_2_fin prec emax c0 c1 Fc0). cbn [xle].
  split; [apply Rle_bool_true; exact Lv|].
  split; [|intros; reflexivity].
  intros _ _ _ [K|K]; [elim (NZ K)|]. apply Rle_trans with (1 := Tight). exact (Dist K).
- (* a moved bound that is not finite: -infinity *)
  rewrite neg_pinf.
  split; [apply canonical_inf_zero|].
  split; [reflexivity|].
  split; [intros _ _ K; discriminate K|].
  intros _ _ HN HV. exfalso.
  destruct (Small HN HV) as [Fw0 [Fw1 [Fe [Wle Sm]]]].
  destruct M_facts as [M32 [_ [_ EM4]]].
  assert (Pe : 0 <= b2r (wrad w0 d0)) by exact (nonneg_ext_fin prec emax _ Ne Fe).
  assert (Fnw : fin (neg w1)) by now rewrite (IeeeExt.neg_finite prec emax nan_opp).
  assert (Hs : Rabs (b2r (wrad w0 d0) + b2r (neg w1)) <= 3 * M).
  { rewrite (IeeeExt.neg_value prec emax nan_opp).
    apply Rle_trans with (1 := Rabs_triang _ _). rewrite Rabs_Ropp, (Rabs_pos_eq (b2r (wrad w0 d0))) by exact Pe.
    unfold Rdiv in Sm. lra. }
  destruct (add_up_1_small prec emax nan_plus nan_minus nan_abs Hp3 _ _ Fe Fnw Hs) as [Fa _].
  assert (Ea := add_up_1_value prec emax nan_plus nan_minus nan_abs Hp2 _ _ Fe Fnw (or_introl Pe) Fa).
  destruct (DirectedSum.add_up_1_correct emin prec Hp2 _ _ (b2r_format prec emax (wrad w0 d0))
              (b2r_format prec emax (neg w1))) as [_ Eru].
  rewrite Eru in Ea.
  assert (Ba : Rabs (b2r (add_up_1 (wrad w0 d0) (neg w1))) <= M / 2).
  { rewrite Ea. apply RU_abs_le.
    - rewrite <- EM4. apply format_bpow_e. lia.
    - rewrite (IeeeExt.neg_value prec emax nan_opp).
      apply Rle_trans with (1 := Rabs_triang _ _). rewrite Rabs_Ropp, (Rabs_pos_eq (b2r (wrad w0 d0))) by exact Pe.
      lra. }
  assert (Fg : fin g) by (unfold g; now rewrite (IeeeExt.neg_finite prec emax nan_opp)).
  assert (Kg : Rabs (b2r w0 + b2r g) <= 7 * M).
  { unfold g. rewrite (IeeeExt.neg_value prec emax nan_opp).
    apply Rle_trans with (1 := Rabs_triang _ _). rewrite Rabs_Ropp. unfold Rdiv in Ba. lra. }
  assert (K := TS Fw0 Fg Kg). cbv beta iota in K. rewrite K in Fc0. discriminate Fc0.
Qed.

Lemma high_2_spec :
  forall n0 n1 d0 d1 : float,
  canonical_2 n0 n1 -> canonical_2 d0 d1 -> ~ nan n0 -> ~ nan d0 ->
  xv2 d0 d1 <> XFin 0 -> fin n0 \/ fin d0 ->
  canonical_2 (fst (high_2 n0 n1 d0 d1)) (snd (high_2 n0 n1 d0 d1)) /\
  xle (xdiv (xv2 n0 n1) (xv2 d0 d1)) (xv2 (fst (high_2 n0 n1 d0 d1)) (snd (high_2 n0 n1 d0 d1))) = true /\
  (fin n0 -> fin d0 -> fin (fst (high_2 n0 n1 d0 d1)) ->
   (b2r n0 + b2r n1 = 0 \/ T <= Rabs (b2r n0 + b2r n1)) ->
   (b2r (fst (high_2 n0 n1 d0 d1)) + b2r (snd (high_2 n0 n1 d0 d1)))
   - (b2r n0 + b2r n1) / (b2r d0 + b2r d1)
   <= RELp * Rabs ((b2r n0 + b2r n1) / (b2r d0 + b2r d1)) + ABSp) /\
  (fin n0 -> fin d0 -> Rabs (b2r n0 + b2r n1) <= H2 ->
   Rabs ((b2r n0 + b2r n1) / (b2r d0 + b2r d1)) <= H2 -> fin (fst (high_2 n0 n1 d0 d1))).
Proof.
intros n0 n1 d0 d1 Cn Cd Nn Nd Zd F.
assert (Hp2 : (2 <= prec)%Z) by lia. assert (Hp3 : (3 <= prec)%Z) by lia.
destruct RELp_ABSp_nonneg as [R0 A0].
unfold high_2.
destruct (div_2_2 n0 n1 d0 d1) as [w0 w1] eqn:Ew.
set (g := add_up_1 w1 (wrad w0 d0)).
generalize (two_sum_ord_ieee_nonfinite prec emax nan_plus nan_minus nan_abs w0 g)
           (two_sum_ord_ieee_finite prec emax nan_plus nan_minus nan_abs Hp2 w0 g)
           (fun Fw Fg K => two_sum_ord_small prec emax nan_plus nan_minus nan_abs Hp3 w0 g Fw Fg K).
destruct (two_sum_ord w0 g) as [c0 c1] eqn:Ec. intros TN TF TS. cbn [fst snd].
destruct (feq n0 pzero) eqn:Z.
{ destruct (IeeeIntervalMul2.xval_2_zero prec emax n0 n1 Cn (eq_pzero_zero prec emax n0 Z)) as [En [_ Vn]].
  rewrite xv2_pzero, En, (xdiv_zero_l d0 d1 Cd Nd).
  split; [apply canonical_2_zero; now exists false|].
  split; [cbn [xle]; apply Rle_bool_true; lra|].
  split; [|intros; reflexivity].
  intros _ _ _ _. rewrite Vn. change (b2r pzero) with 0. unfold Rdiv. rewrite Rmult_0_l, Rabs_R0. lra. }
assert (Zn : ~ zero n0) by (intros K; rewrite (zero_eq_pzero prec emax n0 K) in Z; discriminate Z).
rewrite 2!lt_abs_pinf.
destruct (finite_dec prec emax n0) as [Fn0|Fn0].
2: { destruct (operand_infinite n0 n1 Cn Nn Fn0) as [s [En0 En]].
  assert (Fd0 : fin d0) by (destruct F as [K|K]; [rewrite K in Fn0; discriminate Fn0|exact K]).
  destruct (operand_finite d0 d1 Cd Fd0) as [Fd1 [ND Ed]].
  assert (Zd0 := lead_nonzero d0 d1 Cd Fd0 Zd).
  rewrite Fn0. cbn [andb].
  rewrite En, Ed, En0, (div_inf_num s d0 Fd0 Zd0), xv2_inf. cbn [xdiv].
  rewrite (sign_val prec emax d0 Fd0 Zd0),
          <- (proj1 (IeeeIntervalMul2.normalized_sign prec emax _ _ ND Zd0)).
  split; [apply canonical_inf_zero|].
  split; [destruct (xorb s (Rlt_bool (b2r d0 + b2r d1) 0)); reflexivity|].
  split; intros K; discriminate K. }
destruct (operand_finite n0 n1 Cn Fn0) as [Fn1 [NN En]].
assert (Zn0 : b2r n0 <> 0) by (intros K; apply Zn; exact (zero_inv prec emax n0 Fn0 K)).
destruct (finite_dec prec emax d0) as [Fd0|Fd0].
2: { destruct (operand_infinite d0 d1 Cd Nd Fd0) as [s [Ed0 Ed]].
  rewrite Fn0, Fd0. cbn [andb].
  assert (Zq : zero (fdiv n0 d0)) by (rewrite Ed0; exact (div_inf_den prec emax nan_div n0 s Fn0)).
  destruct (IeeeIntervalMul2.xval_2_zero prec emax _ pzero (canonical_2_zero prec emax _ Zq) Zq) as [Eq _].
  rewrite Eq, En, Ed. cbn [xdiv xle].
  split; [exact (canonical_2_zero prec emax _ Zq)|].
  split; [apply Rle_bool_true; lra|].
  split; intros _ K; discriminate K. }
destruct (operand_finite d0 d1 Cd Fd0) as [Fd1 [ND Ed]].
assert (Zd0 := lead_nonzero d0 d1 Cd Fd0 Zd).
rewrite Fn0, Fd0. cbn [andb].
assert (NZ : b2r n0 + b2r n1 <> 0).
{ intros K. apply Zn0. exact (proj1 (normalized_2_value_zero emin prec _ _ NN) K). }
destruct (bound_core n0 n1 d0 d1 Fn0 Fn1 Fd0 Fd1 NN ND Zd0 w0 w1 Ew) as [Core Small].
set (v := (b2r n0 + b2r n1) / (b2r d0 + b2r d1)) in *.
rewrite En, Ed. cbn [xdiv].
destruct (wrad_spec w0 d0 Fd0 Zd0) as [Ne _].
rewrite lt_abs_pinf. destruct (finite_dec prec emax c0) as [Fc0|Fc0]; rewrite ?Fc0.
- assert (Fwg : fin w0 /\ fin g).
  { destruct (finite_dec prec emax w0) as [Fw|Fw]; [destruct (finite_dec prec emax g) as [Fg|Fg]|].
    - exact (conj Fw Fg).
    - exfalso. destruct (TN (or_intror Fg)) as [E _]. rewrite (xval_fin prec emax c0 Fc0) in E.
      exact (xadd_not_fin prec emax w0 g _ (or_intror Fg) (eq_sym E)).
    - exfalso. destruct (TN (or_introl Fw)) as [E _]. rewrite (xval_fin prec emax c0 Fc0) in E.
      exact (xadd_not_fin prec emax w0 g _ (or_introl Fw) (eq_sym E)). }
  destruct Fwg as [Fw0 Fg].
  destruct (add_up_1_fin_inv prec emax nan_plus nan_minus nan_abs Hp2 _ _ Fg) as [Fw1 Fe].
  destruct (Core Fe) as [_ [_ [Nw [Pe [Err Dist]]]]].
  assert (Eg := add_up_1_value prec emax nan_plus nan_minus nan_abs Hp2 _ _ Fw1 Fe (or_intror Pe) Fg).
  destruct (TF Fw0 Fg) as [TF1 _]. destruct (TF1 Fc0) as [Fc1 Ev].
  fold g in Eg. rewrite Eg in Ev.
  generalize (Directed2.outward_up emin prec Hp2 (b2r w0) (b2r w1) (b2r (wrad w0 d0)) v Nw
                (b2r_format prec emax _) Pe Err).
  cbv zeta. rewrite <- Ev. cbn [fst snd]. intros [Nc [_ [Lv Tight]]].
  split; [left; exact (conj Fc0 (conj Fc1 Nc))|].
  rewrite (xval_2_fin prec emax c0 c1 Fc0). cbn [xle].
  split; [apply Rle_bool_true; exact Lv|].
  split; [|intros; reflexivity].
  intros _ _ _ [K|K]; [elim (NZ K)|]. apply Rle_trans with (1 := Tight). exact (Dist K).
- split; [apply canonical_inf_zero|].
  split; [reflexivity|].
  split; [intros _ _ K; discriminate K|].
  intros _ _ HN HV. exfalso.
  destruct (Small HN HV) as [Fw0 [Fw1 [Fe [Wle Sm]]]].
  destruct M_facts as [M32 [_ [_ EM4]]].
  assert (Pe : 0 <= b2r (wrad w0 d0)) by exact (nonneg_ext_fin prec emax _ Ne Fe).
  assert (Hs : Rabs (b2r w1 + b2r (wrad w0 d0)) <= 3 * M).
  { apply Rle_trans with (1 := Rabs_triang _ _). rewrite (Rabs_pos_eq (b2r (wrad w0 d0))) by exact Pe.
    unfold Rdiv in Sm. lra. }
  destruct (add_up_1_small prec emax nan_plus nan_minus nan_abs Hp3 _ _ Fw1 Fe Hs) as [Fg _].
  fold g in Fg.
  assert (Ea := add_up_1_value prec emax nan_plus nan_minus nan_abs Hp2 _ _ Fw1 Fe (or_intror Pe) Fg).
  destruct (DirectedSum.add_up_1_correct emin prec Hp2 _ _ (b2r_format prec emax w1)
              (b2r_format prec emax (wrad w0 d0))) as [_ Eru].
  fold g in Ea. rewrite Eru in Ea.
  assert (Ba : Rabs (b2r g) <= M / 2).
  { rewrite Ea. apply RU_abs_le.
    - rewrite <- EM4. apply format_bpow_e. lia.
    - apply Rle_trans with (1 := Rabs_triang _ _). rewrite (Rabs_pos_eq (b2r (wrad w0 d0))) by exact Pe.
      lra. }
  assert (Kg : Rabs (b2r w0 + b2r g) <= 7 * M).
  { apply Rle_trans with (1 := Rabs_triang _ _). unfold Rdiv in Ba. lra. }
  assert (K := TS Fw0 Fg Kg). cbv beta iota in K. rewrite K in Fc0. discriminate Fc0.
Qed.

Lemma low_2_inf_den :
  forall n0 n1 d0 d1 : float, ~ nan d0 -> fin n0 -> is_finite prec emax d0 = false ->
  zero (fst (low_2 n0 n1 d0 d1)) /\ zero (snd (low_2 n0 n1 d0 d1)).
Proof.
intros n0 n1 d0 d1 Nd Fn Fd. unfold low_2.
destruct (div_2_2 n0 n1 d0 d1) as [w0 w1].
destruct (two_sum_ord w0 (neg (add_up_1 (wrad w0 d0) (neg w1)))) as [c0 c1]. cbn [fst snd].
destruct (feq n0 pzero); [split; now exists false|].
rewrite 2!lt_abs_pinf, Fn, Fd. cbn [andb].
split; [|now exists false].
destruct (not_finite_cases prec emax d0 Fd) as [N|[s E]]; [elim (Nd N)|].
rewrite E. exact (div_inf_den prec emax nan_div n0 s Fn).
Qed.

Lemma high_2_inf_den :
  forall n0 n1 d0 d1 : float, ~ nan d0 -> fin n0 -> is_finite prec emax d0 = false ->
  zero (fst (high_2 n0 n1 d0 d1)) /\ zero (snd (high_2 n0 n1 d0 d1)).
Proof.
intros n0 n1 d0 d1 Nd Fn Fd. unfold high_2.
destruct (div_2_2 n0 n1 d0 d1) as [w0 w1].
destruct (two_sum_ord w0 (add_up_1 w1 (wrad w0 d0))) as [c0 c1]. cbn [fst snd].
destruct (feq n0 pzero); [split; now exists false|].
rewrite 2!lt_abs_pinf, Fn, Fd. cbn [andb].
split; [|now exists false].
destruct (not_finite_cases prec emax d0 Fd) as [N|[s E]]; [elim (Nd N)|].
rewrite E. exact (div_inf_den prec emax nan_div n0 s Fn).
Qed.

(** * The signs of a 2-limb value *)

Lemma same_sign_bools :
  forall a v : R, (0 < a /\ 0 < v) \/ (a < 0 /\ v < 0) ->
  Rle_bool 0 a = Rle_bool 0 v /\ Rle_bool a 0 = Rle_bool v 0 /\ Rlt_bool 0 a = Rlt_bool 0 v /\
  Rlt_bool a 0 = Rlt_bool v 0 /\ Req_bool a 0 = Req_bool v 0.
Proof.
intros a v [[A V]|[A V]].
- rewrite (Rle_bool_true 0 a), (Rle_bool_true 0 v), (Rle_bool_false a 0), (Rle_bool_false v 0),
    (Rlt_bool_true 0 a), (Rlt_bool_true 0 v), (Rlt_bool_false a 0), (Rlt_bool_false v 0),
    (Req_bool_false a 0), (Req_bool_false v 0)
    by first [lra|apply Rgt_not_eq; lra|apply Rlt_not_eq; lra].
  repeat split.
- rewrite (Rle_bool_false 0 a), (Rle_bool_false 0 v), (Rle_bool_true a 0), (Rle_bool_true v 0),
    (Rlt_bool_false 0 a), (Rlt_bool_false 0 v), (Rlt_bool_true a 0), (Rlt_bool_true v 0),
    (Req_bool_false a 0), (Req_bool_false v 0)
    by first [lra|apply Rgt_not_eq; lra|apply Rlt_not_eq; lra].
  repeat split.
Qed.

(* A canonical 2-limb value that is not a NaN compares with 0 and with +infinity as its leading
   limb does. *)
Lemma lead_cmp :
  forall x0 x1 : float, canonical_2 x0 x1 -> ~ nan x0 ->
  fle pzero x0 = xle (XFin 0) (xv2 x0 x1) /\ fle x0 pzero = xle (xv2 x0 x1) (XFin 0) /\
  flt pzero x0 = xlt (XFin 0) (xv2 x0 x1) /\ flt x0 pzero = xlt (xv2 x0 x1) (XFin 0) /\
  feq x0 pzero = xeq (xv2 x0 x1) (XFin 0) /\ flt x0 pinf = xlt (xv2 x0 x1) (XInf false).
Proof.
intros x0 x1 C N.
rewrite 2!le_xval, 3!lt_xval, eq_xval, xval_pzero. change (xv pinf) with (XInf false).
destruct (canonical_cases prec emax x0 x1 C)
  as [[F0 [F1 [Nx [E0 [_ E]]]]]|[[s [s' [_ [_ [E0 [_ E]]]]]]|[K _]]].
- rewrite E0, E.
  destruct (Req_dec (b2r x0) 0) as [Z|Z].
  + rewrite (normalized_2_zero emin prec _ _ Nx Z), Z, Rplus_0_r. repeat split.
  + assert (Tl := normalized_2_tail_rel emin prec _ _ Nx). destruct u_small as [U0 U1].
    assert (S : (0 < b2r x0 /\ 0 < b2r x0 + b2r x1) \/ (b2r x0 < 0 /\ b2r x0 + b2r x1 < 0)).
    { assert (K : uu * Rabs (b2r x0) <= / 128 * Rabs (b2r x0))
        by (apply Rmult_le_compat_r; [apply Rabs_pos|lra]).
      apply Rabs_le_inv in Tl.
      destruct (Rlt_or_le 0 (b2r x0)) as [P|P].
      - left. rewrite (Rabs_pos_eq (b2r x0)) in K, Tl by lra. lra.
      - right. assert (P' : b2r x0 < 0) by lra.
        rewrite (Rabs_left (b2r x0)) in K, Tl by exact P'. lra. }
    destruct (same_sign_bools _ _ S) as [B1 [B2 [B3 [B4 B5]]]].
    cbn [xle xlt xeq].
    refine (conj B1 (conj B2 (conj B3 (conj B4 (conj B5 eq_refl))))).
- rewrite E0, E. repeat split.
- elim (N K).
Qed.

Lemma cmp_le_0x :
  forall x0 x1 : float, canonical_2 x0 x1 -> ~ nan x0 -> fle pzero x0 = xle (XFin 0) (xv2 x0 x1).
Proof. intros x0 x1 C N. exact (proj1 (lead_cmp x0 x1 C N)). Qed.
Lemma cmp_le_x0 :
  forall x0 x1 : float, canonical_2 x0 x1 -> ~ nan x0 -> fle x0 pzero = xle (xv2 x0 x1) (XFin 0).
Proof. intros x0 x1 C N. exact (proj1 (proj2 (lead_cmp x0 x1 C N))). Qed.
Lemma cmp_lt_0x :
  forall x0 x1 : float, canonical_2 x0 x1 -> ~ nan x0 -> flt pzero x0 = xlt (XFin 0) (xv2 x0 x1).
Proof. intros x0 x1 C N. exact (proj1 (proj2 (proj2 (lead_cmp x0 x1 C N)))). Qed.
Lemma cmp_lt_x0 :
  forall x0 x1 : float, canonical_2 x0 x1 -> ~ nan x0 -> flt x0 pzero = xlt (xv2 x0 x1) (XFin 0).
Proof. intros x0 x1 C N. exact (proj1 (proj2 (proj2 (proj2 (lead_cmp x0 x1 C N))))). Qed.
Lemma cmp_eq_x0 :
  forall x0 x1 : float, canonical_2 x0 x1 -> ~ nan x0 -> feq x0 pzero = xeq (xv2 x0 x1) (XFin 0).
Proof. intros x0 x1 C N. exact (proj1 (proj2 (proj2 (proj2 (proj2 (lead_cmp x0 x1 C N)))))). Qed.
Lemma cmp_lt_xinf :
  forall x0 x1 : float, canonical_2 x0 x1 -> ~ nan x0 -> flt x0 pinf = xlt (xv2 x0 x1) (XInf false).
Proof. intros x0 x1 C N. exact (proj2 (proj2 (proj2 (proj2 (proj2 (lead_cmp x0 x1 C N)))))). Qed.

Lemma xv2_nan : forall x0 x1 : float, nan x0 -> xv2 x0 x1 = XNaN.
Proof.
intros [s|s|s pl Hp|s m e Hm] x1 N; unfold nan in N; simpl in N; try discriminate N; reflexivity.
Qed.

Lemma nonempty2_facts :
  forall l0 l1 h0 h1 : float, interval_nonempty_2 l0 l1 h0 h1 ->
  canonical_2 l0 l1 /\ canonical_2 h0 h1 /\ ~ nan l0 /\ ~ nan h0.
Proof.
intros l0 l1 h0 h1 [Cl [Ch N]]. split; [exact Cl|split; [exact Ch|split]].
- intros K. rewrite (xv2_nan l0 l1 K) in N. destruct N as [N _]. discriminate N.
- intros K. rewrite (xv2_nan h0 h1 K) in N. destruct N as [N _].
  destruct (xv2 l0 l1) as [|[|]|r]; discriminate N.
Qed.

Lemma fin2_of_nonneg :
  forall x0 x1 : float, xle (XFin 0) (xv2 x0 x1) = true -> xlt (xv2 x0 x1) (XInf false) = true -> fin x0.
Proof.
intros x0 x1 A B. unfold xval_2 in A, B. destruct (is_finite prec emax x0); [reflexivity|].
destruct (is_nan prec emax x0); [discriminate A|].
destruct (Bsign prec emax x0); cbn in A, B; discriminate.
Qed.

Lemma fin2_of_nonpos :
  forall x0 x1 : float, xle (xv2 x0 x1) (XFin 0) = true -> xlt (XInf true) (xv2 x0 x1) = true -> fin x0.
Proof.
intros x0 x1 A B. unfold xval_2 in A, B. destruct (is_finite prec emax x0); [reflexivity|].
destruct (is_nan prec emax x0); [discriminate A|].
destruct (Bsign prec emax x0); cbn in A, B; discriminate.
Qed.

(** * What each bound of the result is *)

Definition large2 (x0 x1 : float) : Prop :=
  fin x0 -> b2r x0 + b2r x1 = 0 \/ T <= Rabs (b2r x0 + b2r x1).

Definition LG (xl0 xl1 xu0 xu1 : float) : Prop := large2 xl0 xl1 /\ large2 xu0 xu1.

Definition QS (xl0 xl1 xu0 xu1 yl0 yl1 yu0 yu1 : float) : R -> Prop :=
  qset (xv2 xl0 xl1) (xv2 xu0 xu1) (xv2 yl0 yl1) (xv2 yu0 yu1).

Definition SM (xl0 xl1 xu0 xu1 yl0 yl1 yu0 yu1 : float) : Prop :=
  (forall z : R, QS xl0 xl1 xu0 xu1 yl0 yl1 yu0 yu1 z -> Rabs z <= H2) /\
  (forall z : R, xmember (xv2 xl0 xl1) (xv2 xu0 xu1) z -> Rabs z <= H2).

(* A lower bound z of the result for the bound lo of the exact range: canonical, at most lo, within
   A |lo| + B of lo when lo is finite and the condition Lg holds (the claim, with A and B its
   constants), and finite when lo is finite and the condition Sm holds. IeeeIntervalSqrt2.v uses
   these with its own constants. *)
Definition low_okg (A B : R) (z0 z1 : float) (lo : xreal) (Lg Sm : Prop) : Prop :=
  canonical_2 z0 z1 /\ xle (xv2 z0 z1) lo = true /\
  (forall r : R, lo = XFin r -> Lg -> fin z0 -> r - (b2r z0 + b2r z1) <= A * Rabs r + B) /\
  (forall r : R, lo = XFin r -> Sm -> fin z0).

Definition high_okg (A B : R) (z0 z1 : float) (hi : xreal) (Lg Sm : Prop) : Prop :=
  canonical_2 z0 z1 /\ xle hi (xv2 z0 z1) = true /\
  (forall r : R, hi = XFin r -> Lg -> fin z0 -> (b2r z0 + b2r z1) - r <= A * Rabs r + B) /\
  (forall r : R, hi = XFin r -> Sm -> fin z0).

Notation low_ok2 := (low_okg RELp ABSp).
Notation high_ok2 := (high_okg RELp ABSp).

Lemma low_ok2_inf : forall (A B : R) (Lg Sm : Prop), low_okg A B (neg pinf) pzero (XInf true) Lg Sm.
Proof.
intros A B Lg Sm. rewrite neg_pinf. split; [apply canonical_inf_zero|]. split; [reflexivity|].
split; intros r E; discriminate E.
Qed.

Lemma high_ok2_inf : forall (A B : R) (Lg Sm : Prop), high_okg A B pinf pzero (XInf false) Lg Sm.
Proof.
intros A B Lg Sm. split; [apply canonical_inf_zero|]. split; [reflexivity|].
split; intros r E; discriminate E.
Qed.

Lemma low_ok2_zero :
  forall (A B : R) (Lg Sm : Prop), 0 <= A -> 0 <= B -> low_okg A B pzero pzero (XFin 0) Lg Sm.
Proof.
intros A B Lg Sm R0 A0.
split; [apply (canonical_2_zero prec emax); now exists false|].
split; [rewrite xv2_pzero; cbn [xle]; apply Rle_bool_true; lra|].
split.
- intros r E _ _. injection E as E. subst r. change (b2r pzero) with 0. rewrite Rabs_R0. lra.
- intros r _ _. reflexivity.
Qed.

Lemma high_ok2_zero :
  forall (A B : R) (Lg Sm : Prop), 0 <= A -> 0 <= B -> high_okg A B pzero pzero (XFin 0) Lg Sm.
Proof.
intros A B Lg Sm R0 A0.
split; [apply (canonical_2_zero prec emax); now exists false|].
split; [rewrite xv2_pzero; cbn [xle]; apply Rle_bool_true; lra|].
split.
- intros r E _ _. injection E as E. subst r. change (b2r pzero) with 0. rewrite Rabs_R0. lra.
- intros r _ _. reflexivity.
Qed.

(* The operands of a bound: a bound of X and a bound of Y. *)
Lemma operand_of_X :
  forall xl0 xl1 xu0 xu1 n0 n1 : float, interval_nonempty_2 xl0 xl1 xu0 xu1 ->
  ((n0 = xl0 /\ n1 = xl1) \/ (n0 = xu0 /\ n1 = xu1)) ->
  canonical_2 n0 n1 /\ ~ nan n0 /\
  (fin n0 -> xmember (xv2 xl0 xl1) (xv2 xu0 xu1) (b2r n0 + b2r n1)) /\
  (LG xl0 xl1 xu0 xu1 -> large2 n0 n1).
Proof.
intros xl0 xl1 xu0 xu1 n0 n1 NX En.
destruct (nonempty2_facts _ _ _ _ NX) as [Cl [Cu [Nl Nu]]]. assert (NN := proj2 (proj2 NX)).
destruct En as [[E0 E1]|[E0 E1]]; subst n0 n1.
- split; [exact Cl|split; [exact Nl|split; [|intros [L _]; exact L]]].
  intros F0. rewrite (xval_2_fin prec emax xl0 xl1 F0) in NN |- *. exact (xmember_lower _ _ NN).
- split; [exact Cu|split; [exact Nu|split; [|intros [_ L]; exact L]]].
  intros F0. rewrite (xval_2_fin prec emax xu0 xu1 F0) in NN |- *. exact (xmember_upper _ _ NN).
Qed.

Lemma low_div_ok :
  forall xl0 xl1 xu0 xu1 yl0 yl1 yu0 yu1 n0 n1 d0 d1 : float,
  interval_nonempty_2 xl0 xl1 xu0 xu1 -> interval_nonempty_2 yl0 yl1 yu0 yu1 ->
  ((n0 = xl0 /\ n1 = xl1) \/ (n0 = xu0 /\ n1 = xu1)) ->
  ((d0 = yl0 /\ d1 = yl1) \/ (d0 = yu0 /\ d1 = yu1)) ->
  xv2 d0 d1 <> XFin 0 -> fin n0 \/ fin d0 ->
  low_ok2 (fst (low_2 n0 n1 d0 d1)) (snd (low_2 n0 n1 d0 d1)) (xdiv (xv2 n0 n1) (xv2 d0 d1))
    (LG xl0 xl1 xu0 xu1) (SM xl0 xl1 xu0 xu1 yl0 yl1 yu0 yu1).
Proof.
intros xl0 xl1 xu0 xu1 yl0 yl1 yu0 yu1 n0 n1 d0 d1 NX NY En Ed Zd F.
destruct (operand_of_X xl0 xl1 xu0 xu1 n0 n1 NX En) as [Cn [Nn [Mn Ln]]].
destruct (operand_of_X yl0 yl1 yu0 yu1 d0 d1 NY Ed) as [Cd [Nd [Md _]]].
destruct (low_2_spec n0 n1 d0 d1 Cn Cd Nn Nd Zd F) as [C1 [C2 [C3 C4]]].
destruct RELp_ABSp_nonneg as [R0 A0].
split; [exact C1|split; [exact C2|split]].
- intros r Er Lg Fz.
  destruct (finite_dec prec emax n0) as [Fn|Fn].
  + destruct (finite_dec prec emax d0) as [Fd|Fd].
    * rewrite (xval_2_fin prec emax _ _ Fn), (xval_2_fin prec emax _ _ Fd) in Er. cbn [xdiv] in Er.
      injection Er as Er. subst r. apply (C3 Fn Fd Fz). exact (Ln Lg Fn).
    * destruct (low_2_inf_den n0 n1 d0 d1 Nd Fn Fd) as [[s0 Z0] [s1 Z1]].
      destruct (operand_infinite d0 d1 Cd Nd Fd) as [s [_ Ed']].
      rewrite (xval_2_fin prec emax _ _ Fn), Ed' in Er. cbn [xdiv] in Er. injection Er as Er. subst r.
      rewrite Z0, Z1. cbn [B2R]. rewrite Rabs_R0. lra.
  + exfalso. destruct (operand_infinite n0 n1 Cn Nn Fn) as [s [_ En']]. rewrite En' in Er.
    destruct (xv2 d0 d1); cbn [xdiv] in Er; discriminate Er.
- intros r Er [W1 W2].
  destruct (finite_dec prec emax n0) as [Fn|Fn].
  + destruct (finite_dec prec emax d0) as [Fd|Fd].
    * apply (C4 Fn Fd).
      -- apply W2. exact (Mn Fn).
      -- apply W1. exists (b2r n0 + b2r n1), (b2r d0 + b2r d1).
         split; [exact (Mn Fn)|split; [split; [exact (Md Fd)|]|reflexivity]].
         intros K. apply Zd. rewrite (xval_2_fin prec emax _ _ Fd), K. reflexivity.
    * destruct (low_2_inf_den n0 n1 d0 d1 Nd Fn Fd) as [[s0 Z0] _]. rewrite Z0. reflexivity.
  + exfalso. destruct (operand_infinite n0 n1 Cn Nn Fn) as [s [_ En']]. rewrite En' in Er.
    destruct (xv2 d0 d1); cbn [xdiv] in Er; discriminate Er.
Qed.

Lemma high_div_ok :
  forall xl0 xl1 xu0 xu1 yl0 yl1 yu0 yu1 n0 n1 d0 d1 : float,
  interval_nonempty_2 xl0 xl1 xu0 xu1 -> interval_nonempty_2 yl0 yl1 yu0 yu1 ->
  ((n0 = xl0 /\ n1 = xl1) \/ (n0 = xu0 /\ n1 = xu1)) ->
  ((d0 = yl0 /\ d1 = yl1) \/ (d0 = yu0 /\ d1 = yu1)) ->
  xv2 d0 d1 <> XFin 0 -> fin n0 \/ fin d0 ->
  high_ok2 (fst (high_2 n0 n1 d0 d1)) (snd (high_2 n0 n1 d0 d1)) (xdiv (xv2 n0 n1) (xv2 d0 d1))
    (LG xl0 xl1 xu0 xu1) (SM xl0 xl1 xu0 xu1 yl0 yl1 yu0 yu1).
Proof.
intros xl0 xl1 xu0 xu1 yl0 yl1 yu0 yu1 n0 n1 d0 d1 NX NY En Ed Zd F.
destruct (operand_of_X xl0 xl1 xu0 xu1 n0 n1 NX En) as [Cn [Nn [Mn Ln]]].
destruct (operand_of_X yl0 yl1 yu0 yu1 d0 d1 NY Ed) as [Cd [Nd [Md _]]].
destruct (high_2_spec n0 n1 d0 d1 Cn Cd Nn Nd Zd F) as [C1 [C2 [C3 C4]]].
destruct RELp_ABSp_nonneg as [R0 A0].
split; [exact C1|split; [exact C2|split]].
- intros r Er Lg Fz.
  destruct (finite_dec prec emax n0) as [Fn|Fn].
  + destruct (finite_dec prec emax d0) as [Fd|Fd].
    * rewrite (xval_2_fin prec emax _ _ Fn), (xval_2_fin prec emax _ _ Fd) in Er. cbn [xdiv] in Er.
      injection Er as Er. subst r. apply (C3 Fn Fd Fz). exact (Ln Lg Fn).
    * destruct (high_2_inf_den n0 n1 d0 d1 Nd Fn Fd) as [[s0 Z0] [s1 Z1]].
      destruct (operand_infinite d0 d1 Cd Nd Fd) as [s [_ Ed']].
      rewrite (xval_2_fin prec emax _ _ Fn), Ed' in Er. cbn [xdiv] in Er. injection Er as Er. subst r.
      rewrite Z0, Z1. cbn [B2R]. rewrite Rabs_R0. lra.
  + exfalso. destruct (operand_infinite n0 n1 Cn Nn Fn) as [s [_ En']]. rewrite En' in Er.
    destruct (xv2 d0 d1); cbn [xdiv] in Er; discriminate Er.
- intros r Er [W1 W2].
  destruct (finite_dec prec emax n0) as [Fn|Fn].
  + destruct (finite_dec prec emax d0) as [Fd|Fd].
    * apply (C4 Fn Fd).
      -- apply W2. exact (Mn Fn).
      -- apply W1. exists (b2r n0 + b2r n1), (b2r d0 + b2r d1).
         split; [exact (Mn Fn)|split; [split; [exact (Md Fd)|]|reflexivity]].
         intros K. apply Zd. rewrite (xval_2_fin prec emax _ _ Fd), K. reflexivity.
    * destruct (high_2_inf_den n0 n1 d0 d1 Nd Fn Fd) as [[s0 Z0] _]. rewrite Z0. reflexivity.
  + exfalso. destruct (operand_infinite n0 n1 Cn Nn Fn) as [s [_ En']]. rewrite En' in Er.
    destruct (xv2 d0 d1); cbn [xdiv] in Er; discriminate Er.
Qed.

(** * The listing *)

Notation b_pos := (IeeeIntervalDiv1.b_pos prec emax).
Notation b_yc := (IeeeIntervalDiv1.b_yc prec emax).
Notation b_yi := (IeeeIntervalDiv1.b_yi prec emax).
Notation b_xs := (IeeeIntervalDiv1.b_xs prec emax).
Notation b_xz := (IeeeIntervalDiv1.b_xz prec emax).
Notation b_xp := (IeeeIntervalDiv1.b_xp prec emax).
Notation b_li := (IeeeIntervalDiv1.b_li prec emax).
Notation b_wh := (IeeeIntervalDiv1.b_wh prec emax).
Notation b_ok := (IeeeIntervalDiv1.b_ok prec emax).
Notation n_low := (IeeeIntervalDiv1.n_low prec emax).
Notation n_high := (IeeeIntervalDiv1.n_high prec emax).

(* The tests that choose the divisor of each bound, on the leading limbs. *)
Definition al2 (xl0 xu0 yl0 : float) : bool :=
  orb (andb (b_pos yl0) (fle pzero (n_low xl0 xu0 yl0)))
      (andb (negb (b_pos yl0)) (flt pzero (n_low xl0 xu0 yl0))).
Definition au2 (xl0 xu0 yl0 : float) : bool :=
  orb (andb (b_pos yl0) (flt pzero (n_high xl0 xu0 yl0)))
      (andb (negb (b_pos yl0)) (fle pzero (n_high xl0 xu0 yl0))).

Definition sel_low2 (xl0 xl1 xu0 xu1 yl0 yl1 yu0 yu1 : float) : float * float :=
  let p := low_2 (n_low xl0 xu0 yl0) (n_low xl1 xu1 yl0)
                 (if al2 xl0 xu0 yl0 then yu0 else yl0) (if al2 xl0 xu0 yl0 then yu1 else yl1) in
  (if negb (b_wh xl0 xu0 yl0 yu0) then
     (if negb (b_xz xl0 xu0) then
        (if negb (andb (b_yc yl0 yu0) (b_li xl0 yl0)) then fst p else neg pinf)
      else pzero)
   else neg pinf,
   if negb (b_wh xl0 xu0 yl0 yu0) then
     (if negb (b_xz xl0 xu0) then
        (if negb (andb (b_yc yl0 yu0) (b_li xl0 yl0)) then snd p else pzero)
      else pzero)
   else pzero).

Definition sel_high2 (xl0 xl1 xu0 xu1 yl0 yl1 yu0 yu1 : float) : float * float :=
  let p := high_2 (n_high xl0 xu0 yl0) (n_high xl1 xu1 yl0)
                  (if au2 xl0 xu0 yl0 then yl0 else yu0) (if au2 xl0 xu0 yl0 then yl1 else yu1) in
  (if negb (b_wh xl0 xu0 yl0 yu0) then
     (if negb (b_xz xl0 xu0) then
        (if negb (andb (b_yc yl0 yu0) (negb (b_li xl0 yl0))) then fst p else pinf)
      else pzero)
   else pinf,
   if negb (b_wh xl0 xu0 yl0 yu0) then
     (if negb (b_xz xl0 xu0) then
        (if negb (andb (b_yc yl0 yu0) (negb (b_li xl0 yl0))) then snd p else pzero)
      else pzero)
   else pzero).

Lemma interval_div_2_eq :
  forall xl0 xl1 xu0 xu1 yl0 yl1 yu0 yu1 : float,
  interval_div_2 xl0 xl1 xu0 xu1 yl0 yl1 yu0 yu1 =
  (if b_ok xl0 yl0 yu0 then fst (sel_low2 xl0 xl1 xu0 xu1 yl0 yl1 yu0 yu1) else pinf,
   if b_ok xl0 yl0 yu0 then snd (sel_low2 xl0 xl1 xu0 xu1 yl0 yl1 yu0 yu1) else pzero,
   if b_ok xl0 yl0 yu0 then fst (sel_high2 xl0 xl1 xu0 xu1 yl0 yl1 yu0 yu1) else neg pinf,
   if b_ok xl0 yl0 yu0 then snd (sel_high2 xl0 xl1 xu0 xu1 yl0 yl1 yu0 yu1) else pzero).
Proof.
intros xl0 xl1 xu0 xu1 yl0 yl1 yu0 yu1.
unfold IeeeModel.interval_div_2, sel_low2, sel_high2, low_2, high_2, al2, au2,
  IeeeIntervalDiv1.n_low, IeeeIntervalDiv1.n_high, IeeeIntervalDiv1.b_pos, wrad, oq, oqg.
cbv zeta.
repeat match goal with
       | |- context [div_2_2 ?a ?b ?c ?d] => destruct (div_2_2 a b c d); cbv beta iota
       end.
repeat match goal with
       | |- context [two_sum_ord ?a ?b] => destruct (two_sum_ord a b); cbv beta iota
       end.
reflexivity.
Qed.

(** * The bounds of the exact range, chosen as the listing chooses them *)

Section Select.
Variables xl0 xl1 xu0 xu1 yl0 yl1 yu0 yu1 : float.
Hypothesis NX2 : interval_nonempty_2 xl0 xl1 xu0 xu1.
Hypothesis NY2 : interval_nonempty_2 yl0 yl1 yu0 yu1.
Hypothesis NZ : ~ (xv2 yl0 yl1 = XFin 0 /\ xv2 yu0 yu1 = XFin 0).

Let Fx : canonical_2 xl0 xl1 /\ canonical_2 xu0 xu1 /\ ~ nan xl0 /\ ~ nan xu0.
Proof. exact (nonempty2_facts _ _ _ _ NX2). Qed.
Let Fy : canonical_2 yl0 yl1 /\ canonical_2 yu0 yu1 /\ ~ nan yl0 /\ ~ nan yu0.
Proof. exact (nonempty2_facts _ _ _ _ NY2). Qed.

Lemma sp_pos : b_pos yl0 = xle (XFin 0) (xv2 yl0 yl1).
Proof. destruct Fy as [C [_ [N _]]]. exact (cmp_le_0x _ _ C N). Qed.
Lemma sp_xp : b_xp xl0 = xle (XFin 0) (xv2 xl0 xl1).
Proof. destruct Fx as [C [_ [N _]]]. exact (cmp_le_0x _ _ C N). Qed.
Lemma sp_le_xl : fle pzero xl0 = xle (XFin 0) (xv2 xl0 xl1).
Proof. destruct Fx as [C [_ [N _]]]. exact (cmp_le_0x _ _ C N). Qed.
Lemma sp_lt_xu : flt pzero xu0 = xlt (XFin 0) (xv2 xu0 xu1).
Proof. destruct Fx as [_ [C [_ N]]]. exact (cmp_lt_0x _ _ C N). Qed.
Lemma sp_yc : b_yc yl0 yu0 = andb (xle (xv2 yl0 yl1) (XFin 0)) (xle (XFin 0) (xv2 yu0 yu1)).
Proof.
destruct Fy as [C [C' [N N']]]. unfold IeeeIntervalDiv1.b_yc.
rewrite (cmp_le_x0 _ _ C N), (cmp_le_0x _ _ C' N'). reflexivity.
Qed.
Lemma sp_yi : b_yi yl0 yu0 = andb (xlt (xv2 yl0 yl1) (XFin 0)) (xlt (XFin 0) (xv2 yu0 yu1)).
Proof.
destruct Fy as [C [C' [N N']]]. unfold IeeeIntervalDiv1.b_yi.
rewrite (cmp_lt_x0 _ _ C N), (cmp_lt_0x _ _ C' N'). reflexivity.
Qed.
Lemma sp_xs : b_xs xl0 xu0 = andb (xlt (xv2 xl0 xl1) (XFin 0)) (xlt (XFin 0) (xv2 xu0 xu1)).
Proof.
destruct Fx as [C [C' [N N']]]. unfold IeeeIntervalDiv1.b_xs.
rewrite (cmp_lt_x0 _ _ C N), (cmp_lt_0x _ _ C' N'). reflexivity.
Qed.
Lemma sp_xz : b_xz xl0 xu0 = andb (xeq (xv2 xl0 xl1) (XFin 0)) (xeq (xv2 xu0 xu1) (XFin 0)).
Proof.
destruct Fx as [C [C' [N N']]]. unfold IeeeIntervalDiv1.b_xz.
rewrite (cmp_eq_x0 _ _ C N), (cmp_eq_x0 _ _ C' N'). reflexivity.
Qed.

(* The lower bound of the result, for nonempty operands with Y not [0, 0]. *)
Lemma sel_low2_spec :
  exists lo : xreal, range_lower (QS xl0 xl1 xu0 xu1 yl0 yl1 yu0 yu1) lo /\
    low_ok2 (fst (sel_low2 xl0 xl1 xu0 xu1 yl0 yl1 yu0 yu1))
            (snd (sel_low2 xl0 xl1 xu0 xu1 yl0 yl1 yu0 yu1)) lo
            (LG xl0 xl1 xu0 xu1) (SM xl0 xl1 xu0 xu1 yl0 yl1 yu0 yu1).
Proof.
assert (NX := proj2 (proj2 NX2)). assert (NY := proj2 (proj2 NY2)).
destruct (nonempty_facts _ _ NX) as [Na [Nb [Lab [Ua Lb]]]].
destruct (nonempty_facts _ _ NY) as [Nc [Nd [Lcd [Uc Ld]]]].
assert (Inf := low_ok2_inf RELp ABSp (LG xl0 xl1 xu0 xu1) (SM xl0 xl1 xu0 xu1 yl0 yl1 yu0 yu1)).
assert (Div : forall n0 n1 d0 d1 : float, ((n0 = xl0 /\ n1 = xl1) \/ (n0 = xu0 /\ n1 = xu1)) ->
              ((d0 = yl0 /\ d1 = yl1) \/ (d0 = yu0 /\ d1 = yu1)) ->
              xv2 d0 d1 <> XFin 0 -> fin n0 \/ fin d0 ->
              low_ok2 (fst (low_2 n0 n1 d0 d1)) (snd (low_2 n0 n1 d0 d1)) (xdiv (xv2 n0 n1) (xv2 d0 d1))
                (LG xl0 xl1 xu0 xu1) (SM xl0 xl1 xu0 xu1 yl0 yl1 yu0 yu1)).
{ intros n0 n1 d0 d1 En Ed Zd F.
  exact (low_div_ok xl0 xl1 xu0 xu1 yl0 yl1 yu0 yu1 n0 n1 d0 d1 NX2 NY2 En Ed Zd F). }
unfold sel_low2. cbn [fst snd].
destruct (b_wh xl0 xu0 yl0 yu0) eqn:WH; cbn [negb].
- (* the whole line *)
  exists (XInf true). split; [|exact Inf]. apply range_lower_minf.
  unfold IeeeIntervalDiv1.b_wh in WH. rewrite sp_yc, sp_xs, sp_yi, sp_xz in WH.
  apply andb_true_iff in WH. destruct WH as [Yc WH]. apply andb_true_iff in Yc. destruct Yc as [C D].
  apply andb_true_iff in WH. destruct WH as [Wa Xz]. apply negb_true_iff in Xz.
  apply orb_true_iff in Wa. destruct Wa as [Xs|Yi].
  + apply andb_true_iff in Xs. destruct Xs as [A B].
    destruct (xlt (XFin 0) (xv2 yu0 yu1)) eqn:Dp.
    * exact (below_neg_pos _ _ _ _ NX A C Dp).
    * apply xlt_0_false in Dp; [|exact Nd].
      exact (below_pos_neg _ _ _ _ NX B (neg_divisor _ _ NY Dp NZ) D).
  + apply andb_true_iff in Yi. destruct Yi as [C' D'].
    destruct (xlt (XFin 0) (xv2 xu0 xu1)) eqn:B.
    * exact (below_pos_neg _ _ _ _ NX B C' D).
    * apply xlt_0_false in B; [|exact Nb].
      assert (A : xlt (xv2 xl0 xl1) (XFin 0) = true).
      { apply (not_zero_neg _ _ NX B). intros [E1 E2]. rewrite E1, E2 in Xz. cbn [xeq] in Xz.
        rewrite Req_bool_true in Xz by reflexivity. discriminate Xz. }
      exact (below_neg_pos _ _ _ _ NX A C D').
- destruct (b_xz xl0 xu0) eqn:XZ; cbn [negb].
  + (* X = [0, 0] *)
    rewrite sp_xz in XZ. apply andb_true_iff in XZ. destruct XZ as [E1 E2].
    apply xeq_0_true in E1. apply xeq_0_true in E2.
    exists (XFin 0). split.
    * unfold QS. rewrite E1, E2. exact (proj1 (range_zero _ _ (nonzero_member _ _ NY NZ))).
    * apply low_ok2_zero; apply RELp_ABSp_nonneg.
  + assert (XZ' : ~ (xv2 xl0 xl1 = XFin 0 /\ xv2 xu0 xu1 = XFin 0)).
    { intros [E1 E2]. rewrite sp_xz, E1, E2 in XZ. cbn [xeq] in XZ.
      rewrite Req_bool_true in XZ by reflexivity. discriminate XZ. }
    destruct (andb (b_yc yl0 yu0) (b_li xl0 yl0)) eqn:SL; cbn [negb].
    * (* a half-line below *)
      exists (XInf true). split; [|exact Inf]. apply range_lower_minf.
      unfold IeeeIntervalDiv1.b_li in SL. rewrite sp_yc, sp_xp, sp_pos in SL.
      apply andb_true_iff in SL. destruct SL as [Yc Li]. apply andb_true_iff in Yc. destruct Yc as [C D].
      apply orb_true_iff in Li. destruct Li as [Li|Li]; apply andb_true_iff in Li; destruct Li as [Xp Pn].
      -- apply negb_true_iff in Pn. apply xle_0_false in Pn; [|exact Nc].
         exact (below_pos_neg _ _ _ _ NX (not_zero_pos _ _ NX Xp XZ') Pn D).
      -- apply negb_true_iff in Xp. apply xle_0_false in Xp; [|exact Na].
         exact (below_neg_pos _ _ _ _ NX Xp C (pos_divisor _ _ NY Pn NZ)).
    * unfold al2, IeeeIntervalDiv1.n_low.
      destruct (b_pos yl0) eqn:Pos; cbn [negb andb orb].
      -- (* divisor at least 0 *)
         assert (PosX : xle (XFin 0) (xv2 yl0 yl1) = true) by (rewrite <- sp_pos; exact Pos).
         assert (D := pos_divisor _ _ NY PosX NZ).
         destruct (fle pzero xl0) eqn:Xp; cbn [orb].
         ++ rewrite sp_le_xl in Xp.
            exists (xdiv (xv2 xl0 xl1) (xv2 yu0 yu1)). split.
            ** exact (range_lower_A _ _ _ _ NX NY Xp PosX D).
            ** apply Div; [left; split; reflexivity|right; split; reflexivity|exact (xlt_ne_0_r _ D)|left].
               exact (fin2_of_nonneg xl0 xl1 Xp Ua).
         ++ assert (Yc : b_yc yl0 yu0 = false).
            { unfold IeeeIntervalDiv1.b_li, IeeeIntervalDiv1.b_xp in SL. rewrite Pos, Xp in SL.
              cbn [negb andb orb] in SL. rewrite andb_true_r in SL. exact SL. }
            rewrite sp_yc in Yc.
            assert (C := yc_false_pos _ _ NY PosX Yc).
            rewrite sp_le_xl in Xp. apply xle_0_false in Xp; [|exact Na].
            exists (xdiv (xv2 xl0 xl1) (xv2 yl0 yl1)). split.
            ** exact (range_lower_B _ _ _ _ NX NY Xp C).
            ** apply Div; [left; split; reflexivity|left; split; reflexivity|exact (xlt_ne_0_r _ C)|right].
               exact (fin2_of_nonneg yl0 yl1 (xlt_xle _ _ C) Uc).
      -- (* divisor below 0 *)
         assert (PosX : xle (XFin 0) (xv2 yl0 yl1) = false) by (rewrite <- sp_pos; exact Pos).
         apply xle_0_false in PosX; [|exact Nc].
         assert (D0 : xle (xv2 yu0 yu1) (XFin 0) = true).
         { destruct (xle (xv2 yu0 yu1) (XFin 0)) eqn:K; [reflexivity|]. exfalso.
           apply xle_0_false_r in K; [|exact Nd].
           unfold IeeeIntervalDiv1.b_wh in WH. rewrite XZ, sp_yc, sp_yi in WH.
           rewrite (xlt_xle _ _ PosX), (xlt_xle _ _ K), PosX, K in WH.
           cbn [andb negb] in WH. rewrite orb_true_r in WH. cbn [andb] in WH. discriminate WH. }
         destruct (flt pzero xu0) eqn:B; cbn [orb].
         ++ (* b > 0: the divisor yu, and d < 0 *)
            rewrite sp_lt_xu in B.
            assert (Dn : xlt (xv2 yu0 yu1) (XFin 0) = true).
            { destruct (xlt (xv2 yu0 yu1) (XFin 0)) eqn:K; [reflexivity|]. exfalso.
              apply xlt_0_false_r in K; [|exact Nd].
              assert (Yc : b_yc yl0 yu0 = true) by (rewrite sp_yc, (xlt_xle _ _ PosX), K; reflexivity).
              unfold IeeeIntervalDiv1.b_li in SL. rewrite Yc, Pos in SL. cbn [negb andb orb] in SL.
              rewrite andb_true_r, andb_false_r, orb_false_r in SL.
              rewrite sp_xp in SL. apply xle_0_false in SL; [|exact Na].
              unfold IeeeIntervalDiv1.b_wh in WH. rewrite Yc, XZ, sp_xs, SL, B in WH.
              cbn [andb orb negb] in WH. discriminate WH. }
            exists (xdiv (xv2 xu0 xu1) (xv2 yu0 yu1)). split.
            ** exact (range_lower_neg_B _ _ _ _ NX NY B Dn).
            ** apply Div; [right; split; reflexivity|right; split; reflexivity|exact (xlt_ne_0_l _ Dn)|right].
               exact (fin2_of_nonpos yu0 yu1 (xlt_xle _ _ Dn) Ld).
         ++ (* b <= 0: the divisor yl *)
            rewrite sp_lt_xu in B. apply xlt_0_false in B; [|exact Nb].
            exists (xdiv (xv2 xu0 xu1) (xv2 yl0 yl1)). split.
            ** exact (range_lower_neg_A _ _ _ _ NX NY B D0 PosX).
            ** apply Div; [right; split; reflexivity|left; split; reflexivity|exact (xlt_ne_0_l _ PosX)|left].
               exact (fin2_of_nonpos xu0 xu1 B Lb).
Qed.

(* The upper bound of the result, for nonempty operands with Y not [0, 0]. *)
Lemma sel_high2_spec :
  exists hi : xreal, range_upper (QS xl0 xl1 xu0 xu1 yl0 yl1 yu0 yu1) hi /\
    high_ok2 (fst (sel_high2 xl0 xl1 xu0 xu1 yl0 yl1 yu0 yu1))
             (snd (sel_high2 xl0 xl1 xu0 xu1 yl0 yl1 yu0 yu1)) hi
             (LG xl0 xl1 xu0 xu1) (SM xl0 xl1 xu0 xu1 yl0 yl1 yu0 yu1).
Proof.
assert (NX := proj2 (proj2 NX2)). assert (NY := proj2 (proj2 NY2)).
destruct (nonempty_facts _ _ NX) as [Na [Nb [Lab [Ua Lb]]]].
destruct (nonempty_facts _ _ NY) as [Nc [Nd [Lcd [Uc Ld]]]].
assert (Inf := high_ok2_inf RELp ABSp (LG xl0 xl1 xu0 xu1) (SM xl0 xl1 xu0 xu1 yl0 yl1 yu0 yu1)).
assert (Div : forall n0 n1 d0 d1 : float, ((n0 = xl0 /\ n1 = xl1) \/ (n0 = xu0 /\ n1 = xu1)) ->
              ((d0 = yl0 /\ d1 = yl1) \/ (d0 = yu0 /\ d1 = yu1)) ->
              xv2 d0 d1 <> XFin 0 -> fin n0 \/ fin d0 ->
              high_ok2 (fst (high_2 n0 n1 d0 d1)) (snd (high_2 n0 n1 d0 d1)) (xdiv (xv2 n0 n1) (xv2 d0 d1))
                (LG xl0 xl1 xu0 xu1) (SM xl0 xl1 xu0 xu1 yl0 yl1 yu0 yu1)).
{ intros n0 n1 d0 d1 En Ed Zd F.
  exact (high_div_ok xl0 xl1 xu0 xu1 yl0 yl1 yu0 yu1 n0 n1 d0 d1 NX2 NY2 En Ed Zd F). }
unfold sel_high2. cbn [fst snd].
destruct (b_wh xl0 xu0 yl0 yu0) eqn:WH; cbn [negb].
- (* the whole line *)
  exists (XInf false). split; [|exact Inf]. apply range_upper_pinf.
  unfold IeeeIntervalDiv1.b_wh in WH. rewrite sp_yc, sp_xs, sp_yi, sp_xz in WH.
  apply andb_true_iff in WH. destruct WH as [Yc WH]. apply andb_true_iff in Yc. destruct Yc as [C D].
  apply andb_true_iff in WH. destruct WH as [Wa Xz]. apply negb_true_iff in Xz.
  apply orb_true_iff in Wa. destruct Wa as [Xs|Yi].
  + apply andb_true_iff in Xs. destruct Xs as [A B].
    destruct (xlt (XFin 0) (xv2 yu0 yu1)) eqn:Dp.
    * exact (above_pos_pos _ _ _ _ NX B C Dp).
    * apply xlt_0_false in Dp; [|exact Nd].
      exact (above_neg_neg _ _ _ _ NX A (neg_divisor _ _ NY Dp NZ) D).
  + apply andb_true_iff in Yi. destruct Yi as [C' D'].
    destruct (xlt (XFin 0) (xv2 xu0 xu1)) eqn:B.
    * exact (above_pos_pos _ _ _ _ NX B C D').
    * apply xlt_0_false in B; [|exact Nb].
      assert (A : xlt (xv2 xl0 xl1) (XFin 0) = true).
      { apply (not_zero_neg _ _ NX B). intros [E1 E2]. rewrite E1, E2 in Xz. cbn [xeq] in Xz.
        rewrite Req_bool_true in Xz by reflexivity. discriminate Xz. }
      exact (above_neg_neg _ _ _ _ NX A C' D).
- destruct (b_xz xl0 xu0) eqn:XZ; cbn [negb].
  + (* X = [0, 0] *)
    rewrite sp_xz in XZ. apply andb_true_iff in XZ. destruct XZ as [E1 E2].
    apply xeq_0_true in E1. apply xeq_0_true in E2.
    exists (XFin 0). split.
    * unfold QS. rewrite E1, E2. exact (proj2 (range_zero _ _ (nonzero_member _ _ NY NZ))).
    * apply high_ok2_zero; apply RELp_ABSp_nonneg.
  + assert (XZ' : ~ (xv2 xl0 xl1 = XFin 0 /\ xv2 xu0 xu1 = XFin 0)).
    { intros [E1 E2]. rewrite sp_xz, E1, E2 in XZ. cbn [xeq] in XZ.
      rewrite Req_bool_true in XZ by reflexivity. discriminate XZ. }
    destruct (andb (b_yc yl0 yu0) (negb (b_li xl0 yl0))) eqn:SV; cbn [negb].
    * (* a half-line above *)
      exists (XInf false). split; [|exact Inf]. apply range_upper_pinf.
      unfold IeeeIntervalDiv1.b_li in SV. apply andb_true_iff in SV. destruct SV as [Yc Li].
      apply negb_true_iff in Li. rewrite sp_yc in Yc.
      apply andb_true_iff in Yc. destruct Yc as [C D].
      apply orb_false_iff in Li. destruct Li as [L1 L2].
      destruct (b_pos yl0) eqn:Pos.
      -- (* c = 0 < d, and then a >= 0 *)
         assert (PosX : xle (XFin 0) (xv2 yl0 yl1) = true) by (rewrite <- sp_pos; exact Pos).
         rewrite andb_true_r in L2. apply negb_false_iff in L2. rewrite sp_xp in L2.
         exact (above_pos_pos _ _ _ _ NX (not_zero_pos _ _ NX L2 XZ') C (pos_divisor _ _ NY PosX NZ)).
      -- (* c < 0 <= d, and then a < 0 *)
         assert (PosX : xle (XFin 0) (xv2 yl0 yl1) = false) by (rewrite <- sp_pos; exact Pos).
         apply xle_0_false in PosX; [|exact Nc].
         cbn [negb] in L1. rewrite andb_true_r, sp_xp in L1. apply xle_0_false in L1; [|exact Na].
         exact (above_neg_neg _ _ _ _ NX L1 PosX D).
    * unfold au2, IeeeIntervalDiv1.n_high.
      destruct (b_pos yl0) eqn:Pos; cbn [negb andb orb].
      -- (* divisor at least 0 *)
         assert (PosX : xle (XFin 0) (xv2 yl0 yl1) = true) by (rewrite <- sp_pos; exact Pos).
         assert (D := pos_divisor _ _ NY PosX NZ).
         destruct (flt pzero xu0) eqn:B; cbn [orb].
         ++ (* b > 0: the divisor yl, and c > 0 *)
            rewrite sp_lt_xu in B.
            assert (C : xlt (XFin 0) (xv2 yl0 yl1) = true).
            { destruct (xle (xv2 yl0 yl1) (XFin 0)) eqn:K; [|exact (xle_0_false_r _ Nc K)]. exfalso.
              assert (Yc : b_yc yl0 yu0 = true) by (rewrite sp_yc, K, (xlt_xle _ _ D); reflexivity).
              unfold IeeeIntervalDiv1.b_li in SV. rewrite Yc, Pos in SV. cbn [negb andb orb] in SV.
              rewrite andb_false_r, andb_true_r in SV. cbn [orb] in SV. rewrite negb_involutive in SV.
              rewrite sp_xp in SV. apply xle_0_false in SV; [|exact Na].
              unfold IeeeIntervalDiv1.b_wh in WH. rewrite Yc, XZ, sp_xs, SV, B in WH.
              cbn [andb orb negb] in WH. discriminate WH. }
            exists (xdiv (xv2 xu0 xu1) (xv2 yl0 yl1)). split.
            ** exact (range_upper_pos_B _ _ _ _ NX NY B C).
            ** apply Div; [right; split; reflexivity|left; split; reflexivity|exact (xlt_ne_0_r _ C)|right].
               exact (fin2_of_nonneg yl0 yl1 (xlt_xle _ _ C) Uc).
         ++ (* b <= 0: the divisor yu *)
            rewrite sp_lt_xu in B. apply xlt_0_false in B; [|exact Nb].
            exists (xdiv (xv2 xu0 xu1) (xv2 yu0 yu1)). split.
            ** exact (range_upper_pos_A _ _ _ _ NX NY B PosX D).
            ** apply Div; [right; split; reflexivity|right; split; reflexivity|exact (xlt_ne_0_r _ D)|left].
               exact (fin2_of_nonpos xu0 xu1 B Lb).
      -- (* divisor below 0 *)
         assert (PosX : xle (XFin 0) (xv2 yl0 yl1) = false) by (rewrite <- sp_pos; exact Pos).
         apply xle_0_false in PosX; [|exact Nc].
         assert (D0 : xle (xv2 yu0 yu1) (XFin 0) = true).
         { destruct (xle (xv2 yu0 yu1) (XFin 0)) eqn:K; [reflexivity|]. exfalso.
           apply xle_0_false_r in K; [|exact Nd].
           unfold IeeeIntervalDiv1.b_wh in WH. rewrite XZ, sp_yc, sp_yi in WH.
           rewrite (xlt_xle _ _ PosX), (xlt_xle _ _ K), PosX, K in WH.
           cbn [andb negb] in WH. rewrite orb_true_r in WH. cbn [andb] in WH. discriminate WH. }
         destruct (fle pzero xl0) eqn:Xp.
         ++ (* a >= 0: the divisor yl *)
            rewrite sp_le_xl in Xp.
            exists (xdiv (xv2 xl0 xl1) (xv2 yl0 yl1)). split.
            ** exact (range_upper_neg_A _ _ _ _ NX NY Xp D0 PosX).
            ** apply Div; [left; split; reflexivity|left; split; reflexivity|exact (xlt_ne_0_l _ PosX)|left].
               exact (fin2_of_nonneg xl0 xl1 Xp Ua).
         ++ (* a < 0: the divisor yu, and d < 0 *)
            assert (Dn : xlt (xv2 yu0 yu1) (XFin 0) = true).
            { destruct (xlt (xv2 yu0 yu1) (XFin 0)) eqn:K; [reflexivity|]. exfalso.
              apply xlt_0_false_r in K; [|exact Nd].
              assert (Yc : b_yc yl0 yu0 = true) by (rewrite sp_yc, (xlt_xle _ _ PosX), K; reflexivity).
              unfold IeeeIntervalDiv1.b_li, IeeeIntervalDiv1.b_xp in SV. rewrite Yc, Pos, Xp in SV.
              cbn [negb andb orb] in SV. discriminate SV. }
            rewrite sp_le_xl in Xp. apply xle_0_false in Xp; [|exact Na].
            exists (xdiv (xv2 xl0 xl1) (xv2 yu0 yu1)). split.
            ** exact (range_upper_neg_B _ _ _ _ NX NY Xp Dn).
            ** apply Div; [left; split; reflexivity|right; split; reflexivity|exact (xlt_ne_0_l _ Dn)|right].
               exact (fin2_of_nonpos yu0 yu1 (xlt_xle _ _ Dn) Ld).
Qed.

End Select.

(** * From the bounds of the exact range to the claims I1 to I5 *)

Lemma xle_ninf2 : forall v : xreal, xle v (XInf true) = true -> v = XInf true.
Proof. intros [|[|]|r] K; cbn [xle] in K; try discriminate K; reflexivity. Qed.

Lemma xle_pinf2 : forall v : xreal, xle (XInf false) v = true -> v = XInf false.
Proof. intros [|[|]|r] K; cbn [xle] in K; try discriminate K; reflexivity. Qed.

Lemma result_of_range_g :
  forall (A B : R) (S : R -> Prop) (Lg Sm : Prop) (zl0 zl1 zu0 zu1 : float),
  ((forall z : R, ~ S z) -> interval_empty_2 zl0 zl1 zu0 zu1) ->
  ((exists z : R, S z) -> exists lo hi : xreal,
     range_lower S lo /\ range_upper S hi /\ low_okg A B zl0 zl1 lo Lg Sm /\ high_okg A B zu0 zu1 hi Lg Sm) ->
  interval_2 zl0 zl1 zu0 zu1 /\
  (interval_empty_2 zl0 zl1 zu0 zu1 <-> forall z : R, ~ S z) /\
  (forall z : R, S z -> in_interval_2 zl0 zl1 zu0 zu1 z) /\
  (forall lo hi : R, range_lower S (XFin lo) -> range_upper S (XFin hi) -> Lg ->
     interval_bounded_2 zl0 zl1 zu0 zu1 ->
     lo - (b2r zl0 + b2r zl1) <= A * Rabs lo + B /\
     (b2r zu0 + b2r zu1) - hi <= A * Rabs hi + B) /\
  ((exists z : R, S z) ->
     (range_lower S (XInf true) -> xv2 zl0 zl1 = XInf true) /\
     (range_upper S (XInf false) -> xv2 zu0 zu1 = XInf false)) /\
  ((exists z : R, S z) -> (forall z : R, S z -> Rabs z <= H2) -> Sm ->
     interval_bounded_2 zl0 zl1 zu0 zu1).
Proof.
intros A B S Lg Sm zl0 zl1 zu0 zu1 Emp Rng.
destruct (classic (exists z : R, S z)) as [Ne|Em].
2: { assert (Em' : forall z : R, ~ S z) by (intros z Hz; apply Em; now exists z).
     assert (E := Emp Em').
     split; [now left|].
     split; [split; [intros _; exact Em'|intros _; exact E]|].
     split; [intros z Hz; elim (Em' z Hz)|].
     split.
     { intros lo hi Lo. exfalso.
       destruct (proj2 Lo (lo + 1) ltac:(cbn [xlt]; apply Rlt_bool_true; lra)) as [z [Sz _]].
       exact (Em' z Sz). }
     split; intros K; elim (Em K). }
destruct (Rng Ne) as [lo [hi [Lo [Hi [Ol Oh]]]]].
destruct Ol as [Cl [Ll [Tl Fl]]]. destruct Oh as [Ch [Lh [Th Fh]]].
destruct Ne as [z0 S0].
assert (Cont : forall z : R, S z -> in_interval_2 zl0 zl1 zu0 zu1 z).
{ intros z Sz. unfold in_interval_2, xmember. split.
  - apply xle_trans with lo; [exact Ll|exact (proj1 Lo z Sz)].
  - apply xle_trans with hi; [exact (proj1 Hi z Sz)|exact Lh]. }
assert (NZ := xmember_nonempty _ _ _ (Cont z0 S0)).
assert (NE : ~ interval_empty_2 zl0 zl1 zu0 zu1).
{ intros [E0 _]. assert (K := Cont z0 S0). unfold in_interval_2, xmember in K. rewrite E0 in K.
  destruct K as [K _]. discriminate K. }
split; [right; split; [exact Cl|split; [exact Ch|exact NZ]]|].
split; [split; [intros E; elim (NE E)|intros K; elim (K z0 S0)]|].
split; [exact Cont|].
split.
{ intros a b La Hb G [Fz0 Fz1]. split.
  - exact (Tl a (range_lower_unique S lo (XFin a) (ex_intro _ z0 S0) Lo La) G Fz0).
  - exact (Th b (range_upper_unique S hi (XFin b) (ex_intro _ z0 S0) Hi Hb) G Fz1). }
split.
{ intros _. split.
  - intros L. assert (E := range_lower_unique S lo (XInf true) (ex_intro _ z0 S0) Lo L).
    rewrite E in Ll. exact (xle_ninf2 _ Ll).
  - intros H. assert (E := range_upper_unique S hi (XInf false) (ex_intro _ z0 S0) Hi H).
    rewrite E in Lh. exact (xle_pinf2 _ Lh). }
intros _ W Smh. assert (H0 : 0 < H2) by apply bpow_gt_0.
split.
- destruct lo as [|[|]|r].
  + assert (K := proj1 Lo z0 S0). discriminate K.
  + exfalso. destruct (proj2 Lo (- H2 - 1) eq_refl) as [z [Sz Lz]].
    generalize (W z Sz). intros K. apply Rabs_le_inv in K. lra.
  + assert (K := proj1 Lo z0 S0). discriminate K.
  + exact (Fl r eq_refl Smh).
- destruct hi as [|[|]|r].
  + assert (K := proj1 Hi z0 S0). discriminate K.
  + assert (K := proj1 Hi z0 S0). discriminate K.
  + exfalso. destruct (proj2 Hi (H2 + 1) eq_refl) as [z [Sz Lz]].
    generalize (W z Sz). intros K. apply Rabs_le_inv in K. lra.
  + exact (Fh r eq_refl Smh).
Qed.

(* The kernel on canonical operands: the claims I1 to I5 with the exact range of the quotient. *)
Lemma interval_div_2_all :
  forall xl0 xl1 xu0 xu1 yl0 yl1 yu0 yu1 : float,
  interval_2 xl0 xl1 xu0 xu1 -> interval_2 yl0 yl1 yu0 yu1 ->
  let '(zl0, zl1, zu0, zu1) := interval_div_2 xl0 xl1 xu0 xu1 yl0 yl1 yu0 yu1 in
  interval_2 zl0 zl1 zu0 zu1 /\
  (interval_empty_2 zl0 zl1 zu0 zu1 <-> forall z : R, ~ QS xl0 xl1 xu0 xu1 yl0 yl1 yu0 yu1 z) /\
  (forall z : R, QS xl0 xl1 xu0 xu1 yl0 yl1 yu0 yu1 z -> in_interval_2 zl0 zl1 zu0 zu1 z) /\
  (forall lo hi : R, range_lower (QS xl0 xl1 xu0 xu1 yl0 yl1 yu0 yu1) (XFin lo) ->
     range_upper (QS xl0 xl1 xu0 xu1 yl0 yl1 yu0 yu1) (XFin hi) -> LG xl0 xl1 xu0 xu1 ->
     interval_bounded_2 zl0 zl1 zu0 zu1 ->
     lo - (b2r zl0 + b2r zl1) <= RELp * Rabs lo + ABSp /\
     (b2r zu0 + b2r zu1) - hi <= RELp * Rabs hi + ABSp) /\
  ((exists z : R, QS xl0 xl1 xu0 xu1 yl0 yl1 yu0 yu1 z) ->
     (range_lower (QS xl0 xl1 xu0 xu1 yl0 yl1 yu0 yu1) (XInf true) -> xv2 zl0 zl1 = XInf true) /\
     (range_upper (QS xl0 xl1 xu0 xu1 yl0 yl1 yu0 yu1) (XInf false) -> xv2 zu0 zu1 = XInf false)) /\
  ((exists z : R, QS xl0 xl1 xu0 xu1 yl0 yl1 yu0 yu1 z) ->
     (forall z : R, QS xl0 xl1 xu0 xu1 yl0 yl1 yu0 yu1 z -> Rabs z <= H2) ->
     SM xl0 xl1 xu0 xu1 yl0 yl1 yu0 yu1 -> interval_bounded_2 zl0 zl1 zu0 zu1).
Proof.
intros xl0 xl1 xu0 xu1 yl0 yl1 yu0 yu1 IX IY. rewrite interval_div_2_eq. cbv beta iota.
apply (result_of_range_g RELp ABSp (QS xl0 xl1 xu0 xu1 yl0 yl1 yu0 yu1) (LG xl0 xl1 xu0 xu1)
         (SM xl0 xl1 xu0 xu1 yl0 yl1 yu0 yu1)).
- intros E.
  assert (K : b_ok xl0 yl0 yu0 = false).
  { destruct (b_ok xl0 yl0 yu0) eqn:K; [|reflexivity]. exfalso.
    unfold IeeeIntervalDiv1.b_ok in K. apply andb_true_iff in K. destruct K as [K Z].
    apply andb_true_iff in K. destruct K as [Kx Ky]. apply negb_true_iff in Z.
    assert (NX : interval_nonempty_2 xl0 xl1 xu0 xu1).
    { destruct IX as [[E1 _]|NX]; [|exact NX]. rewrite E1 in Kx. elim (diff_false_true Kx). }
    assert (NY : interval_nonempty_2 yl0 yl1 yu0 yu1).
    { destruct IY as [[E1 _]|NY]; [|exact NY]. rewrite E1 in Ky. elim (diff_false_true Ky). }
    destruct (nonempty2_facts _ _ _ _ NY) as [Cyl [Cyu [Nyl Nyu]]].
    rewrite (cmp_eq_x0 _ _ Cyl Nyl), (cmp_eq_x0 _ _ Cyu Nyu) in Z.
    assert (NZ : ~ (xv2 yl0 yl1 = XFin 0 /\ xv2 yu0 yu1 = XFin 0)).
    { intros [E1 E2]. rewrite E1, E2 in Z. cbn [xeq] in Z.
      rewrite Req_bool_true in Z by reflexivity. discriminate Z. }
    destruct (xnonempty_member _ _ (proj2 (proj2 NX))) as [x Hx].
    destruct (nonzero_member _ _ (proj2 (proj2 NY)) NZ) as [y [Hy Zy]].
    apply (E (x / y)). exists x, y.
    split; [exact Hx|split; [split; [exact Hy|exact Zy]|reflexivity]]. }
  rewrite K. split; [reflexivity|split; [now exists false|split; [reflexivity|now exists false]]].
- intros [z [x [y [Hx [[Hy Zy] Ez]]]]].
  assert (NX : interval_nonempty_2 xl0 xl1 xu0 xu1).
  { destruct IX as [[E1 _]|NX]; [|exact NX]. exfalso. rewrite E1 in Hx. destruct Hx as [K _].
    discriminate K. }
  assert (NY : interval_nonempty_2 yl0 yl1 yu0 yu1).
  { destruct IY as [[E1 _]|NY]; [|exact NY]. exfalso. rewrite E1 in Hy. destruct Hy as [K _].
    discriminate K. }
  assert (NZ : ~ (xv2 yl0 yl1 = XFin 0 /\ xv2 yu0 yu1 = XFin 0)).
  { intros [E1 E2]. rewrite E1, E2 in Hy. destruct Hy as [H1 H2']. cbn [xle] in H1, H2'.
    apply Rle_bool_inv in H1. apply Rle_bool_inv in H2'. apply Zy. lra. }
  assert (K : b_ok xl0 yl0 yu0 = true).
  { unfold IeeeIntervalDiv1.b_ok.
    destruct (nonempty2_facts _ _ _ _ NX) as [Cxl [_ [Nxl _]]].
    destruct (nonempty2_facts _ _ _ _ NY) as [Cyl [Cyu [Nyl Nyu]]].
    destruct (nonempty_facts _ _ (proj2 (proj2 NX))) as [_ [_ [_ [Ux _]]]].
    destruct (nonempty_facts _ _ (proj2 (proj2 NY))) as [_ [_ [_ [Uy _]]]].
    rewrite (cmp_lt_xinf _ _ Cxl Nxl), (cmp_lt_xinf _ _ Cyl Nyl), Ux, Uy,
            (cmp_eq_x0 _ _ Cyl Nyl), (cmp_eq_x0 _ _ Cyu Nyu).
    destruct (xeq (xv2 yl0 yl1) (XFin 0)) eqn:E1; [|reflexivity].
    destruct (xeq (xv2 yu0 yu1) (XFin 0)) eqn:E2; [|reflexivity].
    exfalso. apply NZ. split; apply xeq_0_true; assumption. }
  rewrite K. cbv iota.
  destruct (sel_low2_spec xl0 xl1 xu0 xu1 yl0 yl1 yu0 yu1 NX NY NZ) as [lo [Lo Ol]].
  destruct (sel_high2_spec xl0 xl1 xu0 xu1 yl0 yl1 yu0 yu1 NX NY NZ) as [hi [Hi Oh]].
  exists lo, hi. split; [exact Lo|split; [exact Hi|split; [exact Ol|exact Oh]]].
Qed.

(* The constants of the claim as the statement writes them: /x for 1/x. *)
Lemma RELp_eq : RELp = REL (/ ((1 - uu) ^ 3 * (1 - cq)) * (1 + 2 * uu) + et) (plus_up Cx).
Proof. unfold RELp, plus_up, Gx, Rdiv. rewrite Rmult_1_l. reflexivity. Qed.

Lemma ABSp_eq :
  ABSp = ABS (/ ((1 - uu) ^ 3 * (1 - cq)) * (1 + 2 * uu) + et) (plus_up Cx)
             (plus_up (et / (2 * uu))
              + (1 + uu) * (/ ((1 - uu) ^ 3 * (1 - cq)) * (1 + 2 * uu) + et) * et / (2 * uu)).
Proof. unfold ABSp, HN. rewrite Nr_eq. unfold plus_up, Gx, Rdiv. rewrite Rmult_1_l. f_equal; ring. Qed.

End IeeeIntervalDiv2.

(** * The generated statement *)

Theorem interval_div_2_correct : interval_div_2_spec.
Proof.
intros prec emax Hp0 He nan_plus nan_minus nan_opp nan_abs nan_fma nan_div Hp
       xl0 xl1 xu0 xu1 yl0 yl1 yu0 yu1 IX IY.
generalize (interval_div_2_all prec emax nan_plus nan_minus nan_opp nan_abs nan_fma nan_div Hp
              xl0 xl1 xu0 xu1 yl0 yl1 yu0 yu1 IX IY).
destruct (IeeeModel.interval_div_2 prec emax nan_plus nan_minus nan_opp nan_abs nan_fma nan_div
            xl0 xl1 xu0 xu1 yl0 yl1 yu0 yu1) as [[[zl0 zl1] zu0] zu1].
intros [I1 [I2 [I3 [I4 [I4' I5]]]]].
split; [exact I1|split; [exact I2|split]].
- intros x y Hx Hy Zy. apply I3. exists x, y.
  split; [exact Hx|split; [split; [exact Hy|exact Zy]|reflexivity]].
- split; [|split].
  + intros _ _ lo hi Lo Hi L1 L2 BZ.
    destruct (I4 lo hi Lo Hi (conj L1 L2) BZ) as [K1 K2].
    rewrite (RELp_eq prec emax), (ABSp_eq prec emax) in K1, K2.
    exact (conj K1 K2).
  + exact I4'.
  + intros _ _ Ne W WX. exact (I5 Ne W (conj W WX)).
Qed.
