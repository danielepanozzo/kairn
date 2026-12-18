(* The square root of an interval with bounds of two limbs, in the IEEE model, on all values:
   interval_sqrt_2 (stage S3 of docs/developer/design/operation-list-plan.md; the design is
   docs/developer/design/enclosure-divsqrt.md).

   Notation: as IeeeIntervalDiv2.v. X = [a, b] is the operand, as extended real numbers; the exact
   range is the set of the sqrt x for x in X with x >= 0 (IEEE 1788: the range of a function is
   over its domain, so the part of X below 0 is ignored). T is 2^(2 prec) eta.

   What is proved (interval_sqrt_2_correct, the generated statement of proofs/gen/IeeeStatements.v),
   for a canonical operand, from precision 7, in every format:
     I1  the result Z is canonical;
     I2  Z is empty exactly when the exact range is: X empty, or X below 0;
     I3  sqrt x is a member of Z for every member x >= 0 of X, unbounded operands included;
     I4  for a bounded X whose range has the finite bounds lo and hi, and a bounded Z: when each
         finite bound of X is at most 0 or at least T (radicand_large), lo - zl and zu - hi are at
         most rel |lo| + abs and rel |hi| + abs, with the constants of the claim (rel is about
         10.25 u^2, abs about 4 N, N = eta / (2u)); and an infinite bound of the range is that of Z;
     I5  for a bounded X, Z is bounded exactly when the range is not empty and every member of it
         is at most Omega in magnitude (the second part always holds there: the root of a number
         below 2^(emax + 1) is below 2^(emax - 1)).

   The proofs. One bound (low_s_spec, high_s_spec): w = sqrt_2(a) is within
   B = 25/8 u^2 sqrt(a) + eta/2 + (1/2) eta / sqrt(a0) of sqrt(a) (IeeeSqrt2.sqrt_2_core). For
   every positive a0 of the format, s = RN(sqrt(a0)) is between eta and 2 sqrt(a0) (os_spec), so
   that Q = eta / s is at most 1 and at least (1/2) eta / sqrt(a0). The listing computes q from s
   with no subnormal number, as interval_div_2 does from |d0| (IeeeIntervalDiv2.oqg_spec):
   q = RN(N / min(s, 2u)) 2u, with N = eta / (2u) the smallest normal number, is between
   (1 - u) Q - eta / 2 and (1 + u) Q + eta / 2 + N. The radius e of the listing,
   RN(RN(|w0| C + q) G + N), is then at least |w - sqrt(a)| (radius_lower, err_le_radius:
   IeeeIntervalDiv2.v with c = 25/8 u^2). The bound moved by e (Directed2.outward_down,
   outward_up) is on its side of sqrt(a), within 2 e + max(eta, 2 u (u |w0| + e)) of it, and
   finite: sqrt(a) is below 2^(emax - 2) and every term stays below 7 2^(emax - 3)
   (IeeeInterval2.two_sum_ord_small). A moved lower bound below 0 is replaced by 0, which is
   between it and the root. Under radicand_large, a0 is in the normal range, s >= (1 - u)
   sqrt(a0), and Q <= (1 + u)^2 u^2 sqrt(a) (bound_core), which outward_dist turns into the
   constants of the claim. The lower bound of the range is the root of the larger of the lower
   bound of X and 0, its upper bound the root of the upper bound of X, or +infinity (the lemmas
   rset_lower_pos and its kin of IeeeIntervalSqrt1.v); IeeeIntervalDiv2.result_of_range_g gives
   I1 to I5.

   The requirement 7 <= prec is that of the real-number lemmas (u <= 1/128 and
   25/8 u^2 <= 1/1024), as in IeeeIntervalDiv2.v; float and double have 24 and 53. *)
From Stdlib Require Import Reals ZArith Bool Lia Lra Psatz Classical_Prop.
From Flocq Require Import Core Relative Binary.
From Kairn.Gen Require Import Model Statements IeeeStatements.
From Kairn Require Import Format Normalized IeeeBridge IeeeVocabulary IeeeOps IeeeExt.
From Kairn Require Import IeeeBallFinite IeeeDirected IeeeIntervalVocabulary IeeeInterval1.
From Kairn Require Import IeeeInterval2 IeeeDivSqrtOps IeeeIntervalDiv1 IeeeIntervalSqrt1.
From Kairn Require Directed2 DirectedSum IeeeIntervalMul2 IeeeOperations IeeeSqrt2 IeeeIntervalDiv2
  BallPow2.
From Kairn.Gen Require IeeeModel.
Open Scope R_scope.

Section IeeeIntervalSqrt2.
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
Variable nan_sqrt : float -> nan_of.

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
Notation fsqrt := (IeeeOperations.sqrt prec emax nan_sqrt).
Notation flt := (IeeeOperations.lt prec emax).
Notation fle := (IeeeOperations.le prec emax).
Notation feq := (IeeeOperations.eq prec emax).
Notation pzero := (IeeeOperations.pzero prec emax).
Notation pinf := (IeeeOperations.pinf prec emax).
Notation const_of := (IeeeOperations.const_of prec emax).
Notation xv := (@xval prec emax).
Notation xv2 := (@xval_2 prec emax).
Notation two_sum_ord := (IeeeModel.two_sum_ord prec emax nan_plus nan_minus nan_abs).
Notation add_up_1 := (IeeeModel.add_up_1 prec emax nan_plus nan_minus nan_abs).
Notation sqrt_2 := (IeeeModel.sqrt_2 prec emax nan_plus nan_minus nan_opp nan_fma nan_div nan_sqrt).
Notation interval_sqrt_2 :=
  (IeeeModel.interval_sqrt_2 prec emax nan_plus nan_minus nan_opp nan_abs nan_fma nan_div nan_sqrt).
Notation k1 := (IeeeModel.up_interval_sqrt_2_1 prec emax).
Notation k2 := (IeeeModel.up_interval_sqrt_2_2 prec emax).
Notation k4 := (IeeeModel.up_interval_sqrt_2_4 prec emax).
Notation Nc := (IeeeModel.up_ball_mul_pow2_1_0 prec emax).
Notation Nr := (bpow radix2 (emin + prec - 1)).
Notation oqg := (IeeeIntervalDiv2.oqg prec emax nan_fma nan_div).
Notation uu := (u prec).
Notation et := (eta emin).
Notation H2 := (bpow radix2 (emax - 1)).
Notation M := (bpow radix2 (emax - 3)).
Notation T := (bpow radix2 (2 * prec) * eta emin).
Notation low_okg := (IeeeIntervalDiv2.low_okg prec emax).
Notation high_okg := (IeeeIntervalDiv2.high_okg prec emax).

Let Hprec : (0 < prec)%Z.
Proof. exact prec_gt_0_. Qed.
Let Hemax : (prec < emax)%Z.
Proof. exact prec_lt_emax_. Qed.

(** * The constants *)

(* The bound 25/8 u^2 of sqrt_2 in place of the c of IeeeIntervalDiv2.v, and the expressions that
   the listing rounds up. *)
Definition cs : R := 25 / 8 * uu ^ 2.
Definition Cs : R := (1 + uu) * 25 / 8 * uu ^ 2.
Definition Gs : R := 1 / ((1 - uu) ^ 3 * (1 - cs)).
Definition Hs : R := 4 * et / ((1 - uu) ^ 4 * (1 - cs)).

(* The bound RU(x) <= x (1 + 2 u) + eta that the claim writes in place of RU(x). *)
Definition plus_up (x : R) : R := x * (1 + 2 * uu) + et.

(* The constants of the claim, for constants G, C, H of the radius: those of IeeeIntervalDiv2.v
   with 25/8 u^2 for c and (1 + u)^2 u^2 for 2 (1 + u) u^2 (the bound of Q / |v|). *)
Definition A1 (G C : R) : R := 2 * (1 + uu) ^ 3 * G * C + 2 * uu ^ 2.
Definition GAM (G H : R) : R :=
  (1 + uu) ^ 2 * G * et / 2 + (1 + uu) * G * et / 2 + (1 + uu) * H + et / 2.
Definition REL (G C : R) : R :=
  A1 G C * (1 + cs) / (1 - uu) + (A1 G C / (1 - uu) + 2 * (1 + uu) ^ 4 * G) * (1 + uu) ^ 2 * uu ^ 2.
Definition ABS (G C H : R) : R := A1 G C * et / (1 - uu) + 2 * (1 + uu) * GAM G H + et.

Definition RELp : R := REL (plus_up Gs) (plus_up Cs).
(* The H of the claim: that of the radius, N, and the N above q, through G (radius_upper). *)
Definition HN (G : R) : R := plus_up Nr + (1 + uu) * G * Nr.
Definition ABSp : R := ABS (plus_up Gs) (plus_up Cs) (HN (plus_up Gs)).

Lemma u_small : 0 < uu <= / 128.
Proof. exact (IeeeIntervalDiv2.u_small prec prec_ge_7). Qed.

Lemma eta_pos : 0 < et.
Proof. apply bpow_gt_0. Qed.

Lemma eta_small : et <= / 4096.
Proof. exact (IeeeIntervalDiv2.eta_small prec emax prec_ge_7). Qed.

Lemma cs_small : 0 <= cs <= / 1024.
Proof.
destruct u_small as [U0 U1]. unfold cs.
assert (Q : 0 <= uu ^ 2 <= / 16384).
{ replace (uu ^ 2) with (uu * uu) by ring. split; [nra|].
  apply Rle_trans with (/ 128 * / 128); [apply Rmult_le_compat; lra|lra]. }
lra.
Qed.

Lemma Cs_eq : Cs = (1 + uu) * cs.
Proof. unfold Cs, cs. field. Qed.

Lemma Cs_small : 0 <= Cs <= / 512.
Proof.
destruct u_small as [U0 U1]. destruct cs_small as [C0 C1]. rewrite Cs_eq.
split; [apply Rmult_le_pos; lra|].
apply Rle_trans with (2 * / 1024); [apply Rmult_le_compat; lra|lra].
Qed.

(* (1 - u)^k (1 - c) is between 1/2 and 1 for k <= 4. *)
Lemma den_bounds :
  forall k : nat, (k <= 4)%nat -> / 2 <= (1 - uu) ^ k * (1 - cs) <= 1.
Proof.
intros k Hk. destruct u_small as [U0 U1]. destruct cs_small as [C0 C1].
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
- assert (K : (1 - uu) ^ k * (1 - cs) <= 1 * 1).
  { apply Rmult_le_compat; [apply pow_le; lra|lra|exact (proj2 P)|lra]. }
  lra.
Qed.

Lemma Gs_bounds : 1 <= Gs <= 2 /\ Gs * ((1 - uu) ^ 3 * (1 - cs)) = 1.
Proof.
destruct (den_bounds 3 ltac:(lia)) as [D0 D1]. unfold Gs.
split; [split|].
- unfold Rdiv. rewrite Rmult_1_l. rewrite <- Rinv_1. apply Rinv_le_contravar; lra.
- unfold Rdiv. rewrite Rmult_1_l. replace 2 with (/ / 2) by (field). apply Rinv_le_contravar; lra.
- unfold Rdiv. rewrite Rmult_1_l. apply Rinv_l. apply Rgt_not_eq. lra.
Qed.

Lemma Hs_bounds : 4 * et <= Hs <= 8 * et /\ Hs * ((1 - uu) ^ 4 * (1 - cs)) = 4 * et.
Proof.
destruct (den_bounds 4 ltac:(lia)) as [D0 D1]. assert (e0 := eta_pos). unfold Hs.
assert (I0 : 1 <= / ((1 - uu) ^ 4 * (1 - cs))).
{ rewrite <- Rinv_1. apply Rinv_le_contravar; lra. }
assert (I1 : / ((1 - uu) ^ 4 * (1 - cs)) <= 2).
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

Lemma Hs_le_Nr : Hs <= Nr.
Proof.
destruct Hs_bounds as [[_ H8] _]. destruct u_small as [U0 U1].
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


(* The four constants of the listing, as numbers of the format: 2u, C, G and N. *)
Lemma k4_spec : fin k4 /\ b2r k4 = bpow radix2 (1 - prec) /\ nonneg_ext k4.
Proof.
assert (E : 2 * uu = bpow radix2 (1 - prec)).
{ unfold u. replace (1 - prec)%Z with (1 + - prec)%Z by ring. rewrite bpow_plus. reflexivity. }
assert (F : format (2 * uu)) by (rewrite E; apply format_bpow_e; lia).
assert (L : 2 * uu < bpow radix2 emax) by (rewrite E; apply bpow_lt; lia).
destruct u_small as [U0 _].
change k4 with (const_of (round radix2 fexp Zceil (2 * uu))).
destruct (const_of_RU prec emax (2 * uu) (2 * uu) ltac:(lra) (Rle_refl _) F L) as [K [V N]].
rewrite (round_generic radix2 fexp Zceil (2 * uu) F) in K, V, N |- *. rewrite <- E.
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

Lemma k1_spec : fin k1 /\ b2r k1 = RU emin prec Cs /\ nonneg_ext k1.
Proof.
destruct Cs_small as [C0 C1].
assert (F : format (bpow radix2 (-9))) by (apply format_bpow_e; lia).
assert (L : bpow radix2 (-9) < bpow radix2 emax) by (apply bpow_lt; lia).
change k1 with (const_of (round radix2 fexp Zceil Cs)).
apply (const_of_RU prec emax Cs (bpow radix2 (-9)) C0); [|exact F|exact L].
change (bpow radix2 (-9)) with (/ 512). exact C1.
Qed.

Lemma k2_spec : fin k2 /\ b2r k2 = RU emin prec Gs /\ nonneg_ext k2.
Proof.
destruct Gs_bounds as [[G0 G1] _].
assert (F : format (bpow radix2 1)) by (apply format_bpow_e; lia).
assert (L : bpow radix2 1 < bpow radix2 emax) by (apply bpow_lt; lia).
change k2 with (const_of (round radix2 fexp Zceil Gs)).
apply (const_of_RU prec emax Gs (bpow radix2 1)); [lra| |exact F|exact L].
change (bpow radix2 1) with 2. exact G1.
Qed.

(* The values of the constants, from below and from above. *)
Lemma consts_values :
  Cs <= RU emin prec Cs <= / 512 /\ RU emin prec Cs <= plus_up Cs /\
  Gs <= RU emin prec Gs <= 2 /\ RU emin prec Gs <= plus_up Gs.
Proof.
destruct Cs_small as [C0 C1]. destruct Gs_bounds as [[G0 G1] _].
destruct (RU_bounds Cs C0) as [Ca Cb]. destruct (RU_bounds Gs ltac:(lra)) as [Ga Gb].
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
  Rabs (w0 + w1 - v) <= cs * Rabs v + et + Q ->
  cs * (1 + uu) * Rabs w0 + et + Q <= e * (1 - cs) ->
  Rabs (w0 + w1 - v) <= e.
Proof.
intros w0 w1 v Q e N Q0 B L.
destruct cs_small as [C0 C1]. destruct u_small as [U0 U1].
assert (Tl := normalized_2_tail_rel emin prec w0 w1 N).
assert (Tw : Rabs (w0 + w1) <= (1 + uu) * Rabs w0).
{ apply Rle_trans with (1 := Rabs_triang w0 w1). lra. }
assert (Tv : Rabs v <= Rabs (w0 + w1) + Rabs (w0 + w1 - v)).
{ replace v with ((w0 + w1) - (w0 + w1 - v)) at 1 by ring.
  apply Rle_trans with (1 := Rabs_triang _ _). rewrite Rabs_Ropp. lra. }
set (D := Rabs (w0 + w1 - v)) in *.
assert (K1 : cs * Rabs v <= cs * ((1 + uu) * Rabs w0 + D)).
{ apply Rmult_le_compat_l; lra. }
assert (K2 : D * (1 - cs) <= e * (1 - cs)) by nra.
apply (Rmult_le_reg_r (1 - cs)); [lra|exact K2].
Qed.

(* From below: e (1 - c) >= (1 + u) c W + eta + Q. *)
Lemma radius_lower :
  forall W Q q C G H : R,
  0 <= W -> 0 <= Q -> 0 <= q -> (1 - uu) * Q - et / 2 <= q -> Cs <= C -> Gs <= G <= 2 -> Hs <= H ->
  cs * (1 + uu) * W + et + Q <= rnd (rnd (W * C + q) * G + H) * (1 - cs).
Proof.
intros W Q q C G H W0 Q0 q0 ql0 HC [HG1 HG2] HH.
destruct cs_small as [c0 c1]. destruct u_small as [U0 U1]. assert (e0 := eta_pos).
destruct Gs_bounds as [[Gx1 Gx2] EG]. destruct Hs_bounds as [[Hx1 Hx2] EH].
assert (C0 : 0 <= C) by (generalize Cs_small; lra).
set (a := 1 - uu). set (D := 1 - cs).
assert (a0 : 127 / 128 <= a <= 1) by (unfold a; lra).
assert (D0 : 1023 / 1024 <= D <= 1) by (unfold D; lra).
fold a D in EG, EH.
(* G a^3 D >= 1, H a^4 D >= 4 eta *)
assert (KG : 1 <= G * (a ^ 3 * D)).
{ rewrite <- EG. apply Rmult_le_compat_r; [|exact HG1]. apply Rmult_le_pos; [apply pow_le|]; lra. }
assert (KH : 4 * et <= H * (a ^ 4 * D)).
{ rewrite <- EH. apply Rmult_le_compat_r; [|exact HH]. apply Rmult_le_pos; [apply pow_le|]; lra. }
assert (KC : (1 + uu) * cs <= C) by (rewrite <- Cs_eq; exact HC).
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
assert (P1 : (1 + uu) * cs * W <= D * a * (G * (a * (W * C)))).
{ replace (D * a * (G * (a * (W * C)))) with (G * (a ^ 2 * D) * (W * C)) by ring.
  assert (J : (1 + uu) * cs * W <= W * C).
  { replace ((1 + uu) * cs * W) with (W * ((1 + uu) * cs)) by ring.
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
   W = |w0| <= ((1 + c) |v| + eta + Q) / (1 - u) and Q <= (1 + u)^2 u^2 |v|. *)
Lemma outward_dist :
  forall W Q V e G C H : R,
  0 <= W -> 0 <= Q -> 0 <= V -> 0 <= e -> 0 <= G -> 0 <= C -> 0 <= H ->
  e <= (1 + uu) ^ 2 * G * C * W + (1 + uu) ^ 3 * G * Q + GAM G H ->
  W * (1 - uu) <= (1 + cs) * V + et + Q ->
  Q <= (1 + uu) ^ 2 * uu ^ 2 * V ->
  2 * e + Rmax et (2 * uu * (uu * W + e)) <= REL G C * V + ABS G C H.
Proof.
intros W Q V e G C H W0 Q0 V0 e0 G0 C0 H0 Be BW BQ.
destruct u_small as [U0 U1]. destruct cs_small as [c0 c1]. assert (et0 := eta_pos).
assert (Mx : Rmax et (2 * uu * (uu * W + e)) <= et + 2 * uu ^ 2 * W + 2 * uu * e).
{ apply Rmax_case_strong; intros _; [nra|]. replace (uu ^ 2) with (uu * uu) by ring. nra. }
set (a := 1 - uu).
assert (a0 : 0 < a) by (unfold a; lra).
assert (Wb : W <= ((1 + cs) * V + et + Q) / a).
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
assert (S2 : A * W <= A * (((1 + cs) * V + et + Q) / a)) by (apply Rmult_le_compat_l; lra).
(* Q <= 2 (1 + u) u^2 V *)
set (K4 := A / a + 2 * (1 + uu) ^ 4 * G).
assert (K40 : 0 <= K4).
{ unfold K4. apply Rplus_le_le_0_compat.
  - unfold Rdiv. apply Rmult_le_pos; [exact A0|apply Rlt_le; apply Rinv_0_lt_compat; lra].
  - apply Rmult_le_pos; [apply Rmult_le_pos; [lra|apply pow_le; lra]|lra]. }
assert (S3 : K4 * Q <= K4 * ((1 + uu) ^ 2 * uu ^ 2 * V)) by (apply Rmult_le_compat_l; lra).
unfold REL, ABS. fold A.
replace (A * (((1 + cs) * V + et + Q) / a))
  with (A * (1 + cs) / a * V + A * et / a + A / a * Q) in S2 by (field; apply Rgt_not_eq; lra).
unfold K4 in S3. unfold a in *.
replace ((A / (1 - uu) + 2 * (1 + uu) ^ 4 * G) * (1 + uu) ^ 2 * uu ^ 2 * V)
  with ((A / (1 - uu) + 2 * (1 + uu) ^ 4 * G) * ((1 + uu) ^ 2 * uu ^ 2 * V)) by ring.
lra.
Qed.

(* The constants of the claim do not decrease with G, C and H. *)
Lemma REL_ABS_mono :
  forall G C H G' C' H' : R,
  0 <= G <= G' -> 0 <= C <= C' -> 0 <= H <= H' ->
  REL G C <= REL G' C' /\ ABS G C H <= ABS G' C' H'.
Proof.
intros G C H G' C' H' [G0 G1] [C0 C1] [H0 H1].
destruct u_small as [U0 U1]. destruct cs_small as [c0 c1]. assert (e0 := eta_pos).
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
  assert (K1 : A1 G C * (1 + cs) * / (1 - uu) <= A1 G' C' * (1 + cs) * / (1 - uu))
    by (apply Rmult_le_compat_r; [lra|]; apply Rmult_le_compat_r; lra).
  assert (K2 : A1 G C * / (1 - uu) <= A1 G' C' * / (1 - uu)) by (apply Rmult_le_compat_r; lra).
  assert (K3 : 2 * (1 + uu) ^ 4 * G <= 2 * (1 + uu) ^ 4 * G') by (apply Rmult_le_compat_l; lra).
  assert (K5 : 0 <= (1 + uu) ^ 2 * uu ^ 2) by (apply Rmult_le_pos; lra).
  assert (K6 : 0 <= A1 G C * / (1 - uu) + 2 * (1 + uu) ^ 4 * G).
  { apply Rplus_le_le_0_compat; [apply Rmult_le_pos; lra|apply Rmult_le_pos; lra]. }
  replace ((A1 G C * / (1 - uu) + 2 * (1 + uu) ^ 4 * G) * (1 + uu) ^ 2 * uu ^ 2)
    with ((A1 G C * / (1 - uu) + 2 * (1 + uu) ^ 4 * G) * ((1 + uu) ^ 2 * uu ^ 2)) by ring.
  replace ((A1 G' C' * / (1 - uu) + 2 * (1 + uu) ^ 4 * G') * (1 + uu) ^ 2 * uu ^ 2)
    with ((A1 G' C' * / (1 - uu) + 2 * (1 + uu) ^ 4 * G') * ((1 + uu) ^ 2 * uu ^ 2)) by ring.
  assert (K7 : (A1 G C * / (1 - uu) + 2 * (1 + uu) ^ 4 * G) * ((1 + uu) ^ 2 * uu ^ 2)
               <= (A1 G' C' * / (1 - uu) + 2 * (1 + uu) ^ 4 * G') * ((1 + uu) ^ 2 * uu ^ 2))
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
intros x Hs. destruct u_small as [U0 _]. assert (e0 := eta_pos). unfold plus_up.
assert (K : 0 <= x * (1 + 2 * uu)) by (apply Rmult_le_pos; lra). lra.
Qed.

Lemma RELp_ABSp_nonneg : 0 <= RELp /\ 0 <= ABSp.
Proof.
destruct u_small as [U0 U1]. destruct cs_small as [c0 c1]. assert (e0 := eta_pos).
destruct Cs_small as [C0 _]. destruct Gs_bounds as [[G0 _] _]. destruct Hs_bounds as [[H0 _] _].
assert (Gp := plus_up_nonneg Gs ltac:(lra)). assert (Cp := plus_up_nonneg Cs C0).
assert (Hp : 0 <= HN (plus_up Gs)).
{ destruct Nr_small as [Nr0 _]. unfold HN.
  assert (K := plus_up_nonneg Nr ltac:(lra)).
  assert (K' : 0 <= (1 + uu) * plus_up Gs * Nr) by (apply Rmult_le_pos; [apply Rmult_le_pos|]; lra).
  lra. }
assert (A := A1_nonneg _ _ Gp Cp).
assert (I : 0 < / (1 - uu)) by (apply Rinv_0_lt_compat; lra).
assert (P2 : 0 <= (1 + uu) ^ 2) by (apply pow_le; lra).
assert (P4 : 0 <= (1 + uu) ^ 4) by (apply pow_le; lra).
assert (U2 : 0 <= uu ^ 2) by (apply pow_le; lra).
unfold RELp, ABSp, REL, ABS, GAM, Rdiv. split.
- apply Rplus_le_le_0_compat.
  + apply Rmult_le_pos; [apply Rmult_le_pos; lra|lra].
  + apply Rmult_le_pos; [|lra]. apply Rmult_le_pos; [|lra].
    apply Rplus_le_le_0_compat; [apply Rmult_le_pos; lra|].
    apply Rmult_le_pos; [lra|exact Gp].
- assert (K1 : 0 <= A1 (plus_up Gs) (plus_up Cs) * et * / (1 - uu))
    by (apply Rmult_le_pos; [apply Rmult_le_pos|]; lra).
  assert (K2 : 0 <= (1 + uu) ^ 2 * plus_up Gs * et * / 2)
    by (apply Rmult_le_pos; [apply Rmult_le_pos; [apply Rmult_le_pos|]|]; lra).
  assert (K3 : 0 <= (1 + uu) * plus_up Gs * et * / 2)
    by (apply Rmult_le_pos; [apply Rmult_le_pos; [apply Rmult_le_pos|]|]; lra).
  assert (K4 : 0 <= (1 + uu) * HN (plus_up Gs)) by (apply Rmult_le_pos; lra).
  set (g := (1 + uu) ^ 2 * plus_up Gs * et * / 2 + (1 + uu) * plus_up Gs * et * / 2
            + (1 + uu) * HN (plus_up Gs) + et * / 2).
  assert (K5 : 0 <= 2 * (1 + uu) * g) by (apply Rmult_le_pos; unfold g; lra).
  lra.
Qed.

(** * The radius, in the IEEE model *)

Lemma M_facts : 32 <= M /\ bpow radix2 emax = 8 * M /\ H2 = 4 * M /\ bpow radix2 (emax - 4) = M / 2.
Proof. exact (IeeeIntervalDiv2.M_facts prec emax prec_ge_7). Qed.

(* s = RN(sqrt(a0)) for a positive a0 of the format: s is between eta and 2 sqrt(a0)
   (sqrt(a0) >= sqrt(eta) >= eta). *)
Lemma os_spec :
  forall a0 : float, fin a0 -> 0 < b2r a0 ->
  fin (fsqrt a0) /\ b2r (fsqrt a0) = rnd (sqrt (b2r a0)) /\
  et <= rnd (sqrt (b2r a0)) <= 2 * sqrt (b2r a0).
Proof.
intros a0 F P.
assert (e0 := eta_pos). assert (e1 := eta_small).
destruct u_small as [U0 U1].
destruct (sqrt_spec prec emax nan_sqrt a0 F P) as [Fs Vs].
assert (Ea := eta_le_abs prec emax (b2r a0) (b2r_format prec emax a0) ltac:(lra)).
rewrite Rabs_pos_eq in Ea by lra.
set (r := sqrt (b2r a0)) in *.
assert (R0 : 0 <= r) by apply sqrt_pos.
assert (Re : et <= r).
{ unfold r. rewrite <- (sqrt_square et) by lra. apply sqrt_le_1_alt.
  apply Rle_trans with et; [|exact Ea].
  assert (K : et * et <= et * 1) by (apply Rmult_le_compat_l; lra). lra. }
assert (Fe : format et) by (apply format_bpow_e; lia).
assert (Su := rnd_upper r R0).
assert (Se : et <= rnd r).
{ rewrite <- (round_generic radix2 fexp (Znearest tie_even) et Fe) at 1.
  exact (round_le radix2 fexp (Znearest tie_even) _ _ Re). }
assert (UR : uu * r <= / 128 * r) by (apply Rmult_le_compat_r; lra).
split; [exact Fs|split; [exact Vs|lra]].
Qed.

(* The q of the listing, from s: IeeeIntervalDiv2.oqg with K = 2u, so that N K / s = eta / s. *)
Definition oq (a0 : float) : float := oqg k4 (fsqrt a0).

Lemma oq_spec :
  forall a0 : float, fin a0 -> 0 < b2r a0 ->
  fin (oq a0) /\ nonneg_ext (oq a0) /\ 0 <= b2r (oq a0) <= 2 /\
  (1 - uu) * (et / rnd (sqrt (b2r a0))) - et / 2 <= b2r (oq a0) /\
  b2r (oq a0) <= (1 + uu) * (et / rnd (sqrt (b2r a0))) + et / 2 + Nr.
Proof.
intros a0 F P. destruct k4_spec as [F4 [V4 _]].
destruct (os_spec a0 F P) as [Fs [Vs [Se _]]].
assert (E : Nr * bpow radix2 (1 - prec) = et).
{ unfold eta. rewrite <- bpow_plus. f_equal; ring. }
destruct (IeeeIntervalDiv2.oqg_spec prec emax nan_fma nan_div prec_ge_7 (1 - prec) k4 (fsqrt a0)
            ltac:(lia) ltac:(lia) F4 V4 Fs ltac:(rewrite Vs; exact Se))
  as [Fo [No [Bo [Lo Uo]]]].
rewrite Vs, E in Lo, Uo.
unfold oq. split; [exact Fo|split; [exact No|split; [exact Bo|split; [exact Lo|exact Uo]]]].
Qed.

(* The radius of the listing: e = RN(RN(|w0| C + q) G + N). *)
Definition wrad (w0 a0 : float) : float := fma (fma (fabs w0) k1 (oq a0)) k2 Nc.

Lemma wrad_spec :
  forall w0 a0 : float, fin a0 -> 0 < b2r a0 ->
  nonneg_ext (wrad w0 a0) /\
  (fin (wrad w0 a0) -> fin w0 /\
   b2r (wrad w0 a0) = rnd (rnd (Rabs (b2r w0) * RU emin prec Cs + b2r (oq a0))
                           * RU emin prec Gs + Nr)).
Proof.
intros w0 a0 F P. destruct (oq_spec a0 F P) as [Fo [No _]].
destruct k1_spec as [F1 [V1 N1]]. destruct k2_spec as [F2 [V2 N2]]. destruct Nc_spec as [F3 [V3 N3]].
destruct (fma_nonneg prec emax nan_fma _ _ _ (abs_nonneg prec emax nan_abs w0) N1 No) as [Nt Et].
destruct (fma_nonneg prec emax nan_fma _ _ _ Nt N2 N3) as [Ne Ee].
unfold wrad. split; [exact Ne|]. intros Fe.
destruct (Ee Fe) as [Ft [_ [_ E1]]]. destruct (Et Ft) as [Fa [_ [_ E2]]].
split; [now rewrite (abs_finite prec emax nan_abs) in Fa|].
rewrite E1, E2, (abs_val prec emax nan_abs), V1, V2, V3. reflexivity.
Qed.

(* Below 8 M = 2^emax in |w0|, the radius is finite and at most |w0| / 128 + 5. *)
Lemma wrad_small :
  forall w0 a0 : float, fin w0 -> fin a0 -> 0 < b2r a0 -> Rabs (b2r w0) <= 8 * M ->
  fin (wrad w0 a0) /\ 0 <= b2r (wrad w0 a0) <= Rabs (b2r w0) / 128 + 5.
Proof.
intros w0 a0 Fw Fd Pa Bw.
destruct (oq_spec a0 Fd Pa) as [Fo [_ [[O0 O2] _]]].
destruct k1_spec as [F1 [V1 _]]. destruct k2_spec as [F2 [V2 _]]. destruct Nc_spec as [F3 [V3 _]].
destruct consts_values as [[C1 C2] [_ [[G1 G2] _]]].
destruct Cs_small as [Cx0 _]. destruct Gs_bounds as [[Gx0 _] _]. destruct Nr_small as [Nr0 Nr1].
destruct u_small as [U0 U1]. assert (e0 := eta_pos). assert (e1 := eta_small).
destruct M_facts as [M32 [Top _]].
set (W := Rabs (b2r w0)) in *. assert (W0 : 0 <= W) by apply Rabs_pos.
set (C := RU emin prec Cs) in *. set (G := RU emin prec Gs) in *.
set (o := b2r (oq a0)) in *.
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
assert (It : IeeeBridge.inrange emax (rnd (b2r (fabs w0) * b2r k1 + b2r (oq a0)))).
{ unfold IeeeBridge.inrange. rewrite Va, V1. fold C o. rewrite Rabs_pos_eq by exact T0. rewrite Top.
  unfold Rdiv in *. lra. }
destruct (fma_fin prec emax nan_fma _ _ _ Fa F1 Fo It) as [Ft Et].
rewrite Va, V1 in Et. fold C o in Et.
set (t := fma (fabs w0) k1 (oq a0)) in *.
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

(* A number between 0 and 2^(emax + 1) has a root at most 2^(emax - 2) = 2 M. *)
Lemma sqrt_small : forall a : R, 0 <= a -> a <= 2 * bpow radix2 emax -> sqrt a <= 2 * M.
Proof.
intros a A0 A1. destruct M_facts as [M32 [Top _]].
assert (K : 16 * M <= (2 * M) * (2 * M)) by nra.
rewrite <- (sqrt_square (2 * M)) by lra. apply sqrt_le_1_alt. lra.
Qed.

(* The root of a positive finite bound: what sqrt_2 and the radius are. *)
Lemma bound_core :
  forall a0 a1 : float, fin a0 -> fin a1 -> 0 < b2r a0 ->
  normalized_2 emin prec (b2r a0) (b2r a1) ->
  forall w0 w1 : float, sqrt_2 a0 a1 = (w0, w1) ->
  0 < b2r a0 + b2r a1 /\
  fin w0 /\ fin w1 /\ normalized_2 emin prec (b2r w0) (b2r w1) /\
  fin (wrad w0 a0) /\ 0 <= b2r (wrad w0 a0) /\
  Rabs (b2r w0 + b2r w1 - sqrt (b2r a0 + b2r a1)) <= b2r (wrad w0 a0) /\
  (T <= b2r a0 + b2r a1 ->
   2 * b2r (wrad w0 a0) + Rmax et (2 * uu * (uu * Rabs (b2r w0) + b2r (wrad w0 a0)))
   <= RELp * Rabs (sqrt (b2r a0 + b2r a1)) + ABSp) /\
  Rabs (b2r w0) <= 3 * M /\ Rabs (b2r w1) + b2r (wrad w0 a0) <= M / 2.
Proof.
intros a0 a1 Fa0 Fa1 Pa0 Na w0 w1 Ew.
generalize (IeeeSqrt2.sqrt_2_core prec emax nan_plus nan_minus nan_opp nan_fma nan_div nan_sqrt
              ltac:(lia) a0 a1).
rewrite Ew. intros [_ K]. destruct (K Fa0 Fa1 Pa0 Na) as [Fw0 [Fw1 [Nw B]]]. clear K.
destruct u_small as [U0 U1]. destruct cs_small as [c0 c1]. assert (e0 := eta_pos). assert (e1 := eta_small).
destruct consts_values as [[C1 C2] [C3 [[G1 G2] G3]]].
destruct Cs_small as [Cs0 _]. destruct Gs_bounds as [[Gs0 _] _]. destruct Nr_small as [Nr0 _].
destruct M_facts as [M32 [Top [EH2 _]]].
destruct (os_spec a0 Fa0 Pa0) as [_ [_ [Se Su]]].
destruct (oq_spec a0 Fa0 Pa0) as [_ [_ [[q0 _] [ql qu]]]].
destruct (wrad_spec w0 a0 Fa0 Pa0) as [Ne Ee].
assert (Amax : b2r a0 < bpow radix2 emax).
{ generalize (abs_B2R_lt_emax prec emax a0). rewrite Rabs_pos_eq by lra. exact (fun K => K). }
assert (TA := normalized_2_tail_rel emin prec _ _ Na).
rewrite (Rabs_pos_eq (b2r a0)) in TA by lra. apply Rabs_le_inv in TA.
assert (UA : uu * b2r a0 <= / 128 * b2r a0) by (apply Rmult_le_compat_r; lra).
set (a := b2r a0 + b2r a1) in *.
assert (A0 : 0 < a) by (unfold a; lra).
assert (Aup : a <= (1 + uu) * b2r a0) by (unfold a; lra).
set (r0 := sqrt (b2r a0)) in *. set (v := sqrt a) in *. set (s := rnd r0) in *.
assert (V0 : 0 <= v) by apply sqrt_pos.
assert (Vs : v <= 2 * M) by (apply sqrt_small; lra).
assert (R0 : 0 < r0) by (apply sqrt_lt_R0; exact Pa0).
assert (S0 : 0 < s) by lra.
set (Q := et / s) in *.
assert (Q0 : 0 <= Q) by (unfold Q, Rdiv; apply Rmult_le_pos; [lra|apply Rlt_le, Rinv_0_lt_compat; lra]).
assert (Q1 : Q <= 1).
{ apply (Rmult_le_reg_r s); [lra|]. unfold Q, Rdiv. rewrite Rmult_assoc, Rinv_l by lra. lra. }
(* Q >= (1/2) eta / sqrt(a0), since s <= 2 sqrt(a0) *)
assert (QB : 1 / 2 * et / r0 <= Q).
{ unfold Q. apply (Rmult_le_reg_r (r0 * s)); [apply Rmult_lt_0_compat; lra|].
  replace (1 / 2 * et / r0 * (r0 * s)) with (et * s / 2) by (field; lra).
  replace (et / s * (r0 * s)) with (et * r0) by (field; lra).
  assert (K := Rmult_le_compat_l et s (2 * r0) ltac:(lra) Su). lra. }
assert (Bw : Rabs (b2r w0 + b2r w1 - v) <= cs * Rabs v + et + Q) by (unfold cs; lra).
(* |w0| (1 - u) <= |w| <= (1 + c) |v| + eta + Q *)
assert (Wb : Rabs (b2r w0) * (1 - uu) <= (1 + cs) * Rabs v + et + Q).
{ assert (Tw := normalized_2_tail_rel emin prec _ _ Nw).
  assert (L : Rabs (b2r w0) <= Rabs (b2r w0 + b2r w1) + Rabs (b2r w1)).
  { replace (b2r w0) with ((b2r w0 + b2r w1) + - b2r w1) at 1 by ring.
    apply Rle_trans with (1 := Rabs_triang _ _). rewrite Rabs_Ropp. lra. }
  assert (L2 : Rabs (b2r w0 + b2r w1) <= Rabs v + Rabs (b2r w0 + b2r w1 - v)).
  { replace (b2r w0 + b2r w1) with (v + (b2r w0 + b2r w1 - v)) at 1 by ring. apply Rabs_triang. }
  assert (K : cs * Rabs v + et + Q + Rabs v = (1 + cs) * Rabs v + et + Q) by ring.
  lra. }
assert (Wle : Rabs (b2r w0) <= 3 * M).
{ assert (K : (1 + cs) * Rabs v <= (1 + / 1024) * (2 * M)).
  { rewrite Rabs_pos_eq by exact V0. apply Rmult_le_compat; lra. }
  assert (K2 : Rabs (b2r w0) * (127 / 128) <= Rabs (b2r w0) * (1 - uu))
    by (apply Rmult_le_compat_l; [apply Rabs_pos|lra]).
  lra. }
destruct (wrad_small w0 a0 Fw0 Fa0 Pa0 ltac:(lra)) as [Fe [E0 E1]].
destruct (Ee Fe) as [_ Ve].
set (W := Rabs (b2r w0)) in *. assert (W0 : 0 <= W) by apply Rabs_pos.
assert (Low := radius_lower W Q (b2r (oq a0)) (RU emin prec Cs) (RU emin prec Gs) Nr W0 Q0 q0 ql
                 C1 (conj G1 G2) Hs_le_Nr).
rewrite <- Ve in Low.
assert (Err : Rabs (b2r w0 + b2r w1 - v) <= b2r (wrad w0 a0)).
{ apply (err_le_radius (b2r w0) (b2r w1) v Q); [exact Nw|exact Q0|exact Bw|]. exact Low. }
split; [exact A0|].
split; [exact Fw0|split; [exact Fw1|split; [exact Nw|split; [exact Fe|split; [exact E0|split; [exact Err|]]]]]].
split.
- intros LA.
  assert (Up := radius_upper W Q (b2r (oq a0)) Nr (RU emin prec Cs) (RU emin prec Gs) Nr W0 Q0 q0
                  ltac:(lra) qu ltac:(lra) ltac:(lra) ltac:(lra)).
  rewrite <- Ve in Up.
  assert (HN0 : 0 <= Nr + (1 + uu) * RU emin prec Gs * Nr).
  { assert (K : 0 <= (1 + uu) * RU emin prec Gs * Nr) by (apply Rmult_le_pos; [apply Rmult_le_pos|]; lra).
    lra. }
  assert (HNle : Nr + (1 + uu) * RU emin prec Gs * Nr <= HN (plus_up Gs)).
  { unfold HN.
    assert (K1 : (1 + uu) * RU emin prec Gs * Nr <= (1 + uu) * plus_up Gs * Nr).
    { apply Rmult_le_compat_r; [lra|]. apply Rmult_le_compat_l; lra. }
    assert (K2 : 0 <= Nr * uu) by (apply Rmult_le_pos; lra).
    unfold plus_up at 1. lra. }
  (* Under radicand_large: s >= (1 - u) sqrt(a0), and Q <= (1 + u)^2 u^2 |v|. *)
  assert (QV : Q <= (1 + uu) ^ 2 * uu ^ 2 * Rabs v).
  { assert (Eu : uu ^ 2 * T = et).
    { unfold u, eta. rewrite <- Rmult_assoc.
      replace (bpow radix2 (- prec) ^ 2) with (bpow radix2 (- prec) * bpow radix2 (- prec)) by ring.
      rewrite <- 2!bpow_plus. replace (- prec + - prec + 2 * prec)%Z with 0%Z by ring.
      change (bpow radix2 0) with 1. ring. }
    assert (Nr : bpow radix2 (emin + prec - 1) <= r0).
    { assert (TE : T = bpow radix2 (2 * prec + emin)) by (unfold eta; rewrite <- bpow_plus; reflexivity).
      assert (K1 : bpow radix2 (emin + prec - 1) * bpow radix2 (emin + prec - 1) <= T / 2).
      { rewrite TE, <- bpow_plus.
        assert (E2 : bpow radix2 (2 * prec + emin) / 2 = bpow radix2 (2 * prec + emin - 1)).
        { replace (2 * prec + emin)%Z with (2 * prec + emin - 1 + 1)%Z at 1 by ring.
          rewrite bpow_plus. change (bpow radix2 1) with 2. field. }
        rewrite E2. apply bpow_le. lia. }
      assert (K2 : T / 2 <= b2r a0) by lra.
      unfold r0. rewrite <- (sqrt_square (bpow radix2 (emin + prec - 1))) by apply bpow_ge_0.
      apply sqrt_le_1_alt. lra. }
    assert (Sl : (1 - uu) * r0 <= s).
    { generalize (relative_error_N_FLT radix2 emin prec Hprec tie_even r0).
      rewrite (Rabs_pos_eq r0) by lra. intros K. specialize (K Nr). fold s in K.
      assert (E : / 2 * bpow radix2 (- prec + 1) = uu).
      { unfold u. rewrite bpow_plus. change (bpow radix2 1) with 2. field. }
      rewrite E in K. apply Rabs_le_inv in K. lra. }
    assert (Ea : v * v = a) by (unfold v; apply sqrt_sqrt; lra).
    assert (Ea0 : r0 * r0 = b2r a0) by (unfold r0; apply sqrt_sqrt; lra).
    assert (U2 : uu ^ 2 <= / 128 * uu) by (replace (uu ^ 2) with (uu * uu) by ring; apply Rmult_le_compat_r; lra).
    assert (U3 : uu ^ 3 <= / 128 * uu ^ 2).
    { replace (uu ^ 3) with (uu * uu ^ 2) by ring. apply Rmult_le_compat_r; [apply pow_le|]; lra. }
    assert (U4 : 0 <= uu ^ 4) by (apply pow_le; lra).
    set (k := (1 + uu) ^ 2 * (1 - uu)).
    assert (k0' : 0 <= k) by (unfold k; apply Rmult_le_pos; [apply pow_le|]; lra).
    (* (1 + u)^4 (1 - u)^2 = (1 + u) ((1 + u) (1 - u^2)^2) >= 1 + u *)
    assert (Kk : 1 + uu <= k * k).
    { unfold k.
      replace ((1 + uu) ^ 2 * (1 - uu) * ((1 + uu) ^ 2 * (1 - uu)))
        with ((1 + uu) * ((1 + uu) * (1 - uu ^ 2) ^ 2)) by ring.
      assert (P : 1 - 2 * uu ^ 2 <= (1 - uu ^ 2) ^ 2).
      { replace ((1 - uu ^ 2) ^ 2) with (1 - 2 * uu ^ 2 + uu ^ 4) by ring. lra. }
      assert (K : 1 <= (1 + uu) * (1 - uu ^ 2) ^ 2).
      { apply Rle_trans with ((1 + uu) * (1 - 2 * uu ^ 2)).
        - replace ((1 + uu) * (1 - 2 * uu ^ 2)) with (1 + uu - 2 * uu ^ 2 - 2 * uu ^ 3) by ring. lra.
        - apply Rmult_le_compat_l; lra. }
      assert (K2 := Rmult_le_compat_l (1 + uu) 1 _ ltac:(lra) K). lra. }
    assert (Rv : v <= k * r0).
    { assert (K : v * v <= (k * r0) * (k * r0)).
      { rewrite Ea. replace ((k * r0) * (k * r0)) with (k * k * (r0 * r0)) by ring. rewrite Ea0.
        apply Rle_trans with ((1 + uu) * b2r a0); [exact Aup|]. apply Rmult_le_compat_r; lra. }
      destruct (Rle_or_lt v (k * r0)) as [L|L]; [exact L|].
      exfalso. assert (kr0 : 0 <= k * r0) by (apply Rmult_le_pos; lra). nra. }
    rewrite Rabs_pos_eq by exact V0.
    assert (Sx : Q * s = et) by (unfold Q; field; lra).
    apply (Rmult_le_reg_r s); [lra|]. rewrite Sx.
    assert (E1' : et <= uu ^ 2 * (v * v)).
    { rewrite Ea, <- Eu. apply Rmult_le_compat_l; [apply pow_le; lra|exact LA]. }
    assert (E2' : uu ^ 2 * (v * v) <= uu ^ 2 * (v * (k * r0))).
    { apply Rmult_le_compat_l; [apply pow_le; lra|]. apply Rmult_le_compat_l; [exact V0|exact Rv]. }
    assert (E3' : uu ^ 2 * (v * (k * r0)) = (1 + uu) ^ 2 * uu ^ 2 * v * ((1 - uu) * r0)) by (unfold k; ring).
    assert (E4' : (1 + uu) ^ 2 * uu ^ 2 * v * ((1 - uu) * r0) <= (1 + uu) ^ 2 * uu ^ 2 * v * s).
    { apply Rmult_le_compat_l; [|exact Sl].
      apply Rmult_le_pos; [apply Rmult_le_pos; apply pow_le; lra|exact V0]. }
    lra. }
  assert (Dist := outward_dist W Q (Rabs v) (b2r (wrad w0 a0)) (RU emin prec Gs) (RU emin prec Cs)
                    (Nr + (1 + uu) * RU emin prec Gs * Nr) W0 Q0 (Rabs_pos v) E0 ltac:(lra) ltac:(lra)
                    HN0 Up Wb QV).
  destruct (REL_ABS_mono (RU emin prec Gs) (RU emin prec Cs) (Nr + (1 + uu) * RU emin prec Gs * Nr)
              (plus_up Gs) (plus_up Cs) (HN (plus_up Gs)) ltac:(lra) ltac:(lra) (conj HN0 HNle)) as [R1 R2].
  assert (K := Rmult_le_compat_r (Rabs v) _ _ (Rabs_pos v) R1).
  unfold RELp, ABSp. lra.
- split; [exact Wle|].
  assert (Tw := normalized_2_tail_rel emin prec _ _ Nw). fold W in Tw.
  assert (K : uu * W <= / 128 * W) by (apply Rmult_le_compat_r; lra).
  unfold Rdiv in *. lra.
Qed.

(** * One bound *)

(* The lower bound of the listing from the radicand a (the lower bound of X, or 0), and the upper
   bound from the upper bound x of X. *)
Definition low_s (a0 a1 : float) : float * float :=
  let '(w0, w1) := sqrt_2 a0 a1 in
  let '(c0, c1) := two_sum_ord w0 (neg (add_up_1 (wrad w0 a0) (neg w1))) in
  (if orb (flt c0 pzero) (feq a0 pzero) then pzero else c0,
   if orb (flt c0 pzero) (feq a0 pzero) then pzero else c1).

Definition high_s (x0 x1 : float) : float * float :=
  let '(w0, w1) := sqrt_2 x0 x1 in
  let '(c0, c1) := two_sum_ord w0 (add_up_1 w1 (wrad w0 x0)) in
  (if feq x0 pzero then pzero else if flt x0 pinf then c0 else pinf,
   if feq x0 pzero then pzero else if flt x0 pinf then c1 else pzero).

Lemma low_s_spec :
  forall a0 a1 : float, canonical_2 a0 a1 -> fin a0 -> 0 <= b2r a0 ->
  canonical_2 (fst (low_s a0 a1)) (snd (low_s a0 a1)) /\ fin (fst (low_s a0 a1)) /\
  b2r (fst (low_s a0 a1)) + b2r (snd (low_s a0 a1)) <= sqrt (b2r a0 + b2r a1) /\
  (b2r a0 + b2r a1 <= 0 \/ T <= b2r a0 + b2r a1 ->
   sqrt (b2r a0 + b2r a1) - (b2r (fst (low_s a0 a1)) + b2r (snd (low_s a0 a1)))
   <= RELp * Rabs (sqrt (b2r a0 + b2r a1)) + ABSp).
Proof.
intros a0 a1 Ca Fa0 Pa0.
assert (Hp2 : (2 <= prec)%Z) by lia. assert (Hp3 : (3 <= prec)%Z) by lia.
destruct RELp_ABSp_nonneg as [R0 A0].
destruct (IeeeIntervalDiv2.operand_finite prec emax a0 a1 Ca Fa0) as [Fa1 [Na _]].
unfold low_s.
destruct (sqrt_2 a0 a1) as [w0 w1] eqn:Ew.
set (g := neg (add_up_1 (wrad w0 a0) (neg w1))).
generalize (two_sum_ord_ieee_finite prec emax nan_plus nan_minus nan_abs Hp2 w0 g)
           (fun Fw Fg K => two_sum_ord_small prec emax nan_plus nan_minus nan_abs Hp3 w0 g Fw Fg K).
destruct (two_sum_ord w0 g) as [c0 c1] eqn:Ec. intros TF TS. cbn [fst snd].
destruct (feq a0 pzero) eqn:Z.
{ (* a zero radicand: 0 *)
  rewrite orb_true_r. cbv iota.
  destruct (IeeeIntervalMul2.xval_2_zero prec emax a0 a1 Ca (eq_pzero_zero prec emax a0 Z)) as [_ [_ Vn]].
  rewrite Vn, sqrt_0, Rabs_R0. change (b2r pzero) with 0.
  split; [apply (canonical_2_zero prec emax); now exists false|].
  split; [reflexivity|]. split; [lra|]. intros _. lra. }
rewrite orb_false_r.
assert (Pa : 0 < b2r a0).
{ destruct Pa0 as [P|P]; [exact P|]. exfalso.
  assert (K : zero a0) by exact (zero_inv prec emax a0 Fa0 (eq_sym P)).
  rewrite (zero_eq_pzero prec emax a0 K) in Z. discriminate Z. }
destruct (bound_core a0 a1 Fa0 Fa1 Pa Na w0 w1 Ew)
  as [Apos [Fw0 [Fw1 [Nw [Fe [Pe [Err [Dist [Wle Sm]]]]]]]]].
set (v := sqrt (b2r a0 + b2r a1)) in *.
destruct M_facts as [M32 [_ [_ EM4]]].
assert (Fnw : fin (neg w1)) by now rewrite (IeeeExt.neg_finite prec emax nan_opp).
assert (Hs' : Rabs (b2r (wrad w0 a0) + b2r (neg w1)) <= 3 * M).
{ rewrite (IeeeExt.neg_value prec emax nan_opp).
  apply Rle_trans with (1 := Rabs_triang _ _). rewrite Rabs_Ropp, (Rabs_pos_eq (b2r (wrad w0 a0))) by exact Pe.
  unfold Rdiv in Sm. lra. }
destruct (add_up_1_small prec emax nan_plus nan_minus nan_abs Hp3 _ _ Fe Fnw Hs') as [Fa _].
assert (Ea := add_up_1_value prec emax nan_plus nan_minus nan_abs Hp2 _ _ Fe Fnw (or_introl Pe) Fa).
destruct (DirectedSum.add_up_1_correct emin prec Hp2 _ _ (b2r_format prec emax (wrad w0 a0))
            (b2r_format prec emax (neg w1))) as [_ Eru].
assert (Ba : Rabs (b2r (add_up_1 (wrad w0 a0) (neg w1))) <= M / 2).
{ rewrite Ea, Eru. apply RU_abs_le.
  - rewrite <- EM4. apply format_bpow_e. lia.
  - rewrite (IeeeExt.neg_value prec emax nan_opp).
    apply Rle_trans with (1 := Rabs_triang _ _). rewrite Rabs_Ropp, (Rabs_pos_eq (b2r (wrad w0 a0))) by exact Pe.
    lra. }
rewrite (IeeeExt.neg_value prec emax nan_opp) in Ea.
assert (Fg : fin g) by (unfold g; now rewrite (IeeeExt.neg_finite prec emax nan_opp)).
assert (Kg : Rabs (b2r w0 + b2r g) <= 7 * M).
{ unfold g. rewrite (IeeeExt.neg_value prec emax nan_opp).
  apply Rle_trans with (1 := Rabs_triang _ _). rewrite Rabs_Ropp. unfold Rdiv in Ba. lra. }
assert (Fc0 : fin c0) by (assert (K := TS Fw0 Fg Kg); cbv beta iota in K; exact K).
destruct (TF Fw0 Fg) as [TF1 _]. destruct (TF1 Fc0) as [Fc1 Ev].
assert (Eg : b2r g = - Model.add_up_1 emin prec tie_even (b2r (wrad w0 a0)) (- b2r w1)).
{ unfold g. rewrite (IeeeExt.neg_value prec emax nan_opp), Ea. reflexivity. }
rewrite Eg in Ev.
generalize (Directed2.outward_down emin prec Hp2 (b2r w0) (b2r w1) (b2r (wrad w0 a0)) v Nw
              (b2r_format prec emax _) Pe Err).
cbv zeta. rewrite <- Ev. cbn [fst snd]. intros [Nc [_ [Lv Tight]]].
assert (Cc : canonical_2 c0 c1) by (left; exact (conj Fc0 (conj Fc1 Nc))).
assert (Tc := normalized_2_tail_rel emin prec _ _ Nc).
destruct (flt c0 pzero) eqn:Lc; cbv iota.
- (* a moved bound below 0: 0, between it and the root *)
  rewrite (lt_xval prec emax), (xval_pzero prec emax), (xval_fin prec emax c0 Fc0) in Lc.
  cbn [xlt] in Lc. apply Rlt_bool_inv in Lc.
  assert (Neg : b2r c0 + b2r c1 < 0).
  { rewrite (Rabs_left (b2r c0)) in Tc by exact Lc. apply Rabs_le_inv in Tc. destruct u_small as [U0 U1].
    assert (K : uu * - b2r c0 <= / 128 * - b2r c0) by (apply Rmult_le_compat_r; lra). lra. }
  change (b2r pzero) with 0. rewrite Rplus_0_r.
  split; [apply (canonical_2_zero prec emax); now exists false|].
  split; [reflexivity|]. split; [apply sqrt_pos|].
  intros [K|K]; [lra|]. specialize (Dist K). lra.
- split; [exact Cc|]. split; [exact Fc0|]. split; [exact Lv|].
  intros [K|K]; [lra|]. apply Rle_trans with (1 := Tight). exact (Dist K).
Qed.

Lemma high_s_spec :
  forall x0 x1 : float, canonical_2 x0 x1 -> fin x0 -> 0 <= b2r x0 ->
  canonical_2 (fst (high_s x0 x1)) (snd (high_s x0 x1)) /\ fin (fst (high_s x0 x1)) /\
  sqrt (b2r x0 + b2r x1) <= b2r (fst (high_s x0 x1)) + b2r (snd (high_s x0 x1)) /\
  (b2r x0 + b2r x1 <= 0 \/ T <= b2r x0 + b2r x1 ->
   b2r (fst (high_s x0 x1)) + b2r (snd (high_s x0 x1)) - sqrt (b2r x0 + b2r x1)
   <= RELp * Rabs (sqrt (b2r x0 + b2r x1)) + ABSp).
Proof.
intros a0 a1 Ca Fa0 Pa0.
assert (Hp2 : (2 <= prec)%Z) by lia. assert (Hp3 : (3 <= prec)%Z) by lia.
destruct RELp_ABSp_nonneg as [R0 A0].
destruct (IeeeIntervalDiv2.operand_finite prec emax a0 a1 Ca Fa0) as [Fa1 [Na _]].
unfold high_s.
destruct (sqrt_2 a0 a1) as [w0 w1] eqn:Ew.
set (g := add_up_1 w1 (wrad w0 a0)).
generalize (two_sum_ord_ieee_finite prec emax nan_plus nan_minus nan_abs Hp2 w0 g)
           (fun Fw Fg K => two_sum_ord_small prec emax nan_plus nan_minus nan_abs Hp3 w0 g Fw Fg K).
destruct (two_sum_ord w0 g) as [c0 c1] eqn:Ec. intros TF TS. cbn [fst snd].
destruct (feq a0 pzero) eqn:Z; cbv iota.
{ destruct (IeeeIntervalMul2.xval_2_zero prec emax a0 a1 Ca (eq_pzero_zero prec emax a0 Z)) as [_ [_ Vn]].
  rewrite Vn, sqrt_0, Rabs_R0. change (b2r pzero) with 0.
  split; [apply (canonical_2_zero prec emax); now exists false|].
  split; [reflexivity|]. split; [lra|]. intros _. lra. }
assert (Pa : 0 < b2r a0).
{ destruct Pa0 as [P|P]; [exact P|]. exfalso.
  assert (K : zero a0) by exact (zero_inv prec emax a0 Fa0 (eq_sym P)).
  rewrite (zero_eq_pzero prec emax a0 K) in Z. discriminate Z. }
assert (L : flt a0 pinf = true) by (rewrite (lt_xval prec emax), (xval_fin prec emax a0 Fa0); reflexivity).
rewrite L. cbv iota.
destruct (bound_core a0 a1 Fa0 Fa1 Pa Na w0 w1 Ew)
  as [Apos [Fw0 [Fw1 [Nw [Fe [Pe [Err [Dist [Wle Sm]]]]]]]]].
set (v := sqrt (b2r a0 + b2r a1)) in *.
destruct M_facts as [M32 [_ [_ EM4]]].
assert (Hs' : Rabs (b2r w1 + b2r (wrad w0 a0)) <= 3 * M).
{ apply Rle_trans with (1 := Rabs_triang _ _). rewrite (Rabs_pos_eq (b2r (wrad w0 a0))) by exact Pe.
  unfold Rdiv in Sm. lra. }
destruct (add_up_1_small prec emax nan_plus nan_minus nan_abs Hp3 _ _ Fw1 Fe Hs') as [Fg _].
fold g in Fg.
assert (Eg := add_up_1_value prec emax nan_plus nan_minus nan_abs Hp2 _ _ Fw1 Fe (or_intror Pe) Fg).
fold g in Eg.
destruct (DirectedSum.add_up_1_correct emin prec Hp2 _ _ (b2r_format prec emax w1)
            (b2r_format prec emax (wrad w0 a0))) as [_ Eru].
assert (Ba : Rabs (b2r g) <= M / 2).
{ rewrite Eg, Eru. apply RU_abs_le.
  - rewrite <- EM4. apply format_bpow_e. lia.
  - apply Rle_trans with (1 := Rabs_triang _ _). rewrite (Rabs_pos_eq (b2r (wrad w0 a0))) by exact Pe.
    lra. }
assert (Kg : Rabs (b2r w0 + b2r g) <= 7 * M).
{ apply Rle_trans with (1 := Rabs_triang _ _). unfold Rdiv in Ba. lra. }
assert (Fc0 : fin c0) by (assert (K := TS Fw0 Fg Kg); cbv beta iota in K; exact K).
destruct (TF Fw0 Fg) as [TF1 _]. destruct (TF1 Fc0) as [Fc1 Ev].
rewrite Eg in Ev.
generalize (Directed2.outward_up emin prec Hp2 (b2r w0) (b2r w1) (b2r (wrad w0 a0)) v Nw
              (b2r_format prec emax _) Pe Err).
cbv zeta. rewrite <- Ev. cbn [fst snd]. intros [Nc [_ [Lv Tight]]].
split; [left; exact (conj Fc0 (conj Fc1 Nc))|]. split; [exact Fc0|]. split; [exact Lv|].
intros [K|K]; [lra|]. apply Rle_trans with (1 := Tight). exact (Dist K).
Qed.

Lemma high_s_inf : forall x1 : float, high_s (B754_infinity prec emax false) x1 = (pinf, pzero).
Proof.
intros x1. unfold high_s. destruct (sqrt_2 (B754_infinity prec emax false) x1) as [w0 w1].
destruct (two_sum_ord w0 (add_up_1 w1 (wrad w0 (B754_infinity prec emax false)))) as [c0 c1].
reflexivity.
Qed.

(** * The listing *)

Lemma interval_sqrt_2_eq :
  forall xl0 xl1 xu0 xu1 : float,
  interval_sqrt_2 xl0 xl1 xu0 xu1 =
  (if andb (flt xl0 pinf) (fle pzero xu0)
   then fst (low_s (if flt pzero xl0 then xl0 else pzero) (if flt pzero xl0 then xl1 else pzero))
   else pinf,
   if andb (flt xl0 pinf) (fle pzero xu0)
   then snd (low_s (if flt pzero xl0 then xl0 else pzero) (if flt pzero xl0 then xl1 else pzero))
   else pzero,
   if andb (flt xl0 pinf) (fle pzero xu0) then fst (high_s xu0 xu1) else neg pinf,
   if andb (flt xl0 pinf) (fle pzero xu0) then snd (high_s xu0 xu1) else pzero).
Proof.
intros xl0 xl1 xu0 xu1.
unfold IeeeModel.interval_sqrt_2, low_s, high_s, wrad, oq, IeeeIntervalDiv2.oqg.
cbv zeta.
repeat match goal with
       | |- context [sqrt_2 ?a ?b] => destruct (sqrt_2 a b); cbv beta iota
       end.
repeat match goal with
       | |- context [two_sum_ord ?a ?b] => destruct (two_sum_ord a b); cbv beta iota
       end.
reflexivity.
Qed.

(** * The result *)

(* The exact range, and the condition radicand_large of the claim on one bound. *)
Definition SS (xl0 xl1 xu0 xu1 : float) : R -> Prop :=
  range_1 (fun x : R => sqrt x) (fun x : R => in_interval_2 xl0 xl1 xu0 xu1 x /\ 0 <= x).

Definition slarge (x0 x1 : float) : Prop :=
  fin x0 -> b2r x0 + b2r x1 <= 0 \/ T <= b2r x0 + b2r x1.

(* A member of the exact range of an operand bounded above is at most 2^(emax - 1). *)
Lemma range_small :
  forall xl0 xl1 xu0 xu1 : float, interval_2 xl0 xl1 xu0 xu1 -> fin xu0 ->
  forall z : R, SS xl0 xl1 xu0 xu1 z -> Rabs z <= H2.
Proof.
intros xl0 xl1 xu0 xu1 IX Fu z [x [[Hx Px] Ez]].
assert (NX : interval_nonempty_2 xl0 xl1 xu0 xu1).
{ destruct IX as [[E1 _]|NX]; [|exact NX]. exfalso. rewrite E1 in Hx. destruct Hx as [K _].
  discriminate K. }
destruct (IeeeIntervalDiv2.nonempty2_facts prec emax _ _ _ _ NX) as [_ [Cu _]].
destruct (IeeeIntervalDiv2.operand_finite prec emax xu0 xu1 Cu Fu) as [_ [Nu Eu]].
destruct Hx as [_ Hu]. rewrite Eu in Hu. cbn [xle] in Hu. apply Rle_bool_inv in Hu.
assert (TU := normalized_2_tail_rel emin prec _ _ Nu). apply Rabs_le_inv in TU.
assert (Ab := abs_B2R_lt_emax prec emax xu0).
assert (R1 := Rle_abs (b2r xu0)).
destruct u_small as [U0 U1].
assert (UA : uu * Rabs (b2r xu0) <= / 128 * Rabs (b2r xu0)) by (apply Rmult_le_compat_r; [apply Rabs_pos|lra]).
assert (Xb : x <= 2 * bpow radix2 emax) by lra.
rewrite Ez. cbv beta. rewrite Rabs_pos_eq by apply sqrt_pos.
destruct M_facts as [M32 [_ [EH2 _]]]. rewrite EH2.
assert (K := sqrt_small x Px Xb). lra.
Qed.

Lemma H2_le_omega : H2 <= omega prec emax.
Proof.
unfold omega.
assert (K : bpow radix2 (emax - prec) <= bpow radix2 (emax - 1)) by (apply bpow_le; lia).
assert (E : bpow radix2 emax = 2 * bpow radix2 (emax - 1)).
{ replace emax with (emax - 1 + 1)%Z at 1 by ring. rewrite bpow_plus. change (bpow radix2 1) with 2. ring. }
lra.
Qed.

(* The kernel on a canonical operand: the claims I1 to I5 with the exact range of the root. *)
Lemma interval_sqrt_2_all :
  forall xl0 xl1 xu0 xu1 : float, interval_2 xl0 xl1 xu0 xu1 ->
  let '(zl0, zl1, zu0, zu1) := interval_sqrt_2 xl0 xl1 xu0 xu1 in
  interval_2 zl0 zl1 zu0 zu1 /\
  (interval_empty_2 zl0 zl1 zu0 zu1 <-> forall z : R, ~ SS xl0 xl1 xu0 xu1 z) /\
  (forall z : R, SS xl0 xl1 xu0 xu1 z -> in_interval_2 zl0 zl1 zu0 zu1 z) /\
  (forall lo hi : R, range_lower (SS xl0 xl1 xu0 xu1) (XFin lo) ->
     range_upper (SS xl0 xl1 xu0 xu1) (XFin hi) -> slarge xl0 xl1 /\ slarge xu0 xu1 ->
     interval_bounded_2 zl0 zl1 zu0 zu1 ->
     lo - (b2r zl0 + b2r zl1) <= RELp * Rabs lo + ABSp /\
     (b2r zu0 + b2r zu1) - hi <= RELp * Rabs hi + ABSp) /\
  ((exists z : R, SS xl0 xl1 xu0 xu1 z) ->
     (range_lower (SS xl0 xl1 xu0 xu1) (XInf true) -> xv2 zl0 zl1 = XInf true) /\
     (range_upper (SS xl0 xl1 xu0 xu1) (XInf false) -> xv2 zu0 zu1 = XInf false)) /\
  ((exists z : R, SS xl0 xl1 xu0 xu1 z) ->
     (forall z : R, SS xl0 xl1 xu0 xu1 z -> Rabs z <= H2) ->
     interval_bounded_2 xl0 xl1 xu0 xu1 -> interval_bounded_2 zl0 zl1 zu0 zu1).
Proof.
intros xl0 xl1 xu0 xu1 IX. rewrite interval_sqrt_2_eq. cbv beta iota.
apply (IeeeIntervalDiv2.result_of_range_g prec emax RELp ABSp (SS xl0 xl1 xu0 xu1)
         (slarge xl0 xl1 /\ slarge xu0 xu1) (interval_bounded_2 xl0 xl1 xu0 xu1)).
- intros E.
  assert (K : andb (flt xl0 pinf) (fle pzero xu0) = false).
  { destruct (andb (flt xl0 pinf) (fle pzero xu0)) eqn:K; [|reflexivity]. exfalso.
    apply andb_true_iff in K. destruct K as [Kx Ku].
    assert (NX : interval_nonempty_2 xl0 xl1 xu0 xu1).
    { destruct IX as [[E1 _]|NX]; [|exact NX]. rewrite E1 in Kx. elim (diff_false_true Kx). }
    destruct (IeeeIntervalDiv2.nonempty2_facts prec emax _ _ _ _ NX) as [Cl [Cu [Nl Nu]]].
    rewrite (IeeeIntervalDiv2.cmp_le_0x prec emax prec_ge_7 xu0 xu1 Cu Nu) in Ku.
    destruct (xnonempty_member _ _ (proj2 (proj2 NX))) as [m [M1 M2]].
    apply (E (sqrt (Rmax m 0))). exists (Rmax m 0).
    split; [|reflexivity]. split; [split|apply Rmax_r].
    + apply xle_trans with (XFin m); [exact M1|]. cbn [xle]. apply Rle_bool_true. apply Rmax_l.
    + destruct (Rle_or_lt m 0) as [Mn|Mp].
      * rewrite Rmax_right by exact Mn. exact Ku.
      * rewrite Rmax_left by lra. exact M2. }
  rewrite K. cbv iota.
  split; [reflexivity|split; [now exists false|split; [reflexivity|now exists false]]].
- intros [z [x [[Hx Px] Ez]]].
  assert (NX : interval_nonempty_2 xl0 xl1 xu0 xu1).
  { destruct IX as [[E1 _]|NX]; [|exact NX]. exfalso. rewrite E1 in Hx. destruct Hx as [K _].
    discriminate K. }
  destruct (IeeeIntervalDiv2.nonempty2_facts prec emax _ _ _ _ NX) as [Cl [Cu [Nl Nu]]].
  destruct (nonempty_facts _ _ (proj2 (proj2 NX))) as [Na [Nb [Lab [Ua Lb]]]].
  assert (U0 : xle (XFin 0) (xv2 xu0 xu1) = true).
  { apply xle_trans with (XFin x); [cbn [xle]; apply Rle_bool_true; exact Px|exact (proj2 Hx)]. }
  assert (K : andb (flt xl0 pinf) (fle pzero xu0) = true).
  { rewrite (IeeeIntervalDiv2.cmp_lt_xinf prec emax prec_ge_7 xl0 xl1 Cl Nl), Ua,
            (IeeeIntervalDiv2.cmp_le_0x prec emax prec_ge_7 xu0 xu1 Cu Nu), U0.
    reflexivity. }
  rewrite K. cbv iota.
  assert (Low : exists lo : xreal, range_lower (SS xl0 xl1 xu0 xu1) lo /\
                low_okg RELp ABSp
                  (fst (low_s (if flt pzero xl0 then xl0 else pzero) (if flt pzero xl0 then xl1 else pzero)))
                  (snd (low_s (if flt pzero xl0 then xl0 else pzero) (if flt pzero xl0 then xl1 else pzero)))
                  lo (slarge xl0 xl1 /\ slarge xu0 xu1) (interval_bounded_2 xl0 xl1 xu0 xu1)).
  { destruct (flt pzero xl0) eqn:P; cbv iota.
    - (* a lower bound above 0 *)
      assert (P' := P). rewrite (IeeeIntervalDiv2.cmp_lt_0x prec emax prec_ge_7 xl0 xl1 Cl Nl) in P'.
      destruct (xlt_0_inf _ P' Ua) as [ra [Ea Pa]].
      assert (Fa : fin xl0).
      { apply (IeeeIntervalDiv2.fin2_of_nonneg prec emax xl0 xl1); [|exact Ua].
        rewrite Ea. cbn [xle]. apply Rle_bool_true. lra. }
      rewrite (lt_xval prec emax), (xval_pzero prec emax), (xval_fin prec emax xl0 Fa) in P.
      cbn [xlt] in P. apply Rlt_bool_inv in P.
      destruct (IeeeIntervalDiv2.operand_finite prec emax xl0 xl1 Cl Fa) as [_ [_ El]].
      rewrite El in Ea. injection Ea as Ra.
      destruct (low_s_spec xl0 xl1 Cl Fa ltac:(lra)) as [C1 [F1 [L1 T1]]].
      exists (XFin (sqrt ra)). split.
      + replace (SS xl0 xl1 xu0 xu1) with (rset (XFin ra) (xv2 xu0 xu1))
          by (unfold SS, rset, in_interval_2; rewrite El, Ra; reflexivity).
        apply rset_lower_pos; [exact Pa|]. rewrite <- Ra, <- El. exact (proj2 (proj2 NX)).
      + split; [exact C1|]. split.
        * rewrite (xval_2_fin prec emax _ _ F1). cbn [xle]. apply Rle_bool_true. rewrite <- Ra. exact L1.
        * split.
          -- intros r Er [Lx _] _. injection Er as Er. subst r. rewrite <- Ra. apply T1. exact (Lx Fa).
          -- intros r _ _. exact F1.
    - (* a lower bound at most 0: the root of 0 *)
      assert (A0 : xle (xv2 xl0 xl1) (XFin 0) = true).
      { rewrite (IeeeIntervalDiv2.cmp_lt_0x prec emax prec_ge_7 xl0 xl1 Cl Nl) in P.
        exact (xlt_0_false _ Na P). }
      destruct (low_s_spec pzero pzero (canonical_2_zero prec emax pzero (ex_intro _ false eq_refl))
                  eq_refl (Rle_refl 0)) as [C1 [F1 [L1 T1]]].
      change (b2r pzero) with 0 in L1, T1. rewrite Rplus_0_r, sqrt_0 in L1, T1.
      exists (XFin 0). split.
      + exact (rset_lower_0 _ _ A0 U0).
      + split; [exact C1|]. split.
        * rewrite (xval_2_fin prec emax _ _ F1). cbn [xle]. apply Rle_bool_true. exact L1.
        * split.
          -- intros r Er _ _. injection Er as Er. subst r. apply T1. left. apply Rle_refl.
          -- intros r _ _. exact F1. }
  assert (High : exists hi : xreal, range_upper (SS xl0 xl1 xu0 xu1) hi /\
                 high_okg RELp ABSp (fst (high_s xu0 xu1)) (snd (high_s xu0 xu1)) hi
                   (slarge xl0 xl1 /\ slarge xu0 xu1) (interval_bounded_2 xl0 xl1 xu0 xu1)).
  { destruct (finite_dec prec emax xu0) as [Fu|Fu].
    - destruct (IeeeIntervalDiv2.operand_finite prec emax xu0 xu1 Cu Fu) as [_ [_ Eu]].
      assert (Pu : 0 <= b2r xu0 + b2r xu1).
      { assert (K' := U0). rewrite Eu in K'. cbn [xle] in K'. now apply Rle_bool_inv. }
      assert (P0 : 0 <= b2r xu0).
      { assert (K' := U0). rewrite <- (IeeeIntervalDiv2.cmp_le_0x prec emax prec_ge_7 xu0 xu1 Cu Nu) in K'.
        rewrite (le_xval prec emax), (xval_pzero prec emax), (xval_fin prec emax xu0 Fu) in K'.
        cbn [xle] in K'. now apply Rle_bool_inv. }
      destruct (high_s_spec xu0 xu1 Cu Fu P0) as [C1 [F1 [L1 T1]]].
      exists (XFin (sqrt (b2r xu0 + b2r xu1))). split.
      + replace (SS xl0 xl1 xu0 xu1) with (rset (xv2 xl0 xl1) (XFin (b2r xu0 + b2r xu1)))
          by (unfold SS, rset, in_interval_2; rewrite Eu; reflexivity).
        apply rset_upper_fin; [exact Pu|]. rewrite <- Eu. exact (proj2 (proj2 NX)).
      + split; [exact C1|]. split.
        * rewrite (xval_2_fin prec emax _ _ F1). cbn [xle]. apply Rle_bool_true. exact L1.
        * split.
          -- intros r Er [_ Lu] _. injection Er as Er. subst r. apply T1. exact (Lu Fu).
          -- intros r _ _. exact F1.
    - destruct (IeeeIntervalDiv2.operand_infinite prec emax xu0 xu1 Cu Nu Fu) as [s [Es Eu]].
      destruct s.
      + rewrite Eu in U0. discriminate U0.
      + exists (XInf false). split.
        * replace (SS xl0 xl1 xu0 xu1) with (rset (xv2 xl0 xl1) (XInf false))
            by (unfold SS, rset, in_interval_2; rewrite Eu; reflexivity).
          apply rset_upper_inf. rewrite <- Eu. exact (proj2 (proj2 NX)).
        * rewrite Es, high_s_inf. exact (IeeeIntervalDiv2.high_ok2_inf prec emax RELp ABSp _ _). }
  destruct Low as [lo [Lo Ol]]. destruct High as [hi [Hi Oh]].
  exists lo, hi. split; [exact Lo|split; [exact Hi|split; [exact Ol|exact Oh]]].
Qed.

(* The constants of the claim as the statement writes them: /x for 1/x. *)
Lemma RELp_eq : RELp = REL (/ ((1 - uu) ^ 3 * (1 - cs)) * (1 + 2 * uu) + et) (plus_up Cs).
Proof. unfold RELp, plus_up, Gs, Rdiv. rewrite Rmult_1_l. reflexivity. Qed.

Lemma ABSp_eq :
  ABSp = ABS (/ ((1 - uu) ^ 3 * (1 - cs)) * (1 + 2 * uu) + et) (plus_up Cs)
             (plus_up (et / (2 * uu))
              + (1 + uu) * (/ ((1 - uu) ^ 3 * (1 - cs)) * (1 + 2 * uu) + et) * et / (2 * uu)).
Proof. unfold ABSp, HN. rewrite Nr_eq. unfold plus_up, Gs, Rdiv. rewrite Rmult_1_l. f_equal; ring. Qed.

End IeeeIntervalSqrt2.

(** * The generated statement *)

Theorem interval_sqrt_2_correct : interval_sqrt_2_spec.
Proof.
intros prec emax Hp0 He nan_plus nan_minus nan_opp nan_abs nan_fma nan_div nan_sqrt Hp
       xl0 xl1 xu0 xu1 IX.
generalize (interval_sqrt_2_all prec emax nan_plus nan_minus nan_opp nan_abs nan_fma nan_div nan_sqrt Hp
              xl0 xl1 xu0 xu1 IX).
destruct (IeeeModel.interval_sqrt_2 prec emax nan_plus nan_minus nan_opp nan_abs nan_fma nan_div nan_sqrt
            xl0 xl1 xu0 xu1) as [[[zl0 zl1] zu0] zu1].
intros [I1 [I2 [I3 [I4 [I4' I5]]]]].
split; [exact I1|split; [exact I2|split]].
- intros x Hx Px. apply I3. exists x. split; [split; [exact Hx|exact Px]|reflexivity].
- split; [|split].
  + intros _ lo hi Lo Hi L1 L2 BZ.
    destruct (I4 lo hi Lo Hi (conj L1 L2) BZ) as [K1 K2].
    rewrite (RELp_eq prec emax), (ABSp_eq prec emax) in K1, K2.
    exact (conj K1 K2).
  + exact I4'.
  + intros BX. assert (Fu := proj2 BX). split.
    * intros BZ.
      assert (Ne : exists z : R, SS prec emax xl0 xl1 xu0 xu1 z).
      { destruct (classic (exists z : R, SS prec emax xl0 xl1 xu0 xu1 z)) as [N|N]; [exact N|].
        exfalso. assert (E : interval_empty_2 zl0 zl1 zu0 zu1).
        { apply I2. intros z Hz. apply N. now exists z. }
        destruct E as [E0 _]. destruct BZ as [F0 _]. rewrite E0 in F0. discriminate F0. }
      split; [exact Ne|]. intros z Hz.
      apply Rle_trans with (bpow radix2 (emax - 1)).
      -- exact (range_small prec emax Hp xl0 xl1 xu0 xu1 IX Fu z Hz).
      -- exact (H2_le_omega prec emax Hp).
    * intros [Ne W]. apply (I5 Ne); [|exact BX].
      intros z Hz. exact (range_small prec emax Hp xl0 xl1 xu0 xu1 IX Fu z Hz).
Qed.
