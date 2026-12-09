(* The lemmas of magnitudes of the two-limb sum family (docs/developer/design/upward-multi.md,
   "How they are to be proved", step "in range"): in the real model of Upward2RealSum.v (numbers
   of the format FLT_exp emin prec, emin = 3 - emax - prec, RU rounding toward +infinity, no
   largest number), one lane of the sum and one lane of the sum with a number, on operands whose
   heads are within Omega and whose exact sum is at most 2^(emax-1) in magnitude, compute only
   values below 2^emax in magnitude, and a head below Omega. That is the hypothesis of the bridge
   rounded upward (IeeeBridgeUp.v), through which the IEEE run of the kernel is the real run, and
   the hypothesis under which the listing's select on big keeps the second limb.

   Notation: M = 2^emax, H = 2^(emax-1), eps = 2^(emax-prec), the spacing of the numbers of the
   binade [2^(emax-1), 2^emax), and Omega = M - eps, the largest finite number of the IEEE
   format. A lane adds the upper pairs (a, al) and (b, bl): a and b are numbers of the format of
   magnitude at most Omega, al and bl their second limbs, upper-normalized (a = RU(a + al)), and
   L = (a + al) + (b + bl) the exact sum.

   What is proved, for prec >= 6 and prec < emax:
   - RU_gap: below M in magnitude, rounding up moves a real number by less than eps (the
     error of a rounding is below one unit in the last place, Flocq's error_lt_ulp, and
     the unit in the last place below M is at most eps);
   - tail_eps: a second limb is in [-4 eps, 0] (tail_bound of Upward2RealSum.v: -al <=
     2 eta + 3 u |a|, with eta = 2^emin <= eps / 2 and u |a| <= u M = eps);
   - add_lane_mag: with |L| <= H, the twenty values one lane of upward_add_2 rounds
     (add_2_lane_rounded of IeeeUpward2Glue.v) are below M in magnitude, and the head of the
     lane, fst (add_r a al b bl), is below Omega in magnitude;
   - add_num_lane_mag: the same for one lane of upward_add_num_2, the sum of (a, al) and a
     number b (the second limb of b is 0): its eleven rounded values (add_num_lane_rounded,
     defined here with the listing's names) and the head fst (add_num_lane a al b).

   How: every value of the lane is one rounding up RU(x) of an exact x; RU(x) >= x, and
   RU(x) <= g for every number g of the format at least x (Upward2RealSum.RU_least). Each error
   term is the rounding of the difference of a sum and its rounded value, -b - (s - (a + b)) for
   ar1 = RU(a - s): it is between -b - eps and -b, so RU of it is too, since -b is a number of
   the format. Only the three sums that carry the magnitude of L (s, v and the head h) need
   RU_gap; the others are bounded by a number of the format above them (0, -b, -hi, -c, -s, -w,
   -v). The bounds are then linear in eps, M and H, with 64 eps <= M (prec >= 6): the head is in
   (-H - 18 eps, H + 11 eps), below Omega = M - eps since 19 eps <= H. *)
From Stdlib Require Import Reals ZArith List Lia Lra Psatz.
From Flocq Require Import Core.
From Kairn.Gen Require Import Statements.
From Kairn Require Import IeeeVocabulary IeeeUpward2Glue.
From Kairn Require Upward2RealSum.
Import ListNotations.
Open Scope R_scope.

(* The values one lane of upward_add_num_2 rounds up, in the real model, with the names of the
   listing: the head xh, its second limb xl and the number tt (t on lane 0, -t on lane 1). Its
   one minimum e is not listed: it is one of its operands. *)
Definition add_num_lane_rounded (emin prec : Z) (xh xl tt : R) : list R :=
  let s := RU emin prec (xh + tt) in
  let ar1 := RU emin prec (xh - s) in
  let at1 := RU emin prec (ar1 + tt) in
  let ar2 := RU emin prec (tt - s) in
  let at2 := RU emin prec (ar2 + xh) in
  let e := Rmin at1 at2 in
  let c := RU emin prec (e + xl) in
  let h := RU emin prec (s + c) in
  let br1 := RU emin prec (s - h) in
  let bt1 := RU emin prec (br1 + c) in
  let br2 := RU emin prec (c - h) in
  let bt2 := RU emin prec (br2 + s) in
  [s; ar1; at1; ar2; at2; c; h; br1; bt1; br2; bt2].

Section Magnitudes.
Variable prec emax : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.
Context {prec_lt_emax_ : BinarySingleNaN.Prec_lt_emax prec emax}.
Hypothesis prec_ge_6 : (6 <= prec)%Z.

Notation emin := (3 - emax - prec)%Z.
Notation fexp := (FLT_exp emin prec).
Notation format := (generic_format radix2 fexp).
Notation RUf := (round radix2 fexp Zceil).
Notation M := (bpow radix2 emax).
Notation H := (bpow radix2 (emax - 1)).
Notation eps := (bpow radix2 (emax - prec)).
Notation Om := (omega prec emax).

Lemma prec_lt_emax_Z : (prec < emax)%Z.
Proof. exact prec_lt_emax_. Qed.

(** * The constants *)

Lemma eps_pos : 0 < eps.
Proof. apply bpow_gt_0. Qed.

Lemma eps_M : 64 * eps <= M.
Proof.
assert (E : M = eps * bpow radix2 prec) by (rewrite <- bpow_plus; f_equal; ring).
assert (K : 64 <= bpow radix2 prec) by (change 64 with (bpow radix2 6); apply bpow_le; lia).
rewrite E. generalize eps_pos. nra.
Qed.

Lemma H_M : M = 2 * H.
Proof.
change 2 with (bpow radix2 1). rewrite <- bpow_plus. f_equal. ring.
Qed.

Lemma Om_M : Om = M - eps.
Proof. reflexivity. Qed.

Lemma eta_eps : 2 * bpow radix2 emin <= eps.
Proof.
generalize prec_lt_emax_Z. intros P.
change 2 with (bpow radix2 1). rewrite <- bpow_plus. apply bpow_le. lia.
Qed.

(** * Rounding up below M *)

Lemma RU_gap : forall z : R, Rabs z < M -> RUf z < z + eps.
Proof.
intros z Hz. generalize prec_lt_emax_Z. intros P.
assert (G := Upward2RealSum.RU_ge emin prec z).
destruct (Req_dec z 0) as [Z|Z].
- subst z. rewrite round_0 by auto with typeclass_instances. generalize eps_pos. lra.
- assert (E := error_lt_ulp radix2 fexp Zceil z Z).
  rewrite ulp_neq_0 in E by exact Z.
  assert (K : (cexp radix2 fexp z <= emax - prec)%Z).
  { unfold cexp, FLT_exp. assert (Mz := mag_le_bpow radix2 z emax Z Hz). lia. }
  assert (B := bpow_le radix2 _ _ K).
  rewrite Rabs_pos_eq in E by lra. lra.
Qed.

(* A second limb of an upper-normalized pair whose head is at most Omega in magnitude. *)
Lemma tail_eps :
  forall h l : R, format h -> Upward2RealSum.upper_normalized emin prec h l -> Rabs h <= Om ->
  - 4 * eps <= l <= 0.
Proof.
intros h l Fh N Bh.
assert (Hu64 : bpow radix2 (- prec) <= / 64).
{ apply Rle_trans with (bpow radix2 (-6)); [apply bpow_le; lia | right; reflexivity]. }
destruct (Upward2RealSum.tail_bound emin prec h l Fh N Hu64) as [L T].
assert (U : bpow radix2 (- prec) * Rabs h <= eps).
{ apply Rle_trans with (bpow radix2 (- prec) * M).
  - apply Rmult_le_compat_l; [apply bpow_ge_0|]. rewrite Om_M in Bh. generalize eps_pos. lra.
  - right. rewrite <- bpow_plus. f_equal. ring. }
generalize eta_eps. intros E. split; [|exact L]. nra.
Qed.

Lemma Rmax_format : forall x y : R, format x -> format y -> format (Rmax x y).
Proof. intros x y Fx Fy. unfold Rmax. destruct (Rle_dec x y); assumption. Qed.

Lemma RU_fmt_opp : forall x : R, format (- RUf x).
Proof. intros x. apply generic_format_opp. apply (Upward2RealSum.RU_fmt emin prec). Qed.

(* The two bounds of a rounding up: from below by its operand, from above by any number of the
   format at least its operand; and from above below M by its operand plus eps. *)
Local Ltac ge_ x := apply (Upward2RealSum.RU_ge emin prec x).
Local Ltac le_ := apply (Upward2RealSum.RU_least emin prec).
Local Ltac gap_ := apply RU_gap; apply Rabs_def1; lra.

(** * One lane of the sum *)

Theorem add_lane_mag :
  forall a al b bl : R,
  format a -> format al -> format b -> format bl ->
  Upward2RealSum.upper_normalized emin prec a al ->
  Upward2RealSum.upper_normalized emin prec b bl ->
  Rabs a <= Om -> Rabs b <= Om ->
  Rabs ((a + al) + (b + bl)) <= H ->
  below_emax emax (add_2_lane_rounded emin prec a al b bl) /\
  Rabs (fst (Upward2RealSum.add_r emin prec a al b bl)) < Om.
Proof.
intros a al b bl Fa Fal Fb Fbl Na Nb Ba Bb BL.
assert (He := eps_pos). assert (HM := eps_M). assert (HH := H_M). assert (HO := Om_M).
destruct (tail_eps a al Fa Na Ba) as [Ta1 Ta2].
destruct (tail_eps b bl Fb Nb Bb) as [Tb1 Tb2].
apply Rabs_le_inv in Ba. apply Rabs_le_inv in Bb. apply Rabs_le_inv in BL.
unfold below_emax, add_2_lane_rounded.
cbv [Upward2RealSum.add_r Upward2RealSum.two_sum Upward2RealSum.two_sum_nonpos
     Upward2RealSum.fast_two_sum Upward2RealSum.add_up Upward2RealSum.sub_up fst snd
     Statements.RU].
set (s := RUf (a + b)).
set (ar1 := RUf (a - s)).
set (at1 := RUf (ar1 + b)).
set (ar2 := RUf (b - s)).
set (at2 := RUf (ar2 + a)).
set (e := Rmin at1 at2).
set (lo := Rmin al bl).
set (hi := Rmax al bl).
set (t := RUf (lo + hi)).
set (br := RUf (lo - t)).
set (f := RUf (br + hi)).
set (c := RUf (e + t)).
set (v := RUf (s + c)).
set (cr1 := RUf (s - v)).
set (ct1 := RUf (cr1 + c)).
set (cr2 := RUf (c - v)).
set (ct2 := RUf (cr2 + s)).
set (g := Rmin ct1 ct2).
set (w := RUf (f + g)).
set (h := RUf (v + w)).
set (dr1 := RUf (v - h)).
set (dt1 := RUf (dr1 + w)).
set (dr2 := RUf (w - h)).
set (dt2 := RUf (dr2 + v)).
(* s = RU(a + b) *)
assert (S1 : a + b <= s) by (unfold s; ge_ (a + b)).
assert (S2 : s < a + b + eps) by (unfold s; gap_).
assert (Fs : format s) by apply (Upward2RealSum.RU_fmt emin prec).
(* (ar1, at1) and (ar2, at2) *)
assert (A1 : a - s <= ar1) by (unfold ar1; ge_ (a - s)).
assert (A2 : ar1 <= - b) by (unfold ar1; le_; [now apply generic_format_opp|lra]).
assert (T1 : ar1 + b <= at1) by (unfold at1; ge_ (ar1 + b)).
assert (T2 : at1 <= 0) by (unfold at1; le_; [apply generic_format_0|lra]).
assert (A3 : b - s <= ar2) by (unfold ar2; ge_ (b - s)).
assert (A4 : ar2 <= - a) by (unfold ar2; le_; [now apply generic_format_opp|lra]).
assert (T3 : ar2 + a <= at2) by (unfold at2; ge_ (ar2 + a)).
assert (T4 : at2 <= 0) by (unfold at2; le_; [apply generic_format_0|lra]).
assert (E1 : e <= 0) by (unfold e; generalize (Rmin_l at1 at2); lra).
assert (E2 : - eps < e) by (unfold e; apply Rmin_glb_lt; lra).
(* (t, f) = two_sum_nonpos(al, bl) *)
assert (LH : lo + hi = al + bl) by apply Upward2RealSum.Rmin_Rmax_sum.
assert (Flo : format lo) by (apply (Upward2RealSum.Rmin_format emin prec); assumption).
assert (Fhi : format hi) by (apply Rmax_format; assumption).
assert (Lo1 : - 4 * eps <= lo) by (unfold lo; apply Rmin_glb; lra).
assert (Lo2 : lo <= 0) by (unfold lo; generalize (Rmin_l al bl); lra).
assert (Hi1 : - 4 * eps <= hi) by (unfold hi; generalize (Rmax_l al bl); lra).
assert (Hi2 : hi <= 0) by (unfold hi; apply Rmax_lub; lra).
assert (T5 : lo + hi <= t) by (unfold t; ge_ (lo + hi)).
assert (T6 : t <= 0) by (unfold t; le_; [apply generic_format_0|lra]).
assert (B1 : lo - t <= br) by (unfold br; ge_ (lo - t)).
assert (B2 : br <= - hi) by (unfold br; le_; [now apply generic_format_opp|lra]).
assert (F1 : br + hi <= f) by (unfold f; ge_ (br + hi)).
assert (F2 : f <= 0) by (unfold f; le_; [apply generic_format_0|lra]).
(* c, then (v, g) = two_sum(s, c) *)
assert (C1 : e + t <= c) by (unfold c; ge_ (e + t)).
assert (C2 : c <= 0) by (unfold c; le_; [apply generic_format_0|lra]).
assert (V1 : s + c <= v) by (unfold v; ge_ (s + c)).
assert (V2 : v < s + c + eps) by (unfold v; gap_).
assert (R1 : s - v <= cr1) by (unfold cr1; ge_ (s - v)).
assert (R2 : cr1 <= - c) by (unfold cr1; le_; [apply RU_fmt_opp|lra]).
assert (K1 : cr1 + c <= ct1) by (unfold ct1; ge_ (cr1 + c)).
assert (K2 : ct1 <= 0) by (unfold ct1; le_; [apply generic_format_0|lra]).
assert (R3 : c - v <= cr2) by (unfold cr2; ge_ (c - v)).
assert (R4 : cr2 <= - s) by (unfold cr2; le_; [apply RU_fmt_opp|lra]).
assert (K3 : cr2 + s <= ct2) by (unfold ct2; ge_ (cr2 + s)).
assert (K4 : ct2 <= 0) by (unfold ct2; le_; [apply generic_format_0|lra]).
assert (G1 : g <= 0) by (unfold g; generalize (Rmin_l ct1 ct2); lra).
assert (G2 : - eps < g) by (unfold g; apply Rmin_glb_lt; lra).
(* w, then (h, l) = two_sum(v, w) *)
assert (W1 : f + g <= w) by (unfold w; ge_ (f + g)).
assert (W2 : w <= 0) by (unfold w; le_; [apply generic_format_0|lra]).
assert (H1 : v + w <= h) by (unfold h; ge_ (v + w)).
assert (H2 : h < v + w + eps) by (unfold h; gap_).
assert (D1 : v - h <= dr1) by (unfold dr1; ge_ (v - h)).
assert (D2 : dr1 <= - w) by (unfold dr1; le_; [apply RU_fmt_opp|lra]).
assert (D3 : dr1 + w <= dt1) by (unfold dt1; ge_ (dr1 + w)).
assert (D4 : dt1 <= 0) by (unfold dt1; le_; [apply generic_format_0|lra]).
assert (D5 : w - h <= dr2) by (unfold dr2; ge_ (w - h)).
assert (D6 : dr2 <= - v) by (unfold dr2; le_; [apply RU_fmt_opp|lra]).
assert (D7 : dr2 + v <= dt2) by (unfold dt2; ge_ (dr2 + v)).
assert (D8 : dt2 <= 0) by (unfold dt2; le_; [apply generic_format_0|lra]).
clearbody s ar1 at1 ar2 at2 e lo hi t br f c v cr1 ct1 cr2 ct2 g w h dr1 dt1 dr2 dt2.
split.
- repeat (apply Forall_cons; [cbv beta; apply Rabs_def1; lra|]). apply Forall_nil.
- apply Rabs_def1; lra.
Qed.

(** * One lane of the sum with a number *)

Theorem add_num_lane_mag :
  forall a al b : R,
  format a -> format al -> format b ->
  Upward2RealSum.upper_normalized emin prec a al ->
  Rabs a <= Om -> Rabs b <= Om ->
  Rabs ((a + al) + b) <= H ->
  below_emax emax (add_num_lane_rounded emin prec a al b) /\
  Rabs (fst (Upward2RealSum.add_num_lane emin prec a al b)) < Om.
Proof.
intros a al b Fa Fal Fb Na Ba Bb BL.
assert (He := eps_pos). assert (HM := eps_M). assert (HH := H_M). assert (HO := Om_M).
destruct (tail_eps a al Fa Na Ba) as [Ta1 Ta2].
apply Rabs_le_inv in Ba. apply Rabs_le_inv in Bb. apply Rabs_le_inv in BL.
unfold below_emax, add_num_lane_rounded.
cbv [Upward2RealSum.add_num_lane Upward2RealSum.two_sum Upward2RealSum.add_up
     Upward2RealSum.sub_up fst snd Statements.RU].
set (s := RUf (a + b)).
set (ar1 := RUf (a - s)).
set (at1 := RUf (ar1 + b)).
set (ar2 := RUf (b - s)).
set (at2 := RUf (ar2 + a)).
set (e := Rmin at1 at2).
set (c := RUf (e + al)).
set (h := RUf (s + c)).
set (br1 := RUf (s - h)).
set (bt1 := RUf (br1 + c)).
set (br2 := RUf (c - h)).
set (bt2 := RUf (br2 + s)).
assert (S1 : a + b <= s) by (unfold s; ge_ (a + b)).
assert (S2 : s < a + b + eps) by (unfold s; gap_).
assert (A1 : a - s <= ar1) by (unfold ar1; ge_ (a - s)).
assert (A2 : ar1 <= - b) by (unfold ar1; le_; [now apply generic_format_opp|lra]).
assert (T1 : ar1 + b <= at1) by (unfold at1; ge_ (ar1 + b)).
assert (T2 : at1 <= 0) by (unfold at1; le_; [apply generic_format_0|lra]).
assert (A3 : b - s <= ar2) by (unfold ar2; ge_ (b - s)).
assert (A4 : ar2 <= - a) by (unfold ar2; le_; [now apply generic_format_opp|lra]).
assert (T3 : ar2 + a <= at2) by (unfold at2; ge_ (ar2 + a)).
assert (T4 : at2 <= 0) by (unfold at2; le_; [apply generic_format_0|lra]).
assert (E1 : e <= 0) by (unfold e; generalize (Rmin_l at1 at2); lra).
assert (E2 : - eps < e) by (unfold e; apply Rmin_glb_lt; lra).
assert (C1 : e + al <= c) by (unfold c; ge_ (e + al)).
assert (C2 : c <= 0) by (unfold c; le_; [apply generic_format_0|lra]).
assert (H1 : s + c <= h) by (unfold h; ge_ (s + c)).
assert (H2 : h < s + c + eps) by (unfold h; gap_).
assert (R1 : s - h <= br1) by (unfold br1; ge_ (s - h)).
assert (R2 : br1 <= - c) by (unfold br1; le_; [apply RU_fmt_opp|lra]).
assert (K1 : br1 + c <= bt1) by (unfold bt1; ge_ (br1 + c)).
assert (K2 : bt1 <= 0) by (unfold bt1; le_; [apply generic_format_0|lra]).
assert (R3 : c - h <= br2) by (unfold br2; ge_ (c - h)).
assert (R4 : br2 <= - s) by (unfold br2; le_; [apply RU_fmt_opp|lra]).
assert (K3 : br2 + s <= bt2) by (unfold bt2; ge_ (br2 + s)).
assert (K4 : bt2 <= 0) by (unfold bt2; le_; [apply generic_format_0|lra]).
clearbody s ar1 at1 ar2 at2 e c h br1 bt1 br2 bt2.
split.
- repeat (apply Forall_cons; [cbv beta; apply Rabs_def1; lra|]). apply Forall_nil.
- apply Rabs_def1; lra.
Qed.

End Magnitudes.
