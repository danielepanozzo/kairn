(* Part of the proof of the four-limb sum add_4_4 (Add44.v), from step E2 of experiments/expansion4
   (README.md, where the method is described).

   The second Fast2Sum of the four-limb sum is exact, for every precision >= 3 and every emin
   (gradual underflow included), for normalized operands (more generally: each limb at most half an
   ulp of the limb before it).

   The gate is the tenth operation of add_4_4 (proofs/gen/Model.v): fast_two_sum cv1 dv1, where
   cv1 is the error of the first Fast2Sum (exact by Add44Gate5.v), cv1 = s0 + s1 - RN (s0 + s1), and
   dv1 = RN (e1 + s2), with s_i = RN (x_i + y_i) and e1 = x1 + y1 - s1. The argument: cv1 is a
   multiple of 2^g, g = min (K - 1, G1), where s0 is a multiple of 2^(K-1) (K the larger exponent
   of the last places of the heads; Add44Gate5.v's case analysis) and s1 a multiple of 2^G1; then
   |dv1| < 2^(g+1), by the sizes of the limbs of levels 1 and 2 (the levels bound by the halves of
   the ulps of the levels above), with a case analysis on the cancellation of x1 + y1. *)
From Stdlib Require Import Reals ZArith Lia Lra.
From Flocq Require Import Core.
From Kairn.Gen Require Import Model Statements.
From Kairn Require Import Format EFT.
From Kairn Require Import Add44Net Add44Gate5.
Open Scope R_scope.

Lemma le_2_of_3 : forall p, (3 <= p)%Z -> (2 <= p)%Z.
Proof. lia. Qed.

Section Gate10.
Variable emin prec : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.
Hypothesis Hp3 : (3 <= prec)%Z.

Notation Hp := (le_2_of_3 prec Hp3).

Notation fexp := (FLT_exp emin prec).
Notation format := (generic_format radix2 fexp).
Notation rnd := (round radix2 fexp (Znearest tie_even)).
Notation fts := (Model.fast_two_sum emin prec tie_even).
Notation ce := (cexp radix2 fexp).
Notation hu := (halfulp emin prec).

Lemma fmt_rnd : forall v, format (rnd v).
Proof. intros v. apply generic_format_round; auto with typeclass_instances. Qed.

Lemma fmt_bpow : forall e, (emin <= e)%Z -> format (bpow radix2 e).
Proof. intros e He. apply generic_format_bpow. unfold FLT_exp. pose proof Hp3. lia. Qed.

Lemma ce_ge : forall x, (emin <= ce x)%Z.
Proof. intros x. unfold cexp, FLT_exp. lia. Qed.

Lemma multk_fmt_emin : forall x, format x -> multk emin x.
Proof. intros x Fx. apply (multk_le emin (ce x)); [apply ce_ge | now apply multk_cexp]. Qed.

Lemma multk_max : forall a b v, multk a v -> multk b v -> multk (Z.max a b) v.
Proof. intros a b v Ha Hb. destruct (Z.max_spec a b) as [[_ ->]|[_ ->]]; assumption. Qed.

(* |v| <= m 2^e with v a multiple of 2^emin and 0 <= m <= 2^prec: RN keeps the bound. *)
Lemma rnd_bound : forall v e (m : Z), (0 <= m)%Z -> (m <= Zpower radix2 prec)%Z -> multk emin v ->
  Rabs v <= IZR m * bpow radix2 e -> Rabs (rnd v) <= IZR m * bpow radix2 e.
Proof.
intros v e m Hm0 Hm Mv Hv.
destruct (Z_le_gt_dec emin e) as [He|He].
- apply (abs_round_le_generic radix2 fexp (Znearest tie_even)); [|exact Hv].
  apply (fmt_mult emin prec e); auto.
  + exists m. reflexivity.
  + rewrite Rabs_mult, (Rabs_pos_eq (bpow radix2 e)) by (apply Rlt_le, bpow_gt_0).
    rewrite <- abs_IZR, Z.abs_eq by lia. rewrite bpow_plus, (Rmult_comm (bpow radix2 e)).
    apply Rmult_le_compat_r; [apply Rlt_le, bpow_gt_0|].
    rewrite <- IZR_Zpower by lia. now apply IZR_le.
- rewrite (rnd_fmt' emin prec); [exact Hv|]. apply (fmt_mult emin prec emin); [lia | exact Mv |].
  apply Rle_trans with (1 := Hv). rewrite bpow_plus, (Rmult_comm (bpow radix2 emin)).
  apply Rmult_le_compat; [apply IZR_le; lia | apply Rlt_le, bpow_gt_0 | |].
  + rewrite <- IZR_Zpower by lia. now apply IZR_le.
  + apply bpow_le. lia.
Qed.

(* The error of RN (a + b) is at most half an ulp of the result, and zero when the result is. *)
Lemma err_half : forall a b, format a -> format b ->
  (rnd (a + b) <> 0 /\ Rabs (a + b - rnd (a + b)) <= bpow radix2 (ce (rnd (a + b)) - 1))
  \/ a + b - rnd (a + b) = 0.
Proof.
intros a b Fa Fb.
destruct (Req_dec (rnd (a + b)) 0) as [Z|Z].
- right. rewrite Z. destruct (Req_dec (a + b) 0) as [Z'|Z']; [lra|]. exfalso.
  assert (H : bpow radix2 emin <= Rabs (rnd (a + b))).
  { apply (abs_round_ge_generic radix2 fexp (Znearest tie_even)).
    - apply generic_format_bpow. unfold FLT_exp. pose proof Hp3. lia.
    - apply (multk_abs_ge emin); auto. apply multk_add; now apply multk_fmt_emin. }
  rewrite Z, Rabs_R0 in H. assert (0 < bpow radix2 emin) by apply bpow_gt_0. lra.
- left. split; [exact Z|]. pose proof (error_le_half_ulp_round radix2 fexp tie_even (a + b)) as E.
  rewrite ulp_neq_0 in E by exact Z. rewrite bpow_pred.
  replace (a + b - rnd (a + b)) with (- (rnd (a + b) - (a + b))) by ring. rewrite Rabs_Ropp. lra.
Qed.

(* Heads whose last places differ by two binades or more do not cancel. *)
Lemma no_cancel : forall a b, format a -> format b -> a <> 0 -> b <> 0 -> (ce a + 2 <= ce b)%Z ->
  (ce b - 1 <= ce (rnd (a + b)))%Z /\ rnd (a + b) <> 0.
Proof.
intros a b Fa Fb Ha Hb Hc.
assert (My : (ce b + prec = mag radix2 b)%Z).
{ pose proof (ce_ge a). assert (Eb : ce b = Z.max (mag radix2 b - prec) emin) by reflexivity. lia. }
assert (Ly : bpow radix2 (ce b + prec - 1) <= Rabs b) by (rewrite My; now apply bpow_mag_le).
assert (Lx : Rabs a < bpow radix2 (ce b + prec - 2)).
{ apply Rlt_le_trans with (bpow radix2 (mag radix2 a)); [apply bpow_mag_gt|].
  apply bpow_le. assert (Ea : ce a = Z.max (mag radix2 a - prec) emin) by reflexivity. lia. }
assert (Lsum : bpow radix2 (ce b + prec - 2) <= Rabs (a + b)).
{ assert (bpow radix2 (ce b + prec - 1) = 2 * bpow radix2 (ce b + prec - 2)).
  { replace (ce b + prec - 2)%Z with ((ce b + prec - 1) - 1)%Z by ring.
    rewrite (bpow_pred (ce b + prec - 1)%Z). field. }
  generalize (Rabs_triang (a + b) (- a)). rewrite Rabs_Ropp.
  replace (a + b + - a) with b by ring. lra. }
assert (Ls : bpow radix2 (ce b + prec - 2) <= Rabs (rnd (a + b))).
{ apply (abs_round_ge_generic radix2 fexp (Znearest tie_even));
    [apply fmt_bpow; pose proof (ce_ge a); pose proof Hp3; lia | exact Lsum]. }
split.
- assert (ce b + prec - 1 <= mag radix2 (rnd (a + b)))%Z.
  { apply mag_ge_bpow. replace (ce b + prec - 1 - 1)%Z with (ce b + prec - 2)%Z by ring. exact Ls. }
  assert (Ec : ce (rnd (a + b)) = Z.max (mag radix2 (rnd (a + b)) - prec) emin) by reflexivity.
  lia.
- intros Z. rewrite Z, Rabs_R0 in Ls. assert (0 < bpow radix2 (ce b + prec - 2)) by apply bpow_gt_0.
  lra.
Qed.

(* A rounding that is not exact lands on a coarser grid. *)
Lemma inexact_cexp : forall k v, (emin <= k)%Z -> multk k v -> rnd v <> v -> (k + 1 <= ce (rnd v))%Z.
Proof.
intros k v Hk Mv Hne.
destruct (Rle_or_lt (Rabs v) (bpow radix2 (k + prec))) as [H|H].
{ exfalso. apply Hne. apply (rnd_fmt' emin prec). now apply (fmt_mult emin prec k). }
assert (L : bpow radix2 (k + prec) <= Rabs (rnd v)).
{ apply (abs_round_ge_generic radix2 fexp (Znearest tie_even));
    [apply generic_format_bpow; pose proof Hp3; unfold FLT_exp; lia | lra]. }
assert (k + prec + 1 <= mag radix2 (rnd v))%Z.
{ apply mag_ge_bpow. replace (k + prec + 1 - 1)%Z with (k + prec)%Z by ring. exact L. }
assert (Ec : ce (rnd v) = Z.max (mag radix2 (rnd v) - prec) emin) by reflexivity. lia.
Qed.

(* The grid of s0 = RN (x0 + y0): a multiple of 2^(K-1), K the larger of the heads' last places. *)
Lemma grid_s0 : forall x0 y0, format x0 -> format y0 -> x0 <> 0 -> y0 <> 0 ->
  multk (Z.max (ce x0) (ce y0) - 1) (rnd (x0 + y0)).
Proof.
intros x0 y0 F0 G0 Hx Hy.
assert (Mx := multk_cexp emin prec x0 F0). assert (My := multk_cexp emin prec y0 G0).
pose proof (ce_ge x0). pose proof (ce_ge y0).
destruct (Z_le_gt_dec (ce y0) (ce x0 + 1)) as [A|A];
  [destruct (Z_le_gt_dec (ce x0) (ce y0 + 1)) as [B|B]|].
- (* within one binade of each other *)
  apply (multk_le _ (Z.min (ce x0) (ce y0))); [lia|].
  apply (rnd_multk emin prec); [lia|]. apply multk_add.
  + apply (multk_le _ (ce x0)); [lia | exact Mx].
  + apply (multk_le _ (ce y0)); [lia | exact My].
- destruct (no_cancel y0 x0 G0 F0 Hy Hx ltac:(lia)) as [C _].
  rewrite Rplus_comm. apply (multk_le _ (ce (rnd (y0 + x0)))); [lia|].
  apply (multk_cexp emin prec). apply fmt_rnd.
- destruct (no_cancel x0 y0 F0 G0 Hx Hy ltac:(lia)) as [C _].
  apply (multk_le _ (ce (rnd (x0 + y0)))); [lia|].
  apply (multk_cexp emin prec). apply fmt_rnd.
Qed.

(* |x_(i+1)| <= 2^(ce x_i - 1) and |x_i| < 2^K: |x_(i+1)| <= 2^(K - prec - 1). *)
Lemma next_level : forall a b K, format a -> format b -> hu a b -> Rabs a <= bpow radix2 (K - 1) ->
  Rabs b <= bpow radix2 (K - prec - 1).
Proof.
intros a b K Fa Fb [H0 H1] Ha.
destruct (Req_dec a 0) as [Z|Z]; [rewrite (H0 Z), Rabs_R0; apply Rlt_le, bpow_gt_0|].
destruct (Req_dec b 0) as [Zb|Zb]; [rewrite Zb, Rabs_R0; apply Rlt_le, bpow_gt_0|].
assert (Ma : (mag radix2 a <= K)%Z).
{ apply mag_le_bpow; auto. apply Rle_lt_trans with (1 := Ha). apply bpow_lt. lia. }
destruct (Z_le_gt_dec (mag radix2 a - prec) emin) as [S|S].
- (* a subnormal or at the bottom: b is below 2^emin, so zero *)
  exfalso. apply Zb.
  assert (Hb : Rabs b <= bpow radix2 (emin - 1)).
  { apply Rle_trans with (1 := H1). apply bpow_le. unfold cexp, FLT_exp. lia. }
  assert (bpow radix2 emin <= Rabs b) by now apply (nz_fmt_ge emin prec).
  assert (bpow radix2 (emin - 1) < bpow radix2 emin) by (apply bpow_lt; lia). lra.
- apply Rle_trans with (1 := H1). apply bpow_le. unfold cexp, FLT_exp. lia.
Qed.

Lemma abs_le_bpow_mag : forall a K, a <> 0 -> Rabs a <= bpow radix2 (K - 1) -> (mag radix2 a <= K)%Z.
Proof.
intros a K Ha H. apply mag_le_bpow; auto. apply Rle_lt_trans with (1 := H). apply bpow_lt. lia.
Qed.

Lemma bpow_le_cexp : forall a, format a -> a <> 0 -> bpow radix2 (ce a) <= Rabs a.
Proof. intros a Fa Ha. apply multk_abs_ge; auto. now apply multk_cexp. Qed.

Lemma Zp8 : (8 <= Zpower radix2 prec)%Z.
Proof. replace 8%Z with (Zpower radix2 3) by reflexivity. apply Zpower_le. lia. Qed.

Lemma b2 : forall e, bpow radix2 (e + 1) = 2 * bpow radix2 e.
Proof. intros e. rewrite bpow_plus. change (bpow radix2 1) with 2. ring. Qed.

(* The second Fast2Sum: the core argument on the values. *)
Theorem gate10_exact : forall x0 x1 x2 y0 y1 y2,
  format x0 -> format x1 -> format x2 -> format y0 -> format y1 -> format y2 ->
  hu x0 x1 -> hu x1 x2 -> hu y0 y1 -> hu y1 y2 ->
  let s0 := rnd (x0 + y0) in let s1 := rnd (x1 + y1) in let s2 := rnd (x2 + y2) in
  let e1 := x1 + y1 - s1 in
  let cv1 := snd (fts s0 s1) in
  let dv1 := rnd (e1 + s2) in
  fst (fts cv1 dv1) + snd (fts cv1 dv1) = cv1 + dv1.
Proof.
intros x0 x1 x2 y0 y1 y2 F0 F1 F2 G0 G1 G2 HX1 HX2 HY1 HY2 s0 s1 s2 e1 cv1 dv1.
assert (Fs0 : format s0) by apply fmt_rnd. assert (Fs1 : format s1) by apply fmt_rnd.
assert (Fs2 : format s2) by apply fmt_rnd.
assert (Fe1 : format e1).
{ destruct (two_sum_exact emin prec Hp x1 y1 F1 G1) as [E1 E2].
  replace e1 with (snd (two_sum emin prec tie_even x1 y1)) by (unfold e1, s1; lra).
  apply (fmt_snd_two_sum emin prec). }
assert (Fcv : format cv1) by apply (fmt_snd_fast_two_sum emin prec).
assert (Fdv : format dv1) by apply fmt_rnd.
assert (Ecv : cv1 = s0 + s1 - rnd (s0 + s1)).
{ pose proof (gate5_exact emin prec Hp x0 x1 y0 y1 F0 F1 G0 G1 HX1 HY1) as E5.
  fold s0 s1 in E5. unfold cv1. change (fst (fts s0 s1)) with (rnd (s0 + s1)) in E5. lra. }
destruct (Req_dec cv1 0) as [Zc|Zc].
{ apply (fast_two_sum_ok_exact emin prec Hp); auto. left; exact Zc. }
assert (Me : multk emin (e1 + s2)) by (apply multk_add; now apply multk_fmt_emin).
assert (Gcv : forall g, (emin <= g)%Z -> multk g s0 -> multk g s1 -> multk g cv1).
{ intros g Hg M0 M1. rewrite Ecv. apply multk_sub; [now apply multk_add|].
  apply (rnd_multk emin prec); [exact Hg | now apply multk_add]. }
assert (Tail : forall a1 a2 g, format a1 -> format a2 -> hu a1 a2 -> (ce a1 - 1 < g + 1)%Z ->
  Rabs a2 < bpow radix2 (g + 1)).
{ intros a1 a2 g Fa1 Fa2 [_ H] Hg. apply Rle_lt_trans with (1 := H). apply bpow_lt. exact Hg. }
(* a zero head: its tails are zero, and the gate is that of one operand *)
assert (OneHead : forall a0 a1 a2 b0 b1 b2, format b0 -> format b1 -> format b2 ->
  hu b0 b1 -> hu b1 b2 -> a0 = 0 -> a1 = 0 -> a2 = 0 ->
  rnd (a0 + b0) = s0 -> rnd (a1 + b1) = s1 -> rnd (a2 + b2) = s2 -> a1 + b1 - s1 = e1 ->
  fst (fts cv1 dv1) + snd (fts cv1 dv1) = cv1 + dv1).
{ intros a0 a1 a2 b0 b1 b2 Fb0 Fb1 Fb2 Hb1 Hb2 -> -> -> E0 E1 E2 Ee.
  rewrite Rplus_0_l, (rnd_fmt' emin prec b0 Fb0) in E0.
  rewrite Rplus_0_l, (rnd_fmt' emin prec b1 Fb1) in E1.
  rewrite Rplus_0_l, (rnd_fmt' emin prec b2 Fb2) in E2.
  assert (Ze : e1 = 0) by (rewrite <- Ee, E1; ring).
  assert (D : dv1 = b2) by (unfold dv1; rewrite Ze, Rplus_0_l, <- E2; now apply (rnd_fmt' emin prec)).
  destruct (Req_dec b1 0) as [Z1|Z1].
  { exfalso. apply Zc. rewrite Ecv, <- E1, Z1, Rplus_0_r, (rnd_fmt' emin prec s0 Fs0). ring. }
  assert (B0 : b0 <> 0) by (intros Z0; destruct Hb1 as [H _]; exact (Z1 (H Z0))).
  assert (Cb : (ce b1 <= ce b0)%Z).
  { destruct Hb1 as [_ H]. assert (Hm := abs_le_bpow_mag b1 (ce b0) Z1 H).
    pose proof (ce_ge b0).
    assert (Eb1 : ce b1 = Z.max (mag radix2 b1 - prec) emin) by reflexivity. lia. }
  apply (fs_exact_grid emin prec Hp cv1 dv1 (ce b1)); auto.
  - apply Gcv; [apply ce_ge | rewrite <- E0 | rewrite <- E1].
    + apply (multk_le _ (ce b0)); [exact Cb | now apply (multk_cexp emin prec)].
    + now apply (multk_cexp emin prec).
  - rewrite D. apply (Tail b1 b2); auto. lia. }
destruct (Req_dec x0 0) as [X0|X0].
{ destruct HX1 as [HX1 _]. specialize (HX1 X0). destruct HX2 as [HX2 _]. specialize (HX2 HX1).
  apply (OneHead x0 x1 x2 y0 y1 y2); auto. }
destruct (Req_dec y0 0) as [Y0|Y0].
{ destruct HY1 as [HY1 _]. specialize (HY1 Y0). destruct HY2 as [HY2 _]. specialize (HY2 HY1).
  apply (OneHead y0 y1 y2 x0 x1 x2); auto; unfold s0, s1, s2, e1; f_equal; ring. }
(* both heads nonzero: s0 is a multiple of 2^(Kh - 1) *)
set (Kh := Z.max (ce x0) (ce y0)).
assert (M0 : multk (Kh - 1) s0) by (unfold s0, Kh; now apply grid_s0).
assert (EK : (emin <= Kh - 1)%Z).
{ destruct (Z_le_gt_dec emin (Kh - 1)) as [H|H]; [exact H|exfalso].
  assert (Cx : ce x0 = emin) by (pose proof (ce_ge x0); pose proof (ce_ge y0); unfold Kh in H; lia).
  assert (Cy : ce y0 = emin) by (pose proof (ce_ge x0); pose proof (ce_ge y0); unfold Kh in H; lia).
  assert (Small : forall a b, format b -> hu a b -> ce a = emin -> b = 0).
  { intros a b Fb [_ Hb] Ca. destruct (Req_dec b 0) as [Z|Z]; [exact Z|exfalso]. rewrite Ca in Hb.
    assert (bpow radix2 emin <= Rabs b) by now apply (nz_fmt_ge emin prec).
    assert (bpow radix2 (emin - 1) < bpow radix2 emin) by (apply bpow_lt; lia). lra. }
  assert (X1 : x1 = 0) by (apply (Small x0); auto).
  assert (Y1 : y1 = 0) by (apply (Small y0); auto).
  apply Zc. rewrite Ecv. unfold s1. rewrite X1, Y1, Rplus_0_l.
  rewrite (rnd_fmt' emin prec 0 (generic_format_0 radix2 fexp)), !Rplus_0_r.
  rewrite (rnd_fmt' emin prec s0 Fs0). ring. }
(* the sizes of the levels 1 and 2 *)
assert (Lx1 : Rabs x1 <= bpow radix2 (Kh - 1)).
{ destruct HX1 as [_ H]. apply Rle_trans with (1 := H). apply bpow_le. unfold Kh. lia. }
assert (Ly1 : Rabs y1 <= bpow radix2 (Kh - 1)).
{ destruct HY1 as [_ H]. apply Rle_trans with (1 := H). apply bpow_le. unfold Kh. lia. }
assert (Lx2 : Rabs x2 <= bpow radix2 (Kh - prec - 1)) by now apply (next_level x1 x2 Kh).
assert (Ly2 : Rabs y2 <= bpow radix2 (Kh - prec - 1)) by now apply (next_level y1 y2 Kh).
assert (Ls2 : Rabs s2 <= 1 * bpow radix2 (Kh - prec)).
{ unfold s2. apply (rnd_bound _ _ 1); [lia | pose proof Zp8; lia | apply multk_add; now apply multk_fmt_emin|].
  apply Rle_trans with (1 := Rabs_triang x2 y2). rewrite Rmult_1_l.
  replace (Kh - prec)%Z with ((Kh - prec - 1) + 1)%Z by ring. rewrite b2. lra. }
assert (Le1 : Rabs e1 <= bpow radix2 (Kh - prec)).
{ assert (Ls1 : Rabs s1 <= 1 * bpow radix2 Kh).
  { unfold s1. apply (rnd_bound _ _ 1); [lia | pose proof Zp8; lia | apply multk_add; now apply multk_fmt_emin|].
    apply Rle_trans with (1 := Rabs_triang x1 y1). rewrite Rmult_1_l.
    assert (E2 : bpow radix2 Kh = 2 * bpow radix2 (Kh - 1)) by (rewrite (bpow_pred Kh); field).
    lra. }
  rewrite Rmult_1_l in Ls1.
  destruct (err_half x1 y1 F1 G1) as [[Zs H]|H]; unfold e1;
    [fold s1 in Zs, H | fold s1 in H; rewrite H, Rabs_R0; apply Rlt_le, bpow_gt_0].
  assert (Ms1 : (mag radix2 s1 <= Kh + 1)%Z).
  { apply mag_le_bpow; auto. apply Rle_lt_trans with (1 := Ls1). apply bpow_lt. lia. }
  assert (Es1 : ce s1 = Z.max (mag radix2 s1 - prec) emin) by reflexivity.
  destruct (Z_le_gt_dec (mag radix2 s1 - prec) emin) as [S|S].
  - (* the error is below 2^(emin-1): zero *)
    assert (He : Rabs (x1 + y1 - s1) <= bpow radix2 (emin - 1)).
    { apply Rle_trans with (1 := H). apply bpow_le. lia. }
    destruct (Req_dec (x1 + y1 - s1) 0) as [Z'|Z']; [rewrite Z', Rabs_R0; apply Rlt_le, bpow_gt_0|].
    exfalso. assert (bpow radix2 emin <= Rabs (x1 + y1 - s1)) by (apply (nz_fmt_ge emin prec); auto).
    assert (bpow radix2 (emin - 1) < bpow radix2 emin) by (apply bpow_lt; lia). lra.
  - apply Rle_trans with (1 := H). apply bpow_le. lia. }
(* a zero limb of level 1 *)
destruct (Req_dec x1 0) as [X1|X1].
{ destruct HX2 as [HX2 _]. specialize (HX2 X1).
  assert (S1 : s1 = y1) by (unfold s1; rewrite X1, Rplus_0_l; now apply (rnd_fmt' emin prec)).
  assert (E1 : e1 = 0) by (unfold e1; rewrite S1, X1; ring).
  assert (D : dv1 = y2).
  { unfold dv1, s2. rewrite E1, HX2, !Rplus_0_l, (rnd_fmt' emin prec y2 G2).
    now apply (rnd_fmt' emin prec). }
  destruct (Req_dec y1 0) as [Y1|Y1].
  { exfalso. apply Zc. rewrite Ecv, S1, Y1, Rplus_0_r. rewrite (rnd_fmt' emin prec s0 Fs0). ring. }
  apply (fs_exact_grid emin prec Hp cv1 dv1 (Z.min (Kh - 1) (ce y1))); auto.
  - apply Gcv; [pose proof (ce_ge y1); lia | apply (multk_le _ (Kh - 1)); [lia | exact M0] |].
    rewrite S1. apply (multk_le _ (ce y1)); [lia | now apply (multk_cexp emin prec)].
  - rewrite D. apply (Tail y1 y2); auto.
    assert (Hm := abs_le_bpow_mag y1 Kh Y1 Ly1).
    assert (Ey1 : ce y1 = Z.max (mag radix2 y1 - prec) emin) by reflexivity. lia. }
destruct (Req_dec y1 0) as [Y1|Y1].
{ destruct HY2 as [HY2 _]. specialize (HY2 Y1).
  assert (S1 : s1 = x1) by (unfold s1; rewrite Y1, Rplus_0_r; now apply (rnd_fmt' emin prec)).
  assert (E1 : e1 = 0) by (unfold e1; rewrite S1, Y1; ring).
  assert (D : dv1 = x2).
  { unfold dv1, s2. rewrite E1, HY2, Rplus_0_l, Rplus_0_r, (rnd_fmt' emin prec x2 F2).
    now apply (rnd_fmt' emin prec). }
  apply (fs_exact_grid emin prec Hp cv1 dv1 (Z.min (Kh - 1) (ce x1))); auto.
  - apply Gcv; [pose proof (ce_ge x1); lia | apply (multk_le _ (Kh - 1)); [lia | exact M0] |].
    rewrite S1. apply (multk_le _ (ce x1)); [lia | now apply (multk_cexp emin prec)].
  - rewrite D. apply (Tail x1 x2); auto.
    assert (Hm := abs_le_bpow_mag x1 Kh X1 Lx1).
    assert (Ex1 : ce x1 = Z.max (mag radix2 x1 - prec) emin) by reflexivity. lia. }
(* both level-1 limbs nonzero: s1 is a multiple of 2^Gs1, Gs1 = max (ce s1) (min (ce x1) (ce y1)) *)
set (k1 := Z.min (ce x1) (ce y1)). set (K1 := Z.max (ce x1) (ce y1)).
assert (Ek1 : (emin <= k1)%Z) by (unfold k1; pose proof (ce_ge x1); pose proof (ce_ge y1); lia).
assert (Mxy1 : multk k1 (x1 + y1)).
{ apply multk_add.
  - apply (multk_le _ (ce x1)); [unfold k1; lia | now apply (multk_cexp emin prec)].
  - apply (multk_le _ (ce y1)); [unfold k1; lia | now apply (multk_cexp emin prec)]. }
assert (Ms1k : multk k1 s1) by (unfold s1; now apply (rnd_multk emin prec)).
set (Gs1 := Z.max (ce s1) k1).
assert (M1 : multk Gs1 s1) by (apply multk_max; [now apply (multk_cexp emin prec) | exact Ms1k]).
assert (EG : (emin <= Gs1)%Z) by (unfold Gs1; lia).
apply (fs_exact_grid emin prec Hp cv1 dv1 (Z.min (Kh - 1) Gs1)); auto.
{ apply Gcv; [lia | apply (multk_le _ (Kh - 1)); [lia | exact M0] | apply (multk_le _ Gs1); [lia | exact M1]]. }
assert (X2 : Rabs x2 <= bpow radix2 (ce x1 - 1)) by (destruct HX2; assumption).
assert (Y2 : Rabs y2 <= bpow radix2 (ce y1 - 1)) by (destruct HY2; assumption).
assert (Pw : forall e d, (d <= e)%Z -> bpow radix2 d <= bpow radix2 e) by (intros; now apply bpow_le).
assert (P4 : forall e, bpow radix2 e = 4 * bpow radix2 (e - 2)).
{ intros e. replace e with ((e - 2) + 2)%Z at 1 by ring. rewrite bpow_plus.
  change (bpow radix2 2) with 4. ring. }
assert (P2 : forall e, bpow radix2 e = 2 * bpow radix2 (e - 1)).
{ intros e. replace e with ((e - 1) + 1)%Z at 1 by ring. apply b2. }
destruct (Z_le_gt_dec (Kh - 1) Gs1) as [I|II].
- (* the grid of s0 decides: |dv1| <= 2^(Kh - 2) < 2^Kh *)
  rewrite Z.min_l by exact I. replace (Kh - 1 + 1)%Z with Kh by ring.
  assert (Lv : Rabs (e1 + s2) <= 1 * bpow radix2 (Kh - 2)).
  { apply Rle_trans with (1 := Rabs_triang e1 s2). rewrite Rmult_1_l.
    assert (bpow radix2 (Kh - prec) <= bpow radix2 (Kh - 3)) by (apply Pw; lia).
    rewrite (P2 (Kh - 2)%Z). replace (Kh - 2 - 1)%Z with (Kh - 3)%Z by ring. lra. }
  apply Rle_lt_trans with (1 * bpow radix2 (Kh - 2)).
  { unfold dv1. apply rnd_bound; [lia | pose proof Zp8; lia | exact Me | exact Lv]. }
  rewrite Rmult_1_l. apply bpow_lt. lia.
- (* the grid of s1 decides: |e1 + s2| <= 7 2^(Gs1 - 2) *)
  rewrite Z.min_r by lia.
  apply Rle_lt_trans with (IZR 7 * bpow radix2 (Gs1 - 2)).
  2:{ rewrite (P4 (Gs1 + 1)%Z). replace (Gs1 + 1 - 2)%Z with ((Gs1 - 2) + 1)%Z by ring. rewrite b2.
      assert (0 < bpow radix2 (Gs1 - 2)) by apply bpow_gt_0. lra. }
  unfold dv1. apply rnd_bound; [lia | pose proof Zp8; lia | exact Me |].
  assert (P0 : 0 < bpow radix2 (Gs1 - 2)) by apply bpow_gt_0.
  (* the larger and the smaller of the two last places of level 1 *)
  assert (Ord : (ce x1 = k1 /\ ce y1 = K1) \/ (ce y1 = k1 /\ ce x1 = K1)).
  { unfold k1, K1. destruct (Z.le_ge_cases (ce x1) (ce y1)); [left|right]; lia. }
  assert (Sxy : Rabs x2 + Rabs y2 <= bpow radix2 (k1 - 1) + bpow radix2 (K1 - 1)).
  { destruct Ord as [[A B]|[A B]]; rewrite <- A, <- B; lra. }
  destruct (Req_dec (x1 + y1 - s1) 0) as [Ex|Ex].
  + (* x1 + y1 exact: e1 = 0 *)
    assert (E1 : e1 = 0) by exact Ex. rewrite E1, Rplus_0_l.
    destruct (Z_le_gt_dec K1 (k1 + 1)) as [A|A].
    * (* |x2| + |y2| <= 2^(k1-1) + 2^k1 <= 6 2^(Gs1 - 2) *)
      assert (Hs : Rabs (x2 + y2) <= 6 * bpow radix2 (Gs1 - 2)).
      { apply Rle_trans with (1 := Rabs_triang x2 y2).
        assert (bpow radix2 (k1 - 1) <= bpow radix2 (Gs1 - 1)) by (apply Pw; unfold Gs1; lia).
        assert (bpow radix2 (K1 - 1) <= bpow radix2 Gs1) by (apply Pw; unfold Gs1; lia).
        rewrite (P2 (Gs1 - 1)%Z) in H. replace (Gs1 - 1 - 1)%Z with (Gs1 - 2)%Z in H by ring.
        rewrite (P4 Gs1) in H0. lra. }
      apply Rle_trans with (IZR 6 * bpow radix2 (Gs1 - 2)).
      { unfold s2. apply rnd_bound; [lia | pose proof Zp8; lia | apply multk_add; now apply multk_fmt_emin | exact Hs]. }
      lra.
    * (* x1 + y1 does not cancel: ce s1 >= K1 - 1 *)
      assert (C : (K1 - 1 <= ce s1)%Z).
      { destruct Ord as [[A1 B1]|[A1 B1]].
        - destruct (no_cancel x1 y1 F1 G1 X1 Y1 ltac:(lia)) as [C _]. fold s1 in C. lia.
        - destruct (no_cancel y1 x1 G1 F1 Y1 X1 ltac:(lia)) as [C _].
          rewrite Rplus_comm in C. fold s1 in C. lia. }
      assert (Hs : Rabs (x2 + y2) <= 5 * bpow radix2 (Gs1 - 2)).
      { apply Rle_trans with (1 := Rabs_triang x2 y2).
        assert (bpow radix2 (k1 - 1) <= bpow radix2 (Gs1 - 2)) by (apply Pw; unfold Gs1; lia).
        assert (bpow radix2 (K1 - 1) <= bpow radix2 Gs1) by (apply Pw; unfold Gs1; lia).
        rewrite (P4 Gs1) in H0. lra. }
      apply Rle_trans with (IZR 5 * bpow radix2 (Gs1 - 2)).
      { unfold s2. apply rnd_bound; [lia | pose proof Zp8; lia | apply multk_add; now apply multk_fmt_emin | exact Hs]. }
      lra.
  + (* x1 + y1 rounded: Gs1 = ce s1 >= k1 + 1, |e1| <= 2^(Gs1 - 1) *)
    assert (Cs : (k1 + 1 <= ce s1)%Z).
    { apply (inexact_cexp k1 (x1 + y1)); [exact Ek1 | exact Mxy1 |].
      fold s1. intros E. apply Ex. rewrite E. ring. }
    assert (G1e : Gs1 = ce s1) by (unfold Gs1; lia).
    assert (He1 : Rabs e1 <= 2 * bpow radix2 (Gs1 - 2)).
    { destruct (err_half x1 y1 F1 G1) as [[_ H]|H]; fold s1 in H.
      - rewrite <- G1e in H. rewrite (P2 (Gs1 - 1)%Z) in H.
        replace (Gs1 - 1 - 1)%Z with (Gs1 - 2)%Z in H by ring. exact H.
      - exfalso. exact (Ex H). }
    apply Rle_trans with (1 := Rabs_triang e1 s2).
    destruct (Z_le_gt_dec K1 (k1 + 1)) as [A|A].
    * (* |s2| <= 2^(k1-1) + 2^k1 <= 3 2^(Gs1 - 2) *)
      assert (Hs : Rabs (x2 + y2) <= 3 * bpow radix2 (Gs1 - 2)).
      { apply Rle_trans with (1 := Rabs_triang x2 y2).
        assert (bpow radix2 (k1 - 1) <= bpow radix2 (Gs1 - 2)) by (apply Pw; lia).
        assert (bpow radix2 (K1 - 1) <= bpow radix2 (Gs1 - 1)) by (apply Pw; lia).
        rewrite (P2 (Gs1 - 1)%Z) in H0. replace (Gs1 - 1 - 1)%Z with (Gs1 - 2)%Z in H0 by ring. lra. }
      assert (Rabs s2 <= IZR 3 * bpow radix2 (Gs1 - 2)).
      { unfold s2. apply rnd_bound; [lia | pose proof Zp8; lia | apply multk_add; now apply multk_fmt_emin | exact Hs]. }
      lra.
    * (* no cancellation: Gs1 = ce s1 >= K1 - 1, |s2| <= 2^(K1-1) + 2^(K1-3) *)
      assert (C : (K1 - 1 <= ce s1)%Z).
      { destruct Ord as [[A1 B1]|[A1 B1]].
        - destruct (no_cancel x1 y1 F1 G1 X1 Y1 ltac:(lia)) as [C _]. fold s1 in C. lia.
        - destruct (no_cancel y1 x1 G1 F1 Y1 X1 ltac:(lia)) as [C _].
          rewrite Rplus_comm in C. fold s1 in C. lia. }
      assert (Hs : Rabs (x2 + y2) <= 5 * bpow radix2 (K1 - 3)).
      { apply Rle_trans with (1 := Rabs_triang x2 y2).
        assert (bpow radix2 (k1 - 1) <= bpow radix2 (K1 - 3)) by (apply Pw; lia).
        rewrite (P4 (K1 - 1)%Z) in Sxy. replace (K1 - 1 - 2)%Z with (K1 - 3)%Z in Sxy by ring. lra. }
      assert (Hs2 : Rabs s2 <= IZR 5 * bpow radix2 (K1 - 3)).
      { unfold s2. apply rnd_bound; [lia | pose proof Zp8; lia | apply multk_add; now apply multk_fmt_emin | exact Hs]. }
      destruct (Z_le_gt_dec K1 Gs1) as [B|B].
      { assert (bpow radix2 (K1 - 3) <= bpow radix2 (Gs1 - 3)) by (apply Pw; lia).
        rewrite (P2 (Gs1 - 2)%Z) in He1. replace (Gs1 - 2 - 1)%Z with (Gs1 - 3)%Z in He1 by ring.
        rewrite (P2 (Gs1 - 2)%Z). replace (Gs1 - 2 - 1)%Z with (Gs1 - 3)%Z by ring.
        assert (0 < bpow radix2 (Gs1 - 3)) by apply bpow_gt_0. lra. }
      assert (bpow radix2 (K1 - 3) = bpow radix2 (Gs1 - 2)) by (f_equal; lia).
      lra.
Qed.

End Gate10.

(* In the generated model: the second Fast2Sum of add_4_4 is exact, from precision 3. *)
Theorem add_4_4_gate10_exact : forall emin prec, (3 <= prec)%Z ->
  forall x0 x1 x2 x3 y0 y1 y2 y3,
  normalized_4 emin prec x0 x1 x2 x3 -> normalized_4 emin prec y0 y1 y2 y3 ->
  let a := fst (two_sum emin prec tie_even x0 y0) in
  let c := fst (two_sum emin prec tie_even x1 y1) in
  let d := snd (two_sum emin prec tie_even x1 y1) in
  let e := fst (two_sum emin prec tie_even x2 y2) in
  let cv1 := snd (fast_two_sum emin prec tie_even a c) in
  let dv1 := fst (two_sum emin prec tie_even d e) in
  fst (fast_two_sum emin prec tie_even cv1 dv1) + snd (fast_two_sum emin prec tie_even cv1 dv1)
    = cv1 + dv1.
Proof.
intros emin prec Hp x0 x1 x2 x3 y0 y1 y2 y3
  [F0 [F1 [F2 [_ [N0 [N1 _]]]]]] [G0 [G1 [G2 [_ [M0 [M1 _]]]]]] a c d e cv1 dv1.
assert (Hg : Prec_gt_0 prec) by (unfold Prec_gt_0; lia).
assert (Hp2 : (2 <= prec)%Z) by lia.
assert (Ed : d = x1 + y1 - c).
{ destruct (two_sum_exact emin prec Hp2 x1 y1 F1 G1) as [_ E]. unfold d, c. lra. }
pose proof (gate10_exact emin prec Hp x0 x1 x2 y0 y1 y2 F0 F1 F2 G0 G1 G2
  (normalized_halfulp emin prec x0 x1 F0 F1 N0) (normalized_halfulp emin prec x1 x2 F1 F2 N1)
  (normalized_halfulp emin prec y0 y1 G0 G1 M0) (normalized_halfulp emin prec y1 y2 G1 G2 M1)) as T.
cbv zeta in T.
assert (Ea : a = round radix2 (FLT_exp emin prec) (Znearest tie_even) (x0 + y0)) by reflexivity.
assert (Ec : c = round radix2 (FLT_exp emin prec) (Znearest tie_even) (x1 + y1)) by reflexivity.
assert (Ee : e = round radix2 (FLT_exp emin prec) (Znearest tie_even) (x2 + y2)) by reflexivity.
assert (Edv : dv1 = round radix2 (FLT_exp emin prec) (Znearest tie_even) (d + e)) by reflexivity.
unfold cv1. rewrite Edv, Ed, Ea, Ec, Ee. exact T.
Qed.
