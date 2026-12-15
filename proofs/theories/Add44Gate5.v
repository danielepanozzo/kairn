(* Part of the proof of the four-limb sum add_4_4 (Add44.v), from step E2 of experiments/expansion4
   (README.md, where the method is described).

   The first Fast2Sum of the four-limb sum is exact, for every precision >= 2 and every emin
   (gradual underflow included), whenever the operands are normalized four-limb numbers, and more
   generally whenever their second limbs are at most half an ulp of their first limbs.

   The gate is the fifth operation of add_4_4 (proofs/gen/Model.v): fast_two_sum a c with
   a = RN (x0 + y0) and c = RN (x1 + y1). Fast2Sum is exact when a is a nonzero multiple of 2^k
   and |c| < 2^(k+1) (fs_exact_grid: then mag c <= mag a, and Add44Net.v's Fast2Sum_mag_exact
   applies). With cx <= cy the exponents of the last places of x0 and y0:
   - if cy <= cx + 1, a is a multiple of 2^cx and |c| <= 3 2^(cx-1) < 2^(cx+1);
   - if cy >= cx + 2, the heads do not cancel: |x0 + y0| >= 2^(cy+prec-2), so a is a multiple of
     2^(cy-1), and |c| <= 3 2^(cy-2) < 2^cy.
   (An argument of experiments/expansion4/README.md, section 4, "gate 1", made exact here.) *)
From Stdlib Require Import Reals ZArith Lia Lra.
From Flocq Require Import Core.
From Kairn.Gen Require Import Model Statements.
From Kairn Require Import Format EFT.
From Kairn Require Import Add44Net.
Open Scope R_scope.

Section Gate5.
Variable emin prec : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.
Hypothesis Hp : (2 <= prec)%Z.

Notation fexp := (FLT_exp emin prec).
Notation format := (generic_format radix2 fexp).
Notation rnd := (round radix2 fexp (Znearest tie_even)).
Notation fts := (Model.fast_two_sum emin prec tie_even).
Notation ce := (cexp radix2 fexp).

(* The tail b is at most half an ulp of a, and zero when a is. *)
Definition halfulp (a b : R) : Prop := (a = 0 -> b = 0) /\ Rabs b <= bpow radix2 (ce a - 1).

Lemma bpow_pred : forall e, bpow radix2 (e - 1) = bpow radix2 e / 2.
Proof.
intros e. unfold Rdiv. replace (e - 1)%Z with (e + -1)%Z by ring. rewrite bpow_plus.
f_equal.
Qed.

Lemma rnd_fmt' : forall x, format x -> rnd x = x.
Proof. intros x Fx. apply round_generic; auto with typeclass_instances. Qed.

Lemma normalized_halfulp : forall a b, format a -> format b -> a = rnd (a + b) -> halfulp a b.
Proof.
intros a b Fa Fb H. split.
- intros Ha. subst a. rewrite Rplus_0_l, (rnd_fmt' b Fb) in H. lra.
- destruct (Req_dec a 0) as [Ha|Ha].
  + subst a. rewrite Rplus_0_l, (rnd_fmt' b Fb) in H. subst b. rewrite Rabs_R0.
    apply Rlt_le, bpow_gt_0.
  + pose proof (error_le_half_ulp_round radix2 fexp tie_even (a + b)) as E.
    rewrite <- H in E. replace (a - (a + b)) with (- b) in E by ring. rewrite Rabs_Ropp in E.
    rewrite ulp_neq_0 in E by exact Ha. rewrite bpow_pred. lra.
Qed.

Lemma halfulp_opp : forall a b, halfulp a b -> halfulp (- a) (- b).
Proof.
intros a b [H1 H2]. split.
- intros Ha. assert (a = 0) by lra. specialize (H1 H). lra.
- rewrite Rabs_Ropp, cexp_opp. exact H2.
Qed.

(* Multiples of a power of two, and the numbers of the format. *)
Lemma multk_scal : forall e (m : Z) x, multk e x -> multk e (IZR m * x).
Proof. intros e m x [n Hn]. exists (m * n)%Z. rewrite Hn, mult_IZR. ring. Qed.

Lemma multk_cexp : forall x, format x -> multk (ce x) x.
Proof.
intros x Fx. exists (Ztrunc (scaled_mantissa radix2 fexp x)). exact Fx.
Qed.

Lemma multk_le : forall e e' x, (e <= e')%Z -> multk e' x -> multk e x.
Proof.
intros e e' x He [n Hn]. exists (n * Zpower radix2 (e' - e))%Z. rewrite Hn, mult_IZR.
rewrite IZR_Zpower by lia. rewrite Rmult_assoc, <- bpow_plus. f_equal. f_equal. ring.
Qed.

Lemma multk_abs_ge : forall e x, multk e x -> x <> 0 -> bpow radix2 e <= Rabs x.
Proof.
intros e x [n Hn] Hx. subst x.
assert (n <> 0)%Z by (intros ->; apply Hx; simpl; ring).
rewrite Rabs_mult, (Rabs_pos_eq (bpow radix2 e)) by (apply Rlt_le, bpow_gt_0).
assert (1 <= Rabs (IZR n)) by (rewrite <- abs_IZR; apply IZR_le; lia).
assert (0 < bpow radix2 e) by apply bpow_gt_0. nra.
Qed.

Lemma fmt_mult : forall e x, (emin <= e)%Z -> multk e x -> Rabs x <= bpow radix2 (e + prec) ->
  format x.
Proof. intros e x He [n Hn] H. subst x. now apply (format_multiple emin prec). Qed.

(* RN of a multiple of 2^k (k >= emin) is a multiple of 2^k. *)
Lemma rnd_multk : forall k v, (emin <= k)%Z -> multk k v -> multk k (rnd v).
Proof.
intros k v Hk Mv.
destruct (Rle_or_lt (Rabs v) (bpow radix2 (k + prec))) as [H|H].
- rewrite rnd_fmt'; [exact Mv|]. now apply (fmt_mult k).
- assert (Hm : (k + prec + 1 <= mag radix2 v)%Z).
  { apply mag_ge_bpow. replace (k + prec + 1 - 1)%Z with (k + prec)%Z by ring. lra. }
  apply (multk_le k (ce v)); [unfold cexp, FLT_exp; lia|].
  unfold round, F2R. simpl. rewrite Rmult_comm.
  exists (Znearest tie_even (scaled_mantissa radix2 fexp v)). ring.
Qed.

(* Fast2Sum is exact when a is a nonzero multiple of 2^k and |b| < 2^(k+1). *)
Lemma fs_exact_grid : forall a b k, format a -> format b -> multk k a -> a <> 0 ->
  Rabs b < bpow radix2 (k + 1) -> fst (fts a b) + snd (fts a b) = a + b.
Proof.
intros a b k Fa Fb Ma Ha Hb.
destruct (Req_dec b 0) as [Hb0|Hb0].
- apply (fast_two_sum_ok_exact emin prec Hp); auto. right; left; exact Hb0.
- apply (Fast2Sum_mag_exact emin prec Hp); auto.
  assert (Mb : (mag radix2 b <= k + 1)%Z) by (apply mag_le_bpow; auto).
  assert (Mab : (k + 1 <= mag radix2 a)%Z).
  { apply mag_ge_bpow. replace (k + 1 - 1)%Z with k by ring. now apply multk_abs_ge. }
  lia.
Qed.

(* 3 2^e is a number of the format for e >= emin and prec >= 2. *)
Lemma fmt_three : forall e, (emin <= e)%Z -> format (3 * bpow radix2 e).
Proof.
intros e He. apply (fmt_mult e); auto.
- exists 3%Z. reflexivity.
- rewrite Rabs_pos_eq by (assert (0 < bpow radix2 e) by apply bpow_gt_0; lra).
  rewrite bpow_plus, (Rmult_comm (bpow radix2 e)).
  apply Rmult_le_compat_r; [apply Rlt_le, bpow_gt_0|].
  rewrite <- IZR_Zpower by lia. apply IZR_le.
  assert (4 <= Zpower radix2 prec)%Z.
  { replace 4%Z with (Zpower radix2 2) by reflexivity. apply Zpower_le; lia. }
  lia.
Qed.

Lemma nz_fmt_ge : forall x, format x -> x <> 0 -> bpow radix2 emin <= Rabs x.
Proof.
intros x Fx Hx. apply (multk_abs_ge emin); auto.
apply (multk_le emin (ce x)); [unfold cexp, FLT_exp; lia | now apply multk_cexp].
Qed.

(* The case cexp x0 <= cexp y0, both heads nonzero. *)
Lemma gate5_le : forall x0 x1 y0 y1,
  format x0 -> format x1 -> format y0 -> format y1 ->
  halfulp x0 x1 -> halfulp y0 y1 -> x0 <> 0 -> y0 <> 0 -> (ce x0 <= ce y0)%Z ->
  fst (fts (rnd (x0 + y0)) (rnd (x1 + y1))) + snd (fts (rnd (x0 + y0)) (rnd (x1 + y1)))
    = rnd (x0 + y0) + rnd (x1 + y1).
Proof.
intros x0 x1 y0 y1 F0 F1 G0 G1 [_ H1] [_ K1] Hx Hy Hc.
set (s0 := rnd (x0 + y0)). set (s1 := rnd (x1 + y1)).
set (cx := ce x0) in *. set (cy := ce y0) in *.
assert (Fs0 : format s0) by (apply generic_format_round; auto with typeclass_instances).
assert (Fs1 : format s1) by (apply generic_format_round; auto with typeclass_instances).
destruct (Req_dec s0 0) as [Z0|Z0].
{ apply (fast_two_sum_ok_exact emin prec Hp); auto. left; exact Z0. }
assert (Ecx : (emin <= cx)%Z) by (unfold cx, cexp, FLT_exp; lia).
assert (Ecy : (emin <= cy)%Z) by (unfold cy, cexp, FLT_exp; lia).
assert (Mx0 : multk cx x0) by now apply multk_cexp.
assert (My0 : multk cy y0) by now apply multk_cexp.
destruct (Z_le_gt_dec cy (cx + 1)) as [A|B].
- (* the exponents of the heads are within one: a multiple of 2^cx *)
  apply (fs_exact_grid s0 s1 cx); auto.
  + unfold s0. apply rnd_multk; auto. apply multk_add; auto.
    apply (multk_le cx cy); [lia | exact My0].
  + destruct (Req_dec x1 0) as [X1|X1].
    * unfold s1. rewrite X1, Rplus_0_l, (rnd_fmt' y1 G1).
      apply Rle_lt_trans with (1 := K1). apply bpow_lt. lia.
    * assert (Ex : (emin <= cx - 1)%Z).
      { assert (bpow radix2 emin <= bpow radix2 (cx - 1)).
        { apply Rle_trans with (2 := H1). now apply nz_fmt_ge. }
        apply (le_bpow radix2). exact H. }
      assert (T : Rabs (x1 + y1) <= 3 * bpow radix2 (cx - 1)).
      { apply Rle_trans with (1 := Rabs_triang x1 y1).
        assert (bpow radix2 (cy - 1) <= bpow radix2 cx) by (apply bpow_le; lia).
        assert (bpow radix2 cx = 2 * bpow radix2 (cx - 1)).
        { rewrite bpow_pred. field. }
        lra. }
      apply Rle_lt_trans with (3 * bpow radix2 (cx - 1)).
      { unfold s1. apply (abs_round_le_generic radix2 fexp (Znearest tie_even));
          [now apply fmt_three | exact T]. }
      replace (cx + 1)%Z with ((cx - 1) + 2)%Z by ring. rewrite bpow_plus.
      assert (0 < bpow radix2 (cx - 1)) by apply bpow_gt_0.
      change (bpow radix2 2) with 4. lra.
- (* the heads do not cancel: s0 is a multiple of 2^(cy - 1) *)
  assert (My : (cy + prec = mag radix2 y0)%Z).
  { unfold cy, cexp, FLT_exp in *. lia. }
  assert (Ly : bpow radix2 (cy + prec - 1) <= Rabs y0).
  { rewrite My. now apply bpow_mag_le. }
  assert (Lx : Rabs x0 < bpow radix2 (cy + prec - 2)).
  { apply Rlt_le_trans with (bpow radix2 (mag radix2 x0)).
    - apply bpow_mag_gt.
    - apply bpow_le. unfold cx, cexp, FLT_exp in *. lia. }
  assert (Lsum : bpow radix2 (cy + prec - 2) <= Rabs (x0 + y0)).
  { assert (bpow radix2 (cy + prec - 1) = 2 * bpow radix2 (cy + prec - 2)).
    { replace (cy + prec - 2)%Z with ((cy + prec - 1) - 1)%Z by ring.
      rewrite (bpow_pred (cy + prec - 1)). field. }
    assert (Rabs y0 - Rabs x0 <= Rabs (x0 + y0)).
    { generalize (Rabs_triang (x0 + y0) (- x0)). rewrite Rabs_Ropp.
      replace (x0 + y0 + - x0) with y0 by ring. lra. }
    lra. }
  assert (Ls0 : bpow radix2 (cy + prec - 2) <= Rabs s0).
  { unfold s0. apply (abs_round_ge_generic radix2 fexp (Znearest tie_even));
      [apply generic_format_bpow; unfold FLT_exp; lia | exact Lsum]. }
  assert (Ms0 : multk (cy - 1) s0).
  { apply (multk_le (cy - 1) (ce s0)); [|now apply multk_cexp].
    assert (cy + prec - 1 <= mag radix2 s0)%Z.
    { apply mag_ge_bpow. replace (cy + prec - 1 - 1)%Z with (cy + prec - 2)%Z by ring. exact Ls0. }
    unfold cexp, FLT_exp. lia. }
  apply (fs_exact_grid s0 s1 (cy - 1)); auto.
  assert (T : Rabs (x1 + y1) <= 3 * bpow radix2 (cy - 2)).
  { apply Rle_trans with (1 := Rabs_triang x1 y1).
    assert (bpow radix2 (cx - 1) <= bpow radix2 (cy - 2)) by (apply bpow_le; lia).
    assert (bpow radix2 (cy - 1) = 2 * bpow radix2 (cy - 2)).
    { replace (cy - 2)%Z with ((cy - 1) - 1)%Z by ring. rewrite (bpow_pred (cy - 1)). field. }
    lra. }
  apply Rle_lt_trans with (3 * bpow radix2 (cy - 2)).
  { unfold s1. apply (abs_round_le_generic radix2 fexp (Znearest tie_even));
      [apply fmt_three; lia | exact T]. }
  replace (cy - 1 + 1)%Z with ((cy - 2) + 2)%Z by ring. rewrite bpow_plus.
  assert (0 < bpow radix2 (cy - 2)) by apply bpow_gt_0.
  change (bpow radix2 2) with 4. lra.
Qed.

(* The gate for every pair of heads with half-ulp tails. *)
Theorem gate5_exact : forall x0 x1 y0 y1,
  format x0 -> format x1 -> format y0 -> format y1 -> halfulp x0 x1 -> halfulp y0 y1 ->
  fst (fts (rnd (x0 + y0)) (rnd (x1 + y1))) + snd (fts (rnd (x0 + y0)) (rnd (x1 + y1)))
    = rnd (x0 + y0) + rnd (x1 + y1).
Proof.
intros x0 x1 y0 y1 F0 F1 G0 G1 Hx Hy.
assert (Fs0 : format (rnd (x0 + y0))) by (apply generic_format_round; auto with typeclass_instances).
assert (Fs1 : format (rnd (x1 + y1))) by (apply generic_format_round; auto with typeclass_instances).
(* a zero head: its tail is zero, and the gate is fts y0 y1 (or fts x0 x1), exact as |y1| <= |y0| *)
assert (Zcase : forall a0 a1 b0 b1, format b0 -> format b1 -> halfulp b0 b1 -> a0 = 0 -> a1 = 0 ->
  fst (fts (rnd (a0 + b0)) (rnd (a1 + b1))) + snd (fts (rnd (a0 + b0)) (rnd (a1 + b1)))
    = rnd (a0 + b0) + rnd (a1 + b1)).
{ intros a0 a1 b0 b1 Fb0 Fb1 [Hb1 Hb2] -> ->. rewrite !Rplus_0_l, !rnd_fmt' by assumption.
  apply (fast_two_sum_ok_exact emin prec Hp); auto.
  destruct (Req_dec b0 0) as [Z|Z]; [left; exact Z|].
  right; right; left. apply Rle_trans with (1 := Hb2).
  apply Rle_trans with (bpow radix2 (ce b0)); [apply bpow_le; lia|].
  apply multk_abs_ge; auto. now apply multk_cexp. }
destruct (Req_dec x0 0) as [X0|X0].
{ apply Zcase; auto. destruct Hx as [Hx _]. now apply Hx. }
destruct (Req_dec y0 0) as [Y0|Y0].
{ rewrite (Rplus_comm x0), (Rplus_comm x1). apply Zcase; auto. destruct Hy as [Hy _]. now apply Hy. }
destruct (Z_le_gt_dec (ce x0) (ce y0)) as [L|L].
- now apply gate5_le.
- rewrite (Rplus_comm x0), (Rplus_comm x1). apply gate5_le; auto. lia.
Qed.

End Gate5.

(* In the generated model: the first Fast2Sum of add_4_4 and of sub_4_4 is exact. *)
Theorem add_4_4_gate5_exact : forall emin prec, (2 <= prec)%Z ->
  forall x0 x1 x2 x3 y0 y1 y2 y3,
  normalized_4 emin prec x0 x1 x2 x3 -> normalized_4 emin prec y0 y1 y2 y3 ->
  fst (fast_two_sum emin prec tie_even (fst (two_sum emin prec tie_even x0 y0))
                                       (fst (two_sum emin prec tie_even x1 y1)))
  + snd (fast_two_sum emin prec tie_even (fst (two_sum emin prec tie_even x0 y0))
                                         (fst (two_sum emin prec tie_even x1 y1)))
  = fst (two_sum emin prec tie_even x0 y0) + fst (two_sum emin prec tie_even x1 y1).
Proof.
intros emin prec Hp x0 x1 x2 x3 y0 y1 y2 y3 [F0 [F1 [_ [_ [N0 _]]]]] [G0 [G1 [_ [_ [M0 _]]]]].
assert (Hg : Prec_gt_0 prec) by (unfold Prec_gt_0; lia).
change (fst (two_sum emin prec tie_even x0 y0))
  with (round radix2 (FLT_exp emin prec) (Znearest tie_even) (x0 + y0)).
change (fst (two_sum emin prec tie_even x1 y1))
  with (round radix2 (FLT_exp emin prec) (Znearest tie_even) (x1 + y1)).
apply (gate5_exact emin prec Hp); auto; apply normalized_halfulp; auto.
Qed.

Theorem sub_4_4_gate5_exact : forall emin prec, (2 <= prec)%Z ->
  forall x0 x1 x2 x3 y0 y1 y2 y3,
  normalized_4 emin prec x0 x1 x2 x3 -> normalized_4 emin prec y0 y1 y2 y3 ->
  fst (fast_two_sum emin prec tie_even (fst (two_sum emin prec tie_even x0 (- y0)))
                                       (fst (two_sum emin prec tie_even x1 (- y1))))
  + snd (fast_two_sum emin prec tie_even (fst (two_sum emin prec tie_even x0 (- y0)))
                                         (fst (two_sum emin prec tie_even x1 (- y1))))
  = fst (two_sum emin prec tie_even x0 (- y0)) + fst (two_sum emin prec tie_even x1 (- y1)).
Proof.
intros emin prec Hp x0 x1 x2 x3 y0 y1 y2 y3 [F0 [F1 [_ [_ [N0 _]]]]] [G0 [G1 [_ [_ [M0 _]]]]].
assert (Hg : Prec_gt_0 prec) by (unfold Prec_gt_0; lia).
change (fst (two_sum emin prec tie_even x0 (- y0)))
  with (round radix2 (FLT_exp emin prec) (Znearest tie_even) (x0 + - y0)).
change (fst (two_sum emin prec tie_even x1 (- y1)))
  with (round radix2 (FLT_exp emin prec) (Znearest tie_even) (x1 + - y1)).
apply (gate5_exact emin prec Hp); auto.
- now apply generic_format_opp.
- now apply generic_format_opp.
- now apply normalized_halfulp.
- apply halfulp_opp. now apply normalized_halfulp.
Qed.
