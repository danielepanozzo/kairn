(* EXPERIMENT (experiments/expansion4/README.md, "Step E2"): not part of the library's proofs.

   The third Fast2Sum of the four-limb sum (the twelfth operation of add_4_4, fast_two_sum av1 cv2)
   is exact, for every precision >= 3, for normalized operands. av1 = RN (s0 + s1) and cv1 its
   error (exact by Add44Gate5.v), cv2 the error of fast_two_sum cv1 dv1 (exact by Add44Gate10.v). The
   error of a rounded sum is at most each of its two operands, so |cv2| <= |cv1| <= 2^(e-1), e the
   exponent of the last place of av1, and av1 is a multiple of 2^e: Fast2Sum is exact
   (fs_exact_grid of Add44Gate5.v). *)
From Stdlib Require Import Reals ZArith Lia Lra.
From Flocq Require Import Core.
From Kairn.Gen Require Import Model Statements.
From Kairn Require Import Format EFT.
From Kairn Require Import Add44Net Add44Gate5 Add44Gate10.
Open Scope R_scope.

Section Gate12.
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

(* The error of RN (a + b) is at most |a| (and at most |b|): b is a candidate of the rounding. *)
Lemma err_le_left : forall a b, format a -> format b -> Rabs (a + b - rnd (a + b)) <= Rabs a.
Proof.
intros a b Fa Fb.
destruct (round_N_pt radix2 fexp tie_even (a + b)) as [_ H].
specialize (H b Fb).
assert (E1 : Rabs (a + b - rnd (a + b)) = Rabs (rnd (a + b) - (a + b))).
{ rewrite <- Rabs_Ropp. f_equal. ring. }
assert (E2 : Rabs (b - (a + b)) = Rabs a).
{ rewrite <- Rabs_Ropp. f_equal. ring. }
lra.
Qed.

Theorem gate12_exact : forall x0 x1 x2 y0 y1 y2,
  format x0 -> format x1 -> format x2 -> format y0 -> format y1 -> format y2 ->
  hu x0 x1 -> hu x1 x2 -> hu y0 y1 -> hu y1 y2 ->
  let s0 := rnd (x0 + y0) in let s1 := rnd (x1 + y1) in let s2 := rnd (x2 + y2) in
  let e1 := x1 + y1 - s1 in
  let av1 := fst (fts s0 s1) in let cv1 := snd (fts s0 s1) in
  let dv1 := rnd (e1 + s2) in
  let cv2 := snd (fts cv1 dv1) in
  fst (fts av1 cv2) + snd (fts av1 cv2) = av1 + cv2.
Proof.
intros x0 x1 x2 y0 y1 y2 F0 F1 F2 G0 G1 G2 HX1 HX2 HY1 HY2 s0 s1 s2 e1 av1 cv1 dv1 cv2.
assert (Fs0 : format s0) by apply (fmt_rnd emin prec). assert (Fs1 : format s1) by apply (fmt_rnd emin prec).
assert (Fav : format av1) by apply (fmt_rnd emin prec).
assert (Fcv1 : format cv1) by apply (fmt_snd_fast_two_sum emin prec).
assert (Fdv : format dv1) by apply (fmt_rnd emin prec).
assert (Fcv2 : format cv2) by apply (fmt_snd_fast_two_sum emin prec).
(* the two earlier gates are exact *)
assert (E5 : cv1 = s0 + s1 - av1).
{ pose proof (gate5_exact emin prec Hp x0 x1 y0 y1 F0 F1 G0 G1 HX1 HY1) as E.
  fold s0 s1 in E. unfold cv1, av1. lra. }
assert (E10 : cv2 = cv1 + dv1 - rnd (cv1 + dv1)).
{ pose proof (gate10_exact emin prec Hp3 x0 x1 x2 y0 y1 y2 F0 F1 F2 G0 G1 G2 HX1 HX2 HY1 HY2) as E.
  cbv zeta in E. fold s0 s1 s2 in E. fold e1 cv1 in E. fold dv1 in E.
  change (fst (fts cv1 dv1)) with (rnd (cv1 + dv1)) in E. unfold cv2. lra. }
destruct (Req_dec av1 0) as [Za|Za].
{ apply (fast_two_sum_ok_exact emin prec Hp); auto. left; exact Za. }
(* |cv2| <= |cv1| <= 2^(ce av1 - 1) *)
assert (L2 : Rabs cv2 <= Rabs cv1) by (rewrite E10; now apply err_le_left).
assert (L1 : Rabs cv1 <= bpow radix2 (ce av1 - 1)).
{ assert (Eav : av1 = rnd (s0 + s1)) by reflexivity. rewrite E5, Eav.
  destruct (err_half emin prec Hp3 s0 s1 Fs0 Fs1) as [[_ H]|H].
  - exact H.
  - rewrite H, Rabs_R0. apply Rlt_le, bpow_gt_0. }
apply (fs_exact_grid emin prec Hp av1 cv2 (ce av1)); auto.
- now apply (multk_cexp emin prec).
- apply Rle_lt_trans with (1 := L2). apply Rle_lt_trans with (1 := L1). apply bpow_lt. lia.
Qed.

End Gate12.

(* In the generated model: the third Fast2Sum of add_4_4 is exact, from precision 3. *)
Theorem add_4_4_gate12_exact : forall emin prec, (3 <= prec)%Z ->
  forall x0 x1 x2 x3 y0 y1 y2 y3,
  normalized_4 emin prec x0 x1 x2 x3 -> normalized_4 emin prec y0 y1 y2 y3 ->
  let a := fst (two_sum emin prec tie_even x0 y0) in
  let c := fst (two_sum emin prec tie_even x1 y1) in
  let d := snd (two_sum emin prec tie_even x1 y1) in
  let e := fst (two_sum emin prec tie_even x2 y2) in
  let av1 := fst (fast_two_sum emin prec tie_even a c) in
  let cv1 := snd (fast_two_sum emin prec tie_even a c) in
  let dv1 := fst (two_sum emin prec tie_even d e) in
  let cv2 := snd (fast_two_sum emin prec tie_even cv1 dv1) in
  fst (fast_two_sum emin prec tie_even av1 cv2) + snd (fast_two_sum emin prec tie_even av1 cv2)
    = av1 + cv2.
Proof.
intros emin prec Hp x0 x1 x2 x3 y0 y1 y2 y3
  [F0 [F1 [F2 [_ [N0 [N1 _]]]]]] [G0 [G1 [G2 [_ [M0 [M1 _]]]]]] a c d e av1 cv1 dv1 cv2.
assert (Hg : Prec_gt_0 prec) by (unfold Prec_gt_0; lia).
assert (Hp2 : (2 <= prec)%Z) by lia.
assert (Ed : d = x1 + y1 - c).
{ destruct (two_sum_exact emin prec Hp2 x1 y1 F1 G1) as [_ E]. unfold d, c. lra. }
pose proof (gate12_exact emin prec Hp x0 x1 x2 y0 y1 y2 F0 F1 F2 G0 G1 G2
  (normalized_halfulp emin prec x0 x1 F0 F1 N0) (normalized_halfulp emin prec x1 x2 F1 F2 N1)
  (normalized_halfulp emin prec y0 y1 G0 G1 M0) (normalized_halfulp emin prec y1 y2 G1 G2 M1)) as T.
cbv zeta in T.
assert (Ea : a = round radix2 (FLT_exp emin prec) (Znearest tie_even) (x0 + y0)) by reflexivity.
assert (Ec : c = round radix2 (FLT_exp emin prec) (Znearest tie_even) (x1 + y1)) by reflexivity.
assert (Ee : e = round radix2 (FLT_exp emin prec) (Znearest tie_even) (x2 + y2)) by reflexivity.
assert (Edv : dv1 = round radix2 (FLT_exp emin prec) (Znearest tie_even) (d + e)) by reflexivity.
unfold cv2, av1, cv1. rewrite Edv, Ed, Ea, Ec, Ee. exact T.
Qed.
