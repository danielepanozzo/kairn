(* sqr_2: the square of a two-limb number, with gradual underflow.

   The kernel (gen/kernels/sqr_2.kernel):
       (ch, cl1) = two_prod(x0, x0)      ch + cl1 = x0^2, exactly unless the product is tiny
       d         = prod(x1, const up(2)) 2 x1, exact (up(2) = 2 in a format that contains 1/2)
       cl2       = fma(x0, d, cl1)       RN(2 x0 x1 + cl1): the one rounding below ch
       (z0, z1)  = fast_two_sum(ch, cl2)
   that is, JMP17's DWTimesDW with y = x, its two cross products one FMA of the exact doubling,
   and the term x1^2 left out, as JMP17's DWTimesDW1 and DWTimesDW2 leave out x1 y1.

   Statement (sqr_2_spec): for x normalized, in any format with gradual underflow, precision
   at least 4 and 1/2 a number of it, the result z is normalized and
       |z - x^2| <= 3 u^2 x^2 + eta.

   The bound is this file's (no published bound for this listing is used). The proof follows
   the plan of Mul22.v (the proof of mul_2_2): scaling x by 2^a turns the format with smallest
   number eta into the one with smallest number 2^(2a) eta (Format.round_FLT_scale), so the
   theorem is proved for 1 <= x0 < 2 and EVERY position of eta. With u = 2^-prec the error of
   ch + cl2 against x^2 is the sum of three terms:
       the defect of TwoProd   |ch + cl1 - x0^2|          <= eta/2 (0 when eta <= 2u^2)
       the rounding of cl2     |cl2 - (2 x0 x1 + cl1)|    <= half a unit of |2 x0 x1 + cl1|
       the term left out       x1^2                       <= u^2
   and the proof splits on eta and on the binade of x0^2:
     eta <= 2u   x0 = 1: ch = 1, cl1 = 0, and |2 x1| <= 2u: u^2 + eta/2 + u^2;
                 1 < x0, x0^2 <= 2: |cl1| <= u, |2 x0 x1 + cl1| <= 4u: 2u^2 + eta + u^2,
                     against x^2 >= (1 + u)^2 (x0 >= 1 + 2u);
                 x0^2 > 2: |cl1| <= 2u, |2 x0 x1 + cl1| <= 8u: 4u^2 + eta + u^2,
                     against x^2 >= 2 (1 - u)^2;
     eta >= 4u   cl1 = 0, and every rounding loses at most eta/2: eta + u^2.
   The constant 3 is sharp: the middle case is nearly attained for x0 just above 1 and x1 just
   below u, where the rounding of cl2 loses nearly 2u^2 and x1^2 is nearly u^2; in binary64 the
   oracle's random cases reach 2.99999999999818 u^2 x^2 (x0 = 1 + 2^-42, x1 = (1 - 2^-53) 2^-53,
   scaled by 2^-455), in binary32 2.99999. The oracle's exhaustive runs of toy formats (every
   normalized pair of the format, through the generator's interpreter) give 1.88, 2.36, 2.65,
   2.82 u^2 x^2 at precisions 4 to 7 where u^2 x^2 >= 32 eta, and beyond 3 u^2 x^2 at most 0.86,
   0.96, 0.93, 0.95 eta at precisions 4 to 7 (fp:4:-17:12, fp:5:-15:8, fp:6:-14:5, fp:7:-11:0). *)
From Stdlib Require Import Reals ZArith Lia Lra Psatz.
From Flocq Require Import Core Plus_error Mult_error Relative.
From Kairn.Gen Require Import Model Statements.
From Kairn Require Import Format Transfer EFT Mul22.
Open Scope R_scope.

(** * The kernel over an arbitrary rounding function, with the doubling exact *)

Definition g_sqr_2 (rnd : R -> R) (x0 x1 : R) : R * R :=
  let ch := rnd (x0 * x0) in
  let cl1 := rnd (x0 * x0 - ch) in
  let cl2 := rnd (x0 * (x1 * 2) + cl1) in
  let s := rnd (ch + cl2) in
  let z := rnd (s - ch) in
  let e := rnd (cl2 - z) in
  (s, e).

(* Doubling a number of the format is exact. *)
Lemma fmt_double :
  forall emin prec {prec_gt_0_ : Prec_gt_0 prec} x,
  fmt emin prec x -> fmt emin prec (x * 2).
Proof.
intros emin prec Hp x Fx. unfold fmt in *.
destruct (FLT_format_generic radix2 emin prec x Fx) as [[m e] Ex Hm He].
apply generic_format_FLT. exists (Float radix2 m (e + 1)).
- rewrite Ex. unfold F2R. cbn [Fnum Fexp]. rewrite bpow_plus. change (bpow radix2 1) with 2. ring.
- exact Hm.
- cbn [Fexp] in He |- *. lia.
Qed.

(* up(2) is 2 in a format that contains 1/2. *)
Lemma up_two :
  forall emin prec {prec_gt_0_ : Prec_gt_0 prec},
  eta emin <= / 2 -> up_bound_dot_1_2 emin prec = 2.
Proof.
intros emin prec Hp He. unfold up_bound_dot_1_2.
assert (Hm : (emin <= -1)%Z).
{ apply (le_bpow radix2). rewrite pow2_m1. exact He. }
apply round_generic; auto with typeclass_instances.
rewrite <- pow2_1. apply generic_format_FLT_bpow; [exact Hp | lia].
Qed.

Lemma sqr_2_g :
  forall emin prec {prec_gt_0_ : Prec_gt_0 prec} choice x0 x1,
  eta emin <= / 2 -> fmt emin prec x1 ->
  sqr_2 emin prec choice x0 x1
  = g_sqr_2 (round radix2 (FLT_exp emin prec) (Znearest choice)) x0 x1.
Proof.
intros emin prec Hp choice x0 x1 He F1.
unfold sqr_2, two_prod, fast_two_sum, g_sqr_2. cbv zeta beta iota.
rewrite (up_two emin prec He), !Rplus_0_r.
rewrite (round_generic radix2 (FLT_exp emin prec) (Znearest choice) (x1 * 2))
  by (exact (fmt_double emin prec x1 F1)).
reflexivity.
Qed.

(* If a rounding rnd' commutes with the multiplication by c = a a, in the sense that
   rnd' (t c) = rnd t * c for all t, then running the kernel with rnd' on x a gives c times
   the result of running it with rnd on x. *)
Lemma g_sqr_2_scale :
  forall (rnd rnd' : R -> R) (a : R),
  (forall t, rnd' (t * (a * a)) = rnd t * (a * a)) ->
  forall x0 x1,
  g_sqr_2 rnd' (x0 * a) (x1 * a)
  = (fst (g_sqr_2 rnd x0 x1) * (a * a), snd (g_sqr_2 rnd x0 x1) * (a * a)).
Proof.
intros rnd rnd' a H x0 x1. unfold g_sqr_2. cbv zeta. cbn [fst snd].
replace (x0 * a * (x0 * a)) with (x0 * x0 * (a * a)) by ring. rewrite H.
set (ch := rnd (x0 * x0)).
replace (x0 * x0 * (a * a) - ch * (a * a)) with ((x0 * x0 - ch) * (a * a)) by ring. rewrite H.
set (cl1 := rnd (x0 * x0 - ch)).
replace (x0 * a * (x1 * a * 2) + cl1 * (a * a)) with ((x0 * (x1 * 2) + cl1) * (a * a)) by ring.
rewrite H.
set (cl2 := rnd (x0 * (x1 * 2) + cl1)).
rewrite <- Rmult_plus_distr_r, H.
set (s := rnd (ch + cl2)).
rewrite <- Rmult_minus_distr_r, H.
set (z := rnd (s - ch)).
rewrite <- Rmult_minus_distr_r, H.
reflexivity.
Qed.

Lemma g_sqr_2_zero : forall (rnd : R -> R), rnd 0 = 0 -> g_sqr_2 rnd 0 0 = (0, 0).
Proof.
intros rnd H0. unfold g_sqr_2. cbv zeta.
repeat first [rewrite Rmult_0_l | rewrite Rminus_0_r | rewrite Rplus_0_r | rewrite H0].
reflexivity.
Qed.

(** * The scaled problem: 1 <= x0 < 2, and eta anywhere *)

Section Core.
Variable emin prec : Z.
Hypothesis Hp : (4 <= prec)%Z.

Local Instance prec_pos : Prec_gt_0 prec.
Proof. unfold Prec_gt_0. lia. Qed.

Let u := pow2 (- prec).
Let eta := pow2 emin.
Notation rn := (RN emin prec).
Notation format := (generic_format radix2 (FLT_exp emin prec)).
Notation formatx := (generic_format radix2 (FLX_exp prec)).

(* The operand: a leading limb with prec significant bits in [1, 2 - 2u] (any exponent
   range: it need not be a multiple of eta), and a tail of magnitude at most u. *)
Variables x0 x1 : R.
Hypothesis Fx0 : formatx x0.
Hypothesis Hx0 : 1 <= x0 <= 2 - 2 * u.
Hypothesis Hx1 : Rabs x1 <= u.

(* The values of the kernel (the final fast_two_sum is treated as a whole). *)
Let ch := rn (x0 * x0).
Let cl1 := rn (x0 * x0 - ch).
Let cl2 := rn (x0 * (x1 * 2) + cl1).
Let xx := (x0 + x1) * (x0 + x1).

Let sqr_goal : Prop :=
  normalized_2 emin prec (fst (g_sqr_2 rn x0 x1)) (snd (g_sqr_2 rn x0 x1)) /\
  Rabs (fst (g_sqr_2 rn x0 x1) + snd (g_sqr_2 rn x0 x1) - xx) <= 3 * (u * u) * xx + eta.

(* u, eta and the powers of two that occur. *)
Let upos : 0 < u.
Proof. apply bpow_gt_0. Qed.
Let u16 : u <= / 16.
Proof. unfold u. change (/ 16) with (pow2 (-4)). apply bpow_le. lia. Qed.
Let etapos : 0 < eta.
Proof. apply bpow_gt_0. Qed.
Let P1 : pow2 (1 - prec) = 2 * u.
Proof. unfold u. replace (1 - prec)%Z with (1 + - prec)%Z by ring. now rewrite bpow_plus, pow2_1. Qed.
Let P2 : pow2 (2 - prec) = 4 * u.
Proof. unfold u. replace (2 - prec)%Z with (2 + - prec)%Z by ring. now rewrite bpow_plus, pow2_2. Qed.
Let P3 : pow2 (3 - prec) = 8 * u.
Proof. unfold u. replace (3 - prec)%Z with (3 + - prec)%Z by ring. now rewrite bpow_plus, pow2_3. Qed.
Let Q0 : pow2 (- prec - prec) = u * u.
Proof. unfold u. replace (- prec - prec)%Z with (- prec + - prec)%Z by ring. apply bpow_plus. Qed.
Let Q1 : pow2 (1 - prec - prec) = 2 * (u * u).
Proof. rewrite <- Q0. replace (1 - prec - prec)%Z with (1 + (- prec - prec))%Z by ring. now rewrite bpow_plus, pow2_1. Qed.
Let Q2 : pow2 (2 - prec - prec) = 4 * (u * u).
Proof. rewrite <- Q0. replace (2 - prec - prec)%Z with (2 + (- prec - prec))%Z by ring. now rewrite bpow_plus, pow2_2. Qed.
Let Q3 : pow2 (3 - prec - prec) = 8 * (u * u).
Proof. rewrite <- Q0. replace (3 - prec - prec)%Z with (3 + (- prec - prec))%Z by ring. now rewrite bpow_plus, pow2_3. Qed.

(* One rounding. *)
Let err : forall t j B, Rabs t <= pow2 j -> pow2 (j - prec) <= 2 * B -> eta <= 2 * B ->
  Rabs (rn t - t) <= B.
Proof. intros t j B. apply (round_error_le emin prec tie_even). Qed.
Let Frn : forall t, format (rn t).
Proof. intros t. apply generic_format_round; auto with typeclass_instances. Qed.
Let mag_le : forall t j, Rabs t <= pow2 j -> Rabs (rn t) <= pow2 j.
Proof. intros t j H. exact (RN_abs_le_bpow emin prec t j H). Qed.
Let zero : forall t, Rabs t <= / 2 * eta -> rn t = 0.
Proof.
intros t Ht. apply (RN_small_zero emin prec). unfold eta in Ht.
replace (emin - 1)%Z with (-1 + emin)%Z by ring. now rewrite bpow_plus, pow2_m1.
Qed.

(* The exact terms. *)
Let Hx1x1 : Rabs (x1 * x1) <= u * u.
Proof. now apply Rabs_mult_le. Qed.
Let Hx1x1' : 0 <= x1 * x1.
Proof. nra. Qed.
Let H2x : Rabs (x0 * (x1 * 2)) <= (2 - 2 * u) * (u * 2).
Proof.
apply Rabs_mult_le. rewrite Rabs_pos_eq; lra.
rewrite Rabs_mult, (Rabs_pos_eq 2) by lra. lra.
Qed.
Let Hx0x0 : 1 <= x0 * x0 <= 4.
Proof. split; nra. Qed.
Let Hxx : x0 * x0 * ((1 - u) * (1 - u)) <= xx.
Proof. apply xy_lower; lra. Qed.

(* The error of the kernel is the sum of the errors of its operations, less x1^2. *)
Let decomp :
  ch + cl2 - xx = (ch + cl1 - x0 * x0) + (cl2 - (x0 * (x1 * 2) + cl1)) - x1 * x1.
Proof. unfold xx. ring. Qed.

(* The defect of TwoProd. *)
Let Ec : Rabs (ch + cl1 - x0 * x0) <= / 2 * eta.
Proof. apply (two_prod_defect emin prec tie_even x0 x0 Fx0 Fx0). Qed.

(* What remains to be shown in each case: the final fast_two_sum is applicable, and
   ch + cl2 is close enough to x^2. *)
Lemma sqr_finish :
  forall B, Rabs cl2 <= Rabs ch -> Rabs (ch + cl2 - xx) <= B ->
  B <= 3 * (u * u) * xx + eta -> sqr_goal.
Proof.
intros B H1 H2 H3. unfold sqr_goal.
assert (E : g_sqr_2 rn x0 x1 = fast_two_sum emin prec tie_even ch cl2).
{ unfold g_sqr_2, fast_two_sum. reflexivity. }
rewrite E.
assert (Hp2 : (2 <= prec)%Z) by lia.
destruct (fast_two_sum_norm emin prec Hp2 ch cl2 (Frn _) (Frn _) H1) as [N S].
split. exact N. rewrite S. now apply Rle_trans with B.
Qed.

(* The bound, from the bounds of the three terms. *)
Lemma sqr_bound :
  forall A C, Rabs (ch + cl1 - x0 * x0) <= A -> Rabs (cl2 - (x0 * (x1 * 2) + cl1)) <= C ->
  Rabs (ch + cl2 - xx) <= A + C + u * u.
Proof.
intros A C HA HC. rewrite decomp. unfold Rminus at 1.
apply Rabs_plus_le. now apply Rabs_plus_le. rewrite Rabs_Ropp. exact Hx1x1.
Qed.

(* The leading product is at least 1 when 1 is a number of the format. *)
Lemma sqr_ch_ge_1 : (emin <= 0)%Z -> 1 <= Rabs ch.
Proof.
intros He. apply (round_abs_ge emin prec tie_even).
- change 1 with (pow2 0). apply generic_format_bpow. unfold FLT_exp. lia.
- rewrite Rabs_pos_eq; lra.
Qed.

(** ** eta <= 2u: one rounding of a cross term of at most 8u *)

Lemma sqr_low : (emin <= 1 - prec)%Z -> sqr_goal.
Proof.
intros He.
assert (Heta : eta <= 2 * u). { rewrite <- P1. apply bpow_le. exact He. }
assert (C1 : 1 <= Rabs ch) by (apply sqr_ch_ge_1; lia).
(* cl1, at most 2u *)
assert (Hc : Rabs (x0 * x0 - ch) <= pow2 (1 - prec)).
{ rewrite P1, <- Rabs_Ropp, Ropp_minus_distr.
  apply err with 2%Z. rewrite pow2_2, Rabs_pos_eq; lra. rewrite P2; lra. lra. }
assert (Mc : Rabs cl1 <= 2 * u). { rewrite <- P1. now apply mag_le. }
assert (T : Rabs (x0 * (x1 * 2) + cl1) <= pow2 (3 - prec)).
{ rewrite P3. apply Rle_trans with ((2 - 2 * u) * (u * 2) + 2 * u). now apply Rabs_plus_le. nra. }
assert (M2 : Rabs cl2 <= Rabs ch).
{ apply Rle_trans with (2 := C1). apply Rle_trans with (pow2 (3 - prec)).
  now apply mag_le. rewrite P3. lra. }
destruct (Rlt_or_le 2 (x0 * x0)) as [Hbig|Hsmall].
- (* x0^2 > 2: x^2 >= 2 (1 - u)^2 pays for a rounding error of 4u^2 *)
  assert (E2 : Rabs (cl2 - (x0 * (x1 * 2) + cl1)) <= 4 * (u * u) + / 2 * eta).
  { apply err with (1 := T). rewrite Q3; nra. nra. }
  assert (Hxx2 : 2 * ((1 - u) * (1 - u)) <= xx). { apply Rle_trans with (2 := Hxx). nra. }
  apply sqr_finish with (/ 2 * eta + (4 * (u * u) + / 2 * eta) + u * u); trivial.
  + now apply sqr_bound.
  + assert (K : 0 <= (u * u) * (xx - 2 * ((1 - u) * (1 - u)))) by (apply Rmult_le_pos; nra).
    assert (K2 : 0 <= (u * u) * (1 - 12 * u)) by (apply Rmult_le_pos; nra).
    assert (K3 : 0 <= (u * u) * (u * u)) by nra.
    nra.
- destruct (Req_dec x0 1) as [X1|X1].
  + (* x0 = 1: the leading product is exact, and |2 x1| <= 2u *)
    assert (Ech : ch = 1).
    { unfold ch. rewrite X1, Rmult_1_l. apply round_generic; auto with typeclass_instances.
      change 1 with (pow2 0). apply generic_format_bpow. unfold FLT_exp. lia. }
    assert (Z1 : cl1 = 0).
    { unfold cl1. rewrite Ech, X1, Rmult_1_l, Rminus_diag. apply round_0; auto with typeclass_instances. }
    assert (Ec0 : Rabs (ch + cl1 - x0 * x0) <= 0).
    { rewrite Ech, Z1, X1. replace (1 + 0 - 1 * 1) with 0 by ring. rewrite Rabs_R0. lra. }
    assert (T1 : Rabs (x0 * (x1 * 2) + cl1) <= pow2 (1 - prec)).
    { rewrite Z1, Rplus_0_r, X1, Rmult_1_l, P1, Rabs_mult, (Rabs_pos_eq 2) by lra. lra. }
    assert (E2 : Rabs (cl2 - (x0 * (x1 * 2) + cl1)) <= u * u + / 2 * eta).
    { apply err with (1 := T1). rewrite Q1; nra. nra. }
    assert (Hxx1 : (1 - u) * (1 - u) <= xx). { apply Rle_trans with (2 := Hxx). nra. }
    apply sqr_finish with (0 + (u * u + / 2 * eta) + u * u); trivial.
    * now apply sqr_bound.
    * assert (K : 0 <= (u * u) * (xx - (1 - u) * (1 - u))) by (apply Rmult_le_pos; nra).
      assert (K2 : 0 <= (u * u) * (1 - 6 * u)) by (apply Rmult_le_pos; nra).
      assert (K3 : 0 <= (u * u) * (u * u)) by nra.
      nra.
  + (* 1 < x0, x0^2 <= 2: |cl1| <= u and |2 x0 x1 + cl1| <= 4u, against x^2 >= (1 + u)^2 *)
    assert (F1 : formatx 1).
    { change 1 with (pow2 0). apply generic_format_bpow. unfold FLX_exp. lia. }
    assert (Hlt : 1 < x0).
    { destruct (Rle_lt_or_eq_dec 1 x0 (proj1 Hx0)) as [H|H]. exact H.
      exfalso. apply X1. now symmetry. }
    assert (Hx' : 1 + 2 * u <= x0).
    { rewrite <- P1. replace (1 - prec)%Z with (- prec + 1)%Z by ring.
      rewrite <- (succ_FLX_1 radix2 prec). apply succ_le_lt; auto with typeclass_instances. }
    assert (Hxu : (1 + u) * (1 + u) <= xx).
    { unfold xx. generalize (Rabs_le_inv _ _ Hx1). intros A. apply Rmult_le_compat; lra. }
    assert (Hc' : Rabs (x0 * x0 - ch) <= pow2 (- prec)).
    { fold u. rewrite <- Rabs_Ropp, Ropp_minus_distr.
      apply err with 1%Z. rewrite pow2_1, Rabs_pos_eq; lra. rewrite P1; lra. lra. }
    assert (Mc' : Rabs cl1 <= u) by now apply mag_le.
    assert (Hx32 : x0 <= 3 / 2) by nra.
    assert (T2 : Rabs (x0 * (x1 * 2) + cl1) <= pow2 (2 - prec)).
    { rewrite P2. apply Rle_trans with (Rabs (x0 * (x1 * 2)) + Rabs cl1). apply Rabs_triang.
      rewrite Rabs_mult, (Rabs_pos_eq x0) by lra. rewrite Rabs_mult, (Rabs_pos_eq 2) by lra.
      assert (K : x0 * (Rabs x1 * 2) <= 3 / 2 * (u * 2)).
      { apply Rmult_le_compat; try lra. apply Rmult_le_pos; [apply Rabs_pos|lra]. }
      lra. }
    assert (E2 : Rabs (cl2 - (x0 * (x1 * 2) + cl1)) <= 2 * (u * u) + / 2 * eta).
    { apply err with (1 := T2). rewrite Q2; nra. nra. }
    apply sqr_finish with (/ 2 * eta + (2 * (u * u) + / 2 * eta) + u * u); trivial.
    * now apply sqr_bound.
    * assert (K : 0 <= (u * u) * (xx - (1 + u) * (1 + u))) by (apply Rmult_le_pos; nra).
      nra.
Qed.

(** ** eta >= 4u: cl1 is zero, and each of the two roundings loses at most eta/2 *)

Lemma sqr_high : (2 - prec <= emin)%Z -> sqr_goal.
Proof.
intros He.
assert (Heta : 4 * u <= eta). { rewrite <- P2. apply bpow_le. exact He. }
assert (Hc : Rabs (ch - x0 * x0) <= / 2 * eta).
{ apply err with 2%Z. rewrite pow2_2, Rabs_pos_eq; lra. rewrite P2; lra. lra. }
assert (Z1 : cl1 = 0). { apply zero. rewrite <- Rabs_Ropp, Ropp_minus_distr. exact Hc. }
assert (Ec' : Rabs (ch + cl1 - x0 * x0) <= / 2 * eta).
{ rewrite Z1, Rplus_0_r. exact Hc. }
assert (T : Rabs (x0 * (x1 * 2) + cl1) <= pow2 (2 - prec)).
{ rewrite Z1, Rplus_0_r, P2. apply Rle_trans with (1 := H2x). nra. }
assert (E2 : Rabs (cl2 - (x0 * (x1 * 2) + cl1)) <= / 2 * eta).
{ apply err with (1 := T). rewrite Q2; nra. lra. }
assert (M2 : Rabs cl2 <= Rabs ch).
{ destruct (Z_le_gt_dec emin 0) as [H0|H0].
  - apply Rle_trans with (2 := sqr_ch_ge_1 H0). apply Rle_trans with (pow2 (2 - prec)).
    now apply mag_le. rewrite P2. lra.
  - (* eta >= 2: the cross term rounds to zero *)
    assert (Heta2 : 2 <= eta). { rewrite <- pow2_1. apply bpow_le. lia. }
    assert (Z2 : cl2 = 0). { apply zero. rewrite P2 in T. lra. }
    rewrite Z2, Rabs_R0. apply Rabs_pos. }
assert (Hxx1 : (1 - u) * (1 - u) <= xx). { apply Rle_trans with (2 := Hxx). nra. }
apply sqr_finish with (/ 2 * eta + / 2 * eta + u * u); trivial.
- now apply sqr_bound.
- assert (K : 0 <= (u * u) * (xx - (1 - u) * (1 - u))) by (apply Rmult_le_pos; nra).
  nra.
Qed.

(* All positions of eta. *)
Theorem sqr_core : sqr_goal.
Proof.
destruct (Z_le_gt_dec emin (1 - prec)) as [H|H]. now apply sqr_low.
apply sqr_high. lia.
Qed.

End Core.

(** * The generated statement (proofs/gen/Statements.v) *)

Theorem sqr_2_correct : sqr_2_spec.
Proof.
intros emin prec Hp x0 x1 [F0 [F1 Hx]] Hhalf.
assert (Hp0 : Prec_gt_0 prec) by (apply prec_gt_0_of_le with 4%Z; lia).
unfold fmt in F0, F1.
assert (R0 : RN emin prec 0 = 0) by (apply round_0; auto with typeclass_instances).
assert (Hu2 : u prec ^ 2 = pow2 (- prec) * pow2 (- prec)) by (unfold u; ring).
assert (Hpos : forall v, 0 <= 3 * u prec ^ 2 * Rabs v + 1 * eta emin).
{ intros v. rewrite Hu2. unfold eta.
  generalize (bpow_gt_0 radix2 (- prec)) (bpow_gt_0 radix2 emin) (Rabs_pos v). nra. }
assert (Hzero : normalized_2 emin prec 0 0).
{ repeat split; try apply generic_format_0. now rewrite Rplus_0_l. }
rewrite (sqr_2_g emin prec tie_even x0 x1 Hhalf F1).
(* a zero operand: every value of the kernel is zero *)
destruct (Req_dec x0 0) as [Zx|Zx].
{ assert (Zx1 : x1 = 0).
  { rewrite Zx, Rplus_0_l in Hx. unfold RN in Hx.
    rewrite round_generic in Hx; auto with typeclass_instances. }
  rewrite Zx, Zx1, g_sqr_2_zero by exact R0.
  split. exact Hzero.
  replace (0 + 0 - (0 + 0) * (0 + 0)) with 0 by ring. rewrite Rabs_R0. apply Hpos. }
(* a nonzero operand: scale the leading limb into [1, 2) *)
assert (FX0 : generic_format radix2 (FLX_exp prec) x0) by now apply generic_format_FLX_FLT with emin.
destruct (scale_to_12 prec x0 FX0 Zx) as [a [Sa Ha]].
set (ka := (1 - mag radix2 x0)%Z) in *.
assert (Sc : spow (a * a) (ka + ka)) by now apply spow_mult.
assert (Hc : Rabs (a * a) = pow2 (ka + ka)) by now apply spow_abs.
assert (Hc0 : 0 < Rabs (a * a)) by (rewrite Hc; apply bpow_gt_0).
assert (Zc : a * a <> 0). { intros Z. rewrite Z, Rabs_R0 in Hc0. lra. }
(* the tail, scaled, is at most u *)
assert (Tx : Rabs (x1 * a) <= pow2 (- prec)).
{ rewrite Rabs_mult, (spow_abs a ka Sa).
  assert (Hn : x0 = round radix2 (FLX_exp prec) (Znearest tie_even) (x0 + x1)).
  { rewrite Hx at 1. unfold RN. apply round_plus_FLT_FLX; auto with typeclass_instances. }
  generalize (normalized_tail_FLX prec tie_even x0 x1 Hn Zx). intros H.
  apply Rle_trans with (/ 2 * pow2 (mag radix2 x0 - prec) * pow2 ka).
  - apply Rmult_le_compat_r. apply bpow_ge_0. exact H.
  - rewrite Rmult_assoc, <- bpow_plus. unfold ka.
    replace (mag radix2 x0 - prec + (1 - mag radix2 x0))%Z with (1 + - prec)%Z by ring.
    rewrite bpow_plus, pow2_1. lra. }
assert (FXa : generic_format radix2 (FLX_exp prec) (x0 * a)).
{ destruct Sa as [-> | ->]. now apply formatx_scale.
  replace (x0 * - pow2 ka) with (- (x0 * pow2 ka)) by ring.
  apply generic_format_opp. now apply formatx_scale. }
(* the scaled problem, in the format with smallest number 2^(ka + ka) eta *)
generalize (sqr_core (emin + (ka + ka)) prec Hp (x0 * a) (x1 * a) FXa Ha Tx).
set (rnd := round radix2 (FLT_exp emin prec) (Znearest tie_even)).
change (RN (emin + (ka + ka)) prec)
  with (round radix2 (FLT_exp (emin + (ka + ka)) prec) (Znearest tie_even)).
rewrite (g_sqr_2_scale rnd (round radix2 (FLT_exp (emin + (ka + ka)) prec) (Znearest tie_even)) a)
  by (intros t; exact (RN_scale_spow emin prec (a * a) (ka + ka) t Sc)).
(* the limbs of the result are numbers of the format *)
assert (Fz : fmt emin prec (fst (g_sqr_2 rnd x0 x1)) /\ fmt emin prec (snd (g_sqr_2 rnd x0 x1))).
{ unfold g_sqr_2, rnd. cbv zeta. cbn [fst snd].
  split; apply generic_format_round; auto with typeclass_instances. }
destruct Fz as [Fz0 Fz1].
destruct (g_sqr_2 rnd x0 x1) as [z0 z1]. cbn [fst snd] in *.
intros [[_ [_ N]] B]. split.
- (* normalized *)
  repeat split; trivial.
  apply Rmult_eq_reg_r with (a * a); trivial.
  rewrite N at 1. rewrite <- Rmult_plus_distr_r. now apply RN_scale_spow.
- (* the bound, divided by a^2 *)
  apply Rmult_le_reg_r with (Rabs (a * a)); trivial.
  rewrite <- Rabs_mult.
  replace ((z0 + z1 - (x0 + x1) * (x0 + x1)) * (a * a))
    with (z0 * (a * a) + z1 * (a * a) - (x0 * a + x1 * a) * (x0 * a + x1 * a)) by ring.
  apply Rle_trans with (1 := B).
  rewrite Hu2.
  assert (Exx : (x0 * a + x1 * a) * (x0 * a + x1 * a) = Rabs ((x0 + x1) * (x0 + x1)) * Rabs (a * a)).
  { rewrite <- Rabs_mult. rewrite Rabs_pos_eq. ring.
    apply Rmult_le_pos; apply Rle_0_sqr. }
  rewrite Exx.
  replace ((3 * (pow2 (- prec) * pow2 (- prec)) * Rabs ((x0 + x1) * (x0 + x1))
            + 1 * eta emin) * Rabs (a * a))
    with (3 * (pow2 (- prec) * pow2 (- prec)) * (Rabs ((x0 + x1) * (x0 + x1)) * Rabs (a * a))
          + eta emin * Rabs (a * a)) by ring.
  apply Rplus_le_compat_l.
  rewrite Hc. unfold eta. rewrite bpow_plus. lra.
Qed.
