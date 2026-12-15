(* div_2_1: a 2-limb number divided by a number of the format (JMP17 Algorithm 15,
   DWDivFP3), with gradual underflow.

   The kernel (proofs/gen/Model.v), with RN the rounding to nearest even:
       th = RN(x0 / a)                       the leading quotient
       ph = RN(th a), pl = RN(th a - ph)     TwoProd(th, a), with an FMA
       dh = RN(x0 - ph), dt = RN(dh - pl)    the remainder x0 - th a
       d  = RN(dt + x1)                      the remainder of x = x0 + x1
       tl = RN(d / a)                        the correction of the quotient
       z  = Fast2Sum(th, tl).
   In JMP17 the lines of dh and dt are exact operations; here they are roundings, as in
   the C++, and the proof shows when they are exact and bounds them otherwise.

   Statement (div_2_1_spec): for x = x0 + x1 normalized and a <> 0 a number of the format,
   in any format with gradual underflow and precision at least 4, the result z is
   normalized and
       |z - x/a| <= 3 u^2 |x/a| + eta + 2 eta/|a|        (u = 2^-prec, eta = 2^emin).

   Sources.
   - JMP17: M. Joldes, J.-M. Muller, V. Popescu, "Tight and rigorous error bounds for basic
     building blocks of double-word arithmetic", ACM TOMS 44(2), 2017: Algorithm 15
     (DWDivFP3) and Theorem 6.2 (relative error 3 u^2, without underflow, prec >= 4).
     Their proof uses Lemma 6.3 (how close x0/a can be to a midpoint); this file does not.
   - MR22: J.-M. Muller, L. Rideau, "Formalization of double-word arithmetic, and comments
     on 'Tight and rigorous error bounds for basic building blocks of double-word
     arithmetic'", ACM TOMS 48(1), 2022, which formalizes Theorem 6.2 without underflow
     (DWDFP3_correct in DWDivFP.v). This file uses one lemma of that development only:
     Fast2Sum is exact when the exponent of its second operand is at most that of the
     first (third_party/mr22/F2SumFLT.v, Fast2Sum_correct_proof_flt; MIT license,
     reproduced in third_party/mr22/LICENSE).
   - Classical facts, from Flocq: Sterbenz's lemma (x - y is exact when y/2 <= x <= 2y);
     the error of one rounding with gradual underflow, relative (at most u |v|) or
     absolute (at most eta/2) (error_N_FLT, relative_error_N_FLT); the sum of two numbers
     of the format is exact when it is below 2^(emin + prec) (FLT_format_plus_small).
     From EFT.v: the error of TwoProd with underflow, |ph + pl - th a| <= eta/2
     (two_prod_defect).

   The route, and why. The brief offered two routes: transfer the published bound where
   nothing underflows and bound the rest crudely, or redo the analysis directly with
   underflow. This file takes the direct route. The transfer route would rest on an FLX
   theorem that is not available as it stands (MR22's DWDFP3_correct keeps, as a premise,
   an error-free product for ALL reals, which is false) and on Lemma 6.3; the direct
   analysis below is short, needs neither, and makes every underflow term explicit.

   The plan, in plain words.

   1. Scaling. As in Mul22.v, x is multiplied by a power of two c that brings x0 into
      [1, 2), and a by a power of two e that brings a into [1, 2). The quotients th and
      tl are then scaled by c/e, while the products and the remainders (ph, pl, dh, dt, d)
      are scaled by c. So after scaling the quotients and the remainders live in two
      formats with different smallest numbers: eta_q for the quotients, eta_r for the
      remainders (g_div_2_1 and g_div_2_1_scale below). The theorem is proved for
      1 <= x0, a < 2 and EVERY position of eta_q and eta_r (section Core), then scaled
      back: the terms eta and 2 eta/|a| of the statement are eta_q and 2 eta_r / a there.

   2. The scaled problem splits on the positions of eta_q and eta_r:

      eta_q >= 2u     (regime_q_coarse) the quotient has fewer than prec significant
                      bits, so the error of th is at most eta_q/2. If eta_r <= eta_q,
                      each step of the remainder has a relative error of at most u, tl is
                      at most 2 eta_q and its rounding costs eta_q/2 again: the total
                      error is below eta_q + eta_r/(2a). If eta_r >= 2 eta_q, the
                      remainder rounds to zero, tl = 0, and the error is that of th.
      eta_q <= u and eta_r >= 4u^2 (regime_r_coarse) th has prec bits and is at least
                      1/2. The remainder x0 + x1 - (ph + pl) is computed exactly (each
                      sum is below 2^(emin + prec) of the remainder format); the only
                      errors are TwoProd's (eta_r/2, divided by a) and the rounding of
                      tl (u |d/a| + eta_q/2); u^2 a + u^2 <= 3 u^2 x up to terms that
                      eta_r >= 4u^2 absorbs.
      eta_q <= u and eta_r <= 2u^2 (regime_fine) the case of JMP17. TwoProd and the
                      remainder x0 - th a are exact: th, a, x0 and ph are integer
                      multiples of 2^(1 - 2 prec), and so are their differences, which
                      have at most prec bits. The error is that of tl plus that of
                      d = RN(x0 - th a + x1), divided by a. If x0 = th a, then d = x1 and
                      the error is at most u^2 |x/a| + eta_q/2. Otherwise:
                      - a <= x0 (the quotient is in [1, 2)): then a <> 1 and x0 <> a
                        (either would give x0 = th a), and since a and x0 are multiples
                        of 2u, a >= 1 + 2u and x0 >= a + 2u. The error is at most
                        u^2 + 2u^2/a + eta_q/2, and a + 2 <= 3x gives 3u^2 x/a.
                      - x0 < a (the quotient is in [1/2, 1), where th is twice as
                        accurate): the error is at most u^2 + u^2/a + eta_q/2, and
                        a + 1 <= 3x (x >= 1 - u/2) gives 3u^2 x/a.
                      These two facts (a >= 1 + 2u, and the factor 2 of accuracy below
                      1) replace JMP17's Lemma 6.3.

   3. In every case |tl| <= |th| or |tl| < 2^(emin + prec), so the final Fast2Sum is
      exact (EFT.fast_two_sum_norm, or MR22's lemma in the second case) and returns a
      normalized pair whose sum is th + tl (fast_two_sum_ok).

   The case x0 = 0 is separate: then x1 = 0 and every value of the kernel is zero.

   The constants of the statement are those generated (3, 1 and 2): none was changed. *)
From Stdlib Require Import Reals ZArith Lia Lra Psatz.
From Flocq Require Import Core Plus_error Mult_error Relative Sterbenz.
From Double Require F2SumFLT.
From Kairn.Gen Require Import Model Statements.
From Kairn Require Import Format Transfer EFT Normalized Mul22.
Open Scope R_scope.

(** * Real-number lemmas *)

Lemma Rabs_sub_le : forall a b A B, Rabs a <= A -> Rabs b <= B -> Rabs (a - b) <= A + B.
Proof.
intros a b A B Ha Hb. unfold Rminus. apply Rle_trans with (1 := Rabs_triang a (- b)).
rewrite Rabs_Ropp. lra.
Qed.

(* Integer multiples of a power of two. *)
Lemma mult_shift :
  forall m j k, (0 <= j)%Z -> IZR m * pow2 (k + j) = IZR (m * radix2 ^ j) * pow2 k.
Proof.
intros m j k Hj. rewrite mult_IZR, IZR_Zpower by exact Hj. rewrite bpow_plus. ring.
Qed.

(* Two different multiples of 2^k are at least 2^k apart. *)
Lemma mult_gap :
  forall m n k, IZR m * pow2 k < IZR n * pow2 k -> IZR m * pow2 k + pow2 k <= IZR n * pow2 k.
Proof.
intros m n k H.
assert (Hk : 0 < pow2 k) by apply bpow_gt_0.
assert (Hmn : (m < n)%Z).
{ apply lt_IZR. apply Rmult_lt_reg_r with (pow2 k); trivial. }
assert (IZR m + 1 <= IZR n) by (rewrite <- plus_IZR; apply IZR_le; lia).
nra.
Qed.

(** * One rounding to nearest, with gradual underflow *)

Section Rounding.
Variable emin prec : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.
Notation format := (generic_format radix2 (FLT_exp emin prec)).
Notation rn := (RN emin prec).

Lemma rn_0 : rn 0 = 0.
Proof. unfold RN. apply round_0; auto with typeclass_instances. Qed.

Lemma rn_format : forall t, format (rn t).
Proof. intros t. unfold RN. apply generic_format_round; auto with typeclass_instances. Qed.

Lemma rn_generic : forall t, format t -> rn t = t.
Proof. intros t Ft. unfold RN. apply round_generic; auto with typeclass_instances. Qed.

Lemma rn_le : forall s t, s <= t -> rn s <= rn t.
Proof. intros s t H. unfold RN. apply round_le; auto with typeclass_instances. Qed.

(* The error of one rounding is either relative (at most u |t|) or absolute (at most
   eta/2): Flocq's error_N_FLT. *)
Lemma rn_err_cases :
  forall t, Rabs (rn t - t) <= pow2 (- prec) * Rabs t \/ Rabs (rn t - t) <= / 2 * pow2 emin.
Proof.
intros t.
destruct (error_N_FLT radix2 emin prec prec_gt_0_ tie_even t) as [e [f [He [Hf [H0 E]]]]].
unfold RN. rewrite E.
destruct (Rmult_integral _ _ H0) as [Hz|Hz]; rewrite Hz.
- right. replace (t * (1 + 0) + f - t) with f by ring. exact Hf.
- left. replace (t * (1 + e) + 0 - t) with (e * t) by ring.
  rewrite Rabs_mult. apply Rmult_le_compat_r. apply Rabs_pos.
  apply Rle_trans with (1 := He).
  replace (- prec + 1)%Z with (1 + - prec)%Z by ring. rewrite bpow_plus, pow2_1. lra.
Qed.

Lemma rn_err : forall t, Rabs (rn t - t) <= pow2 (- prec) * Rabs t + / 2 * pow2 emin.
Proof.
intros t.
assert (A0 : 0 <= pow2 (- prec) * Rabs t) by (apply Rmult_le_pos; [apply bpow_ge_0 | apply Rabs_pos]).
assert (A1 : 0 < pow2 emin) by apply bpow_gt_0.
destruct (rn_err_cases t) as [H|H]; lra.
Qed.

(* The sum of two numbers of the format is exact below 2^(emin + prec), so its rounding
   error is relative only. *)
Lemma rn_plus_rel :
  forall x y, format x -> format y ->
  Rabs (rn (x + y) - (x + y)) <= pow2 (- prec) * Rabs (x + y).
Proof.
intros x y Fx Fy.
destruct (Rle_or_lt (Rabs (x + y)) (pow2 (prec + emin))) as [H|H].
- rewrite rn_generic by (apply FLT_format_plus_small; assumption).
  unfold Rminus. rewrite Rplus_opp_r, Rabs_R0.
  apply Rmult_le_pos; [apply bpow_ge_0 | apply Rabs_pos].
- unfold RN. apply Rle_trans with (/ 2 * pow2 (- prec + 1) * Rabs (x + y)).
  + apply (relative_error_N_FLT radix2 emin prec prec_gt_0_ tie_even).
    apply Rlt_le, Rle_lt_trans with (2 := H). apply bpow_le. lia.
  + replace (- prec + 1)%Z with (1 + - prec)%Z by ring. rewrite bpow_plus, pow2_1. lra.
Qed.

Lemma rn_minus_rel :
  forall x y, format x -> format y ->
  Rabs (rn (x - y) - (x - y)) <= pow2 (- prec) * Rabs (x - y).
Proof.
intros x y Fx Fy. replace (x - y) with (x + - y) by ring.
apply rn_plus_rel; trivial. now apply generic_format_opp.
Qed.

(* A positive number rounds to zero or to a number within a factor 2 of it. *)
Lemma rn_pos_factor2 :
  (2 <= prec)%Z ->
  forall t, 0 < t -> rn t = 0 \/ (t / 2 <= rn t <= 2 * t).
Proof.
intros H2 t Ht.
assert (Hu : pow2 (- prec) <= / 4). { change (/ 4) with (pow2 (-2)). apply bpow_le. lia. }
assert (Pe : 0 < pow2 emin) by apply bpow_gt_0.
destruct (Rle_or_lt (pow2 emin) t) as [Hb|Hb].
- right. destruct (rn_err_cases t) as [H|H]; apply Rabs_le_inv in H.
  + rewrite (Rabs_pos_eq t) in H by lra.
    assert (pow2 (- prec) * t <= / 4 * t) by (apply Rmult_le_compat_r; lra). lra.
  + lra.
- destruct (Rle_or_lt t (/ 2 * pow2 emin)) as [Hs|Hs].
  + left. apply (RN_small_zero emin prec). rewrite Rabs_pos_eq by lra.
    replace (emin - 1)%Z with (-1 + emin)%Z by ring. rewrite bpow_plus, pow2_m1. lra.
  + assert (R0 : 0 <= rn t). { rewrite <- rn_0. apply rn_le. lra. }
    assert (R1 : rn t <= pow2 emin).
    { assert (H : Rabs (rn t) <= pow2 emin).
      { apply (RN_abs_le_bpow emin prec). rewrite Rabs_pos_eq; lra. }
      apply Rabs_le_inv in H. lra. }
    destruct (Rle_lt_or_eq_dec _ _ R1) as [L|E].
    * left. apply (format_lt_eta emin prec). apply rn_format. rewrite Rabs_pos_eq; lra.
    * right. rewrite E. lra.
Qed.

(* Sterbenz, for the remainder of a division: if y is the rounding of a number within a
   factor 2 of x > 0, then x - y is a number of the format. *)
Lemma rn_sub_exact :
  forall x t, format x -> 0 < x -> x / 2 <= t <= 2 * x ->
  rn (x - rn t) = x - rn t.
Proof.
intros x t Fx Hx Ht.
set (y := rn t).
assert (Fy : format y) by apply rn_format.
assert (Y0 : 0 <= y). { unfold y. rewrite <- rn_0. apply rn_le. lra. }
assert (F2 : format (2 * x)).
{ replace (2 * x) with (x * pow2 1) by (rewrite pow2_1; ring).
  apply mult_bpow_pos_exact_FLT; [exact Fx | lia]. }
assert (Y2 : y <= 2 * x). { unfold y. rewrite <- (rn_generic (2 * x) F2). apply rn_le. lra. }
apply rn_generic.
destruct (Rle_or_lt (Rabs (x - y)) (pow2 (prec + emin))) as [H|H].
- replace (x - y) with (x + - y) by ring.
  apply (FLT_format_plus_small radix2 emin prec); [exact Fx | now apply generic_format_opp |].
  replace (x + - y) with (x - y) by ring. exact H.
- (* then x > 2^(emin + prec), so x/2 is a number of the format, and y >= x/2 *)
  assert (Hxb : pow2 (prec + emin) < x).
  { apply Rlt_le_trans with (1 := H). apply Rabs_le. lra. }
  assert (Fh : format (x / 2)).
  { apply generic_format_FLT_FLX.
    - rewrite Rabs_pos_eq by lra.
      replace (emin + prec - 1)%Z with (-1 + (prec + emin))%Z by ring.
      rewrite bpow_plus, pow2_m1. lra.
    - replace (x / 2) with (x * pow2 (-1)) by (rewrite pow2_m1; field).
      apply (formatx_scale prec). now apply generic_format_FLX_FLT with emin. }
  assert (Yh : x / 2 <= y). { unfold y. rewrite <- (rn_generic (x / 2) Fh). apply rn_le. lra. }
  apply sterbenz; auto with typeclass_instances. lra.
Qed.

End Rounding.

(** * Fast2Sum when the second operand is small *)

(* Fast2Sum is exact when the exponent of b is at most that of a (MR22,
   Fast2Sum_correct_proof_flt). When |b| < 2^(emin + prec), the exponent of b is emin,
   which is at most that of any number of the format. *)
Lemma fast_two_sum_exact_small :
  forall emin prec, (2 <= prec)%Z ->
  forall a b, fmt emin prec a -> fmt emin prec b -> Rabs b < pow2 (emin + prec) ->
  fst (fast_two_sum emin prec tie_even a b) + snd (fast_two_sum emin prec tie_even a b) = a + b.
Proof.
intros emin prec Hp a b Fa Fb Hb.
assert (Hp0 : Prec_gt_0 prec) by (unfold Prec_gt_0; lia).
destruct (Req_dec b 0) as [Zb|Zb].
{ assert (H : Rabs b <= Rabs a) by (rewrite Zb, Rabs_R0; apply Rabs_pos).
  exact (proj2 (fast_two_sum_norm emin prec Hp a b Fa Fb H)). }
unfold fmt in Fa, Fb.
destruct (FLT_format_generic radix2 emin prec a Fa) as [f Ef Hm He].
assert (Hmb : (mag radix2 b <= emin + prec)%Z) by (apply mag_le_bpow; trivial).
assert (E : round radix2 (FLT_exp emin prec) (Znearest tie_even)
              (b - round radix2 (FLT_exp emin prec) (Znearest tie_even)
                     (round radix2 (FLT_exp emin prec) (Znearest tie_even) (a + b) - a))
            = a + b - round radix2 (FLT_exp emin prec) (Znearest tie_even) (a + b)).
{ apply (F2SumFLT.Fast2Sum_correct_proof_flt tie_even) with (fa := f).
  all: try lia; try easy; try assumption.
  split; [exact Ef | split; [lia | unfold cexp, FLT_exp; lia]]. }
unfold fast_two_sum. cbn [fst snd]. rewrite E. ring.
Qed.

Lemma fast_two_sum_ok :
  forall emin prec, (2 <= prec)%Z ->
  forall a b, fmt emin prec a -> fmt emin prec b ->
  Rabs b <= Rabs a \/ Rabs b < pow2 (emin + prec) ->
  normalized_2 emin prec (fst (fast_two_sum emin prec tie_even a b))
                         (snd (fast_two_sum emin prec tie_even a b)) /\
  fst (fast_two_sum emin prec tie_even a b) + snd (fast_two_sum emin prec tie_even a b) = a + b.
Proof.
intros emin prec Hp a b Fa Fb [H|H]. now apply fast_two_sum_norm.
assert (Hp0 : Prec_gt_0 prec) by (unfold Prec_gt_0; lia).
assert (S := fast_two_sum_exact_small emin prec Hp a b Fa Fb H).
split; [|exact S].
unfold normalized_2. split; [|split].
- unfold fast_two_sum, fmt. cbn [fst]. apply generic_format_round; auto with typeclass_instances.
- unfold fast_two_sum, fmt. cbn [snd]. apply generic_format_round; auto with typeclass_instances.
- rewrite S. reflexivity.
Qed.

(** * The kernel over two rounding functions, and its scaling *)

(* th and tl, the two numbers that the final Fast2Sum adds. The quotients (th, tl) are
   rounded by rq, the product and the remainders (ph, pl, dh, dt, d) by rr: scaling x by c
   and a by e scales the quotients by c/e and the remainders by c, so that after scaling
   they live in two formats with different smallest numbers. *)
Definition g_div_2_1 (rq rr : R -> R) (x0 x1 a : R) : R * R :=
  let th := rq (x0 / a) in
  let ph := rr (th * a) in
  let pl := rr (th * a - ph) in
  let dh := rr (x0 - ph) in
  let dt := rr (dh - pl) in
  let d := rr (dt + x1) in
  let tl := rq (d / a) in
  (th, tl).

Lemma div_2_1_g :
  forall emin prec x0 x1 a,
  div_2_1 emin prec tie_even x0 x1 a
  = fast_two_sum emin prec tie_even
      (fst (g_div_2_1 (RN emin prec) (RN emin prec) x0 x1 a))
      (snd (g_div_2_1 (RN emin prec) (RN emin prec) x0 x1 a)).
Proof.
intros. unfold div_2_1, two_prod, g_div_2_1, RN. cbv beta zeta iota. cbn [fst snd].
rewrite !Rplus_0_r, pair_eta. reflexivity.
Qed.

Lemma g_div_2_1_scale :
  forall (rq rr rq' rr' : R -> R) (c e : R), e <> 0 ->
  (forall t, rq' (t * (c / e)) = rq t * (c / e)) ->
  (forall t, rr' (t * c) = rr t * c) ->
  forall x0 x1 a, a <> 0 ->
  g_div_2_1 rq' rr' (x0 * c) (x1 * c) (a * e)
  = (fst (g_div_2_1 rq rr x0 x1 a) * (c / e), snd (g_div_2_1 rq rr x0 x1 a) * (c / e)).
Proof.
intros rq rr rq' rr' c e Ze Hq Hr x0 x1 a Za. unfold g_div_2_1. cbv beta zeta. cbn [fst snd].
replace (x0 * c / (a * e)) with (x0 / a * (c / e)) by (field; tauto).
rewrite Hq. set (th := rq (x0 / a)).
replace (th * (c / e) * (a * e)) with (th * a * c) by (field; tauto).
rewrite Hr. set (ph := rr (th * a)).
replace (th * a * c - ph * c) with ((th * a - ph) * c) by ring.
rewrite Hr. set (pl := rr (th * a - ph)).
replace (x0 * c - ph * c) with ((x0 - ph) * c) by ring.
rewrite Hr. set (dh := rr (x0 - ph)).
replace (dh * c - pl * c) with ((dh - pl) * c) by ring.
rewrite Hr. set (dt := rr (dh - pl)).
replace (dt * c + x1 * c) with ((dt + x1) * c) by ring.
rewrite Hr. set (d := rr (dt + x1)).
replace (d * c / (a * e)) with (d / a * (c / e)) by (field; tauto).
rewrite Hq. reflexivity.
Qed.

Lemma g_div_2_1_zero :
  forall (rq rr : R -> R) a, rq 0 = 0 -> rr 0 = 0 -> g_div_2_1 rq rr 0 0 a = (0, 0).
Proof.
intros rq rr a Hq Hr. unfold g_div_2_1. cbv beta zeta. unfold Rdiv.
repeat first [rewrite Rmult_0_l | rewrite Rminus_0_r | rewrite Rplus_0_r | rewrite Hq | rewrite Hr].
reflexivity.
Qed.

(* From th and tl to the result of the kernel: the final Fast2Sum. *)
Lemma div_2_1_from_g :
  forall emin prec, (2 <= prec)%Z ->
  forall x0 x1 a B th tl,
  g_div_2_1 (RN emin prec) (RN emin prec) x0 x1 a = (th, tl) ->
  Rabs tl <= Rabs th \/ Rabs tl < pow2 (emin + prec) ->
  Rabs (th + tl - (x0 + x1) / a) <= B ->
  let '(z0, z1) := div_2_1 emin prec tie_even x0 x1 a in
  normalized_2 emin prec z0 z1 /\ Rabs ((z0 + z1) - ((x0 + x1) / a)) <= B.
Proof.
intros emin prec Hp x0 x1 a B th tl Eg Hs HB.
assert (Hp0 : Prec_gt_0 prec) by (unfold Prec_gt_0; lia).
assert (F : fmt emin prec th /\ fmt emin prec tl).
{ unfold g_div_2_1 in Eg. cbv beta zeta in Eg. injection Eg as E0 E1.
  rewrite <- E0, <- E1. unfold fmt. split; apply (rn_format emin prec). }
destruct F as [F0 F1].
rewrite div_2_1_g, Eg. cbn [fst snd].
destruct (fast_two_sum_ok emin prec Hp th tl F0 F1 Hs) as [N S].
destruct (fast_two_sum emin prec tie_even th tl) as [z0 z1].
cbn [fst snd] in N, S |- *. split; [exact N | rewrite S; exact HB].
Qed.

Lemma spow_div : forall a b ka kb, spow a ka -> spow b kb -> spow (a / b) (ka - kb).
Proof.
intros a b ka kb Sa Sb.
assert (Hb : pow2 kb <> 0) by (apply Rgt_not_eq, bpow_gt_0).
assert (E : pow2 (ka - kb) = pow2 ka / pow2 kb).
{ unfold Rdiv. rewrite <- bpow_opp, <- bpow_plus. f_equal; ring. }
unfold spow. rewrite E.
destruct Sa as [-> | ->]; destruct Sb as [-> | ->];
  [left | right | right | left]; field; exact Hb.
Qed.

Lemma fmt_scale_spow :
  forall emin prec {Hp : Prec_gt_0 prec} c k t,
  spow c k -> fmt emin prec t -> fmt (emin + k) prec (t * c).
Proof.
intros emin prec Hp c k t Sc Ft.
assert (E : RN (emin + k) prec (t * c) = t * c).
{ rewrite RN_scale_spow by exact Sc. rewrite (rn_generic emin prec t Ft). reflexivity. }
unfold fmt. rewrite <- E. apply (rn_format (emin + k) prec).
Qed.

(** * The scaled problem: 1 <= x0, a < 2, and the two smallest numbers anywhere *)

Section Core.
Variables emq emr prec : Z.
Hypothesis Hp : (4 <= prec)%Z.

Local Instance prec_pos : Prec_gt_0 prec.
Proof. unfold Prec_gt_0. lia. Qed.

Local Notation U := (pow2 (- prec)).
Local Notation eta_q := (pow2 emq).
Local Notation eta_r := (pow2 emr).
Local Notation rq := (RN emq prec).
Local Notation rr := (RN emr prec).
Local Notation formatq := (generic_format radix2 (FLT_exp emq prec)).
Local Notation formatr := (generic_format radix2 (FLT_exp emr prec)).
Local Notation formatx := (generic_format radix2 (FLX_exp prec)).

(* x is normalized in the format of the remainders; a has prec significant bits. *)
Variables x0 x1 a : R.
Hypothesis Nx : normalized_2 emr prec x0 x1.
Hypothesis Fa : formatx a.
Hypothesis Hx0 : 1 <= x0 <= 2 - 2 * U.
Hypothesis Ha : 1 <= a <= 2 - 2 * U.
Hypothesis Hx1 : Rabs x1 <= U.

Let th := rq (x0 / a).
Let ph := rr (th * a).
Let pl := rr (th * a - ph).
Let dh := rr (x0 - ph).
Let dt := rr (dh - pl).
Let d := rr (dt + x1).
Let tl := rq (d / a).

Let core_goal : Prop :=
  (Rabs (snd (g_div_2_1 rq rr x0 x1 a)) <= Rabs (fst (g_div_2_1 rq rr x0 x1 a)) \/
   Rabs (snd (g_div_2_1 rq rr x0 x1 a)) < pow2 (emq + prec)) /\
  Rabs (fst (g_div_2_1 rq rr x0 x1 a) + snd (g_div_2_1 rq rr x0 x1 a) - (x0 + x1) / a)
  <= 3 * (U * U) * ((x0 + x1) / a) + eta_q + 2 * eta_r / a.

(* u, eta and the powers of two that occur *)
Let upos : 0 < U.
Proof. apply bpow_gt_0. Qed.
Let u16 : U <= / 16.
Proof. change (/ 16) with (pow2 (-4)). apply bpow_le. lia. Qed.
Let UUpos : 0 < U * U.
Proof. nra. Qed.
Let UU : U * U <= / 16 * U.
Proof. nra. Qed.
Let Qpos : 0 < eta_q.
Proof. apply bpow_gt_0. Qed.
Let Rpos : 0 < eta_r.
Proof. apply bpow_gt_0. Qed.
Let P1 : pow2 (1 - prec) = 2 * U.
Proof. replace (1 - prec)%Z with (1 + - prec)%Z by ring. now rewrite bpow_plus, pow2_1. Qed.
Let P2 : pow2 (2 - prec) = 4 * U.
Proof. replace (2 - prec)%Z with (2 + - prec)%Z by ring. now rewrite bpow_plus, pow2_2. Qed.
Let Q0 : pow2 (- prec - prec) = U * U.
Proof. replace (- prec - prec)%Z with (- prec + - prec)%Z by ring. apply bpow_plus. Qed.
Let Q1 : pow2 (1 - prec - prec) = 2 * (U * U).
Proof.
rewrite <- Q0. replace (1 - prec - prec)%Z with (1 + (- prec - prec))%Z by ring.
now rewrite (bpow_plus radix2 1 (- prec - prec)), pow2_1.
Qed.
Let Q2 : pow2 (2 - prec - prec) = 4 * (U * U).
Proof.
rewrite <- Q0. replace (2 - prec - prec)%Z with (2 + (- prec - prec))%Z by ring.
now rewrite (bpow_plus radix2 2 (- prec - prec)), pow2_2.
Qed.

(* one rounding *)
Let errq : forall t k B, Rabs t <= pow2 k -> pow2 (k - prec) <= 2 * B -> eta_q <= 2 * B ->
  Rabs (rq t - t) <= B.
Proof. intros t k B. unfold RN. apply (round_error_le emq prec tie_even). Qed.
Let errr : forall t k B, Rabs t <= pow2 k -> pow2 (k - prec) <= 2 * B -> eta_r <= 2 * B ->
  Rabs (rr t - t) <= B.
Proof. intros t k B. unfold RN. apply (round_error_le emr prec tie_even). Qed.

(* the operands *)
Let Fx0 : formatr x0.
Proof. destruct Nx as [H _]. exact H. Qed.
Let Fx1 : formatr x1.
Proof. destruct Nx as [_ [H _]]. exact H. Qed.
Let Hn : x0 = rr (x0 + x1).
Proof. destruct Nx as [_ [_ H]]. exact H. Qed.
Let Fx0x : formatx x0.
Proof. apply generic_format_FLX_FLT with emr. exact Fx0. Qed.
Let Hx1b : - U <= x1 <= U.
Proof. exact (Rabs_le_inv _ _ Hx1). Qed.
Let apos : 0 < a.
Proof. lra. Qed.
Let a_nz : a <> 0.
Proof. apply Rgt_not_eq. lra. Qed.
Let Ua : U * a <= 2 * U.
Proof. nra. Qed.
Let ia_pos : 0 < / a.
Proof. apply Rinv_0_lt_compat. lra. Qed.
Let ia1 : / a <= 1.
Proof. rewrite <- Rinv_1. apply Rinv_le_contravar; lra. Qed.
Let Hqa : / 2 < x0 / a < 2.
Proof.
assert (E : x0 / a * a = x0) by (field; exact a_nz).
split; apply Rmult_lt_reg_r with a; trivial; rewrite E; lra.
Qed.
Let abs_div : forall t, Rabs (t / a) = Rabs t / a.
Proof.
intros t. unfold Rdiv. rewrite Rabs_mult, (Rabs_pos_eq (/ a)) by lra. reflexivity.
Qed.
Let div_le : forall s t, s <= t -> s / a <= t / a.
Proof. intros s t H. unfold Rdiv. apply Rmult_le_compat_r; lra. Qed.
Let div_le_self : forall t, 0 <= t -> t / a <= t.
Proof.
intros t H. unfold Rdiv. rewrite <- (Rmult_1_r t) at 2. apply Rmult_le_compat_l; lra.
Qed.

Let Hx1x : Rabs x1 <= U * (x0 + x1).
Proof.
generalize (normalized_2_tail_rel_value emr prec x0 x1 Nx). unfold u.
rewrite (Rabs_pos_eq (x0 + x1)); [intros H; exact H | lra].
Qed.
Let Hx1x0 : Rabs x1 <= U * x0.
Proof.
generalize (normalized_2_tail_rel emr prec x0 x1 Nx). unfold u.
rewrite (Rabs_pos_eq x0); [intros H; exact H | lra].
Qed.
Let xpos : 1 - U <= x0 + x1.
Proof. lra. Qed.

(* the quotient *)
Let Fth : formatq th.
Proof. unfold th. apply (rn_format emq prec). Qed.
Let Fthx : formatx th.
Proof. apply generic_format_FLX_FLT with emq. exact Fth. Qed.
Let th0 : 0 <= th.
Proof. unfold th. rewrite <- (rn_0 emq prec). apply (rn_le emq prec). lra. Qed.
Let th2 : th <= 2.
Proof.
assert (H : Rabs th <= pow2 1).
{ unfold th. apply (RN_abs_le_bpow emq prec). rewrite pow2_1, Rabs_pos_eq; lra. }
rewrite pow2_1 in H. apply Rabs_le_inv in H. lra.
Qed.
Let r0_bound : forall B, Rabs (th - x0 / a) <= B -> Rabs (x0 - th * a) <= B * a.
Proof.
intros B H. replace (x0 - th * a) with (- ((th - x0 / a) * a)) by (field; exact a_nz).
rewrite Rabs_Ropp, Rabs_mult, (Rabs_pos_eq a) by lra. apply Rmult_le_compat_r; lra.
Qed.
Let half_th : (emq <= -1)%Z -> / 2 <= th.
Proof.
intros He.
assert (F : formatq (/ 2)).
{ rewrite <- pow2_m1. apply generic_format_bpow. unfold FLT_exp. lia. }
unfold th. rewrite <- (rn_generic emq prec (/ 2) F). apply (rn_le emq prec). lra.
Qed.

(* the leading part of the remainder, x0 - ph, is exact (Sterbenz) *)
Let Dh : th <> 0 -> dh = x0 - ph.
Proof.
intros Z0.
destruct (rn_pos_factor2 emq prec (ltac:(lia)) (x0 / a) (ltac:(lra))) as [H|[H1 H2]].
- exfalso. exact (Z0 H).
- change (RN emq prec (x0 / a)) with th in H1, H2.
  unfold dh, ph. apply (rn_sub_exact emr prec); [exact Fx0 | lra | split].
  + replace (x0 / 2) with (x0 / a / 2 * a) by (field; exact a_nz).
    apply Rmult_le_compat_r; lra.
  + replace (2 * x0) with (2 * (x0 / a) * a) by (field; exact a_nz).
    apply Rmult_le_compat_r; lra.
Qed.

(* the error of TwoProd *)
Let Etp : Rabs (ph + pl - th * a) <= / 2 * eta_r.
Proof. exact (two_prod_defect emr prec tie_even th a Fthx Fa). Qed.

(* the error of the kernel, in two parts *)
Let err_split :
  forall B1 B2, Rabs (tl - d / a) <= B1 -> Rabs (d - (x0 + x1 - th * a)) <= B2 ->
  Rabs (th + tl - (x0 + x1) / a) <= B1 + B2 / a.
Proof.
intros B1 B2 H1 H2.
replace (th + tl - (x0 + x1) / a) with ((tl - d / a) + (d - (x0 + x1 - th * a)) / a)
  by (field; exact a_nz).
apply Rle_trans with (1 := Rabs_triang _ _). apply Rplus_le_compat; trivial.
rewrite abs_div. now apply div_le.
Qed.

Lemma core_finish :
  (Rabs tl <= Rabs th \/ Rabs tl < pow2 (emq + prec)) ->
  Rabs (th + tl - (x0 + x1) / a) <= 3 * (U * U) * ((x0 + x1) / a) + eta_q + 2 * eta_r / a ->
  core_goal.
Proof.
intros H1 H2. unfold core_goal.
change (g_div_2_1 rq rr x0 x1 a) with (th, tl). exact (conj H1 H2).
Qed.

(* the right-hand side is a sum of nonnegative terms *)
Let rhs_pos : 0 <= 3 * (U * U) * ((x0 + x1) / a).
Proof. apply Rmult_le_pos. lra. unfold Rdiv. apply Rmult_le_pos; lra. Qed.
Let rhs_r : 0 <= 2 * eta_r / a.
Proof. unfold Rdiv. apply Rmult_le_pos; lra. Qed.

(** ** eta_q >= 2u: the quotient has fewer than prec bits; every error is absolute *)

Lemma regime_q_coarse : (1 - prec <= emq)%Z -> core_goal.
Proof.
intros He.
assert (HQ : 2 * U <= eta_q). { rewrite <- P1. apply bpow_le. lia. }
assert (Eth : Rabs (th - x0 / a) <= / 2 * eta_q).
{ unfold th. apply errq with (k := 1%Z); [rewrite pow2_1, Rabs_pos_eq; lra | rewrite P1; lra | lra]. }
assert (Er0 := r0_bound _ Eth).
destruct (Req_dec th 0) as [Z0|Z0].
{ (* th = 0: the other values are 0 or x0, and x/a is at most eta_q *)
  assert (Eph : ph = 0). { unfold ph. rewrite Z0, Rmult_0_l. apply (rn_0 emr prec). }
  assert (Epl : pl = 0). { unfold pl. rewrite Z0, Eph, Rmult_0_l, Rminus_0_r. apply (rn_0 emr prec). }
  assert (Edh : dh = x0). { unfold dh. rewrite Eph, Rminus_0_r. now apply (rn_generic emr prec). }
  assert (Edt : dt = x0). { unfold dt. rewrite Edh, Epl, Rminus_0_r. now apply (rn_generic emr prec). }
  assert (Ed : d = x0). { unfold d. rewrite Edt. symmetry. exact Hn. }
  assert (Etl : tl = 0). { unfold tl. rewrite Ed. exact Z0. }
  apply core_finish.
  - rewrite Etl, Z0. left. apply Rle_refl.
  - rewrite Etl, Z0. rewrite Z0 in Eth.
    replace (0 - x0 / a) with (- (x0 / a)) in Eth by ring.
    rewrite Rabs_Ropp, Rabs_pos_eq in Eth by lra.
    assert (Hxa : 0 <= (x0 + x1) / a) by (unfold Rdiv; apply Rmult_le_pos; lra).
    replace (0 + 0 - (x0 + x1) / a) with (- ((x0 + x1) / a)) by ring.
    rewrite Rabs_Ropp, Rabs_pos_eq by exact Hxa.
    assert (X1 : x1 / a <= U * (x0 / a)).
    { replace (U * (x0 / a)) with (U * x0 / a) by (field; exact a_nz). apply div_le.
      generalize (Rabs_le_inv _ _ Hx1x0). lra. }
    assert (U * (x0 / a) <= / 16 * (/ 2 * eta_q)) by (apply Rmult_le_compat; lra).
    assert (E : (x0 + x1) / a = x0 / a + x1 / a) by (field; exact a_nz).
    lra. }
(* th <> 0 *)
assert (Dh' := Dh Z0).
assert (Fdh : formatr dh) by (unfold dh; apply (rn_format emr prec)).
assert (Fpl : formatr pl) by (unfold pl; apply (rn_format emr prec)).
destruct (Z_le_gt_dec emr emq) as [Hre|Hre].
- (* eta_r <= eta_q: the remainder is computed with relative errors *)
  assert (HRQ : eta_r <= eta_q) by (apply bpow_le; lia).
  assert (aQ : eta_q <= a * eta_q) by nra.
  assert (ED : dh - pl = (x0 - th * a) - (ph + pl - th * a)) by (rewrite Dh'; ring).
  assert (HD : Rabs (dh - pl) <= a * eta_q).
  { rewrite ED. apply Rle_trans with (/ 2 * eta_q * a + / 2 * eta_r).
    apply Rabs_sub_le; trivial. lra. }
  assert (Edt : Rabs (dt - (dh - pl)) <= U * Rabs (dh - pl)).
  { unfold dt. apply (rn_minus_rel emr prec); trivial. }
  assert (uD : U * Rabs (dh - pl) <= / 16 * (a * eta_q)).
  { apply Rmult_le_compat; [lra | apply Rabs_pos | lra | exact HD]. }
  assert (Hdt : Rabs dt <= 17 / 16 * (a * eta_q)).
  { replace dt with ((dt - (dh - pl)) + (dh - pl)) by ring.
    apply Rle_trans with (1 := Rabs_triang _ _). lra. }
  assert (HS : Rabs (dt + x1) <= 25 / 16 * (a * eta_q)).
  { apply Rle_trans with (1 := Rabs_triang _ _). lra. }
  assert (Ed : Rabs (d - (dt + x1)) <= U * Rabs (dt + x1)).
  { unfold d. apply (rn_plus_rel emr prec); [unfold dt; apply (rn_format emr prec) | exact Fx1]. }
  assert (uS : U * Rabs (dt + x1) <= / 16 * (25 / 16 * (a * eta_q))).
  { apply Rmult_le_compat; [lra | apply Rabs_pos | lra | exact HS]. }
  assert (Hd : Rabs d <= 2 * (a * eta_q)).
  { replace d with ((d - (dt + x1)) + (dt + x1)) by ring.
    apply Rle_trans with (1 := Rabs_triang _ _). lra. }
  assert (Hda : Rabs (d / a) <= pow2 (emq + 1)).
  { rewrite abs_div, bpow_plus, pow2_1.
    replace (eta_q * 2) with (2 * (a * eta_q) / a) by (field; exact a_nz). now apply div_le. }
  assert (Etl : Rabs (tl - d / a) <= / 2 * eta_q).
  { unfold tl. apply errq with (k := (emq + 1)%Z); [exact Hda | | lra].
    replace (emq + 1 - prec)%Z with (emq + (1 - prec))%Z by ring.
    rewrite (bpow_plus radix2 emq (1 - prec)), P1.
    assert (eta_q * (2 * U) <= eta_q * (2 * / 16)) by (apply Rmult_le_compat_l; lra).
    lra. }
  apply core_finish.
  + right. apply Rle_lt_trans with (pow2 (emq + 1)).
    * unfold tl. now apply (RN_abs_le_bpow emq prec).
    * apply bpow_lt. lia.
  + apply Rle_trans with (/ 2 * eta_q + (U * Rabs (dt + x1) + U * Rabs (dh - pl) + / 2 * eta_r) / a).
    * apply err_split; [exact Etl |].
      replace (d - (x0 + x1 - th * a))
        with ((d - (dt + x1)) + (dt - (dh - pl)) - (ph + pl - th * a)) by (rewrite Dh'; ring).
      apply Rabs_sub_le; [| exact Etp].
      apply Rle_trans with (1 := Rabs_triang _ _). lra.
    * assert (Hs : U * Rabs (dt + x1) + U * Rabs (dh - pl) <= / 4 * (a * eta_q)) by lra.
      assert (H4 : (U * Rabs (dt + x1) + U * Rabs (dh - pl)) / a <= / 4 * eta_q).
      { replace (/ 4 * eta_q) with (/ 4 * (a * eta_q) / a) by (field; exact a_nz).
        now apply div_le. }
      lra.
- (* eta_r >= 2 eta_q: the remainder rounds to zero *)
  assert (HRQ : 2 * eta_q <= eta_r).
  { replace (2 * eta_q) with (pow2 (emq + 1)) by (rewrite bpow_plus, pow2_1; ring).
    apply bpow_le. lia. }
  assert (Ep : Rabs (ph - th * a) <= / 2 * eta_r).
  { unfold ph. apply errr with (k := 2%Z); [| rewrite P2; lra | lra].
    rewrite pow2_2, Rabs_pos_eq by nra. nra. }
  assert (Epl : pl = 0).
  { unfold pl. apply (RN_small_zero emr prec). rewrite <- Rabs_Ropp, Ropp_minus_distr.
    replace (emr - 1)%Z with (-1 + emr)%Z by ring. rewrite bpow_plus, pow2_m1. exact Ep. }
  assert (Edh : dh = 0).
  { apply (format_lt_eta emr prec); [exact Fdh |]. rewrite Dh'.
    replace (x0 - ph) with ((x0 - th * a) - (ph - th * a)) by ring.
    apply Rle_lt_trans with (/ 2 * eta_q * a + / 2 * eta_r).
    - apply Rabs_sub_le; trivial.
    - assert (eta_q * a <= eta_q * (2 - 2 * U)) by (apply Rmult_le_compat_l; lra).
      assert (0 < eta_q * U) by (apply Rmult_lt_0_compat; lra).
      lra. }
  assert (Ex1 : x1 = 0).
  { apply (normalized_2_small emr prec x0 x1 Nx). rewrite Rabs_pos_eq by lra.
    apply Rlt_le_trans with 2. lra. change 2 with (pow2 1). apply bpow_le. lia. }
  assert (Edt : dt = 0). { unfold dt. rewrite Edh, Epl, Rminus_0_r. apply (rn_0 emr prec). }
  assert (Ed : d = 0). { unfold d. rewrite Edt, Ex1, Rplus_0_r. apply (rn_0 emr prec). }
  assert (Etl : tl = 0). { unfold tl. rewrite Ed. unfold Rdiv. rewrite Rmult_0_l. apply (rn_0 emq prec). }
  apply core_finish.
  + left. rewrite Etl, Rabs_R0. apply Rabs_pos.
  + rewrite Etl, Ex1, !Rplus_0_r.
    assert (0 <= 3 * (U * U) * (x0 / a)) by (apply Rmult_le_pos; [lra | unfold Rdiv; apply Rmult_le_pos; lra]).
    lra.
Qed.

(** ** eta_q <= u and eta_r >= 4u^2: the remainder is exact *)

Lemma regime_r_coarse : (emq <= - prec)%Z -> (2 - prec - prec <= emr)%Z -> core_goal.
Proof.
intros Hqe Hre.
assert (HQ : eta_q <= U) by (apply bpow_le; lia).
assert (HR : 4 * (U * U) <= eta_r) by (rewrite <- Q2; apply bpow_le; lia).
assert (Th1 : / 2 <= th) by (apply half_th; lia).
assert (Eth : Rabs (th - x0 / a) <= U).
{ unfold th. apply errq with (k := 1%Z); [rewrite pow2_1, Rabs_pos_eq; lra | rewrite P1; lra | lra]. }
assert (Er0 := r0_bound _ Eth).
assert (Dh' : dh = x0 - ph) by (apply Dh; apply Rgt_not_eq; lra).
(* 2^(emr + prec) is at least 4u and at least 16 eta_r *)
assert (X1 : 4 * U <= pow2 (prec + emr)) by (rewrite <- P2; apply bpow_le; lia).
assert (X2 : 16 * eta_r <= pow2 (prec + emr)).
{ rewrite bpow_plus.
  assert (16 <= pow2 prec) by (change 16 with (pow2 4); apply bpow_le; lia).
  nra. }
assert (Edt : dt = dh - pl).
{ unfold dt. apply (rn_generic emr prec). replace (dh - pl) with (dh + - pl) by ring.
  apply (FLT_format_plus_small radix2 emr prec);
    [unfold dh; apply (rn_format emr prec) | apply generic_format_opp; unfold pl; apply (rn_format emr prec) |].
  replace (dh + - pl) with ((x0 - th * a) - (ph + pl - th * a)) by (rewrite Dh'; ring).
  apply Rle_trans with (U * a + / 2 * eta_r). apply Rabs_sub_le; trivial. lra. }
assert (Hr3 : Rabs (x0 + x1 - (ph + pl)) <= U * a + U + / 2 * eta_r).
{ replace (x0 + x1 - (ph + pl)) with ((x0 - th * a) + x1 - (ph + pl - th * a)) by ring.
  apply Rabs_sub_le; [apply Rabs_plus_le; trivial | exact Etp]. }
assert (Edd : d = x0 + x1 - (ph + pl)).
{ unfold d. rewrite Edt, Dh'.
  replace (x0 + x1 - (ph + pl)) with (x0 - ph - pl + x1) by ring.
  apply (rn_generic emr prec). apply (FLT_format_plus_small radix2 emr prec); [| exact Fx1 |].
  - replace (x0 - ph - pl) with dt by (rewrite Edt, Dh'; ring). unfold dt. apply (rn_format emr prec).
  - replace (x0 - ph - pl + x1) with (x0 + x1 - (ph + pl)) by ring. lra. }
assert (Hd : Rabs d <= U * a + U + / 2 * eta_r) by (rewrite Edd; exact Hr3).
assert (Etl : Rabs (tl - d / a) <= U * Rabs (d / a) + / 2 * eta_q) by (unfold tl; apply (rn_err emq prec)).
apply core_finish.
- left. rewrite (Rabs_pos_eq th) by lra.
  destruct (Req_dec d 0) as [Zd|Zd].
  + assert (Etl0 : tl = 0) by (unfold tl; rewrite Zd; unfold Rdiv; rewrite Rmult_0_l; apply (rn_0 emq prec)).
    rewrite Etl0, Rabs_R0. lra.
  + assert (Hd1 : eta_r <= Rabs d).
    { destruct (Rle_or_lt eta_r (Rabs d)) as [H|H]; trivial. exfalso. apply Zd.
      apply (format_lt_eta emr prec); [unfold d; apply (rn_format emr prec) | exact H]. }
    unfold tl, RN. apply (round_abs_le emq prec tie_even); [exact Fth |]. rewrite abs_div.
    apply Rle_trans with (Rabs d). apply div_le_self, Rabs_pos. lra.
- apply Rle_trans with ((U * Rabs (d / a) + / 2 * eta_q) + (/ 2 * eta_r) / a).
  + apply err_split; [exact Etl |].
    replace (d - (x0 + x1 - th * a)) with (- (ph + pl - th * a)) by (rewrite Edd; ring).
    rewrite Rabs_Ropp. exact Etp.
  + rewrite abs_div.
    assert (N : U * Rabs d + / 2 * eta_r <= 3 * (U * U) * (x0 + x1) + 2 * eta_r).
    { assert (U * Rabs d <= U * (U * a + U + / 2 * eta_r)) by (apply Rmult_le_compat_l; lra).
      assert (U * U * a <= U * U * (2 - 2 * U)) by (apply Rmult_le_compat_l; lra).
      assert (U * U * (1 - U) <= U * U * (x0 + x1)) by (apply Rmult_le_compat_l; lra).
      assert (U * eta_r <= / 16 * eta_r) by (apply Rmult_le_compat_r; lra).
      assert (U * (U * U) <= / 16 * (U * U)) by (apply Rmult_le_compat_r; lra).
      lra. }
    replace (U * (Rabs d / a) + / 2 * eta_q + / 2 * eta_r / a)
      with ((U * Rabs d + / 2 * eta_r) / a + / 2 * eta_q) by (field; exact a_nz).
    replace (3 * (U * U) * ((x0 + x1) / a) + eta_q + 2 * eta_r / a)
      with ((3 * (U * U) * (x0 + x1) + 2 * eta_r) / a + eta_q) by (field; exact a_nz).
    apply Rplus_le_compat. now apply div_le. lra.
Qed.

(** ** eta_q <= u and eta_r <= 2u^2: TwoProd and the remainder are exact *)

Lemma regime_fine : (emq <= - prec)%Z -> (emr <= 1 - prec - prec)%Z -> core_goal.
Proof.
intros Hqe Hre.
assert (HQ : eta_q <= U) by (apply bpow_le; lia).
assert (HR : eta_r <= 2 * (U * U)) by (rewrite <- Q1; apply bpow_le; lia).
assert (Th1 : / 2 <= th) by (apply half_th; lia).
assert (Eth : Rabs (th - x0 / a) <= U).
{ unfold th. apply errq with (k := 1%Z); [rewrite pow2_1, Rabs_pos_eq; lra | rewrite P1; lra | lra]. }
assert (Er0 := r0_bound _ Eth).
assert (Dh' : dh = x0 - ph) by (apply Dh; apply Rgt_not_eq; lra).
assert (W : pow2 (0 - prec + 1) = 2 * U) by (rewrite <- P1; f_equal; ring).
(* th, ph are multiples of 2^-prec, a and x0 of 2^(1 - prec) *)
assert (Tt : pow2 (-1) <= Rabs th) by (rewrite pow2_m1, Rabs_pos_eq; lra).
destruct (FLX_multiple prec th (-1) Fthx Tt) as [mt Et].
assert (Ta : pow2 0 <= Rabs a) by (rewrite Rabs_pos_eq by lra; change (pow2 0) with 1; lra).
destruct (FLX_multiple prec a 0 Fa Ta) as [ma Ea].
assert (Tx : pow2 0 <= Rabs x0) by (rewrite Rabs_pos_eq by lra; change (pow2 0) with 1; lra).
destruct (FLX_multiple prec x0 0 Fx0x Tx) as [mx Ex].
assert (Fhalf : formatr (/ 2)).
{ rewrite <- pow2_m1. apply generic_format_bpow. unfold FLT_exp. lia. }
assert (Ph1 : / 2 <= ph).
{ unfold ph. rewrite <- (rn_generic emr prec (/ 2) Fhalf). apply (rn_le emr prec). nra. }
assert (Fphx : formatx ph) by (apply generic_format_FLX_FLT with emr; unfold ph; apply (rn_format emr prec)).
assert (Tp : pow2 (-1) <= Rabs ph) by (rewrite pow2_m1, Rabs_pos_eq; lra).
destruct (FLX_multiple prec ph (-1) Fphx Tp) as [mp Ep].
assert (E1 : 1 = IZR (radix2 ^ (prec - 1)) * pow2 (0 - prec + 1)).
{ rewrite IZR_Zpower by lia. rewrite <- bpow_plus.
  now replace (prec - 1 + (0 - prec + 1))%Z with 0%Z by ring. }
(* the error term of TwoProd is exact *)
assert (Hph : Rabs (ph - th * a) <= 2 * U).
{ unfold ph. apply errr with (k := 2%Z); [| rewrite P2; lra | lra].
  rewrite pow2_2, Rabs_pos_eq by nra. nra. }
assert (Epl : pl = th * a - ph).
{ unfold pl. apply (rn_generic emr prec).
  assert (E : th * a - ph = IZR (mt * ma - mp * radix2 ^ (prec - 1)) * pow2 (1 - prec - prec)).
  { rewrite minus_IZR, Rmult_minus_distr_r.
    rewrite <- (mult_shift mp (prec - 1) (1 - prec - prec)) by lia.
    rewrite Et, Ea, Ep, mult_IZR.
    replace (1 - prec - prec + (prec - 1))%Z with (-1 - prec + 1)%Z by ring.
    replace (1 - prec - prec)%Z with ((-1 - prec + 1) + (0 - prec + 1))%Z by ring.
    rewrite (bpow_plus radix2 (-1 - prec + 1) (0 - prec + 1)). ring. }
  rewrite E. apply (format_multiple emr prec); [lia |].
  rewrite <- E. replace (1 - prec - prec + prec)%Z with (1 - prec)%Z by ring.
  rewrite P1, <- Rabs_Ropp, Ropp_minus_distr. exact Hph. }
(* the remainder x0 - th a is exact *)
assert (Edt : dt = x0 - th * a).
{ unfold dt. rewrite Dh', Epl. replace (x0 - ph - (th * a - ph)) with (x0 - th * a) by ring.
  apply (rn_generic emr prec).
  assert (E : x0 - th * a = IZR (mx * radix2 ^ prec - mt * ma) * pow2 (1 - prec - prec)).
  { rewrite minus_IZR, Rmult_minus_distr_r.
    rewrite <- (mult_shift mx prec (1 - prec - prec)) by lia.
    rewrite Et, Ea, Ex, mult_IZR.
    replace (1 - prec - prec + prec)%Z with (0 - prec + 1)%Z by ring.
    replace (1 - prec - prec)%Z with ((-1 - prec + 1) + (0 - prec + 1))%Z by ring.
    rewrite (bpow_plus radix2 (-1 - prec + 1) (0 - prec + 1)). ring. }
  rewrite E. apply (format_multiple emr prec); [lia |].
  rewrite <- E. replace (1 - prec - prec + prec)%Z with (1 - prec)%Z by ring.
  rewrite P1. lra. }
assert (Ed : d = rr (x0 + x1 - th * a)).
{ unfold d. rewrite Edt. f_equal; ring. }
assert (Etl : Rabs (tl - d / a) <= U * Rabs (d / a) + / 2 * eta_q) by (unfold tl; apply (rn_err emq prec)).
destruct (Req_dec (x0 - th * a) 0) as [R0|R0].
{ (* x0 = th a: d = x1, and tl is x1/a rounded *)
  assert (Edx : d = x1).
  { rewrite Ed. replace (x0 + x1 - th * a) with x1 by lra. now apply (rn_generic emr prec). }
  apply core_finish.
  - left. rewrite (Rabs_pos_eq th) by lra. unfold tl, RN. apply (round_abs_le emq prec tie_even); [exact Fth |].
    rewrite Edx, abs_div. apply Rle_trans with (Rabs x1). apply div_le_self, Rabs_pos. lra.
  - apply Rle_trans with ((U * Rabs (x1 / a) + / 2 * eta_q) + 0 / a).
    + apply err_split.
      * rewrite <- Edx. exact Etl.
      * rewrite Edx. replace (x1 - (x0 + x1 - th * a)) with (- (x0 - th * a)) by ring.
        rewrite Rabs_Ropp, R0, Rabs_R0. lra.
    + rewrite abs_div.
      assert (H1 : U * Rabs x1 <= U * (U * (x0 + x1))) by (apply Rmult_le_compat_l; lra).
      assert (H2 : U * Rabs x1 / a <= U * (U * (x0 + x1)) / a) by now apply div_le.
      assert (0 <= U * (U * (x0 + x1)) / a).
      { unfold Rdiv. apply Rmult_le_pos; [| lra]. apply Rmult_le_pos; [lra |]. nra. }
      replace (U * (Rabs x1 / a)) with (U * Rabs x1 / a) by (unfold Rdiv; ring).
      replace (3 * (U * U) * ((x0 + x1) / a)) with (3 * (U * (U * (x0 + x1)) / a))
        by (unfold Rdiv; ring).
      lra. }
destruct (Rle_or_lt a x0) as [Hax|Hax].
- (* a <= x0: the quotient is in [1, 2) *)
  assert (Ha1 : 1 + 2 * U <= a).
  { destruct (Rle_lt_or_eq_dec 1 a (proj1 Ha)) as [A1|A1].
    - assert (H := mult_gap (radix2 ^ (prec - 1)) ma (0 - prec + 1)).
      rewrite <- E1, <- Ea, W in H. now apply H.
    - exfalso. apply R0.
      assert (Fx0q : formatq x0).
      { apply generic_format_FLT_FLX; [| exact Fx0x]. rewrite Rabs_pos_eq by lra.
        apply Rle_trans with 1; [| lra]. change 1 with (pow2 0). apply bpow_le. lia. }
      assert (Eth1 : th = x0).
      { unfold th. rewrite <- A1. replace (x0 / 1) with x0 by field. now apply (rn_generic emq prec). }
      rewrite Eth1, <- A1. ring. }
  assert (Hxa : a + 2 * U <= x0).
  { destruct (Rle_lt_or_eq_dec a x0 Hax) as [XA|XA].
    - assert (H := mult_gap ma mx (0 - prec + 1)).
      rewrite <- Ea, <- Ex, W in H. now apply H.
    - exfalso. apply R0.
      assert (Eth1 : th = 1).
      { unfold th. rewrite <- XA. replace (a / a) with 1 by (field; exact a_nz).
        apply (rn_generic emq prec). change 1 with (pow2 0). apply generic_format_bpow.
        unfold FLT_exp. lia. }
      rewrite Eth1, <- XA. ring. }
  assert (Hr : Rabs (x0 + x1 - th * a) <= U * a + U).
  { replace (x0 + x1 - th * a) with ((x0 - th * a) + x1) by ring.
    apply Rabs_plus_le; trivial. }
  assert (Edd : Rabs (d - (x0 + x1 - th * a)) <= 2 * (U * U)).
  { rewrite Ed. apply errr with (k := (2 - prec)%Z); [rewrite P2; lra | rewrite Q2; lra | lra]. }
  assert (Hd : Rabs d <= 2 * U * a).
  { replace d with ((d - (x0 + x1 - th * a)) + (x0 + x1 - th * a)) by ring.
    apply Rle_trans with (1 := Rabs_triang _ _).
    assert (U * (1 + 2 * U) <= U * a) by (apply Rmult_le_compat_l; lra).
    lra. }
  assert (Hda : Rabs (d / a) <= pow2 (1 - prec)).
  { rewrite abs_div, P1. replace (2 * U) with (2 * U * a / a) by (field; exact a_nz).
    now apply div_le. }
  assert (Etl' : Rabs (tl - d / a) <= U * U + / 2 * eta_q).
  { unfold tl. apply errq with (k := (1 - prec)%Z); [exact Hda | rewrite Q1; lra | lra]. }
  apply core_finish.
  + left. rewrite (Rabs_pos_eq th) by lra. unfold tl, RN. apply (round_abs_le emq prec tie_even); [exact Fth |].
    rewrite P1 in Hda. lra.
  + apply Rle_trans with ((U * U + / 2 * eta_q) + 2 * (U * U) / a).
    * now apply err_split.
    * assert (Ka : a + 2 <= 3 * (x0 + x1)) by lra.
      assert (K : U * U * (a + 2) <= U * U * (3 * (x0 + x1))) by (apply Rmult_le_compat_l; lra).
      assert (K2 : U * U * (a + 2) / a <= U * U * (3 * (x0 + x1)) / a) by now apply div_le.
      replace (U * U + / 2 * eta_q + 2 * (U * U) / a)
        with (U * U * (a + 2) / a + / 2 * eta_q) by (field; exact a_nz).
      replace (3 * (U * U) * ((x0 + x1) / a)) with (U * U * (3 * (x0 + x1)) / a)
        by (field; exact a_nz).
      lra.
- (* x0 < a: the quotient is in [1/2, 1) *)
  assert (Eth2 : Rabs (th - x0 / a) <= / 2 * U).
  { unfold th. apply errq with (k := 0%Z).
    - rewrite Rabs_pos_eq by lra. change (pow2 0) with 1.
      apply Rmult_le_reg_r with a; trivial.
      replace (x0 / a * a) with x0 by (field; exact a_nz). lra.
    - replace (0 - prec)%Z with (- prec)%Z by ring. lra.
    - lra. }
  assert (Er2 := r0_bound _ Eth2).
  assert (Hr : Rabs (x0 + x1 - th * a) <= pow2 (1 - prec)).
  { replace (x0 + x1 - th * a) with ((x0 - th * a) + x1) by ring.
    apply Rle_trans with (/ 2 * U * a + U). apply Rabs_plus_le; trivial.
    rewrite P1. lra. }
  assert (Edd : Rabs (d - (x0 + x1 - th * a)) <= U * U).
  { rewrite Ed. apply errr with (k := (1 - prec)%Z); [exact Hr | rewrite Q1; lra | lra]. }
  assert (Hd : Rabs d <= 2 * U * a).
  { replace d with ((d - (x0 + x1 - th * a)) + (x0 + x1 - th * a)) by ring.
    apply Rle_trans with (1 := Rabs_triang _ _).
    assert (Rabs (x0 + x1 - th * a) <= / 2 * U * a + U).
    { replace (x0 + x1 - th * a) with ((x0 - th * a) + x1) by ring.
      apply Rabs_plus_le; trivial. }
    assert (U * 1 <= U * a) by (apply Rmult_le_compat_l; lra).
    lra. }
  assert (Hda : Rabs (d / a) <= pow2 (1 - prec)).
  { rewrite abs_div, P1. replace (2 * U) with (2 * U * a / a) by (field; exact a_nz).
    now apply div_le. }
  assert (Etl' : Rabs (tl - d / a) <= U * U + / 2 * eta_q).
  { unfold tl. apply errq with (k := (1 - prec)%Z); [exact Hda | rewrite Q1; lra | lra]. }
  (* x is at least 1 - u/2 *)
  assert (Hx : 1 - / 2 * U <= x0 + x1).
  { destruct (Rle_lt_or_eq_dec 1 x0 (proj1 Hx0)) as [X1|X1].
    - assert (H := mult_gap (radix2 ^ (prec - 1)) mx (0 - prec + 1)).
      rewrite <- E1, <- Ex, W in H.
      assert (1 + 2 * U <= x0) by now apply H.
      lra.
    - destruct (Rle_or_lt x1 0) as [N|P]; [| lra].
      assert (H := normalized_2_tail_pow2_pos emr prec x0 x1 Nx 0
                     (ltac:(rewrite <- X1; reflexivity)) N).
      rewrite <- X1 in H. change 1 with (pow2 0) in H. rewrite ulp_bpow in H.
      replace (FLT_exp emr prec (0 + 1)) with (1 - prec)%Z in H by (unfold FLT_exp; lia).
      rewrite P1 in H. generalize (Rabs_le_inv _ _ H). lra. }
  apply core_finish.
  + left. rewrite (Rabs_pos_eq th) by lra. unfold tl, RN. apply (round_abs_le emq prec tie_even); [exact Fth |].
    rewrite P1 in Hda. lra.
  + apply Rle_trans with ((U * U + / 2 * eta_q) + U * U / a).
    * now apply err_split.
    * assert (Ka : a + 1 <= 3 * (x0 + x1)) by lra.
      assert (K : U * U * (a + 1) <= U * U * (3 * (x0 + x1))) by (apply Rmult_le_compat_l; lra).
      assert (K2 : U * U * (a + 1) / a <= U * U * (3 * (x0 + x1)) / a) by now apply div_le.
      replace (U * U + / 2 * eta_q + U * U / a)
        with (U * U * (a + 1) / a + / 2 * eta_q) by (field; exact a_nz).
      replace (3 * (U * U) * ((x0 + x1) / a)) with (U * U * (3 * (x0 + x1)) / a)
        by (field; exact a_nz).
      lra.
Qed.

Theorem div_core : core_goal.
Proof.
destruct (Z_le_gt_dec (1 - prec) emq) as [H1|H1]. now apply regime_q_coarse.
destruct (Z_le_gt_dec (2 - prec - prec) emr) as [H2|H2].
- apply regime_r_coarse; lia.
- apply regime_fine; lia.
Qed.

End Core.

(** * The generated statement (proofs/gen/Statements.v) *)

Theorem div_2_1_correct : div_2_1_spec.
Proof.
intros emin prec Hp x0 x1 a Nx Fa Za.
assert (Hp0 : Prec_gt_0 prec) by (apply prec_gt_0_of_le with 4%Z; lia).
assert (Hp2 : (2 <= prec)%Z) by lia.
assert (Nx' := Nx). destruct Nx' as [F0 [F1 Hx]].
unfold fmt in F0, F1, Fa.
assert (Hu2 : u prec ^ 2 = pow2 (- prec) * pow2 (- prec)) by (unfold u; ring).
assert (Ha0 : 0 < Rabs a) by now apply Rabs_pos_lt.
assert (Hpos : 0 <= 3 * u prec ^ 2 * Rabs ((x0 + x1) / a) + 1 * eta emin + 2 * eta emin / Rabs a).
{ assert (0 < eta emin) by (unfold eta; apply bpow_gt_0).
  assert (0 <= u prec ^ 2) by apply pow2_ge_0.
  assert (0 <= u prec ^ 2 * Rabs ((x0 + x1) / a)) by (apply Rmult_le_pos; [lra | apply Rabs_pos]).
  assert (0 <= eta emin / Rabs a) by (unfold Rdiv; apply Rmult_le_pos; [lra | apply Rlt_le, Rinv_0_lt_compat, Ha0]).
  lra. }
(* x0 = 0: every value of the kernel is zero *)
destruct (Req_dec x0 0) as [Zx|Zx].
{ assert (Zx1 : x1 = 0).
  { rewrite Zx, Rplus_0_l in Hx. unfold RN in Hx.
    rewrite round_generic in Hx; auto with typeclass_instances. }
  apply (div_2_1_from_g emin prec Hp2 x0 x1 a _ 0 0).
  - rewrite Zx, Zx1. apply g_div_2_1_zero; apply (rn_0 emin prec).
  - left. rewrite Rabs_R0. lra.
  - rewrite Zx, Zx1 in Hpos |- *. replace (0 + 0 - (0 + 0) / a) with 0 by (field; exact Za).
    rewrite Rabs_R0. exact Hpos. }
(* scale x0 and a into [1, 2) *)
assert (FX0 : generic_format radix2 (FLX_exp prec) x0) by now apply generic_format_FLX_FLT with emin.
assert (FA : generic_format radix2 (FLX_exp prec) a) by now apply generic_format_FLX_FLT with emin.
destruct (scale_to_12 prec x0 FX0 Zx) as [c [Sc Hc]].
destruct (scale_to_12 prec a FA Za) as [e [Se He]].
set (kc := (1 - mag radix2 x0)%Z) in *. set (ke := (1 - mag radix2 a)%Z) in *.
assert (Ze : e <> 0). { intros Z. rewrite Z, Rmult_0_r in He. lra. }
assert (Sq : spow (c / e) (kc - ke)) by now apply spow_div.
assert (Hs0 : Rabs (c / e) = pow2 (kc - ke)) by now apply spow_abs.
assert (Hee : Rabs e = pow2 ke) by now apply spow_abs.
(* the tail, scaled, is at most u *)
assert (Tx : Rabs (x1 * c) <= pow2 (- prec)).
{ rewrite Rabs_mult, (spow_abs c kc Sc).
  assert (Hn : x0 = round radix2 (FLX_exp prec) (Znearest tie_even) (x0 + x1)).
  { rewrite Hx at 1. unfold RN. apply round_plus_FLT_FLX; auto with typeclass_instances. }
  generalize (normalized_tail_FLX prec tie_even x0 x1 Hn Zx). intros H.
  apply Rle_trans with (/ 2 * pow2 (mag radix2 x0 - prec) * pow2 kc).
  - apply Rmult_le_compat_r. apply bpow_ge_0. exact H.
  - rewrite Rmult_assoc, <- bpow_plus. unfold kc.
    replace (mag radix2 x0 - prec + (1 - mag radix2 x0))%Z with (1 + - prec)%Z by ring.
    rewrite bpow_plus, pow2_1. lra. }
(* the scaled operands *)
assert (Nxc : normalized_2 (emin + kc) prec (x0 * c) (x1 * c)).
{ unfold normalized_2. split; [| split].
  - apply (fmt_scale_spow emin prec); trivial.
  - apply (fmt_scale_spow emin prec); trivial.
  - rewrite <- Rmult_plus_distr_r, RN_scale_spow by exact Sc. rewrite <- Hx. reflexivity. }
assert (FAe : generic_format radix2 (FLX_exp prec) (a * e)).
{ destruct Se as [-> | ->]. now apply (formatx_scale prec).
  replace (a * - pow2 ke) with (- (a * pow2 ke)) by ring.
  apply generic_format_opp. now apply (formatx_scale prec). }
generalize (div_core (emin + kc - ke) (emin + kc) prec Hp (x0 * c) (x1 * c) (a * e) Nxc FAe Hc He Tx).
assert (Hq' : forall t, RN (emin + kc - ke) prec (t * (c / e)) = RN emin prec t * (c / e)).
{ intros t. replace (emin + kc - ke)%Z with (emin + (kc - ke))%Z by ring.
  now apply RN_scale_spow. }
assert (Hr' : forall t, RN (emin + kc) prec (t * c) = RN emin prec t * c).
{ intros t. now apply RN_scale_spow. }
rewrite (g_div_2_1_scale _ _ _ _ c e Ze Hq' Hr' x0 x1 a Za).
cbn [fst snd].
set (g := g_div_2_1 (RN emin prec) (RN emin prec) x0 x1 a).
intros [Hs HB].
apply (div_2_1_from_g emin prec Hp2 x0 x1 a _ (fst g) (snd g)).
- apply surjective_pairing.
- (* the magnitude of tl, scaled back *)
  rewrite !(Rabs_mult _ (c / e)), Hs0 in Hs.
  destruct Hs as [H|H]; [left | right].
  + apply Rmult_le_reg_r with (pow2 (kc - ke)). apply bpow_gt_0. exact H.
  + apply Rmult_lt_reg_r with (pow2 (kc - ke)). apply bpow_gt_0.
    rewrite <- bpow_plus. replace (emin + prec + (kc - ke))%Z with (emin + kc - ke + prec)%Z by ring.
    exact H.
- (* the bound, scaled back: multiply by |c/e| = 2^(kc - ke) *)
  assert (Ex : (x0 * c + x1 * c) / (a * e) = (x0 + x1) / a * (c / e)) by (field; tauto).
  rewrite Ex in HB.
  apply Rmult_le_reg_r with (Rabs (c / e)). rewrite Hs0. apply bpow_gt_0.
  rewrite <- Rabs_mult.
  replace ((fst g + snd g - (x0 + x1) / a) * (c / e))
    with (fst g * (c / e) + snd g * (c / e) - (x0 + x1) / a * (c / e)) by ring.
  apply Rle_trans with (1 := HB).
  rewrite Hs0, Hu2.
  assert (E1 : (x0 + x1) / a * (c / e) <= Rabs ((x0 + x1) / a) * pow2 (kc - ke)).
  { rewrite <- Hs0, <- Rabs_mult. apply Rle_abs. }
  assert (E1' : 3 * (pow2 (- prec) * pow2 (- prec)) * ((x0 + x1) / a * (c / e))
                <= 3 * (pow2 (- prec) * pow2 (- prec)) * (Rabs ((x0 + x1) / a) * pow2 (kc - ke))).
  { apply Rmult_le_compat_l; [| exact E1].
    generalize (bpow_gt_0 radix2 (- prec)). nra. }
  assert (E2 : pow2 (emin + kc - ke) = eta emin * pow2 (kc - ke)).
  { unfold eta. rewrite <- bpow_plus. f_equal; ring. }
  assert (Hae : a * e = Rabs a * pow2 ke).
  { rewrite <- Hee, <- Rabs_mult, Rabs_pos_eq; lra. }
  assert (Na : Rabs a <> 0) by (apply Rgt_not_eq; exact Ha0).
  assert (Nk : pow2 ke <> 0) by (apply Rgt_not_eq, bpow_gt_0).
  assert (E3 : 2 * pow2 (emin + kc) / (a * e) = 2 * eta emin / Rabs a * pow2 (kc - ke)).
  { rewrite Hae. unfold eta.
    replace (pow2 (emin + kc)) with (pow2 emin * pow2 (kc - ke) * pow2 ke)
      by (rewrite <- !bpow_plus; f_equal; ring).
    field. tauto. }
  rewrite E2, E3. lra.
Qed.
