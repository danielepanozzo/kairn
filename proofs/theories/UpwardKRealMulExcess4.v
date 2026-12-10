(* Round-up expansions in the real model: the width bound of the guarded product of FOUR limbs
   (docs/developer/design/upward-k.md, "The product"). The blocks: UpwardKRealMulExcess.v; the
   same at three limbs: UpwardKRealMulExcess3.v.

   The network of mul_k at k = 4 (mul4_net, by computation): p = RU(a0 b0), e00 = RU(a0 b0 - p);
   the level 1 as at three limbs, t1 and the carries c1, c4; the level 2:
   (pa0', d1) = two_sum_nonpos(RU(a0 b2), RU(a2 b0)), (pa, d2) = two_sum(pa0', RU(a1 b1)), the
   errors of the level 1 and the carries gathered by two_sum_nonpos, ea and d3a, d3b, d3c, then
   (t2, d4) = two_sum(pa, ea); the level 3, t3 = the chain over the products of the levels 6 down
   to 3 plus the errors e02, e11, e20 and the carries d1, d2, d3a, d3b, d3c, d4, rounded upward
   from the left; then renorm_mul [p; t1; t2; t3] 4.

   mul4_core: when the products by a head are <= 0, the |a_i| and |b_j| decrease by rho at least,
   and either the products of two tails are all <= 0 (REGIME I) or |a0 b1| + |a1 b0| >= 64 eta
   (REGIME II, any signs), and eta <= rho^5 |a0 b0|, with prec >= 7, the result is CANONICAL (the
   guard returns it unchanged) and exceeds the exact product by at most 640 rho^4 |a0 b0|.
   Its proof, as at three limbs, with X = |a0 b1| + |a1 b0|: |pa| <= 52/25 rho X + 26/25 eta,
   |t2| <= 21/4 rho X + 26/25 rho |e00| + 27/25 eta,
   |t3| <= 33/25 (201/10 rho^2 X + 51/25 rho^2 |e00| + 58/5 eta). renorm4's hypotheses:
   in regime I, t2 <= 0 and t3 <= 0 (all their terms are <= 0), and |t2| + |t3| <=
   6 rho X + 2 rho |e00| with no eta term (each rounding of a sum of numbers <= 0 of the format is
   within rho of its result), so that ulp(RU(t2 + t3)) <= ulp(t1) (either |RU(t2 + t3)| <= |t1|,
   or both are below 2^(emin + prec)); in regime II, 2 |RU(t2 + t3)| <= |t1|.

   The lanes (mul4_width_first, mul4_width_mirror, mul4_width_oppl, mul4_lane) and the interval's
   width (mul4_width, mul4_width_zero), as at three limbs: with u = 2^-prec and prec >= 7,
     0 <= lsum (gmul n P Q) - lsum P * lsum Q <= 10752 u^4 |lsum P * lsum Q|
   when the value is at least 2^(emin + 5 prec) in every lane, and also 1024 in the first lane
   (needed only where both second limbs are nonzero, to reach regime II). Below 1 the first lane's
   bound fails in binary64 as at three limbs (P = Q = [0.875; -2^-1074; 0; 0]); between 1 and 1024
   it is not proved. *)
From Stdlib Require Import Reals ZArith Lia Lra List Bool.
From Flocq Require Import Core.
From Kairn Require Import Format.
From Kairn Require Upward2RealSum.
From Kairn Require Import UpwardKReal UpwardKRealInvariant UpwardKRealMul UpwardKRealGuard.
From Kairn Require Import UpwardKRealSumExcess UpwardKRealMulExcess UpwardKRealMulExcess3.
Import ListNotations.
Open Scope R_scope.

Section MulExcess4.
Variable emin prec : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.

Notation fexp := (FLT_exp emin prec).
Notation format := (generic_format radix2 fexp).
Notation RU := (round radix2 fexp Zceil).
Notation two_sum := (Upward2RealSum.two_sum emin prec).
Notation two_sum_nonpos := (Upward2RealSum.two_sum_nonpos emin prec).
Notation renorm_mul := (UpwardKReal.renorm_mul emin prec).
Notation rusum_from := (UpwardKReal.rusum_from emin prec).
Notation canonical_k := (UpwardKReal.canonical_k emin prec).
Notation mul_k := (UpwardKReal.mul_k emin prec).
Notation gmul := (UpwardKReal.gmul emin prec).
Notation rchain := (UpwardKRealMulExcess.rchain emin prec).
Notation rho := (bpow radix2 (1 - prec)).
Notation u := (bpow radix2 (- prec)).
Notation eta := (bpow radix2 emin).

Lemma mul4_net : forall a0 a1 a2 a3 b0 b1 b2 b3,
  mul_k [a0; a1; a2; a3] [b0; b1; b2; b3] =
  let '(pa0, c1) := two_sum_nonpos (RU (a0 * b1)) (RU (a1 * b0)) in
  let '(t1, c4) := two_sum_nonpos pa0 (RU (a0 * b0 - RU (a0 * b0))) in
  let '(pa0', d1) := two_sum_nonpos (RU (a0 * b2)) (RU (a2 * b0)) in
  let '(pa, d2) := two_sum pa0' (RU (a1 * b1)) in
  let '(x1, d3a) := two_sum_nonpos (RU (a0 * b1 - RU (a0 * b1))) (RU (a1 * b0 - RU (a1 * b0))) in
  let '(x2, d3b) := two_sum_nonpos x1 c1 in
  let '(ea, d3c) := two_sum_nonpos x2 c4 in
  let '(t2, d4) := two_sum pa ea in
  renorm_mul
    [RU (a0 * b0); t1; t2;
     rusum_from
       (rchain (RU (a3 * b3))
          [a3 * b2; a2 * b3; a3 * b1; a2 * b2; a1 * b3; a3 * b0; a2 * b1; a1 * b2; a0 * b3])
       [RU (a0 * b2 - RU (a0 * b2)); RU (a1 * b1 - RU (a1 * b1)); RU (a2 * b0 - RU (a2 * b0));
        d1; d2; d3a; d3b; d3c; d4]] 4.
Proof. intros. reflexivity. Qed.

Notation prod_pair := (UpwardKRealMulExcess.prod_pair emin prec).
Notation prod_np := (UpwardKRealMulExcess.prod_np emin prec).
Notation ts_spec := (UpwardKRealMulExcess.ts_spec emin prec).
Notation tsn_spec := (UpwardKRealMulExcess.tsn_spec emin prec).
Notation rchain_err := (UpwardKRealMulExcess.rchain_err emin prec).
Notation rchain_np := (UpwardKRealMulExcess.rchain_np emin prec).
Notation rchain_fmt := (UpwardKRealMulExcess.rchain_fmt emin prec).
Notation rsum_err := (UpwardKRealMulExcess.rsum_err emin prec).
Notation rsum_np := (UpwardKRealMulExcess.rsum_np emin prec).
Notation renorm4 := (UpwardKRealMulExcess.renorm4 emin prec).
Notation RU_gen := (UpwardKRealMulExcess.RU_gen emin prec).
Notation RU_gen_abs := (UpwardKRealMulExcess.RU_gen_abs emin prec).
Notation RU_m_abs := (UpwardKRealMulExcess.RU_m_abs emin prec).
Notation RU_np_abs := (UpwardKRealMulExcess.RU_np_abs emin prec).
Notation RU_lo := (UpwardKRealMulExcess.RU_lo emin prec).
Notation RU_rel_lo := (UpwardKRealMulExcess.RU_rel_lo emin prec).
Notation mult_emin := (UpwardKRealPasses.mult_emin emin prec).
Notation RUf := (UpwardKRealPasses.RUf emin prec).
Notation RUnp := (UpwardKRealPasses.RUnp emin prec).
Notation qe := (UpwardKRealPasses.qe emin prec).

(* The threshold eta <= rho^5 |a0 b0| puts the head's product far above the subnormals. *)
Lemma thr4 : forall M, (7 <= prec)%Z -> eta <= rho ^ 5 * M ->
  bpow radix2 (emin + prec + 2) <= / 2 * M.
Proof.
intros M P7 T.
assert (K1 : rho ^ 5 * bpow radix2 (prec + 2) <= / 2).
{ rewrite UpwardKRealMulExcess.rho_pow_bpow, <- bpow_plus.
  apply Rle_trans with (bpow radix2 (-1)); [apply bpow_le; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia|].
  right; reflexivity. }
assert (K2 : bpow radix2 (emin + prec + 2) = eta * bpow radix2 (prec + 2))
  by (rewrite <- bpow_plus; f_equal; ring).
assert (B0 : 0 < bpow radix2 (prec + 2)) by apply bpow_gt_0.
assert (E0 : 0 < eta) by apply bpow_gt_0.
assert (M0 : 0 <= M).
{ destruct (Rle_or_lt 0 M) as [H|H]; [exact H|].
  assert (0 < rho ^ 5) by (apply pow_lt, bpow_gt_0). nra. }
rewrite K2.
apply Rle_trans with (rho ^ 5 * M * bpow radix2 (prec + 2)); [apply Rmult_le_compat_r; lra|].
replace (rho ^ 5 * M * bpow radix2 (prec + 2)) with (rho ^ 5 * bpow radix2 (prec + 2) * M) by ring.
apply Rmult_le_compat_r; lra.
Qed.

(* The core: the network of four limbs on numbers whose products by a head are <= 0. *)
Theorem mul4_core : forall a0 a1 a2 a3 b0 b1 b2 b3,
  format a0 -> format a1 -> format a2 -> format a3 ->
  format b0 -> format b1 -> format b2 -> format b3 ->
  Rabs a1 <= rho * Rabs a0 -> Rabs a2 <= rho * Rabs a1 -> Rabs a3 <= rho * Rabs a2 ->
  Rabs b1 <= rho * Rabs b0 -> Rabs b2 <= rho * Rabs b1 -> Rabs b3 <= rho * Rabs b2 ->
  a0 * b1 <= 0 -> a1 * b0 <= 0 -> a0 * b2 <= 0 -> a2 * b0 <= 0 -> a0 * b3 <= 0 -> a3 * b0 <= 0 ->
  ((a1 * b1 <= 0 /\ a1 * b2 <= 0 /\ a2 * b1 <= 0 /\ a1 * b3 <= 0 /\ a3 * b1 <= 0 /\
    a2 * b2 <= 0 /\ a2 * b3 <= 0 /\ a3 * b2 <= 0 /\ a3 * b3 <= 0) \/
   64 * eta <= Rabs (a0 * b1) + Rabs (a1 * b0)) ->
  eta <= rho ^ 5 * Rabs (a0 * b0) -> (7 <= prec)%Z ->
  canonical_k (mul_k [a0; a1; a2; a3] [b0; b1; b2; b3]) /\
  0 <= lsum (mul_k [a0; a1; a2; a3] [b0; b1; b2; b3]) -
       lsum [a0; a1; a2; a3] * lsum [b0; b1; b2; b3] <=
    640 * rho ^ 4 * Rabs (a0 * b0).
Proof.
intros a0 a1 a2 a3 b0 b1 b2 b3 Fa0 Fa1 Fa2 Fa3 Fb0 Fb1 Fb2 Fb3 Ga1 Ga2 Ga3 Gb1 Gb2 Gb3
  S01 S10 S02 S20 S03 S30 Reg Teta P7.
assert (R0 : 0 < rho) by apply bpow_gt_0.
assert (E0 : 0 < eta) by apply bpow_gt_0.
assert (Hr := UpwardKRealMulExcess.rho_le64 prec P7).
assert (Hb := thr4 (Rabs (a0 * b0)) P7 Teta).
assert (Hv : lsum [a0; a1; a2; a3] * lsum [b0; b1; b2; b3] =
  a0 * b0 + a0 * b1 + a1 * b0 + a0 * b2 + a2 * b0 + a1 * b1 + a3 * b3 +
  (a3 * b2 + (a2 * b3 + (a3 * b1 + (a2 * b2 + (a1 * b3 + (a3 * b0 + (a2 * b1 +
   (a1 * b2 + (a0 * b3 + 0)))))))))) by (cbn [lsum]; ring).
rewrite Hv, mul4_net. clear Hv.
(* the magnitudes of the products *)
assert (P01 : Rabs (a0 * b1) <= rho * Rabs (a0 * b0)) by (apply pmr; exact Gb1).
assert (P10 : Rabs (a1 * b0) <= rho * Rabs (a0 * b0)) by (apply pml; exact Ga1).
assert (P02 : Rabs (a0 * b2) <= rho * Rabs (a0 * b1)) by (apply pmr; exact Gb2).
assert (P20 : Rabs (a2 * b0) <= rho * Rabs (a1 * b0)) by (apply pml; exact Ga2).
assert (P11 : Rabs (a1 * b1) <= rho * Rabs (a0 * b1)) by (apply pml; exact Ga1).
assert (P03 : Rabs (a0 * b3) <= rho * Rabs (a0 * b2)) by (apply pmr; exact Gb3).
assert (P30 : Rabs (a3 * b0) <= rho * Rabs (a2 * b0)) by (apply pml; exact Ga3).
assert (P12 : Rabs (a1 * b2) <= rho * Rabs (a1 * b1)) by (apply pmr; exact Gb2).
assert (P21 : Rabs (a2 * b1) <= rho * Rabs (a1 * b1)) by (apply pml; exact Ga2).
assert (P13 : Rabs (a1 * b3) <= rho * Rabs (a1 * b2)) by (apply pmr; exact Gb3).
assert (P31 : Rabs (a3 * b1) <= rho * Rabs (a2 * b1)) by (apply pml; exact Ga3).
assert (P22 : Rabs (a2 * b2) <= rho * Rabs (a2 * b1)) by (apply pmr; exact Gb2).
assert (P23 : Rabs (a2 * b3) <= rho * Rabs (a2 * b2)) by (apply pmr; exact Gb3).
assert (P32 : Rabs (a3 * b2) <= rho * Rabs (a2 * b2)) by (apply pml; exact Ga3).
assert (P33 : Rabs (a3 * b3) <= rho * Rabs (a3 * b2)) by (apply pmr; exact Gb3).
assert (Z00 := Rabs_pos (a0 * b0)). assert (Z01 := Rabs_pos (a0 * b1)).
assert (Z10 := Rabs_pos (a1 * b0)). assert (Z02 := Rabs_pos (a0 * b2)).
assert (Z20 := Rabs_pos (a2 * b0)). assert (Z11 := Rabs_pos (a1 * b1)).
assert (Z03 := Rabs_pos (a0 * b3)). assert (Z30 := Rabs_pos (a3 * b0)).
assert (Z12 := Rabs_pos (a1 * b2)). assert (Z21 := Rabs_pos (a2 * b1)).
assert (Z13 := Rabs_pos (a1 * b3)). assert (Z31 := Rabs_pos (a3 * b1)).
assert (Z22 := Rabs_pos (a2 * b2)). assert (Z23 := Rabs_pos (a2 * b3)).
assert (Z32 := Rabs_pos (a3 * b2)). assert (Z33 := Rabs_pos (a3 * b3)).
(* the products and their errors *)
destruct (prod_pair a0 b0 Fa0 Fb0) as [Fp [Fe00 [Ne00 [Ae00 Dp]]]].
destruct (prod_pair a0 b1 Fa0 Fb1) as [Fm01 [Fe01 [Ne01 [Ae01 D01]]]].
destruct (prod_pair a1 b0 Fa1 Fb0) as [Fm10 [Fe10 [Ne10 [Ae10 D10]]]].
destruct (prod_pair a0 b2 Fa0 Fb2) as [Fm02 [Fe02 [Ne02 [Ae02 D02]]]].
destruct (prod_pair a2 b0 Fa2 Fb0) as [Fm20 [Fe20 [Ne20 [Ae20 D20]]]].
destruct (prod_pair a1 b1 Fa1 Fb1) as [Fm11 [Fe11 [Ne11 [Ae11 D11]]]].
destruct (prod_np (a0 * b1) S01) as [Nm01 Am01].
destruct (prod_np (a1 * b0) S10) as [Nm10 Am10].
destruct (prod_np (a0 * b2) S02) as [Nm02 Am02].
destruct (prod_np (a2 * b0) S20) as [Nm20 Am20].
assert (Lm01 := RU_lo (a0 * b1) S01).
assert (Lm10 := RU_lo (a1 * b0) S10).
assert (Am11 := RU_gen_abs (a1 * b1)).
assert (RI11 : a1 * b1 <= 0 -> RU (a1 * b1) <= 0 /\ Rabs (RU (a1 * b1)) <= Rabs (a1 * b1))
  by (intros H; exact (prod_np _ H)).
assert (Gp := RU_gen (a0 * b0)).
assert (Ap := RU_gen_abs (a0 * b0)).
assert (Lp : Rabs (a0 * b0) - Rabs (RU (a0 * b0)) <= RU (a0 * b0) - a0 * b0).
{ apply Rle_trans with (Rabs (a0 * b0 - RU (a0 * b0))); [apply Rabs_triang_inv|].
  rewrite Rabs_left1 by lra. lra. }
assert (Fc0 : format (RU (a3 * b3))) by apply RUf.
assert (Gc0 := RU_gen (a3 * b3)).
assert (Ac0 := RU_gen_abs (a3 * b3)).
assert (RI33 : a3 * b3 <= 0 -> RU (a3 * b3) <= 0 /\ Rabs (RU (a3 * b3)) <= Rabs (a3 * b3))
  by (intros H; exact (prod_np _ H)).
set (p := RU (a0 * b0)) in *.
set (e00 := RU (a0 * b0 - p)) in *.
set (m01 := RU (a0 * b1)) in *. set (e01 := RU (a0 * b1 - m01)) in *.
set (m10 := RU (a1 * b0)) in *. set (e10 := RU (a1 * b0 - m10)) in *.
set (m02 := RU (a0 * b2)) in *. set (e02 := RU (a0 * b2 - m02)) in *.
set (m20 := RU (a2 * b0)) in *. set (e20 := RU (a2 * b0 - m20)) in *.
set (m11 := RU (a1 * b1)) in *. set (e11 := RU (a1 * b1 - m11)) in *.
set (c0 := RU (a3 * b3)) in *.
(* the level 1 *)
destruct (two_sum_nonpos m01 m10) as [pa0 c1] eqn:E1.
destruct (tsn_spec m01 m10 pa0 c1 Fm01 Fm10 Nm01 Nm10 E1)
  as [X1 [Hpa0 [Fpa0 [Fc1 [Npa0 [Nc1 [Apa0 Ac1]]]]]]].
cbv beta iota.
destruct (two_sum_nonpos pa0 e00) as [t1 c4] eqn:E2.
destruct (tsn_spec pa0 e00 t1 c4 Fpa0 Fe00 Npa0 Ne00 E2)
  as [X2 [Ht1 [Ft1 [Fc4 [Nt1 [Nc4 [At1 Ac4]]]]]]].
cbv beta iota.
assert (Lpa0 : (1 - rho) * (Rabs m01 + Rabs m10) <= Rabs pa0).
{ rewrite Hpa0.
  replace (Rabs m01 + Rabs m10) with (Rabs (m01 + m10))
    by (rewrite (Rabs_left1 m01 Nm01), (Rabs_left1 m10 Nm10), (Rabs_left1 (m01 + m10)) by lra; ring).
  apply RU_rel_lo; [apply UpwardKRealPasses.mult_add; apply mult_emin; assumption | lra]. }
assert (Lt1 : (1 - rho) * (Rabs pa0 + Rabs e00) <= Rabs t1).
{ rewrite Ht1.
  replace (Rabs pa0 + Rabs e00) with (Rabs (pa0 + e00))
    by (rewrite (Rabs_left1 pa0 Npa0), (Rabs_left1 e00 Ne00), (Rabs_left1 (pa0 + e00)) by lra; ring).
  apply RU_rel_lo; [apply UpwardKRealPasses.mult_add; apply mult_emin; assumption | lra]. }
(* the level 2 *)
destruct (two_sum_nonpos m02 m20) as [pb d1] eqn:E3.
destruct (tsn_spec m02 m20 pb d1 Fm02 Fm20 Nm02 Nm20 E3)
  as [X3 [Hpb [Fpb [Fd1 [Npb [Nd1 [Apb Ad1]]]]]]].
cbv beta iota.
destruct (two_sum pb m11) as [pa d2] eqn:E4.
destruct (ts_spec pb m11 pa d2 Fpb Fm11 E4) as [Hpa [Hd2 [Fpa [Fd2 [Nd2 [Ad2 [_ Xd2]]]]]]].
cbv beta iota.
destruct (two_sum_nonpos e01 e10) as [x1 d3a] eqn:E5.
destruct (tsn_spec e01 e10 x1 d3a Fe01 Fe10 Ne01 Ne10 E5)
  as [X5 [_ [Fx1 [Fd3a [Nx1 [Nd3a [Ax1 Ad3a]]]]]]].
cbv beta iota.
destruct (two_sum_nonpos x1 c1) as [x2 d3b] eqn:E6.
destruct (tsn_spec x1 c1 x2 d3b Fx1 Fc1 Nx1 Nc1 E6)
  as [X6 [_ [Fx2 [Fd3b [Nx2 [Nd3b [Ax2 Ad3b]]]]]]].
cbv beta iota.
destruct (two_sum_nonpos x2 c4) as [ea d3c] eqn:E7.
destruct (tsn_spec x2 c4 ea d3c Fx2 Fc4 Nx2 Nc4 E7)
  as [X7 [_ [Fea [Fd3c [Nea [Nd3c [Aea Ad3c]]]]]]].
cbv beta iota.
destruct (two_sum pa ea) as [t2 d4] eqn:E8.
destruct (ts_spec pa ea t2 d4 Fpa Fea E8) as [Ht2 [Hd4 [Ft2 [Fd4 [Nd4 [Ad4 [_ Xd4]]]]]]].
cbv beta iota.
assert (Apa : Rabs pa <= (1 + 2 * rho) * (Rabs pb + Rabs m11)).
{ rewrite Hpa. apply Rle_trans with ((1 + 2 * rho) * Rabs (pb + m11)).
  - apply RU_m_abs; [apply UpwardKRealPasses.mult_add; apply mult_emin; assumption | lra].
  - apply Rmult_le_compat_l; [lra | apply Rabs_triang]. }
assert (At2 : Rabs t2 <= (1 + 2 * rho) * (Rabs pa + Rabs ea)).
{ rewrite Ht2. apply Rle_trans with ((1 + 2 * rho) * Rabs (pa + ea)).
  - apply RU_m_abs; [apply UpwardKRealPasses.mult_add; apply mult_emin; assumption | lra].
  - apply Rmult_le_compat_l; [lra | apply Rabs_triang]. }
(* the level 3: the chain, then the sum *)
assert (Fch : format (rchain c0 [a3 * b2; a2 * b3; a3 * b1; a2 * b2; a1 * b3; a3 * b0; a2 * b1;
                                 a1 * b2; a0 * b3])) by (apply rchain_fmt; exact Fc0).
destruct (rchain_err [a3 * b2; a2 * b3; a3 * b1; a2 * b2; a1 * b3; a3 * b0; a2 * b1; a1 * b2;
                      a0 * b3] c0) as [C1 [C2 C3]].
assert (Nch : (a1 * b1 <= 0 /\ a1 * b2 <= 0 /\ a2 * b1 <= 0 /\ a1 * b3 <= 0 /\ a3 * b1 <= 0 /\
               a2 * b2 <= 0 /\ a2 * b3 <= 0 /\ a3 * b2 <= 0 /\ a3 * b3 <= 0) ->
              rchain c0 [a3 * b2; a2 * b3; a3 * b1; a2 * b2; a1 * b3; a3 * b0; a2 * b1; a1 * b2;
                         a0 * b3] <= 0).
{ intros [N11 [N12 [N21 [N13 [N31 [N22 [N23 [N32 N33]]]]]]]].
  apply rchain_np; [unfold c0; apply RUnp; exact N33|].
  repeat (apply Forall_cons; [cbn beta; assumption|]). apply Forall_nil. }
set (ch := rchain c0 [a3 * b2; a2 * b3; a3 * b1; a2 * b2; a1 * b3; a3 * b0; a2 * b1; a1 * b2;
                      a0 * b3]) in *.
cbn [length labs lsum] in C1, C2, C3.
assert (I9 : INR 9 = 9) by (simpl; lra). rewrite I9 in C1, C3.
assert (Fl : Forall format [e02; e11; e20; d1; d2; d3a; d3b; d3c; d4]).
{ repeat (apply Forall_cons; [assumption|]). apply Forall_nil. }
assert (Nl : Forall (fun x => x <= 0) [e02; e11; e20; d1; d2; d3a; d3b; d3c; d4]).
{ repeat (apply Forall_cons; [cbn beta; assumption|]). apply Forall_nil. }
destruct (rsum_err [e02; e11; e20; d1; d2; d3a; d3b; d3c; d4] ch Fch Fl ltac:(lra))
  as [T1 [T2 T3]].
assert (Ft3 : format (rusum_from ch [e02; e11; e20; d1; d2; d3a; d3b; d3c; d4]))
  by (cbn [UpwardKReal.rusum_from]; apply RUf).
assert (Np3 : ch <= 0 -> rusum_from ch [e02; e11; e20; d1; d2; d3a; d3b; d3c; d4] <= 0)
  by (intros H; apply rsum_np; [exact H | exact Nl]).
set (t3 := rusum_from ch [e02; e11; e20; d1; d2; d3a; d3b; d3c; d4]) in *.
cbn [length labs lsum] in T1, T2, T3.
rewrite I9 in T3.
(* The hypotheses with a disjunction or an implication stay out of the context of the arithmetic:
   lra case-splits on each of them, which multiplied its work (the file took about 800 s to
   compile with them, 10 s without). They are used for H23 only. *)
revert Reg RI11 RI33 Nch Np3.
(* the arithmetic *)
set (r := rho) in *.
set (y00 := Rabs (a0 * b0)) in *. set (y01 := Rabs (a0 * b1)) in *.
set (y10 := Rabs (a1 * b0)) in *. set (y02 := Rabs (a0 * b2)) in *.
set (y20 := Rabs (a2 * b0)) in *. set (y11 := Rabs (a1 * b1)) in *.
set (y03 := Rabs (a0 * b3)) in *. set (y30 := Rabs (a3 * b0)) in *.
set (y12 := Rabs (a1 * b2)) in *. set (y21 := Rabs (a2 * b1)) in *.
set (y13 := Rabs (a1 * b3)) in *. set (y31 := Rabs (a3 * b1)) in *.
set (y22 := Rabs (a2 * b2)) in *. set (y23 := Rabs (a2 * b3)) in *.
set (y32 := Rabs (a3 * b2)) in *. set (y33 := Rabs (a3 * b3)) in *.
set (ae := Rabs e00) in *.
assert (Hae : ae = - e00) by (unfold ae; apply Rabs_left1; exact Ne00).
assert (K64 : forall Z, 0 <= Z -> r * Z <= / 64 * Z) by (intros Z HZ; apply Rmult_le_compat_r; lra).
assert (Rp : 0 <= r * r) by (apply Rmult_le_pos; lra).
assert (Ar1 := Rabs_pos t1). assert (Ar2 := Rabs_pos t2). assert (Ar3 := Rabs_pos t3).
assert (Arp := Rabs_pos pa0). assert (Arb := Rabs_pos pb). assert (Ara := Rabs_pos pa).
assert (Ae0 := Rabs_pos e00). assert (Am1 := Rabs_pos m01). assert (Am2 := Rabs_pos m10).
assert (Am3 := Rabs_pos m02). assert (Am4 := Rabs_pos m20). assert (Am5 := Rabs_pos m11).
assert (Ax1p := Rabs_pos x1). assert (Ax2p := Rabs_pos x2). assert (Aeap := Rabs_pos ea).
assert (Ach := Rabs_pos ch). assert (Apr := Rabs_pos p). assert (Ac0p := Rabs_pos c0).
assert (Ry01 : 0 <= r * y01) by (apply Rmult_le_pos; lra).
assert (Ry10 : 0 <= r * y10) by (apply Rmult_le_pos; lra).
assert (Rry01 : 0 <= r * (r * y01)) by (apply Rmult_le_pos; lra).
assert (Rry10 : 0 <= r * (r * y10)) by (apply Rmult_le_pos; lra).
assert (Rae0 : 0 <= r * ae) by (apply Rmult_le_pos; lra).
assert (Rrae0 : 0 <= r * (r * ae)) by (apply Rmult_le_pos; lra).
(* the products of the levels >= 2 against the level 1 *)
assert (Q02 : r * y02 <= r * (r * y01)) by (apply Rmult_le_compat_l; lra).
assert (Q20 : r * y20 <= r * (r * y10)) by (apply Rmult_le_compat_l; lra).
assert (Q11 : r * y11 <= r * (r * y01)) by (apply Rmult_le_compat_l; lra).
assert (K11 := K64 y11 Z11). assert (K12 := K64 y12 Z12). assert (K21 := K64 y21 Z21).
assert (K22 := K64 y22 Z22). assert (K32 := K64 y32 Z32). assert (K33 := K64 y33 Z33).
assert (K01 := K64 (r * y01) Ry01). assert (K10 := K64 (r * y10) Ry10).
assert (KK01 := K64 (r * (r * y01)) Rry01). assert (KK10 := K64 (r * (r * y10)) Rry10).
assert (Kae := K64 (r * ae) Rae0). assert (KKae := K64 (r * (r * ae)) Rrae0).
assert (Ret : r * eta <= / 64 * eta) by (apply K64; lra).
(* the level 2 *)
assert (BM11 : Rabs m11 <= 65 / 64 * (r * y01) + eta) by lra.
assert (Bpb : Rabs pb <= r * y01 + r * y10) by lra.
assert (Bpa : Rabs pa <= 52 / 25 * (r * (y01 + y10)) + 26 / 25 * eta).
{ assert (K : (1 + 2 * r) * (Rabs pb + Rabs m11) <= 33 / 32 * (Rabs pb + Rabs m11))
    by (apply Rmult_le_compat_r; lra).
  lra. }
assert (KM01 : r * Rabs m01 <= r * y01) by (apply Rmult_le_compat_l; lra).
assert (KM10 : r * Rabs m10 <= r * y10) by (apply Rmult_le_compat_l; lra).
assert (KPA : r * Rabs pa0 <= r * (y01 + y10)) by (apply Rmult_le_compat_l; lra).
assert (KT1 : r * Rabs t1 <= r * (y01 + y10 + ae)) by (apply Rmult_le_compat_l; lra).
assert (Be01 : - e01 <= r * y01) by lra.
assert (Be10 : - e10 <= r * y10) by lra.
assert (Bx1 : Rabs x1 <= r * (y01 + y10)) by (rewrite (Rabs_left1 e01 Ne01), (Rabs_left1 e10 Ne10) in Ax1; lra).
assert (Bx2 : Rabs x2 <= 2 * (r * (y01 + y10))) by (rewrite (Rabs_left1 c1 Nc1) in Ax2; lra).
assert (Bea : Rabs ea <= 3 * (r * (y01 + y10)) + r * ae) by (rewrite (Rabs_left1 c4 Nc4) in Aea; lra).
assert (Bt2 : Rabs t2 <= 21 / 4 * (r * (y01 + y10)) + 26 / 25 * (r * ae) + 27 / 25 * eta).
{ assert (K : (1 + 2 * r) * (Rabs pa + Rabs ea) <= 33 / 32 * (Rabs pa + Rabs ea))
    by (apply Rmult_le_compat_r; lra).
  lra. }
(* the level 3 *)
assert (B4 : Rabs c0 + (y32 + (y23 + (y31 + (y22 + (y13 + (y30 + (y21 + (y12 + (y03 + 0))))))))) +
             9 * eta <= 16 / 5 * (r * (r * (y01 + y10))) + 10 * eta) by lra.
assert (KB : (1 + r) ^ 9 * (Rabs c0 + (y32 + (y23 + (y31 + (y22 + (y13 + (y30 + (y21 + (y12 +
             (y03 + 0))))))))) + 9 * eta) <= 23 / 20 * (16 / 5 * (r * (r * (y01 + y10))) + 10 * eta)).
{ apply Rmult_le_compat; [apply pow_le; lra | lra | apply UpwardKRealMulExcess.pow9_le; exact Hr | exact B4]. }
assert (KB2 : r * 9 * ((1 + r) ^ 9 * (Rabs c0 + (y32 + (y23 + (y31 + (y22 + (y13 + (y30 + (y21 +
              (y12 + (y03 + 0))))))))) + 9 * eta)) <=
              r * 9 * (23 / 20 * (16 / 5 * (r * (r * (y01 + y10))) + 10 * eta)))
  by (apply Rmult_le_compat_l; lra).
assert (KM02 : r * Rabs m02 <= r * (r * y01)) by (apply Rmult_le_compat_l; lra).
assert (KM20 : r * Rabs m20 <= r * (r * y10)) by (apply Rmult_le_compat_l; lra).
assert (KM11 : r * Rabs m11 <= r * (65 / 64 * (r * y01) + eta)) by (apply Rmult_le_compat_l; lra).
assert (KPB : r * Rabs pb <= r * (r * y01 + r * y10)) by (apply Rmult_le_compat_l; lra).
assert (KPA2 : r * Rabs pa <= r * (52 / 25 * (r * (y01 + y10)) + 26 / 25 * eta))
  by (apply Rmult_le_compat_l; lra).
assert (KX1 : r * Rabs x1 <= r * (r * (y01 + y10))) by (apply Rmult_le_compat_l; lra).
assert (KX2 : r * Rabs x2 <= r * (2 * (r * (y01 + y10)))) by (apply Rmult_le_compat_l; lra).
assert (KEA : r * Rabs ea <= r * (3 * (r * (y01 + y10)) + r * ae)) by (apply Rmult_le_compat_l; lra).
assert (KT2 : r * Rabs t2 <= r * (21 / 4 * (r * (y01 + y10)) + 26 / 25 * (r * ae) + 27 / 25 * eta))
  by (apply Rmult_le_compat_l; lra).
assert (HL : Rabs ch + (Rabs e02 + (Rabs e11 + (Rabs e20 + (Rabs d1 + (Rabs d2 + (Rabs d3a +
             (Rabs d3b + (Rabs d3c + (Rabs d4 + 0))))))))) <=
             201 / 10 * (r * (r * (y01 + y10))) + 51 / 25 * (r * (r * ae)) + 58 / 5 * eta).
{ rewrite (Rabs_left1 e02 Ne02), (Rabs_left1 e11 Ne11), (Rabs_left1 e20 Ne20),
    (Rabs_left1 d1 Nd1), (Rabs_left1 d2 Nd2), (Rabs_left1 d3a Nd3a), (Rabs_left1 d3b Nd3b),
    (Rabs_left1 d3c Nd3c), (Rabs_left1 d4 Nd4).
  lra. }
assert (Al0 : 0 <= Rabs e02 + (Rabs e11 + (Rabs e20 + (Rabs d1 + (Rabs d2 + (Rabs d3a +
              (Rabs d3b + (Rabs d3c + (Rabs d4 + 0))))))))).
{ generalize (Rabs_pos e02) (Rabs_pos e11) (Rabs_pos e20) (Rabs_pos d1) (Rabs_pos d2)
    (Rabs_pos d3a) (Rabs_pos d3b) (Rabs_pos d3c) (Rabs_pos d4). lra. }
assert (KT : (1 + 2 * r) ^ 9 * (Rabs ch + (Rabs e02 + (Rabs e11 + (Rabs e20 + (Rabs d1 + (Rabs d2 +
             (Rabs d3a + (Rabs d3b + (Rabs d3c + (Rabs d4 + 0)))))))))) <=
             33 / 25 * (201 / 10 * (r * (r * (y01 + y10))) + 51 / 25 * (r * (r * ae)) + 58 / 5 * eta)).
{ apply Rmult_le_compat; [apply pow_le; lra | lra | apply UpwardKRealMulExcess.pow9b_le; exact Hr | exact HL]. }
assert (KT3 : r * 9 * ((1 + 2 * r) ^ 9 * (Rabs ch + (Rabs e02 + (Rabs e11 + (Rabs e20 + (Rabs d1 +
              (Rabs d2 + (Rabs d3a + (Rabs d3b + (Rabs d3c + (Rabs d4 + 0))))))))))) <=
              r * 9 * (33 / 25 * (201 / 10 * (r * (r * (y01 + y10))) + 51 / 25 * (r * (r * ae)) +
                                  58 / 5 * eta)))
  by (apply Rmult_le_compat_l; lra).
assert (Bt3 : Rabs t3 <= 33 / 25 * (201 / 10 * (r * (r * (y01 + y10))) + 51 / 25 * (r * (r * ae)) +
                                    58 / 5 * eta)) by lra.
(* the lower bound of |t1| *)
assert (Lt1' : 63 / 64 * (63 / 64 * (63 / 64 * (y01 + y10) - 2 * eta) + ae) <= Rabs t1).
{ assert (K1 := K64 (Rabs pa0 + ae) ltac:(lra)).
  assert (K2 := K64 (Rabs m01 + Rabs m10) ltac:(lra)).
  assert (K3 := K64 y01 Z01). assert (K4 := K64 y10 Z10). lra. }
assert (Ry : r * (y01 + y10) <= / 64 * (y01 + y10)) by (apply K64; lra).
assert (Rae : r * ae <= / 64 * ae) by (apply K64; lra).
(* renorm4's hypotheses *)
assert (Mv : UpwardKRealPasses.mult emin (t2 + t3))
  by (apply UpwardKRealPasses.mult_add; apply mult_emin; assumption).
assert (Av1 : Rabs (RU (t2 + t3)) <= 33 / 32 * (Rabs t2 + Rabs t3)).
{ apply Rle_trans with ((1 + 2 * r) * Rabs (t2 + t3)); [apply RU_m_abs; [exact Mv | change (bpow radix2 (1 - prec)) with r; lra]|].
  apply Rle_trans with ((1 + 2 * r) * (Rabs t2 + Rabs t3));
    [apply Rmult_le_compat_l; [lra | apply Rabs_triang]|].
  apply Rmult_le_compat_r; lra. }
intros Reg RI11 RI33 Nch Np3.
assert (H23 : ((t2 <= 0 /\ t3 <= 0) \/ 2 * Rabs (RU (t2 + t3)) <= Rabs t1) /\
              (qe (RU (t2 + t3)) <= qe t1)%Z).
{ destruct Reg as [N|QX].
  - destruct (RI11 (proj1 N)) as [N11 A11].
    assert (Npa : pa <= 0) by (rewrite Hpa; apply RUnp; lra).
    assert (N2 : t2 <= 0) by (rewrite Ht2; apply RUnp; lra).
    assert (Nc : ch <= 0) by exact (Nch N).
    assert (N3 : t3 <= 0) by exact (Np3 Nc).
    split; [left; split; assumption|].
    (* the magnitudes without eta, every term being <= 0 *)
    destruct N as [_ [N12 [N21 [N13 [N31 [N22 [N23 [N32 N33]]]]]]]].
    destruct (RI33 N33) as [_ A33].
    clear RI11 RI33 Nch Np3.
    assert (Apa' : Rabs pa <= Rabs pb + Rabs m11).
    { rewrite Hpa. apply Rle_trans with (Rabs (pb + m11)); [apply RU_np_abs; lra | apply Rabs_triang]. }
    assert (At2' : Rabs t2 <= Rabs pa + Rabs ea).
    { rewrite Ht2. apply Rle_trans with (Rabs (pa + ea)); [apply RU_np_abs; lra | apply Rabs_triang]. }
    assert (Ach' : Rabs ch <= Rabs c0 + (y32 + (y23 + (y31 + (y22 + (y13 + (y30 + (y21 + (y12 +
                   (y03 + 0)))))))))).
    { unfold y32, y23, y31, y22, y13, y30, y21, y12, y03.
      rewrite (Rabs_left1 ch Nc), (Rabs_left1 c0) by (unfold c0; apply RUnp; exact N33).
      rewrite (Rabs_left1 (a3 * b2)), (Rabs_left1 (a2 * b3)), (Rabs_left1 (a3 * b1)),
        (Rabs_left1 (a2 * b2)), (Rabs_left1 (a1 * b3)), (Rabs_left1 (a3 * b0)),
        (Rabs_left1 (a2 * b1)), (Rabs_left1 (a1 * b2)), (Rabs_left1 (a0 * b3)) by assumption.
      lra. }
    assert (At3' : Rabs t3 <= Rabs ch + (Rabs e02 + (Rabs e11 + (Rabs e20 + (Rabs d1 + (Rabs d2 +
                   (Rabs d3a + (Rabs d3b + (Rabs d3c + (Rabs d4 + 0)))))))))).
    { rewrite (Rabs_left1 t3 N3), (Rabs_left1 ch Nc), (Rabs_left1 e02 Ne02), (Rabs_left1 e11 Ne11),
        (Rabs_left1 e20 Ne20), (Rabs_left1 d1 Nd1), (Rabs_left1 d2 Nd2), (Rabs_left1 d3a Nd3a),
        (Rabs_left1 d3b Nd3b), (Rabs_left1 d3c Nd3c), (Rabs_left1 d4 Nd4).
      lra. }
    assert (KM11' : r * Rabs m11 <= r * (r * y01)) by (apply Rmult_le_compat_l; lra).
    assert (KPA' : r * Rabs pa <= r * (Rabs pb + Rabs m11)) by (apply Rmult_le_compat_l; lra).
    assert (KT2' : r * Rabs t2 <= r * (Rabs pa + Rabs ea)) by (apply Rmult_le_compat_l; lra).
    assert (V12 : Rabs t2 + Rabs t3 <= 6 * (r * (y01 + y10)) + 2 * (r * ae)).
    { rewrite (Rabs_left1 e02 Ne02), (Rabs_left1 e11 Ne11), (Rabs_left1 e20 Ne20),
        (Rabs_left1 d1 Nd1), (Rabs_left1 d2 Nd2), (Rabs_left1 d3a Nd3a), (Rabs_left1 d3b Nd3b),
        (Rabs_left1 d3c Nd3c), (Rabs_left1 d4 Nd4) in At3'.
      lra. }
    assert (Av1' : Rabs (RU (t2 + t3)) <= Rabs t2 + Rabs t3).
    { apply Rle_trans with (Rabs (t2 + t3)); [apply RU_np_abs; lra | apply Rabs_triang]. }
    destruct (Rle_or_lt (Rabs (RU (t2 + t3))) (Rabs t1)) as [K|K].
    + apply UpwardKRealPasses.qe_le. exact K.
    + apply Z.le_trans with emin; [|apply UpwardKRealPasses.qe_ge].
      apply UpwardKRealPasses.qe_lt_p; [lia|].
      assert (B : bpow radix2 (emin + 1) <= bpow radix2 (emin + prec)) by (apply bpow_le; lia).
      rewrite UpwardKRealMulExcess.bpow_S1 in B. lra.
  - clear RI11 RI33 Nch Np3.
    assert (D : 2 * Rabs (RU (t2 + t3)) <= Rabs t1).
    { assert (KX := K64 (r * (y01 + y10)) ltac:(lra)).
      assert (KA := K64 (r * ae) ltac:(apply Rmult_le_pos; lra)). lra. }
    split; [right; exact D|].
    apply UpwardKRealPasses.qe_le. generalize (Rabs_pos (RU (t2 + t3))). lra. }
destruct H23 as [H2 H3].
clear Reg RI11 RI33 Nch Np3.
assert (Y4 : r * y00 <= / 64 * y00) by (apply K64; lra).
assert (Y5 : r * (r * y00) <= / 64 * (r * y00)) by (apply K64; apply Rmult_le_pos; lra).
assert (Y6 : r * (r * (r * y00)) <= / 64 * (r * (r * y00)))
  by (apply K64; apply Rmult_le_pos; [lra | apply Rmult_le_pos; lra]).
assert (Y7 : r * (r * (r * (r * y00))) <= / 64 * (r * (r * (r * y00))))
  by (apply K64; apply Rmult_le_pos; [lra | apply Rmult_le_pos; [lra | apply Rmult_le_pos; lra]]).
assert (Y8 : r * (r * (r * (r * (r * y00)))) <= / 64 * (r * (r * (r * (r * y00)))))
  by (apply K64; repeat (apply Rmult_le_pos; [lra|]); lra).
assert (KP : r * Rabs p <= / 64 * Rabs p) by (apply K64; lra).
assert (H4 : 8 * (Rabs t1 + Rabs t2 + Rabs t3) <= Rabs p) by lra.
assert (H4b : bpow radix2 (emin + prec + 2) <= Rabs p) by lra.
destruct (renorm4 p t1 t2 t3 Fp Ft1 Ft2 Ft3 Nt1 H2 H3 H4 H4b
            ltac:(change (bpow radix2 (1 - prec)) with r; lra)) as [Cz [_ [Z1 Z2]]].
change (bpow radix2 (1 - prec)) with r in Z2.
clear H2.
split; [exact Cz|].
(* the excess *)
assert (KR : r * r * (Rabs t2 + Rabs t3) <=
             r * r * (21 / 4 * (r * (y01 + y10)) + 26 / 25 * (r * ae) + 27 / 25 * eta +
                      33 / 25 * (201 / 10 * (r * (r * (y01 + y10))) + 51 / 25 * (r * (r * ae)) +
                                 58 / 5 * eta)))
  by (apply Rmult_le_compat_l; lra).
assert (KR1 : r * r * r * Rabs t1 <= r * r * r * (y01 + y10 + ae))
  by (apply Rmult_le_compat_l; [apply Rmult_le_pos; lra | lra]).
assert (KD2 : r * (- d2) <= r * (r * (52 / 25 * (r * (y01 + y10)) + 26 / 25 * eta))).
{ apply Rmult_le_compat_l; [lra|]. apply Rle_trans with (r * Rabs pa); [lra | exact KPA2]. }
assert (KD4 : r * (- d4) <= r * (r * (21 / 4 * (r * (y01 + y10)) + 26 / 25 * (r * ae) + 27 / 25 * eta))).
{ apply Rmult_le_compat_l; [lra|]. apply Rle_trans with (r * Rabs t2); [lra | exact KT2]. }
assert (W01 : r * r * r * y01 <= r * r * r * (r * y00))
  by (apply Rmult_le_compat_l; [apply Rmult_le_pos; lra | lra]).
assert (W10 : r * r * r * y10 <= r * r * r * (r * y00))
  by (apply Rmult_le_compat_l; [apply Rmult_le_pos; lra | lra]).
assert (WE : r * r * r * ae <= r * r * r * (r * Rabs p))
  by (apply Rmult_le_compat_l; [apply Rmult_le_pos; lra | lra]).
assert (WP : r * r * r * r * Rabs p <= r * r * r * r * ((1 + r) * y00 + eta)).
{ apply Rmult_le_compat_l; [repeat (apply Rmult_le_pos; [|lra]); lra | exact Ap]. }
assert (W33 : r * y33 <= r * (r * (r * y01))).
{ apply Rmult_le_compat_l; [lra|]. lra. }
assert (XR3 : r * (r * r * r * (y01 + y10)) <= / 64 * (r * r * r * (y01 + y10)))
  by (apply K64; repeat (apply Rmult_le_pos; [|lra]); lra).
assert (XR4 : r * (r * r * r * ae) <= / 64 * (r * r * r * ae))
  by (apply K64; repeat (apply Rmult_le_pos; [|lra]); lra).
assert (XR5 : r * (r * eta) <= / 64 * (r * eta)) by (apply K64; apply Rmult_le_pos; lra).
assert (XR6 : r * (r * r * eta) <= / 64 * (r * r * eta))
  by (apply K64; apply Rmult_le_pos; [exact Rp | lra]).
assert (XR7 : r * (r * r * r * eta) <= / 64 * (r * r * r * eta))
  by (apply K64; repeat (apply Rmult_le_pos; [|lra]); lra).
assert (XR8 : r * (r * r * r * r * eta) <= / 64 * (r * r * r * r * eta))
  by (apply K64; repeat (apply Rmult_le_pos; [|lra]); lra).
split; lra.
Qed.

(** * Relative to the value *)

Notation vbounds := (UpwardKRealMulExcess3.vbounds prec).
Notation mul_np := UpwardKRealMulExcess3.mul_np.
Notation mul_pn := UpwardKRealMulExcess3.mul_pn.

(* A canonical list of four limbs: its limbs decrease by rho, its tails are <= 0, its value is
   within rho |a0| of its head. *)
Lemma canon4 : forall a0 a1 a2 a3, canonical_k [a0; a1; a2; a3] ->
  format a0 /\ format a1 /\ format a2 /\ format a3 /\ a1 <= 0 /\ a2 <= 0 /\ a3 <= 0 /\
  Rabs a1 <= rho * Rabs a0 /\ Rabs a2 <= rho * Rabs a1 /\ Rabs a3 <= rho * Rabs a2 /\
  lsum [a0; a1; a2; a3] <= a0 /\
  (1 - rho) * Rabs a0 <= Rabs (lsum [a0; a1; a2; a3]) /\
  Rabs (lsum [a0; a1; a2; a3]) <= (1 + rho) * Rabs a0.
Proof.
intros a0 a1 a2 a3 C.
destruct (UpwardKRealPasses.canon_cons2 emin prec a0 a1 [a2; a3] C) as [F0 [F1 [N01 C1]]].
destruct (UpwardKRealPasses.canon_cons2 emin prec a1 a2 [a3] C1) as [_ [F2 [N12 C2]]].
destruct (UpwardKRealPasses.canon_cons2 emin prec a2 a3 [] C2) as [_ [F3 [N23 _]]].
assert (S1 := UpwardKRealPasses.unorm_np emin prec a0 a1 F0 N01).
assert (S2 := UpwardKRealPasses.unorm_np emin prec a1 a2 F1 N12).
assert (S3 := UpwardKRealPasses.unorm_np emin prec a2 a3 F2 N23).
assert (G := UpwardKRealSumExcess.canon_geo emin prec [a1; a2; a3] a0 C).
assert (G' := UpwardKRealSumExcess.canon_geo emin prec [a2; a3] a1 C1).
assert (G'' := UpwardKRealSumExcess.canon_geo emin prec [a3] a2 C2).
cbn [UpwardKRealSumExcess.geo] in G, G', G''.
destruct G as [G1 _]. destruct G' as [G2 _]. destruct G'' as [G3 _].
destruct (UpwardKRealSumExcess.canon_head_tail emin prec a0 [a1; a2; a3] C) as [T0 T1].
assert (H := UpwardKRealSumExcess.head_le_value emin prec a0 [a1; a2; a3] C).
do 10 (split; [assumption|]).
split; [cbn [lsum] in T0 |- *; lra|]. split; [exact H|].
change (lsum [a0; a1; a2; a3]) with (a0 + lsum [a1; a2; a3]).
apply Rle_trans with (Rabs a0 + Rabs (lsum [a1; a2; a3])); [apply Rabs_triang|].
rewrite (Rabs_left1 (lsum [a1; a2; a3]) T0). lra.
Qed.

(* The guarded product of four limbs, relative to its value. *)
Theorem mul4_gen : forall n a0 a1 a2 a3 b0 b1 b2 b3,
  format a0 -> format a1 -> format a2 -> format a3 ->
  format b0 -> format b1 -> format b2 -> format b3 ->
  Rabs a1 <= rho * Rabs a0 -> Rabs a2 <= rho * Rabs a1 -> Rabs a3 <= rho * Rabs a2 ->
  Rabs b1 <= rho * Rabs b0 -> Rabs b2 <= rho * Rabs b1 -> Rabs b3 <= rho * Rabs b2 ->
  a0 * b1 <= 0 -> a1 * b0 <= 0 -> a0 * b2 <= 0 -> a2 * b0 <= 0 -> a0 * b3 <= 0 -> a3 * b0 <= 0 ->
  ((a1 * b1 <= 0 /\ a1 * b2 <= 0 /\ a2 * b1 <= 0 /\ a1 * b3 <= 0 /\ a3 * b1 <= 0 /\
    a2 * b2 <= 0 /\ a2 * b3 <= 0 /\ a3 * b2 <= 0 /\ a3 * b3 <= 0) \/
   64 * eta <= Rabs (a0 * b1) + Rabs (a1 * b0)) ->
  (7 <= prec)%Z ->
  (1 - rho) ^ 2 * Rabs (a0 * b0) <= Rabs (lsum [a0; a1; a2; a3] * lsum [b0; b1; b2; b3]) ->
  Rabs (lsum [a0; a1; a2; a3] * lsum [b0; b1; b2; b3]) <= 2 * Rabs (a0 * b0) ->
  bpow radix2 (emin + 5 * prec) <= Rabs (lsum [a0; a1; a2; a3] * lsum [b0; b1; b2; b3]) ->
  canonical_k (gmul n [a0; a1; a2; a3] [b0; b1; b2; b3]) /\
  0 <= lsum (gmul n [a0; a1; a2; a3] [b0; b1; b2; b3]) -
       lsum [a0; a1; a2; a3] * lsum [b0; b1; b2; b3] <=
    10752 * u ^ 4 * Rabs (lsum [a0; a1; a2; a3] * lsum [b0; b1; b2; b3]).
Proof.
intros n a0 a1 a2 a3 b0 b1 b2 b3 Fa0 Fa1 Fa2 Fa3 Fb0 Fb1 Fb2 Fb3 Ga1 Ga2 Ga3 Gb1 Gb2 Gb3
  S01 S10 S02 S20 S03 S30 Reg P7 Vlo Vhi T.
assert (R0 : 0 < rho) by apply bpow_gt_0.
assert (E0 : 0 < eta) by apply bpow_gt_0.
assert (Hr := UpwardKRealMulExcess.rho_le64 prec P7).
set (V := Rabs (lsum [a0; a1; a2; a3] * lsum [b0; b1; b2; b3])) in *.
assert (Teta : eta <= rho ^ 5 * Rabs (a0 * b0)).
{ assert (K : rho ^ 5 * bpow radix2 (emin + 5 * prec) = 32 * eta).
  { rewrite UpwardKRealMulExcess.rho_pow_bpow, <- bpow_plus.
    change (Z.of_nat 5) with 5%Z.
    replace (5 * (1 - prec) + (emin + 5 * prec))%Z with (emin + 5)%Z by ring.
    rewrite bpow_plus. change (bpow radix2 5) with 32. ring. }
  assert (P5 : 0 <= rho ^ 5) by (apply pow_le; lra).
  assert (K2 : rho ^ 5 * bpow radix2 (emin + 5 * prec) <= rho ^ 5 * V)
    by (apply Rmult_le_compat_l; [exact P5 | exact T]).
  assert (K3 : rho ^ 5 * V <= rho ^ 5 * (2 * Rabs (a0 * b0)))
    by (apply Rmult_le_compat_l; [exact P5 | exact Vhi]).
  lra. }
destruct (mul4_core a0 a1 a2 a3 b0 b1 b2 b3 Fa0 Fa1 Fa2 Fa3 Fb0 Fb1 Fb2 Fb3 Ga1 Ga2 Ga3
            Gb1 Gb2 Gb3 S01 S10 S02 S20 S03 S30 Reg Teta P7) as [C [B1 B2]].
unfold UpwardKReal.gmul. rewrite (UpwardKRealGuard.safe_n_canonical emin prec n _ C).
split; [exact C|]. split; [exact B1|].
apply Rle_trans with (1 := B2).
rewrite (UpwardKRealMulExcess.rho_eq prec).
assert (U0 : 0 <= u ^ 4) by (apply pow_le; apply Rlt_le, bpow_gt_0).
assert (KM : Rabs (a0 * b0) <= 32 / 31 * V).
{ assert (K64 : rho * Rabs (a0 * b0) <= / 64 * Rabs (a0 * b0))
    by (apply Rmult_le_compat_r; [apply Rabs_pos | lra]).
  assert (0 <= rho * (rho * Rabs (a0 * b0)))
    by (apply Rmult_le_pos; [lra | apply Rmult_le_pos; [lra | apply Rabs_pos]]).
  lra. }
replace (640 * (2 * u) ^ 4 * Rabs (a0 * b0)) with (10240 * (u ^ 4 * Rabs (a0 * b0))) by ring.
replace (10752 * u ^ 4 * V) with (10752 * (u ^ 4 * V)) by ring.
assert (u ^ 4 * Rabs (a0 * b0) <= u ^ 4 * (32 / 31 * V)) by (apply Rmult_le_compat_l; assumption).
assert (0 <= u ^ 4 * V) by (apply Rmult_le_pos; [exact U0 | apply Rabs_pos]).
lra.
Qed.

(** * The lanes of the interval product *)

(* The lanes, as at three limbs: both operands of value >= 0 (the first lane); or one operand
   canonical of value <= 0 and the other the negation of such a list, in either order (the mirror
   lanes). *)
Definition lane4 (P Q : list R) : Prop :=
  length P = 4%nat /\ length Q = 4%nat /\
  ((canonical_k P /\ canonical_k Q /\ 0 <= lsum P /\ 0 <= lsum Q) \/
   (exists Y, Q = map Ropp Y /\ canonical_k P /\ canonical_k Y /\ lsum P <= 0 /\ lsum Y <= 0) \/
   (exists X, P = map Ropp X /\ canonical_k X /\ canonical_k Q /\ lsum X <= 0 /\ lsum Q <= 0)).

Lemma len4 : forall (P : list R), length P = 4%nat -> exists a0 a1 a2 a3, P = [a0; a1; a2; a3].
Proof.
intros [|a0 [|a1 [|a2 [|a3 [|a4 P]]]]] H; cbn [length] in H; try lia. now exists a0, a1, a2, a3.
Qed.

(* A list whose second limb is 0 has its later limbs 0 (they decrease by rho). *)
Lemma tail_zero : forall a1 a2 a3, Rabs a2 <= rho * Rabs a1 -> Rabs a3 <= rho * Rabs a2 ->
  a1 = 0 -> a2 = 0 /\ a3 = 0.
Proof.
intros a1 a2 a3 G2 G3 Z1.
assert (Z2 : a2 = 0).
{ rewrite Z1, Rabs_R0, Rmult_0_r in G2.
  generalize (Rle_abs a2) (Rle_abs (- a2)). rewrite Rabs_Ropp. lra. }
split; [exact Z2|].
rewrite Z2, Rabs_R0, Rmult_0_r in G3.
generalize (Rle_abs a3) (Rle_abs (- a3)). rewrite Rabs_Ropp. lra.
Qed.

(* The first lane: the threshold is 1024 where both operands have a nonzero second limb (their
   products by a head then exceed 64 eta), and 2^(emin + 5 prec) everywhere. *)
Theorem mul4_width_first : forall n P Q, canonical_k P -> canonical_k Q ->
  length P = 4%nat -> length Q = 4%nat -> 0 <= lsum P -> 0 <= lsum Q -> (7 <= prec)%Z ->
  1024 <= Rabs (lsum P * lsum Q) -> bpow radix2 (emin + 5 * prec) <= Rabs (lsum P * lsum Q) ->
  canonical_k (gmul n P Q) /\
  0 <= lsum (gmul n P Q) - lsum P * lsum Q <= 10752 * u ^ 4 * Rabs (lsum P * lsum Q).
Proof.
intros n P Q CP CQ LP LQ VP VQ P7 T64 T.
destruct (len4 P LP) as [a0 [a1 [a2 [a3 HP]]]]. destruct (len4 Q LQ) as [b0 [b1 [b2 [b3 HQ]]]].
subst P Q.
assert (R0 : 0 < rho) by apply bpow_gt_0.
assert (E0 : 0 < eta) by apply bpow_gt_0.
assert (Hr := UpwardKRealMulExcess.rho_le64 prec P7).
destruct (canon4 a0 a1 a2 a3 CP)
  as [Fa0 [Fa1 [Fa2 [Fa3 [Na1 [Na2 [Na3 [Ga1 [Ga2 [Ga3 [Ua [La Ha]]]]]]]]]]]].
destruct (canon4 b0 b1 b2 b3 CQ)
  as [Fb0 [Fb1 [Fb2 [Fb3 [Nb1 [Nb2 [Nb3 [Gb1 [Gb2 [Gb3 [Ub [Lb Hb]]]]]]]]]]]].
assert (A0 : 0 <= a0) by lra. assert (B0 : 0 <= b0) by lra.
destruct (vbounds (lsum [a0; a1; a2; a3]) (lsum [b0; b1; b2; b3]) a0 b0 Hr La Ha Lb Hb)
  as [Vlo Vhi].
apply mul4_gen; try assumption.
- now apply mul_np.
- now apply mul_pn.
- now apply mul_np.
- now apply mul_pn.
- now apply mul_np.
- now apply mul_pn.
- destruct (Req_dec a1 0) as [Z1|Z1].
  + destruct (tail_zero a1 a2 a3 Ga2 Ga3 Z1) as [Z2 Z3].
    left. rewrite Z1, Z2, Z3. repeat split; lra.
  + destruct (Req_dec b1 0) as [W1|W1].
    * destruct (tail_zero b1 b2 b3 Gb2 Gb3 W1) as [W2 W3].
      left. rewrite W1, W2, W3. repeat split; lra.
    * right.
      assert (E1 := UpwardKRealMulExcess.fmt_nz_ge emin prec a1 Fa1 Z1).
      assert (E2 := UpwardKRealMulExcess.fmt_nz_ge emin prec b1 Fb1 W1).
      assert (M64 : 1024 <= a0 * b0).
      { apply Rle_trans with (1 := T64).
        rewrite Rabs_right by (apply Rle_ge, Rmult_le_pos; assumption).
        apply Rmult_le_compat; assumption. }
      assert (S64 : 64 <= a0 + b0).
      { destruct (Rle_or_lt 64 (a0 + b0)) as [K|K]; [exact K|].
        assert (K1 : (a0 + b0) * (a0 + b0) < 64 * 64) by (apply Rmult_le_0_lt_compat; lra).
        assert (K2 := Rle_0_sqr (a0 - b0)). unfold Rsqr in K2. lra. }
      rewrite 2!Rabs_mult, (Rabs_right a0), (Rabs_right b0) by lra.
      assert (a0 * eta <= a0 * Rabs b1) by (apply Rmult_le_compat_l; assumption).
      assert (eta * b0 <= Rabs a1 * b0) by (apply Rmult_le_compat_r; assumption).
      assert (64 * eta <= (a0 + b0) * eta) by (apply Rmult_le_compat_r; lra).
      lra.
Qed.

(* The negation of a canonical list of four limbs: the same magnitudes, the signs reversed. *)
Lemma canon4_opp : forall y0 y1 y2 y3, canonical_k [y0; y1; y2; y3] ->
  format (- y0) /\ format (- y1) /\ format (- y2) /\ format (- y3) /\
  0 <= - y1 /\ 0 <= - y2 /\ 0 <= - y3 /\
  Rabs (- y1) <= rho * Rabs (- y0) /\ Rabs (- y2) <= rho * Rabs (- y1) /\
  Rabs (- y3) <= rho * Rabs (- y2) /\
  (1 - rho) * Rabs (- y0) <= Rabs (lsum [- y0; - y1; - y2; - y3]) /\
  Rabs (lsum [- y0; - y1; - y2; - y3]) <= (1 + rho) * Rabs (- y0).
Proof.
intros y0 y1 y2 y3 C.
destruct (canon4 y0 y1 y2 y3 C) as [F0 [F1 [F2 [F3 [N1 [N2 [N3 [G1 [G2 [G3 [_ [L H]]]]]]]]]]]].
assert (E : lsum [- y0; - y1; - y2; - y3] = - lsum [y0; y1; y2; y3]) by (cbn [lsum]; ring).
rewrite E, !Rabs_Ropp.
split; [now apply generic_format_opp|]. split; [now apply generic_format_opp|].
split; [now apply generic_format_opp|]. split; [now apply generic_format_opp|]. lra.
Qed.

(* The mirror lane: P canonical of value <= 0 times the negation of Y, canonical of value <= 0. *)
Theorem mul4_width_mirror : forall n P Y, canonical_k P -> canonical_k Y ->
  length P = 4%nat -> length Y = 4%nat -> lsum P <= 0 -> lsum Y <= 0 -> (7 <= prec)%Z ->
  bpow radix2 (emin + 5 * prec) <= Rabs (lsum P * lsum (map Ropp Y)) ->
  canonical_k (gmul n P (map Ropp Y)) /\
  0 <= lsum (gmul n P (map Ropp Y)) - lsum P * lsum (map Ropp Y) <=
    10752 * u ^ 4 * Rabs (lsum P * lsum (map Ropp Y)).
Proof.
intros n P Y CP CY LP LY VP VY P7 T.
destruct (len4 P LP) as [a0 [a1 [a2 [a3 HP]]]]. destruct (len4 Y LY) as [y0 [y1 [y2 [y3 HY]]]].
subst P Y. cbn [map] in T |- *.
assert (Hr := UpwardKRealMulExcess.rho_le64 prec P7).
destruct (canon4 a0 a1 a2 a3 CP)
  as [Fa0 [Fa1 [Fa2 [Fa3 [Na1 [Na2 [Na3 [Ga1 [Ga2 [Ga3 [_ [La Ha]]]]]]]]]]]].
destruct (canon4_opp y0 y1 y2 y3 CY)
  as [Fb0 [Fb1 [Fb2 [Fb3 [Pb1 [Pb2 [Pb3 [Gb1 [Gb2 [Gb3 [Lb Hb]]]]]]]]]]].
assert (A0 : a0 <= 0) by
  (apply (proj2 (proj1 (UpwardKRealInvariant.head_sign emin prec a0 [a1; a2; a3] CP))); exact VP).
assert (B0 : 0 <= - y0).
{ assert (y0 <= 0) by
    (apply (proj2 (proj1 (UpwardKRealInvariant.head_sign emin prec y0 [y1; y2; y3] CY)));
     exact VY).
  lra. }
destruct (vbounds _ _ a0 (- y0) Hr La Ha Lb Hb) as [Vlo Vhi].
apply mul4_gen; try assumption; try (now apply mul_pn).
left. repeat split; now apply mul_pn.
Qed.

(* The other mirror lane: the negation of X, canonical of value <= 0, times Q, canonical of
   value <= 0. *)
Theorem mul4_width_oppl : forall n X Q, canonical_k X -> canonical_k Q ->
  length X = 4%nat -> length Q = 4%nat -> lsum X <= 0 -> lsum Q <= 0 -> (7 <= prec)%Z ->
  bpow radix2 (emin + 5 * prec) <= Rabs (lsum (map Ropp X) * lsum Q) ->
  canonical_k (gmul n (map Ropp X) Q) /\
  0 <= lsum (gmul n (map Ropp X) Q) - lsum (map Ropp X) * lsum Q <=
    10752 * u ^ 4 * Rabs (lsum (map Ropp X) * lsum Q).
Proof.
intros n X Q CX CQ LX LQ VX VQ P7 T.
destruct (len4 X LX) as [x0 [x1 [x2 [x3 HX]]]]. destruct (len4 Q LQ) as [b0 [b1 [b2 [b3 HQ]]]].
subst X Q. cbn [map] in T |- *.
assert (Hr := UpwardKRealMulExcess.rho_le64 prec P7).
destruct (canon4_opp x0 x1 x2 x3 CX)
  as [Fa0 [Fa1 [Fa2 [Fa3 [Pa1 [Pa2 [Pa3 [Ga1 [Ga2 [Ga3 [La Ha]]]]]]]]]]].
destruct (canon4 b0 b1 b2 b3 CQ)
  as [Fb0 [Fb1 [Fb2 [Fb3 [Nb1 [Nb2 [Nb3 [Gb1 [Gb2 [Gb3 [_ [Lb Hb]]]]]]]]]]]].
assert (B0 : b0 <= 0) by
  (apply (proj2 (proj1 (UpwardKRealInvariant.head_sign emin prec b0 [b1; b2; b3] CQ))); exact VQ).
assert (A0 : 0 <= - x0).
{ assert (x0 <= 0) by
    (apply (proj2 (proj1 (UpwardKRealInvariant.head_sign emin prec x0 [x1; x2; x3] CX)));
     exact VX).
  lra. }
destruct (vbounds _ _ (- x0) b0 Hr La Ha Lb Hb) as [Vlo Vhi].
apply mul4_gen; try assumption; try (now apply mul_np).
left. repeat split; now apply mul_np.
Qed.

(* Every lane, above the threshold max(1024, 2^(emin + 5 prec)). *)
Theorem mul4_lane : forall n P Q, lane4 P Q -> (7 <= prec)%Z ->
  1024 <= Rabs (lsum P * lsum Q) -> bpow radix2 (emin + 5 * prec) <= Rabs (lsum P * lsum Q) ->
  canonical_k (gmul n P Q) /\
  0 <= lsum (gmul n P Q) - lsum P * lsum Q <= 10752 * u ^ 4 * Rabs (lsum P * lsum Q).
Proof.
intros n P Q [LP [LQ [[CP [CQ [VP VQ]]] | [[Y [HQ [CP [CY [VP VY]]]]] | [X [HP [CX [CQ [VX VQ]]]]]]]]]
  P7 T64 T.
- now apply mul4_width_first.
- subst Q. rewrite length_map in LQ. now apply mul4_width_mirror.
- subst P. rewrite length_map in LP. now apply mul4_width_oppl.
Qed.

(** * The interval's width *)

(* The upper bound and the negated lower bound, each computed by a lane: the computed interval is
   wider than the exact one by at most 10752 u^4 times the sum of the magnitudes of the two exact
   bounds. *)
Corollary mul4_width : forall n Ph Qh Pl Ql, lane4 Ph Qh -> lane4 Pl Ql -> (7 <= prec)%Z ->
  1024 <= Rabs (lsum Ph * lsum Qh) -> bpow radix2 (emin + 5 * prec) <= Rabs (lsum Ph * lsum Qh) ->
  1024 <= Rabs (lsum Pl * lsum Ql) -> bpow radix2 (emin + 5 * prec) <= Rabs (lsum Pl * lsum Ql) ->
  0 <= (lsum (gmul n Ph Qh) + lsum (gmul n Pl Ql)) - (lsum Ph * lsum Qh + lsum Pl * lsum Ql) <=
    10752 * u ^ 4 * (Rabs (lsum Ph * lsum Qh) + Rabs (lsum Pl * lsum Ql)).
Proof.
intros n Ph Qh Pl Ql Lh Ll P7 T1 T2 T3 T4.
destruct (mul4_lane n Ph Qh Lh P7 T1 T2) as [_ [A1 A2]].
destruct (mul4_lane n Pl Ql Ll P7 T3 T4) as [_ [B1 B2]].
split; lra.
Qed.

(* Both operands contain zero: a bound is the greater of two guarded candidates (lexmax_sel), each
   computed by a lane; when both candidates' exact values are above the threshold, the bound
   exceeds the greater exact value by at most 10752 u^4 times the greater magnitude. *)
Corollary mul4_width_zero : forall n P Q P' Q', lane4 P Q -> lane4 P' Q' -> (7 <= prec)%Z ->
  1024 <= Rabs (lsum P * lsum Q) -> bpow radix2 (emin + 5 * prec) <= Rabs (lsum P * lsum Q) ->
  1024 <= Rabs (lsum P' * lsum Q') -> bpow radix2 (emin + 5 * prec) <= Rabs (lsum P' * lsum Q') ->
  canonical_k (UpwardKReal.lexmax_sel (gmul n P Q) (gmul n P' Q')) /\
  0 <= lsum (UpwardKReal.lexmax_sel (gmul n P Q) (gmul n P' Q')) -
       Rmax (lsum P * lsum Q) (lsum P' * lsum Q') <=
    10752 * u ^ 4 * Rmax (Rabs (lsum P * lsum Q)) (Rabs (lsum P' * lsum Q')).
Proof.
intros n P Q P' Q' L L' P7 T1 T2 T3 T4.
destruct (mul4_lane n P Q L P7 T1 T2) as [C1 [A1 A2]].
destruct (mul4_lane n P' Q' L' P7 T3 T4) as [C2 [B1 B2]].
destruct L as [LP [LQ _]]. destruct L' as [LP' [LQ' _]].
destruct (UpwardKRealGuard.gmul_correct emin prec n P Q ltac:(lia)) as [_ [_ N1]].
destruct (UpwardKRealGuard.gmul_correct emin prec n P' Q' ltac:(lia)) as [_ [_ N2]].
destruct (UpwardKRealInvariant.lexmax_sel_value emin prec _ _ C1 C2 ltac:(lia)) as [C [V _]].
split; [exact C|]. rewrite V.
assert (U0 : 0 <= u ^ 4) by (apply pow_le; apply Rlt_le, bpow_gt_0).
assert (M1 : u ^ 4 * Rabs (lsum P * lsum Q) <=
             u ^ 4 * Rmax (Rabs (lsum P * lsum Q)) (Rabs (lsum P' * lsum Q')))
  by (apply Rmult_le_compat_l; [exact U0 | apply Rmax_l]).
assert (M2 : u ^ 4 * Rabs (lsum P' * lsum Q') <=
             u ^ 4 * Rmax (Rabs (lsum P * lsum Q)) (Rabs (lsum P' * lsum Q')))
  by (apply Rmult_le_compat_l; [exact U0 | apply Rmax_r]).
assert (X1 := Rmax_l (lsum P * lsum Q) (lsum P' * lsum Q')).
assert (X2 := Rmax_r (lsum P * lsum Q) (lsum P' * lsum Q')).
assert (Y1 := Rmax_l (lsum (gmul n P Q)) (lsum (gmul n P' Q'))).
assert (Y2 := Rmax_r (lsum (gmul n P Q)) (lsum (gmul n P' Q'))).
split.
- destruct (Rmax_Rle (lsum (gmul n P Q)) (lsum (gmul n P' Q'))
                     (Rmax (lsum P * lsum Q) (lsum P' * lsum Q'))) as [_ K].
  unfold Rmax at 2. destruct (Rle_dec (lsum P * lsum Q) (lsum P' * lsum Q')); lra.
- unfold Rmax at 1. destruct (Rle_dec (lsum (gmul n P Q)) (lsum (gmul n P' Q'))); lra.
Qed.

End MulExcess4.
