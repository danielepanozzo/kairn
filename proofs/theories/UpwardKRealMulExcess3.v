(* Round-up expansions in the real model: the width bound of the guarded product of THREE limbs
   (docs/developer/design/upward-k.md, "The product"). The blocks: UpwardKRealMulExcess.v.

   The network of mul_k at k = 3 (mul3_net, by computation): p = RU(a0 b0), e00 = RU(a0 b0 - p);
   the level 1, (pa0, c1) = two_sum_nonpos(RU(a0 b1), RU(a1 b0)), (t1, c4) = two_sum_nonpos(pa0,
   e00); the level 2, t2 = the chain RU(a0 b2 + RU(a1 b1 + ... RU(a2 b2))) plus the errors
   e01 = RU(a0 b1 - RU(a0 b1)), e10, c1, c4, rounded upward from the left; then
   renorm_mul [p; t1; t2] 3.

   mul3_core: when the products by a head, a0 b1, a1 b0, a0 b2, a2 b0, are <= 0, the |a_i| and
   |b_j| decrease by rho at least, and either the products of two tails are all <= 0 (REGIME I) or
   |a0 b1| + |a1 b0| >= 16 eta (REGIME II, any signs), and eta <= rho^4 |a0 b0|, with prec >= 7,
   the result is CANONICAL (the guard returns it unchanged) and exceeds the exact product by at
   most 88 rho^3 |a0 b0|.
   Its proof: every rounding of the network is bounded by rho times its result, plus eta where
   its argument is a product (RU_gen; RU of a sum of numbers of the format has no eta term); the
   products of the levels >= 1 are bounded by those of the level 1, X = |a0 b1| + |a1 b0| (each
   |a_i b_j| <= rho^(i+j-1) X); |t2| <= 23/20 (21/4 rho X + rho |e00| + 33/5 eta) and
   |t1| >= 63/64 (63/64 (63/64 X - 2 eta) + |e00|), so that |t2| <= |t1| (renorm3's hypothesis)
   in regime II, where 7.6 eta <= 0.48 X; in regime I t2 <= 0 (all its terms are <= 0).

   The lanes (mul3_width_first, mul3_width_mirror, mul3_width_oppl, mul3_lane) and the interval's
   width (mul3_width, mul3_width_zero): with u = 2^-prec and prec >= 7,
     0 <= lsum (gmul n P Q) - lsum P * lsum Q <= 768 u^3 |lsum P * lsum Q|
   when the value is at least the threshold: 2^(emin + 4 prec) in every lane, and also 64 in the
   first lane (both operands of value >= 0; the proof needs it only where both second limbs are
   nonzero, to reach regime II). Below 1 the first lane's bound fails in binary64 (the tails'
   products underflow: P = Q = [0.875; -2^-1074; 0], |v| = 0.766, excess about 1.3 u^2 |v|; measured,
   experiments/upward-k/py/w3/, README section 17); between 1 and 64 it is not proved. *)
From Stdlib Require Import Reals ZArith Lia Lra List Bool.
From Flocq Require Import Core.
From Kairn Require Import Format.
From Kairn Require Upward2RealSum.
From Kairn Require Import UpwardKReal UpwardKRealInvariant UpwardKRealMul UpwardKRealGuard.
From Kairn Require Import UpwardKRealSumExcess UpwardKRealMulExcess.
Import ListNotations.
Open Scope R_scope.

Section MulExcess3.
Variable emin prec : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.

Notation fexp := (FLT_exp emin prec).
Notation format := (generic_format radix2 fexp).
Notation RU := (round radix2 fexp Zceil).
Notation two_sum_nonpos := (Upward2RealSum.two_sum_nonpos emin prec).
Notation renorm_mul := (UpwardKReal.renorm_mul emin prec).
Notation rusum_from := (UpwardKReal.rusum_from emin prec).
Notation canonical_k := (UpwardKReal.canonical_k emin prec).
Notation mul_k := (UpwardKReal.mul_k emin prec).
Notation gmul := (UpwardKReal.gmul emin prec).
Notation rchain := (UpwardKRealMulExcess.rchain emin prec).
Notation mult := UpwardKRealPasses.mult.
Notation rho := (bpow radix2 (1 - prec)).
Notation u := (bpow radix2 (- prec)).
Notation eta := (bpow radix2 emin).

Lemma mul3_net : forall a0 a1 a2 b0 b1 b2,
  mul_k [a0; a1; a2] [b0; b1; b2] =
  renorm_mul
    [RU (a0 * b0);
     fst (two_sum_nonpos (fst (two_sum_nonpos (RU (a0 * b1)) (RU (a1 * b0))))
                         (RU (a0 * b0 - RU (a0 * b0))));
     rusum_from (rchain (RU (a2 * b2)) [a2 * b1; a1 * b2; a2 * b0; a1 * b1; a0 * b2])
       [RU (a0 * b1 - RU (a0 * b1)); RU (a1 * b0 - RU (a1 * b0));
        snd (two_sum_nonpos (RU (a0 * b1)) (RU (a1 * b0)));
        snd (two_sum_nonpos (fst (two_sum_nonpos (RU (a0 * b1)) (RU (a1 * b0))))
                            (RU (a0 * b0 - RU (a0 * b0))))]] 3.
Proof. intros. reflexivity. Qed.

Notation prod_pair := (UpwardKRealMulExcess.prod_pair emin prec).
Notation prod_np := (UpwardKRealMulExcess.prod_np emin prec).
Notation tsn_spec := (UpwardKRealMulExcess.tsn_spec emin prec).
Notation rchain_err := (UpwardKRealMulExcess.rchain_err emin prec).
Notation rchain_np := (UpwardKRealMulExcess.rchain_np emin prec).
Notation rchain_fmt := (UpwardKRealMulExcess.rchain_fmt emin prec).
Notation rsum_err := (UpwardKRealMulExcess.rsum_err emin prec).
Notation rsum_np := (UpwardKRealMulExcess.rsum_np emin prec).
Notation renorm3 := (UpwardKRealMulExcess.renorm3 emin prec).
Notation RU_gen := (UpwardKRealMulExcess.RU_gen emin prec).
Notation RU_gen_abs := (UpwardKRealMulExcess.RU_gen_abs emin prec).
Notation RU_lo := (UpwardKRealMulExcess.RU_lo emin prec).
Notation RU_rel_lo := (UpwardKRealMulExcess.RU_rel_lo emin prec).
Notation mult_emin := (UpwardKRealPasses.mult_emin emin prec).
Notation RUf := (UpwardKRealPasses.RUf emin prec).
Notation RUnp := (UpwardKRealPasses.RUnp emin prec).

(* The threshold eta <= rho^4 |a0 b0| puts the head's product far above the subnormals. *)
Lemma thr3 : forall M, (7 <= prec)%Z -> eta <= rho ^ 4 * M ->
  bpow radix2 (emin + prec + 2) <= / 2 * M.
Proof.
intros M P7 T.
assert (K1 : rho ^ 4 * bpow radix2 (prec + 2) <= / 2).
{ rewrite UpwardKRealMulExcess.rho_pow_bpow, <- bpow_plus.
  apply Rle_trans with (bpow radix2 (-1)); [apply bpow_le; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia|].
  right; reflexivity. }
assert (K2 : bpow radix2 (emin + prec + 2) = eta * bpow radix2 (prec + 2))
  by (rewrite <- bpow_plus; f_equal; ring).
assert (B0 : 0 < bpow radix2 (prec + 2)) by apply bpow_gt_0.
assert (E0 : 0 < eta) by apply bpow_gt_0.
assert (M0 : 0 <= M).
{ destruct (Rle_or_lt 0 M) as [H|H]; [exact H|].
  assert (0 < rho ^ 4) by (apply pow_lt, bpow_gt_0). nra. }
rewrite K2.
apply Rle_trans with (rho ^ 4 * M * bpow radix2 (prec + 2)); [apply Rmult_le_compat_r; lra|].
replace (rho ^ 4 * M * bpow radix2 (prec + 2)) with (rho ^ 4 * bpow radix2 (prec + 2) * M) by ring.
apply Rmult_le_compat_r; lra.
Qed.

(* The core: the network of three limbs on numbers whose products by a head are <= 0. *)
Theorem mul3_core : forall a0 a1 a2 b0 b1 b2,
  format a0 -> format a1 -> format a2 -> format b0 -> format b1 -> format b2 ->
  Rabs a1 <= rho * Rabs a0 -> Rabs a2 <= rho * Rabs a1 ->
  Rabs b1 <= rho * Rabs b0 -> Rabs b2 <= rho * Rabs b1 ->
  a0 * b1 <= 0 -> a1 * b0 <= 0 -> a0 * b2 <= 0 -> a2 * b0 <= 0 ->
  ((a1 * b1 <= 0 /\ a1 * b2 <= 0 /\ a2 * b1 <= 0 /\ a2 * b2 <= 0) \/
   16 * eta <= Rabs (a0 * b1) + Rabs (a1 * b0)) ->
  eta <= rho ^ 4 * Rabs (a0 * b0) -> (7 <= prec)%Z ->
  canonical_k (mul_k [a0; a1; a2] [b0; b1; b2]) /\
  0 <= lsum (mul_k [a0; a1; a2] [b0; b1; b2]) - lsum [a0; a1; a2] * lsum [b0; b1; b2] <=
    88 * rho ^ 3 * Rabs (a0 * b0).
Proof.
intros a0 a1 a2 b0 b1 b2 Fa0 Fa1 Fa2 Fb0 Fb1 Fb2 Ga1 Ga2 Gb1 Gb2 S01 S10 S02 S20 Reg Teta P7.
assert (R0 : 0 < rho) by apply bpow_gt_0.
assert (E0 : 0 < eta) by apply bpow_gt_0.
assert (Hr := UpwardKRealMulExcess.rho_le64 prec P7).
assert (Hb := thr3 (Rabs (a0 * b0)) P7 Teta).
assert (Hv : lsum [a0; a1; a2] * lsum [b0; b1; b2] =
  a0 * b0 + a0 * b1 + a1 * b0 + a2 * b2 +
  (a2 * b1 + (a1 * b2 + (a2 * b0 + (a1 * b1 + (a0 * b2 + 0)))))) by (cbn [lsum]; ring).
rewrite Hv, mul3_net. clear Hv.
(* the magnitudes of the products *)
assert (P01 : Rabs (a0 * b1) <= rho * Rabs (a0 * b0)) by (apply pmr; exact Gb1).
assert (P10 : Rabs (a1 * b0) <= rho * Rabs (a0 * b0)) by (apply pml; exact Ga1).
assert (P02 : Rabs (a0 * b2) <= rho * Rabs (a0 * b1)) by (apply pmr; exact Gb2).
assert (P20 : Rabs (a2 * b0) <= rho * Rabs (a1 * b0)) by (apply pml; exact Ga2).
assert (P11 : Rabs (a1 * b1) <= rho * Rabs (a0 * b1)) by (apply pml; exact Ga1).
assert (P12 : Rabs (a1 * b2) <= rho * Rabs (a1 * b1)) by (apply pmr; exact Gb2).
assert (P21 : Rabs (a2 * b1) <= rho * Rabs (a1 * b1)) by (apply pml; exact Ga2).
assert (P22 : Rabs (a2 * b2) <= rho * Rabs (a2 * b1)) by (apply pmr; exact Gb2).
assert (Z00 := Rabs_pos (a0 * b0)). assert (Z01 := Rabs_pos (a0 * b1)).
assert (Z10 := Rabs_pos (a1 * b0)). assert (Z02 := Rabs_pos (a0 * b2)).
assert (Z20 := Rabs_pos (a2 * b0)). assert (Z11 := Rabs_pos (a1 * b1)).
assert (Z12 := Rabs_pos (a1 * b2)). assert (Z21 := Rabs_pos (a2 * b1)).
assert (Z22 := Rabs_pos (a2 * b2)).
(* the levels 0 and 1 *)
destruct (prod_pair a0 b0 Fa0 Fb0) as [Fp [Fe00 [Ne00 [Ae00 Dp]]]].
destruct (prod_pair a0 b1 Fa0 Fb1) as [Fm01 [Fe01 [Ne01 [Ae01 D01]]]].
destruct (prod_pair a1 b0 Fa1 Fb0) as [Fm10 [Fe10 [Ne10 [Ae10 D10]]]].
destruct (prod_np (a0 * b1) S01) as [Nm01 Am01].
destruct (prod_np (a1 * b0) S10) as [Nm10 Am10].
assert (Lm01 := RU_lo (a0 * b1) S01).
assert (Lm10 := RU_lo (a1 * b0) S10).
assert (Gp := RU_gen (a0 * b0)).
assert (Ap := RU_gen_abs (a0 * b0)).
assert (Lp : Rabs (a0 * b0) - Rabs (RU (a0 * b0)) <= RU (a0 * b0) - a0 * b0).
{ apply Rle_trans with (Rabs (a0 * b0 - RU (a0 * b0))); [apply Rabs_triang_inv|].
  rewrite Rabs_left1 by lra. lra. }
assert (Fc0 : format (RU (a2 * b2))) by apply RUf.
assert (Gc0 := RU_gen (a2 * b2)).
assert (Ac0 := RU_gen_abs (a2 * b2)).
set (p := RU (a0 * b0)) in *.
set (e00 := RU (a0 * b0 - p)) in *.
set (m01 := RU (a0 * b1)) in *.
set (e01 := RU (a0 * b1 - m01)) in *.
set (m10 := RU (a1 * b0)) in *.
set (e10 := RU (a1 * b0 - m10)) in *.
set (c0 := RU (a2 * b2)) in *.
destruct (two_sum_nonpos m01 m10) as [pa0 c1] eqn:E1.
destruct (tsn_spec m01 m10 pa0 c1 Fm01 Fm10 Nm01 Nm10 E1)
  as [X1 [Hpa0 [Fpa0 [Fc1 [Npa0 [Nc1 [Apa0 Ac1]]]]]]].
cbn [fst snd].
destruct (two_sum_nonpos pa0 e00) as [t1 c4] eqn:E2.
destruct (tsn_spec pa0 e00 t1 c4 Fpa0 Fe00 Npa0 Ne00 E2)
  as [X2 [Ht1 [Ft1 [Fc4 [Nt1 [Nc4 [At1 Ac4]]]]]]].
cbn [fst snd].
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
(* the level 2: the chain, then the sum *)
assert (Fch : format (rchain c0 [a2 * b1; a1 * b2; a2 * b0; a1 * b1; a0 * b2]))
  by (apply rchain_fmt; exact Fc0).
destruct (rchain_err [a2 * b1; a1 * b2; a2 * b0; a1 * b1; a0 * b2] c0) as [C1 [C2 C3]].
set (ch := rchain c0 [a2 * b1; a1 * b2; a2 * b0; a1 * b1; a0 * b2]) in *.
cbn [length labs lsum] in C1, C2, C3.
assert (I5 : INR 5 = 5) by (simpl; lra). rewrite I5 in C1, C3.
assert (Fl : Forall format [e01; e10; c1; c4]).
{ apply Forall_cons; [exact Fe01|]. apply Forall_cons; [exact Fe10|].
  apply Forall_cons; [exact Fc1|]. apply Forall_cons; [exact Fc4|]. apply Forall_nil. }
destruct (rsum_err [e01; e10; c1; c4] ch Fch Fl ltac:(lra)) as [T1 [T2 T3]].
assert (Ft2 : format (rusum_from ch [e01; e10; c1; c4]))
  by (cbn [UpwardKReal.rusum_from]; apply RUf).
assert (Np2 : (a1 * b1 <= 0 /\ a1 * b2 <= 0 /\ a2 * b1 <= 0 /\ a2 * b2 <= 0) ->
              rusum_from ch [e01; e10; c1; c4] <= 0).
{ intros [N11 [N12 [N21 N22]]]. apply rsum_np.
  - unfold ch. apply rchain_np; [unfold c0; apply RUnp; exact N22|].
    repeat (apply Forall_cons; [cbn beta; assumption|]). apply Forall_nil.
  - repeat (apply Forall_cons; [cbn beta; assumption|]). apply Forall_nil. }
set (t2 := rusum_from ch [e01; e10; c1; c4]) in *.
cbn [length labs lsum] in T1, T2, T3.
assert (I4 : INR 4 = 4) by (simpl; lra). rewrite I4 in T3.
(* the arithmetic *)
set (r := rho) in *.
set (y00 := Rabs (a0 * b0)) in *. set (y01 := Rabs (a0 * b1)) in *.
set (y10 := Rabs (a1 * b0)) in *. set (y02 := Rabs (a0 * b2)) in *.
set (y20 := Rabs (a2 * b0)) in *. set (y11 := Rabs (a1 * b1)) in *.
set (y12 := Rabs (a1 * b2)) in *. set (y21 := Rabs (a2 * b1)) in *.
set (y22 := Rabs (a2 * b2)) in *.
set (ae := Rabs e00) in *.
assert (Hae : ae = - e00) by (unfold ae; apply Rabs_left1; exact Ne00).
assert (K64 : forall Z, 0 <= Z -> r * Z <= / 64 * Z) by (intros Z HZ; apply Rmult_le_compat_r; lra).
assert (Rp : 0 <= r * r) by (apply Rmult_le_pos; lra).
assert (Ar1 := Rabs_pos t1). assert (Ar2 := Rabs_pos t2). assert (Arp := Rabs_pos pa0).
assert (Ae0 := Rabs_pos e00). assert (Am1 := Rabs_pos m01). assert (Am2 := Rabs_pos m10).
assert (Ach := Rabs_pos ch). assert (Apr := Rabs_pos p). assert (Ac0p := Rabs_pos c0).
assert (Q11 := K64 y11 Z11). assert (Q21 := K64 y21 Z21). assert (Q22 := K64 y22 Z22).
assert (Ry01 : 0 <= r * y01) by (apply Rmult_le_pos; lra).
assert (Ry10 : 0 <= r * y10) by (apply Rmult_le_pos; lra).
(* the chain *)
assert (HB : Rabs c0 + (y21 + (y12 + (y20 + (y11 + (y02 + 0))))) + 5 * eta <=
             204 / 100 * (r * (y01 + y10)) + 6 * eta) by lra.
assert (KB : (1 + r) ^ 5 * (Rabs c0 + (y21 + (y12 + (y20 + (y11 + (y02 + 0))))) + 5 * eta) <=
             11 / 10 * (204 / 100 * (r * (y01 + y10)) + 6 * eta)).
{ apply Rmult_le_compat; [apply pow_le; lra | lra | apply UpwardKRealMulExcess.pow5_le; exact Hr | exact HB]. }
assert (KB2 : r * 5 * ((1 + r) ^ 5 * (Rabs c0 + (y21 + (y12 + (y20 + (y11 + (y02 + 0))))) + 5 * eta)) <=
              r * 5 * (11 / 10 * (204 / 100 * (r * (y01 + y10)) + 6 * eta)))
  by (apply Rmult_le_compat_l; lra).
(* the errors summed with the chain *)
assert (KM01 : r * Rabs m01 <= r * y01) by (apply Rmult_le_compat_l; lra).
assert (KM10 : r * Rabs m10 <= r * y10) by (apply Rmult_le_compat_l; lra).
assert (KPA : r * Rabs pa0 <= r * (y01 + y10)) by (apply Rmult_le_compat_l; lra).
assert (KT1 : r * Rabs t1 <= r * (y01 + y10 + ae)) by (apply Rmult_le_compat_l; lra).
assert (HL : Rabs ch + (Rabs e01 + (Rabs e10 + (Rabs c1 + (Rabs c4 + 0)))) <=
             21 / 4 * (r * (y01 + y10)) + r * ae + 33 / 5 * eta).
{ rewrite (Rabs_left1 e01 Ne01), (Rabs_left1 e10 Ne10), (Rabs_left1 c1 Nc1), (Rabs_left1 c4 Nc4).
  lra. }
assert (KT : (1 + 2 * r) ^ 4 * (Rabs ch + (Rabs e01 + (Rabs e10 + (Rabs c1 + (Rabs c4 + 0))))) <=
             23 / 20 * (21 / 4 * (r * (y01 + y10)) + r * ae + 33 / 5 * eta)).
{ apply Rmult_le_compat; [apply pow_le; lra | | apply UpwardKRealMulExcess.pow4_le; exact Hr | exact HL].
  generalize (Rabs_pos e01) (Rabs_pos e10) (Rabs_pos c1) (Rabs_pos c4); lra. }
assert (KT2 : r * 4 * ((1 + 2 * r) ^ 4 * (Rabs ch + (Rabs e01 + (Rabs e10 + (Rabs c1 + (Rabs c4 + 0)))))) <=
              r * 4 * (23 / 20 * (21 / 4 * (r * (y01 + y10)) + r * ae + 33 / 5 * eta)))
  by (apply Rmult_le_compat_l; lra).
assert (Bt2 : Rabs t2 <= 23 / 20 * (21 / 4 * (r * (y01 + y10)) + r * ae + 33 / 5 * eta)) by lra.
(* the lower bound of |t1| *)
assert (Lt1' : 63 / 64 * (63 / 64 * (63 / 64 * (y01 + y10) - 2 * eta) + ae) <= Rabs t1).
{ assert (K1 := K64 (Rabs pa0 + ae) ltac:(lra)).
  assert (K2 := K64 (Rabs m01 + Rabs m10) ltac:(lra)).
  assert (K3 := K64 y01 Z01). assert (K4 := K64 y10 Z10). lra. }
assert (Ry : r * (y01 + y10) <= / 64 * (y01 + y10)) by (apply K64; lra).
assert (Rae : r * ae <= / 64 * ae) by (apply K64; lra).
assert (Ret : r * eta <= / 64 * eta) by (apply K64; lra).
(* renorm3's hypotheses *)
assert (H2 : t2 <= 0 \/ Rabs t2 <= Rabs t1).
{ destruct Reg as [N|QX]; [left; exact (Np2 N)|right]. lra. }
assert (Y4 : r * y00 <= / 64 * y00) by (apply K64; lra).
assert (Y5 : r * (r * y00) <= / 64 * (r * y00)) by (apply K64; apply Rmult_le_pos; lra).
assert (Y6 : r * (r * (r * y00)) <= / 64 * (r * (r * y00)))
  by (apply K64; apply Rmult_le_pos; [lra | apply Rmult_le_pos; lra]).
assert (Y7 : r * (r * (r * (r * y00))) <= / 64 * (r * (r * (r * y00))))
  by (apply K64; apply Rmult_le_pos; [lra | apply Rmult_le_pos; [lra | apply Rmult_le_pos; lra]]).
assert (KP : r * Rabs p <= / 64 * Rabs p) by (apply K64; lra).
assert (H4 : 8 * (Rabs t1 + Rabs t2) <= Rabs p) by lra.
assert (H4b : bpow radix2 (emin + prec + 2) <= Rabs p) by lra.
destruct (renorm3 p t1 t2 Fp Ft1 Ft2 Nt1 H2 H4 H4b ltac:(change (bpow radix2 (1 - prec)) with r; lra))
  as [Cz [_ [Z1 Z2]]].
change (bpow radix2 (1 - prec)) with r in Z2.
split; [exact Cz|].
(* the excess *)
assert (KR : r * r * (Rabs t1 + Rabs t2) <=
             r * r * (y01 + y10 + ae + 23 / 20 * (21 / 4 * (r * (y01 + y10)) + r * ae + 33 / 5 * eta)))
  by (apply Rmult_le_compat_l; lra).
assert (W01 : r * r * y01 <= r * r * (r * y00)) by (apply Rmult_le_compat_l; lra).
assert (W10 : r * r * y10 <= r * r * (r * y00)) by (apply Rmult_le_compat_l; lra).
assert (WE : r * r * ae <= r * r * (r * Rabs p)) by (apply Rmult_le_compat_l; lra).
assert (WP : r * r * r * Rabs p <= r * r * r * ((1 + r) * y00 + eta)).
{ apply Rmult_le_compat_l; [apply Rmult_le_pos; lra | exact Ap]. }
assert (W22 : r * y22 <= r * (r * y01)) by (apply Rmult_le_compat_l; lra).
assert (X3 : r * (r * r * (y01 + y10)) <= / 64 * (r * r * (y01 + y10)))
  by (apply K64; apply Rmult_le_pos; lra).
assert (X4 : r * (r * r * ae) <= / 64 * (r * r * ae)) by (apply K64; apply Rmult_le_pos; lra).
assert (X5 : r * (r * eta) <= / 64 * (r * eta)) by (apply K64; apply Rmult_le_pos; lra).
assert (X6 : r * (r * r * eta) <= / 64 * (r * r * eta))
  by (apply K64; apply Rmult_le_pos; [exact Rp | lra]).
assert (X7 : r * (r * r * r * eta) <= / 64 * (r * r * r * eta))
  by (apply K64; apply Rmult_le_pos; [apply Rmult_le_pos; [exact Rp | lra] | lra]).
split; lra.
Qed.

(** * From the core to the guarded product, relative to the value *)

(* A canonical list of three limbs: its limbs decrease by rho, its tails are <= 0, its value is
   within rho |a0| of its head. *)
Lemma canon3 : forall a0 a1 a2, canonical_k [a0; a1; a2] ->
  format a0 /\ format a1 /\ format a2 /\ a1 <= 0 /\ a2 <= 0 /\
  Rabs a1 <= rho * Rabs a0 /\ Rabs a2 <= rho * Rabs a1 /\ lsum [a0; a1; a2] <= a0 /\
  (1 - rho) * Rabs a0 <= Rabs (lsum [a0; a1; a2]) /\
  Rabs (lsum [a0; a1; a2]) <= (1 + rho) * Rabs a0.
Proof.
intros a0 a1 a2 C.
destruct (UpwardKRealPasses.canon_cons2 emin prec a0 a1 [a2] C) as [F0 [F1 [N01 C1]]].
destruct (UpwardKRealPasses.canon_cons2 emin prec a1 a2 [] C1) as [_ [F2 [N12 _]]].
assert (S1 := UpwardKRealPasses.unorm_np emin prec a0 a1 F0 N01).
assert (S2 := UpwardKRealPasses.unorm_np emin prec a1 a2 F1 N12).
assert (G := UpwardKRealSumExcess.canon_geo emin prec [a1; a2] a0 C).
assert (G' := UpwardKRealSumExcess.canon_geo emin prec [a2] a1 C1).
cbn [UpwardKRealSumExcess.geo] in G, G'. destruct G as [G1 _]. destruct G' as [G2 _].
destruct (UpwardKRealSumExcess.canon_head_tail emin prec a0 [a1; a2] C) as [T0 T1].
assert (H := UpwardKRealSumExcess.head_le_value emin prec a0 [a1; a2] C).
do 7 (split; [assumption|]).
split; [cbn [lsum] in T0 |- *; lra|]. split; [exact H|].
change (lsum [a0; a1; a2]) with (a0 + lsum [a1; a2]).
apply Rle_trans with (Rabs a0 + Rabs (lsum [a1; a2])); [apply Rabs_triang|].
rewrite (Rabs_left1 (lsum [a1; a2]) T0). lra.
Qed.

(* The value's magnitude against the heads' product. *)
Lemma vbounds : forall A B a b, rho <= / 64 ->
  (1 - rho) * Rabs a <= Rabs A -> Rabs A <= (1 + rho) * Rabs a ->
  (1 - rho) * Rabs b <= Rabs B -> Rabs B <= (1 + rho) * Rabs b ->
  (1 - rho) ^ 2 * Rabs (a * b) <= Rabs (A * B) /\ Rabs (A * B) <= 2 * Rabs (a * b).
Proof.
intros A B a b Hr L1 U1 L2 U2. assert (R0 : 0 < rho) by apply bpow_gt_0.
assert (Pa := Rabs_pos a). assert (Pb := Rabs_pos b).
rewrite 2!Rabs_mult. split.
- replace ((1 - rho) ^ 2 * (Rabs a * Rabs b)) with (((1 - rho) * Rabs a) * ((1 - rho) * Rabs b))
    by ring.
  apply Rmult_le_compat; [apply Rmult_le_pos; lra | apply Rmult_le_pos; lra | exact L1 | exact L2].
- apply Rle_trans with (((1 + rho) * Rabs a) * ((1 + rho) * Rabs b)).
  + apply Rmult_le_compat; [apply Rabs_pos | apply Rabs_pos | exact U1 | exact U2].
  + replace (((1 + rho) * Rabs a) * ((1 + rho) * Rabs b)) with
      ((1 + rho) * (1 + rho) * (Rabs a * Rabs b)) by ring.
    apply Rmult_le_compat_r; [apply Rmult_le_pos; lra|].
    assert (rho * rho <= / 64 * rho) by (apply Rmult_le_compat_r; lra). lra.
Qed.

(* The guarded product of three limbs, relative to its value. *)
Theorem mul3_gen : forall n a0 a1 a2 b0 b1 b2,
  format a0 -> format a1 -> format a2 -> format b0 -> format b1 -> format b2 ->
  Rabs a1 <= rho * Rabs a0 -> Rabs a2 <= rho * Rabs a1 ->
  Rabs b1 <= rho * Rabs b0 -> Rabs b2 <= rho * Rabs b1 ->
  a0 * b1 <= 0 -> a1 * b0 <= 0 -> a0 * b2 <= 0 -> a2 * b0 <= 0 ->
  ((a1 * b1 <= 0 /\ a1 * b2 <= 0 /\ a2 * b1 <= 0 /\ a2 * b2 <= 0) \/
   16 * eta <= Rabs (a0 * b1) + Rabs (a1 * b0)) ->
  (7 <= prec)%Z ->
  (1 - rho) ^ 2 * Rabs (a0 * b0) <= Rabs (lsum [a0; a1; a2] * lsum [b0; b1; b2]) ->
  Rabs (lsum [a0; a1; a2] * lsum [b0; b1; b2]) <= 2 * Rabs (a0 * b0) ->
  bpow radix2 (emin + 4 * prec) <= Rabs (lsum [a0; a1; a2] * lsum [b0; b1; b2]) ->
  canonical_k (gmul n [a0; a1; a2] [b0; b1; b2]) /\
  0 <= lsum (gmul n [a0; a1; a2] [b0; b1; b2]) - lsum [a0; a1; a2] * lsum [b0; b1; b2] <=
    768 * u ^ 3 * Rabs (lsum [a0; a1; a2] * lsum [b0; b1; b2]).
Proof.
intros n a0 a1 a2 b0 b1 b2 Fa0 Fa1 Fa2 Fb0 Fb1 Fb2 Ga1 Ga2 Gb1 Gb2 S01 S10 S02 S20 Reg P7 Vlo Vhi T.
assert (R0 : 0 < rho) by apply bpow_gt_0.
assert (E0 : 0 < eta) by apply bpow_gt_0.
assert (Hr := UpwardKRealMulExcess.rho_le64 prec P7).
assert (Teta : eta <= rho ^ 4 * Rabs (a0 * b0)).
{ assert (K : rho ^ 4 * bpow radix2 (emin + 4 * prec) = 16 * eta).
  { rewrite UpwardKRealMulExcess.rho_pow_bpow, <- bpow_plus.
    change (Z.of_nat 4) with 4%Z.
    replace (4 * (1 - prec) + (emin + 4 * prec))%Z with (emin + 4)%Z by ring.
    rewrite bpow_plus. change (bpow radix2 4) with 16. ring. }
  assert (P4 : 0 <= rho ^ 4) by (apply pow_le; lra).
  assert (K2 : rho ^ 4 * bpow radix2 (emin + 4 * prec) <=
               rho ^ 4 * Rabs (lsum [a0; a1; a2] * lsum [b0; b1; b2]))
    by (apply Rmult_le_compat_l; [exact P4 | exact T]).
  assert (K3 : rho ^ 4 * Rabs (lsum [a0; a1; a2] * lsum [b0; b1; b2]) <=
               rho ^ 4 * (2 * Rabs (a0 * b0))) by (apply Rmult_le_compat_l; [exact P4 | exact Vhi]).
  lra. }
destruct (mul3_core a0 a1 a2 b0 b1 b2 Fa0 Fa1 Fa2 Fb0 Fb1 Fb2 Ga1 Ga2 Gb1 Gb2 S01 S10 S02 S20
            Reg Teta P7) as [C [B1 B2]].
unfold UpwardKReal.gmul. rewrite (UpwardKRealGuard.safe_n_canonical emin prec n _ C).
split; [exact C|]. split; [exact B1|].
apply Rle_trans with (1 := B2).
rewrite (UpwardKRealMulExcess.rho_eq prec).
assert (U0 : 0 <= u ^ 3) by (apply pow_le; apply Rlt_le, bpow_gt_0).
assert (KM : Rabs (a0 * b0) <= 32 / 31 * Rabs (lsum [a0; a1; a2] * lsum [b0; b1; b2])).
{ assert (K64 : rho * Rabs (a0 * b0) <= / 64 * Rabs (a0 * b0))
    by (apply Rmult_le_compat_r; [apply Rabs_pos | lra]).
  assert (0 <= rho * (rho * Rabs (a0 * b0)))
    by (apply Rmult_le_pos; [lra | apply Rmult_le_pos; [lra | apply Rabs_pos]]).
  lra. }
replace (88 * (2 * u) ^ 3 * Rabs (a0 * b0)) with (704 * (u ^ 3 * Rabs (a0 * b0))) by ring.
replace (768 * u ^ 3 * Rabs (lsum [a0; a1; a2] * lsum [b0; b1; b2])) with
  (768 * (u ^ 3 * Rabs (lsum [a0; a1; a2] * lsum [b0; b1; b2]))) by ring.
assert (u ^ 3 * Rabs (a0 * b0) <=
        u ^ 3 * (32 / 31 * Rabs (lsum [a0; a1; a2] * lsum [b0; b1; b2])))
  by (apply Rmult_le_compat_l; assumption).
assert (0 <= u ^ 3 * Rabs (lsum [a0; a1; a2] * lsum [b0; b1; b2]))
  by (apply Rmult_le_pos; [exact U0 | apply Rabs_pos]).
lra.
Qed.

(** * The lanes of the interval product *)

(* The lanes: both operands of value >= 0 (the first lane); or one operand canonical of value
   <= 0 and the other the negation of such a list, in either order (the mirror lanes): every
   product other than the heads' is then <= 0. *)
Definition lane3 (P Q : list R) : Prop :=
  length P = 3%nat /\ length Q = 3%nat /\
  ((canonical_k P /\ canonical_k Q /\ 0 <= lsum P /\ 0 <= lsum Q) \/
   (exists Y, Q = map Ropp Y /\ canonical_k P /\ canonical_k Y /\ lsum P <= 0 /\ lsum Y <= 0) \/
   (exists X, P = map Ropp X /\ canonical_k X /\ canonical_k Q /\ lsum X <= 0 /\ lsum Q <= 0)).

Lemma mul_np : forall x y, 0 <= x -> y <= 0 -> x * y <= 0.
Proof. intros x y H1 H2. assert (0 <= x * - y) by (apply Rmult_le_pos; lra). lra. Qed.

Lemma mul_pn : forall x y, x <= 0 -> 0 <= y -> x * y <= 0.
Proof. intros x y H1 H2. rewrite Rmult_comm. now apply mul_np. Qed.

Lemma len3 : forall (P : list R), length P = 3%nat -> exists a0 a1 a2, P = [a0; a1; a2].
Proof.
intros [|a0 [|a1 [|a2 [|a3 P]]]] H; cbn [length] in H; try lia. now exists a0, a1, a2.
Qed.

(* The first lane: the threshold is 64 where both operands have a nonzero second limb (their
   products by a head then exceed 16 eta), and 2^(emin + 4 prec) everywhere. *)
Theorem mul3_width_first : forall n P Q, canonical_k P -> canonical_k Q ->
  length P = 3%nat -> length Q = 3%nat -> 0 <= lsum P -> 0 <= lsum Q -> (7 <= prec)%Z ->
  64 <= Rabs (lsum P * lsum Q) -> bpow radix2 (emin + 4 * prec) <= Rabs (lsum P * lsum Q) ->
  canonical_k (gmul n P Q) /\
  0 <= lsum (gmul n P Q) - lsum P * lsum Q <= 768 * u ^ 3 * Rabs (lsum P * lsum Q).
Proof.
intros n P Q CP CQ LP LQ VP VQ P7 T64 T.
destruct (len3 P LP) as [a0 [a1 [a2 HP]]]. destruct (len3 Q LQ) as [b0 [b1 [b2 HQ]]]. subst P Q.
assert (R0 : 0 < rho) by apply bpow_gt_0.
assert (E0 : 0 < eta) by apply bpow_gt_0.
assert (Hr := UpwardKRealMulExcess.rho_le64 prec P7).
destruct (canon3 a0 a1 a2 CP) as [Fa0 [Fa1 [Fa2 [Na1 [Na2 [Ga1 [Ga2 [Ua [La Ha]]]]]]]]].
destruct (canon3 b0 b1 b2 CQ) as [Fb0 [Fb1 [Fb2 [Nb1 [Nb2 [Gb1 [Gb2 [Ub [Lb Hb]]]]]]]]].
assert (A0 : 0 <= a0) by lra. assert (B0 : 0 <= b0) by lra.
destruct (vbounds (lsum [a0; a1; a2]) (lsum [b0; b1; b2]) a0 b0 Hr La Ha Lb Hb) as [Vlo Vhi].
apply mul3_gen; try assumption.
- now apply mul_np.
- now apply mul_pn.
- now apply mul_np.
- now apply mul_pn.
- destruct (Req_dec a1 0) as [Z1|Z1].
  + assert (Z2 : a2 = 0).
    { rewrite Z1, Rabs_R0, Rmult_0_r in Ga2.
      generalize (Rle_abs a2) (Rle_abs (- a2)). rewrite Rabs_Ropp. lra. }
    left. rewrite Z1, Z2. repeat split; lra.
  + destruct (Req_dec b1 0) as [W1|W1].
    * assert (W2 : b2 = 0).
      { rewrite W1, Rabs_R0, Rmult_0_r in Gb2.
        generalize (Rle_abs b2) (Rle_abs (- b2)). rewrite Rabs_Ropp. lra. }
      left. rewrite W1, W2. repeat split; lra.
    * right.
      assert (E1 := UpwardKRealMulExcess.fmt_nz_ge emin prec a1 Fa1 Z1).
      assert (E2 := UpwardKRealMulExcess.fmt_nz_ge emin prec b1 Fb1 W1).
      assert (M64 : 64 <= a0 * b0).
      { apply Rle_trans with (1 := T64). rewrite Rabs_right by (apply Rle_ge, Rmult_le_pos; assumption).
        apply Rmult_le_compat; assumption. }
      assert (S16 : 16 <= a0 + b0).
      { destruct (Rle_or_lt 16 (a0 + b0)) as [K|K]; [exact K|].
        assert (K1 : (a0 + b0) * (a0 + b0) < 16 * 16) by (apply Rmult_le_0_lt_compat; lra).
        assert (K2 := Rle_0_sqr (a0 - b0)). unfold Rsqr in K2. lra. }
      rewrite 2!Rabs_mult, (Rabs_right a0), (Rabs_right b0) by lra.
      assert (a0 * eta <= a0 * Rabs b1) by (apply Rmult_le_compat_l; assumption).
      assert (eta * b0 <= Rabs a1 * b0) by (apply Rmult_le_compat_r; assumption).
      assert (16 * eta <= (a0 + b0) * eta) by (apply Rmult_le_compat_r; lra).
      lra.
Qed.

(* The negation of a canonical list of three limbs: the same magnitudes, the signs reversed. *)
Lemma canon3_opp : forall y0 y1 y2, canonical_k [y0; y1; y2] ->
  format (- y0) /\ format (- y1) /\ format (- y2) /\ 0 <= - y1 /\ 0 <= - y2 /\
  Rabs (- y1) <= rho * Rabs (- y0) /\ Rabs (- y2) <= rho * Rabs (- y1) /\
  (1 - rho) * Rabs (- y0) <= Rabs (lsum [- y0; - y1; - y2]) /\
  Rabs (lsum [- y0; - y1; - y2]) <= (1 + rho) * Rabs (- y0).
Proof.
intros y0 y1 y2 C.
destruct (canon3 y0 y1 y2 C) as [F0 [F1 [F2 [N1 [N2 [G1 [G2 [_ [L H]]]]]]]]].
assert (E : lsum [- y0; - y1; - y2] = - lsum [y0; y1; y2]) by (cbn [lsum]; ring).
rewrite E, !Rabs_Ropp.
split; [now apply generic_format_opp|]. split; [now apply generic_format_opp|].
split; [now apply generic_format_opp|]. lra.
Qed.

(* The mirror lane: P canonical of value <= 0 times the negation of Y, canonical of value <= 0. *)
Theorem mul3_width_mirror : forall n P Y, canonical_k P -> canonical_k Y ->
  length P = 3%nat -> length Y = 3%nat -> lsum P <= 0 -> lsum Y <= 0 -> (7 <= prec)%Z ->
  bpow radix2 (emin + 4 * prec) <= Rabs (lsum P * lsum (map Ropp Y)) ->
  canonical_k (gmul n P (map Ropp Y)) /\
  0 <= lsum (gmul n P (map Ropp Y)) - lsum P * lsum (map Ropp Y) <=
    768 * u ^ 3 * Rabs (lsum P * lsum (map Ropp Y)).
Proof.
intros n P Y CP CY LP LY VP VY P7 T.
destruct (len3 P LP) as [a0 [a1 [a2 HP]]]. destruct (len3 Y LY) as [y0 [y1 [y2 HY]]]. subst P Y.
cbn [map] in T |- *.
assert (Hr := UpwardKRealMulExcess.rho_le64 prec P7).
destruct (canon3 a0 a1 a2 CP) as [Fa0 [Fa1 [Fa2 [Na1 [Na2 [Ga1 [Ga2 [_ [La Ha]]]]]]]]].
destruct (canon3_opp y0 y1 y2 CY) as [Fb0 [Fb1 [Fb2 [Pb1 [Pb2 [Gb1 [Gb2 [Lb Hb]]]]]]]].
assert (A0 : a0 <= 0)
  by (apply (proj2 (proj1 (UpwardKRealInvariant.head_sign emin prec a0 [a1; a2] CP))); exact VP).
assert (B0 : 0 <= - y0).
{ assert (y0 <= 0) by
    (apply (proj2 (proj1 (UpwardKRealInvariant.head_sign emin prec y0 [y1; y2] CY))); exact VY).
  lra. }
destruct (vbounds _ _ a0 (- y0) Hr La Ha Lb Hb) as [Vlo Vhi].
apply (mul3_gen n a0 a1 a2 (- y0) (- y1) (- y2) Fa0 Fa1 Fa2 Fb0 Fb1 Fb2 Ga1 Ga2 Gb1 Gb2
         (mul_pn _ _ A0 Pb1) (mul_pn _ _ Na1 B0) (mul_pn _ _ A0 Pb2) (mul_pn _ _ Na2 B0)
         (or_introl (conj (mul_pn _ _ Na1 Pb1) (conj (mul_pn _ _ Na1 Pb2)
            (conj (mul_pn _ _ Na2 Pb1) (mul_pn _ _ Na2 Pb2)))))
         P7 Vlo Vhi T).
Qed.

(* The other mirror lane: the negation of X, canonical of value <= 0, times Q, canonical of
   value <= 0. *)
Theorem mul3_width_oppl : forall n X Q, canonical_k X -> canonical_k Q ->
  length X = 3%nat -> length Q = 3%nat -> lsum X <= 0 -> lsum Q <= 0 -> (7 <= prec)%Z ->
  bpow radix2 (emin + 4 * prec) <= Rabs (lsum (map Ropp X) * lsum Q) ->
  canonical_k (gmul n (map Ropp X) Q) /\
  0 <= lsum (gmul n (map Ropp X) Q) - lsum (map Ropp X) * lsum Q <=
    768 * u ^ 3 * Rabs (lsum (map Ropp X) * lsum Q).
Proof.
intros n X Q CX CQ LX LQ VX VQ P7 T.
destruct (len3 X LX) as [x0 [x1 [x2 HX]]]. destruct (len3 Q LQ) as [b0 [b1 [b2 HQ]]]. subst X Q.
cbn [map] in T |- *.
assert (Hr := UpwardKRealMulExcess.rho_le64 prec P7).
destruct (canon3_opp x0 x1 x2 CX) as [Fa0 [Fa1 [Fa2 [Pa1 [Pa2 [Ga1 [Ga2 [La Ha]]]]]]]].
destruct (canon3 b0 b1 b2 CQ) as [Fb0 [Fb1 [Fb2 [Nb1 [Nb2 [Gb1 [Gb2 [_ [Lb Hb]]]]]]]]].
assert (B0 : b0 <= 0)
  by (apply (proj2 (proj1 (UpwardKRealInvariant.head_sign emin prec b0 [b1; b2] CQ))); exact VQ).
assert (A0 : 0 <= - x0).
{ assert (x0 <= 0) by
    (apply (proj2 (proj1 (UpwardKRealInvariant.head_sign emin prec x0 [x1; x2] CX))); exact VX).
  lra. }
destruct (vbounds _ _ (- x0) b0 Hr La Ha Lb Hb) as [Vlo Vhi].
apply (mul3_gen n (- x0) (- x1) (- x2) b0 b1 b2 Fa0 Fa1 Fa2 Fb0 Fb1 Fb2 Ga1 Ga2 Gb1 Gb2
         (mul_np _ _ A0 Nb1) (mul_np _ _ Pa1 B0) (mul_np _ _ A0 Nb2) (mul_np _ _ Pa2 B0)
         (or_introl (conj (mul_np _ _ Pa1 Nb1) (conj (mul_np _ _ Pa1 Nb2)
            (conj (mul_np _ _ Pa2 Nb1) (mul_np _ _ Pa2 Nb2)))))
         P7 Vlo Vhi T).
Qed.

(* Every lane, above the threshold max(64, 2^(emin + 4 prec)). *)
Theorem mul3_lane : forall n P Q, lane3 P Q -> (7 <= prec)%Z ->
  64 <= Rabs (lsum P * lsum Q) -> bpow radix2 (emin + 4 * prec) <= Rabs (lsum P * lsum Q) ->
  canonical_k (gmul n P Q) /\
  0 <= lsum (gmul n P Q) - lsum P * lsum Q <= 768 * u ^ 3 * Rabs (lsum P * lsum Q).
Proof.
intros n P Q [LP [LQ [[CP [CQ [VP VQ]]] | [[Y [HQ [CP [CY [VP VY]]]]] | [X [HP [CX [CQ [VX VQ]]]]]]]]]
  P7 T64 T.
- now apply mul3_width_first.
- subst Q. rewrite length_map in LQ. now apply mul3_width_mirror.
- subst P. rewrite length_map in LP. now apply mul3_width_oppl.
Qed.

(** * The interval's width *)

(* The upper bound and the negated lower bound, each computed by a lane: the computed interval is
   wider than the exact one by at most 768 u^3 times the sum of the magnitudes of the two exact
   bounds. *)
Corollary mul3_width : forall n Ph Qh Pl Ql, lane3 Ph Qh -> lane3 Pl Ql -> (7 <= prec)%Z ->
  64 <= Rabs (lsum Ph * lsum Qh) -> bpow radix2 (emin + 4 * prec) <= Rabs (lsum Ph * lsum Qh) ->
  64 <= Rabs (lsum Pl * lsum Ql) -> bpow radix2 (emin + 4 * prec) <= Rabs (lsum Pl * lsum Ql) ->
  0 <= (lsum (gmul n Ph Qh) + lsum (gmul n Pl Ql)) - (lsum Ph * lsum Qh + lsum Pl * lsum Ql) <=
    768 * u ^ 3 * (Rabs (lsum Ph * lsum Qh) + Rabs (lsum Pl * lsum Ql)).
Proof.
intros n Ph Qh Pl Ql Lh Ll P7 T1 T2 T3 T4.
destruct (mul3_lane n Ph Qh Lh P7 T1 T2) as [_ [A1 A2]].
destruct (mul3_lane n Pl Ql Ll P7 T3 T4) as [_ [B1 B2]].
split; lra.
Qed.

(* Both operands contain zero: a bound is the greater of two guarded candidates (lexmax_sel), each
   computed by a lane; when both candidates' exact values are above the threshold, the bound
   exceeds the greater exact value by at most 768 u^3 times the greater magnitude. *)
Corollary mul3_width_zero : forall n P Q P' Q', lane3 P Q -> lane3 P' Q' -> (7 <= prec)%Z ->
  64 <= Rabs (lsum P * lsum Q) -> bpow radix2 (emin + 4 * prec) <= Rabs (lsum P * lsum Q) ->
  64 <= Rabs (lsum P' * lsum Q') -> bpow radix2 (emin + 4 * prec) <= Rabs (lsum P' * lsum Q') ->
  canonical_k (UpwardKReal.lexmax_sel (gmul n P Q) (gmul n P' Q')) /\
  0 <= lsum (UpwardKReal.lexmax_sel (gmul n P Q) (gmul n P' Q')) -
       Rmax (lsum P * lsum Q) (lsum P' * lsum Q') <=
    768 * u ^ 3 * Rmax (Rabs (lsum P * lsum Q)) (Rabs (lsum P' * lsum Q')).
Proof.
intros n P Q P' Q' L L' P7 T1 T2 T3 T4.
destruct (mul3_lane n P Q L P7 T1 T2) as [C1 [A1 A2]].
destruct (mul3_lane n P' Q' L' P7 T3 T4) as [C2 [B1 B2]].
destruct L as [LP [LQ _]]. destruct L' as [LP' [LQ' _]].
destruct (UpwardKRealGuard.gmul_correct emin prec n P Q ltac:(lia)) as [_ [_ N1]].
destruct (UpwardKRealGuard.gmul_correct emin prec n P' Q' ltac:(lia)) as [_ [_ N2]].
destruct (UpwardKRealInvariant.lexmax_sel_value emin prec _ _ C1 C2 ltac:(lia)) as [C [V _]].
split; [exact C|]. rewrite V.
assert (U0 : 0 <= u ^ 3) by (apply pow_le; apply Rlt_le, bpow_gt_0).
assert (M1 : u ^ 3 * Rabs (lsum P * lsum Q) <=
             u ^ 3 * Rmax (Rabs (lsum P * lsum Q)) (Rabs (lsum P' * lsum Q')))
  by (apply Rmult_le_compat_l; [exact U0 | apply Rmax_l]).
assert (M2 : u ^ 3 * Rabs (lsum P' * lsum Q') <=
             u ^ 3 * Rmax (Rabs (lsum P * lsum Q)) (Rabs (lsum P' * lsum Q')))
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

End MulExcess3.

