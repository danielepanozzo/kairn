(* Round-up expansions of k limbs in the real model: the excess of the product, the blocks and the
   renormalizations of three and four limbs (docs/developer/design/upward-k.md, "The product").
   Model and definitions: UpwardKReal.v; the product's network: UpwardKRealMul.v; the excess of
   the sum, whose lemmas are used here: UpwardKRealSumExcess.v. The networks of three and four
   limbs and the bounds: UpwardKRealMulExcess3.v and UpwardKRealMulExcess4.v.

   Every rounding of the product's network is one rounding upward RU of its exact result; its
   excess is the rounded result minus the exact one, at least 0. Proved here, with
   u = 2^-prec, rho = 2u, eta = 2^emin:
   - prod_pair: a product and its error, m = RU(a b), e = RU(a b - m), exceed a b by at most
     4 eta (nothing when |a b| >= 2^(emin + 2 prec - 1), Flocq's mult_error_FLT), with e <= 0 and
     |e| <= rho |m|;
   - ts_spec, tsn_spec, ts3_spec: two_sum exceeds a + b by at most rho times its error, which is
     at most rho times the sum; two_sum_nonpos of two numbers <= 0 is exact; two_sum3_any(a, b),
     with a <= 0 and b <= 0 or |b| <= |a|, is s = RU(a + b), y = RU(a + b - s),
     k = RU(a + b - s - y), its excess at most rho |k| <= rho^2 |y| <= rho^3 |s|;
   - top_exact: fast_two_sum(p, V) is exact when V <= 0 and |V| <= |p|;
   - rchain_err, rsum_err: the chain of fused operations and the sums rounded up from the left
     (any signs), their excess and the magnitude of their result;
   - renorm3, renorm4: the product's renormalization of [p; t1; t2] and [p; t1; t2; t3] is
     CANONICAL and exceeds p + t1 + t2 (+ t3) by at most 2 rho^2 (|t1| + |t2|), and by at most
     2 rho^2 (|t2| + |t3|) + 3 rho^3 |t1|, when t1 <= 0, |p| >= 8 (|t1| + |t2| + |t3|),
     |p| >= 2^(emin + prec + 2), and the lower terms are <= 0 or small against t1 (the
     hypotheses are stated exactly below). Canonical, the result is kept as it is by the guard
     (UpwardKRealGuard.safe_n_canonical): gmul n = mul_k for every n.
   The renormalization at four limbs: (v1, w) = two_sum(t2, t3), (V, y, k) = two_sum3_any(t1, v1),
   (z0, w1) = fast_two_sum(p, V), then two_sum_nonpos on [w1; y; k; w]. Its pairs are
   upper-normalized because w1 is a multiple of ulp(V), y of ulp(RU(k + w)) (y and t1 + v1 - V
   are multiples of ulp(v1), and |k| <= ulp(y), |w| <= ulp(v1)), so that between the exact sums
   and the computed heads there is no number of F (UpwardKRealPasses.RU_window, RU_window_big).
   Every intermediate claim was checked first on the experiment's exact model,
   experiments/upward-k/py/w3/ (README section 17). *)
From Stdlib Require Import Reals ZArith Lia Lra List Bool.
From Flocq Require Import Core Mult_error.
From Kairn Require Import Format.
From Kairn Require Upward2RealSum.
From Kairn Require Import UpwardKReal UpwardKRealSum UpwardKRealInvariant UpwardKRealMul UpwardKRealGuard.
From Kairn Require Import UpwardKRealPasses UpwardKRealPassesNet UpwardKRealSumExcess.
Import ListNotations.
Open Scope R_scope.

Section MulExcess.
Variable emin prec : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.

Notation fexp := (FLT_exp emin prec).
Notation format := (generic_format radix2 fexp).
Notation RU := (round radix2 fexp Zceil).
Notation two_sum := (Upward2RealSum.two_sum emin prec).
Notation fast_two_sum := (Upward2RealSum.fast_two_sum emin prec).
Notation two_sum_nonpos := (Upward2RealSum.two_sum_nonpos emin prec).
Notation add_up := (Upward2RealSum.add_up emin prec).
Notation sub_up := (Upward2RealSum.sub_up emin prec).
Notation two_sum3 := (UpwardKReal.two_sum3 emin prec).
Notation two_sum3_any := (UpwardKReal.two_sum3_any emin prec).
Notation renorm := (UpwardKReal.renorm emin prec).
Notation renorm_mul := (UpwardKReal.renorm_mul emin prec).
Notation rusum_from := (UpwardKReal.rusum_from emin prec).
Notation canonical_k := (UpwardKReal.canonical_k emin prec).
Notation unorm := (Upward2RealSum.upper_normalized emin prec).
Notation mult := UpwardKRealPasses.mult.
Notation qe := (UpwardKRealPasses.qe emin prec).
Notation rho := (bpow radix2 (1 - prec)).
Notation u := (bpow radix2 (- prec)).
Notation eta := (bpow radix2 emin).

Notation RUf := (UpwardKRealPasses.RUf emin prec).
Notation RUge := (UpwardKRealPasses.RUge emin prec).
Notation RUleast := (UpwardKRealPasses.RUleast emin prec).
Notation RUid := (UpwardKRealPasses.RUid emin prec).
Notation RUle := (UpwardKRealPasses.RUle emin prec).
Notation RUnp := (UpwardKRealPasses.RUnp emin prec).
Notation RU_gap := (UpwardKRealPasses.RU_gap emin prec).
Notation qe_ge := (UpwardKRealPasses.qe_ge emin prec).
Notation qe_le := (UpwardKRealPasses.qe_le emin prec).
Notation qe_lt_p := (UpwardKRealPasses.qe_lt_p emin prec).
Notation qe_normal := (UpwardKRealPasses.qe_normal emin prec).
Notation mult_qe := (UpwardKRealPasses.mult_qe emin prec).
Notation mult_self := (UpwardKRealPasses.mult_self emin prec).
Notation mult_emin := (UpwardKRealPasses.mult_emin emin prec).
Notation RU_mult := (UpwardKRealPasses.RU_mult emin prec).
Notation mult_add := UpwardKRealPasses.mult_add.
Notation mult_sub := UpwardKRealPasses.mult_sub.
Notation mult_le := UpwardKRealPasses.mult_le.
Notation mult_gap := UpwardKRealPasses.mult_gap.
Notation err_rel := (UpwardKRealSumExcess.err_rel emin prec).
Notation RU_rel := (UpwardKRealSumExcess.RU_rel emin prec).

(** * Rounding upward: the bounds used below *)

Lemma Hprec : (0 < prec)%Z.
Proof. exact prec_gt_0_. Qed.

Lemma rho_gt0 : 0 < rho.
Proof. apply bpow_gt_0. Qed.

Lemma eta_gt0 : 0 < eta.
Proof. apply bpow_gt_0. Qed.

Lemma rho_le1 : rho <= 1.
Proof.
assert (Hp := Hprec). apply Rle_trans with (bpow radix2 0); [apply bpow_le; lia | right; reflexivity].
Qed.

Lemma rho_eq : rho = 2 * u.
Proof. replace (1 - prec)%Z with (1 + - prec)%Z by ring. rewrite bpow_plus. reflexivity. Qed.

Lemma bpow_S1 : forall e, bpow radix2 (e + 1) = 2 * bpow radix2 e.
Proof. intros e. rewrite bpow_plus. change (bpow radix2 1) with 2. ring. Qed.

Lemma RU_np_abs : forall x, x <= 0 -> Rabs (RU x) <= Rabs x.
Proof.
intros x H. assert (G := RUge x). assert (N := RUnp x H).
rewrite 2!Rabs_left1 by lra. lra.
Qed.

Lemma RU_gen : forall x, 0 <= RU x - x <= eta + rho * Rabs x.
Proof.
intros x. rewrite rho_eq. generalize (Upward2RealSum.gap_bound emin prec x). lra.
Qed.

Lemma RU_gen_abs : forall x, Rabs (RU x) <= (1 + rho) * Rabs x + eta.
Proof.
intros x. destruct (RU_gen x) as [A B].
assert (T : Rabs (RU x) <= Rabs x + (RU x - x)).
{ replace (RU x) with (x + (RU x - x)) at 1 by ring.
  apply Rle_trans with (Rabs x + Rabs (RU x - x)); [apply Rabs_triang|].
  rewrite (Rabs_pos_eq (RU x - x)) by lra. lra. }
lra.
Qed.

(* For z a multiple of eta (a sum of numbers of F): |RU z| <= (1 + 2 rho) |z|. *)
Lemma RU_m_abs : forall z, mult emin z -> rho <= / 2 -> Rabs (RU z) <= (1 + 2 * rho) * Rabs z.
Proof.
intros z Mz Hr. destruct (RU_rel z Mz) as [A B]. assert (R0 := rho_gt0).
destruct (Rle_or_lt 0 z) as [Hz|Hz].
- assert (G : 0 <= RU z) by (generalize (RUge z); lra).
  rewrite (Rabs_pos_eq z Hz). rewrite (Rabs_pos_eq (RU z) G) in *.
  assert (K : RU z * (1 - rho) <= z) by lra.
  assert (K2 : 0 <= RU z * (rho * (1 - 2 * rho))).
  { apply Rmult_le_pos; [exact G | apply Rmult_le_pos; lra]. }
  assert (K3 : (1 + 2 * rho) * (RU z * (1 - rho)) <= (1 + 2 * rho) * z).
  { apply Rmult_le_compat_l; lra. }
  lra.
- rewrite (Rabs_left z Hz). assert (N := RUnp z ltac:(lra)). rewrite Rabs_left1 by exact N.
  generalize (RUge z). nra.
Qed.

(* A number of F other than 0 is at least eta in magnitude. *)
Lemma fmt_nz_ge : forall x, format x -> x <> 0 -> eta <= Rabs x.
Proof.
intros x Fx Hx. destruct (Rle_or_lt eta (Rabs x)) as [H|H]; [exact H|]. exfalso.
assert (M := mult_emin x Fx). assert (E0 := eta_gt0).
destruct (Rle_or_lt 0 x) as [P|P].
- rewrite Rabs_pos_eq in H by exact P.
  apply (mult_gap emin eta x); [exists 1%Z; ring | exact M | | exact H].
  assert (0 < x) by (destruct P as [P|P]; [exact P | now subst]). lra.
- rewrite Rabs_left in H by exact P.
  apply (mult_gap emin 0 x); [apply UpwardKRealPasses.mult_0 | exact M | lra | exact P].
Qed.

Lemma mult_fmt_sum : forall l, Forall format l -> mult emin (lsum l).
Proof. exact (UpwardKRealSumExcess.lsum_mult emin prec). Qed.

(** * A product and its error *)

Lemma prod_pair : forall a b, format a -> format b ->
  format (RU (a * b)) /\ format (RU (a * b - RU (a * b))) /\
  RU (a * b - RU (a * b)) <= 0 /\ - RU (a * b - RU (a * b)) <= rho * Rabs (RU (a * b)) /\
  0 <= RU (a * b) + RU (a * b - RU (a * b)) - a * b <= 4 * eta.
Proof.
intros a b Fa Fb.
set (m := RU (a * b)). set (e := RU (a * b - m)).
assert (Gm : a * b <= m) by apply RUge.
assert (Ge : a * b - m <= e) by apply RUge.
assert (Ne : e <= 0) by (apply RUnp; lra).
assert (Gap : m - bpow radix2 (qe m) < a * b) by apply RU_gap.
assert (E0 := eta_gt0). assert (R0 := rho_gt0). assert (R1 := rho_le1).
split; [apply RUf|]. split; [apply RUf|]. split; [exact Ne|]. split.
- apply err_rel; [apply mult_emin, RUf | lra | exact Ne].
- split; [lra|].
  destruct (Rle_or_lt (bpow radix2 (emin + 2 * prec - 1)) (Rabs (a * b))) as [Big|Small].
  + assert (F : format (m - a * b)).
    { apply (mult_error_FLT radix2 emin prec Zceil a b Fa Fb). intros _. exact Big. }
    assert (E : e = a * b - m).
    { unfold e. apply RUid. replace (a * b - m) with (- (m - a * b)) by ring.
      now apply generic_format_opp. }
    lra.
  + destruct (RU_gen (a * b)) as [_ G1]. fold m in G1.
    destruct (RU_gen (a * b - m)) as [_ G2]. fold e in G2.
    rewrite Rabs_left1 in G2 by lra.
    assert (K : rho * bpow radix2 (emin + 2 * prec - 1) = bpow radix2 (emin + prec)).
    { rewrite <- bpow_plus. f_equal. ring. }
    assert (K2 : rho * bpow radix2 (emin + prec) = 2 * eta).
    { rewrite <- bpow_plus. replace (1 - prec + (emin + prec))%Z with (emin + 1)%Z by ring.
      apply bpow_S1. }
    assert (S1 : rho * Rabs (a * b) <= bpow radix2 (emin + prec)).
    { rewrite <- K. apply Rmult_le_compat_l; lra. }
    assert (S2 : rho * (- (a * b - m)) <= rho * (eta + bpow radix2 (emin + prec))).
    { apply Rmult_le_compat_l; lra. }
    assert (S3 : rho * eta <= eta) by (rewrite <- (Rmult_1_l eta) at 2; apply Rmult_le_compat_r; lra).
    lra.
Qed.

(* A product <= 0 rounds up to a number <= 0 of magnitude at most its own. *)
Lemma prod_np : forall x, x <= 0 -> RU x <= 0 /\ Rabs (RU x) <= Rabs x.
Proof. intros x H. split; [now apply RUnp | now apply RU_np_abs]. Qed.

(** * two_sum, two_sum_nonpos, two_sum3_any, the top fast_two_sum *)

Lemma ts_spec : forall a b s t, format a -> format b -> two_sum a b = (s, t) ->
  s = RU (a + b) /\ t = RU (a + b - s) /\ format s /\ format t /\ t <= 0 /\
  - t <= rho * Rabs s /\ - bpow radix2 (qe s) < t /\ 0 <= s + t - (a + b) <= rho * (- t).
Proof.
intros a b s t Fa Fb E.
destruct (Upward2RealSum.two_sum_spec emin prec a b s t Fa Fb E) as [Hs Ht].
assert (Fs : format s) by (rewrite Hs; apply RUf).
assert (Ft : format t) by (rewrite Ht; apply RUf).
assert (G1 : a + b <= s) by (rewrite Hs; apply RUge).
assert (Gap : s - bpow radix2 (qe s) < a + b) by (rewrite Hs; apply RU_gap).
assert (G2 : a + b - s <= t) by (rewrite Ht; apply RUge).
assert (N : t <= 0) by (rewrite Ht; apply RUnp; lra).
assert (Mz : mult emin (a + b - s)).
{ apply mult_sub; [apply mult_add|]; apply mult_emin; assumption. }
destruct (RU_rel (a + b - s) Mz) as [R1 R2]. rewrite <- Ht in R1, R2.
rewrite Rabs_left1 in R2 by exact N.
split; [exact Hs|]. split; [exact Ht|]. split; [exact Fs|]. split; [exact Ft|].
split; [exact N|]. split; [apply err_rel; [apply mult_emin; exact Ft | lra | exact N]|].
split; [lra|]. lra.
Qed.

Lemma tsn_spec : forall a b s t, format a -> format b -> a <= 0 -> b <= 0 ->
  two_sum_nonpos a b = (s, t) ->
  s + t = a + b /\ s = RU (a + b) /\ format s /\ format t /\ s <= 0 /\ t <= 0 /\
  Rabs s <= Rabs a + Rabs b /\ - t <= rho * Rabs s.
Proof.
intros a b s t Fa Fb Na Nb E.
destruct (UpwardKRealSumExcess.tsn_pair emin prec a b Fa Fb Na Nb) as [X [F1 [F2 [N1 [N2 [A1 A2]]]]]].
rewrite E in X, F1, F2, N1, N2, A1, A2. cbn [fst snd] in *.
assert (Hs := Upward2RealSum.two_sum_nonpos_fst emin prec a b). rewrite E in Hs. cbn [fst] in Hs.
rewrite Rabs_left1 in A2 by exact N2.
repeat split; assumption.
Qed.

(* two_sum3 of two numbers <= 0, the greater magnitude first, is exact: its error is in F. *)
Lemma ts3_np : forall a b, format a -> format b -> a <= 0 -> b <= 0 -> Rabs b <= Rabs a ->
  two_sum3 a b = (RU (a + b), a + b - RU (a + b), 0).
Proof.
intros a b Fa Fb Ha Hb H. unfold UpwardKReal.two_sum3, Upward2RealSum.fast_two_sum.
rewrite (Upward2RealSum.sub_up_exact emin prec a b Fa Fb H).
unfold Upward2RealSum.add_up, Upward2RealSum.sub_up.
assert (Fe : format (a + b - RU (a + b)))
  by exact (Upward2RealSum.nonpos_error_exact emin prec a b Fa Fb Ha Hb).
replace (a - RU (a + b) + b) with (a + b - RU (a + b)) by ring.
rewrite (RUid _ Fe).
replace (a - RU (a + b) - (a + b - RU (a + b))) with (- b) by ring.
rewrite (RUid (- b)) by now apply generic_format_opp.
replace (- b + b) with 0 by ring.
rewrite (RUid 0) by apply generic_format_0. reflexivity.
Qed.

(* What two_sum3_any gives, once its three results are the three roundings below. *)
Lemma ts3_common : forall a b s y k, format a -> format b ->
  s = RU (a + b) -> y = RU (a + b - s) -> k = RU (a + b - s - y) ->
  format s /\ format y /\ format k /\ y <= 0 /\ k <= 0 /\
  - y <= rho * Rabs s /\ - bpow radix2 (qe s) < y /\
  - k <= rho * Rabs y /\ - bpow radix2 (qe y) < k /\
  0 <= s + y + k - (a + b) <= rho * (- k).
Proof.
intros a b s y k Fa Fb Hs Hy Hk.
assert (Fs : format s) by (rewrite Hs; apply RUf).
assert (Fy : format y) by (rewrite Hy; apply RUf).
assert (Fk : format k) by (rewrite Hk; apply RUf).
assert (G1 : a + b <= s) by (rewrite Hs; apply RUge).
assert (Gs : s - bpow radix2 (qe s) < a + b) by (rewrite Hs; apply RU_gap).
assert (G2 : a + b - s <= y) by (rewrite Hy; apply RUge).
assert (Gy : y - bpow radix2 (qe y) < a + b - s) by (rewrite Hy; apply RU_gap).
assert (Ny : y <= 0) by (rewrite Hy; apply RUnp; lra).
assert (G3 : a + b - s - y <= k) by (rewrite Hk; apply RUge).
assert (Nk : k <= 0) by (rewrite Hk; apply RUnp; lra).
assert (Mz : mult emin (a + b - s - y)).
{ apply mult_sub; [apply mult_sub; [apply mult_add|]|]; apply mult_emin; assumption. }
destruct (RU_rel _ Mz) as [R1 R2]. rewrite <- Hk in R1, R2.
rewrite Rabs_left1 in R2 by exact Nk.
split; [exact Fs|]. split; [exact Fy|]. split; [exact Fk|]. split; [exact Ny|].
split; [exact Nk|].
split; [apply err_rel; [apply mult_emin; exact Fy | lra | exact Ny]|]. split; [lra|].
split; [apply err_rel; [apply mult_emin; exact Fk | lra | exact Nk]|]. split; [lra|].
lra.
Qed.

Lemma ts3_spec : forall a b s y k, format a -> format b -> a <= 0 -> (b <= 0 \/ Rabs b <= Rabs a) ->
  two_sum3_any a b = (s, y, k) ->
  s = RU (a + b) /\ y = RU (a + b - s) /\ k = RU (a + b - s - y) /\
  format s /\ format y /\ format k /\ y <= 0 /\ k <= 0 /\
  - y <= rho * Rabs s /\ - bpow radix2 (qe s) < y /\
  - k <= rho * Rabs y /\ - bpow radix2 (qe y) < k /\
  0 <= s + y + k - (a + b) <= rho * (- k).
Proof.
intros a b s y k Fa Fb Ha Hb E.
assert (Eqs : s = RU (a + b) /\ y = RU (a + b - s) /\ k = RU (a + b - s - y)).
{ rewrite (UpwardKRealMul.two_sum3_any_eq emin prec) in E.
  destruct (Rle_lt_dec 0 b) as [Pb|Nb].
  - (* b >= 0: either b = 0 (then b <= 0 too) or |b| <= |a| *)
    assert (Hab : Rabs b <= Rabs a).
    { destruct Hb as [Hb|Hb]; [|exact Hb]. replace b with 0 by lra. rewrite Rabs_R0. apply Rabs_pos. }
    rewrite (Rle_bool_true _ _ Hab) in E.
    destruct (Req_dec b 0) as [Z|Z].
    + subst b. rewrite (ts3_np a 0 Fa Fb Ha (Rle_refl 0) Hab) in E. injection E as E1 E2 E3.
      assert (Fe : format (a + 0 - RU (a + 0)))
        by exact (Upward2RealSum.nonpos_error_exact emin prec a 0 Fa Fb Ha (Rle_refl 0)).
      split; [now symmetry|]. split; [subst; rewrite (RUid _ Fe); reflexivity|].
      subst. replace (a + 0 - RU (a + 0) - (a + 0 - RU (a + 0))) with 0 by ring.
      symmetry. apply RUid, generic_format_0.
    + assert (Pb' : 0 < b) by (destruct Pb as [Pb|Pb]; [exact Pb | now subst]).
      unfold UpwardKReal.two_sum3 in E.
      rewrite (Upward2RealSum.sub_up_exact emin prec a b Fa Fb Hab) in E.
      set (s0 := add_up a b) in E.
      assert (Hs0 : s0 = RU (a + b)) by reflexivity.
      assert (Fr : format (a - s0)).
      { replace (a - s0) with (- (RU (a + b) - a)) by (rewrite Hs0; ring).
        apply generic_format_opp. apply (Upward2RealSum.fast2sum_first_exact emin prec Zceil);
          assumption. }
      assert (Hr : Rabs b <= Rabs (a - s0)).
      { assert (G : a + b <= s0) by (rewrite Hs0; apply RUge).
        rewrite Rabs_pos_eq by lra. rewrite Rabs_left1 by lra. lra. }
      assert (Ey := Upward2RealSum.fast_two_sum_fst emin prec (a - s0) b).
      assert (Ek := Upward2RealSum.fast_two_sum_error emin prec (a - s0) b Fr Fb Hr).
      destruct (fast_two_sum (a - s0) b) as [y0 k0] eqn:Ef. cbn [fst snd] in Ey, Ek.
      injection E as E1 E2 E3. subst s y k.
      split; [exact Hs0|]. split; [rewrite Ey; f_equal; ring|].
      rewrite Ek. f_equal. ring.
  - (* b < 0 *)
    destruct (Rle_lt_dec (Rabs b) (Rabs a)) as [Hab|Hab].
    + rewrite (Rle_bool_true _ _ Hab) in E.
      rewrite (ts3_np a b Fa Fb Ha ltac:(lra) Hab) in E. injection E as E1 E2 E3.
      assert (Fe : format (a + b - RU (a + b)))
        by exact (Upward2RealSum.nonpos_error_exact emin prec a b Fa Fb Ha ltac:(lra)).
      subst. split; [reflexivity|]. split; [rewrite (RUid _ Fe); reflexivity|].
      replace (a + b - RU (a + b) - (a + b - RU (a + b))) with 0 by ring.
      symmetry. apply RUid, generic_format_0.
    + rewrite (Rle_bool_false _ _ Hab) in E.
      rewrite (ts3_np b a Fb Fa ltac:(lra) Ha ltac:(lra)) in E. injection E as E1 E2 E3.
      rewrite (Rplus_comm b a) in E1, E2.
      assert (Fe : format (a + b - RU (a + b)))
        by exact (Upward2RealSum.nonpos_error_exact emin prec a b Fa Fb Ha ltac:(lra)).
      subst. split; [reflexivity|]. split; [rewrite (RUid _ Fe); reflexivity|].
      replace (a + b - RU (a + b) - (a + b - RU (a + b))) with 0 by ring.
      symmetry. apply RUid, generic_format_0. }
destruct Eqs as [Hs [Hy Hk]].
split; [exact Hs|]. split; [exact Hy|]. split; [exact Hk|].
exact (ts3_common a b s y k Fa Fb Hs Hy Hk).
Qed.

(* The top fast_two_sum of the renormalization is exact when V <= 0 and |V| <= |p|. *)
Lemma top_exact : forall p V z0 w1, format p -> format V -> V <= 0 -> Rabs V <= Rabs p ->
  fast_two_sum p V = (z0, w1) ->
  z0 = RU (p + V) /\ w1 = p + V - z0 /\ format z0 /\ format w1 /\ w1 <= 0 /\
  mult (qe V) z0 /\ mult (qe V) w1.
Proof.
intros p V z0 w1 Fp FV NV H E.
assert (Mp : mult (qe V) p) by (apply mult_qe; assumption).
assert (H1 := Upward2RealSum.fast_two_sum_fst emin prec p V). rewrite E in H1. cbn [fst] in H1.
assert (H2 := Upward2RealSum.fast_two_sum_error emin prec p V Fp FV H). rewrite E in H2.
cbn [fst snd] in H2.
assert (X := UpwardKRealPasses.RU_head_err emin prec p V z0 Fp FV NV Mp H1).
rewrite X in H2.
assert (MV : mult (qe V) V) by (apply mult_self; exact FV).
assert (Mz : mult (qe V) z0).
{ rewrite H1. apply RU_mult; [apply qe_ge | apply mult_add; assumption]. }
assert (G : p + V <= z0) by (rewrite H1; apply RUge).
split; [exact H1|]. split; [exact H2|]. split; [rewrite H1; apply RUf|].
split; [rewrite H2, <- X; apply RUf|]. split; [lra|]. split; [exact Mz|].
rewrite H2. apply mult_sub; [apply mult_add|]; assumption.
Qed.

(** * The chain of fused operations, and the sums rounded up from the left *)

Fixpoint labs (l : list R) : R :=
  match l with
  | [] => 0
  | x :: l' => Rabs x + labs l'
  end.

Lemma labs_pos : forall l, 0 <= labs l.
Proof. induction l as [|x l IH]; cbn [labs]; [lra|]. generalize (Rabs_pos x). lra. Qed.

(* The chain: c, then RU(x + c) for each x. *)
Fixpoint rchain (c : R) (xs : list R) : R :=
  match xs with
  | [] => c
  | x :: xs' => rchain (RU (x + c)) xs'
  end.

Lemma pow_ge1 : forall g n, 1 <= g -> 1 <= g ^ n.
Proof.
intros g n H. induction n as [|n IH]; cbn [pow]; [lra|].
rewrite <- (Rmult_1_l 1). apply Rmult_le_compat; lra.
Qed.

Lemma rchain_err : forall xs c,
  Rabs (rchain c xs) <=
    (1 + rho) ^ length xs * (Rabs c + labs xs + INR (length xs) * eta) /\
  0 <= rchain c xs - (c + lsum xs) <=
    INR (length xs) * eta +
    rho * INR (length xs) * ((1 + rho) ^ length xs * (Rabs c + labs xs + INR (length xs) * eta)).
Proof.
assert (R0 := rho_gt0). assert (E0 := eta_gt0).
induction xs as [|x xs IH]; intros c.
- cbn [rchain lsum labs length pow INR]. split; [lra|]. lra.
- cbn [rchain lsum labs length]. set (c' := RU (x + c)).
  destruct (IH c') as [A [B1 B2]].
  set (n := length xs) in *. set (G := 1 + rho) in *.
  assert (Gn : 1 <= G ^ n) by (apply pow_ge1; unfold G; lra).
  assert (GS : G ^ S n = G * G ^ n) by reflexivity.
  assert (HS : INR (S n) = INR n + 1) by apply S_INR.
  assert (Hn : 0 <= INR n) by apply pos_INR.
  assert (L0 := labs_pos xs). assert (Rx := Rabs_pos x). assert (Rc := Rabs_pos c).
  assert (Cc : Rabs c' <= G * (Rabs x + Rabs c) + eta).
  { apply Rle_trans with ((1 + rho) * Rabs (x + c) + eta); [apply RU_gen_abs|].
    unfold G. assert (Rabs (x + c) <= Rabs x + Rabs c) by apply Rabs_triang. nra. }
  destruct (RU_gen (x + c)) as [D1 D2]. fold c' in D1, D2.
  assert (Rabs (x + c) <= Rabs x + Rabs c) by apply Rabs_triang.
  set (Sm := Rabs c + (Rabs x + labs xs) + INR (S n) * eta).
  assert (P1 : 0 <= rho * labs xs) by (apply Rmult_le_pos; lra).
  assert (P2 : 0 <= rho * (INR n * eta)) by (apply Rmult_le_pos; [lra | apply Rmult_le_pos; lra]).
  assert (P3 : 0 <= rho * eta) by (apply Rmult_le_pos; lra).
  assert (K1 : Rabs c' + labs xs + INR n * eta <= G * Sm).
  { unfold Sm. rewrite HS. unfold G in *. lra. }
  assert (S0 : 0 <= Sm).
  { unfold Sm. rewrite HS. assert (0 <= INR n * eta) by (apply Rmult_le_pos; lra). lra. }
  assert (K2 : G ^ n * (Rabs c' + labs xs + INR n * eta) <= G ^ S n * Sm).
  { rewrite GS. rewrite (Rmult_comm G (G ^ n)), Rmult_assoc.
    apply Rmult_le_compat_l; [lra | exact K1]. }
  assert (K3 : Sm <= G ^ S n * Sm).
  { rewrite <- (Rmult_1_l Sm) at 1. apply Rmult_le_compat_r; [exact S0|].
    apply pow_ge1. unfold G; lra. }
  assert (A' : Rabs (rchain c' xs) <= G ^ S n * Sm) by lra.
  split; [exact A'|].
  split; [lra|].
  rewrite HS.
  assert (K4 : rho * INR n * (G ^ n * (Rabs c' + labs xs + INR n * eta)) <=
               rho * INR n * (G ^ S n * Sm)).
  { apply Rmult_le_compat_l; [apply Rmult_le_pos; lra | exact K2]. }
  assert (K5 : rho * Rabs (x + c) <= rho * (G ^ S n * Sm)).
  { apply Rmult_le_compat_l; [lra|]. apply Rle_trans with Sm; [|exact K3].
    unfold Sm. rewrite HS. assert (0 <= INR n * eta) by (apply Rmult_le_pos; lra). lra. }
  assert (E1 : rho * (INR n + 1) * (G ^ S n * Sm) =
               rho * INR n * (G ^ S n * Sm) + rho * (G ^ S n * Sm)) by ring.
  rewrite E1.
  assert (E2 : rchain c' xs - (c + (x + lsum xs)) =
               (rchain c' xs - (c' + lsum xs)) + (c' - (x + c))) by ring.
  rewrite E2.
  assert (E3 : rho * Rabs (x + c) <= rho * (Rabs x + Rabs c)) by (apply Rmult_le_compat_l; lra).
  lra.
Qed.

Lemma rchain_np : forall xs c, c <= 0 -> Forall (fun x => x <= 0) xs -> rchain c xs <= 0.
Proof.
induction xs as [|x xs IH]; intros c Hc H; cbn [rchain]; [exact Hc|].
apply IH; [apply RUnp; generalize (Forall_inv H); cbn beta; lra | exact (Forall_inv_tail H)].
Qed.

Lemma rsum_err : forall l acc, format acc -> Forall format l -> rho <= / 2 ->
  Rabs (rusum_from acc l) <= (1 + 2 * rho) ^ length l * (Rabs acc + labs l) /\
  0 <= rusum_from acc l - (acc + lsum l) <=
    rho * INR (length l) * ((1 + 2 * rho) ^ length l * (Rabs acc + labs l)).
Proof.
assert (R0 := rho_gt0).
induction l as [|t l IH]; intros acc Fa Fl Hr.
- cbn [UpwardKReal.rusum_from lsum labs length pow INR]. split; [lra|]. lra.
- cbn [UpwardKReal.rusum_from lsum labs length]. unfold Upward2RealSum.add_up.
  assert (Ft : format t) by exact (Forall_inv Fl).
  assert (Mz : mult emin (acc + t)) by (apply mult_add; apply mult_emin; assumption).
  destruct (RU_rel _ Mz) as [D1 D2].
  assert (C : Rabs (RU (acc + t)) <= (1 + 2 * rho) * (Rabs acc + Rabs t)).
  { apply Rle_trans with ((1 + 2 * rho) * Rabs (acc + t)); [now apply RU_m_abs|].
    assert (Rabs (acc + t) <= Rabs acc + Rabs t) by apply Rabs_triang. nra. }
  set (acc' := RU (acc + t)) in *.
  assert (Fa' : format acc') by apply RUf.
  destruct (IH acc' Fa' (Forall_inv_tail Fl) Hr) as [A [B1 B2]].
  set (n := length l) in *. set (H := 1 + 2 * rho) in *.
  assert (Hn1 : 1 <= H ^ n) by (apply pow_ge1; unfold H; lra).
  assert (HS : H ^ S n = H * H ^ n) by reflexivity.
  assert (NS : INR (S n) = INR n + 1) by apply S_INR.
  assert (N0 : 0 <= INR n) by apply pos_INR.
  assert (L0 := labs_pos l). assert (Rt := Rabs_pos t). assert (Ra := Rabs_pos acc).
  set (Sm := Rabs acc + (Rabs t + labs l)).
  assert (S0 : 0 <= Sm) by (unfold Sm; lra).
  assert (C2 : Rabs acc' <= H * Sm).
  { apply Rle_trans with (1 := C). apply Rmult_le_compat_l; [unfold H; lra | unfold Sm; lra]. }
  assert (P1 : 0 <= 2 * rho * labs l) by (apply Rmult_le_pos; lra).
  assert (K1 : Rabs acc' + labs l <= H * Sm) by (unfold Sm, H in *; lra).
  assert (K2 : H ^ n * (Rabs acc' + labs l) <= H ^ S n * Sm).
  { rewrite HS. rewrite (Rmult_comm H (H ^ n)), Rmult_assoc. apply Rmult_le_compat_l; [lra|].
    exact K1. }
  assert (K3 : Rabs acc' <= H ^ S n * Sm).
  { assert (K : H * Sm <= H * (H ^ n * Sm)).
    { apply Rmult_le_compat_l; [unfold H; lra|].
      rewrite <- (Rmult_1_l Sm) at 1. apply Rmult_le_compat_r; lra. }
    rewrite HS, Rmult_assoc. lra. }
  assert (A' : Rabs (rusum_from acc' l) <= H ^ S n * Sm) by lra.
  split; [exact A'|]. split; [lra|].
  rewrite NS.
  assert (K4 : rho * INR n * (H ^ n * (Rabs acc' + labs l)) <= rho * INR n * (H ^ S n * Sm)).
  { apply Rmult_le_compat_l; [apply Rmult_le_pos; lra | exact K2]. }
  assert (K5 : rho * Rabs acc' <= rho * (H ^ S n * Sm)) by (apply Rmult_le_compat_l; lra).
  assert (E1 : rho * (INR n + 1) * (H ^ S n * Sm) =
               rho * INR n * (H ^ S n * Sm) + rho * (H ^ S n * Sm)) by ring.
  rewrite E1.
  assert (E2 : rusum_from acc' l - (acc + (t + lsum l)) =
               (rusum_from acc' l - (acc' + lsum l)) + (acc' - (acc + t))) by ring.
  rewrite E2. lra.
Qed.

(** * The renormalization of three limbs *)

Theorem renorm3 : forall p t1 t2, format p -> format t1 -> format t2 -> t1 <= 0 ->
  (t2 <= 0 \/ Rabs t2 <= Rabs t1) ->
  8 * (Rabs t1 + Rabs t2) <= Rabs p -> bpow radix2 (emin + prec + 2) <= Rabs p ->
  rho <= / 8 ->
  canonical_k (renorm_mul [p; t1; t2] 3) /\ length (renorm_mul [p; t1; t2] 3) = 3%nat /\
  0 <= lsum (renorm_mul [p; t1; t2] 3) - (p + t1 + t2) <= 2 * (rho * rho) * (Rabs t1 + Rabs t2).
Proof.
intros p t1 t2 Fp F1 F2 N1 H2 Hp Hb Hr.
assert (R0 := rho_gt0). assert (E0 := eta_gt0). assert (Pp := Hprec).
assert (A1 := Rabs_pos t1). assert (A2 := Rabs_pos t2).
change (renorm_mul [p; t1; t2] 3) with
  (let '(v, es) := UpwardKReal.vsum_m emin prec 0 [t1; t2] in
   let '(z0, w1) := fast_two_sum p v in z0 :: renorm two_sum_nonpos (w1 :: es) 2).
cbn [UpwardKReal.vsum_m Nat.pred].
destruct (two_sum t1 t2) as [V w] eqn:E1.
destruct (ts_spec t1 t2 V w F1 F2 E1) as [HV [Hw [FV [Fw [Nw [Aw [Gw Xw]]]]]]].
assert (S12 : t1 + t2 <= 0) by (destruct H2 as [H2|H2]; [lra|];
  rewrite (Rabs_left1 t1 N1) in H2; generalize (Rle_abs t2); lra).
assert (NV : V <= 0) by (rewrite HV; apply RUnp; exact S12).
assert (AV : Rabs V <= Rabs t1 + Rabs t2).
{ rewrite HV. apply Rle_trans with (Rabs (t1 + t2)); [now apply RU_np_abs | apply Rabs_triang]. }
assert (Vp : Rabs V <= Rabs p) by lra.
destruct (fast_two_sum p V) as [z0 w1] eqn:E2.
destruct (top_exact p V z0 w1 Fp FV NV Vp E2) as [Hz0 [Hw1 [Fz0 [Fw1 [Nw1 [Mz0 Mw1]]]]]].
cbn [UpwardKReal.renorm UpwardKReal.rusum_bottom].
destruct (two_sum_nonpos w1 w) as [z1 z2] eqn:E3.
destruct (tsn_spec w1 w z1 z2 Fw1 Fw Nw1 Nw E3) as [X3 [Hz1 [Fz1 [Fz2 [Nz1 [Nz2 _]]]]]].
assert (Gap : V - bpow radix2 (qe V) < t1 + t2) by (rewrite HV; apply RU_gap).
assert (Gw2 : t1 + t2 - V <= w) by (rewrite Hw; apply RUge).
assert (Z1le : z1 <= w1).
{ rewrite Hz1. rewrite <- (RUid w1 Fw1) at 2. apply RUle. lra. }
assert (Z1ge : w1 + w <= z1) by (rewrite Hz1; apply RUge).
(* the head pair *)
assert (U0 : RU (z0 + z1) = z0).
{ rewrite Hz0. apply (UpwardKRealPasses.RU_window_big emin prec (qe V)).
  - apply qe_ge.
  - apply mult_add; [apply mult_qe; assumption | apply mult_self; exact FV].
  - assert (Bp : 7 / 8 * Rabs p <= Rabs (p + V)).
    { generalize (Rabs_triang_inv p (- V)). rewrite Rabs_Ropp.
      replace (p - - V) with (p + V) by ring. lra. }
    destruct (Z.eq_dec (qe V) emin) as [Q|Q].
    + rewrite Q. assert (B : bpow radix2 (emin + prec + 2) = 4 * bpow radix2 (emin + prec)).
      { replace (emin + prec + 2)%Z with (emin + prec + 1 + 1)%Z by ring.
        rewrite 2!bpow_S1. ring. }
      assert (0 < bpow radix2 (emin + prec)) by apply bpow_gt_0. lra.
    + assert (Q' : (emin < qe V)%Z) by (generalize (qe_ge V); lia).
      assert (N := qe_normal V Q').
      assert (B : bpow radix2 (qe V + prec) = 2 * bpow radix2 (qe V + prec - 1)).
      { rewrite <- bpow_S1. f_equal. ring. }
      assert (0 < bpow radix2 (emin + prec + 2)) by apply bpow_gt_0. lra.
  - rewrite <- Hz0. lra.
  - rewrite <- Hz0. lra. }
split.
- split.
  + repeat constructor; [rewrite Hz0; apply RUf | exact Fz1 | exact Fz2].
  + cbn [UpwardKReal.pairs_ok]. split; [unfold Upward2RealSum.upper_normalized; now rewrite U0|].
    split; [|exact I]. unfold Upward2RealSum.upper_normalized. rewrite X3. exact Hz1.
- split; [reflexivity|].
  cbn [lsum].
  assert (Xr : rho * (- w) <= rho * (rho * Rabs V)) by (apply Rmult_le_compat_l; lra).
  assert (Xr2 : rho * (rho * Rabs V) <= rho * rho * (Rabs t1 + Rabs t2)).
  { rewrite <- Rmult_assoc. apply Rmult_le_compat_l; [nra | exact AV]. }
  assert (0 <= rho * rho * (Rabs t1 + Rabs t2)).
  { apply Rmult_le_pos; [nra | generalize (Rabs_pos t1) (Rabs_pos t2); lra]. }
  split; lra.
Qed.

(** * The renormalization of four limbs *)

Lemma rho_prec : forall e, rho <= bpow radix2 (- e) -> (e + 1 <= prec)%Z.
Proof.
intros e H. destruct (Z_lt_le_dec prec (e + 1)) as [L|L]; [exfalso|exact L].
assert (K : bpow radix2 (- e) < rho) by (apply bpow_lt; lia). lra.
Qed.

Lemma mult_pos_ge : forall e D, mult e D -> 0 < D -> bpow radix2 e <= D.
Proof.
intros e D M H. destruct (Rle_or_lt (bpow radix2 e) D) as [K|K]; [exact K|]. exfalso.
apply (mult_gap e (bpow radix2 e) D); [exists 1%Z; ring | exact M | lra | exact K].
Qed.

Lemma mult_bpow : forall e e', (e <= e')%Z -> mult e (bpow radix2 e').
Proof. intros e e' H. apply (mult_le e'); [exact H | exists 1%Z; ring]. Qed.

Theorem renorm4 : forall p t1 t2 t3, format p -> format t1 -> format t2 -> format t3 -> t1 <= 0 ->
  ((t2 <= 0 /\ t3 <= 0) \/ 2 * Rabs (RU (t2 + t3)) <= Rabs t1) ->
  (qe (RU (t2 + t3)) <= qe t1)%Z ->
  8 * (Rabs t1 + Rabs t2 + Rabs t3) <= Rabs p -> bpow radix2 (emin + prec + 2) <= Rabs p ->
  rho <= / 16 ->
  canonical_k (renorm_mul [p; t1; t2; t3] 4) /\ length (renorm_mul [p; t1; t2; t3] 4) = 4%nat /\
  0 <= lsum (renorm_mul [p; t1; t2; t3] 4) - (p + t1 + t2 + t3) <=
    2 * (rho * rho) * (Rabs t2 + Rabs t3) + 3 * (rho * rho * rho) * Rabs t1.
Proof.
intros p t1 t2 t3 Fp F1 F2 F3 N1 H2 H3 Hp Hb Hr.
assert (R0 := rho_gt0). assert (E0 := eta_gt0).
assert (A1 := Rabs_pos t1). assert (A2 := Rabs_pos t2). assert (A3 := Rabs_pos t3).
assert (P5 : (5 <= prec)%Z).
{ apply (rho_prec 4). replace (bpow radix2 (- 4)) with (/ 16) by reflexivity. exact Hr. }
change (renorm_mul [p; t1; t2; t3] 4) with
  (let '(v, es) := UpwardKReal.vsum_m emin prec 1 [t1; t2; t3] in
   let '(z0, w1) := fast_two_sum p v in z0 :: renorm two_sum_nonpos (w1 :: es) 3).
cbn [UpwardKReal.vsum_m Nat.pred].
destruct (two_sum t2 t3) as [v1 w] eqn:E1.
destruct (ts_spec t2 t3 v1 w F2 F3 E1) as [Hv1 [Hw [Fv1 [Fw [Nw [Aw [Gw Xw]]]]]]].
rewrite <- Hv1 in H2, H3.
assert (Mv : mult emin (t2 + t3)) by (apply mult_add; apply mult_emin; assumption).
assert (Av1 : Rabs v1 <= (1 + 2 * rho) * (Rabs t2 + Rabs t3)).
{ rewrite Hv1. apply Rle_trans with ((1 + 2 * rho) * Rabs (t2 + t3));
    [apply RU_m_abs; [exact Mv | lra]|].
  apply Rmult_le_compat_l; [lra | apply Rabs_triang]. }
assert (Av0 := Rabs_pos v1).
assert (Hord : v1 <= 0 \/ Rabs v1 <= Rabs t1).
{ destruct H2 as [[N2 N3]|H2]; [left; rewrite Hv1; apply RUnp; lra | right; lra]. }
assert (S1 : t1 + v1 <= - Rabs v1).
{ destruct H2 as [[N2 N3]|H2].
  - assert (v1 <= 0) by (rewrite Hv1; apply RUnp; lra). rewrite (Rabs_left1 v1) by lra. lra.
  - rewrite (Rabs_left1 t1 N1) in H2. generalize (Rle_abs v1). lra. }
destruct (two_sum3_any t1 v1) as [[V y] kk] eqn:E2.
destruct (ts3_spec t1 v1 V y kk F1 Fv1 N1 Hord E2)
  as [HV [Hy [Hk [FV [Fy [Fk [Ny [Nk [Ay [Gy [Ak [Gk Xk]]]]]]]]]]]].
assert (NV : V <= 0) by (rewrite HV; apply RUnp; lra).
assert (V1V : Rabs v1 <= Rabs V).
{ assert (K : V <= - Rabs v1).
  { rewrite HV. apply RUleast; [apply generic_format_opp, generic_format_abs; exact Fv1 | exact S1]. }
  rewrite (Rabs_left1 V NV). lra. }
assert (AV : Rabs V <= Rabs t1 + Rabs v1).
{ rewrite HV. apply Rle_trans with (Rabs (t1 + v1)); [apply RU_np_abs; lra | apply Rabs_triang]. }
assert (Av2 : Rabs v1 <= 2 * (Rabs t2 + Rabs t3)).
{ apply Rle_trans with (1 := Av1). apply Rmult_le_compat_r; lra. }
assert (Vp : Rabs V <= Rabs p) by lra.
assert (Vp4 : 4 * Rabs V <= Rabs p) by lra.
destruct (fast_two_sum p V) as [z0 w1] eqn:E3.
destruct (top_exact p V z0 w1 Fp FV NV Vp E3) as [Hz0 [Hw1 [Fz0 [Fw1 [Nw1 [Mz0 Mw1]]]]]].
cbn [UpwardKReal.renorm UpwardKReal.vsum UpwardKReal.rusum_bottom].
destruct (two_sum_nonpos kk w) as [vv0 g0] eqn:E4.
destruct (tsn_spec kk w vv0 g0 Fk Fw Nk Nw E4) as [X4 [Hvv0 [Fvv0 [Fg0 [Nvv0 [Ng0 [Avv0 Ag0]]]]]]].
destruct (two_sum_nonpos y vv0) as [vv g1] eqn:E5.
destruct (tsn_spec y vv0 vv g1 Fy Fvv0 Ny Nvv0 E5) as [X5 [Hvv [Fvv [Fg1 [Nvv [Ng1 [Avv Ag1]]]]]]].
destruct (two_sum_nonpos w1 vv) as [z1 w1b] eqn:E6.
destruct (tsn_spec w1 vv z1 w1b Fw1 Fvv Nw1 Nvv E6) as [X6 [Hz1 [Fz1 [Fw1b [Nz1 [Nw1b _]]]]]].
cbn [UpwardKReal.rusum_bottom].
assert (Hrb : add_up g0 g1 = RU (g0 + g1)) by reflexivity.
assert (Frb : format (add_up g0 g1)) by apply RUf.
assert (Nrb : add_up g0 g1 <= 0) by (rewrite Hrb; apply RUnp; lra).
destruct (two_sum_nonpos w1b (add_up g0 g1)) as [z2 z3] eqn:E7.
destruct (tsn_spec w1b (add_up g0 g1) z2 z3 Fw1b Frb Nw1b Nrb E7)
  as [X7 [Hz2 [Fz2 [Fz3 [Nz2 [Nz3 _]]]]]].
set (rb := add_up g0 g1) in *.
(* the quanta *)
assert (Q1 : (qe v1 <= qe V)%Z) by (apply qe_le; exact V1V).
assert (Q3 : (qe y <= qe V)%Z).
{ apply qe_le. rewrite (Rabs_left1 y Ny). assert (rho * Rabs V <= Rabs V).
  { rewrite <- (Rmult_1_l (Rabs V)) at 2. apply Rmult_le_compat_r; [apply Rabs_pos | apply rho_le1]. }
  lra. }
assert (My : mult (qe v1) y).
{ rewrite Hy. apply RU_mult; [apply qe_ge|].
  apply mult_sub; [apply mult_add|].
  - apply (mult_le (qe t1)); [exact H3 | apply mult_self; exact F1].
  - apply mult_self; exact Fv1.
  - apply (mult_le (qe V)); [exact Q1 | apply mult_self; exact FV]. }
assert (Bk : Rabs kk < bpow radix2 (qe y)) by (rewrite (Rabs_left1 kk Nk); lra).
assert (Bw : Rabs w < bpow radix2 (qe v1)) by (rewrite (Rabs_left1 w Nw); lra).
assert (Bvv0 : Rabs vv0 <= Rabs kk + Rabs w).
{ rewrite Hvv0. apply Rle_trans with (Rabs (kk + w)); [apply RU_np_abs; lra | apply Rabs_triang]. }
assert (Qvv0 : (qe vv0 <= Z.max (qe y) (qe v1))%Z).
{ apply qe_lt_p; [generalize (qe_ge y); lia|].
  assert (B1 : bpow radix2 (qe y) <= bpow radix2 (Z.max (qe y) (qe v1))) by (apply bpow_le; lia).
  assert (B2 : bpow radix2 (qe v1) <= bpow radix2 (Z.max (qe y) (qe v1))) by (apply bpow_le; lia).
  assert (B3 : bpow radix2 (Z.max (qe y) (qe v1) + 1) <= bpow radix2 (Z.max (qe y) (qe v1) + prec))
    by (apply bpow_le; lia).
  rewrite bpow_S1 in B3. lra. }
assert (My2 : mult (qe vv0) y).
{ destruct (Z.max_spec (qe y) (qe v1)) as [[L M]|[L M]]; rewrite M in Qvv0.
  - apply (mult_le (qe v1)); [exact Qvv0 | exact My].
  - apply (mult_le (qe y)); [exact Qvv0 | apply mult_self; exact Fy]. }
assert (Bvv : Rabs vv <= Rabs y + Rabs vv0).
{ rewrite Hvv. apply Rle_trans with (Rabs (y + vv0)); [apply RU_np_abs; lra | apply Rabs_triang]. }
assert (Qvv : (qe vv <= qe V)%Z).
{ apply qe_lt_p; [apply qe_ge|].
  assert (B1 : bpow radix2 (qe y) <= bpow radix2 (qe V)) by (apply bpow_le; lia).
  assert (B2 : bpow radix2 (qe v1) <= bpow radix2 (qe V)) by (apply bpow_le; lia).
  assert (B3 : bpow radix2 (qe V + 1 + 1) <= bpow radix2 (qe V + prec)) by (apply bpow_le; lia).
  rewrite 2!bpow_S1 in B3.
  assert (Rabs y < bpow radix2 (qe V)) by (rewrite (Rabs_left1 y Ny); lra).
  assert (0 < bpow radix2 (qe V)) by apply bpow_gt_0. lra. }
assert (Qv0v : (qe vv0 <= qe vv)%Z).
{ apply qe_le. assert (K : vv <= vv0).
  { rewrite Hvv. rewrite <- (RUid vv0 Fvv0) at 2. apply RUle. lra. }
  rewrite (Rabs_left1 vv Nvv), (Rabs_left1 vv0 Nvv0). lra. }
(* the head pair *)
assert (U0 : RU (z0 + z1) = z0).
{ rewrite Hz0. apply (UpwardKRealPasses.RU_window_big emin prec (qe V)).
  - apply qe_ge.
  - apply mult_add; [apply mult_qe; assumption | apply mult_self; exact FV].
  - assert (Bp : 3 / 4 * Rabs p <= Rabs (p + V)).
    { generalize (Rabs_triang_inv p (- V)). rewrite Rabs_Ropp.
      replace (p - - V) with (p + V) by ring. lra. }
    destruct (Z.eq_dec (qe V) emin) as [Q|Q].
    + rewrite Q. assert (B : bpow radix2 (emin + prec + 2) = 4 * bpow radix2 (emin + prec)).
      { replace (emin + prec + 2)%Z with (emin + prec + 1 + 1)%Z by ring.
        rewrite 2!bpow_S1. ring. }
      assert (0 < bpow radix2 (emin + prec)) by apply bpow_gt_0. lra.
    + assert (Q' : (emin < qe V)%Z) by (generalize (qe_ge V); lia).
      assert (N := qe_normal V Q').
      assert (B : bpow radix2 (qe V + prec) = 2 * bpow radix2 (qe V + prec - 1)).
      { rewrite <- bpow_S1. f_equal. ring. }
      assert (0 < bpow radix2 (emin + prec + 2)) by apply bpow_gt_0. lra.
  - rewrite <- Hz0.
    assert (Gz1 : w1 + vv <= z1) by (rewrite Hz1; apply RUge).
    assert (Gvv : y + vv0 <= vv) by (rewrite Hvv; apply RUge).
    assert (Gvv0 : kk + w <= vv0) by (rewrite Hvv0; apply RUge).
    assert (GV : V - bpow radix2 (qe V) < t1 + v1) by (rewrite HV; apply RU_gap).
    assert (Gt : v1 - bpow radix2 (qe v1) < t2 + t3) by (rewrite Hv1; apply RU_gap).
    assert (MD : mult (qe v1) (t1 + v1 - (V - bpow radix2 (qe V)))).
    { apply mult_sub; [apply mult_add|apply mult_sub].
      - apply (mult_le (qe t1)); [exact H3 | apply mult_self; exact F1].
      - apply mult_self; exact Fv1.
      - apply (mult_le (qe V)); [exact Q1 | apply mult_self; exact FV].
      - apply mult_bpow; exact Q1. }
    assert (D := mult_pos_ge _ _ MD ltac:(lra)).
    lra.
  - rewrite <- Hz0. assert (z1 <= w1).
    { rewrite Hz1. rewrite <- (RUid w1 Fw1) at 2. apply RUle. lra. }
    lra. }
(* the second pair *)
assert (U1 : RU (z1 + z2) = z1).
{ rewrite Hz1. apply (UpwardKRealPasses.RU_window emin prec vv).
  - exact Fvv.
  - exact Nvv.
  - apply mult_add; [apply (mult_le (qe V)); [exact Qvv | exact Mw1] | apply mult_self; exact Fvv].
  - lra.
  - rewrite <- Hz1.
    assert (Gz2 : w1b + rb <= z2) by (rewrite Hz2; apply RUge).
    assert (Grb : g0 + g1 <= rb) by (rewrite Hrb; apply RUge).
    assert (G0 : vv0 - bpow radix2 (qe vv0) < kk + w) by (rewrite Hvv0; apply RU_gap).
    assert (G1 : vv - bpow radix2 (qe vv) < y + vv0) by (rewrite Hvv; apply RU_gap).
    assert (M1 : mult (qe vv0) (- g1)).
    { replace (- g1) with (vv - (y + vv0)) by lra.
      apply mult_sub; [|apply mult_add; [exact My2 | apply mult_self; exact Fvv0]].
      rewrite Hvv. apply RU_mult; [apply qe_ge | apply mult_add; [exact My2 | apply mult_self; exact Fvv0]]. }
    assert (K1 : - g1 <= bpow radix2 (qe vv) - bpow radix2 (qe vv0)).
    { destruct (Rle_or_lt (- g1) (bpow radix2 (qe vv) - bpow radix2 (qe vv0))) as [K|K]; [exact K|].
      exfalso. apply (mult_gap (qe vv0) (bpow radix2 (qe vv)) (- g1));
        [apply mult_bpow; exact Qv0v | exact M1 | exact K | lra]. }
    lra.
  - rewrite <- Hz1. assert (z2 <= w1b).
    { rewrite Hz2. rewrite <- (RUid w1b Fw1b) at 2. apply RUle. lra. }
    lra. }
split.
- split.
  + apply Forall_cons; [rewrite Hz0; apply RUf|]. repeat (apply Forall_cons; [assumption|]). apply Forall_nil.
  + cbn [UpwardKReal.pairs_ok]. unfold Upward2RealSum.upper_normalized.
    split; [now rewrite U0|]. split; [now rewrite U1|]. split; [|exact I].
    rewrite X7. exact Hz2.
- split; [reflexivity|].
  cbn [lsum].
  assert (Ex : z0 + (z1 + (z2 + (z3 + 0))) - (p + t1 + t2 + t3) =
               (V + y + kk - (t1 + v1)) + (v1 + w - (t2 + t3)) + (rb - (g0 + g1))) by lra.
  rewrite Ex.
  assert (Mg : mult emin (g0 + g1)) by (apply mult_add; apply mult_emin; assumption).
  destruct (RU_rel _ Mg) as [Rg1 Rg2]. rewrite <- Hrb in Rg1, Rg2. fold rb in Rg1, Rg2.
  assert (Arb : Rabs rb <= Rabs g0 + Rabs g1).
  { rewrite Hrb. apply Rle_trans with (Rabs (g0 + g1)); [apply RU_np_abs; lra | apply Rabs_triang]. }
  rewrite (Rabs_left1 g0 Ng0), (Rabs_left1 g1 Ng1) in Arb.
  assert (Ay' : Rabs y <= rho * Rabs V) by (rewrite (Rabs_left1 y Ny); lra).
  assert (Ak' : Rabs kk <= rho * Rabs y) by (rewrite (Rabs_left1 kk Nk); lra).
  assert (Aw' : Rabs w <= rho * Rabs v1) by (rewrite (Rabs_left1 w Nw); lra).
  assert (Ayp := Rabs_pos y). assert (Akp := Rabs_pos kk). assert (Awp := Rabs_pos w).
  assert (AVp := Rabs_pos V). assert (Avv0p := Rabs_pos vv0). assert (Avvp := Rabs_pos vv).
  assert (T1 : rho * (- w) <= rho * (rho * Rabs v1)) by (apply Rmult_le_compat_l; lra).
  assert (T2 : rho * (- kk) <= rho * (rho * (rho * Rabs V))).
  { apply Rmult_le_compat_l; [lra|]. apply Rle_trans with (rho * Rabs y); [lra|].
    apply Rmult_le_compat_l; lra. }
  assert (T3a : - g0 - g1 <= rho * (Rabs kk + Rabs w) + rho * (Rabs y + (Rabs kk + Rabs w))).
  { assert (rho * Rabs vv0 <= rho * (Rabs kk + Rabs w)) by (apply Rmult_le_compat_l; lra).
    assert (rho * Rabs vv <= rho * (Rabs y + (Rabs kk + Rabs w))) by (apply Rmult_le_compat_l; lra).
    lra. }
  assert (T3 : rb - (g0 + g1) <=
               rho * (rho * (Rabs kk + Rabs w) + rho * (Rabs y + (Rabs kk + Rabs w)))).
  { apply Rle_trans with (rho * Rabs rb); [lra|]. apply Rmult_le_compat_l; lra. }
  set (r := rho) in *.
  assert (Kk : Rabs kk <= r * (r * Rabs V)).
  { apply Rle_trans with (r * Rabs y); [exact Ak'|]. apply Rmult_le_compat_l; lra. }
  assert (L1 : r * (r * (Rabs kk + Rabs w) + r * (Rabs y + (Rabs kk + Rabs w))) <=
               r * r * (r * Rabs V + 2 * (r * (r * Rabs V)) + 2 * (r * Rabs v1))).
  { replace (r * (r * (Rabs kk + Rabs w) + r * (Rabs y + (Rabs kk + Rabs w))))
      with (r * r * (Rabs y + 2 * Rabs kk + 2 * Rabs w)) by ring.
    apply Rmult_le_compat_l; [apply Rmult_le_pos|]; lra. }
  assert (KV : r * r * r * Rabs V <= r * r * r * (Rabs t1 + Rabs v1)).
  { apply Rmult_le_compat_l; [apply Rmult_le_pos; [apply Rmult_le_pos|]|]; lra. }
  assert (Kv1 : r * r * Rabs v1 <= r * r * ((1 + 2 / 16) * (Rabs t2 + Rabs t3))).
  { apply Rmult_le_compat_l; [apply Rmult_le_pos|]; try lra.
    apply Rle_trans with (1 := Av1). apply Rmult_le_compat_r; lra. }
  assert (L4 : r * (r * r * r * Rabs V) <= / 16 * (r * r * r * Rabs V)).
  { apply Rmult_le_compat_r; [apply Rmult_le_pos; [apply Rmult_le_pos; [apply Rmult_le_pos|]|]|]; lra. }
  assert (L5 : r * (r * r * Rabs v1) <= / 16 * (r * r * Rabs v1)).
  { apply Rmult_le_compat_r; [apply Rmult_le_pos; [apply Rmult_le_pos|]|]; lra. }
  assert (L8 : 0 <= r * r * r * Rabs t1).
  { apply Rmult_le_pos; [apply Rmult_le_pos; [apply Rmult_le_pos|]|]; lra. }
  assert (L9 : 0 <= r * r * (Rabs t2 + Rabs t3)).
  { apply Rmult_le_pos; [apply Rmult_le_pos|]; lra. }
  assert (L10 : 0 <= r * r * Rabs v1) by (apply Rmult_le_pos; [apply Rmult_le_pos|]; lra).
  assert (L11 : 0 <= r * r * r * Rabs v1).
  { apply Rmult_le_pos; [apply Rmult_le_pos; [apply Rmult_le_pos|]|]; lra. }
  assert (L12 : r * r * r * Rabs v1 <= / 16 * (r * r * Rabs v1)).
  { replace (r * r * r * Rabs v1) with (r * (r * r * Rabs v1)) by ring. exact L5. }
  split; [lra|].
  lra.
Qed.

(** * Helpers for the networks of three and four limbs *)

Lemma rchain_fmt : forall xs c, format c -> format (rchain c xs).
Proof.
induction xs as [|x xs IH]; intros c Fc; cbn [rchain]; [exact Fc|]. apply IH, RUf.
Qed.

Lemma rsum_np : forall l acc, acc <= 0 -> Forall (fun x => x <= 0) l -> rusum_from acc l <= 0.
Proof.
induction l as [|t l IH]; intros acc Ha H; cbn [UpwardKReal.rusum_from]; [exact Ha|].
apply IH; [|exact (Forall_inv_tail H)].
unfold Upward2RealSum.add_up. apply RUnp. generalize (Forall_inv H); cbn beta; lra.
Qed.

(* The magnitude of a product from those of its factors. *)
Lemma pml : forall a a' b c, Rabs a <= c * Rabs a' -> Rabs (a * b) <= c * Rabs (a' * b).
Proof.
intros a a' b c H. rewrite 2!Rabs_mult.
replace (c * (Rabs a' * Rabs b)) with ((c * Rabs a') * Rabs b) by ring.
apply Rmult_le_compat_r; [apply Rabs_pos | exact H].
Qed.

Lemma pmr : forall a b b' c, Rabs b <= c * Rabs b' -> Rabs (a * b) <= c * Rabs (a * b').
Proof.
intros a b b' c H. rewrite (Rmult_comm a b), (Rmult_comm a b'). now apply pml.
Qed.

(* Rounding upward a number <= 0 loses at most eta + rho times its magnitude, and nothing but rho
   times it when the number is a multiple of eta. *)
Lemma RU_lo : forall x, x <= 0 -> (1 - rho) * Rabs x - eta <= Rabs (RU x).
Proof.
intros x H. destruct (RU_gen x) as [A B]. assert (N := RUnp x H).
rewrite (Rabs_left1 x H) in *. rewrite (Rabs_left1 (RU x) N). lra.
Qed.

Lemma RU_rel_lo : forall z, mult emin z -> z <= 0 -> (1 - rho) * Rabs z <= Rabs (RU z).
Proof.
intros z Mz H. destruct (UpwardKRealSumExcess.RU_rel_np emin prec z Mz H) as [A [B C]].
rewrite (Rabs_left1 z H) in *. rewrite (Rabs_left1 (RU z) B). lra.
Qed.

Lemma rho_le64 : (7 <= prec)%Z -> rho <= / 64.
Proof.
intros H. apply Rle_trans with (bpow radix2 (-6)); [apply bpow_le; lia | right; reflexivity].
Qed.

Lemma pow5_le : rho <= / 64 -> (1 + rho) ^ 5 <= 11 / 10.
Proof.
intros H. assert (R0 := rho_gt0).
apply Rle_trans with ((1 + / 64) ^ 5); [apply pow_incr; lra | simpl; lra].
Qed.

Lemma pow4_le : rho <= / 64 -> (1 + 2 * rho) ^ 4 <= 23 / 20.
Proof.
intros H. assert (R0 := rho_gt0).
apply Rle_trans with ((1 + 2 * / 64) ^ 4); [apply pow_incr; lra | simpl; lra].
Qed.

Lemma pow9_le : rho <= / 64 -> (1 + rho) ^ 9 <= 23 / 20.
Proof.
intros H. assert (R0 := rho_gt0).
apply Rle_trans with ((1 + / 64) ^ 9); [apply pow_incr; lra | simpl; lra].
Qed.

Lemma pow9b_le : rho <= / 64 -> (1 + 2 * rho) ^ 9 <= 33 / 25.
Proof.
intros H. assert (R0 := rho_gt0).
apply Rle_trans with ((1 + 2 * / 64) ^ 9); [apply pow_incr; lra | simpl; lra].
Qed.

(* The threshold of the bounds: eta <= rho^(k+1) M gives |p| >= 2^(emin + prec + 2). *)
Lemma rho_pow_bpow : forall n, rho ^ n = bpow radix2 (Z.of_nat n * (1 - prec)).
Proof.
induction n as [|n IH]; [reflexivity|].
change (rho ^ S n) with (rho * rho ^ n). rewrite IH, <- bpow_plus. f_equal.
rewrite Nat2Z.inj_succ. ring.
Qed.

End MulExcess.
