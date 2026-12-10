(* Round-up expansions of k limbs, for every k >= 3, in the real model: the excess of the guarded
   sum over the exact sum, the MIXED bound (docs/developer/design/upward-k.md). Model and
   definitions: UpwardKReal.v; the passes and the network's alignment: UpwardKRealPasses.v and
   UpwardKRealPassesNet.v.

   Proved, with u = 2^-prec, rho = 2u, v = lsum x + lsum y, for canonical operands x and y of
   k >= 3 limbs and the guarded sum gadd m x y with m >= k - 1 gathered levels (the default
   m = k - 1 included), under the two hypotheses of gadd_k_passes, 4 <= prec and
   2k + 1 <= 2^prec, and NO hypothesis on underflow (the term B eta of the claim is zero):
   - gadd_excess: 0 <= lsum (gadd m x y) - v
       <= 2^(k+2) u^k |v| + D_k u^(k+1) (|lsum x| + |lsum y|),
     D_k = sum_D k = 2^(k+2) (3 sum_lev(k) + 8), sum_lev(k) = lev_c 0 (k - 1) 1, an explicit
     recursion (44 at k = 3, 342 at k = 4; so D_3 = 4480, D_4 = 66176);
   - gadd_excess_mixed: the same with the single constant D_k on both terms;
   - gadd_excess_operands: <= D_k (1 + u) u^k (|lsum x| + |lsum y|);
   - gadd_excess_result: <= 2 D_k u^k |v| when |v| >= u (|lsum x| + |lsum y|);
   - gadd_width: an interval sum whose two lanes are guarded sums (the upper bound and the negated
     lower bound) is wider than the exact sum by at most the sum of the two lanes' mixed bounds;
   - add_k_excess_rho, the network before the guard (gadd_k_passes: same value), relative to rho
     and to the HEADS: <= 3 rho^k |v| + (3 sum_lev(k) + 8) rho^(k+1) (|x_0| + |y_0|).
   The magnitudes |x|, |y| are those of the VALUES lsum x, lsum y (in add_k_excess_rho, of the
   heads). The constants are not sharp: the experiment measured D at most 3.87 at k = 3 and 6.53
   at k = 4 (experiments/upward-k/README.md, section 14); the proof bounds every rounding by rho
   times its result and the errors carried to a level by their count.

   At k = 2 nothing new is proved here: gadd m x y = add_k m x y (UpwardKRealInstances.gadd_2), and
   with m = 0 it is Upward2RealSum.add_r (add_k_2_is_add_r), whose excess is at most
   64 u^2 |v| + 16 eta for prec >= 6 (Upward2RealSum.add_r_excess); with m >= 1 (the default
   m = k - 1 = 1) the network gathers level 1 by two_sum_nonpos and no bound is proved for it.

   The proof: the excess is E = H + d_b + d_rn, three roundings, every other operation exact.
   - err_rel, RU_rel: a multiple e of eta with -ulp(w) < e <= 0 has |e| <= rho |w| (if w is
     subnormal, e = 0), so RU z - z <= rho |RU z| for every z a sum of numbers of F: no eta term;
   - heads_exact: s0 = RU(x0 + y0), eps0 = s0 - (x0 + y0) <= rho |s0|; with |b| <= |a| the
     operands of the cascade, every difference n_i is exact when b > 0 (fast2sum_first_exact, as
     b + n_i <= 0); when b <= 0 the head's error is in F (nonpos_error_exact when a <= 0,
     Sterbenz's lemma when a > 0) and the cascade is c_1 = -eps0, then zeros. So
     eps_(i+1) = RU(-eps_i) + eps_i <= rho eps_i: the head excess H = eps_(k-1) is at most
     rho^(k-1) eps0, and |c_i| <= rho^(i-1) eps0;
   - canon_geo, zipw_geo: the limbs of a canonical operand decrease by rho at least, and so do the
     pairs (S_i, E_i) = two_sum_nonpos(x_i, y_i), |E_i| <= rho |S_i|;
   - gather_main: each gathered level is exact, its errors at most rho |t_j| each, their count
     2j - 1; the bottom level's left sum rounds 2k - 3 times, each by at most rho |t_k|: d_b <=
     sum_lev(k) rho^k (eps0 + rho (|x0| + |y0|));
   - the top (v', g) = two_sum(s0, t_1) is exact (head_mult, RU_head_err), |g| <= rho |v'|;
   - renorm_top_excess, renorm_excess: the renormalization of the aligned levels is exact but its
     last sum (vsum_cr, vsum_aligned: each vector sum leaves errors of sum at most rho times its
     input), d_rn <= rho^(k-1) (|g| + |t_2 + ... + t_k|);
   - excess_algebra: with rho <= 1/8 (4 <= prec), |s0| <= 8/7 (|v| + rho (|x0| + |y0|)) and the
     levels below t_1 at most rho^2 (2 |s0| + 3 (|x0| + |y0|)), the three terms add up to the
     bound; head_le_value: |x0| <= 8/7 |lsum x|.
   Every intermediate bound was checked first on the experiment's exact model (integers counting
   eta), experiments/upward-k/py/w2/check_excess.py (README section 16): no failure. *)
From Stdlib Require Import Reals ZArith Lia Lra List Bool.
From Flocq Require Import Core Sterbenz.
From Kairn Require Import Format.
From Kairn Require Upward2RealSum.
From Kairn Require Import UpwardKReal UpwardKRealSum UpwardKRealInvariant UpwardKRealGuard.
From Kairn Require Import UpwardKRealPasses UpwardKRealPassesNet.
Import ListNotations.
Open Scope R_scope.

Section Excess.
Variable emin prec : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.

Notation fexp := (FLT_exp emin prec).
Notation format := (generic_format radix2 fexp).
Notation RU := (round radix2 fexp Zceil).
Notation pred := (pred radix2 fexp).
Notation ulp := (ulp radix2 fexp).
Notation unorm := (Upward2RealSum.upper_normalized emin prec).
Notation two_sum := (Upward2RealSum.two_sum emin prec).
Notation two_sum_nonpos := (Upward2RealSum.two_sum_nonpos emin prec).
Notation add_up := (Upward2RealSum.add_up emin prec).
Notation sub_up := (Upward2RealSum.sub_up emin prec).
Notation rusum_from := (UpwardKReal.rusum_from emin prec).
Notation rusum_left := (UpwardKReal.rusum_left emin prec).
Notation rusum_bottom := (UpwardKReal.rusum_bottom emin prec).
Notation casc := (UpwardKReal.casc emin prec).
Notation heads := (UpwardKReal.heads emin prec).
Notation tsn_from := (UpwardKReal.tsn_from emin prec).
Notation gather := (UpwardKReal.gather emin prec).
Notation vsum := (UpwardKReal.vsum emin prec).
Notation renorm := (UpwardKReal.renorm emin prec).
Notation canonical_k := (UpwardKReal.canonical_k emin prec).
Notation add_k := (UpwardKReal.add_k emin prec).
Notation gadd := (UpwardKReal.gadd emin prec).
Notation mult := UpwardKRealPasses.mult.
Notation qe := (UpwardKRealPasses.qe emin prec).
Notation aligned := (UpwardKRealPasses.aligned emin prec).
Notation guarded := (UpwardKRealPasses.guarded emin prec).
Notation pair_np := (UpwardKRealPassesNet.pair_np emin prec).

Notation Hprec := (UpwardKRealPasses.Hprec prec).
Notation RUf := (UpwardKRealPasses.RUf emin prec).
Notation RUge := (UpwardKRealPasses.RUge emin prec).
Notation RUleast := (UpwardKRealPasses.RUleast emin prec).
Notation RUid := (UpwardKRealPasses.RUid emin prec).
Notation RUnp := (UpwardKRealPasses.RUnp emin prec).
Notation RU_gap := (UpwardKRealPasses.RU_gap emin prec).
Notation qe_ge := (UpwardKRealPasses.qe_ge emin prec).
Notation qe_le := (UpwardKRealPasses.qe_le emin prec).
Notation qe_lt_p := (UpwardKRealPasses.qe_lt_p emin prec).
Notation qe_of_big := (UpwardKRealPasses.qe_of_big emin prec).
Notation qe_normal := (UpwardKRealPasses.qe_normal emin prec).
Notation ulp_qe := (UpwardKRealPasses.ulp_qe emin prec).
Notation mult_qe := (UpwardKRealPasses.mult_qe emin prec).
Notation mult_self := (UpwardKRealPasses.mult_self emin prec).
Notation mult_emin := (UpwardKRealPasses.mult_emin emin prec).
Notation RU_mult := (UpwardKRealPasses.RU_mult emin prec).
Notation fmt_mult := (UpwardKRealPasses.fmt_mult emin prec).
Notation bpow_fmt := (UpwardKRealPasses.bpow_fmt emin prec).
Notation unorm_np := (UpwardKRealPasses.unorm_np emin prec).
Notation canon_cons2 := (UpwardKRealPasses.canon_cons2 emin prec).
Notation vsum_ge_sum := (UpwardKRealPasses.vsum_ge_sum emin prec).
Notation two_sum_exact0 := (UpwardKRealPasses.two_sum_exact0 emin prec).

Notation rho := (bpow radix2 (1 - prec)).
Notation u := (bpow radix2 (- prec)).

(** * Rounding upward, relative to the result, with no term for underflow *)

Lemma rho_pos : 0 < rho.
Proof. apply bpow_gt_0. Qed.

Lemma rho_le8 : (4 <= prec)%Z -> rho <= / 8.
Proof.
intros H. apply Rle_trans with (bpow radix2 (-3)); [apply bpow_le; lia | right; reflexivity].
Qed.

Lemma rho_2u : rho = 2 * u.
Proof.
replace (1 - prec)%Z with (1 + - prec)%Z by ring. rewrite bpow_plus. reflexivity.
Qed.

Lemma lsum_cons : forall a r, lsum (a :: r) = a + lsum r.
Proof. reflexivity. Qed.

Lemma lsum_mult : forall l, Forall format l -> mult emin (lsum l).
Proof.
induction l as [|a l IH]; intros H; cbn [lsum]; [apply UpwardKRealPasses.mult_0|].
apply UpwardKRealPasses.mult_add;
  [apply mult_emin; exact (Forall_inv H) | exact (IH (Forall_inv_tail H))].
Qed.

(* An error e, a multiple of eta, with -ulp(w) < e <= 0, is at most rho |w| in magnitude: if w
   is subnormal, ulp(w) = eta and e = 0; otherwise ulp(w) <= rho |w|. *)
Lemma err_rel : forall w e, mult emin e -> - bpow radix2 (qe w) < e -> e <= 0 ->
  - e <= rho * Rabs w.
Proof.
intros w e Me H1 H2. assert (Hr := rho_pos). assert (Hw := Rabs_pos w).
destruct (Z.eq_dec (qe w) emin) as [Q|Q].
- rewrite Q in H1.
  destruct (Rlt_or_le e 0) as [Neg|Pos].
  + exfalso.
    apply (UpwardKRealPasses.mult_gap emin 0 e (UpwardKRealPasses.mult_0 emin) Me); lra.
  + assert (0 <= rho * Rabs w) by (apply Rmult_le_pos; lra). lra.
- assert (Q' : (emin < qe w)%Z) by (generalize (qe_ge w); lia).
  assert (N := qe_normal w Q').
  assert (E : bpow radix2 (qe w) = rho * bpow radix2 (qe w + prec - 1)).
  { rewrite <- bpow_plus. f_equal. ring. }
  assert (K : rho * bpow radix2 (qe w + prec - 1) <= rho * Rabs w)
    by (apply Rmult_le_compat_l; lra).
  lra.
Qed.

(* RU z - z <= rho |RU z| for z a multiple of eta: no eta term. *)
Lemma RU_rel : forall z, mult emin z -> 0 <= RU z - z <= rho * Rabs (RU z).
Proof.
intros z Mz. assert (G := RUge z). assert (Gap := RU_gap z).
assert (M : mult emin (z - RU z)).
{ apply UpwardKRealPasses.mult_sub; [exact Mz | apply mult_emin, RUf]. }
generalize (err_rel (RU z) (z - RU z) M ltac:(lra) ltac:(lra)). lra.
Qed.

Lemma RU_rel_np : forall z, mult emin z -> z <= 0 ->
  z <= RU z /\ RU z <= 0 /\ RU z - z <= rho * Rabs z.
Proof.
intros z Mz Hz. assert (G := RUge z). assert (N := RUnp z Hz).
destruct (RU_rel z Mz) as [_ K].
assert (A : Rabs (RU z) <= Rabs z) by (rewrite 2!Rabs_left1 by lra; lra).
assert (rho * Rabs (RU z) <= rho * Rabs z)
  by (apply Rmult_le_compat_l; [left; apply rho_pos | exact A]).
split; [exact G|]. split; [exact N | lra].
Qed.

Lemma pred_ge_qe : forall a, format a -> a - bpow radix2 (qe a) <= pred a.
Proof.
intros a Fa. destruct (Rle_or_lt a 0) as [H|H].
- rewrite (UpwardKRealPasses.pred_np emin prec a H). lra.
- assert (P := pred_plus_ulp radix2 fexp a H Fa).
  assert (P0 := pred_ge_0 radix2 fexp a H Fa).
  assert (L : ulp (pred a) <= ulp a).
  { apply (ulp_le radix2 fexp (pred a) a). rewrite 2!Rabs_pos_eq by lra. apply pred_le_id. }
  rewrite <- ulp_qe. lra.
Qed.

Lemma lsum_lb_le : forall B l, Forall (fun e => - B <= e <= 0) l -> - lsum l <= INR (length l) * B.
Proof.
intros B. induction l as [|a l IH]; intros H; cbn [lsum length]; [simpl; lra|].
assert (Ha := Forall_inv H). generalize (IH (Forall_inv_tail H)). rewrite S_INR. lra.
Qed.

(** * The operands *)

(* The tail of a canonical list is at most rho times its head in magnitude. *)
Lemma canon_head_tail : forall a z, canonical_k (a :: z) -> lsum z <= 0 /\ - lsum z <= rho * Rabs a.
Proof.
intros a z C.
destruct (UpwardKRealInvariant.head_round emin prec a z C) as [_ [_ [Hp Hz]]].
assert (Fa : format a) by exact (Forall_inv (proj1 C)).
assert (Fz : Forall format z) by exact (Forall_inv_tail (proj1 C)).
split; [exact Hz|].
apply err_rel; [now apply lsum_mult | | exact Hz].
generalize (pred_ge_qe a Fa). cbn [lsum] in Hp. lra.
Qed.

(* The limbs of a list, each at most rho times the bound of the one above. *)
Fixpoint geo (Z : R) (l : list R) : Prop :=
  match l with
  | [] => True
  | c :: l' => Rabs c <= Z /\ geo (rho * Z) l'
  end.

Lemma geo_mono : forall l Z Z', Z <= Z' -> geo Z l -> geo Z' l.
Proof.
induction l as [|c l IH]; intros Z Z' H G; [exact I|].
destruct G as [G1 G2]. split; [lra|].
apply (IH (rho * Z)); [apply Rmult_le_compat_l; [left; apply rho_pos | exact H] | exact G2].
Qed.

Lemma geo_zeros : forall j Z, 0 <= Z -> geo Z (repeat 0 j).
Proof.
induction j as [|j IH]; intros Z H; [exact I|].
split; [rewrite Rabs_R0; exact H|].
apply IH. apply Rmult_le_pos; [left; apply rho_pos | exact H].
Qed.

Lemma canon_geo : forall z a, canonical_k (a :: z) -> geo (rho * Rabs a) z.
Proof.
induction z as [|b z IH]; intros a C; [exact I|].
assert (C1 : canonical_k (b :: z))
  by exact (UpwardKRealInvariant.canonical_tail emin prec a (b :: z) C).
destruct (canon_head_tail a (b :: z) C) as [_ T].
destruct (canon_head_tail b z C1) as [Hz _].
destruct (canon_cons2 a b z C) as [Fa [Fb [N _]]].
assert (Hb : b <= 0) by exact (unorm_np a b Fa N).
cbn [lsum] in T.
split.
- rewrite Rabs_left1 by exact Hb. lra.
- apply (geo_mono z (rho * Rabs b)); [|exact (IH b C1)].
  apply Rmult_le_compat_l; [left; apply rho_pos|]. rewrite Rabs_left1 by exact Hb. lra.
Qed.

(** * The pairs *)

Fixpoint pgeo (Z : R) (ps : list (R * R)) : Prop :=
  match ps with
  | [] => True
  | p :: ps' => Rabs (fst p) <= Z /\ Rabs (snd p) <= rho * Z /\ pgeo (rho * Z) ps'
  end.

Lemma tsn_pair : forall x y, format x -> format y -> x <= 0 -> y <= 0 ->
  fst (two_sum_nonpos x y) + snd (two_sum_nonpos x y) = x + y /\
  format (fst (two_sum_nonpos x y)) /\ format (snd (two_sum_nonpos x y)) /\
  fst (two_sum_nonpos x y) <= 0 /\ snd (two_sum_nonpos x y) <= 0 /\
  Rabs (fst (two_sum_nonpos x y)) <= Rabs x + Rabs y /\
  Rabs (snd (two_sum_nonpos x y)) <= rho * Rabs (fst (two_sum_nonpos x y)).
Proof.
intros x y Fx Fy Nx Ny.
generalize (Upward2RealSum.two_sum_nonpos_exact emin prec x y Fx Fy Nx Ny).
destruct (two_sum_nonpos x y) as [s e] eqn:E. cbn [fst snd]. intros Ex.
destruct (Upward2RealSum.two_sum_nonpos_spec emin prec x y s e Fx Fy Nx Ny E) as [Hs He].
assert (Gs : x + y <= s) by (rewrite Hs; apply RUge).
assert (Ns : s <= 0) by (rewrite Hs; apply RUnp; lra).
assert (Gap : s - bpow radix2 (qe s) < x + y) by (rewrite Hs; apply RU_gap).
assert (Fs : format s) by (rewrite Hs; apply RUf).
assert (Fe : format e) by (rewrite He; apply RUf).
assert (Ne : e <= 0) by lra.
assert (Re := err_rel s e (mult_emin e Fe) ltac:(lra) Ne).
split; [exact Ex|]. split; [exact Fs|]. split; [exact Fe|]. split; [exact Ns|].
split; [exact Ne|].
split; [rewrite 3!Rabs_left1 by lra; lra|].
rewrite Rabs_left1 by exact Ne. exact Re.
Qed.

Lemma zipw_geo : forall xs ys Zx Zy, length xs = length ys ->
  Forall format xs -> Forall le0r xs -> Forall format ys -> Forall le0r ys ->
  geo Zx xs -> geo Zy ys -> pgeo (Zx + Zy) (zipw two_sum_nonpos xs ys).
Proof.
induction xs as [|x xs IH]; intros [|y ys] Zx Zy Hl Fx Nx Fy Ny Gx Gy; cbn [length] in Hl;
  try lia; cbn [UpwardKReal.zipw pgeo]; [exact I|].
destruct Gx as [Gx1 Gx2]. destruct Gy as [Gy1 Gy2].
assert (Nx0 : x <= 0) by exact (Forall_inv Nx). assert (Ny0 : y <= 0) by exact (Forall_inv Ny).
destruct (tsn_pair x y (Forall_inv Fx) (Forall_inv Fy) Nx0 Ny0) as [_ [_ [_ [_ [_ [A1 A2]]]]]].
split; [lra|]. split.
- assert (rho * Rabs (fst (two_sum_nonpos x y)) <= rho * (Zx + Zy))
    by (apply Rmult_le_compat_l; [left; apply rho_pos | lra]).
  lra.
- replace (rho * (Zx + Zy)) with (rho * Zx + rho * Zy) by ring.
  apply (IH ys (rho * Zx) (rho * Zy));
    [lia | exact (Forall_inv_tail Fx) | exact (Forall_inv_tail Nx) | exact (Forall_inv_tail Fy)
    | exact (Forall_inv_tail Ny) | exact Gx2 | exact Gy2].
Qed.

(** * The heads: the cascade is exact *)

Lemma casc_zero : forall j b n prev, format b -> n - prev = - b -> casc b n prev j = repeat 0 j.
Proof.
induction j as [|j IH]; intros b n prev Fb H; [reflexivity|].
cbn [UpwardKReal.casc repeat].
assert (E1 : sub_up n prev = - b).
{ unfold Upward2RealSum.sub_up. rewrite H. apply RUid. now apply generic_format_opp. }
rewrite E1.
assert (E2 : add_up b (- b) = 0).
{ unfold Upward2RealSum.add_up. replace (b + - b) with 0 by ring. apply RUid, generic_format_0. }
rewrite E2. f_equal. apply IH; [exact Fb | ring].
Qed.

(* With b > 0 and n - prev in F, the differences n_i are exact and the cascade is the chain
   eps_(i+1) = RU(-eps_i) + eps_i <= rho eps_i, eps_0 = -(b + n - prev). *)
Lemma casc_exact : forall j b n prev, format b -> 0 < b -> format (n - prev) ->
  b + n - prev <= 0 ->
  Forall format (casc b n prev j) /\ Forall le0r (casc b n prev j) /\
  geo (- (b + n - prev)) (casc b n prev j) /\
  0 <= lsum (casc b n prev j) - (b + n - prev) <= rho ^ j * (- (b + n - prev)).
Proof.
assert (Hr := rho_pos).
induction j as [|j IH]; intros b n prev Fb Hb Fd Hd.
- cbn [UpwardKReal.casc lsum geo pow]. split; [constructor|]. split; [constructor|].
  split; [exact I | lra].
- cbn [UpwardKReal.casc].
  set (n' := sub_up n prev). set (c := add_up b n').
  assert (En : n' = n - prev) by (unfold n', Upward2RealSum.sub_up; now apply RUid).
  assert (Fn : format n') by (rewrite En; exact Fd).
  assert (Mz : mult emin (b + n'))
    by (apply UpwardKRealPasses.mult_add; apply mult_emin; assumption).
  assert (Ec : c = RU (b + n')) by reflexivity.
  destruct (RU_rel (b + n') Mz) as [R1 R2]. rewrite <- Ec in R1, R2.
  assert (Fc : format c) by (rewrite Ec; apply RUf).
  assert (Nc : c <= 0) by (rewrite Ec; apply RUnp; lra).
  assert (Hn' : Rabs b <= Rabs n')
    by (rewrite Rabs_pos_eq by lra; rewrite Rabs_left1 by lra; lra).
  assert (Fd' : format (n' - c)).
  { replace (n' - c) with (- (RU (n' + b) - n')) by (rewrite Ec, Rplus_comm; ring).
    apply generic_format_opp.
    exact (Upward2RealSum.fast2sum_first_exact emin prec Zceil n' b Fn Fb Hn'). }
  destruct (IH b n' c Fb Hb Fd' ltac:(lra)) as [F [N [G L]]].
  assert (Ac : Rabs c <= - (b + n - prev)) by (rewrite Rabs_left1 by exact Nc; lra).
  assert (K : - (b + n' - c) <= rho * - (b + n - prev)).
  { assert (rho * Rabs c <= rho * - (b + n - prev)) by (apply Rmult_le_compat_l; lra). lra. }
  split; [constructor; assumption|]. split; [constructor; [exact Nc | exact N]|].
  split; [split; [exact Ac | exact (geo_mono _ _ _ K G)]|].
  cbn [lsum pow].
  assert (Pj : 0 <= rho ^ j) by (apply pow_le; lra).
  assert (K2 : rho ^ j * - (b + n' - c) <= rho ^ j * (rho * - (b + n - prev)))
    by (apply Rmult_le_compat_l; lra).
  split; [lra|]. rewrite <- Rmult_assoc, (Rmult_comm (rho ^ j) rho) in K2. lra.
Qed.

(* The heads: s0 = RU(x0 + y0), and with eps0 = s0 - (x0 + y0), the cascade's limbs are a
   geometric list of bound eps0, its excess H = s0 + c_1 + ... + c_n - (x0 + y0) is at most
   rho^n eps0, and the limbs below c_1 sum to at least -rho eps0. *)
Lemma heads_exact : forall x0 y0 n, format x0 -> format y0 -> (2 <= n)%nat ->
  fst (heads x0 y0 n) = RU (x0 + y0) /\
  Forall format (snd (heads x0 y0 n)) /\ Forall le0r (snd (heads x0 y0 n)) /\
  length (snd (heads x0 y0 n)) = n /\
  geo (fst (heads x0 y0 n) - (x0 + y0)) (snd (heads x0 y0 n)) /\
  0 <= fst (heads x0 y0 n) + lsum (snd (heads x0 y0 n)) - (x0 + y0)
    <= rho ^ n * (fst (heads x0 y0 n) - (x0 + y0)) /\
  - lsum (tl (snd (heads x0 y0 n))) <= rho * (fst (heads x0 y0 n) - (x0 + y0)).
Proof.
intros x0 y0 n F0 G0 Hn. assert (Hr := rho_pos).
unfold UpwardKReal.heads.
destruct (two_sum x0 y0) as [s c1] eqn:E.
destruct (Upward2RealSum.two_sum_spec emin prec x0 y0 s c1 F0 G0 E) as [Hs Hc].
destruct n as [|[|n]]; try lia.
cbn [fst snd tl].
assert (M0 : mult emin (x0 + y0))
  by (apply UpwardKRealPasses.mult_add; apply mult_emin; assumption).
destruct (RU_rel (x0 + y0) M0) as [R1 R2]. rewrite <- Hs in R1, R2.
assert (Mm : mult emin (x0 + y0 - s))
  by (apply UpwardKRealPasses.mult_sub; [exact M0 | rewrite Hs; apply mult_emin, RUf]).
destruct (RU_rel (x0 + y0 - s) Mm) as [R3 R4]. rewrite <- Hc in R3, R4.
assert (Fc : format c1) by (rewrite Hc; apply RUf).
assert (Nc : c1 <= 0) by (rewrite Hc; apply RUnp; lra).
assert (Ac : Rabs c1 <= s - (x0 + y0)) by (rewrite Rabs_left1 by exact Nc; lra).
assert (E1 : c1 - (x0 + y0 - s) <= rho * (s - (x0 + y0))).
{ assert (rho * Rabs c1 <= rho * (s - (x0 + y0))) by (apply Rmult_le_compat_l; lra). lra. }
assert (Hcase : forall a b, format a -> format b -> Rabs b <= Rabs a -> a + b = x0 + y0 ->
  Forall format (c1 :: casc b (sub_up a s) c1 (S n)) /\
  Forall le0r (c1 :: casc b (sub_up a s) c1 (S n)) /\
  length (c1 :: casc b (sub_up a s) c1 (S n)) = S (S n) /\
  geo (s - (x0 + y0)) (c1 :: casc b (sub_up a s) c1 (S n)) /\
  0 <= s + lsum (c1 :: casc b (sub_up a s) c1 (S n)) - (x0 + y0)
    <= rho ^ S (S n) * (s - (x0 + y0)) /\
  - lsum (casc b (sub_up a s) c1 (S n)) <= rho * (s - (x0 + y0))).
{ intros a b Fa Fb Bab Eab.
  assert (Es : s = add_up a b) by (rewrite Hs; unfold Upward2RealSum.add_up; now rewrite Eab).
  assert (En : sub_up a s = a - s).
  { rewrite Es at 1. rewrite (Upward2RealSum.sub_up_exact emin prec a b Fa Fb Bab).
    now rewrite <- Es. }
  assert (Fn : format (a - s)) by (rewrite <- En; apply RUf).
  rewrite En.
  assert (Lc : length (c1 :: casc b (a - s) c1 (S n)) = S (S n))
    by (cbn [length]; rewrite (UpwardKRealSum.casc_len emin prec); reflexivity).
  assert (Pn : 0 <= rho ^ S n) by (apply pow_le; lra).
  destruct (Rle_or_lt b 0) as [Hb|Hb].
  - (* b <= 0: the head's error is in F, c_1 is exact and the rest of the cascade is zero *)
    assert (Fd : format (a + b - s)).
    { destruct (Rle_or_lt a 0) as [Ha|Ha].
      - rewrite Es. exact (Upward2RealSum.nonpos_error_exact emin prec a b Fa Fb Ha Hb).
      - assert (Sa : s <= a) by (rewrite Hs, <- Eab; apply RUleast; [exact Fa | lra]).
        destruct (Req_dec s a) as [Esa|Nsa].
        + rewrite Esa. replace (a + b - a) with b by ring. exact Fb.
        + assert (Sab : a + b <= s) by (rewrite Hs, <- Eab; apply RUge).
          assert (Bab' : - b <= a) by (rewrite Rabs_left1 in Bab by exact Hb;
                                        rewrite Rabs_pos_eq in Bab by lra; lra).
          assert (Lsa : s < a) by (destruct (Rle_lt_or_eq_dec s a Sa); [assumption | contradiction]).
          assert (Ms : mult (qe s) s) by (apply mult_self; rewrite Hs; apply RUf).
          assert (Ma : mult (qe s) a).
          { apply mult_qe; [exact Fa|]. rewrite 2!Rabs_pos_eq by lra. lra. }
          assert (Mn : mult (qe s) (a - s)) by (now apply UpwardKRealPasses.mult_sub).
          assert (Nn : bpow radix2 (qe s) <= a - s).
          { destruct (Rlt_or_le (a - s) (bpow radix2 (qe s))) as [K|K]; [exfalso|exact K].
            apply (UpwardKRealPasses.mult_gap (qe s) (a - s) 0 Mn
                     (UpwardKRealPasses.mult_0 (qe s))); lra. }
          assert (Gap : s - bpow radix2 (qe s) < a + b)
            by (rewrite Hs, <- Eab; apply RU_gap).
          replace (a + b - s) with (- (- b - (a - s))) by ring.
          apply generic_format_opp.
          apply (sterbenz radix2 fexp (- b) (a - s));
            [now apply generic_format_opp | exact Fn | lra]. }
    assert (Ec1 : c1 = a + b - s) by (rewrite Hc, <- Eab; now apply RUid).
    rewrite (casc_zero (S n) b (a - s) c1 Fb ltac:(lra)).
    split; [constructor; [exact Fc | apply Forall_forall; intros z Hz;
                                     apply repeat_spec in Hz; subst z; apply generic_format_0]|].
    split; [constructor; [exact Nc | apply Forall_forall; intros z Hz;
                                     apply repeat_spec in Hz; subst z; unfold le0r; lra]|].
    split; [cbn [length]; rewrite repeat_length; reflexivity|].
    split; [split; [exact Ac | apply geo_zeros; apply Rmult_le_pos; lra]|].
    cbn [lsum]. rewrite lsum_repeat0.
    assert (Pn2 : 0 <= rho ^ S (S n) * (s - (x0 + y0))) by (apply Rmult_le_pos; [apply pow_le|]; lra).
    assert (0 <= rho * (s - (x0 + y0))) by (apply Rmult_le_pos; lra).
    split; [split; lra | lra].
  - (* b > 0: the differences n_i are exact *)
    assert (Hn0 : Rabs b <= Rabs (a - s)).
    { assert (Sab : a + b <= s) by (rewrite Hs, <- Eab; apply RUge).
      rewrite Rabs_pos_eq by lra. rewrite Rabs_left1 by lra. lra. }
    assert (Fd : format (a - s - c1)).
    { replace (a - s - c1) with (- (RU (a - s + b) - (a - s))).
      - apply generic_format_opp.
        exact (Upward2RealSum.fast2sum_first_exact emin prec Zceil (a - s) b Fn Fb Hn0).
      - rewrite Hc. replace (a - s + b) with (x0 + y0 - s) by lra. ring. }
    destruct (casc_exact (S n) b (a - s) c1 Fb Hb Fd ltac:(lra)) as [F [N [G L]]].
    split; [constructor; assumption|]. split; [constructor; [exact Nc | exact N]|].
    split; [exact Lc|].
    assert (K : - (b + (a - s) - c1) <= rho * (s - (x0 + y0))) by lra.
    split; [split; [exact Ac | exact (geo_mono _ _ _ K G)]|].
    cbn [lsum].
    assert (K2 : rho ^ S n * - (b + (a - s) - c1) <= rho ^ S n * (rho * (s - (x0 + y0))))
      by (apply Rmult_le_compat_l; lra).
    replace (rho ^ S n * (rho * (s - (x0 + y0)))) with (rho ^ S (S n) * (s - (x0 + y0)))
      in K2 by (cbn [pow]; ring).
    split; [split; lra | lra]. }
destruct (Rle_bool_spec (Rabs y0) (Rabs x0)) as [B|B]; cbv beta iota.
- split; [exact Hs|]. apply Hcase; [assumption | assumption | exact B | ring].
- split; [exact Hs|]. apply Hcase; [assumption | assumption | lra | ring].
Qed.

(** * The levels *)

(* One gathered level: exact, its errors each at most rho |t| in magnitude. *)
Lemma tsn_level : forall acc l, format acc -> acc <= 0 -> Forall format l -> Forall le0r l ->
  fst (tsn_from acc l) + lsum (snd (tsn_from acc l)) = acc + lsum l /\
  format (fst (tsn_from acc l)) /\ fst (tsn_from acc l) <= 0 /\
  Forall format (snd (tsn_from acc l)) /\ Forall le0r (snd (tsn_from acc l)) /\
  length (snd (tsn_from acc l)) = length l /\
  - lsum (snd (tsn_from acc l)) <= INR (length l) * (rho * Rabs (fst (tsn_from acc l))) /\
  Rabs (fst (tsn_from acc l)) <= Rabs acc + Rabs (lsum l).
Proof.
intros acc l Fa Na Fl Nl.
destruct (UpwardKRealPassesNet.tsn_chain emin prec l acc Fa Na Fl Nl)
  as [X1 [X2 [X3 [X4 [X5 X6]]]]].
set (t := fst (tsn_from acc l)) in *. set (errs := snd (tsn_from acc l)) in *.
assert (Ne : Forall le0r errs).
{ apply Forall_impl with (2 := X6). intros q [_ Hq]. exact Hq. }
assert (Le : lsum errs <= 0) by exact (UpwardKRealPasses.lsum_nonpos errs Ne).
assert (Ll := UpwardKRealPasses.lsum_nonpos l Nl).
assert (Nt : t <= 0) by lra.
assert (B : Forall (fun e => - (rho * Rabs t) <= e <= 0) errs).
{ apply Forall_forall. intros e He.
  assert (Fe : format e) by exact (proj1 (Forall_forall _ _) X4 e He).
  destruct (proj1 (Forall_forall _ _) X6 e He) as [E1 E2].
  generalize (err_rel t e (mult_emin e Fe) E1 E2). lra. }
assert (K := lsum_lb_le _ errs B). rewrite X5 in K.
split; [exact X1|]. split; [exact X2|]. split; [exact Nt|]. split; [exact X4|].
split; [exact Ne|]. split; [exact X5|]. split; [exact K|].
rewrite (Rabs_left1 t) by exact Nt. rewrite (Rabs_left1 acc) by exact Na.
rewrite (Rabs_left1 (lsum l)) by exact Ll. lra.
Qed.

(* The left sum rounded upward of terms <= 0: each rounding at most rho times the result. *)
Lemma rusum_from_err : forall l acc, format acc -> acc <= 0 -> Forall format l -> Forall le0r l ->
  acc + lsum l <= rusum_from acc l /\ rusum_from acc l <= 0 /\ format (rusum_from acc l) /\
  rusum_from acc l - (acc + lsum l) <= INR (length l) * (rho * Rabs (rusum_from acc l)).
Proof.
induction l as [|t l IH]; intros acc Fa Na Fl Nl; cbn [UpwardKReal.rusum_from lsum length].
- cbn [INR]. split; [lra|]. split; [exact Na|]. split; [exact Fa | lra].
- assert (Ft := Forall_inv Fl). assert (Nt : t <= 0) by exact (Forall_inv Nl).
  set (a' := add_up acc t).
  assert (Ea : a' = RU (acc + t)) by reflexivity.
  assert (Ma : mult emin (acc + t))
    by (apply UpwardKRealPasses.mult_add; apply mult_emin; assumption).
  destruct (RU_rel (acc + t) Ma) as [G1 G3]. rewrite <- Ea in G1, G3.
  assert (G2 : a' <= 0) by (rewrite Ea; apply RUnp; lra).
  assert (Fa' : format a') by (rewrite Ea; apply RUf).
  destruct (IH a' Fa' G2 (Forall_inv_tail Fl) (Forall_inv_tail Nl)) as [H1 [H2 [H3 H4]]].
  assert (Rr : rusum_from a' l <= a')
    by exact (UpwardKRealPassesNet.rusum_from_le emin prec l a' Fa' (Forall_inv_tail Nl)).
  set (r := rusum_from a' l) in *.
  assert (Aa : rho * Rabs a' <= rho * Rabs r).
  { apply Rmult_le_compat_l; [left; apply rho_pos|]. rewrite 2!Rabs_left1 by lra. lra. }
  rewrite S_INR. split; [lra|]. split; [exact H2|]. split; [exact H3|]. lra.
Qed.

Lemma rusum_left_err : forall l, Forall format l -> Forall le0r l ->
  lsum l <= rusum_left l /\ rusum_left l <= 0 /\ format (rusum_left l) /\
  rusum_left l - lsum l <= INR (length l) * (rho * Rabs (rusum_left l)).
Proof.
intros [|a l] Fl Nl; cbn [UpwardKReal.rusum_left lsum length].
- cbn [INR]. rewrite Rabs_R0. split; [lra|]. split; [lra|].
  split; [apply generic_format_0 | lra].
- destruct (rusum_from_err l a (Forall_inv Fl) (Forall_inv Nl) (Forall_inv_tail Fl)
              (Forall_inv_tail Nl)) as [H1 [H2 [H3 H4]]].
  assert (0 <= rho * Rabs (rusum_from a l))
    by (apply Rmult_le_pos; [left; apply rho_pos | apply Rabs_pos]).
  rewrite S_INR. split; [lra|]. split; [exact H2|]. split; [exact H3 | lra].
Qed.

(* The inputs of the levels: at level i (from 0), |c_i| + |S_i| <= rho^i Z and
   |E_i| <= rho^(i+1) Z. *)
Fixpoint lvl_ok (Z : R) (cs : list R) (ps : list (R * R)) : Prop :=
  match cs, ps with
  | c :: cs', p :: ps' =>
      Rabs c + Rabs (fst p) <= Z /\ Rabs (snd p) <= rho * Z /\ lvl_ok (rho * Z) cs' ps'
  | _, _ => True
  end.

Lemma lvl_of_geo : forall cs ps Zc Zp, length cs = length ps -> 0 <= Zc ->
  geo Zc cs -> pgeo Zp ps -> lvl_ok (Zc + Zp) cs ps.
Proof.
induction cs as [|c cs IH]; intros [|p ps] Zc Zp Hl H0 Gc Gp; cbn [length] in Hl; try lia;
  [exact I|].
destruct Gc as [G1 G2]. destruct Gp as [P1 [P2 P3]].
cbn [lvl_ok]. split; [lra|]. split.
- assert (rho * Zp <= rho * (Zc + Zp))
    by (apply Rmult_le_compat_l; [left; apply rho_pos | lra]).
  lra.
- replace (rho * (Zc + Zp)) with (rho * Zc + rho * Zp) by ring.
  apply IH; [lia | apply Rmult_le_pos; [left; apply rho_pos | exact H0] | exact G2 | exact P3].
Qed.

(* The constant of the bottom level: L the count of the carried errors, n the levels left, G the
   bound of the carried sum (in units of the level's bound, plus one). *)
Fixpoint lev_c (L n G : nat) : nat :=
  match n with
  | O => L * G
  | S n' => lev_c (L + 2) n' (2 + (1 + L) * G)
  end.

(* The levels, gathered (m at least the number of levels): exact but the bottom, whose rounding
   is at most lev_c rho^(n+1) Z. *)
Lemma gather_main : forall cs ps m eprev carries Z G,
  length cs = length ps -> (length cs <= m)%nat ->
  Forall format cs -> Forall le0r cs -> Forall pair_np ps ->
  Forall format eprev -> Forall le0r eprev -> Forall format carries -> Forall le0r carries ->
  0 <= Z -> lvl_ok Z cs ps -> (1 <= G)%nat ->
  - (lsum eprev + lsum carries) <= (INR G - 1) * Z ->
  Forall format (gather m cs ps eprev carries) /\ Forall le0r (gather m cs ps eprev carries) /\
  0 <= lsum (gather m cs ps eprev carries)
       - (lsum cs + lsum (map psum ps) + lsum eprev + lsum carries) <=
    INR (lev_c (length eprev + length carries) (length cs) G) * (rho ^ S (length cs) * Z).
Proof.
assert (Hr := rho_pos).
induction cs as [|c cs IH];
  intros [|[s e] ps] m eprev carries Z G Hl Hm Fc Nc Pp Fe Ne Fk Nk HZ Lv HG Hin;
  cbn [length] in Hl; try lia.
- (* the bottom *)
  cbn [UpwardKReal.gather lsum map length lev_c pow].
  assert (Fl : Forall format (eprev ++ carries)) by (apply Forall_app; split; assumption).
  assert (Nl : Forall le0r (eprev ++ carries)) by (apply Forall_app; split; assumption).
  destruct (rusum_left_err (eprev ++ carries) Fl Nl) as [H1 [H2 [H3 H4]]].
  rewrite UpwardKRealSum.lsum_app in H1, H4. rewrite length_app in H4.
  set (t := rusum_left (eprev ++ carries)) in *.
  split; [constructor; [exact H3 | constructor]|].
  split; [constructor; [exact H2 | constructor]|].
  assert (At : Rabs t <= INR G * Z) by (rewrite Rabs_left1 by exact H2; lra).
  assert (K1 : rho * Rabs t <= rho * (INR G * Z)) by (apply Rmult_le_compat_l; lra).
  assert (K2 : INR (length eprev + length carries) * (rho * Rabs t) <=
               INR (length eprev + length carries) * (rho * (INR G * Z)))
    by (apply Rmult_le_compat_l; [apply pos_INR | exact K1]).
  rewrite mult_INR. split; [lra | lra].
- (* a gathered level *)
  destruct m as [|m]; [cbn [length] in Hm; lia|].
  cbn [UpwardKReal.gather].
  destruct Lv as [Lv1 [Lv2 Lv']]. cbn [fst snd] in Lv1, Lv2.
  assert (Fc0 := Forall_inv Fc). assert (Nc0 : c <= 0) by exact (Forall_inv Nc).
  destruct (Forall_inv Pp) as [Fs [Fe0 [Ns Ne0]]]. cbn [fst snd] in Fs, Fe0, Ns, Ne0.
  assert (Fl' : Forall format (s :: eprev ++ carries))
    by (constructor; [exact Fs | apply Forall_app; split; assumption]).
  assert (Nl' : Forall le0r (s :: eprev ++ carries))
    by (constructor; [exact Ns | apply Forall_app; split; assumption]).
  assert (Le := UpwardKRealPasses.lsum_nonpos eprev Ne).
  assert (Lk := UpwardKRealPasses.lsum_nonpos carries Nk).
  generalize (tsn_level c (s :: eprev ++ carries) Fc0 Nc0 Fl' Nl').
  destruct (tsn_from c (s :: eprev ++ carries)) as [t errs]. cbn [fst snd].
  intros [X1 [X2 [X3 [X4 [X5 [X6 [X7 X8]]]]]]].
  cbn [length lsum] in X1, X6, X7, X8. rewrite length_app in X6, X7.
  rewrite UpwardKRealSum.lsum_app in X1, X8.
  set (L := (length eprev + length carries)%nat) in *.
  assert (As : Rabs (s + (lsum eprev + lsum carries)) <= Rabs s + (INR G - 1) * Z).
  { rewrite Rabs_left1 by lra. rewrite (Rabs_left1 s) by exact Ns. lra. }
  assert (At : Rabs t <= INR G * Z) by lra.
  assert (K1 : rho * Rabs t <= rho * (INR G * Z)) by (apply Rmult_le_compat_l; lra).
  assert (K2 : INR (S L) * (rho * Rabs t) <= INR (S L) * (rho * (INR G * Z)))
    by (apply Rmult_le_compat_l; [apply pos_INR | exact K1]).
  rewrite S_INR in K2, X7.
  assert (Ae : - e <= rho * Z) by (rewrite Rabs_left1 in Lv2 by exact Ne0; exact Lv2).
  assert (Fe1 : Forall format [e]) by (constructor; [exact Fe0 | constructor]).
  assert (Ne1 : Forall le0r [e]) by (constructor; [exact Ne0 | constructor]).
  assert (Hin' : - (lsum [e] + lsum errs) <= (INR (2 + (1 + L) * G) - 1) * (rho * Z)).
  { rewrite plus_INR, mult_INR, plus_INR. cbn [INR lsum]. lra. }
  destruct (IH ps m [e] errs (rho * Z) (2 + (1 + L) * G)%nat ltac:(lia)
              ltac:(cbn [length] in Hm; lia)
              (Forall_inv_tail Fc) (Forall_inv_tail Nc) (Forall_inv_tail Pp) Fe1 Ne1 X4 X5
              ltac:(apply Rmult_le_pos; lra) Lv' ltac:(lia) Hin') as [F' [N' [D1 D2]]].
  replace (length [e] + length errs)%nat with (L + 2)%nat in D2 by (cbn [length]; lia).
  replace (rho ^ S (length cs) * (rho * Z)) with (rho ^ S (S (length cs)) * Z) in D2
    by (cbn [pow]; ring).
  cbn [lev_c lsum map UpwardKRealSum.psum fst snd length] in D1, D2 |- *.
  split; [constructor; [exact X2 | exact F']|].
  split; [constructor; [exact X3 | exact N']|].
  change (psum (s, e)) with (s + e).
  split; lra.
Qed.

(** * The renormalization *)

(* renorm two_sum_nonpos on w :: T, T aligned of K terms: exact but its last sum, whose rounding
   is at most rho^(K-1) |T|, as each vector sum leaves errors of sum at most rho times its input. *)
Lemma renorm_excess : forall K w T, (2 <= K)%nat -> length T = K ->
  format w -> w <= 0 -> Forall format T -> Forall le0r T -> aligned T ->
  0 <= lsum (renorm two_sum_nonpos (w :: T) K) - (w + lsum T) <= rho ^ (K - 1) * Rabs (lsum T).
Proof.
assert (Hr := rho_pos).
induction K as [|K IH]; intros w T HK LT Fw Nw FT NT AT; [lia|].
destruct (Nat.eq_dec K 1) as [E1|E1].
- subst K. destruct T as [|r1 [|r2 [|r3 T]]]; cbn [length] in LT; try lia.
  rewrite (UpwardKRealSum.renorm_two emin prec).
  cbn [UpwardKReal.rusum_bottom].
  set (q := add_up r2 r1).
  assert (Eq : q = RU (r1 + r2)) by (unfold q, Upward2RealSum.add_up; f_equal; ring).
  assert (F1 := Forall_inv FT). assert (F2 := Forall_inv (Forall_inv_tail FT)).
  assert (N1 : r1 <= 0) by exact (Forall_inv NT).
  assert (N2 : r2 <= 0) by exact (Forall_inv (Forall_inv_tail NT)).
  assert (M12 : mult emin (r1 + r2))
    by (apply UpwardKRealPasses.mult_add; apply mult_emin; assumption).
  destruct (RU_rel_np (r1 + r2) M12 ltac:(lra)) as [G1 [G2 G3]]. rewrite <- Eq in G1, G2, G3.
  assert (Fq : format q) by (rewrite Eq; apply RUf).
  generalize (Upward2RealSum.two_sum_nonpos_exact emin prec w q Fw Fq Nw G2).
  destruct (two_sum_nonpos w q) as [z0 z1]. cbn [fst snd lsum]. intros Ex.
  replace (rho ^ (2 - 1)) with rho by (cbn [pow Nat.sub]; ring).
  rewrite !Rplus_0_r. lra.
- assert (HK3 : (3 <= S K)%nat) by lia.
  destruct T as [|t' T']; [cbn [length] in LT; lia|].
  rewrite (UpwardKRealPasses.renorm_tsn_pass emin prec (w :: t' :: T') (S K) HK3
             ltac:(cbn [length]; lia)).
  cbn [Nat.pred]. rewrite lsum_cons.
  rewrite (UpwardKRealPasses.vsum_fst_cons2 emin prec),
    (UpwardKRealPasses.vsum_snd_cons2 emin prec).
  set (T := t' :: T') in *.
  assert (Hne : T <> []) by discriminate.
  assert (EV := UpwardKRealPasses.vsum_cr emin prec T Hne FT NT AT).
  assert (FV : format (fst (vsum T))) by exact (proj1 (UpwardKRealSum.vsum_fmt emin prec T FT)).
  assert (NV : fst (vsum T) <= 0) by exact (UpwardKRealSum.vsum_fst_nonpos emin prec T NT).
  assert (FT2 : Forall format (snd (vsum T)))
    by exact (proj2 (UpwardKRealSum.vsum_fmt emin prec T FT)).
  assert (NT2 : Forall le0r (snd (vsum T)))
    by exact (UpwardKRealSum.vsum_err_nonpos emin prec T FT).
  assert (AT2 : aligned (snd (vsum T)))
    by exact (UpwardKRealPasses.vsum_aligned emin prec T FT NT AT).
  assert (LT2 : length (snd (vsum T)) = K)
    by (rewrite (UpwardKRealPasses.vsum_len emin prec), LT; reflexivity).
  assert (XV := UpwardKRealPasses.vsum_exact emin prec T FT NT).
  set (V := fst (vsum T)) in *. set (T2 := snd (vsum T)) in *.
  destruct (tsn_pair w V Fw FV Nw NV) as [Ex [_ [Fw' [_ [Nw' _]]]]].
  assert (Ez := Upward2RealSum.two_sum_nonpos_fst emin prec w V).
  rewrite Ez in Ex.
  set (w' := snd (two_sum_nonpos w V)) in *.
  destruct (IH w' T2 ltac:(lia) LT2 Fw' Nw' FT2 NT2 AT2) as [R1 R2].
  assert (L0 : lsum T <= 0) by exact (UpwardKRealPasses.lsum_nonpos T NT).
  destruct (RU_rel_np (lsum T) (lsum_mult T FT) L0) as [G1 [G2 G3]].
  rewrite <- EV in G1, G2, G3.
  assert (A2 : Rabs (lsum T2) <= rho * Rabs (lsum T))
    by (rewrite (Rabs_left1 (lsum T2)) by lra; lra).
  assert (K3 : rho ^ (K - 1) * Rabs (lsum T2) <= rho ^ (K - 1) * (rho * Rabs (lsum T)))
    by (apply Rmult_le_compat_l; [apply pow_le; lra | exact A2]).
  assert (PK : rho ^ (S K - 1) = rho ^ (K - 1) * rho).
  { replace (S K - 1)%nat with (S (K - 1)) by lia. cbn [pow]. ring. }
  rewrite PK. lra.
Qed.

(* The first step of the renormalization, two_sum(v, V): exact when v is a multiple of ulp(V),
   V the vector sum of the aligned c. *)
Lemma renorm_top_excess : forall K v c, (3 <= K)%nat -> length c = K ->
  format v -> Forall format c -> Forall le0r c -> aligned c -> mult (qe (fst (vsum c))) v ->
  0 <= lsum (renorm two_sum (v :: c) K) - (v + lsum c) <= rho ^ (K - 1) * Rabs (lsum c).
Proof.
intros K v c HK Lc Fv Fc Nc Ac Mv. assert (Hr := rho_pos).
destruct c as [|c0 rest]; [cbn [length] in Lc; lia|].
destruct K as [|[|[|K]]]; try lia.
rewrite (UpwardKRealSum.renorm_pass emin prec).
set (c := c0 :: rest) in *.
assert (Hne : c <> []) by discriminate.
assert (EV := UpwardKRealPasses.vsum_cr emin prec c Hne Fc Nc Ac).
assert (FV : format (fst (vsum c))) by exact (proj1 (UpwardKRealSum.vsum_fmt emin prec c Fc)).
assert (NV : fst (vsum c) <= 0) by exact (UpwardKRealSum.vsum_fst_nonpos emin prec c Nc).
assert (Fes : Forall format (snd (vsum c)))
  by exact (proj2 (UpwardKRealSum.vsum_fmt emin prec c Fc)).
assert (Nes : Forall le0r (snd (vsum c)))
  by exact (UpwardKRealSum.vsum_err_nonpos emin prec c Fc).
assert (Aes : aligned (snd (vsum c)))
  by exact (UpwardKRealPasses.vsum_aligned emin prec c Fc Nc Ac).
assert (Les : length (snd (vsum c)) = S (S K))
  by (rewrite (UpwardKRealPasses.vsum_len emin prec), Lc; reflexivity).
assert (Xs := UpwardKRealPasses.vsum_exact emin prec c Fc Nc).
generalize EV FV NV Fes Nes Aes Les Xs Mv.
destruct (vsum c) as [V es]. cbn [fst snd].
clear EV FV NV Fes Nes Aes Les Xs Mv.
intros EV FV NV Fes Nes Aes Les Xs Mv.
destruct (two_sum v V) as [z0 w1] eqn:E. cbv beta iota.
destruct (Upward2RealSum.two_sum_spec emin prec v V z0 w1 Fv FV E) as [Hz Hw].
assert (Ew : w1 = v + V - z0)
  by (rewrite Hw; exact (UpwardKRealPasses.RU_head_err emin prec v V z0 Fv FV NV Mv Hz)).
assert (Gz : v + V <= z0) by (rewrite Hz; apply RUge).
assert (Nw : w1 <= 0) by lra.
assert (Fw : format w1) by (rewrite Hw; apply RUf).
destruct (renorm_excess (S (S K)) w1 es ltac:(lia) Les Fw Nw Fes Nes Aes) as [R1 R2].
rewrite (lsum_cons z0).
assert (Lc0 : lsum c <= 0) by exact (UpwardKRealPasses.lsum_nonpos c Nc).
destruct (RU_rel_np (lsum c) (lsum_mult c Fc) Lc0) as [G1 [G2 G3]].
rewrite <- EV in G1, G2, G3.
assert (Aes' : Rabs (lsum es) <= rho * Rabs (lsum c)).
{ rewrite (Rabs_left1 (lsum es)) by lra. lra. }
assert (K3 : rho ^ (S (S K) - 1) * Rabs (lsum es) <=
             rho ^ (S (S K) - 1) * (rho * Rabs (lsum c)))
  by (apply Rmult_le_compat_l; [apply pow_le; lra | exact Aes']).
assert (PK : rho ^ (S (S (S K)) - 1) = rho ^ (S (S K) - 1) * rho).
{ replace (S (S (S K)) - 1)%nat with (S (S (S K) - 1)) by lia. cbn [pow]. ring. }
rewrite PK. lra.
Qed.

(** * The bound *)

Lemma abs_le_shift : forall a b c, 0 <= - b <= c -> Rabs a <= Rabs (a + b) + c.
Proof. intros a b c [H1 H2]. unfold Rabs. destruct (Rcase_abs a), (Rcase_abs (a + b)); lra. Qed.

Lemma abs_ge_shift : forall a b c, 0 <= - b <= c -> Rabs a - c <= Rabs (a + b).
Proof. intros a b c [H1 H2]. unfold Rabs. destruct (Rcase_abs a), (Rcase_abs (a + b)); lra. Qed.

Lemma abs_le_add : forall a e, 0 <= e -> Rabs (a + e) <= Rabs a + e.
Proof. intros a e H. unfold Rabs. destruct (Rcase_abs a), (Rcase_abs (a + e)); lra. Qed.

Lemma pow_rho_le1 : forall j, rho ^ j <= 1.
Proof.
assert (Hr := rho_pos).
assert (H1 : rho <= 1).
{ apply Rle_trans with (bpow radix2 0); [apply bpow_le; generalize Hprec; lia | right; reflexivity]. }
induction j as [|j IH]; cbn [pow]; [lra|].
assert (0 <= rho ^ j) by (apply pow_le; lra).
assert (rho * rho ^ j <= 1 * 1) by (apply Rmult_le_compat; lra). lra.
Qed.

Lemma pow_rho_le2 : forall j, (2 <= j)%nat -> rho ^ j <= rho * rho.
Proof.
assert (Hr := rho_pos).
intros [|[|j]] H; try lia. cbn [pow].
assert (K := pow_rho_le1 j). assert (0 <= rho ^ j) by (apply pow_le; lra).
assert (rho * rho ^ j <= rho * 1) by (apply Rmult_le_compat_l; lra).
assert (rho * (rho * rho ^ j) <= rho * (rho * 1)) by (apply Rmult_le_compat_l; lra).
lra.
Qed.

(* The arithmetic of the bound: r = rho, P = rho^(k-1), and the pieces of the excess. *)
Lemma excess_algebra : forall r P b sg X V Wv e0 H db T g drn,
  0 < r -> r <= / 8 -> 0 <= P -> P <= r * r -> 0 <= b ->
  0 <= sg -> 0 <= X -> 0 <= V -> 0 <= Wv ->
  0 <= e0 -> e0 <= r * sg -> sg <= V + r * X + e0 -> sg <= X + e0 ->
  0 <= H -> H <= P * e0 ->
  0 <= db -> db <= b * (r * P) * (e0 + r * X) ->
  0 <= T -> T <= 2 * r * e0 + 3 * (r * r) * X ->
  0 <= g -> g <= r * Wv ->
  0 <= drn -> drn <= P * (g + T) ->
  Wv <= V + H + db + g + T ->
  H + db + drn <= 3 * (r * P) * V + (3 * b + 8) * (r * r * P) * X.
Proof.
intros r P b sg X V Wv e0 H db T g drn Hr Hr8 HP HPr Hb Hsg HX HV HWv He0 He0s Hs1 Hs2
  HH0 HH Hdb0 Hdb HT0 HT Hg0 Hg Hd0 Hd HW.
assert (K1 : r * sg <= / 8 * sg) by (apply Rmult_le_compat_r; lra).
assert (S1 : sg <= 8 / 7 * (V + r * X)) by lra.
assert (S2 : sg <= 8 / 7 * X) by lra.
assert (E1 : r * sg <= r * (8 / 7 * (V + r * X))) by (apply Rmult_le_compat_l; lra).
assert (E2 : r * sg <= r * (8 / 7 * X)) by (apply Rmult_le_compat_l; lra).
assert (H1 : P * e0 <= P * (r * (8 / 7 * (V + r * X)))) by (apply Rmult_le_compat_l; lra).
assert (Q3 : 0 <= r * P) by (apply Rmult_le_pos; lra).
assert (Pb : 0 <= b * (r * P)) by (apply Rmult_le_pos; lra).
assert (D1 : b * (r * P) * (e0 + r * X) <= b * (r * P) * (r * (8 / 7 * X) + r * X))
  by (apply Rmult_le_compat_l; lra).
assert (T1 : r * e0 <= r * (r * (8 / 7 * X))) by (apply Rmult_le_compat_l; lra).
assert (T2 : T <= 37 / 7 * (r * r * X)) by lra.
assert (T3 : P * T <= P * (37 / 7 * (r * r * X))) by (apply Rmult_le_compat_l; lra).
assert (K2 : r * Wv <= / 8 * Wv) by (apply Rmult_le_compat_r; lra).
assert (W1 : Wv <= 8 / 7 * (V + H + db + T)) by lra.
assert (Q1 : r * r <= / 8 * / 8) by (apply Rmult_le_compat; lra).
assert (Q2 : r * P <= / 8 * (r * r)) by (apply Rmult_le_compat; lra).
assert (G1 : P * g <= P * (r * Wv)) by (apply Rmult_le_compat_l; lra).
assert (G2 : P * r * Wv <= P * r * (8 / 7 * (V + H + db + T)))
  by (apply Rmult_le_compat_l; [apply Rmult_le_pos|]; lra).
assert (G3 : r * P * H <= / 512 * H) by (apply Rmult_le_compat_r; lra).
assert (G4 : r * P * db <= / 512 * db) by (apply Rmult_le_compat_r; lra).
assert (G5 : r * P * T <= r * P * (37 / 7 * (r * r * X))) by (apply Rmult_le_compat_l; lra).
assert (B0 : 0 <= r * r * P * X) by (repeat apply Rmult_le_pos; lra).
assert (G6 : r * (r * r * P * X) <= / 8 * (r * r * P * X)) by (apply Rmult_le_compat_r; lra).
assert (A0 : 0 <= r * P * V) by (repeat apply Rmult_le_pos; lra).
assert (B1 : 0 <= b * (r * r * P * X)) by (apply Rmult_le_pos; lra).
lra.
Qed.

(* The constant of the bottom level for k limbs: 44 at k = 3, 342 at k = 4. *)
Definition sum_lev (k : nat) : nat := lev_c 0 (k - 1) 1.

Lemma sum_lev_3 : sum_lev 3 = 44%nat.
Proof. reflexivity. Qed.

Lemma sum_lev_4 : sum_lev 4 = 342%nat.
Proof. reflexivity. Qed.

(* The excess of the network, for k >= 3 limbs and m >= k - 1 gathered levels, relative to rho = 2u:
   3 rho^k |v| + (3 sum_lev(k) + 8) rho^(k+1) (|x0| + |y0|), with no term for underflow. *)
Theorem add_k_excess_rho : forall m x y, length x = length y -> (3 <= length x)%nat ->
  (length x - 1 <= m)%nat -> canonical_k x -> canonical_k y -> (4 <= prec)%Z ->
  (2 * Z.of_nat (length x) + 1 <= 2 ^ prec)%Z ->
  0 <= lsum (add_k m x y) - (lsum x + lsum y) <=
    3 * rho ^ length x * Rabs (lsum x + lsum y) +
    (3 * INR (sum_lev (length x)) + 8) * rho ^ S (length x) * (Rabs (hd 0 x) + Rabs (hd 0 y)).
Proof.
intros m x y Hl Hk Hm Cx Cy Hp4 Hpow.
assert (Hp := Hprec). assert (Hr := rho_pos). assert (Hr8 := rho_le8 Hp4).
destruct x as [|x0 [|x1 xs]]; cbn [length] in Hk; try lia.
destruct y as [|y0 [|y1 ys]]; cbn [length] in Hl; try lia.
cbn [length hd] in Hm, Hpow |- *.
destruct (canon_cons2 _ _ _ Cx) as [Fx0 [Fx1 [Nx01 Cx1]]].
destruct (canon_cons2 _ _ _ Cy) as [Fy0 [Fy1 [Ny01 Cy1]]].
assert (Nxs : Forall le0r (x1 :: xs))
  by exact (UpwardKRealPassesNet.canon_tail_np emin prec _ x0 Cx).
assert (Nys : Forall le0r (y1 :: ys))
  by exact (UpwardKRealPassesNet.canon_tail_np emin prec _ y0 Cy).
assert (Fxs : Forall format (x1 :: xs)) by exact (proj1 Cx1).
assert (Fys : Forall format (y1 :: ys)) by exact (proj1 Cy1).
assert (Hx1 : x1 <= 0) by exact (Forall_inv Nxs).
assert (Hy1 : y1 <= 0) by exact (Forall_inv Nys).
unfold Upward2RealSum.upper_normalized in Nx01, Ny01.
assert (Bx1 : - bpow radix2 (qe x0) < x1)
  by (generalize (RU_gap (x0 + x1)); rewrite <- Nx01; lra).
assert (By1 : - bpow radix2 (qe y0) < y1)
  by (generalize (RU_gap (y0 + y1)); rewrite <- Ny01; lra).
assert (Hbound : INR (length (@nil R) + 2 * S (length xs) + 4) <= bpow radix2 prec).
{ rewrite INR_IZR_INZ. apply UpwardKRealPassesNet.bpow_of_Z; [lia|].
  assert (E2 : (2 ^ prec = 2 * 2 ^ (prec - 1))%Z)
    by (rewrite <- Z.pow_succ_r by lia; f_equal; lia).
  cbn [length] in Hpow |- *. lia. }
(* the operands *)
destruct (canon_head_tail x0 (x1 :: xs) Cx) as [Tx0 Tx].
destruct (canon_head_tail y0 (y1 :: ys) Cy) as [Ty0 Ty].
destruct (canon_head_tail x1 xs Cx1) as [Txs0 Txs].
destruct (canon_head_tail y1 ys Cy1) as [Tys0 Tys].
assert (Gx := canon_geo (x1 :: xs) x0 Cx).
assert (Gy := canon_geo (y1 :: ys) y0 Cy).
assert (Ax1 : Rabs x1 <= rho * Rabs x0) by exact (proj1 Gx).
assert (Ay1 : Rabs y1 <= rho * Rabs y0) by exact (proj1 Gy).
assert (Rx0 : 0 <= rho * Rabs x0) by (apply Rmult_le_pos; [lra | apply Rabs_pos]).
assert (Ry0 : 0 <= rho * Rabs y0) by (apply Rmult_le_pos; [lra | apply Rabs_pos]).
(* the heads *)
rewrite (UpwardKRealSum.add_k_cons2 emin prec). cbn [length].
destruct (heads_exact x0 y0 (S (length xs)) Fx0 Fy0 ltac:(lia))
  as [Hs0 [Fcs [Ncs [Lcs [Gcs [Hh Htl]]]]]].
destruct (UpwardKRealPassesNet.heads_ok emin prec x0 y0 (S (length xs)) Fx0 Fy0 ltac:(lia))
  as [_ [Hc1 [_ [_ [Tcs _]]]]].
revert Hs0 Fcs Ncs Lcs Gcs Hh Htl Hc1 Tcs.
destruct (heads x0 y0 (S (length xs))) as [s0 cs]. cbn [fst snd].
intros Hs0 Fcs Ncs Lcs Gcs Hh Htl Hc1 Tcs.
destruct cs as [|c1 cs']; [cbn [length] in Lcs; lia|]. cbn [hd tl] in Hc1, Htl.
assert (Fs0 : format s0) by (rewrite Hs0; apply RUf).
assert (Fc1 : format c1) by exact (Forall_inv Fcs).
assert (Nc1 : c1 <= 0) by exact (Forall_inv Ncs).
assert (Ac1 : Rabs c1 <= s0 - (x0 + y0)) by exact (proj1 Gcs).
assert (M0 : mult emin (x0 + y0))
  by (apply UpwardKRealPasses.mult_add; apply mult_emin; assumption).
destruct (RU_rel (x0 + y0) M0) as [E0a E0b]. rewrite <- Hs0 in E0a, E0b.
(* the pairs *)
destruct (UpwardKRealPassesNet.zipw_ok emin prec (x1 :: xs) (y1 :: ys) ltac:(cbn [length]; lia)
            Cx1 Cy1 Nxs Nys) as [Sz [Pz Tz]].
assert (Pg := zipw_geo (x1 :: xs) (y1 :: ys) (rho * Rabs x0) (rho * Rabs y0)
                ltac:(cbn [length]; lia) Fxs Nxs Fys Nys Gx Gy).
destruct (tsn_pair x1 y1 Fx1 Fy1 Hx1 Hy1) as [P1e [_ [_ [P1n [P1En [P1s P1E]]]]]].
rewrite (Upward2RealSum.two_sum_nonpos_fst emin prec) in P1e, P1n, P1s, P1E.
set (ps := zipw two_sum_nonpos (x1 :: xs) (y1 :: ys)) in *.
assert (Lps : length ps = S (length xs)) by (unfold ps; apply zipw_len; cbn [length]; lia).
assert (Fps : Forall (fun p => format (fst p) /\ format (snd p)) ps).
{ apply Forall_impl with (2 := Pz). intros p [F1 [F2 _]]. split; assumption. }
(* the levels *)
assert (Ht1 : hd 0 (gather m (c1 :: cs') ps [] []) = RU (c1 + RU (x1 + y1))).
{ change ps with (two_sum_nonpos x1 y1 :: zipw two_sum_nonpos xs ys).
  rewrite (UpwardKRealPassesNet.gather_head emin prec),
    (Upward2RealSum.two_sum_nonpos_fst emin prec).
  reflexivity. }
assert (Lg : length (gather m (c1 :: cs') ps [] []) = S (S (length xs)))
  by (rewrite (UpwardKRealPassesNet.gather_len emin prec); cbn [length] in *; lia).
destruct (UpwardKRealPassesNet.gather_lev emin prec (c1 :: cs') ps m [] [] ltac:(lia)
            Fcs Ncs Tcs Pz Tz (Forall_nil _) (Forall_nil _) ltac:(cbn [length]; lia)
            (Forall_nil _) (Forall_nil _) ltac:(rewrite Lcs; exact Hbound)) as [NT LT].
assert (FT := UpwardKRealSum.gather_fmt emin prec (c1 :: cs') ps m [] [] Fcs Fps
                (Forall_nil _) (Forall_nil _)).
set (eps0 := s0 - (x0 + y0)) in *.
assert (Lv : lvl_ok (eps0 + (rho * Rabs x0 + rho * Rabs y0)) (c1 :: cs') ps)
  by (apply lvl_of_geo; [lia | lra | exact Gcs | exact Pg]).
destruct (gather_main (c1 :: cs') ps m [] [] (eps0 + (rho * Rabs x0 + rho * Rabs y0)) 1
            ltac:(lia) ltac:(lia) Fcs Ncs Pz (Forall_nil _) (Forall_nil _)
            (Forall_nil _) (Forall_nil _) ltac:(lra) Lv (le_n 1) ltac:(cbn [lsum INR]; lra))
  as [_ [_ [D1 D2]]].
rewrite Lcs in D2.
change (lev_c (length (@nil R) + length (@nil R)) (S (length xs)) 1)
  with (sum_lev (S (S (length xs)))) in D2.
change (lsum (@nil R)) with 0 in D1, D2.
revert Ht1 Lg NT LT FT D1 D2.
destruct (gather m (c1 :: cs') ps [] []) as [|t1 trest]; intros Ht1 Lg NT LT FT D1 D2;
  [cbn [length] in Lg; lia|].
cbn [hd] in Ht1. cbv beta iota.
destruct LT as [LT1 LT'].
assert (Ft1 := Forall_inv FT). assert (Ftr := Forall_inv_tail FT).
assert (Nt1 : t1 <= 0) by exact (Forall_inv NT). assert (Ntr := Forall_inv_tail NT).
destruct trest as [|t2 trest']; [cbn [length] in Lg; lia|].
(* the top two_sum: exact *)
destruct (two_sum s0 t1) as [v g] eqn:Evg.
destruct (Upward2RealSum.two_sum_spec emin prec s0 t1 v g Fs0 Ft1 Evg) as [Hv Hg].
assert (Fv : format v) by (rewrite Hv; apply RUf).
assert (Fg : format g) by (rewrite Hg; apply RUf).
assert (Gv : s0 + t1 <= v) by (rewrite Hv; apply RUge).
assert (Ng : g <= 0) by (rewrite Hg; apply RUnp; lra).
assert (HT : Rabs t1 < Rabs (RU (x0 + y0 - RU (x0 + y0))) + bpow radix2 (qe x0) +
                       bpow radix2 (qe y0)).
{ rewrite <- Hc1.
  generalize (RUge (c1 + RU (x1 + y1))) (RUge (x1 + y1)). rewrite <- Ht1. intros G1 G2.
  rewrite 2!Rabs_left1 by lra. lra. }
assert (Ms0 : mult (qe t1) s0)
  by (rewrite Hs0; now apply (UpwardKRealPassesNet.head_mult emin prec Hp4)).
assert (Mt1 : mult (qe t1) t1) by (now apply mult_self).
assert (Mst : mult (qe t1) (s0 + t1)) by (now apply UpwardKRealPasses.mult_add).
assert (Mv : mult (qe t1) v) by (rewrite Hv; apply RU_mult; [apply qe_ge | exact Mst]).
assert (Mg : mult (qe t1) g).
{ rewrite Hg. apply RU_mult; [apply qe_ge|]. now apply UpwardKRealPasses.mult_sub. }
assert (Atr := UpwardKRealPassesNet.lev_aligned emin prec _ Ftr Ntr LT').
assert (Ac : aligned (g :: t2 :: trest')).
{ rewrite (UpwardKRealPasses.aligned_cons2 emin prec). split; [|exact Atr].
  apply (UpwardKRealPasses.mult_le (qe t1)); [|exact Mg].
  apply qe_lt_p; [apply qe_ge|].
  assert (G := vsum_ge_sum (t2 :: trest') Ftr Ntr).
  assert (N0 := UpwardKRealSum.vsum_fst_nonpos emin prec (t2 :: trest') Ntr).
  rewrite Rabs_left1 by exact N0. lra. }
assert (Fc : Forall format (g :: t2 :: trest')) by (constructor; assumption).
assert (Nc : Forall le0r (g :: t2 :: trest')) by (constructor; [exact Ng | exact Ntr]).
assert (MvV : mult (qe (fst (vsum (g :: t2 :: trest')))) v).
{ assert (GV := vsum_ge_sum (g :: t2 :: trest') Fc Nc).
  assert (NV := UpwardKRealSum.vsum_fst_nonpos emin prec (g :: t2 :: trest') Nc).
  set (V := fst (vsum (g :: t2 :: trest'))) in *.
  change (lsum (g :: t2 :: trest')) with (g + lsum (t2 :: trest')) in GV.
  destruct (Rlt_or_le (Rabs V) (bpow radix2 (qe t1 + prec))) as [Small|Large].
  - apply (UpwardKRealPasses.mult_le (qe t1)); [|exact Mv].
    apply qe_lt_p; [apply qe_ge | exact Small].
  - rewrite Rabs_left1 in Large by exact NV.
    assert (Gneg : g < 0) by lra.
    assert (NF : ~ format (s0 + t1)).
    { intros K. rewrite (two_sum_exact0 s0 t1 Fs0 Ft1 K) in Evg.
      injection Evg as _ E0. lra. }
    assert (Big : bpow radix2 (qe t1 + prec) < Rabs (s0 + t1)).
    { destruct (Rlt_or_le (bpow radix2 (qe t1 + prec)) (Rabs (s0 + t1))) as [K|K]; [exact K|].
      exfalso. apply NF. apply (fmt_mult (qe t1)); [apply qe_ge | exact Mst | exact K]. }
    assert (Fb : format (bpow radix2 (qe t1 + prec)))
      by (apply bpow_fmt; generalize (qe_ge t1); lia).
    assert (Av : bpow radix2 (qe t1 + prec) <= Rabs v).
    { destruct (Rle_or_lt 0 (s0 + t1)) as [P|P].
      - rewrite Rabs_pos_eq in Big by exact P. rewrite Rabs_pos_eq by lra. lra.
      - rewrite Rabs_left in Big by exact P.
        assert (K : v <= - bpow radix2 (qe t1 + prec)).
        { rewrite Hv. apply RUleast; [now apply generic_format_opp | lra]. }
        rewrite Rabs_left1 by (generalize (bpow_gt_0 radix2 (qe t1 + prec)); lra). lra. }
    assert (Qv : (qe t1 + 1 <= qe v)%Z).
    { apply qe_of_big; [generalize (qe_ge t1); lia|].
      replace (qe t1 + 1 + prec - 1)%Z with (qe t1 + prec)%Z by ring. exact Av. }
    assert (Gg : - bpow radix2 (qe v) < g).
    { assert (K1 : s0 + t1 - v <= g) by (rewrite Hg; apply RUge).
      generalize (RU_gap (s0 + t1)). rewrite <- Hv. lra. }
    apply (UpwardKRealPasses.mult_le (qe v)); [|now apply mult_self].
    apply qe_lt_p; [apply qe_ge|].
    assert (B1 : bpow radix2 (qe v) <= bpow radix2 (qe v + prec - 1)) by (apply bpow_le; lia).
    assert (B2 : bpow radix2 (qe t1 + prec) <= bpow radix2 (qe v + prec - 1))
      by (apply bpow_le; lia).
    assert (B3 : bpow radix2 (qe v + prec) = 2 * bpow radix2 (qe v + prec - 1))
      by (rewrite <- UpwardKRealPasses.bpow_2; f_equal; ring).
    rewrite Rabs_left1 by exact NV. lra. }
assert (Ex1 : g = s0 + t1 - v)
  by (rewrite Hg; exact (UpwardKRealPasses.RU_head_err emin prec s0 t1 v Fs0 Ft1 Nt1 Ms0 Hv)).
assert (Gg : - bpow radix2 (qe v) < g) by (generalize (RU_gap (s0 + t1)); rewrite <- Hv; lra).
assert (Ag : - g <= rho * Rabs v) by exact (err_rel v g (mult_emin g Fg) Gg Ng).
(* the renormalization *)
destruct (renorm_top_excess (S (S (length xs))) v (g :: t2 :: trest') ltac:(lia)
            ltac:(cbn [length] in Lg |- *; lia) Fv Fc Nc Ac MvV) as [Rn1 Rn2].
replace (S (S (length xs)) - 1)%nat with (S (length xs)) in Rn2 by lia.
assert (Lc0 : lsum (g :: t2 :: trest') <= 0) by exact (UpwardKRealPasses.lsum_nonpos _ Nc).
rewrite (Rabs_left1 (lsum (g :: t2 :: trest'))) in Rn2 by exact Lc0.
(* the first level: t1 = RU(c1 + S1) *)
assert (Mc1S : mult emin (c1 + RU (x1 + y1)))
  by (apply UpwardKRealPasses.mult_add; apply mult_emin; [exact Fc1 | apply RUf]).
destruct (RU_rel (c1 + RU (x1 + y1)) Mc1S) as [Te1 Te2]. rewrite <- Ht1 in Te1, Te2.
set (S1 := RU (x1 + y1)) in *. set (E1 := snd (two_sum_nonpos x1 y1)) in *.
assert (At1 : Rabs t1 <= Rabs c1 + Rabs S1).
{ rewrite (Rabs_left1 t1) by exact Nt1. rewrite (Rabs_left1 c1) by exact Nc1.
  rewrite (Rabs_left1 S1) by exact P1n. lra. }
(* the sums, kept as atoms *)
assert (LX : lsum (x1 :: xs) = x1 + lsum xs) by reflexivity.
assert (LY : lsum (y1 :: ys) = y1 + lsum ys) by reflexivity.
assert (LX0 : lsum (x0 :: x1 :: xs) = x0 + lsum (x1 :: xs)) by reflexivity.
assert (LY0 : lsum (y0 :: y1 :: ys) = y0 + lsum (y1 :: ys)) by reflexivity.
assert (LC : lsum (c1 :: cs') = c1 + lsum cs') by reflexivity.
assert (LT12 : lsum (t1 :: t2 :: trest') = t1 + lsum (t2 :: trest')) by reflexivity.
assert (LG : lsum (g :: t2 :: trest') = g + lsum (t2 :: trest')) by reflexivity.
assert (Lt2 : lsum (t2 :: trest') <= 0) by exact (UpwardKRealPasses.lsum_nonpos _ Ntr).
set (VV := lsum (x0 :: x1 :: xs) + lsum (y0 :: y1 :: ys)).
set (P := rho ^ S (length xs)).
set (b := INR (sum_lev (S (S (length xs))))).
set (R := lsum (renorm two_sum (v :: g :: t2 :: trest') (S (S (length xs))))) in *.
(* the bound on the levels below t1 *)
assert (K1 : rho * Rabs t1 <= rho * (eps0 + (rho * Rabs x0 + rho * Rabs y0)))
  by (apply Rmult_le_compat_l; lra).
assert (K2 : rho * Rabs S1 <= rho * (rho * Rabs x0 + rho * Rabs y0))
  by (apply Rmult_le_compat_l; lra).
assert (K3 : rho * Rabs x1 <= rho * (rho * Rabs x0)) by (apply Rmult_le_compat_l; lra).
assert (K4 : rho * Rabs y1 <= rho * (rho * Rabs y0)) by (apply Rmult_le_compat_l; lra).
assert (AE1 : - E1 <= Rabs E1) by (rewrite Rabs_left1 by exact P1En; lra).
assert (TT : - lsum (t2 :: trest') <= 2 * rho * eps0 + 3 * (rho * rho) * (Rabs x0 + Rabs y0))
  by lra.
(* the magnitudes *)
assert (AS1 : Rabs (x0 + y0) <= Rabs VV + rho * (Rabs x0 + Rabs y0)).
{ replace VV with (x0 + y0 + (lsum (x1 :: xs) + lsum (y1 :: ys))) by (unfold VV; lra).
  apply abs_le_shift. lra. }
assert (AS2 : Rabs s0 <= Rabs (x0 + y0) + eps0).
{ replace s0 with (x0 + y0 + eps0) by (unfold eps0; ring). apply abs_le_add. lra. }
assert (AS3 := Rabs_triang x0 y0).
assert (PP : P <= rho * rho) by (apply pow_rho_le2; lia).
assert (P0 : 0 <= P) by (apply pow_le; lra).
assert (D2' : lsum (t1 :: t2 :: trest') - (lsum (c1 :: cs') + lsum (map psum ps) + 0 + 0) <=
              b * (rho * P) * (eps0 + rho * (Rabs x0 + Rabs y0))).
{ eapply Rle_trans; [exact D2|]. right. unfold P, b. cbn [pow]. ring. }
assert (WV : Rabs v <= Rabs VV + ((s0 + lsum (c1 :: cs') - (x0 + y0)) +
               (lsum (t1 :: t2 :: trest') - (lsum (c1 :: cs') + lsum (map psum ps) + 0 + 0)) +
               - g + - lsum (t2 :: trest'))).
{ replace v with (VV + ((s0 + lsum (c1 :: cs') - (x0 + y0)) +
               (lsum (t1 :: t2 :: trest') - (lsum (c1 :: cs') + lsum (map psum ps) + 0 + 0)) +
               - g + - lsum (t2 :: trest'))) by (unfold VV; lra).
  apply abs_le_add. lra. }
assert (ALG := excess_algebra rho P b (Rabs s0) (Rabs x0 + Rabs y0) (Rabs VV) (Rabs v) eps0
  (s0 + lsum (c1 :: cs') - (x0 + y0))
  (lsum (t1 :: t2 :: trest') - (lsum (c1 :: cs') + lsum (map psum ps) + 0 + 0))
  (- lsum (t2 :: trest')) (- g) (R - (v + lsum (g :: t2 :: trest')))
  Hr Hr8 P0 PP (pos_INR _) (Rabs_pos _) ltac:(generalize (Rabs_pos x0) (Rabs_pos y0); lra)
  (Rabs_pos _) (Rabs_pos _) E0a E0b ltac:(lra) ltac:(lra)
  (proj1 Hh) (proj2 Hh) D1 D2' ltac:(lra) TT ltac:(lra) Ag Rn1
  ltac:(eapply Rle_trans; [exact Rn2 | right; rewrite LG; unfold P; ring]) ltac:(lra)).
assert (Q1 : rho ^ S (S (length xs)) = rho * P) by reflexivity.
assert (Q2 : rho ^ S (S (S (length xs))) = rho * rho * P) by (unfold P; cbn [pow]; ring).
rewrite Q1, Q2. fold b.
assert (EVV : VV = lsum (x0 :: x1 :: xs) + lsum (y0 :: y1 :: ys)) by reflexivity.
split; lra.
Qed.

(** * The guarded sum, relative to u = 2^-prec *)

Lemma head_le_value : forall a z, canonical_k (a :: z) -> (1 - rho) * Rabs a <= Rabs (lsum (a :: z)).
Proof.
intros a z C. destruct (canon_head_tail a z C) as [T0 T1].
rewrite lsum_cons. generalize (abs_ge_shift a (lsum z) (rho * Rabs a) ltac:(lra)). lra.
Qed.

Definition sum_A (k : nat) : R := 2 ^ (k + 2).
Definition sum_D (k : nat) : R := 2 ^ (k + 2) * (3 * INR (sum_lev k) + 8).

Lemma sum_D_3 : sum_D 3 = 4480.
Proof. unfold sum_D. rewrite sum_lev_3. cbn [Nat.add pow INR]. ring. Qed.

Lemma sum_D_4 : sum_D 4 = 66176.
Proof. unfold sum_D. rewrite sum_lev_4. cbn [Nat.add pow INR]. ring. Qed.

Lemma sum_A_le_D : forall k, sum_A k <= sum_D k.
Proof.
intros k. unfold sum_A, sum_D.
assert (0 < 2 ^ (k + 2)) by (apply pow_lt; lra).
assert (0 <= INR (sum_lev k)) by apply pos_INR.
assert (2 ^ (k + 2) * 1 <= 2 ^ (k + 2) * (3 * INR (sum_lev k) + 8))
  by (apply Rmult_le_compat_l; lra).
lra.
Qed.

(* The MIXED bound with two constants: for k >= 3 limbs, the guarded sum with m >= k - 1 gathered
   levels exceeds v = lsum x + lsum y by at most
   2^(k+2) u^k |v| + 2^(k+2) (3 sum_lev(k) + 8) u^(k+1) (|x| + |y|), with |x| = |lsum x| and
   |y| = |lsum y| the magnitudes of the values. *)
Theorem gadd_excess : forall m x y, length x = length y -> (3 <= length x)%nat ->
  (length x - 1 <= m)%nat -> canonical_k x -> canonical_k y -> (4 <= prec)%Z ->
  (2 * Z.of_nat (length x) + 1 <= 2 ^ prec)%Z ->
  0 <= lsum (gadd m x y) - (lsum x + lsum y) <=
    sum_A (length x) * u ^ length x * Rabs (lsum x + lsum y) +
    sum_D (length x) * u ^ S (length x) * (Rabs (lsum x) + Rabs (lsum y)).
Proof.
intros m x y Hl Hk Hm Cx Cy Hp4 Hpow.
destruct (UpwardKRealPassesNet.gadd_k_passes emin prec m x y Hl Hk Cx Cy Hp4 Hpow)
  as [_ [_ [_ Ev]]].
rewrite Ev.
destruct (add_k_excess_rho m x y Hl Hk Hm Cx Cy Hp4 Hpow) as [B1 B2].
split; [exact B1|].
assert (Hr := rho_pos). assert (Hr8 := rho_le8 Hp4).
destruct x as [|x0 x']; [cbn [length] in Hk; lia|].
destruct y as [|y0 y']; [cbn [length] in Hl; lia|].
cbn [hd] in B2.
assert (Xh := head_le_value x0 x' Cx). assert (Yh := head_le_value y0 y' Cy).
assert (KX : rho * Rabs x0 <= / 8 * Rabs x0) by (apply Rmult_le_compat_r; [apply Rabs_pos | lra]).
assert (KY : rho * Rabs y0 <= / 8 * Rabs y0) by (apply Rmult_le_compat_r; [apply Rabs_pos | lra]).
set (k := length (x0 :: x')) in *.
set (W := Rabs (lsum (x0 :: x')) + Rabs (lsum (y0 :: y'))).
assert (XW : Rabs x0 + Rabs y0 <= 8 / 7 * W) by (unfold W; lra).
rewrite rho_2u, !Rpow_mult_distr in B2.
change (2 ^ S k) with (2 * 2 ^ k) in B2.
unfold sum_A, sum_D. rewrite pow_add. replace (2 ^ 2) with 4 by ring.
set (b := INR (sum_lev k)) in *.
set (V := Rabs (lsum (x0 :: x') + lsum (y0 :: y'))) in *.
assert (Hu : 0 < u) by apply bpow_gt_0.
assert (P2 : 0 < 2 ^ k) by (apply pow_lt; lra).
assert (Pu : 0 < u ^ k) by (apply pow_lt; lra).
assert (Pu1 : 0 < u ^ S k) by (apply pow_lt; lra).
assert (Hb : 0 <= b) by apply pos_INR.
assert (C0 : 0 <= (3 * b + 8) * 2 ^ k * u ^ S k)
  by (apply Rmult_le_pos; [apply Rmult_le_pos|]; lra).
assert (C1 : (3 * b + 8) * 2 ^ k * u ^ S k * (Rabs x0 + Rabs y0) <=
             (3 * b + 8) * 2 ^ k * u ^ S k * (8 / 7 * W)) by (apply Rmult_le_compat_l; lra).
assert (W0 : 0 <= W) by (unfold W; generalize (Rabs_pos (lsum (x0 :: x'))) (Rabs_pos (lsum (y0 :: y'))); lra).
assert (C2 : 0 <= (3 * b + 8) * 2 ^ k * u ^ S k * W) by (apply Rmult_le_pos; lra).
assert (C3 : 0 <= 2 ^ k * u ^ k * V)
  by (apply Rmult_le_pos; [apply Rmult_le_pos; lra | apply Rabs_pos]).
lra.
Qed.

(* The MIXED bound with one constant D_k = sum_D k (4480 at k = 3, 66176 at k = 4). *)
Corollary gadd_excess_mixed : forall m x y, length x = length y -> (3 <= length x)%nat ->
  (length x - 1 <= m)%nat -> canonical_k x -> canonical_k y -> (4 <= prec)%Z ->
  (2 * Z.of_nat (length x) + 1 <= 2 ^ prec)%Z ->
  0 <= lsum (gadd m x y) - (lsum x + lsum y) <=
    sum_D (length x) * (u ^ length x * Rabs (lsum x + lsum y) +
                        u ^ S (length x) * (Rabs (lsum x) + Rabs (lsum y))).
Proof.
intros m x y Hl Hk Hm Cx Cy Hp4 Hpow.
destruct (gadd_excess m x y Hl Hk Hm Cx Cy Hp4 Hpow) as [B1 B2].
split; [exact B1|].
assert (Hu : 0 < u) by apply bpow_gt_0.
assert (A := sum_A_le_D (length x)).
assert (P0 : 0 <= u ^ length x * Rabs (lsum x + lsum y))
  by (apply Rmult_le_pos; [apply pow_le; lra | apply Rabs_pos]).
assert (K : sum_A (length x) * (u ^ length x * Rabs (lsum x + lsum y)) <=
            sum_D (length x) * (u ^ length x * Rabs (lsum x + lsum y)))
  by (apply Rmult_le_compat_r; [exact P0 | exact A]).
lra.
Qed.

(* The operand-relative bound. *)
Corollary gadd_excess_operands : forall m x y, length x = length y -> (3 <= length x)%nat ->
  (length x - 1 <= m)%nat -> canonical_k x -> canonical_k y -> (4 <= prec)%Z ->
  (2 * Z.of_nat (length x) + 1 <= 2 ^ prec)%Z ->
  0 <= lsum (gadd m x y) - (lsum x + lsum y) <=
    sum_D (length x) * (1 + u) * u ^ length x * (Rabs (lsum x) + Rabs (lsum y)).
Proof.
intros m x y Hl Hk Hm Cx Cy Hp4 Hpow.
destruct (gadd_excess_mixed m x y Hl Hk Hm Cx Cy Hp4 Hpow) as [B1 B2].
split; [exact B1|].
assert (Hu : 0 < u) by apply bpow_gt_0.
assert (T := Rabs_triang (lsum x) (lsum y)).
assert (Pk : 0 < u ^ length x) by (apply pow_lt; lra).
assert (D0 : 0 <= sum_D (length x))
  by (unfold sum_D; apply Rmult_le_pos; [apply pow_le; lra | generalize (pos_INR (sum_lev (length x))); lra]).
assert (K : u ^ length x * Rabs (lsum x + lsum y) <=
            u ^ length x * (Rabs (lsum x) + Rabs (lsum y))) by (apply Rmult_le_compat_l; lra).
assert (K2 : sum_D (length x) * (u ^ length x * Rabs (lsum x + lsum y) +
                                 u ^ S (length x) * (Rabs (lsum x) + Rabs (lsum y))) <=
             sum_D (length x) * (u ^ length x * (Rabs (lsum x) + Rabs (lsum y)) +
                                 u ^ S (length x) * (Rabs (lsum x) + Rabs (lsum y))))
  by (apply Rmult_le_compat_l; lra).
cbn [pow] in B2, K2. lra.
Qed.

(* The result-relative bound, when the cancellation leaves |v| >= u (|x| + |y|). *)
Corollary gadd_excess_result : forall m x y, length x = length y -> (3 <= length x)%nat ->
  (length x - 1 <= m)%nat -> canonical_k x -> canonical_k y -> (4 <= prec)%Z ->
  (2 * Z.of_nat (length x) + 1 <= 2 ^ prec)%Z ->
  u * (Rabs (lsum x) + Rabs (lsum y)) <= Rabs (lsum x + lsum y) ->
  0 <= lsum (gadd m x y) - (lsum x + lsum y) <=
    2 * sum_D (length x) * u ^ length x * Rabs (lsum x + lsum y).
Proof.
intros m x y Hl Hk Hm Cx Cy Hp4 Hpow Hc.
destruct (gadd_excess_mixed m x y Hl Hk Hm Cx Cy Hp4 Hpow) as [B1 B2].
split; [exact B1|].
assert (Hu : 0 < u) by apply bpow_gt_0.
assert (Pk : 0 < u ^ length x) by (apply pow_lt; lra).
assert (D0 : 0 <= sum_D (length x))
  by (unfold sum_D; apply Rmult_le_pos; [apply pow_le; lra | generalize (pos_INR (sum_lev (length x))); lra]).
assert (K : u ^ length x * (u * (Rabs (lsum x) + Rabs (lsum y))) <=
            u ^ length x * Rabs (lsum x + lsum y)) by (apply Rmult_le_compat_l; lra).
assert (K2 : sum_D (length x) * (u ^ length x * Rabs (lsum x + lsum y) +
                                 u ^ S (length x) * (Rabs (lsum x) + Rabs (lsum y))) <=
             sum_D (length x) * (u ^ length x * Rabs (lsum x + lsum y) +
                                 u ^ length x * Rabs (lsum x + lsum y))).
{ apply Rmult_le_compat_l; [exact D0|]. cbn [pow]. lra. }
lra.
Qed.

(* The width of an interval sum whose two lanes are guarded sums rounded upward: the upper bound
   (xh, yh) and the negated lower bound (xl, yl). The computed interval [- lsum (gadd m xl yl),
   lsum (gadd m xh yh)] is wider than the exact one, [- (lsum xl + lsum yl), lsum xh + lsum yh],
   by at most the two lanes' mixed bounds. *)
Corollary gadd_width : forall m xh yh xl yl,
  length xh = length yh -> length xl = length xh -> length yl = length xh ->
  (3 <= length xh)%nat -> (length xh - 1 <= m)%nat ->
  canonical_k xh -> canonical_k yh -> canonical_k xl -> canonical_k yl -> (4 <= prec)%Z ->
  (2 * Z.of_nat (length xh) + 1 <= 2 ^ prec)%Z ->
  0 <= (lsum (gadd m xh yh) + lsum (gadd m xl yl)) - ((lsum xh + lsum yh) + (lsum xl + lsum yl))
    <= sum_D (length xh) *
       (u ^ length xh * (Rabs (lsum xh + lsum yh) + Rabs (lsum xl + lsum yl)) +
        u ^ S (length xh) * (Rabs (lsum xh) + Rabs (lsum yh) + Rabs (lsum xl) + Rabs (lsum yl))).
Proof.
intros m xh yh xl yl L1 L2 L3 Hk Hm Ch Dh Cl Dl Hp4 Hpow.
destruct (gadd_excess_mixed m xh yh L1 Hk Hm Ch Dh Hp4 Hpow) as [A1 A2].
assert (L4 : length xl = length yl) by lia.
destruct (gadd_excess_mixed m xl yl L4 ltac:(lia) ltac:(lia) Cl Dl Hp4
            ltac:(rewrite L2; exact Hpow)) as [B1 B2].
rewrite L2 in B2.
split; lra.
Qed.

End Excess.
