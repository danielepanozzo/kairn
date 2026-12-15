(* sqrt_2: the square root of a positive 2-limb number (LLMPR23 Algorithm 8, SQRTDWtoDW),
   with gradual underflow.

   Statement (sqrt_2_spec): for prec >= 5, x = (x0, x1) normalized with x = x0 + x1 > 0,
   in a format with gradual underflow whose smallest number eta = 2^emin satisfies
   emin <= 2 - 2 prec (then the square root of every positive number of the format is a
   normal number), the result z = (z0, z1) is normalized and
       |z - sqrt x| <= 25/8 u^2 sqrt x + eta/2 + (eta/2) / sqrt x0.
   The proof gives slightly more: the last term is (33/124) eta / sqrt x0, and it is
   needed only when x0 is below about 2^(emin + 2 prec).

   The algorithm, as the model writes it (LLMPR23 computes the remainder as
   RN (x0 - sh^2) with an FMA; the model computes e = RN (sh^2 - x0) and subtracts it,
   which is the same since rounding to nearest even is symmetric):
       sh = RN (sqrt x0)
       e  = RN (sh * sh - x0)        one FMA
       r  = RN (x1 - e)
       h2 = RN (sh * 2)              exactly 2 sh
       sl = RN (r / h2)
       (z0, z1) = Fast2Sum (sh, sl)

   Sources. The bound 25/8 u^2 without underflow is LLMPR23 Theorem 3.6 (V. Lefevre,
   N. Louvet, J.-M. Muller, J. Picot, L. Rideau, "Accurate calculation of Euclidean norms
   using double-word arithmetic", ACM TOMS 2023; p >= 5; the bound is asymptotically
   optimal), and Remarks 3.9 and 3.10 there discuss overflow and underflow. The paper's
   proof is in its supplementary material and in a Coq development, neither of which is
   used here (the license of the latter is unclear): the proof below is written from the
   mathematics of the algorithm, directly in the format with gradual underflow (Flocq's
   FLT), without an interval-arithmetic tactic. Fast2Sum is exact when |sl| <= |sh|
   (Dekker 1971; EFT.fast_two_sum_norm).

   Why directly in FLT rather than by transfer from the format without underflow: no
   formal proof of the FLX theorem is available to transfer (MR22 does not cover the
   square root, and the paper's own development cannot be used), so the analysis had to
   be written anyway; written in FLT, each rounding simply carries its possible eta/2,
   and only one step (the remainder e) changes nature with underflow.

   The plan, in plain words. Let S = 2^k be the power of two with S <= sqrt x0 < 2 S.
   The hypothesis on emin makes S >= 2^(emin + prec - 1), so sh is a normal number,
   S <= sh <= 2 S, and |sqrt x0 - sh| <= u S (half a unit in the last place).
   1. Exact algebra (decomp). With t = x - sh^2, the correction t / (2 sh) is one step of
      Newton's iteration: sh + t / (2 sh) exceeds sqrt x by exactly (sqrt x - sh)^2 / (2 sh).
      The algorithm computes r instead of t and rounds r / (2 sh), so
        z0 + z1 - sqrt x = (sqrt x - sh)^2 / (2 sh) + (r - t) / (2 sh) + (sl - r / (2 sh)),
      Fast2Sum being exact because |sl| <= |sh|.
   2. Sizes. sqrt x - sh = (sqrt x0 - sh) + x1 / (sqrt x + sqrt x0), and |x1| is at most
      half a unit in the last place of x0: |x1| <= u S^2 if x0 < 2 S^2 (case A),
      |x1| <= 2 u S^2 otherwise (case B). In case A with sqrt x >= S this gives
      |sqrt x - sh| <= 3/2 u S, so the first term is at most 9/8 u^2 S.
   3. The remainder sh^2 - x0 is an integer multiple of 2^(2k + 2 - 2 prec) (the square of
      the unit in the last place of the binade of sh) and at most 4 u S^2 in magnitude, so
      it is a number of the format, and e is exact, when emin <= 2k + 2 - 2 prec (regime N,
      which holds when x0 >= 2^(emin + 2 prec)). Then r = RN (t), with |t| < 4 u S^2 in
      case A: r loses at most half a unit in the last place of the binade below 4 u S^2,
      2 u^2 S^2, that is u^2 S after the division by 2 sh >= 2 S. Likewise |r / (2 sh)| <
      2 u S, so the division loses at most u^2 S, or eta/2 below the normal range (the term
      eta/2 of the statement). Total (9/8 + 1 + 1) u^2 S = 25/8 u^2 S <= 25/8 u^2 sqrt x.
      This is where 25/8 comes from: the three errors are bounded by units in the last
      place of fixed binades, not relatively to their own values (relative bounds give
      33/8). If sqrt x < S, the format forces x0 = S^2 and sh = sqrt x0, and the first term
      is small. In case B the same steps give 2.53 u^2 sqrt x.
   4. Regime U (emin > 2k + 2 - 2 prec, so x0 < 2^(emin + 2 prec)): e may be off by eta/2.
      The subtraction x1 - e is then exact (its magnitude is below 2^(emin + prec)), so r
      is off by the eta/2 of e only, which costs at most eta / (4 sh) <= (8/31) eta / sqrt x0
      after the division; the division itself is bounded by u |r / (2 sh)| + eta/2. The
      relative terms add up to at most 2.76 u^2 sqrt x, below 25/8 u^2 sqrt x.
   The constants such as 143/100 or 49/50 in the proof are rational bounds of square roots
   (of 2, of 1 - u, ...), checked by squaring, in place of the interval tactic used by the
   paper's formal proof. The precision 5 is used as u <= 1/32: the margins in steps 2 to 4
   are a few percent. *)
From Stdlib Require Import Reals ZArith Lia Lra Psatz.
From Flocq Require Import Core Plus_error.
From Kairn.Gen Require Import Model Statements.
From Kairn Require Import Format EFT Normalized.
Open Scope R_scope.

(** * Facts about one rounding and about normalized numbers *)

Lemma half_pow2 : forall z : Z, / 2 * pow2 (z + 1) = pow2 z.
Proof. intros z. rewrite bpow_plus, pow2_1. field. Qed.

Section Facts.
Variable emin prec : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.

(* One rounding to nearest moves a real v by at most u |v| + eta / 2. *)
Lemma rn_error_rel_abs :
  forall v, Rabs (RN emin prec v - v) <= u prec * Rabs v + / 2 * eta emin.
Proof.
intros v. unfold RN.
assert (H : Rabs (round radix2 (FLT_exp emin prec) (Znearest tie_even) v - v)
            <= / 2 * ulp radix2 (FLT_exp emin prec) v)
  by (apply error_le_half_ulp; auto with typeclass_instances).
assert (Hu : 0 <= u prec) by apply bpow_ge_0.
assert (He : 0 < eta emin) by apply bpow_gt_0.
assert (Ha : 0 <= Rabs v) by apply Rabs_pos.
assert (Hm : 0 <= u prec * Rabs v) by (apply Rmult_le_pos; assumption).
destruct (Rle_or_lt (pow2 (emin + prec - 1)) (Rabs v)) as [Hv|Hv].
- assert (U := ulp_FLT_le radix2 emin prec v Hv).
  assert (P : pow2 (1 - prec) = 2 * u prec).
  { unfold u. replace (1 - prec)%Z with (1 + - prec)%Z by ring. now rewrite bpow_plus, pow2_1. }
  rewrite P in U. lra.
- assert (Hs : Rabs v < pow2 (emin + prec)).
  { apply Rlt_le_trans with (1 := Hv). apply bpow_le. lia. }
  rewrite (ulp_FLT_small radix2 emin prec v Hs) in H.
  unfold eta. lra.
Qed.

(* The second limb of a normalized number whose first limb is below 2^j is at most
   half of 2^(j - prec). *)
Lemma tail_below :
  forall x0 x1 j, normalized_2 emin prec x0 x1 -> Rabs x0 < pow2 j ->
  Rabs x1 <= / 2 * pow2 (j - prec).
Proof.
intros x0 x1 j Hn Hj.
assert (P : 0 <= / 2 * pow2 (j - prec)).
{ apply Rmult_le_pos. lra. apply bpow_ge_0. }
destruct (Req_dec x0 0) as [Z|Z].
{ rewrite (normalized_2_zero emin prec x0 x1 Hn Z), Rabs_R0. exact P. }
assert (Hm : (mag radix2 x0 <= j)%Z) by now apply mag_le_bpow.
generalize (normalized_2_tail_ulp emin prec x0 x1 Hn).
rewrite ulp_neq_0 by exact Z. unfold cexp, FLT_exp. intros H.
destruct (Z.max_spec (mag radix2 x0 - prec) emin) as [[H1 H2]|[H1 H2]]; rewrite H2 in H.
- assert (Z1 : x1 = 0).
  { apply (format_lt_eta emin prec). apply Hn.
    apply Rle_lt_trans with (1 := H). generalize (bpow_gt_0 radix2 emin). lra. }
  rewrite Z1, Rabs_R0. exact P.
- apply Rle_trans with (1 := H). apply Rmult_le_compat_l. lra. apply bpow_le. lia.
Qed.

End Facts.

(** * Real-number helpers *)

Lemma le_of_mul_le : forall a b c d, 0 < d -> d <= b -> 0 <= c -> a * b <= c * d -> a <= c.
Proof. intros a b c d H1 H2 H3 H4. nra. Qed.

Lemma sq_ge : forall y c, 0 <= y -> 0 <= c -> c * c <= y * y -> c <= y.
Proof. intros y c H1 H2 H3. nra. Qed.

Lemma sq_le : forall y c, 0 <= c -> y * y <= c * c -> y <= c.
Proof. intros y c H1 H2. nra. Qed.

Lemma sq_mono : forall a b, 0 <= a -> a <= b -> a * a <= b * b.
Proof. intros a b H1 H2. nra. Qed.

Lemma sq_mono_lt : forall a b, 0 <= a -> a < b -> a * a < b * b.
Proof. intros a b H1 H2. nra. Qed.

Lemma sqr_abs_le : forall a c, Rabs a <= c -> a * a <= c * c.
Proof.
intros a c H. assert (0 <= Rabs a) by apply Rabs_pos.
replace (a * a) with (Rabs a * Rabs a).
- nra.
- rewrite <- Rabs_mult. apply Rabs_pos_eq. nra.
Qed.

Lemma div_le_of : forall n d B, 0 < d -> n <= B * d -> n / d <= B.
Proof.
intros n d B Hd H. unfold Rdiv.
apply Rle_trans with (B * d * / d).
- apply Rmult_le_compat_r. apply Rlt_le, Rinv_0_lt_compat, Hd. exact H.
- right. field. apply Rgt_not_eq. exact Hd.
Qed.

Lemma abs_div_le : forall n d B, 0 < d -> Rabs n <= B * d -> Rabs (n / d) <= B.
Proof.
intros n d B Hd H. unfold Rdiv.
rewrite Rabs_mult, (Rabs_pos_eq (/ d)) by (apply Rlt_le, Rinv_0_lt_compat; exact Hd).
apply (div_le_of (Rabs n) d B Hd H).
Qed.

Lemma abs3 : forall A B C, Rabs (A + B - C) <= Rabs A + Rabs B + Rabs C.
Proof.
intros A B C. unfold Rminus. eapply Rle_trans. apply Rabs_triang.
rewrite Rabs_Ropp. apply Rplus_le_compat_r. apply Rabs_triang.
Qed.

Lemma pair_match : forall p : R * R, (let '(a, b) := p in (a, b)) = p.
Proof. intros [a b]. reflexivity. Qed.

(** * The analysis *)

Section Core.
Variable emin prec : Z.
Hypothesis Hp : (5 <= prec)%Z.
Hypothesis Hemin : (emin <= 2 - 2 * prec)%Z.

Local Instance prec_pos : Prec_gt_0 prec.
Proof. unfold Prec_gt_0. lia. Qed.

Notation format := (generic_format radix2 (FLT_exp emin prec)).
Notation rnd := (round radix2 (FLT_exp emin prec) (Znearest tie_even)).

Let uu := u prec.
Let ee := eta emin.
Let upos : 0 < uu. Proof. apply bpow_gt_0. Qed.
Let u32 : uu <= / 32.
Proof. unfold uu, u. change (/ 32) with (pow2 (-5)). apply bpow_le. lia. Qed.
Let eepos : 0 < ee. Proof. apply bpow_gt_0. Qed.

Variables x0 x1 : R.
Hypothesis Hn : normalized_2 emin prec x0 x1.
Hypothesis Hx : 0 < x0 + x1.

Let F0 : format x0. Proof. apply Hn. Qed.
Let F1 : format x1. Proof. apply Hn. Qed.
Let Hx0 : x0 = rnd (x0 + x1). Proof. apply Hn. Qed.

Let x0pos : 0 < x0.
Proof.
destruct (Rtotal_order x0 0) as [H|[H|H]]; trivial.
- generalize (normalized_2_neg emin prec x0 x1 Hn H). lra.
- generalize (normalized_2_zero emin prec x0 x1 Hn H). lra.
Qed.

Let x0eta : ee <= x0.
Proof.
destruct (Rlt_or_le x0 ee) as [H|H]; trivial.
assert (Z : x0 = 0).
{ apply (format_lt_eta emin prec x0 F0). rewrite Rabs_pos_eq by lra. exact H. }
lra.
Qed.

(* The two square roots: of the first limb, and of the value. *)
Let sq0 := sqrt x0.
Let sq0sq : sq0 * sq0 = x0. Proof. apply sqrt_sqrt. lra. Qed.
Let sq0pos : 0 < sq0. Proof. apply sqrt_lt_R0. exact x0pos. Qed.
Let sqx := sqrt (x0 + x1).
Let sqxsq : sqx * sqx = x0 + x1. Proof. apply sqrt_sqrt. lra. Qed.
Let sqxpos : 0 < sqx. Proof. apply sqrt_lt_R0. exact Hx. Qed.

(* S = 2^k is the power of two with S <= sqrt x0 < 2 S. *)
Let k := (mag radix2 sq0 - 1)%Z.
Let S := pow2 k.
Let Spos : 0 < S. Proof. apply bpow_gt_0. Qed.
Let S1 : pow2 (k + 1) = 2 * S. Proof. unfold S. rewrite bpow_plus, pow2_1. ring. Qed.
Let S_le : S <= sq0.
Proof.
generalize (bpow_mag_le radix2 sq0 (Rgt_not_eq _ _ sq0pos)).
rewrite Rabs_pos_eq by lra. auto.
Qed.
Let lt_2S : sq0 < 2 * S.
Proof.
rewrite <- S1. unfold k. replace (mag radix2 sq0 - 1 + 1)%Z with (mag radix2 sq0 : Z) by ring.
generalize (bpow_mag_gt radix2 sq0). rewrite Rabs_pos_eq by lra. auto.
Qed.
Let SS : pow2 (2 * k) = S * S.
Proof. unfold S. rewrite <- bpow_plus. f_equal. ring. Qed.
Let x0lt : x0 < 4 * (S * S).
Proof. rewrite <- sq0sq. generalize (sq_mono_lt sq0 (2 * S) (Rlt_le _ _ sq0pos) lt_2S). lra. Qed.
Let x0ge : S * S <= x0.
Proof. rewrite <- sq0sq. generalize (sq_mono S sq0 (Rlt_le _ _ Spos) S_le). lra. Qed.

Let k_ge : (emin + prec - 1 <= k)%Z.
Proof.
assert (H : pow2 emin < pow2 (2 + 2 * k)).
{ rewrite bpow_plus, pow2_2, SS. change (pow2 emin) with ee. lra. }
apply lt_bpow in H. lia.
Qed.

Let Fpow : forall z, (emin <= z)%Z -> format (pow2 z).
Proof. intros z Hz. apply generic_format_FLT_bpow; first [exact prec_pos | exact Hz]. Qed.
Let FS : format S. Proof. apply Fpow. lia. Qed.

Let uS : pow2 (k - prec) = uu * S.
Proof. unfold uu, u, S. rewrite <- bpow_plus. f_equal. ring. Qed.
Let u2S : pow2 (k - 2 * prec) = uu * uu * S.
Proof. unfold uu, u, S. rewrite <- 2!bpow_plus. f_equal. ring. Qed.
Let uSS : pow2 (2 * k - prec) = uu * (S * S).
Proof. unfold uu, u. rewrite <- SS, <- bpow_plus. f_equal. ring. Qed.
Let u2SS : pow2 (2 * k - 2 * prec) = uu * uu * (S * S).
Proof. unfold uu, u. rewrite <- SS, <- 2!bpow_plus. f_equal. ring. Qed.

Let uS_pos : 0 < uu * S. Proof. apply Rmult_lt_0_compat; assumption. Qed.
Let uSS_pos : 0 < uu * (S * S). Proof. apply Rmult_lt_0_compat. exact upos. now apply Rmult_lt_0_compat. Qed.
Let u2S_pos : 0 < uu * uu * S. Proof. apply Rmult_lt_0_compat. now apply Rmult_lt_0_compat. exact Spos. Qed.
Let u2S_le : uu * uu * S <= / 32 * (uu * S).
Proof. replace (uu * uu * S) with (uu * (uu * S)) by ring. apply Rmult_le_compat_r; lra. Qed.
Let u2SS_le : uu * uu * (S * S) <= / 32 * (uu * (S * S)).
Proof. replace (uu * uu * (S * S)) with (uu * (uu * (S * S))) by ring. apply Rmult_le_compat_r; lra. Qed.
Let uS_le : uu * S <= / 32 * S.
Proof. apply Rmult_le_compat_r; lra. Qed.
Let uSS_le : uu * (S * S) <= / 32 * (S * S).
Proof. apply Rmult_le_compat_r. apply Rlt_le, Rmult_lt_0_compat; exact Spos. exact u32. Qed.

(* sh, the rounded square root of the first limb. *)
Let sh := rnd sq0.
Let Fsh : format sh. Proof. apply generic_format_round; auto with typeclass_instances. Qed.
Let sh_ge : S <= sh. Proof. apply round_ge_generic; auto with typeclass_instances. Qed.
Let sh_le : sh <= 2 * S.
Proof.
apply round_le_generic; auto with typeclass_instances; try lra.
rewrite <- S1. apply Fpow. lia.
Qed.
Let shpos : 0 < sh. Proof. lra. Qed.
Let u2Ssh_pos : 0 < uu * uu * S * sh. Proof. apply Rmult_lt_0_compat; assumption. Qed.
Let u2SS_pos : 0 < uu * uu * (S * S).
Proof. replace (uu * uu * (S * S)) with (uu * uu * S * S) by ring. apply Rmult_lt_0_compat. exact u2S_pos. exact Spos. Qed.
Let dq_b : Rabs (sq0 - sh) <= uu * S.
Proof.
rewrite Rabs_minus_sym.
apply Rle_trans with (/ 2 * pow2 (Z.max (k + 1 - prec) emin)).
- apply (round_error_bpow emin prec tie_even sq0 (k + 1)).
  rewrite Rabs_pos_eq, S1; lra.
- rewrite Z.max_l by lia. replace (k + 1 - prec)%Z with ((k - prec) + 1)%Z by ring.
  rewrite half_pow2, uS. lra.
Qed.
Let sh_rel : 31 / 32 * sq0 <= sh.
Proof. generalize (Rabs_le_inv _ _ dq_b). intros [H1 H2]. lra. Qed.

(* The remainder sh^2 - x0: at most 4 u S^2, and a number of the format when 2^emin is
   at most 2^(2k + 2 - 2 prec), the square of the unit in the last place of the binade
   [S, 2 S): sh and x0 are integer multiples of 2^(k + 1 - prec) and of 2^(2k + 1 - prec). *)
Let dp := sh * sh + - x0.
Let dp_b : Rabs dp <= pow2 (2 * k + 2 - prec).
Proof.
replace (2 * k + 2 - prec)%Z with (2 + (2 * k - prec))%Z by ring.
rewrite bpow_plus, pow2_2, uSS.
unfold dp. rewrite <- sq0sq.
replace (sh * sh + - (sq0 * sq0)) with ((sh - sq0) * (sh + sq0)) by ring.
rewrite Rabs_mult, (Rabs_pos_eq (sh + sq0)) by lra. rewrite Rabs_minus_sym.
apply Rle_trans with (uu * S * (sh + sq0)).
- apply Rmult_le_compat_r; lra.
- assert (H : uu * S * (sh + sq0) <= uu * S * (4 * S))
    by (apply Rmult_le_compat_l; lra).
  lra.
Qed.

Let dp_format : (emin <= 2 * k + 2 - 2 * prec)%Z -> format dp.
Proof.
intros He.
assert (Fx : generic_format radix2 (FLX_exp prec) sh) by now apply generic_format_FLX_FLT with emin.
destruct (FLX_multiple prec sh k Fx) as [m Hm]. { rewrite Rabs_pos_eq; fold S; lra. }
assert (Fx0 : generic_format radix2 (FLX_exp prec) x0) by now apply generic_format_FLX_FLT with emin.
destruct (FLX_multiple prec x0 (2 * k) Fx0) as [m0 Hm0]. { rewrite Rabs_pos_eq, SS; lra. }
assert (B1 : pow2 (k - prec + 1) * pow2 (k - prec + 1) = pow2 (2 * k + 2 - 2 * prec))
  by (rewrite <- bpow_plus; f_equal; ring).
assert (B2 : pow2 (prec - 1) * pow2 (2 * k + 2 - 2 * prec) = pow2 (2 * k - prec + 1))
  by (rewrite <- bpow_plus; f_equal; ring).
assert (E : dp = IZR (m * m - m0 * Zpower radix2 (prec - 1)) * pow2 (2 * k + 2 - 2 * prec)).
{ unfold dp. rewrite Hm, Hm0, minus_IZR, !mult_IZR, IZR_Zpower by lia.
  rewrite <- B2, <- B1. ring. }
rewrite E. apply format_multiple. exact prec_pos. exact He.
rewrite <- E. apply Rle_trans with (1 := dp_b). apply bpow_le. lia.
Qed.

Let e := rnd dp.
Let Fe : format e. Proof. apply generic_format_round; auto with typeclass_instances. Qed.
Let e_err : Rabs (e - dp) <= / 2 * pow2 (Z.max (2 * k + 2 - 2 * prec) emin).
Proof.
replace (2 * k + 2 - 2 * prec)%Z with (2 * k + 2 - prec - prec)%Z by ring.
apply (round_error_bpow emin prec tie_even dp (2 * k + 2 - prec)). exact dp_b.
Qed.

(* r = RN (x1 - e), h2 = 2 sh, sl = RN (r / h2). *)
Let r := rnd (x1 - e).
Let two_eq : up_bound_dot_1_2 emin prec = 2.
Proof.
unfold up_bound_dot_1_2. apply round_generic; auto with typeclass_instances.
change 2 with (pow2 1). apply Fpow. lia.
Qed.
Let F2sh : format (sh * 2).
Proof.
destruct (FLT_format_generic radix2 emin prec sh Fsh) as [f Hf Hm He].
rewrite Hf. replace (F2R f * 2) with (F2R (Float radix2 (Fnum f) (Fexp f + 1))).
- apply generic_format_FLT. exists (Float radix2 (Fnum f) (Fexp f + 1)); simpl; trivial. lia.
- unfold F2R. simpl. rewrite bpow_plus, pow2_1. ring.
Qed.
Let h2 := rnd (sh * up_bound_dot_1_2 emin prec + 0).
Let h2_eq : h2 = 2 * sh.
Proof.
unfold h2. rewrite two_eq, Rplus_0_r.
rewrite (round_generic radix2 (FLT_exp emin prec) (Znearest tie_even) (sh * 2) F2sh). ring.
Qed.
Let sl := rnd (r / h2).
Let Fsl : format sl. Proof. apply generic_format_round; auto with typeclass_instances. Qed.

(* The decomposition of the error. *)
Let shne : sh <> 0. Proof. apply Rgt_not_eq. lra. Qed.
Let a := sqx - sh.
Let t := sqx * sqx - sh * sh.
Let E1 := a * a / (2 * sh).
Let v := r / (2 * sh).
Let D := (r - t) / (2 * sh).
Let sl_v : sl = rnd v. Proof. unfold sl, v. rewrite h2_eq. reflexivity. Qed.

Let decomp : sh + sl - sqx = E1 + D + (sl - v).
Proof. unfold E1, D, v, t, a. field. exact shne. Qed.
Let v_eq : v = a + E1 + D.
Proof. unfold v, E1, D, a, t. field. exact shne. Qed.
Let E1pos : 0 <= E1.
Proof.
unfold E1, Rdiv. apply Rmult_le_pos. apply Rle_0_sqr. apply Rlt_le, Rinv_0_lt_compat. lra.
Qed.
Let err_le : Rabs (sh + sl - sqx) <= E1 + Rabs D + Rabs (sl - v).
Proof.
rewrite decomp. eapply Rle_trans. apply Rabs_triang. apply Rplus_le_compat_r.
eapply Rle_trans. apply Rabs_triang. rewrite (Rabs_pos_eq E1) by exact E1pos. lra.
Qed.
Let v_le : Rabs v <= Rabs a + E1 + Rabs D.
Proof.
rewrite v_eq. eapply Rle_trans. apply Rabs_triang. apply Rplus_le_compat_r.
eapply Rle_trans. apply Rabs_triang. rewrite (Rabs_pos_eq E1) by exact E1pos. lra.
Qed.
Let a_eq : a = (sq0 - sh) + (sqx - sq0). Proof. unfold a. ring. Qed.
Let dr_eq : Rabs (sqx - sq0) * (sqx + sq0) = Rabs x1.
Proof.
rewrite <- (Rabs_pos_eq (sqx + sq0)) by lra. rewrite <- Rabs_mult. f_equal.
replace ((sqx - sq0) * (sqx + sq0)) with (sqx * sqx - sq0 * sq0) by ring.
rewrite sqxsq, sq0sq. ring.
Qed.
Let t_eq : t = (sq0 - sh) * (sqx + sh) + x1 - (sqx - sq0) * (sq0 - sh).
Proof.
unfold t. replace x1 with (sqx * sqx - sq0 * sq0) by (rewrite sqxsq, sq0sq; ring). ring.
Qed.
Let x1e : x1 - e = t - (e - dp).
Proof. unfold t, dp. rewrite sqxsq. ring. Qed.

(* What the four cases below prove. *)
Let concl : Prop :=
  Rabs sl <= Rabs sh /\
  Rabs (sh + sl - sqx) <= 25 / 8 * (uu * uu) * sqx + / 2 * ee + 33 / 124 * (ee / sq0).

(** ** The last operations, in the two regimes *)

(* When the remainder is exact, rounding x1 - e = t loses half a unit in the last place
   of the binade below the bound 2^j of |t|. *)
Let r_err_N :
  (emin <= 2 * k + 2 - 2 * prec)%Z ->
  forall j, (emin <= j - prec)%Z -> Rabs t <= pow2 j -> Rabs (r - t) <= / 2 * pow2 (j - prec).
Proof.
intros HN j Hj Ht.
assert (Ee : e = dp).
{ unfold e. apply round_generic; auto with typeclass_instances. }
assert (Et : x1 - e = t) by (rewrite x1e, Ee; ring).
unfold r. rewrite Et.
rewrite <- (Z.max_l (j - prec) emin) by exact Hj.
apply (round_error_bpow emin prec tie_even t j Ht).
Qed.

(* Regime N: the remainder is exact. cA, cE and cD bound |sqrt x - sh|, the Newton term
   (sqrt x - sh)^2 / (2 sh) and (r - t) / (2 sh) in the case at hand; the division then
   loses at most u^2 S, or eta/2. *)
Let final_N :
  forall cA cE cD, 0 <= cE -> 0 <= cD ->
  Rabs a <= cA * (uu * S) -> E1 <= cE * (uu * uu * S) -> Rabs D <= cD * (uu * uu * S) ->
  cA + (cE + cD) / 32 <= 2 ->
  E1 + Rabs D + uu * uu * S <= 25 / 8 * (uu * uu) * sqx ->
  concl.
Proof.
intros cA cE cD HcE HcD Ha HE HD Hc Htot.
assert (Hv : Rabs v <= pow2 (k + 1 - prec)).
{ replace (k + 1 - prec)%Z with (1 + (k - prec))%Z by ring. rewrite bpow_plus, pow2_1, uS.
  assert (H1 : (cE + cD) * (uu * uu * S) <= (cE + cD) * (/ 32 * (uu * S)))
    by (apply Rmult_le_compat_l; lra).
  assert (H2 : (cA + (cE + cD) / 32) * (uu * S) <= 2 * (uu * S))
    by (apply Rmult_le_compat_r; lra).
  generalize v_le. lra. }
assert (Hsl : Rabs (sl - v) <= uu * uu * S + / 2 * ee).
{ rewrite sl_v. eapply Rle_trans.
  - apply (round_error_bpow emin prec tie_even v (k + 1 - prec)). exact Hv.
  - rewrite pow2_Zmax. replace (k + 1 - prec - prec)%Z with ((k - 2 * prec) + 1)%Z by ring.
    unfold Rmax. destruct (Rle_dec (pow2 (k - 2 * prec + 1)) (pow2 emin)) as [H|H].
    + change (pow2 emin) with ee. lra.
    + rewrite half_pow2, u2S. lra. }
split.
- rewrite sl_v. apply Rle_trans with (pow2 (k + 1 - prec)).
  + apply (RN_abs_le_bpow emin prec v (k + 1 - prec) Hv).
  + rewrite (Rabs_pos_eq sh) by lra. apply Rle_trans with S; [|lra].
    unfold S. apply bpow_le. lia.
- eapply Rle_trans. apply err_le.
  assert (0 < ee / sq0) by (apply Rdiv_lt_0_compat; lra). lra.
Qed.

(* Regime U: the remainder may be inexact (2^emin above 2^(2k + 2 - 2 prec)). Then x0 is
   so small that the subtraction x1 - e is exact, the error eta/2 of e costs at most
   (8/31) eta / sqrt x0 after the division, and a relative bound on the division (plus
   eta/2) is enough. cA and cE bound |sqrt x - sh| and the Newton term of the case. *)
Let final_U :
  forall cA cE, 0 <= cA <= 2 -> 0 <= cE <= 2 ->
  (2 * k + 2 - 2 * prec < emin)%Z ->
  Rabs t <= 7 * (uu * (S * S)) ->
  Rabs a <= cA * (uu * S) -> E1 <= cE * (uu * uu * S) ->
  (33 / 32 * cE + cA) * S <= 25 / 8 * sqx ->
  concl.
Proof.
intros cA cE HcA HcE HU Ht Ha HE Hc.
assert (He : Rabs (e - dp) <= / 2 * ee).
{ apply Rle_trans with (1 := e_err). rewrite Z.max_r by lia. apply Rle_refl. }
assert (P : 8 * (uu * (S * S)) <= pow2 (prec + emin)).
{ rewrite <- uSS. replace 8 with (pow2 3) by (rewrite pow2_3; ring). rewrite <- bpow_plus.
  apply bpow_le. lia. }
assert (P2 : ee = uu * pow2 (prec + emin)).
{ unfold ee, eta, uu, u. rewrite <- bpow_plus. f_equal. ring. }
assert (P3 : uu * pow2 (prec + emin) <= / 32 * pow2 (prec + emin)).
{ apply Rmult_le_compat_r. apply bpow_ge_0. exact u32. }
assert (Er : r = x1 - e).
{ unfold r. apply round_generic; auto with typeclass_instances. unfold Rminus.
  apply (FLT_format_plus_small radix2 emin prec x1 (- e) F1). now apply generic_format_opp.
  replace (x1 + - e) with (t + - (e - dp)) by (generalize x1e; unfold Rminus; lra).
  eapply Rle_trans. apply Rabs_triang. rewrite Rabs_Ropp. lra. }
assert (Hrt : Rabs (r - t) <= / 2 * ee).
{ rewrite Er. replace (x1 - e - t) with (- (e - dp)) by (generalize x1e; lra).
  rewrite Rabs_Ropp. exact He. }
assert (Hq : ee / sq0 <= sq0).
{ apply div_le_of. exact sq0pos. rewrite sq0sq. exact x0eta. }
assert (Hq0 : 0 <= ee / sq0) by (apply Rlt_le, Rdiv_lt_0_compat; lra).
assert (HD : Rabs D <= 8 / 31 * (ee / sq0)).
{ unfold D. apply abs_div_le. lra.
  assert (Eq : ee / sq0 * sq0 = ee) by (field; apply Rgt_not_eq; exact sq0pos).
  assert (ee / sq0 * (31 / 32 * sq0) <= ee / sq0 * sh) by (apply Rmult_le_compat_l; lra).
  lra. }
assert (Hv : Rabs v <= S).
{ assert (cA * (uu * S) <= 2 * (uu * S)) by (apply Rmult_le_compat_r; lra).
  assert (cE * (uu * uu * S) <= 2 * (uu * uu * S)) by (apply Rmult_le_compat_r; lra).
  generalize v_le. lra. }
assert (Hsl : Rabs sl <= Rabs sh).
{ rewrite sl_v, (Rabs_pos_eq sh) by lra. apply Rle_trans with S; [|lra].
  apply (round_abs_le emin prec tie_even v S FS Hv). }
assert (Hslv : Rabs (sl - v) <= uu * Rabs v + / 2 * ee).
{ rewrite sl_v. apply (rn_error_rel_abs emin prec v). }
split. exact Hsl.
eapply Rle_trans. apply err_le.
assert (H1 : uu * E1 <= / 32 * E1) by (apply Rmult_le_compat_r; lra).
assert (H2 : uu * Rabs a <= uu * (cA * (uu * S))) by (apply Rmult_le_compat_l; lra).
assert (H3 : uu * Rabs D <= / 32 * Rabs D) by (apply Rmult_le_compat_r; [apply Rabs_pos | lra]).
assert (H4 : uu * Rabs v <= uu * (Rabs a + E1 + Rabs D)) by (apply Rmult_le_compat_l; [lra | exact v_le]).
assert (H5 : (33 / 32 * cE + cA) * S * (uu * uu) <= 25 / 8 * sqx * (uu * uu))
  by (apply Rmult_le_compat_r; [apply Rlt_le, Rmult_lt_0_compat; exact upos | exact Hc]).
lra.
Qed.

(** ** First case: x0 < 2 S^2, so |x1| <= u S^2 *)

Section CaseA.
Hypothesis HA : x0 < 2 * (S * S).

Let X1A : Rabs x1 <= uu * (S * S).
Proof.
rewrite <- uSS, <- half_pow2.
replace (2 * k - prec + 1)%Z with (2 * k + 1 - prec)%Z by ring.
apply (tail_below emin prec x0 x1 (2 * k + 1) Hn).
rewrite Rabs_pos_eq by lra. replace (2 * k + 1)%Z with (1 + 2 * k)%Z by ring.
rewrite bpow_plus, pow2_1, SS. lra.
Qed.

Let sqx_lo : 49 / 50 * S <= sqx.
Proof.
apply sq_ge; [lra | lra | ]. rewrite sqxsq.
generalize (Rabs_le_inv _ _ X1A). intros [H1 H2]. lra.
Qed.
Let sqx_hi : sqx <= 143 / 100 * S.
Proof.
apply sq_le; [lra | ]. rewrite sqxsq.
generalize (Rabs_le_inv _ _ X1A). intros [H1 H2]. lra.
Qed.
Let sq0_hi : sq0 <= 283 / 200 * S.
Proof. apply sq_le; [lra | try rewrite sq0sq; lra]. Qed.
Let dr_A : Rabs (sqx - sq0) <= 51 / 100 * (uu * S).
Proof.
apply le_of_mul_le with (b := sqx + sq0) (d := 99 / 50 * S); try lra; rewrite dr_eq; lra.
Qed.
Let a_A : Rabs a <= 151 / 100 * (uu * S).
Proof. rewrite a_eq. eapply Rle_trans. apply Rabs_triang. lra. Qed.

Let t_A : Rabs t <= 4 * (uu * (S * S)).
Proof.
rewrite t_eq. eapply Rle_trans. apply abs3.
rewrite !Rabs_mult, (Rabs_pos_eq (sqx + sh)) by lra.
assert (Hsh : sh <= 283 / 200 * S + uu * S).
{ generalize (Rabs_le_inv _ _ dq_b). lra. }
assert (T1 : Rabs (sq0 - sh) * (sqx + sh) <= uu * S * (143 / 100 * S + (283 / 200 * S + uu * S)))
  by (apply Rmult_le_compat; try apply Rabs_pos; lra).
assert (T2 : Rabs (sqx - sq0) * Rabs (sq0 - sh) <= 51 / 100 * (uu * S) * (uu * S))
  by (apply Rmult_le_compat; try apply Rabs_pos; lra).
lra.
Qed.

Let E1_A : E1 <= 23 / 20 * (uu * uu * S).
Proof.
unfold E1. apply div_le_of. lra.
generalize (sqr_abs_le _ _ a_A). intros H.
assert (uu * uu * S * S <= uu * uu * S * sh) by (apply Rmult_le_compat_l; lra).
lra.
Qed.

(* The sharp bound: here the three contributions 9/8, 1 and 1 of LLMPR23 add up. *)
Let E1_A_sharp : E1 + 2 * (uu * uu * S) <= 25 / 8 * (uu * uu) * sqx.
Proof.
destruct (Rle_or_lt S sqx) as [H|H].
- assert (Hdr : Rabs (sqx - sq0) <= / 2 * (uu * S)).
  { apply le_of_mul_le with (b := sqx + sq0) (d := 2 * S); try lra; rewrite dr_eq; lra. }
  assert (Ha : Rabs a <= 3 / 2 * (uu * S)).
  { rewrite a_eq. eapply Rle_trans. apply Rabs_triang. lra. }
  assert (HE : E1 <= 9 / 8 * (uu * uu * S)).
  { unfold E1. apply div_le_of. lra. generalize (sqr_abs_le _ _ Ha). intros H2.
    assert (uu * uu * S * S <= uu * uu * S * sh) by (apply Rmult_le_compat_l; lra). lra. }
  assert (uu * uu * S <= uu * uu * sqx)
    by (apply Rmult_le_compat_l; [apply Rlt_le, Rmult_lt_0_compat; exact upos | exact H]).
  lra.
- (* sqrt x < S: then x0 = S^2, and sh = sqrt x0 exactly *)
  assert (FSS : format (S * S)).
  { rewrite <- SS. apply Fpow.
    assert (Hl : pow2 emin < pow2 (1 + 2 * k)).
    { rewrite bpow_plus, pow2_1, SS. change (pow2 emin) with ee. lra. }
    apply lt_bpow in Hl. lia. }
  assert (Ex0 : x0 = S * S).
  { apply Rle_antisym; trivial. rewrite Hx0. apply round_le_generic; auto with typeclass_instances.
    rewrite <- sqxsq. generalize (sq_mono_lt sqx S (Rlt_le _ _ sqxpos) H). lra. }
  assert (Esq : sq0 = S). { unfold sq0. rewrite Ex0. apply sqrt_square. lra. }
  assert (Esh : sh = sq0).
  { unfold sh. rewrite Esq. apply round_generic; auto with typeclass_instances. }
  assert (Ha : Rabs a <= 51 / 100 * (uu * S)). { unfold a. rewrite Esh. exact dr_A. }
  assert (HE : E1 <= 14 / 100 * (uu * uu * S)).
  { unfold E1. apply div_le_of. lra. generalize (sqr_abs_le _ _ Ha). intros H2.
    assert (uu * uu * S * S <= uu * uu * S * sh) by (apply Rmult_le_compat_l; lra). lra. }
  assert (uu * uu * S <= uu * uu * (50 / 49 * sqx))
    by (apply Rmult_le_compat_l; [apply Rlt_le, Rmult_lt_0_compat; exact upos | lra]).
  lra.
Qed.

Lemma caseA_N : (emin <= 2 * k + 2 - 2 * prec)%Z -> concl.
Proof.
intros HN.
assert (HD : Rabs D <= 1 * (uu * uu * S)).
{ unfold D. apply abs_div_le. lra.
  assert (Ht4 : Rabs t <= pow2 (2 * k + 2 - prec)).
  { replace (2 * k + 2 - prec)%Z with (2 + (2 * k - prec))%Z by ring.
    rewrite bpow_plus, pow2_2, uSS. lra. }
  generalize (r_err_N HN (2 * k + 2 - prec) ltac:(lia) Ht4).
  replace (2 * k + 2 - prec - prec)%Z with ((2 * k - 2 * prec) + 1 + 1)%Z by ring.
  rewrite half_pow2, bpow_plus, pow2_1, u2SS. intros H.
  assert (uu * uu * S * S <= uu * uu * S * sh) by (apply Rmult_le_compat_l; lra).
  lra. }
apply (final_N (151 / 100) (23 / 20) 1); try lra.
Qed.

Lemma caseA_U : (2 * k + 2 - 2 * prec < emin)%Z -> concl.
Proof.
intros HU. apply (final_U (151 / 100) (23 / 20)); try lra. exact HU.
Qed.

End CaseA.

(** ** Second case: 2 S^2 <= x0, so |x1| <= 2 u S^2 *)

Section CaseB.
Hypothesis HB : 2 * (S * S) <= x0.

Let X1B : Rabs x1 <= 2 * (uu * (S * S)).
Proof.
apply Rle_trans with (/ 2 * pow2 (2 * k + 2 - prec)).
- apply (tail_below emin prec x0 x1 (2 * k + 2) Hn).
  rewrite Rabs_pos_eq by lra. replace (2 * k + 2)%Z with (2 + 2 * k)%Z by ring.
  rewrite bpow_plus, pow2_2, SS. lra.
- replace (2 * k + 2 - prec)%Z with ((2 * k - prec) + 1 + 1)%Z by ring.
  rewrite half_pow2, bpow_plus, pow2_1, uSS. lra.
Qed.

Let sq0_lo : 707 / 500 * S <= sq0.
Proof. apply sq_ge; [lra | lra | try rewrite sq0sq; lra]. Qed.
Let sqx_lo : 139 / 100 * S <= sqx.
Proof.
apply sq_ge; [lra | lra | ]. rewrite sqxsq.
generalize (Rabs_le_inv _ _ X1B). intros [H1 H2]. lra.
Qed.
Let sqx_hi : sqx <= 101 / 50 * S.
Proof.
apply sq_le; [lra | ]. rewrite sqxsq.
generalize (Rabs_le_inv _ _ X1B). intros [H1 H2]. lra.
Qed.
Let sh_lo : 69 / 50 * S <= sh.
Proof. generalize (Rabs_le_inv _ _ dq_b). intros [H1 H2]. lra. Qed.
Let dr_B : Rabs (sqx - sq0) <= 357 / 500 * (uu * S).
Proof.
apply le_of_mul_le with (b := sqx + sq0) (d := 701 / 250 * S); try lra; rewrite dr_eq; lra.
Qed.
Let a_B : Rabs a <= 857 / 500 * (uu * S).
Proof. rewrite a_eq. eapply Rle_trans. apply Rabs_triang. lra. Qed.

Let t_B : Rabs t <= 7 * (uu * (S * S)).
Proof.
rewrite t_eq. eapply Rle_trans. apply abs3.
rewrite !Rabs_mult, (Rabs_pos_eq (sqx + sh)) by lra.
assert (T1 : Rabs (sq0 - sh) * (sqx + sh) <= uu * S * (101 / 50 * S + 2 * S))
  by (apply Rmult_le_compat; try apply Rabs_pos; lra).
assert (T2 : Rabs (sqx - sq0) * Rabs (sq0 - sh) <= 357 / 500 * (uu * S) * (uu * S))
  by (apply Rmult_le_compat; try apply Rabs_pos; lra).
lra.
Qed.

Let E1_B : E1 <= 107 / 100 * (uu * uu * S).
Proof.
unfold E1. apply div_le_of. lra.
generalize (sqr_abs_le _ _ a_B). intros H.
assert (uu * uu * S * (69 / 50 * S) <= uu * uu * S * sh) by (apply Rmult_le_compat_l; lra).
lra.
Qed.

Lemma caseB_N : (emin <= 2 * k + 2 - 2 * prec)%Z -> concl.
Proof.
intros HN.
assert (HD : Rabs D <= 29 / 20 * (uu * uu * S)).
{ unfold D. apply abs_div_le. lra.
  assert (Ht8 : Rabs t <= pow2 (2 * k + 3 - prec)).
  { replace (2 * k + 3 - prec)%Z with (3 + (2 * k - prec))%Z by ring.
    rewrite bpow_plus, pow2_3, uSS. lra. }
  generalize (r_err_N HN (2 * k + 3 - prec) ltac:(lia) Ht8).
  replace (2 * k + 3 - prec - prec)%Z with ((2 * k - 2 * prec) + 1 + 1 + 1)%Z by ring.
  rewrite half_pow2, !bpow_plus, pow2_1, u2SS. intros H.
  assert (uu * uu * S * (69 / 50 * S) <= uu * uu * S * sh) by (apply Rmult_le_compat_l; lra).
  lra. }
apply (final_N (857 / 500) (107 / 100) (29 / 20)); try lra.
assert (uu * uu * S <= uu * uu * (100 / 139 * sqx))
  by (apply Rmult_le_compat_l; [apply Rlt_le, Rmult_lt_0_compat; exact upos | lra]).
lra.
Qed.

Lemma caseB_U : (2 * k + 2 - 2 * prec < emin)%Z -> concl.
Proof.
intros HU. apply (final_U (857 / 500) (107 / 100)); try lra. exact HU.
Qed.

End CaseB.

Lemma concl_all : concl.
Proof.
destruct (Rlt_or_le x0 (2 * (S * S))) as [HA|HB];
  destruct (Z_le_gt_dec emin (2 * k + 2 - 2 * prec)) as [HN|HU].
- now apply caseA_N.
- apply caseA_U; trivial. lia.
- now apply caseB_N.
- apply caseB_U; trivial. lia.
Qed.

(** ** Facts for the IEEE layer *)

(* sh = RN (sqrt x0) is a normal number: with S = 2^k the power of two such that
   S <= sqrt x0 < 2 S, we have 2^(emin + prec - 1) <= S <= sh <= 2 S, and sh is within
   u S of sqrt x0. *)
Lemma sqrt_2_sh_range :
  pow2 (emin + prec - 1) <= S /\ (S <= sh <= 2 * S) /\ Rabs (sqrt x0 - sh) <= u prec * S.
Proof.
split. unfold S. apply bpow_le. exact k_ge.
split. split; assumption. exact dq_b.
Qed.

(* The doubling sh * up(2) is exact. *)
Lemma sqrt_2_h2 : rnd (sh * up_bound_dot_1_2 emin prec + 0) = 2 * sh.
Proof. exact h2_eq. Qed.

(* The remainder sh^2 - x0 is at most 4 u S^2 in magnitude. *)
Lemma sqrt_2_remainder_small : Rabs (sh * sh + - x0) <= 4 * u prec * (S * S).
Proof.
apply Rle_trans with (1 := dp_b).
replace (2 * k + 2 - prec)%Z with (2 + (2 * k - prec))%Z by ring.
rewrite bpow_plus, pow2_2, uSS. right. unfold uu. ring.
Qed.

(* The remainder is computed exactly when x0 >= 2^(emin + 2 prec). *)
Lemma sqrt_2_remainder_exact :
  pow2 (emin + 2 * prec) <= x0 -> rnd (sh * sh + - x0) = sh * sh + - x0.
Proof.
intros H.
assert (H2 : pow2 (emin + 2 * prec) < pow2 (2 + 2 * k)).
{ replace (pow2 (2 + 2 * k)) with (4 * (S * S)) by (rewrite bpow_plus, pow2_2, SS; ring). lra. }
apply lt_bpow in H2.
apply round_generic; auto with typeclass_instances.
apply dp_format. lia.
Qed.

(* The second limb before the final Fast2Sum is at most the first one. *)
Lemma sqrt_2_sl_le_sh : Rabs (rnd (rnd (x1 - rnd (sh * sh + - x0)) / (2 * sh))) <= Rabs sh.
Proof. rewrite <- h2_eq. exact (proj1 concl_all). Qed.

Lemma core :
  let '(z0, z1) := sqrt_2 emin prec tie_even x0 x1 in
  normalized_2 emin prec z0 z1 /\
  Rabs ((z0 + z1) - (sqrt (x0 + x1)))
    <= (25 / 8) * u prec ^ 2 * Rabs (sqrt (x0 + x1)) + (1 / 2) * eta emin + (1 / 2) * eta emin / sqrt x0.
Proof.
destruct concl_all as [Hsl Herr].
assert (E : sqrt_2 emin prec tie_even x0 x1 = fast_two_sum emin prec tie_even sh sl).
{ unfold sqrt_2. cbv beta zeta. rewrite pair_match. reflexivity. }
rewrite E.
generalize (fast_two_sum_norm emin prec ltac:(lia) sh sl Fsh Fsl Hsl).
destruct (fast_two_sum emin prec tie_even sh sl) as [z0 z1]. cbn [fst snd].
intros [N Es]. split. exact N.
rewrite Es. change (sqrt (x0 + x1)) with sqx. change (sqrt x0) with sq0.
change (u prec) with uu. change (eta emin) with ee.
rewrite (Rabs_pos_eq sqx) by lra.
replace (uu ^ 2) with (uu * uu) by ring.
assert (0 < ee / sq0) by (apply Rdiv_lt_0_compat; lra). lra.
Qed.

End Core.

(** * The generated statement (proofs/gen/Statements.v) *)

Theorem sqrt_2_correct : sqrt_2_spec.
Proof.
intros emin prec Hp x0 x1 Hn Hx He.
apply core; assumption.
Qed.
