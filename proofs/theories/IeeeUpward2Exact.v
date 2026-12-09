(* The constructor, the conversions and the bounds of the two-limb round-up interval in the IEEE
   model, on all values (docs/developer/design/upward-multi.md, "The kernels" and "Statements"):
   the theorems K_correct establish the generated statements K_spec of
   proofs/gen/Upward2Statements.v about the generated models of proofs/gen/Upward2Model.v for
   upward_make_2 (the constructor R0), upward_from_upward1_2, upward_to_upward1_2,
   upward_bounds_2 (lower() and upper()), upward_to_interval_2 (to_limbs_rn) and
   upward_from_interval_2 (from_limbs_r); for every precision, every emax and every choice of
   the NaN each operation returns. Facts about the states: IeeeUpward2Facts.v.

   What is proved.
   - The constructor: the cases of upward_make_1 (IeeeUpwardExact.v) with zero second limbs: the
     state (hi, 0, -lo, 0) for a pair that describes an interval (-lo made +0 for a zero lo), the
     whole line (+inf, 0, +inf, 0) for a NaN bound and for the same infinity twice, the empty
     set for reversed bounds.
   - The conversions from and to one limb, and the bounds: from (u, n) the state (u, 0, n, 0),
     with the same members; to one limb the heads (uh, nh), which are the bounds rounded outward
     (upward_2_heads), so that the result of upward_bounds_2, (-nh, uh), is the default interval
     of one limb with the bounds RD(a) and RU(b).
   - To the default interval of two limbs, rounding to nearest (upward_to_interval_2): each bound
     (h, l) becomes (s, t) with s = RN(h + l) and t = h + l - s, both exact operations:
     s - h is a number of the format (Fast2Sum's first step, |l| <= |h|) and so is the error
     h + l - s of a sum rounded to nearest (Flocq's plus_error); no step overflows, since the
     value of an upper pair is within Omega. The pair (s, t) is normalized to nearest and has
     the value h + l, so the result has the bounds of the state, as extended real numbers; an
     infinite head gives (+-inf, +0), the empty set the default empty set. Every precision.
   - From the default interval of two limbs (upward_from_interval_2): the claim of its
     description, I1 to I3, I5' and I4' with A = 4 u^2 and B = 0 (rel=4*u^2;abs=0): each bound
     of the result within 4 u^2 |v| of the bound v of the default interval, when both bounds are
     at most 2^(emax-1) in magnitude. And what the listing computes, as the design page
     describes it (upward_from_interval_2_pairs): for each bound v = h0 + h1 of the default type
     (the upper bound, and the lower bound negated), when RU(v) is below Omega in magnitude, the
     result is the pair (RU(v), RU(v - RU(v))), the least upper pair whose value is at least v.
     A bound above Omega becomes (+inf, +0), one below -Omega (-Omega, +0), and a head +-Omega
     loses its second limb.
     The second limb is v - RU(v) rounded upward, which is v - RU(v) itself only when that is a
     number of the format, so the conversion is not exact. The excess: v - RU(v) is the sum of
     the two numbers h0 - RU(v) and h1 of the format (Fast2Sum's first step, rounded upward), so
     it is exact below 2^(emin + p), and otherwise below ulp(v) = 2^(mag(v) - p) in magnitude,
     so that rounding it moves it by less than 2^(mag(v) - 2p) <= 2 u^2 |v|
     (u2_excess_two_sum). A head +-Omega under the threshold |v| <= 2^(emax-1) needs precision
     1, where the excess RU(v) - v is at most ulp(v) <= |v| = 4 u^2 |v| (u2_excess_top): hence
     4 u^2 for every precision. (From precision 2 the two lemmas give 2 u^2; no theorem states
     it.)
     Examples computed by hand, not proved here: in binary64 the bound 1 + 2^-1074 becomes
     (1 + 2^-52, -2^-52 + 2^-105), of value v + (2^-105 - 2^-1074), nearly 2 u^2 |v| above v;
     at precision 1 the bound 2^(emax-2) + 2^emin becomes (Omega, +0) = (2^(emax-1), +0), above
     it by 2^(emax-2) - 2^emin, a ratio to |v| that tends to 1 = 4 u^2 as emax grows (3/5 at
     emax = 3, the bound 2 + 1/2): at precision 1 no A below 4 u^2 holds for every emax, whatever
     multiple of eta = 2^emin B is. *)
From Stdlib Require Import Reals ZArith Bool Lia Lra Psatz.
From Flocq Require Import Core Binary Plus_error.
From Kairn.Gen Require Import Statements.
From Kairn Require Import Normalized IeeeBridge IeeeVocabulary IeeeOps IeeeExt IeeeDirected.
From Kairn Require Import IeeeIntervalVocabulary IeeeInterval1 IeeeIntervalExact.
From Kairn Require Import IeeeIntervalPredicates IeeeIntervalConvert2.
From Kairn Require Import IeeeUpwardVocabulary IeeeUpwardVocabulary2 IeeeUpwardOps IeeeUpwardOps2.
From Kairn Require Import IeeeUpwardExact IeeeUpward2Facts.
From Kairn Require IeeeOperations IeeeUpwardOperations Upward2RealSum.
From Kairn.Gen Require Import Upward2Statements.
From Kairn.Gen Require Upward2Model.
Open Scope R_scope.

(** * The constructor, and the conversions from and to one limb *)

Section Upward2Simple.
Variable prec emax : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.
Context {prec_lt_emax_ : BinarySingleNaN.Prec_lt_emax prec emax}.

Notation float := (binary_float prec emax).
Notation xv := (@xval prec emax).
Notation xv2 := (@xval_2 prec emax).
Notation pzero := (IeeeOperations.pzero prec emax).

(* A head with +0 after it: a bound when the head is not a NaN and not -infinity. *)
Lemma u2_bound_single : forall a : float, xlt (XInf true) (xv a) = true -> upward_bound_2 a pzero.
Proof.
intros a K. assert (Z := upward2_pzero_zero prec emax).
destruct (upward_xval_cases prec emax a) as [[_ E]|[[s [E1 E2]]|[F _]]].
- rewrite E in K. discriminate K.
- subst a. destruct s; [rewrite E2 in K; discriminate K|].
  exact (upward_bound_inf prec emax _ Z).
- left. exact (upper_pair_zero prec emax a _ F Z).
Qed.

Lemma u2_xval_2_pzero : forall a : float, xv2 a pzero = xv a.
Proof. intros a. exact (upward2_xval_2_zero prec emax a _ (upward2_pzero_zero prec emax)). Qed.

End Upward2Simple.

Theorem upward_to_upward1_2_correct : upward_to_upward1_2_spec.
Proof.
intros prec emax Hp He xuh xul xnh xnl C.
unfold Upward2Model.upward_to_upward1_2. cbv beta iota zeta.
destruct C as [E|N].
- (* the empty set: two NaN heads *)
  assert (E1 : upward_empty_1 xuh xnh) by exact (upward_empty_2_heads prec emax _ _ _ _ E).
  refine (conj (or_introl E1) (conj _ (conj _ (conj _ _)))).
  + split; intros _; [exact E|exact E1].
  + intros x K. elim (upward_empty_2_no_member prec emax _ _ _ _ x E K).
  + intros K. elim (upward_empty_not_nonempty_2 prec emax _ _ _ _ E K).
  + intros [Fu _]. elim (upward2_nan_not_finite prec emax xuh (proj1 E) Fu).
- (* a nonempty state: the heads, the bounds rounded outward *)
  destruct (upward_2_heads prec emax _ _ _ _ N) as [Hn [Hu [Ln [Lu NE]]]].
  refine (conj (or_intror NE) (conj _ (conj _ (conj _ _)))).
  + split; intros K.
    * elim (upward_nonempty_not_empty prec emax _ _ NE K).
    * elim (upward_empty_not_nonempty_2 prec emax _ _ _ _ K N).
  + intros x [K1 K2]. split; [exact (xle_trans _ _ _ Ln K1)|exact (xle_trans _ _ _ K2 Lu)].
  + intros _ lo hi L H.
    destruct (upward_2_bounds_of prec emax _ _ _ _ _ N (upward2_range_id _) lo hi L H) as [El Eh].
    rewrite <- El, <- Eh. split; [exact Hn|exact Hu].
  + intros [Fu Fn]. split.
    * intros _ z K. apply (proj1 (upward2_range_id _ _)) in K.
      exact (upward_2_bounded_range prec emax _ _ _ _ N Fu Fn z K).
    * intros _. split; assumption.
Qed.

Theorem upward_bounds_2_correct : upward_bounds_2_spec.
Proof.
intros prec emax Hp He nan_opp xuh xul xnh xnl C.
unfold Upward2Model.upward_bounds_2. cbv beta iota zeta.
rewrite (neg_pinf prec emax nan_opp).
destruct C as [E|N].
- (* the empty set: (+inf, -inf) *)
  rewrite (unord_nan_l prec emax xuh xuh (proj1 E)). cbv beta iota.
  assert (EI : interval_empty_1 (IeeeOperations.pinf prec emax) (B754_infinity prec emax true))
    by (split; reflexivity).
  refine (conj (or_introl EI) (conj _ (conj _ (conj _ _)))).
  + split; intros _; [exact E|exact EI].
  + intros x K. elim (upward_empty_2_no_member prec emax _ _ _ _ x E K).
  + intros K. elim (upward_empty_not_nonempty_2 prec emax _ _ _ _ E K).
  + intros [Fu _]. elim (upward2_nan_not_finite prec emax xuh (proj1 E) Fu).
- (* a nonempty state: (-nh, uh), the bounds rounded outward *)
  destruct (upward_nonempty_2_heads prec emax _ _ _ _ N) as [Nu _].
  rewrite (unord_not_nan prec emax xuh xuh Nu Nu). cbv beta iota.
  destruct (upward_2_heads prec emax _ _ _ _ N) as [Hn [Hu [Ln [Lu NE]]]].
  assert (Vn : xval (IeeeOperations.neg prec emax nan_opp xnh) = xopp (xval xnh))
    by apply (xval_neg prec emax).
  assert (NI : interval_nonempty_1 (IeeeOperations.neg prec emax nan_opp xnh) xuh)
    by (unfold interval_nonempty_1; rewrite Vn; exact NE).
  refine (conj (or_intror NI) (conj _ (conj _ (conj _ _)))).
  + split; intros K.
    * elim (nonempty_not_empty prec emax _ _ NI K).
    * elim (upward_empty_not_nonempty_2 prec emax _ _ _ _ K N).
  + intros x [K1 K2]. unfold in_interval_1, xmember. rewrite Vn.
    split; [exact (xle_trans _ _ _ Ln K1)|exact (xle_trans _ _ _ K2 Lu)].
  + intros _ lo hi L H.
    destruct (upward_2_bounds_of prec emax _ _ _ _ _ N (upward2_range_id _) lo hi L H) as [El Eh].
    rewrite Vn, <- El, <- Eh. split; [exact Hn|exact Hu].
  + intros [Fu Fn]. split.
    * intros _ z K. apply (proj1 (upward2_range_id _ _)) in K.
      exact (upward_2_bounded_range prec emax _ _ _ _ N Fu Fn z K).
    * intros _. split; [|exact Fu]. unfold finite, IeeeOperations.neg.
      rewrite is_finite_Bopp. exact Fn.
Qed.

Theorem upward_from_upward1_2_correct : upward_from_upward1_2_spec.
Proof.
intros prec emax Hp He xu xn C.
unfold Upward2Model.upward_from_upward1_2. cbv beta iota zeta.
destruct C as [E|N].
- (* the empty set: (NaN, NaN, NaN, NaN) *)
  destruct E as [Nu Nn].
  rewrite (unord_nan_l prec emax xu xu Nu), (unord_nan_l prec emax xn xn Nn). cbv beta iota.
  assert (EZ : upward_empty_2 xu xu xn xn)
    by (split; [exact Nu|split; [exact Nn|split; left; assumption]]).
  refine (conj (or_introl EZ) (conj _ (conj _ _))).
  + split; intros _; [split; assumption|exact EZ].
  + intros z. split; intros K; exfalso.
    * exact (upward_empty_2_no_member prec emax _ _ _ _ z EZ K).
    * exact (upward_empty_no_member prec emax xu xn z (conj Nu Nn) K).
  + intros K. elim (upward_empty_not_nonempty prec emax _ _ (conj Nu Nn) K).
- (* a nonempty state: (u, +0, n, +0), the same bounds *)
  destruct (upward_nonempty_lanes prec emax xu xn N) as [Nu [Nn _]].
  rewrite (unord_not_nan prec emax xu xu Nu Nu), (unord_not_nan prec emax xn xn Nn Nn).
  cbv beta iota.
  rewrite 2!(u2_xval_2_pzero prec emax).
  destruct N as [N1 [N2 N3]].
  assert (Bn : xlt (XInf true) (xval xn) = true).
  { change (XInf true) with (xopp (XInf false)). rewrite <- (xopp_involutive (xval xn)).
    rewrite upward_xlt_opp. exact N2. }
  assert (NZ : upward_nonempty_2 xu (IeeeOperations.pzero prec emax) xn
                                 (IeeeOperations.pzero prec emax)).
  { split; [exact (u2_bound_single prec emax xu N3)|split; [exact (u2_bound_single prec emax xn Bn)|]].
    rewrite 2!(u2_xval_2_pzero prec emax). split; [exact N1|split; [exact N2|exact N3]]. }
  refine (conj (or_intror NZ) (conj _ (conj _ _))).
  + split; intros K.
    * elim (upward_empty_not_nonempty_2 prec emax _ _ _ _ K NZ).
    * elim (upward_empty_not_nonempty prec emax _ _ K (conj N1 (conj N2 N3))).
  + intros z. unfold in_upward_2, in_upward_1. rewrite 2!(u2_xval_2_pzero prec emax). tauto.
  + intros _. split; reflexivity.
Qed.

Theorem upward_make_2_correct : upward_make_2_spec.
Proof.
intros prec emax Hp He nan_opp nan_const lo hi.
unfold Upward2Model.upward_make_2. cbv beta iota zeta.
rewrite (le_xval prec emax), !(lt_xval prec emax), (eq_xval prec emax), (neg_pinf prec emax nan_opp).
change (xval (IeeeOperations.pinf prec emax)) with (XInf false).
change (xval (B754_infinity prec emax true)) with (XInf true).
change (xval (IeeeOperations.pzero prec emax)) with (XFin 0).
assert (Z := upward2_pzero_zero prec emax).
destruct (andb (andb (xle (xval lo) (xval hi)) (xlt (xval lo) (XInf false)))
               (xlt (XInf true) (xval hi))) eqn:V; cbv beta iota.
- (* the pair describes an interval: (hi, +0, -lo, +0), -lo made +0 for a zero lo *)
  apply andb_true_iff in V. destruct V as [V V3]. apply andb_true_iff in V.
  destruct V as [V1 V2].
  assert (N : xnonempty (xval lo) (xval hi)) by (split; [exact V1|split; [exact V2|exact V3]]).
  set (mlo := if xeq (xval lo) (XFin 0) then IeeeOperations.pzero prec emax
              else IeeeOperations.neg prec emax nan_opp lo).
  rewrite 2!(u2_xval_2_pzero prec emax).
  assert (Em : xval mlo = xopp (xval lo)).
  { unfold mlo. destruct (xeq (xval lo) (XFin 0)) eqn:K.
    - apply xeq_eq in K. rewrite K. cbn. f_equal. ring.
    - apply (xval_neg prec emax). }
  assert (Em' : xopp (xval mlo) = xval lo) by (rewrite Em; apply xopp_involutive).
  assert (Bm : xlt (XInf true) (xval mlo) = true).
  { rewrite Em. change (XInf true) with (xopp (XInf false)). rewrite upward_xlt_opp. exact V2. }
  split.
  + right. split; [exact (u2_bound_single prec emax hi V3)|split; [exact (u2_bound_single prec emax mlo Bm)|]].
    rewrite 2!(u2_xval_2_pzero prec emax), Em'. exact N.
  + split; [intros _; split; [exact Em'|split; [reflexivity|split; exact Z]]|].
    split.
    * intros [K|[K|[s [K1 K2]]]]; exfalso.
      -- rewrite (proj2 (upward_xval_nan prec emax lo) K) in V1. discriminate V1.
      -- rewrite (proj2 (upward_xval_nan prec emax hi) K), upward_xle_nan_r in V1. discriminate V1.
      -- rewrite K1, K2 in N. destruct N as [_ [W1 W2]]. destruct s; discriminate.
    * intros K. elim (xle_not_xlt _ _ V1 K).
- assert (NN : ~ xnonempty (xval lo) (xval hi)).
  { intros [N1 [N2 N3]]. rewrite N1, N2, N3 in V. discriminate V. }
  destruct (xlt (xval hi) (xval lo)) eqn:R; cbv beta iota.
  + (* reversed bounds: the empty set *)
    assert (EZ : upward_empty_2 (IeeeOperations.cnan prec emax nan_const)
                   (IeeeOperations.cnan prec emax nan_const) (IeeeOperations.cnan prec emax nan_const)
                   (IeeeOperations.cnan prec emax nan_const)).
    { assert (C := cnan_nan prec emax nan_const).
      split; [exact C|split; [exact C|split; left; exact C]]. }
    split; [now left|].
    split; [intros K; elim (NN K)|].
    split; [|intros _; exact EZ].
    intros [K|[K|[s [K1 K2]]]]; exfalso.
    * rewrite (proj2 (upward_xval_nan prec emax lo) K), upward_xlt_nan_r in R. discriminate R.
    * rewrite (proj2 (upward_xval_nan prec emax hi) K) in R. discriminate R.
    * rewrite K1, K2 in R. destruct s; discriminate R.
  + (* a NaN bound, or the same infinity twice: the whole line *)
    split.
    * right. split; [exact (upward_bound_inf prec emax _ Z)|split; [exact (upward_bound_inf prec emax _ Z)|]].
      rewrite (u2_xval_2_pzero prec emax). split; [reflexivity|split; reflexivity].
    * split; [intros K; elim (NN K)|].
      split; [intros _; split; [reflexivity|split; [reflexivity|split; exact Z]]|].
      intros K. discriminate K.
Qed.

(** * To the default interval of two limbs, rounding to nearest *)

Section Upward2ToInterval.
Variable prec emax : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.
Context {prec_lt_emax_ : BinarySingleNaN.Prec_lt_emax prec emax}.

Notation float := (binary_float prec emax).
Notation nan_of := {x : float | is_nan prec emax x = true}.
Variable nan_plus nan_minus : float -> float -> nan_of.
Variable nan_opp nan_abs : float -> nan_of.

Notation emin := (3 - emax - prec)%Z.
Notation fexp := (FLT_exp emin prec).
Notation format := (generic_format radix2 fexp).
Notation rnd := (round radix2 fexp (Znearest tie_even)).
Notation xv := (@xval prec emax).
Notation xv2 := (@xval_2 prec emax).
Notation Om := (omega prec emax).
Notation b2r := (B2R prec emax).
Notation pinf := (IeeeOperations.pinf prec emax).
Notation pzero := (IeeeOperations.pzero prec emax).
Notation neg := (IeeeOperations.neg prec emax nan_opp).
Notation fabs := (IeeeOperations.abs prec emax nan_abs).
Notation flt := (IeeeOperations.lt prec emax).
Notation feq := (IeeeOperations.eq prec emax).
Notation add := (IeeeOperations.add prec emax nan_plus).
Notation sub := (IeeeOperations.sub prec emax nan_minus).

(* One bound of the listing: (s, t) rounded to nearest, and its negation (-s, -t), with +0 for a
   zero second limb and for the second limb of an infinite head. *)
Definition u2_rn_lane (h l : float) : float * float * float * float :=
  let s := add h l in
  let d := sub s h in
  let t := sub l d in
  let sa := fabs s in
  let sf := flt sa pinf in
  let nf := negb sf in
  let tc := if nf then pzero else t in
  let z := feq tc pzero in
  (s, if z then pzero else tc, neg s, if z then pzero else neg tc).

Lemma u2_to_interval_eq :
  forall xuh xul xnh xnl : float,
  Upward2Model.upward_to_interval_2 prec emax nan_plus nan_minus nan_opp nan_abs xuh xul xnh xnl =
  let '(su, ul, _, _) := u2_rn_lane xuh xul in
  let '(_, _, lh, ll) := u2_rn_lane xnh xnl in
  let em := IeeeUpwardOperations.unord prec emax xuh xuh in
  (if em then pinf else lh, if em then pzero else ll, if em then neg pinf else su,
   if em then pzero else ul).
Proof. reflexivity. Qed.

Lemma u2_xval_2_fin :
  forall x0 x1 : float, is_finite prec emax x0 = true -> xv2 x0 x1 = XFin (b2r x0 + b2r x1).
Proof. intros x0 x1 F. unfold xval_2, val. now rewrite F. Qed.

Lemma u2_neg_finite : forall x : float, is_finite prec emax (neg x) = is_finite prec emax x.
Proof. intros x. apply is_finite_Bopp. Qed.

Lemma u2_neg_val : forall x : float, b2r (neg x) = - b2r x.
Proof. intros x. apply B2R_Bopp. Qed.

(* A bound of a state becomes a canonical pair of the default type with the same value, and its
   negation the negated value. *)
Lemma u2_rn_lane_correct :
  forall h l a b c d : float, upward_bound_2 h l -> u2_rn_lane h l = (a, b, c, d) ->
  canonical_2 a b /\ xv2 a b = xv2 h l /\ canonical_2 c d /\ xv2 c d = xopp (xv2 h l).
Proof.
intros h l a b c d B E. unfold u2_rn_lane in E. cbv zeta in E.
injection E as Ea Eb Ec Ed. subst a b c d.
assert (Z := upward2_pzero_zero prec emax).
destruct (upward_bound_cases prec emax h l B) as [[H [E1 _]]|[Eh [[sz Ez] [E1 _]]]]; rewrite E1.
- (* an upper pair: (RN(h + l), h + l - RN(h + l)), two exact operations *)
  assert (Rg := upper_pair_range prec emax h l H).
  assert (Tl := upper_pair_tail prec emax h l H).
  destruct (upper_pair_sign prec emax h l H) as [[S1 S2] _].
  assert (Bd := upper_pair_bounds prec emax h l H).
  destruct H as [Fh [Fl _]].
  assert (Fmh := upward2_val_format prec emax h).
  assert (Fml := upward2_val_format prec emax l).
  assert (Oh := upward2_val_omega prec emax h).
  assert (FO := upward2_format_omega prec emax).
  assert (Op := upward2_omega_pos prec emax).
  assert (OT : Om < bpow radix2 emax) by exact (Omega_lt_top prec emax).
  unfold finite, val in *.
  destruct (add_spec prec emax nan_plus h l Fh Fl) as [AF AV].
  set (v := b2r h + b2r l) in *.
  (* s = RN(v), within Omega *)
  assert (SR : - Om <= rnd v <= Om).
  { split.
    - apply (round_ge_generic radix2 fexp (Znearest tie_even) (- Om) v);
        [apply generic_format_opp; exact FO|lra].
    - apply (round_le_generic radix2 fexp (Znearest tie_even) v Om); [exact FO|lra]. }
  assert (Fs : is_finite prec emax (add h l) = true).
  { apply AF. unfold IeeeBridge.inrange.
    apply Rle_lt_trans with Om; [apply Rabs_le; exact SR|exact OT]. }
  assert (Vs : b2r (add h l) = rnd v) by exact (AV Fs).
  set (s := add h l) in *.
  (* d = s - h, exact: Fast2Sum's first step *)
  assert (FD : format (rnd v - b2r h))
    by exact (Upward2RealSum.fast2sum_first_exact emin prec (Znearest tie_even) _ _ Fmh Fml Tl).
  assert (SS : Rabs (rnd v - b2r h) <= Om).
  { destruct (Rle_or_lt v 0) as [K|K].
    - assert (K1 : b2r h <= 0) by (apply S2; exact K).
      assert (K2 : rnd v <= 0)
        by (apply (round_le_generic radix2 fexp (Znearest tie_even) v 0);
            [apply generic_format_0|exact K]).
      apply Rabs_le. lra.
    - assert (K2 : 0 <= rnd v)
        by (apply (round_ge_generic radix2 fexp (Znearest tie_even) 0 v);
            [apply generic_format_0|lra]).
      apply Rabs_le. lra. }
  destruct (sub_spec prec emax nan_minus s h Fs Fh) as [DF DV].
  rewrite Vs in DF, DV.
  rewrite (round_generic radix2 fexp (Znearest tie_even) _ FD) in DF, DV.
  assert (Fd : is_finite prec emax (sub s h) = true).
  { apply DF. unfold IeeeBridge.inrange. apply Rle_lt_trans with Om; [exact SS|exact OT]. }
  assert (Vd : b2r (sub s h) = rnd v - b2r h) by exact (DV Fd).
  set (d := sub s h) in *.
  (* t = v - s, exact: the error of a sum rounded to nearest *)
  assert (FT : format (b2r l - (rnd v - b2r h))).
  { replace (b2r l - (rnd v - b2r h)) with (- (rnd v - v)) by (unfold v; ring).
    apply generic_format_opp. exact (plus_error radix2 fexp tie_even _ _ Fmh Fml). }
  assert (TB : Rabs (b2r l - (rnd v - b2r h)) <= Om).
  { replace (b2r l - (rnd v - b2r h)) with (- (rnd v - v)) by (unfold v; ring).
    rewrite Rabs_Ropp.
    destruct (round_N_pt radix2 fexp tie_even v) as [_ Hn].
    specialize (Hn (b2r h) Fmh).
    replace (b2r h - v) with (- b2r l) in Hn by (unfold v; ring). rewrite Rabs_Ropp in Hn.
    apply Rle_trans with (1 := Hn). apply Rle_trans with (1 := Tl). apply Rabs_le. exact Oh. }
  destruct (sub_spec prec emax nan_minus l d Fl Fd) as [TF TV].
  rewrite Vd in TF, TV.
  rewrite (round_generic radix2 fexp (Znearest tie_even) _ FT) in TF, TV.
  assert (Ft : is_finite prec emax (sub l d) = true).
  { apply TF. unfold IeeeBridge.inrange. apply Rle_lt_trans with Om; [exact TB|exact OT]. }
  assert (Vt : b2r (sub l d) = v - rnd v) by (rewrite (TV Ft); unfold v; ring).
  set (t := sub l d) in *.
  (* the tests: s is finite, so tc = t *)
  rewrite (lt_abs_pinf prec emax nan_abs s), Fs. cbn [negb].
  rewrite (eq_finite prec emax t pzero Ft eq_refl). change (b2r pzero) with 0.
  assert (N0 : normalized_2 emin prec (rnd v) (v - rnd v)).
  { split; [rewrite <- Vs; exact (upward2_val_format prec emax s)|].
    split; [rewrite <- Vt; exact (upward2_val_format prec emax t)|].
    replace (rnd v + (v - rnd v)) with v by ring. reflexivity. }
  assert (N1 := normalized_2_opp _ _ _ _ N0).
  assert (Fns : is_finite prec emax (neg s) = true) by (rewrite u2_neg_finite; exact Fs).
  assert (Vns : b2r (neg s) = - rnd v) by (rewrite u2_neg_val, Vs; reflexivity).
  destruct (Req_bool_spec (b2r t) 0) as [Zt|Zt].
  + (* a zero rest: +0 second limbs *)
    assert (Ev : v - rnd v = 0) by lra.
    rewrite Ev in N0, N1. rewrite Ropp_0 in N1.
    split; [|split; [|split]].
    * left. split; [exact Fs|split; [reflexivity|]].
      change (val pzero) with 0. unfold val. rewrite Vs. exact N0.
    * rewrite (u2_xval_2_fin s pzero Fs), Vs. change (b2r pzero) with 0. f_equal. lra.
    * left. split; [exact Fns|split; [reflexivity|]].
      change (val pzero) with 0. unfold val. rewrite Vns. exact N1.
    * rewrite (u2_xval_2_fin (neg s) pzero Fns), Vns. change (b2r pzero) with 0.
      cbn [xopp]. f_equal. lra.
  + (* the rest t, and -t *)
    assert (Fnt : is_finite prec emax (neg t) = true) by (rewrite u2_neg_finite; exact Ft).
    assert (Vnt : b2r (neg t) = - (v - rnd v)) by (rewrite u2_neg_val, Vt; reflexivity).
    split; [|split; [|split]].
    * left. split; [exact Fs|split; [exact Ft|]]. unfold val. rewrite Vs, Vt. exact N0.
    * rewrite (u2_xval_2_fin s t Fs), Vs, Vt. f_equal. ring.
    * left. split; [exact Fns|split; [exact Fnt|]]. unfold val. rewrite Vns, Vnt. exact N1.
    * rewrite (u2_xval_2_fin (neg s) (neg t) Fns), Vns, Vnt. cbn [xopp]. f_equal. ring.
- (* (+inf, a zero): (+inf, +0) and (-inf, +0) *)
  subst h l.
  assert (Es : add (infinity prec emax false) (B754_zero prec emax sz) = pinf)
    by (destruct sz; reflexivity).
  rewrite Es, (lt_abs_pinf prec emax nan_abs pinf).
  change (is_finite prec emax pinf) with false. cbn [negb].
  assert (Ez0 : feq pzero pzero = true) by reflexivity.
  rewrite Ez0, (neg_pinf prec emax nan_opp).
  split; [right; left; split; [exists false; reflexivity|exact Z]|].
  split; [reflexivity|].
  split; [right; left; split; [exists true; reflexivity|exact Z]|].
  reflexivity.
Qed.

End Upward2ToInterval.

Theorem upward_to_interval_2_correct : upward_to_interval_2_spec.
Proof.
intros prec emax Hp He nan_plus nan_minus nan_opp nan_abs xuh xul xnh xnl C.
rewrite (u2_to_interval_eq prec emax nan_plus nan_minus nan_opp nan_abs).
destruct (u2_rn_lane prec emax nan_plus nan_minus nan_opp nan_abs xuh xul)
  as [[[su ul] lu0] lu1] eqn:Eu.
destruct (u2_rn_lane prec emax nan_plus nan_minus nan_opp nan_abs xnh xnl)
  as [[[un0 un1] lh] ll] eqn:En.
cbv beta iota zeta.
rewrite (neg_pinf prec emax nan_opp).
destruct C as [E|N].
- (* the empty set: the default empty set (+inf, +0, -inf, +0) *)
  rewrite (unord_nan_l prec emax xuh xuh (proj1 E)). cbv beta iota.
  assert (Z := upward2_pzero_zero prec emax).
  assert (EI : interval_empty_2 (IeeeOperations.pinf prec emax) (IeeeOperations.pzero prec emax)
                 (B754_infinity prec emax true) (IeeeOperations.pzero prec emax))
    by (split; [reflexivity|split; [exact Z|split; [reflexivity|exact Z]]]).
  refine (conj (or_introl EI) (conj _ (conj _ _))).
  + split; intros _; [exact E|exact EI].
  + intros z. split; intros K; exfalso.
    * destruct K as [K _]. cbn in K. discriminate K.
    * exact (upward_empty_2_no_member prec emax _ _ _ _ z E K).
  + intros K. elim (upward_empty_not_nonempty_2 prec emax _ _ _ _ E K).
- (* a nonempty state: each bound converted *)
  destruct (upward_nonempty_2_heads prec emax _ _ _ _ N) as [Nu _].
  rewrite (unord_not_nan prec emax xuh xuh Nu Nu). cbv beta iota.
  assert (N' := N). destruct N' as [Bu [Bn X]].
  destruct (u2_rn_lane_correct prec emax nan_plus nan_minus nan_opp nan_abs _ _ _ _ _ _ Bu Eu)
    as [Cu [Vu _]].
  destruct (u2_rn_lane_correct prec emax nan_plus nan_minus nan_opp nan_abs _ _ _ _ _ _ Bn En)
    as [_ [_ [Cl Vl]]].
  assert (NI : interval_nonempty_2 lh ll su ul).
  { split; [exact Cl|split; [exact Cu|]]. rewrite Vl, Vu. exact X. }
  refine (conj (or_intror NI) (conj _ (conj _ _))).
  + split; intros K.
    * elim (nonempty_not_empty_2 prec emax _ _ _ _ NI K).
    * elim (upward_empty_not_nonempty_2 prec emax _ _ _ _ K N).
  + intros z. unfold in_interval_2, in_upward_2. rewrite Vl, Vu. tauto.
  + intros _. split; assumption.
Qed.

(** * From the default interval of two limbs: the excess, in real numbers *)

Section Upward2Excess.
Variable emin prec : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.

Notation fexp := (FLT_exp emin prec).
Notation format := (generic_format radix2 fexp).
Notation ru := (round radix2 fexp Zceil).

(* r = v - RU(v), a sum of two numbers of the format, rounded upward: exact below
   2^(emin + p); above, |r| < ulp(v) = 2^(mag(v) - p), so ulp(r) <= 2^(mag(v) - 2p), which is
   at most 2 u^2 |v|. *)
Lemma u2_excess_two_sum :
  forall b x y : R, format x -> format y -> b - ru b = x + y ->
  ru (b - ru b) - (b - ru b) <= 2 * bpow radix2 (- prec) ^ 2 * Rabs b.
Proof.
intros b x y Fx Fy E.
assert (Q : 0 <= 2 * bpow radix2 (- prec) ^ 2)
  by (apply Rmult_le_pos; [lra|apply pow_le, bpow_ge_0]).
assert (P : 0 <= 2 * bpow radix2 (- prec) ^ 2 * Rabs b)
  by (apply Rmult_le_pos; [exact Q|apply Rabs_pos]).
set (r := b - ru b).
destruct (Rle_or_lt (Rabs r) (bpow radix2 (prec + emin))) as [S|L].
- (* below 2^(emin + p): r is a number of the format *)
  assert (Fr : format r).
  { unfold r. rewrite E. apply (FLT_format_plus_small radix2 emin prec); [exact Fx|exact Fy|].
    rewrite <- E. exact S. }
  rewrite (round_generic radix2 fexp Zceil r Fr). lra.
- assert (Hr : r <> 0).
  { intros K. rewrite K, Rabs_R0 in L. generalize (bpow_gt_0 radix2 (prec + emin)). lra. }
  assert (Hb : b <> 0).
  { intros K. apply Hr. unfold r. rewrite K, (round_0 radix2 fexp Zceil). ring. }
  (* |r| < ulp(b) = 2^(mag(b) - p) *)
  assert (U1 : Rabs r < ulp radix2 fexp b).
  { unfold r. rewrite <- Rabs_Ropp. replace (- (b - ru b)) with (ru b - b) by ring.
    exact (error_lt_ulp radix2 fexp Zceil b Hb). }
  assert (Eb : ulp radix2 fexp b = bpow radix2 (mag radix2 b - prec)).
  { rewrite (ulp_neq_0 radix2 fexp b Hb). unfold cexp, FLT_exp.
    destruct (Z.le_gt_cases emin (mag radix2 b - prec)) as [K|K].
    - rewrite Z.max_l by exact K. reflexivity.
    - exfalso. rewrite (ulp_neq_0 radix2 fexp b Hb) in U1. unfold cexp, FLT_exp in U1.
      rewrite Z.max_r in U1 by lia.
      assert (bpow radix2 emin <= bpow radix2 (prec + emin))
        by (apply bpow_le; generalize prec_gt_0_; unfold Prec_gt_0; lia).
      lra. }
  assert (Mr : (mag radix2 r <= mag radix2 b - prec)%Z).
  { apply mag_le_bpow; [exact Hr|]. rewrite <- Eb. exact U1. }
  (* ulp(r) = 2^(mag(r) - p) *)
  assert (Er : ulp radix2 fexp r = bpow radix2 (mag radix2 r - prec)).
  { rewrite (ulp_neq_0 radix2 fexp r Hr). unfold cexp, FLT_exp.
    assert (K : (prec + emin < mag radix2 r)%Z).
    { apply (lt_bpow radix2). apply Rlt_trans with (1 := L). apply bpow_mag_gt. }
    rewrite Z.max_l by lia. reflexivity. }
  assert (U2 : ru r - r < ulp radix2 fexp r).
  { apply Rle_lt_trans with (Rabs (ru r - r)); [apply Rle_abs|].
    exact (error_lt_ulp radix2 fexp Zceil r Hr). }
  assert (B1 : bpow radix2 (mag radix2 r - prec)
               <= bpow radix2 (mag radix2 b - 1) * (2 * bpow radix2 (- prec) ^ 2)).
  { replace (2 * bpow radix2 (- prec) ^ 2) with (bpow radix2 (1 + - prec + - prec)).
    - rewrite <- bpow_plus. apply bpow_le. lia.
    - rewrite 2!bpow_plus. change (bpow radix2 1) with 2. ring. }
  assert (B2 := bpow_mag_le radix2 b Hb).
  assert (B3 : bpow radix2 (mag radix2 b - 1) * (2 * bpow radix2 (- prec) ^ 2)
               <= Rabs b * (2 * bpow radix2 (- prec) ^ 2))
    by (apply Rmult_le_compat_r; [exact Q|exact B2]).
  rewrite Er in U2. lra.
Qed.

(* RU(v) + RU(v - RU(v)) is at most the value of every pair (h, l) of numbers of the format with
   RU(h + l) = h and h + l >= v. *)
Lemma u2_least :
  forall v h l : R, format h -> format l -> ru (h + l) = h -> v <= h + l ->
  ru v + ru (v - ru v) <= h + l.
Proof.
intros v h l Fh Fl Hr Hv.
assert (S1 : ru v <= h) by (rewrite <- Hr; apply (round_le radix2 fexp Zceil); exact Hv).
assert (Fs : format (ru v)) by exact (generic_format_round radix2 fexp Zceil v).
assert (Vs : v <= ru v) by exact (proj1 (proj2 (round_UP_pt radix2 fexp v))).
assert (T0 : ru (v - ru v) <= 0)
  by (apply (round_le_generic radix2 fexp Zceil); [apply generic_format_0|lra]).
destruct (Rle_lt_or_eq_dec _ _ S1) as [K|K].
- (* RU(v) < h: h + l > RU(v), since RU(h + l) = h *)
  destruct (Rle_or_lt (h + l) (ru v)) as [K2|K2]; [|lra].
  exfalso.
  assert (K3 : ru (h + l) <= ru v) by (apply (round_le_generic radix2 fexp Zceil); [exact Fs|exact K2]).
  lra.
- (* RU(v) = h: l >= v - h, a number of the format, so l >= RU(v - h) *)
  rewrite K.
  assert (K2 : ru (v - h) <= l) by (apply (round_le_generic radix2 fexp Zceil); [exact Fl|lra]).
  lra.
Qed.

End Upward2Excess.

(** * From the default interval of two limbs, rounding upward *)

Section Upward2FromInterval.
Variable prec emax : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.
Context {prec_lt_emax_ : BinarySingleNaN.Prec_lt_emax prec emax}.

Notation float := (binary_float prec emax).
Notation nan_of := {x : float | is_nan prec emax x = true}.
Variable nan_plus nan_minus : float -> float -> nan_of.
Variable nan_opp nan_abs : float -> nan_of.
Variable nan_const : nan_of.

Notation emin := (3 - emax - prec)%Z.
Notation fexp := (FLT_exp emin prec).
Notation format := (generic_format radix2 fexp).
Notation ru := (round radix2 fexp Zceil).
Notation xv := (@xval prec emax).
Notation xv2 := (@xval_2 prec emax).
Notation Om := (omega prec emax).
Notation b2r := (B2R prec emax).
Notation pinf := (IeeeOperations.pinf prec emax).
Notation pzero := (IeeeOperations.pzero prec emax).
Notation cnan := (IeeeOperations.cnan prec emax nan_const).
Notation cmax := (IeeeUpwardOperations.cmax prec emax).
Notation neg := (IeeeOperations.neg prec emax nan_opp).
Notation fabs := (IeeeOperations.abs prec emax nan_abs).
Notation flt := (IeeeOperations.lt prec emax).
Notation feq := (IeeeOperations.eq prec emax).
Notation add_ru := (IeeeUpwardOperations.add_ru prec emax nan_plus).
Notation sub_ru := (IeeeUpwardOperations.sub_ru prec emax nan_minus).

Lemma u2_Om_le : bpow radix2 (emax - 1) <= Om.
Proof.
unfold omega.
assert (E2 : bpow radix2 (1 + (emax - 1)) = 2 * bpow radix2 (emax - 1))
  by (rewrite bpow_plus; reflexivity).
replace (1 + (emax - 1))%Z with emax in E2 by ring.
assert (bpow radix2 (emax - prec) <= bpow radix2 (emax - 1))
  by (apply bpow_le; generalize prec_gt_0_; unfold Prec_gt_0; lia).
lra.
Qed.

Lemma u2_xru :
  forall t : R,
  xru prec emax (XFin t) =
  if Rlt_bool Om t then XInf false else if Rlt_bool t (- Om) then XFin (- Om) else XFin (ru t).
Proof. intros t. exact (xru_real prec emax t). Qed.

Lemma u2_xru_in : forall t : R, - Om <= t <= Om -> xru prec emax (XFin t) = XFin (ru t).
Proof. intros t H. exact (xru_in prec emax t H). Qed.

Lemma u2_xval_2_real :
  forall (x0 x1 : float) (r : R), xv2 x0 x1 = XFin r -> finite x0 /\ b2r x0 + b2r x1 = r.
Proof.
intros x0 x1 r E. unfold xval_2, val in E. unfold finite.
destruct (is_finite prec emax x0).
- injection E as E. split; [reflexivity|exact E].
- destruct (is_nan prec emax x0); discriminate E.
Qed.

(* The head +-Omega: under the threshold |v| <= 2^(emax-1), only at precision 1, where the
   excess RU(v) - v is below ulp(v) <= |v| = 4 u^2 |v|. *)
Lemma u2_excess_top :
  forall b : R, Rabs (ru b) = Om -> Rabs b <= bpow radix2 (emax - 1) ->
  ru b - b <= 4 * bpow radix2 (- prec) ^ 2 * Rabs b.
Proof.
intros b A B.
assert (OL := u2_Om_le).
assert (Op := upward2_omega_pos prec emax).
assert (FO := upward2_format_omega prec emax).
assert (Pp : (0 < prec)%Z) by (generalize prec_gt_0_; unfold Prec_gt_0; lia).
assert (Pe : (prec < emax)%Z) by (generalize prec_lt_emax_; unfold BinarySingleNaN.Prec_lt_emax; lia).
assert (Hb : b <= ru b) by exact (proj1 (proj2 (round_UP_pt radix2 fexp b))).
assert (Pq : 0 <= 4 * bpow radix2 (- prec) ^ 2 * Rabs b)
  by (apply Rmult_le_pos; [apply Rmult_le_pos; [lra|apply pow_le, bpow_ge_0]|apply Rabs_pos]).
destruct (Rle_or_lt 0 (ru b)) as [S|S].
2: { (* RU(v) = -Omega: v = -Omega *)
  rewrite Rabs_left in A by exact S. apply Rabs_le_inv in B. lra. }
rewrite Rabs_pos_eq in A by exact S.
(* v > 0 *)
assert (Pb : 0 < b).
{ destruct (Rle_or_lt b 0) as [K|K]; [exfalso|exact K].
  assert (K2 : ru b <= 0)
    by (apply (round_le_generic radix2 fexp Zceil); [apply generic_format_0|exact K]).
  lra. }
(* the precision is 1: otherwise 2^(emax-1) is a number of the format below Omega *)
assert (P1 : (prec <= 1)%Z).
{ destruct (Z.le_gt_cases prec 1) as [K|K]; [exact K|exfalso].
  assert (F2 : format (bpow radix2 (emax - 1)))
    by (apply generic_format_FLT_bpow; try exact prec_gt_0_; lia).
  assert (K2 : ru b <= bpow radix2 (emax - 1)).
  { apply (round_le_generic radix2 fexp Zceil); [exact F2|]. apply Rabs_le_inv in B. lra. }
  assert (K3 : bpow radix2 (emax - 1) < Om).
  { unfold omega.
    assert (E2 : bpow radix2 (1 + (emax - 1)) = 2 * bpow radix2 (emax - 1))
      by (rewrite bpow_plus; reflexivity).
    replace (1 + (emax - 1))%Z with emax in E2 by ring.
    assert (bpow radix2 (emax - prec) < bpow radix2 (emax - 1)) by (apply bpow_lt; lia).
    lra. }
  lra. }
(* v is at least 2^(emin + p - 1): otherwise RU(v) <= 2^(emin + p - 1) < Omega *)
assert (Bm : bpow radix2 (3 - emax - prec + prec - 1) <= Rabs b).
{ rewrite Rabs_pos_eq by lra.
  destruct (Rle_or_lt (bpow radix2 (3 - emax - prec + prec - 1)) b) as [K|K]; [exact K|exfalso].
  assert (F2 : format (bpow radix2 (3 - emax - prec + prec - 1)))
    by (apply generic_format_FLT_bpow; try exact prec_gt_0_; lia).
  assert (K2 : ru b <= bpow radix2 (3 - emax - prec + prec - 1))
    by (apply (round_le_generic radix2 fexp Zceil); [exact F2|lra]).
  assert (K3 : bpow radix2 (3 - emax - prec + prec - 1) < bpow radix2 (emax - 1))
    by (apply bpow_lt; lia).
  lra. }
assert (U1 := error_le_ulp radix2 fexp Zceil b).
assert (U2 := ulp_FLT_le radix2 (3 - emax - prec) prec b Bm).
assert (U3 : bpow radix2 (1 - prec) <= 4 * bpow radix2 (- prec) ^ 2).
{ replace (4 * bpow radix2 (- prec) ^ 2) with (bpow radix2 (2 + - prec + - prec)).
  - apply bpow_le. lia.
  - rewrite 2!bpow_plus. change (bpow radix2 2) with 4. ring. }
assert (U4 : Rabs b * bpow radix2 (1 - prec) <= 4 * bpow radix2 (- prec) ^ 2 * Rabs b).
{ rewrite (Rmult_comm (4 * _) (Rabs b)). apply Rmult_le_compat_l; [apply Rabs_pos|exact U3]. }
assert (U5 : ru b - b <= Rabs (ru b - b)) by apply Rle_abs.
lra.
Qed.

(* One bound of the listing, rounded upward: (s, t) with s = RU(h + l) and t = RU(RU(h - s) + l),
   t made +0 when s is not below Omega in magnitude. *)
Definition u2_ru_lane (a0 a1 : float) : float * float :=
  let s := add_ru a0 a1 in
  let ar := sub_ru a0 s in
  let t := add_ru ar a1 in
  let ma := fabs s in
  let mk := flt ma cmax in
  let mb := negb mk in
  (s, if mb then pzero else t).

Lemma u2_from_interval_eq :
  forall xl0 xl1 xu0 xu1 : float,
  Upward2Model.upward_from_interval_2 prec emax nan_plus nan_minus nan_opp nan_abs nan_const
    xl0 xl1 xu0 xu1 =
  let '(su, tu) := u2_ru_lane xu0 xu1 in
  let '(sn, tn) := u2_ru_lane (neg xl0) (neg xl1) in
  let em := feq xl0 pinf in
  (if em then cnan else su, if em then cnan else tu, if em then cnan else sn,
   if em then cnan else tn).
Proof. reflexivity. Qed.

(* The input of one lane: a finite normalized pair, or +infinity followed by a zero. *)
Definition u2_fi_input (a0 a1 : float) : Prop :=
  (finite a0 /\ finite a1 /\ normalized_2 emin prec (val a0) (val a1)) \/
  (a0 = infinity prec emax false /\ zero a1).

Lemma u2_fi_inputs :
  forall xl0 xl1 xu0 xu1 : float, interval_nonempty_2 xl0 xl1 xu0 xu1 ->
  u2_fi_input xu0 xu1 /\ u2_fi_input (neg xl0) (neg xl1) /\ feq xl0 pinf = false.
Proof.
intros xl0 xl1 xu0 xu1 [Cl [Cu [X1 [X2 X3]]]].
split; [|split].
- destruct (canonical_cases prec emax xu0 xu1 Cu)
    as [[F0 [F1 [Nn _]]]|[[s [s' [E0 [E1 [_ [_ V]]]]]]|[_ [_ [_ [_ V]]]]]].
  + left. split; [exact F0|split; [exact F1|exact Nn]].
  + rewrite V in X3. destruct s; [discriminate X3|].
    right. split; [exact E0|exists s'; exact E1].
  + rewrite V in X3. discriminate X3.
- destruct (canonical_cases prec emax xl0 xl1 Cl)
    as [[F0 [F1 [Nn _]]]|[[s [s' [E0 [E1 [_ [_ V]]]]]]|[_ [_ [_ [_ V]]]]]].
  + left. unfold finite, val.
    rewrite 2!(u2_neg_finite prec emax nan_opp), 2!(u2_neg_val prec emax nan_opp).
    split; [exact F0|split; [exact F1|]]. exact (normalized_2_opp _ _ _ _ Nn).
  + rewrite V in X2. destruct s; [|discriminate X2].
    right. split; [rewrite E0; reflexivity|exists (negb s'); rewrite E1; reflexivity].
  + rewrite V in X2. discriminate X2.
- rewrite (eq_xval prec emax). change (xv pinf) with (XInf false).
  destruct (canonical_cases prec emax xl0 xl1 Cl)
    as [[_ [_ [_ [V _]]]]|[[s [s' [_ [_ [V [_ V2]]]]]]|[_ [_ [_ [_ V]]]]]].
  + rewrite V. reflexivity.
  + rewrite V2 in X2. rewrite V. destruct s; [reflexivity|discriminate X2].
  + rewrite V in X2. discriminate X2.
Qed.

(* One bound converted: (s, t) is a bound of the state, at or above the input; finite only for
   a finite input not above Omega; within 4 u^2 |v| of a value v below the threshold; and
   (RU(v), RU(v - RU(v))) when RU(v) is below Omega in magnitude. *)
Lemma u2_ru_lane_correct :
  forall a0 a1 s t : float, u2_fi_input a0 a1 -> u2_ru_lane a0 a1 = (s, t) ->
  upward_bound_2 s t /\ xle (xv2 a0 a1) (xv2 s t) = true /\
  (finite s -> finite a0 /\ val a0 + val a1 <= Om) /\
  (finite a0 -> Rabs (val a0 + val a1) <= bpow radix2 (emax - 1) ->
   finite s /\
   val s + val t - (val a0 + val a1) <= 4 * bpow radix2 (- prec) ^ 2 * Rabs (val a0 + val a1)) /\
  (finite a0 -> Rabs (ru (val a0 + val a1)) < Om ->
   finite s /\ finite t /\ val s = ru (val a0 + val a1) /\
   val t = ru (val a0 + val a1 - ru (val a0 + val a1))).
Proof.
intros a0 a1 s t I E. unfold u2_ru_lane in E. cbv zeta in E.
injection E as Es Et. rewrite Es in Et.
assert (Z := upward2_pzero_zero prec emax).
destruct I as [[F0 [F1 N]]|[E0 [sz Ez]]].
2: { (* (+inf, a zero): (+inf, +0) *)
  subst a0 a1.
  assert (Ei : add_ru (infinity prec emax false) (B754_zero prec emax sz) = pinf)
    by (destruct sz; reflexivity).
  rewrite Ei in Es. subst s.
  assert (Bg : flt (fabs pinf) cmax = false).
  { apply (big_cases prec emax nan_abs). right. left. exists false. reflexivity. }
  rewrite Bg in Et. cbn [negb] in Et. subst t.
  split; [exact (upward_bound_inf prec emax _ Z)|].
  split; [reflexivity|].
  split; [intros K; discriminate K|].
  split; intros K; discriminate K. }
(* finite limbs, of value v *)
assert (Fm0 := upward2_val_format prec emax a0).
assert (Fm1 := upward2_val_format prec emax a1).
assert (O0 := upward2_val_omega prec emax a0).
assert (FO := upward2_format_omega prec emax).
assert (Op := upward2_omega_pos prec emax).
assert (OL := u2_Om_le).
assert (Tl : Rabs (val a1) <= Rabs (val a0)).
{ apply Rle_trans with (1 := normalized_2_tail_rel _ prec _ _ N).
  assert (U1 : u prec <= 1).
  { unfold u. change 1 with (bpow radix2 0). apply bpow_le.
    generalize prec_gt_0_. unfold Prec_gt_0. lia. }
  assert (A0 := Rabs_pos (val a0)). nra. }
assert (Ea0 : val a0 = round radix2 fexp (Znearest tie_even) (val a0 + val a1))
  by exact (proj2 (proj2 N)).
unfold finite, val in *.
set (b := b2r a0 + b2r a1) in *.
assert (Eb : b = b2r a0 + b2r a1) by reflexivity.
assert (Sg : (0 <= b -> 0 <= b2r a0) /\ (b <= 0 -> b2r a0 <= 0)).
{ split; intros K; rewrite Ea0.
  - apply (round_ge_generic radix2 fexp (Znearest tie_even)); [apply generic_format_0|exact K].
  - apply (round_le_generic radix2 fexp (Znearest tie_even)); [apply generic_format_0|exact K]. }
assert (Hbu : b <= ru b) by exact (proj1 (proj2 (round_UP_pt radix2 fexp b))).
assert (Vs : xv s = xru prec emax (XFin b)).
{ rewrite <- Es. exact (add_ru_finite prec emax nan_plus a0 a1 F0 F1). }
clear Es.
destruct (Rlt_le_dec Om b) as [Hb1|Hb1].
- (* v > Omega: (+inf, +0) *)
  rewrite u2_xru, (Rlt_bool_true _ _ Hb1) in Vs.
  apply (upward_xval_inf prec emax) in Vs. subst s.
  assert (Bg : flt (fabs (infinity prec emax false)) cmax = false).
  { apply (big_cases prec emax nan_abs). right. left. exists false. reflexivity. }
  rewrite Bg in Et. cbn [negb] in Et. subst t.
  split; [exact (upward_bound_inf prec emax _ Z)|].
  split; [rewrite (u2_xval_2_fin prec emax a0 a1 F0); reflexivity|].
  split; [intros K; discriminate K|].
  split; [intros _ K; exfalso; apply Rabs_le_inv in K; lra|].
  intros _ K. exfalso. apply Rabs_lt_inv in K. lra.
- destruct (Rlt_le_dec b (- Om)) as [Hb2|Hb2].
  + (* v < -Omega: (-Omega, +0) *)
    rewrite u2_xru, (Rlt_bool_false _ _ Hb1), (Rlt_bool_true _ _ Hb2) in Vs.
    destruct (upward_xval_real prec emax s _ Vs) as [Fs Vsv].
    unfold finite, val in Fs, Vsv.
    assert (Bg : flt (fabs s) cmax = false).
    { apply (big_cases prec emax nan_abs). right. right. split; [exact Fs|].
      unfold val. rewrite Vsv, Rabs_Ropp, Rabs_pos_eq; lra. }
    rewrite Bg in Et. cbn [negb] in Et. subst t.
    split; [left; exact (upper_pair_zero prec emax s _ Fs Z)|].
    split.
    { rewrite (u2_xval_2_fin prec emax a0 a1 F0), (u2_xval_2_pzero prec emax),
        (upward_xval_finite prec emax s Fs).
      apply upward2_xle_fin. unfold val. lra. }
    split; [intros _; split; [exact F0|exact Hb1]|].
    split; [intros _ K; exfalso; apply Rabs_le_inv in K; lra|].
    intros _ K. exfalso.
    assert (K2 : ru b <= - Om)
      by (apply (round_le_generic radix2 fexp Zceil); [apply generic_format_opp; exact FO|lra]).
    apply Rabs_lt_inv in K. lra.
  + (* -Omega <= v <= Omega: s = RU(v) *)
    rewrite (u2_xru_in b (conj Hb2 Hb1)) in Vs.
    destruct (upward_xval_real prec emax s _ Vs) as [Fs Vsv].
    unfold finite, val in Fs, Vsv.
    assert (Os := upward2_val_omega prec emax s). unfold val in Os.
    destruct (Req_dec (Rabs (b2r s)) Om) as [Hs|Hs].
    * (* |RU(v)| = Omega: (RU(v), +0) *)
      assert (Bg : flt (fabs s) cmax = false).
      { apply (big_cases prec emax nan_abs). right. right. split; [exact Fs|exact Hs]. }
      rewrite Bg in Et. cbn [negb] in Et. subst t.
      split; [left; exact (upper_pair_zero prec emax s _ Fs Z)|].
      split.
      { rewrite (u2_xval_2_fin prec emax a0 a1 F0), (u2_xval_2_pzero prec emax),
          (upward_xval_finite prec emax s Fs).
        apply upward2_xle_fin. unfold val. lra. }
      split; [intros _; split; [exact F0|exact Hb1]|].
      split.
      -- intros _ K. split; [exact Fs|]. change (b2r pzero) with 0. rewrite Rplus_0_r, Vsv.
         apply u2_excess_top; [rewrite <- Vsv; exact Hs|exact K].
      -- intros _ K. exfalso. rewrite <- Vsv in K. lra.
    * (* |RU(v)| < Omega: (RU(v), RU(v - RU(v))) *)
      assert (Hs' : Rabs (b2r s) < Om).
      { destruct (Rle_lt_or_eq_dec _ _ (Rabs_le _ _ Os)) as [K|K]; [exact K|elim Hs; exact K]. }
      assert (Bg : flt (fabs s) cmax = true).
      { apply (lt_abs_cmax prec emax nan_abs). split; [exact Fs|exact Hs']. }
      rewrite Bg in Et. cbn [negb] in Et.
      (* RU(h - s) = h - s: Fast2Sum's first step rounded upward *)
      assert (FD : format (ru b - b2r a0))
        by exact (Upward2RealSum.fast2sum_first_exact (3 - emax - prec) prec Zceil _ _ Fm0 Fm1 Tl).
      assert (FD' : format (b2r a0 - ru b)).
      { replace (b2r a0 - ru b) with (- (ru b - b2r a0)) by ring.
        apply generic_format_opp. exact FD. }
      assert (SD : - Om <= b2r a0 - ru b <= Om).
      { destruct (Rle_or_lt 0 b) as [K|K].
        - assert (K1 := proj1 Sg K).
          assert (K2 : 0 <= ru b)
            by (apply (round_ge_generic radix2 fexp Zceil); [apply generic_format_0|exact K]).
          lra.
        - assert (K1 := proj2 Sg (Rlt_le _ _ K)).
          assert (K2 : ru b <= 0)
            by (apply (round_le_generic radix2 fexp Zceil); [apply generic_format_0|lra]).
          lra. }
      assert (Vd : xv (sub_ru a0 s) = XFin (b2r a0 - ru b)).
      { rewrite (sub_ru_finite prec emax nan_minus a0 s F0 Fs), Vsv, (u2_xru_in _ SD).
        f_equal. exact (round_generic radix2 fexp Zceil _ FD'). }
      destruct (upward_xval_real prec emax _ _ Vd) as [Fd Vdv].
      unfold finite, val in Fd, Vdv.
      assert (ST : - Om <= b - ru b <= Om).
      { split; [|lra]. destruct (Rle_or_lt 0 b) as [K|K]; [lra|].
        assert (K2 : ru b <= 0)
          by (apply (round_le_generic radix2 fexp Zceil); [apply generic_format_0|lra]).
        lra. }
      assert (Vt : xv t = XFin (ru (b - ru b))).
      { rewrite <- Et, (add_ru_finite prec emax nan_plus _ _ Fd F1), Vdv.
        replace (b2r a0 - ru b + b2r a1) with (b - ru b) by lra.
        exact (u2_xru_in _ ST). }
      destruct (upward_xval_real prec emax _ _ Vt) as [Ft Vtv].
      unfold finite, val in Ft, Vtv.
      assert (Hr : b - ru b <= ru (b - ru b))
        by exact (proj1 (proj2 (round_UP_pt radix2 fexp (b - ru b)))).
      assert (Hr0 : ru (b - ru b) <= 0)
        by (apply (round_le_generic radix2 fexp Zceil); [apply generic_format_0|lra]).
      assert (UP : upper_pair s t).
      { split; [exact Fs|split; [exact Ft|split]].
        - change (ru (b2r s + b2r t) = b2r s). rewrite Vsv, Vtv.
          apply Rle_antisym.
          + apply (round_le_generic radix2 fexp Zceil);
              [exact (generic_format_round radix2 fexp Zceil b)|lra].
          + apply (round_le radix2 fexp Zceil). lra.
        - intros K. exfalso. unfold val in K. lra. }
      split; [left; exact UP|].
      split.
      { rewrite (u2_xval_2_fin prec emax a0 a1 F0), (u2_xval_2_fin prec emax s t Fs).
        apply upward2_xle_fin. lra. }
      split; [intros _; split; [exact F0|exact Hb1]|].
      split.
      -- intros _ K. split; [exact Fs|]. rewrite Vsv, Vtv.
         assert (X2 := u2_excess_two_sum (3 - emax - prec) prec b (b2r a0 - ru b) (b2r a1)
                          FD' Fm1 ltac:(lra)).
         assert (Q : 0 <= bpow radix2 (- prec) ^ 2 * Rabs b)
           by (apply Rmult_le_pos; [apply pow_le, bpow_ge_0|apply Rabs_pos]).
         lra.
      -- intros _ _. split; [exact Fs|split; [exact Ft|split; [exact Vsv|exact Vtv]]].
Qed.

End Upward2FromInterval.

Theorem upward_from_interval_2_correct : upward_from_interval_2_spec.
Proof.
intros prec emax Hp He nan_plus nan_minus nan_opp nan_abs nan_const xl0 xl1 xu0 xu1 C.
rewrite (u2_from_interval_eq prec emax nan_plus nan_minus nan_opp nan_abs nan_const).
destruct (u2_ru_lane prec emax nan_plus nan_minus nan_abs xu0 xu1) as [su tu] eqn:Eu.
destruct (u2_ru_lane prec emax nan_plus nan_minus nan_abs
            (IeeeOperations.neg prec emax nan_opp xl0) (IeeeOperations.neg prec emax nan_opp xl1))
  as [sn tn] eqn:En.
cbv beta iota zeta.
destruct C as [E|N].
- (* the empty set: xl0 = +inf, four NaNs *)
  assert (El0 := proj1 E).
  assert (Em : IeeeOperations.eq prec emax xl0 (IeeeOperations.pinf prec emax) = true)
    by (rewrite El0; reflexivity).
  rewrite Em. cbv beta iota.
  assert (Cn := cnan_nan prec emax nan_const).
  assert (EZ : upward_empty_2 (IeeeOperations.cnan prec emax nan_const)
                 (IeeeOperations.cnan prec emax nan_const) (IeeeOperations.cnan prec emax nan_const)
                 (IeeeOperations.cnan prec emax nan_const))
    by (split; [exact Cn|split; [exact Cn|split; left; exact Cn]]).
  refine (conj (or_introl EZ) (conj _ (conj _ (conj _ _)))).
  + split; intros _; [exact E|exact EZ].
  + intros x [K _]. rewrite El0 in K. cbn in K. discriminate K.
  + intros [Fl _]. rewrite El0 in Fl. discriminate Fl.
  + intros [Fu _]. exfalso. exact (upward2_nan_not_finite prec emax _ Cn Fu).
- (* a nonempty interval: each bound converted *)
  destruct (u2_fi_inputs prec emax nan_opp xl0 xl1 xu0 xu1 N) as [Iu [In Em]].
  rewrite Em. cbv beta iota.
  destruct (u2_ru_lane_correct prec emax nan_plus nan_minus nan_abs _ _ _ _ Iu Eu)
    as [Bu [Lu [Ru4 [Ru3 _]]]].
  destruct (u2_ru_lane_correct prec emax nan_plus nan_minus nan_abs _ _ _ _ In En)
    as [Bn [Ln [Rn4 [Rn3 _]]]].
  rewrite (xval_2_neg prec emax nan_opp) in Ln.
  assert (Ln' : xle (xopp (xval_2 sn tn)) (xval_2 xl0 xl1) = true).
  { rewrite <- (xopp_involutive (xval_2 xl0 xl1)), upward_xle_opp. exact Ln. }
  assert (N' := N). destruct N' as [Cl [Cu [X1 [X2 X3]]]].
  assert (NZ : upward_nonempty_2 su tu sn tn).
  { split; [exact Bu|split; [exact Bn|]].
    split; [exact (xle_trans _ _ _ Ln' (xle_trans _ _ _ X1 Lu))|split].
    - destruct (upward_bound_gt_ninf prec emax sn tn Bn) as [_ G].
      change (XInf false) with (xopp (XInf true)). rewrite upward_xlt_opp. exact G.
    - exact (proj2 (upward_bound_gt_ninf prec emax su tu Bu)). }
  refine (conj (or_intror NZ) (conj _ (conj _ (conj _ _)))).
  + split; intros K.
    * elim (upward_empty_not_nonempty_2 prec emax _ _ _ _ K NZ).
    * elim (nonempty_not_empty_2 prec emax _ _ _ _ N K).
  + intros x [K1 K2]. split; [exact (xle_trans _ _ _ Ln' K1)|exact (xle_trans _ _ _ K2 Lu)].
  + intros [Fl Fu] lo hi L H Blo Bhi.
    destruct (upward2_xbounds_of (range_1 (fun x : R => x) (in_interval_2 xl0 xl1 xu0 xu1)) _ _
                (conj X1 (conj X2 X3)) (upward2_range_id (in_interval_2 xl0 xl1 xu0 xu1))
                _ _ L H) as [El Eh].
    rewrite (u2_xval_2_fin prec emax xl0 xl1 Fl) in El. injection El as El.
    rewrite (u2_xval_2_fin prec emax xu0 xu1 Fu) in Eh. injection Eh as Eh.
    destruct (Ru3 Fu ltac:(unfold val; rewrite Eh; exact Bhi)) as [Fsu Xu].
    assert (Fnl : finite (IeeeOperations.neg prec emax nan_opp xl0))
      by (unfold finite; rewrite (u2_neg_finite prec emax nan_opp); exact Fl).
    assert (Bn' : Rabs (val (IeeeOperations.neg prec emax nan_opp xl0)
                        + val (IeeeOperations.neg prec emax nan_opp xl1))
                  <= bpow radix2 (emax - 1)).
    { unfold val. rewrite 2!(u2_neg_val prec emax nan_opp).
      replace (- B2R prec emax xl0 + - B2R prec emax xl1) with (- lo) by lra.
      rewrite Rabs_Ropp. exact Blo. }
    destruct (Rn3 Fnl Bn') as [Fsn Xn].
    unfold val in Xu, Xn. rewrite 2!(u2_neg_val prec emax nan_opp) in Xn.
    replace (- B2R prec emax xl0 + - B2R prec emax xl1) with (- lo) in Xn by lra.
    rewrite Rabs_Ropp in Xn. rewrite Eh in Xu.
    split; [split; [exact Fsu|exact Fsn]|].
    unfold val. split; lra.
  + intros [Fsu Fsn] z K. apply (proj1 (upward2_range_id _ _)) in K.
    destruct (Ru4 Fsu) as [Fu Hu]. destruct (Rn4 Fsn) as [Fnl Hn].
    assert (Fl : finite xl0).
    { unfold finite in *. rewrite (u2_neg_finite prec emax nan_opp) in Fnl. exact Fnl. }
    unfold val in Hu, Hn. rewrite 2!(u2_neg_val prec emax nan_opp) in Hn.
    destruct K as [K1 K2].
    rewrite (u2_xval_2_fin prec emax xl0 xl1 Fl) in K1.
    rewrite (u2_xval_2_fin prec emax xu0 xu1 Fu) in K2.
    apply upward2_xle_fin in K1. apply upward2_xle_fin in K2.
    apply Rabs_le. split; lra.
Qed.

(* (h, l) is (RU(v), RU(v - RU(v))): an upper pair, and the least of value at least v. *)
Definition upward_least_pair (prec emax : Z) (v : R) (h l : binary_float prec emax) : Prop :=
  upper_pair h l /\ val h = RU (3 - emax - prec) prec v /\
  val l = RU (3 - emax - prec) prec (v - RU (3 - emax - prec) prec v) /\
  (forall h' l' : binary_float prec emax, upper_pair h' l' -> v <= val h' + val l' ->
   val h + val l <= val h' + val l').

(* What the listing computes for each bound v of the default type (the upper bound, and the
   lower bound negated), when RU(v) is below Omega in magnitude: the least upper pair at or
   above v. *)
Theorem upward_from_interval_2_pairs :
  forall (prec emax : Z) (prec_gt_0_ : Prec_gt_0 prec)
         (prec_lt_emax_ : BinarySingleNaN.Prec_lt_emax prec emax)
         (nan_plus nan_minus : nan2 prec emax) (nan_opp nan_abs : nan1 prec emax)
         (nan_const : {x : binary_float prec emax | is_nan prec emax x = true}),
  forall xl0 xl1 xu0 xu1 : binary_float prec emax,
  interval_nonempty_2 xl0 xl1 xu0 xu1 ->
  let '(zuh, zul, znh, znl) :=
    Upward2Model.upward_from_interval_2 prec emax nan_plus nan_minus nan_opp nan_abs nan_const
      xl0 xl1 xu0 xu1 in
  (forall hi : R, xval_2 xu0 xu1 = XFin hi ->
   Rabs (RU (3 - emax - prec) prec hi) < omega prec emax ->
   upward_least_pair prec emax hi zuh zul) /\
  (forall lo : R, xval_2 xl0 xl1 = XFin lo ->
   Rabs (RU (3 - emax - prec) prec (- lo)) < omega prec emax ->
   upward_least_pair prec emax (- lo) znh znl).
Proof.
intros prec emax Hp He nan_plus nan_minus nan_opp nan_abs nan_const xl0 xl1 xu0 xu1 N.
rewrite (u2_from_interval_eq prec emax nan_plus nan_minus nan_opp nan_abs nan_const).
destruct (u2_ru_lane prec emax nan_plus nan_minus nan_abs xu0 xu1) as [su tu] eqn:Eu.
destruct (u2_ru_lane prec emax nan_plus nan_minus nan_abs
            (IeeeOperations.neg prec emax nan_opp xl0) (IeeeOperations.neg prec emax nan_opp xl1))
  as [sn tn] eqn:En.
cbv beta iota zeta.
destruct (u2_fi_inputs prec emax nan_opp xl0 xl1 xu0 xu1 N) as [Iu [In Em]].
rewrite Em. cbv beta iota.
destruct (u2_ru_lane_correct prec emax nan_plus nan_minus nan_abs _ _ _ _ Iu Eu)
  as [Bu [_ [_ [_ Ru5]]]].
destruct (u2_ru_lane_correct prec emax nan_plus nan_minus nan_abs _ _ _ _ In En)
  as [Bn [_ [_ [_ Rn5]]]].
split.
- intros hi Eh K.
  destruct (u2_xval_2_real prec emax _ _ _ Eh) as [Fu Ehv].
  destruct (Ru5 Fu ltac:(unfold val; rewrite Ehv; exact K)) as [Fs [Ft [Vs Vt]]].
  assert (UP : upper_pair su tu).
  { destruct Bu as [UP|[Ei _]]; [exact UP|]. rewrite Ei in Fs. discriminate Fs. }
  unfold val in Vs, Vt. rewrite Ehv in Vs, Vt.
  split; [exact UP|split; [exact Vs|split; [exact Vt|]]].
  intros h' l' UP' Hv. unfold val. rewrite Vs, Vt.
  exact (u2_least (3 - emax - prec) prec hi _ _ (upward2_val_format prec emax h')
           (upward2_val_format prec emax l') (upper_pair_ru prec emax h' l' UP') Hv).
- intros lo El K.
  destruct (u2_xval_2_real prec emax _ _ _ El) as [Fl Elv].
  assert (Fnl : finite (IeeeOperations.neg prec emax nan_opp xl0))
    by (unfold finite; rewrite (u2_neg_finite prec emax nan_opp); exact Fl).
  assert (K' : Rabs (round radix2 (FLT_exp (3 - emax - prec) prec) Zceil
                       (val (IeeeOperations.neg prec emax nan_opp xl0)
                        + val (IeeeOperations.neg prec emax nan_opp xl1)))
               < omega prec emax).
  { unfold val. rewrite 2!(u2_neg_val prec emax nan_opp).
    replace (- B2R prec emax xl0 + - B2R prec emax xl1) with (- lo) by lra. exact K. }
  destruct (Rn5 Fnl K') as [Fs [Ft [Vs Vt]]].
  assert (UP : upper_pair sn tn).
  { destruct Bn as [UP|[Ei _]]; [exact UP|]. rewrite Ei in Fs. discriminate Fs. }
  unfold val in Vs, Vt. rewrite 2!(u2_neg_val prec emax nan_opp) in Vs, Vt.
  replace (- B2R prec emax xl0 + - B2R prec emax xl1) with (- lo) in Vs, Vt by lra.
  split; [exact UP|split; [exact Vs|split; [exact Vt|]]].
  intros h' l' UP' Hv. unfold val. rewrite Vs, Vt.
  exact (u2_least (3 - emax - prec) prec (- lo) _ _ (upward2_val_format prec emax h')
           (upward2_val_format prec emax l') (upper_pair_ru prec emax h' l' UP') Hv).
Qed.
