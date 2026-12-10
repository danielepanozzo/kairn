(* The exact kernels of the four-limb round-up interval in the IEEE model, on all values
   (docs/developer/design/upward-k.md, "The other kernels" and "Stage 1"): the theorems K_correct
   establish the generated statements K_spec of proofs/gen/Upward4Statements.v about the
   generated models of proofs/gen/Upward4Model.v for upward_neg_4, upward_to_upward1_4,
   upward_to_upward2_4, upward_bounds_4, upward_from_upward1_4, upward_from_upward2_4 and
   upward_make_4. No operation of these listings rounds (they move limbs, negate, compare and
   select), so the results are the same in every rounding mode; for every precision and every
   emax. The proofs follow the two-limb ones (IeeeUpward2Exact.v, IeeeUpward2Sum.v for the
   negation) with the facts over lists of IeeeUpwardKFacts.v:

   - the negation exchanges the two bounds (k_neg_facts, for lists of any length);
   - a head with zeros after it is a bound whose value is the head's (k_bound_pad, k_xval_pad),
     and a pair of two limbs with zeros after it is a bound whose value is the pair's
     (k_bound_pad2, k_xval_pad2): the conversions from one and two limbs, the constructor;
   - the first two limbs of a bound are a bound of two limbs at least its value (the later limbs
     sum to at most 0, UpwardKRealInvariant.tail_nonpos), and the least one (k_trunc2_least: a
     pair of two limbs below the first two would be below them in the order of the limbs, so its
     head would be below RU(v), or its second limb below RU(v - head), against
     UpwardKRealInvariant.head_round): the conversion to two limbs (k_bound_trunc2). *)
From Stdlib Require Import Reals ZArith Bool List Lia Lra.
From Flocq Require Import Core Binary.
From Kairn Require Import IeeeVocabulary IeeeExt IeeeDirected IeeeIntervalVocabulary IeeeInterval1.
From Kairn Require Import IeeeIntervalPredicates.
From Kairn Require Import IeeeUpwardVocabulary IeeeUpwardVocabulary2 IeeeUpwardVocabularyK.
From Kairn Require Import IeeeUpwardOps IeeeUpwardExact IeeeUpward2Facts IeeeUpwardKFacts.
From Kairn Require Import UpwardKReal UpwardKRealInvariant.
From Kairn Require IeeeOperations IeeeUpwardOperations Upward2RealSum Ulet.
From Kairn.Gen Require Import Upward4Statements.
From Kairn.Gen Require Upward4Model.
Import ListNotations.
Open Scope R_scope.

Section K4Exact.
Variable prec emax : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.
Context {prec_lt_emax_ : BinarySingleNaN.Prec_lt_emax prec emax}.

Notation float := (binary_float prec emax).
Notation xv := (@xval prec emax).
Notation xv2 := (@xval_2 prec emax).
Notation pzero := (IeeeOperations.pzero prec emax).
Notation pinf := (infinity prec emax false).
Notation Om := (omega prec emax).
Notation canonical := (UpwardKReal.canonical_k (3 - emax - prec) prec).

(** * The negation: the bounds exchanged *)

Lemma k_neg_facts :
  forall (u n : float) us ns,
  upward_k (u :: us) (n :: ns) ->
  let X := in_upward_k (u :: us) (n :: ns) in
  upward_k (n :: ns) (u :: us) /\
  (upward_empty_k (n :: ns) (u :: us) <-> upward_empty_k (u :: us) (n :: ns)) /\
  (forall x : R, X x -> in_upward_k (n :: ns) (u :: us) (- x)) /\
  (upward_nonempty_k (u :: us) (n :: ns) ->
   forall lo hi : xreal,
   range_lower (range_1 Ropp X) lo -> range_upper (range_1 Ropp X) hi ->
   xopp (xval_k (u :: us)) = lo /\ xval_k (n :: ns) = hi) /\
  (upward_bounded_k (u :: us) (n :: ns) ->
   (upward_bounded_k (n :: ns) (u :: us) <-> forall z : R, range_1 Ropp X z -> Rabs z <= Om)).
Proof.
intros u n us ns CX X.
assert (EE : upward_empty_k (n :: ns) (u :: us) <-> upward_empty_k (u :: us) (n :: ns))
  by (unfold upward_empty_k; tauto).
assert (NN : upward_nonempty_k (u :: us) (n :: ns) -> upward_nonempty_k (n :: ns) (u :: us)).
{ intros [Bu [Bn K]]. split; [exact Bn|split; [exact Bu|]].
  generalize (xnonempty_opp _ _ K). rewrite xopp_involutive. intros M. exact M. }
assert (I3 : forall x : R, X x -> in_upward_k (n :: ns) (u :: us) (- x)).
{ intros x K. generalize (xmember_opp _ _ x K). rewrite xopp_involutive. intros M. exact M. }
split; [|split; [exact EE|split; [exact I3|split]]].
- destruct CX as [E|N]; [left; now apply EE|right; now apply NN].
- intros NX lo hi L U.
  destruct (upwardk_range_neg prec emax u n us ns NX) as [L' U'].
  assert (Ex : exists z : R, range_1 Ropp X z).
  { destruct (upward_nonempty_k_member prec emax _ _ _ _ NX) as [x Hx].
    exists (- x), x. split; [exact Hx|reflexivity]. }
  split.
  + exact (range_lower_unique _ _ _ Ex L' L).
  + exact (range_upper_unique _ _ _ Ex U' U).
- intros BX. split.
  + intros _ z [x [Hx Ez]]. subst z. rewrite Rabs_Ropp.
    exact (upward_k_bounded_members prec emax _ _ _ _ CX BX x Hx).
  + intros _. destruct BX as [Fu Fn]. split; assumption.
Qed.

(** * Heads and pairs padded with zeros *)

Lemma k_zero_pzero : zero pzero.
Proof. exact (upward2_pzero_zero prec emax). Qed.

Lemma k_finite_val_zero : forall a : float, finite a -> val a = 0 -> zero a.
Proof.
intros a F E. apply (xval_zero_iff prec emax). rewrite (upward_xval_finite prec emax a F), E.
reflexivity.
Qed.

Lemma k_xval_pad : forall (a : float) t, Forall (fun b => zero b) t -> xval_k (a :: t) = xv a.
Proof.
intros a t Z. destruct (upward_xval_cases prec emax a) as [[N E]|[[s [E1 E2]]|[F E]]].
- rewrite (xval_k_nan prec emax a t N), E. reflexivity.
- subst a. rewrite E2. reflexivity.
- rewrite (xval_k_fin prec emax a t F), E, val_k_cons, (val_k_zeros prec emax t Z). f_equal. ring.
Qed.

(* A head that is not a NaN and not -infinity, with zeros after it, is a bound. *)
Lemma k_bound_pad :
  forall (a : float) t, xlt (XInf true) (xv a) = true -> Forall (fun b => zero b) t ->
  upward_bound_k (a :: t).
Proof.
intros a t K Z. destruct (upward_xval_cases prec emax a) as [[_ E]|[[s [E1 E2]]|[F _]]].
- rewrite E in K. discriminate K.
- subst a. destruct s; [rewrite E2 in K; discriminate K|].
  exact (upward_bound_k_inf prec emax t Z).
- left. exact (upper_exp_zeros prec emax a t F Z).
Qed.

Lemma k_xval_pad2 :
  forall (h l : float) t, Forall (fun b => zero b) t -> xval_k (h :: l :: t) = xv2 h l.
Proof.
intros h l t Z. unfold xval_k, xval_2.
destruct (is_finite prec emax h); [|reflexivity].
rewrite val_k_cons, val_k_cons, (val_k_zeros prec emax t Z). f_equal. ring.
Qed.

(* A bound of two limbs with zeros after it is a bound. *)
Lemma k_bound_pad2 :
  forall (h l : float) t, upward_bound_2 h l -> Forall (fun b => zero b) t ->
  upward_bound_k (h :: l :: t).
Proof.
intros h l t [[Fh [Fl [E O]]]|[E Zl]] Z.
- left. split; [|split].
  + constructor; [exact Fh|constructor; [exact Fl|]].
    eapply Forall_impl; [|exact Z]. exact (upwardk_zero_finite prec emax).
  + split; [exact (conj Fh (conj Fl (conj E O)))|].
    destruct (upper_exp_zeros prec emax l t Fl Z) as [_ [P _]]. exact P.
  + intros K. constructor; [exact (k_finite_val_zero l Fl (O K))|exact Z].
- subst h. right. split; [reflexivity|constructor; assumption].
Qed.

(** * The first two limbs of a bound *)

(* In the real model: the first two limbs of a canonical list are at most the value of every
   canonical pair at least its value. *)
Lemma k_trunc2_least :
  forall (h l : R) t (h' l' : R), canonical (h :: l :: t) -> canonical [h'; l'] ->
  lsum (h :: l :: t) <= h' + l' -> h + l <= h' + l'.
Proof.
intros h l t h' l' C C' V.
destruct (Rle_or_lt (h + l) (h' + l')) as [K|K]; [exact K|exfalso].
assert (C2 : canonical [h; l]) by exact (canonical_firstn (3 - emax - prec) prec 2 _ C).
assert (L : lexlt [h'; l'] [h; l]).
{ apply (proj2 (lexlt_iff (3 - emax - prec) prec [h'; l'] [h; l] C' C2 eq_refl)).
  cbn [lsum]. lra. }
destruct (head_round (3 - emax - prec) prec h (l :: t) C) as [Eh _].
destruct (head_round (3 - emax - prec) prec h' [l'] C') as [Eh' _].
assert (H1 : h <= h').
{ rewrite Eh, Eh'. apply (Upward2RealSum.RU_le (3 - emax - prec) prec). cbn [lsum] in V |- *. lra. }
cbn [lexlt] in L. destruct L as [L|[E [L|[_ L]]]]; [lra| |exact L].
subst h'.
destruct (head_round (3 - emax - prec) prec l t (canonical_tail (3 - emax - prec) prec h _ C))
  as [El _].
destruct C' as [F' _]. inversion F' as [|? ? _ F1]; subst. inversion F1 as [|? ? Fl' _]; subst.
assert (H2 : l <= l').
{ rewrite El. apply (Upward2RealSum.RU_least (3 - emax - prec) prec); [exact Fl'|].
  cbn [lsum] in V |- *. lra. }
lra.
Qed.

Lemma k_xval2_fin : forall h l : float, finite h -> xv2 h l = XFin (val h + val l).
Proof. intros h l F. unfold finite in F. unfold xval_2. rewrite F. reflexivity. Qed.

Lemma k_upper_pair_canonical : forall h l : float, upper_pair h l -> canonical [val h; val l].
Proof.
intros h l P. assert (P' := P). destruct P' as [Fh [Fl _]].
apply (upper_pairs_canonical prec emax [h; l]).
- constructor; [exact Fh|constructor; [exact Fl|constructor]].
- split; [exact P|exact I].
Qed.

Lemma k_bound_upper_pair :
  forall (h l : float) t, upper_exp (h :: l :: t) -> upper_pair h l.
Proof.
intros h l t [F [[P _] _]]. exact P.
Qed.

(* The first two limbs of a bound are a bound of two limbs at least its value, and the least. *)
Lemma k_bound_trunc2 :
  forall (h l : float) t, upward_bound_k (h :: l :: t) -> ru_bound_2 (xval_k (h :: l :: t)) h l.
Proof.
intros h l t B. unfold ru_bound_2. destruct B as [U|[E Z]].
- assert (P := k_bound_upper_pair h l t U).
  assert (C := upper_exp_canonical prec emax _ U). cbn [map] in C.
  destruct P as [Fh [Fl R]].
  assert (P := conj Fh (conj Fl R) : upper_pair h l).
  rewrite (xval_k_fin prec emax h (l :: t) Fh), (k_xval2_fin h l Fh).
  assert (T : val_k (h :: l :: t) <= val h + val l).
  { rewrite (val_k_lsum prec emax). cbn [map].
    generalize (tail_nonpos (3 - emax - prec) prec _ 2 C ltac:(lia)). cbn [skipn lsum].
    lra. }
  split; [left; exact P|split].
  + apply upward2_xle_fin. exact T.
  + intros h' l' [P'|[E' Z']] K.
    * destruct P' as [Fh' [Fl' R']].
      rewrite (k_xval2_fin h' l' Fh') in K |- *.
      apply upward2_xle_fin in K. apply upward2_xle_fin.
      apply (k_trunc2_least (val h) (val l) (map val t) (val h') (val l') C).
      -- exact (k_upper_pair_canonical h' l' (conj Fh' (conj Fl' R'))).
      -- rewrite (val_k_lsum prec emax (h :: l :: t)) in K. exact K.
    * subst h'. reflexivity.
- subst h. inversion Z as [|? ? Zl _]; subst.
  split; [right; split; [reflexivity|exact Zl]|split; [reflexivity|]].
  intros h' l' B' K. change (xval_k (pinf :: l :: t)) with (XInf false) in K.
  change (xv2 pinf l) with (XInf false).
  destruct B' as [[Fh' _]|[E' _]].
  + rewrite (k_xval2_fin h' l' Fh') in K. discriminate K.
  + subst h'. reflexivity.
Qed.

Lemma k_bound_2_of :
  forall (h l : float) t, upward_bound_k (h :: l :: t) -> upward_bound_2 h l.
Proof. intros h l t B. exact (proj1 (k_bound_trunc2 h l t B)). Qed.

Lemma k_le_trunc2 :
  forall (h l : float) t, upward_bound_k (h :: l :: t) ->
  xle (xval_k (h :: l :: t)) (xv2 h l) = true.
Proof. intros h l t B. exact (proj1 (proj2 (k_bound_trunc2 h l t B))). Qed.

End K4Exact.

(** * The kernels *)

Theorem upward_neg_4_correct : upward_neg_4_spec.
Proof.
intros prec emax Hp He xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 CX.
unfold Upward4Model.upward_neg_4, Ulet.ulet. cbv beta iota zeta.
exact (k_neg_facts prec emax xu0 xn0 [xu1; xu2; xu3] [xn1; xn2; xn3] CX).
Qed.

Theorem upward_to_upward1_4_correct : upward_to_upward1_4_spec.
Proof.
intros prec emax Hp He xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 C.
unfold Upward4Model.upward_to_upward1_4, Ulet.ulet. cbv beta iota zeta.
destruct C as [E|N].
- (* the empty set: two NaN heads *)
  assert (E1 : upward_empty_1 xu0 xn0) by exact (upward_empty_k_heads prec emax _ _ _ _ E).
  refine (conj (or_introl E1) (conj _ (conj _ (conj _ _)))).
  + split; intros _; [exact E|exact E1].
  + intros x K. elim (upward_empty_k_no_member prec emax _ _ _ _ x E K).
  + intros K. elim (upward_empty_not_nonempty_k prec emax _ _ _ _ E K).
  + intros [Fu _]. elim (upwardk_nan_not_finite prec emax xu0 (proj1 E) Fu).
- (* a nonempty state: the heads, the bounds rounded outward *)
  destruct (upward_k_heads prec emax _ _ _ _ N) as [Hn [Hu [Ln [Lu NE]]]].
  refine (conj (or_intror NE) (conj _ (conj _ (conj _ _)))).
  + split; intros K.
    * elim (upward_nonempty_not_empty prec emax _ _ NE K).
    * elim (upward_empty_not_nonempty_k prec emax _ _ _ _ K N).
  + intros x [K1 K2]. split; [exact (xle_trans _ _ _ Ln K1)|exact (xle_trans _ _ _ K2 Lu)].
  + intros _ lo hi L H.
    destruct (upward_k_bounds_of prec emax _ _ _ _ _ N (upward2_range_id _) lo hi L H) as [El Eh].
    rewrite <- El, <- Eh. split; [exact Hn|exact Hu].
  + intros [Fu Fn]. split.
    * intros _ z K. apply (proj1 (upward2_range_id _ _)) in K.
      exact (upward_k_bounded_members prec emax _ _ _ _ (or_intror N) (conj Fu Fn) z K).
    * intros _. split; assumption.
Qed.

Theorem upward_to_upward2_4_correct : upward_to_upward2_4_spec.
Proof.
intros prec emax Hp He xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 C.
unfold Upward4Model.upward_to_upward2_4, Ulet.ulet. cbv beta iota zeta.
destruct C as [E|N].
- (* the empty set: NaN heads, the second limbs NaNs or zeros *)
  assert (E2 : upward_empty_2 xu0 xu1 xn0 xn1).
  { destruct E as [Nu [Nn [Fu Fn]]].
    inversion Fu as [|? ? Ku _]; subst. inversion Fn as [|? ? Kn _]; subst.
    split; [exact Nu|split; [exact Nn|split; assumption]]. }
  refine (conj (or_introl E2) (conj _ (conj _ (conj _ _)))).
  + split; intros _; [exact E|exact E2].
  + intros x K. elim (upward_empty_k_no_member prec emax _ _ _ _ x E K).
  + intros K. elim (upward_empty_not_nonempty_k prec emax _ _ _ _ E K).
  + intros [Fu _]. elim (upwardk_nan_not_finite prec emax xu0 (proj1 E) Fu).
- (* a nonempty state: the first two limbs of each bound *)
  assert (N' := N). destruct N' as [Bu [Bn X]].
  assert (Lu := k_le_trunc2 prec emax xu0 xu1 [xu2; xu3] Bu).
  assert (Ln := k_le_trunc2 prec emax xn0 xn1 [xn2; xn3] Bn).
  assert (Ln' : xle (xopp (xval_2 xn0 xn1)) (xopp (xval_k [xn0; xn1; xn2; xn3])) = true)
    by (rewrite upward_xle_opp; exact Ln).
  assert (I3 : forall x : R, in_upward_k [xu0; xu1; xu2; xu3] [xn0; xn1; xn2; xn3] x ->
                             in_upward_2 xu0 xu1 xn0 xn1 x).
  { intros x [K1 K2]. split; [exact (xle_trans _ _ _ Ln' K1)|exact (xle_trans _ _ _ K2 Lu)]. }
  assert (NE : upward_nonempty_2 xu0 xu1 xn0 xn1).
  { split; [exact (k_bound_2_of prec emax _ _ _ Bu)|split; [exact (k_bound_2_of prec emax _ _ _ Bn)|]].
    destruct (upward_nonempty_k_member prec emax _ _ _ _ N) as [x Hx].
    exact (xmember_nonempty _ _ x (I3 x Hx)). }
  refine (conj (or_intror NE) (conj _ (conj I3 (conj _ _)))).
  + split; intros K.
    * elim (upward_empty_not_nonempty_2 prec emax _ _ _ _ K NE).
    * elim (upward_empty_not_nonempty_k prec emax _ _ _ _ K N).
  + intros _ lo hi L H.
    destruct (upward_k_bounds_of prec emax _ _ _ _ _ N (upward2_range_id _) lo hi L H) as [El Eh].
    rewrite <- El, <- Eh, xopp_involutive.
    split; [exact (k_bound_trunc2 prec emax _ _ _ Bu)|exact (k_bound_trunc2 prec emax _ _ _ Bn)].
  + intros [Fu Fn]. split.
    * intros _ z K. apply (proj1 (upward2_range_id _ _)) in K.
      exact (upward_k_bounded_members prec emax _ _ _ _ (or_intror N) (conj Fu Fn) z K).
    * intros _. split; assumption.
Qed.

Theorem upward_bounds_4_correct : upward_bounds_4_spec.
Proof.
intros prec emax Hp He nan_opp xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 C.
unfold Upward4Model.upward_bounds_4, Ulet.ulet. cbv beta iota zeta.
rewrite (neg_pinf prec emax nan_opp).
destruct C as [E|N].
- (* the empty set: (+inf, -inf) *)
  rewrite (unord_nan_l prec emax xu0 xu0 (proj1 E)). cbv beta iota.
  assert (EI : interval_empty_1 (IeeeOperations.pinf prec emax) (B754_infinity prec emax true))
    by (split; reflexivity).
  refine (conj (or_introl EI) (conj _ (conj _ (conj _ _)))).
  + split; intros _; [exact E|exact EI].
  + intros x K. elim (upward_empty_k_no_member prec emax _ _ _ _ x E K).
  + intros K. elim (upward_empty_not_nonempty_k prec emax _ _ _ _ E K).
  + intros [Fu _]. elim (upwardk_nan_not_finite prec emax xu0 (proj1 E) Fu).
- (* a nonempty state: (-n0, u0), the bounds rounded outward *)
  destruct (upward_nonempty_k_heads prec emax _ _ _ _ N) as [Nu _].
  rewrite (unord_not_nan prec emax xu0 xu0 Nu Nu). cbv beta iota.
  destruct (upward_k_heads prec emax _ _ _ _ N) as [Hn [Hu [Ln [Lu NE]]]].
  assert (Vn : xval (IeeeOperations.neg prec emax nan_opp xn0) = xopp (xval xn0))
    by apply (xval_neg prec emax).
  assert (NI : interval_nonempty_1 (IeeeOperations.neg prec emax nan_opp xn0) xu0)
    by (unfold interval_nonempty_1; rewrite Vn; exact NE).
  refine (conj (or_intror NI) (conj _ (conj _ (conj _ _)))).
  + split; intros K.
    * elim (nonempty_not_empty prec emax _ _ NI K).
    * elim (upward_empty_not_nonempty_k prec emax _ _ _ _ K N).
  + intros x [K1 K2]. unfold in_interval_1, xmember. rewrite Vn.
    split; [exact (xle_trans _ _ _ Ln K1)|exact (xle_trans _ _ _ K2 Lu)].
  + intros _ lo hi L H.
    destruct (upward_k_bounds_of prec emax _ _ _ _ _ N (upward2_range_id _) lo hi L H) as [El Eh].
    rewrite Vn, <- El, <- Eh. split; [exact Hn|exact Hu].
  + intros [Fu Fn]. split.
    * intros _ z K. apply (proj1 (upward2_range_id _ _)) in K.
      exact (upward_k_bounded_members prec emax _ _ _ _ (or_intror N) (conj Fu Fn) z K).
    * intros _. split; [|exact Fu]. unfold finite, IeeeOperations.neg.
      rewrite is_finite_Bopp. exact Fn.
Qed.

Theorem upward_from_upward1_4_correct : upward_from_upward1_4_spec.
Proof.
intros prec emax Hp He xu xn C.
unfold Upward4Model.upward_from_upward1_4, Ulet.ulet. cbv beta iota zeta.
destruct C as [E|N].
- (* the empty set: (NaN, NaN, NaN, NaN) on each bound *)
  destruct E as [Nu Nn].
  rewrite (unord_nan_l prec emax xu xu Nu), (unord_nan_l prec emax xn xn Nn). cbv beta iota.
  assert (EZ : upward_empty_k [xu; xu; xu; xu] [xn; xn; xn; xn])
    by (split; [exact Nu|split; [exact Nn|split;
         repeat first [apply Forall_nil|apply Forall_cons; [left; assumption|]]]]).
  refine (conj (or_introl EZ) (conj _ (conj _ _))).
  + split; intros _; [split; assumption|exact EZ].
  + intros z. split; intros K; exfalso.
    * exact (upward_empty_k_no_member prec emax _ _ _ _ z EZ K).
    * exact (upward_empty_no_member prec emax xu xn z (conj Nu Nn) K).
  + intros K. elim (upward_empty_not_nonempty prec emax _ _ (conj Nu Nn) K).
- (* a nonempty state: each head with +0 after it, the same bounds *)
  destruct (upward_nonempty_lanes prec emax xu xn N) as [Nu [Nn _]].
  rewrite (unord_not_nan prec emax xu xu Nu Nu), (unord_not_nan prec emax xn xn Nn Nn).
  cbv beta iota.
  assert (Z := k_zero_pzero prec emax).
  assert (Zs : Forall (fun b => zero b) [IeeeOperations.pzero prec emax;
                 IeeeOperations.pzero prec emax; IeeeOperations.pzero prec emax])
    by (repeat constructor; exact Z).
  rewrite 2!(k_xval_pad prec emax _ _ Zs).
  destruct N as [N1 [N2 N3]].
  assert (Bn : xlt (XInf true) (xval xn) = true).
  { change (XInf true) with (xopp (XInf false)). rewrite <- (xopp_involutive (xval xn)).
    rewrite upward_xlt_opp. exact N2. }
  assert (NZ : upward_nonempty_k
                 [xu; IeeeOperations.pzero prec emax; IeeeOperations.pzero prec emax;
                  IeeeOperations.pzero prec emax]
                 [xn; IeeeOperations.pzero prec emax; IeeeOperations.pzero prec emax;
                  IeeeOperations.pzero prec emax]).
  { split; [exact (k_bound_pad prec emax xu _ N3 Zs)|split; [exact (k_bound_pad prec emax xn _ Bn Zs)|]].
    rewrite 2!(k_xval_pad prec emax _ _ Zs). split; [exact N1|split; [exact N2|exact N3]]. }
  refine (conj (or_intror NZ) (conj _ (conj _ _))).
  + split; intros K.
    * elim (upward_empty_not_nonempty_k prec emax _ _ _ _ K NZ).
    * elim (upward_empty_not_nonempty prec emax _ _ K (conj N1 (conj N2 N3))).
  + intros z. unfold in_upward_k, in_upward_1. rewrite 2!(k_xval_pad prec emax _ _ Zs). tauto.
  + intros _. split; reflexivity.
Qed.

Theorem upward_from_upward2_4_correct : upward_from_upward2_4_spec.
Proof.
intros prec emax Hp He xuh xul xnh xnl C.
unfold Upward4Model.upward_from_upward2_4, Ulet.ulet. cbv beta iota zeta.
assert (Z := k_zero_pzero prec emax).
assert (Zs : Forall (fun b => zero b) [IeeeOperations.pzero prec emax; IeeeOperations.pzero prec emax])
  by (repeat constructor; exact Z).
assert (EE : upward_empty_k
               [xuh; xul; IeeeOperations.pzero prec emax; IeeeOperations.pzero prec emax]
               [xnh; xnl; IeeeOperations.pzero prec emax; IeeeOperations.pzero prec emax] <->
             upward_empty_2 xuh xul xnh xnl).
{ split.
  - intros [Nu [Nn [Fu Fn]]]. inversion Fu; subst. inversion Fn; subst.
    split; [exact Nu|split; [exact Nn|split; assumption]].
  - intros [Nu [Nn [Ku Kn]]].
    split; [exact Nu|split; [exact Nn|split;
      (apply Forall_cons; [assumption|]);
      repeat first [apply Forall_nil|apply Forall_cons; [right; exact Z|]]]]. }
assert (EX : forall z : R,
          in_upward_k [xuh; xul; IeeeOperations.pzero prec emax; IeeeOperations.pzero prec emax]
                      [xnh; xnl; IeeeOperations.pzero prec emax; IeeeOperations.pzero prec emax] z <->
          in_upward_2 xuh xul xnh xnl z).
{ intros z. unfold in_upward_k, in_upward_2. rewrite 2!(k_xval_pad2 prec emax _ _ _ Zs). tauto. }
rewrite 2!(k_xval_pad2 prec emax _ _ _ Zs).
destruct C as [E|N].
- refine (conj (or_introl (proj2 EE E)) (conj _ (conj EX _))).
  + split; intros _; [exact E|exact (proj2 EE E)].
  + intros K. elim (upward_empty_not_nonempty_2 prec emax _ _ _ _ E K).
- assert (NZ : upward_nonempty_k
                 [xuh; xul; IeeeOperations.pzero prec emax; IeeeOperations.pzero prec emax]
                 [xnh; xnl; IeeeOperations.pzero prec emax; IeeeOperations.pzero prec emax]).
  { destruct N as [Bu [Bn X]].
    split; [exact (k_bound_pad2 prec emax _ _ _ Bu Zs)|split; [exact (k_bound_pad2 prec emax _ _ _ Bn Zs)|]].
    rewrite 2!(k_xval_pad2 prec emax _ _ _ Zs). exact X. }
  refine (conj (or_intror NZ) (conj _ (conj EX _))).
  + split; intros K.
    * elim (upward_empty_not_nonempty_k prec emax _ _ _ _ K NZ).
    * elim (upward_empty_not_nonempty_2 prec emax _ _ _ _ K N).
  + intros _. split; reflexivity.
Qed.

Theorem upward_make_4_correct : upward_make_4_spec.
Proof.
intros prec emax Hp He nan_opp nan_const lo hi.
unfold Upward4Model.upward_make_4, Ulet.ulet. cbv beta iota zeta.
rewrite (le_xval prec emax), !(lt_xval prec emax), (eq_xval prec emax), (neg_pinf prec emax nan_opp).
change (xval (IeeeOperations.pinf prec emax)) with (XInf false).
change (xval (B754_infinity prec emax true)) with (XInf true).
change (xval (IeeeOperations.pzero prec emax)) with (XFin 0).
assert (Z := k_zero_pzero prec emax).
assert (Zs : Forall (fun b => zero b) [IeeeOperations.pzero prec emax; IeeeOperations.pzero prec emax;
                                         IeeeOperations.pzero prec emax])
  by (repeat constructor; exact Z).
destruct (andb (andb (xle (xval lo) (xval hi)) (xlt (xval lo) (XInf false)))
               (xlt (XInf true) (xval hi))) eqn:V; cbv beta iota.
- (* the pair describes an interval: (hi, +0, +0, +0) and (-lo, +0, +0, +0), -lo made +0 for a
     zero lo *)
  apply andb_true_iff in V. destruct V as [V V3]. apply andb_true_iff in V.
  destruct V as [V1 V2].
  assert (N : xnonempty (xval lo) (xval hi)) by (split; [exact V1|split; [exact V2|exact V3]]).
  set (mlo := if xeq (xval lo) (XFin 0) then IeeeOperations.pzero prec emax
              else IeeeOperations.neg prec emax nan_opp lo).
  rewrite 2!(k_xval_pad prec emax _ _ Zs).
  assert (Em : xval mlo = xopp (xval lo)).
  { unfold mlo. destruct (xeq (xval lo) (XFin 0)) eqn:K.
    - apply xeq_eq in K. rewrite K. cbn. f_equal. ring.
    - apply (xval_neg prec emax). }
  assert (Em' : xopp (xval mlo) = xval lo) by (rewrite Em; apply xopp_involutive).
  assert (Bm : xlt (XInf true) (xval mlo) = true).
  { rewrite Em. change (XInf true) with (xopp (XInf false)). rewrite upward_xlt_opp. exact V2. }
  split.
  + right. split; [exact (k_bound_pad prec emax hi _ V3 Zs)|split; [exact (k_bound_pad prec emax mlo _ Bm Zs)|]].
    rewrite 2!(k_xval_pad prec emax _ _ Zs), Em'. exact N.
  + split; [intros _; split; [exact Em'|split; [reflexivity|repeat split; exact Z]]|].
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
    assert (CN := cnan_nan prec emax nan_const).
    assert (EZ : upward_empty_k
                   [IeeeOperations.cnan prec emax nan_const; IeeeOperations.cnan prec emax nan_const;
                    IeeeOperations.cnan prec emax nan_const; IeeeOperations.cnan prec emax nan_const]
                   [IeeeOperations.cnan prec emax nan_const; IeeeOperations.cnan prec emax nan_const;
                    IeeeOperations.cnan prec emax nan_const; IeeeOperations.cnan prec emax nan_const]).
    { split; [exact CN|split; [exact CN|split;
        repeat first [apply Forall_nil|apply Forall_cons; [left; exact CN|]]]]. }
    split; [now left|].
    split; [intros K; elim (NN K)|].
    split; [|intros _; exact EZ].
    intros [K|[K|[s [K1 K2]]]]; exfalso.
    * rewrite (proj2 (upward_xval_nan prec emax lo) K), upward_xlt_nan_r in R. discriminate R.
    * rewrite (proj2 (upward_xval_nan prec emax hi) K) in R. discriminate R.
    * rewrite K1, K2 in R. destruct s; discriminate R.
  + (* a NaN bound, or the same infinity twice: the whole line *)
    split.
    * right. split; [exact (upward_bound_k_inf prec emax _ Zs)|split; [exact (upward_bound_k_inf prec emax _ Zs)|]].
      split; [reflexivity|split; reflexivity].
    * split; [intros K; elim (NN K)|].
      split; [intros _; split; [reflexivity|split; [reflexivity|repeat split; exact Z]]|].
      intros K. discriminate K.
Qed.
