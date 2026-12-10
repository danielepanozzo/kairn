(* The predicates of the four-limb round-up interval in the IEEE model, on all values
   (docs/developer/design/upward-k.md, "The kernels" and "Claims"): the theorems K_correct
   establish the generated statements K_spec of proofs/gen/Upward4Statements.v about the
   generated models of proofs/gen/Upward4Model.v for upward_empty_4 (is_empty),
   upward_positive_4 (certainly_positive), upward_negative_4 (certainly_negative) and
   upward_zero_4 (contains_zero). No operation of these listings rounds, so the results are the
   same in every rounding mode; for every precision and every emax.

   Each listing reads the heads only, as at two limbs (IeeeUpward2Predicates.v). The empty set
   is the state whose upper head is a NaN (upward_k_empty_iff), and unord(u0, u0) tests exactly
   that. On a nonempty state a head compares with zero as the value of its bound does
   (upward_bound_k_sign, IeeeUpwardKFacts.v, from the sign of the head of a canonical list in the
   generic real model): u0 < 0 exactly when b < 0, n0 < 0 exactly when -a < 0, that is a > 0,
   and 0 <= h exactly when 0 <= the value of its bound. So u0 < 0 says every member is negative,
   n0 < 0 that every member is positive, and 0 <= n0, 0 <= u0 that a <= 0 <= b; on the empty set
   each comparison with a NaN head is false, as the statements want. *)
From Stdlib Require Import Reals ZArith Bool List Lia Lra.
From Flocq Require Import Core Binary.
From Kairn Require Import IeeeVocabulary IeeeExt IeeeIntervalVocabulary IeeeIntervalPredicates.
From Kairn Require Import IeeeUpwardVocabulary IeeeUpwardVocabulary2 IeeeUpwardVocabularyK.
From Kairn Require Import IeeeUpwardOps IeeeUpwardExact IeeeUpwardKFacts.
From Kairn Require IeeeOperations IeeeUpwardOperations Ulet.
From Kairn.Gen Require Import Upward4Statements.
From Kairn.Gen Require Upward4Model.
Import ListNotations.
Open Scope R_scope.

Theorem upward_empty_4_correct : upward_empty_4_spec.
Proof.
intros prec emax Hp He xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 C.
unfold Upward4Model.upward_empty_4, Ulet.ulet. cbv beta iota zeta.
rewrite (upward_k_empty_iff prec emax _ _ _ _ C).
destruct (is_nan prec emax xu0) eqn:N.
- rewrite (unord_nan_l prec emax xu0 xu0 N). split; intros _; [exact N|reflexivity].
- assert (N' : ~ nan xu0) by (unfold nan; rewrite N; discriminate).
  rewrite (unord_not_nan prec emax xu0 xu0 N' N'). split; intros K; [discriminate K|elim (N' K)].
Qed.

Theorem upward_negative_4_correct : upward_negative_4_spec.
Proof.
intros prec emax Hp He xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 C.
unfold Upward4Model.upward_negative_4, Ulet.ulet. cbv beta iota zeta.
rewrite (lt_xval prec emax). change (xval (IeeeOperations.pzero prec emax)) with (XFin 0).
destruct C as [E|N].
- (* the empty set: a NaN head, and no nonempty state *)
  rewrite (proj2 (upward_xval_nan prec emax xu0) (proj1 E)).
  split; [intros K; discriminate K|intros [K _]].
  elim (upward_empty_not_nonempty_k prec emax _ _ _ _ E K).
- (* u0 < 0 exactly when b < 0, exactly when every member is negative *)
  assert (N' := N). destruct N' as [Bu [_ X]].
  rewrite (proj1 (upward_bound_k_sign prec emax xu0 [xu1; xu2; xu3] Bu)).
  split.
  + intros K. split; [exact N|]. exact (proj2 (xupper_lt _ _ X 0) K).
  + intros [_ K]. exact (proj1 (xupper_lt _ _ X 0) K).
Qed.

Theorem upward_positive_4_correct : upward_positive_4_spec.
Proof.
intros prec emax Hp He xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 C.
unfold Upward4Model.upward_positive_4, Ulet.ulet. cbv beta iota zeta.
rewrite (lt_xval prec emax). change (xval (IeeeOperations.pzero prec emax)) with (XFin 0).
destruct C as [E|N].
- (* the empty set: a NaN head, and no nonempty state *)
  rewrite (proj2 (upward_xval_nan prec emax xn0) (proj1 (proj2 E))).
  split; [intros K; discriminate K|intros [K _]].
  elim (upward_empty_not_nonempty_k prec emax _ _ _ _ E K).
- (* n0 < 0 exactly when -a < 0, that is 0 < a, exactly when every member is positive *)
  assert (N' := N). destruct N' as [_ [Bn X]].
  rewrite (proj1 (upward_bound_k_sign prec emax xn0 [xn1; xn2; xn3] Bn)).
  rewrite <- (upward_xlt_0_opp (xval_k [xn0; xn1; xn2; xn3])).
  split.
  + intros K. split; [exact N|]. exact (proj2 (xlower_gt _ _ X 0) K).
  + intros [_ K]. exact (proj1 (xlower_gt _ _ X 0) K).
Qed.

Theorem upward_zero_4_correct : upward_zero_4_spec.
Proof.
intros prec emax Hp He xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 C.
unfold Upward4Model.upward_zero_4, Ulet.ulet. cbv beta iota zeta.
rewrite 2!(le_xval prec emax). change (xval (IeeeOperations.pzero prec emax)) with (XFin 0).
destruct C as [E|N].
- (* the empty set: a NaN head, and no member *)
  rewrite (proj2 (upward_xval_nan prec emax xn0) (proj1 (proj2 E))).
  split; [intros K; discriminate K|intros K].
  elim (upward_empty_k_no_member prec emax _ _ _ _ 0 E K).
- (* 0 <= n0 and 0 <= u0 exactly when a <= 0 <= b *)
  destruct N as [Bu [Bn _]].
  rewrite (proj2 (upward_bound_k_sign prec emax xn0 [xn1; xn2; xn3] Bn)),
    (proj2 (upward_bound_k_sign prec emax xu0 [xu1; xu2; xu3] Bu)).
  unfold in_upward_k, xmember. rewrite upward_xle_opp_l, Ropp_0, andb_true_iff.
  tauto.
Qed.
