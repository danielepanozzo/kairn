(* The predicates of the two-limb round-up interval in the IEEE model, on all values
   (docs/developer/design/upward-multi.md, "The kernels" and "Statements"): the theorems K_correct
   establish the generated statements K_spec of proofs/gen/Upward2Statements.v about the
   generated models of proofs/gen/Upward2Model.v for upward_empty_2 (is_empty),
   upward_positive_2 (certainly_positive), upward_negative_2 (certainly_negative) and
   upward_zero_2 (contains_zero). No operation of these listings rounds, so the results are the
   same in every rounding mode; for every precision and every emax.

   Each listing reads the heads only. The empty set is the state whose upper head is a NaN
   (upward_2_empty_iff), and unord(uh, uh) tests exactly that. On a nonempty state a head
   compares with zero as the value of its bound does (upward_bound_sign, IeeeUpward2Facts.v):
   uh < 0 exactly when b = uh + ul < 0, nh < 0 exactly when nh + nl < 0, that is a > 0, and
   0 <= h exactly when 0 <= h + l. So uh < 0 says every member is negative, nh < 0 that every
   member is positive, and 0 <= nh, 0 <= uh that a <= 0 <= b; on the empty set each comparison
   with a NaN head is false, as the statements want. *)
From Stdlib Require Import Reals ZArith Bool Lia Lra.
From Flocq Require Import Core Binary.
From Kairn Require Import IeeeVocabulary IeeeExt IeeeIntervalVocabulary IeeeIntervalPredicates.
From Kairn Require Import IeeeUpwardVocabulary IeeeUpwardVocabulary2 IeeeUpwardOps IeeeUpwardExact.
From Kairn Require Import IeeeUpward2Facts.
From Kairn Require IeeeOperations IeeeUpwardOperations.
From Kairn.Gen Require Import Upward2Statements.
From Kairn.Gen Require Upward2Model.
Open Scope R_scope.

Theorem upward_empty_2_correct : upward_empty_2_spec.
Proof.
intros prec emax Hp He xuh xul xnh xnl C.
unfold Upward2Model.upward_empty_2. cbv beta iota zeta.
rewrite (upward_2_empty_iff prec emax _ _ _ _ C).
destruct (is_nan prec emax xuh) eqn:N.
- rewrite (unord_nan_l prec emax xuh xuh N). split; intros _; [exact N|reflexivity].
- assert (N' : ~ nan xuh) by (unfold nan; rewrite N; discriminate).
  rewrite (unord_not_nan prec emax xuh xuh N' N'). split; intros K; [discriminate K|elim (N' K)].
Qed.

Theorem upward_negative_2_correct : upward_negative_2_spec.
Proof.
intros prec emax Hp He xuh xul xnh xnl C.
unfold Upward2Model.upward_negative_2. cbv beta iota zeta.
rewrite (lt_xval prec emax). change (xval (IeeeOperations.pzero prec emax)) with (XFin 0).
destruct C as [E|N].
- (* the empty set: a NaN head, and no nonempty state *)
  rewrite (proj2 (upward_xval_nan prec emax xuh) (proj1 E)).
  split; [intros K; discriminate K|intros [K _]].
  elim (upward_empty_not_nonempty_2 prec emax _ _ _ _ E K).
- (* uh < 0 exactly when b < 0, exactly when every member is negative *)
  assert (N' := N). destruct N' as [Bu [_ X]].
  rewrite (proj1 (upward_bound_sign prec emax xuh xul Bu)).
  split.
  + intros K. split; [exact N|]. exact (proj2 (xupper_lt _ _ X 0) K).
  + intros [_ K]. exact (proj1 (xupper_lt _ _ X 0) K).
Qed.

Theorem upward_positive_2_correct : upward_positive_2_spec.
Proof.
intros prec emax Hp He xuh xul xnh xnl C.
unfold Upward2Model.upward_positive_2. cbv beta iota zeta.
rewrite (lt_xval prec emax). change (xval (IeeeOperations.pzero prec emax)) with (XFin 0).
destruct C as [E|N].
- (* the empty set: a NaN head, and no nonempty state *)
  rewrite (proj2 (upward_xval_nan prec emax xnh) (proj1 (proj2 E))).
  split; [intros K; discriminate K|intros [K _]].
  elim (upward_empty_not_nonempty_2 prec emax _ _ _ _ E K).
- (* nh < 0 exactly when nh + nl < 0, that is 0 < a, exactly when every member is positive *)
  assert (N' := N). destruct N' as [_ [Bn X]].
  rewrite (proj1 (upward_bound_sign prec emax xnh xnl Bn)).
  rewrite <- (upward_xlt_0_opp (xval_2 xnh xnl)).
  split.
  + intros K. split; [exact N|]. exact (proj2 (xlower_gt _ _ X 0) K).
  + intros [_ K]. exact (proj1 (xlower_gt _ _ X 0) K).
Qed.

Theorem upward_zero_2_correct : upward_zero_2_spec.
Proof.
intros prec emax Hp He xuh xul xnh xnl C.
unfold Upward2Model.upward_zero_2. cbv beta iota zeta.
rewrite 2!(le_xval prec emax). change (xval (IeeeOperations.pzero prec emax)) with (XFin 0).
destruct C as [E|N].
- (* the empty set: a NaN head, and no member *)
  rewrite (proj2 (upward_xval_nan prec emax xnh) (proj1 (proj2 E))).
  split; [intros K; discriminate K|intros K].
  elim (upward_empty_2_no_member prec emax _ _ _ _ 0 E K).
- (* 0 <= nh and 0 <= uh exactly when a <= 0 <= b *)
  destruct N as [Bu [Bn _]].
  rewrite (proj2 (upward_bound_sign prec emax xnh xnl Bn)),
    (proj2 (upward_bound_sign prec emax xuh xul Bu)).
  unfold in_upward_2, xmember. rewrite upward_xle_opp_l, Ropp_0, andb_true_iff.
  tauto.
Qed.
