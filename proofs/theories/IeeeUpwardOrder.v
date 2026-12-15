(* The tests of the round-up interval that look at the order of its members, in the IEEE model,
   on all values (docs/developer/design/upward.md, "The exact operations of stage S1"): the six
   kernels upward_singleton_1, upward_common_1, upward_rel_less_1, upward_rel_strict_less_1,
   upward_rel_precedes_1 and upward_rel_strict_precedes_1. The theorems K_correct establish the
   generated statements K_spec of proofs/gen/UpwardStatements.v about the generated models of
   proofs/gen/UpwardModel.v. Every kernel is exact, for canonical operands, every precision and
   every choice of the NaN the negation returns: the mask is true exactly when the relation
   holds.

   Notation: as in IeeeUpwardExact.v. A state (u, n) is the interval [-n, u]; for the operands
   x = (xu, xn) = [a, b] and y = (yu, yn) = [c, d], a = -xval xn, b = xval xu, c = -xval yn,
   d = xval yu as extended real numbers. The empty set is (NaN, NaN).

   What each kernel computes, and what is proved.
   - singleton: u = -n, that is b = a. True exactly when x has one member and only one.
   - common: both lanes below +inf, that is a > -inf and b < +inf. True exactly when x has a
     member and its members are bounded (some d bounds the magnitude of every member).
   - rel_less: yn <= xn and xu <= yu (a <= c and b <= d), or both operands empty. True exactly
     when every member of x is at most some member of y, and every member of y is at least some
     member of x (IEEE 1788 "less").
   - rel_strict_less: (yn < xn or xn = +inf) and (xu < yu or yu = +inf), that is (a < c or
     a = -inf) and (b < d or d = +inf), or both operands empty. The same with strict
     inequalities (IEEE 1788 "strictLess").
   - rel_precedes: xu <= -yn (b <= c), or an operand empty. True exactly when every member of x
     is at most every member of y.
   - rel_strict_precedes: xu < -yn (b < c), or an operand empty. The same, strictly.

   The proofs. A comparison of floats is the comparison of the extended real numbers they stand
   for (lt_xval, le_xval, eq_xval of IeeeExt.v), and a comparison of negated lanes the
   comparison of the bounds (upward_xle_opp and the others of IeeeUpwardExact.v): yn <= xn is
   a <= c. Each kernel is then one lemma on extended real numbers, for nonempty operands:
   - xsingleton_iff: b = a gives the one member a; conversely a sole member z leaves no room
     below or above it (xmember_approach_lower and _upper of IeeeInterval1.v find another member
     when a < z or z < b), so a = z = b.
   - xcommon_iff: finite bounds bound every member by |a| + |b|; an infinite bound leaves
     members beyond every bound (the same approach lemmas).
   - xless_upper_iff, xless_lower_iff: b <= d exactly when every member z of x is at most
     some member of y (take the larger of z and a member of y; conversely every member of x is
     then at most d, and xupper_le_x of IeeeIntervalPredicates.v gives b <= d), and a <= c
     symmetrically (xnonempty_refl_l and _r of IeeeUpwardExtremes.v: a bound of a nonempty
     interval is not a NaN).
   - xstrict_upper_iff, xstrict_lower_iff: the same with strict inequalities. When d = +inf
     the witness is above z + 1; when b < d a member of y above z comes from
     xmember_approach_upper; conversely a finite d is above every member of x, and xupper_lt
     gives b < d.
   - precedes and strict_precedes are xall_le and xall_lt of IeeeIntervalPredicates.v.
   An empty operand is taken on its own: its lanes stand for NaN, a comparison with a NaN is
   false, and unord (unord_state, unord_states of IeeeUpwardOps.v) tells the emptiness the
   listings test. *)
From Stdlib Require Import Reals ZArith Bool Lia Lra Psatz.
From Flocq Require Import Core Binary.
From Kairn Require Import IeeeBridge IeeeVocabulary IeeeOps IeeeExt IeeeDirected.
From Kairn Require Import Rectangle IeeeIntervalVocabulary IeeeInterval1 IeeeIntervalExact.
From Kairn Require Import IeeeIntervalPredicates.
From Kairn Require Import IeeeUpwardVocabulary IeeeUpwardMax IeeeUpwardOps IeeeUpwardProduct.
From Kairn Require Import IeeeUpwardExact IeeeUpwardExtremes.
From Kairn Require IeeeOperations IeeeUpwardOperations.
From Kairn.Gen Require Import UpwardStatements.
From Kairn.Gen Require UpwardModel.
Open Scope R_scope.

(** * The relations on extended real numbers *)

(* b = a exactly when [a, b] has one member and only one. *)
Lemma xsingleton_iff :
  forall a b : xreal, xnonempty a b ->
  (xeq b a = true <-> exists z : R, forall w : R, xmember a b w <-> w = z).
Proof.
intros a b N. split.
- intros K. apply xeq_eq in K. subst b.
  destruct N as [_ [L H]].
  destruct a as [|[|]|r]; try discriminate L; try discriminate H.
  exists r. intros w. unfold xmember. cbn. split.
  + intros [P Q]. apply Rle_bool_inv in P. apply Rle_bool_inv in Q. lra.
  + intros E. subst w. rewrite Rle_bool_true by apply Rle_refl. split; reflexivity.
- intros [z Hz].
  assert (Mz : xmember a b z) by (apply Hz; reflexivity).
  assert (La : a = XFin z).
  { destruct (xlt a (XFin z)) eqn:L.
    - destruct (xmember_approach_lower a b N z L) as [x [Hx Lx]].
      apply Hz in Hx. exfalso. lra.
    - exact (upward_xle_xlt_eq a (XFin z) (proj1 Mz) L). }
  assert (Lb : b = XFin z).
  { destruct (xlt (XFin z) b) eqn:L.
    - destruct (xmember_approach_upper a b N z L) as [x [Hx Lx]].
      apply Hz in Hx. exfalso. lra.
    - symmetry. exact (upward_xle_xlt_eq (XFin z) b (proj2 Mz) L). }
  rewrite La, Lb. cbn. apply Req_bool_true. reflexivity.
Qed.

(* a > -inf and b < +inf exactly when the members of [a, b] are bounded. *)
Lemma xcommon_iff :
  forall a b : xreal, xnonempty a b ->
  (andb (xlt b (XInf false)) (xlt (XInf true) a) = true <->
   exists d : R, forall z : R, xmember a b z -> Rabs z <= d).
Proof.
intros a b N. assert (N' := N). destruct N' as [_ [Na Nb]].
split.
- intros K. apply andb_true_iff in K. destruct K as [Hb Ha].
  destruct a as [|[|]|ra]; try discriminate Ha; try discriminate Na.
  destruct b as [|[|]|rb]; try discriminate Hb; try discriminate Nb.
  exists (Rabs ra + Rabs rb). intros z [P Q]. cbn in P, Q.
  apply Rle_bool_inv in P. apply Rle_bool_inv in Q.
  generalize (Rle_abs rb) (Rle_abs (- ra)) (Rabs_pos ra) (Rabs_pos rb). rewrite Rabs_Ropp.
  intros. apply Rabs_le. split; lra.
- intros [d Hd]. apply andb_true_iff. split.
  + destruct (xlt b (XInf false)) eqn:K; [reflexivity|exfalso].
    destruct b as [|[|]|rb]; try discriminate Nb; try discriminate K.
    destruct (xmember_approach_upper a (XInf false) N d eq_refl) as [x [Hx Lx]].
    generalize (Hd x Hx) (Rle_abs x). intros. lra.
  + destruct (xlt (XInf true) a) eqn:K; [reflexivity|exfalso].
    destruct a as [|[|]|ra]; try discriminate Na; try discriminate K.
    destruct (xmember_approach_lower (XInf true) b N (- d) eq_refl) as [x [Hx Lx]].
    generalize (Hd x Hx) (Rle_abs (- x)). rewrite Rabs_Ropp. intros. lra.
Qed.

(* b <= d exactly when every member of [a, b] is at most some member of [c, d]. *)
Lemma xless_upper_iff :
  forall a b c d : xreal, xnonempty a b -> xnonempty c d ->
  (xle b d = true <->
  forall z : R, xmember a b z -> exists w : R, xmember c d w /\ z <= w).
Proof.
intros a b c d NX NY. split.
- intros K z [Pz Qz]. destruct (xnonempty_member c d NY) as [m [Pm Qm]].
  exists (Rmax m z). split; [split|apply Rmax_r].
  + apply (xle_trans c (XFin m)); [exact Pm|]. cbn. apply Rle_bool_true. apply Rmax_l.
  + destruct (Rle_or_lt m z) as [L|L].
    * rewrite (Rmax_right m z L). exact (xle_trans _ _ _ Qz K).
    * rewrite (Rmax_left m z (Rlt_le _ _ L)). exact Qm.
- intros H. apply (proj1 (xupper_le_x a b NX d (xnonempty_refl_r c d NY))).
  intros z Hz. destruct (H z Hz) as [w [[_ Qw] L]].
  apply (xle_trans (XFin z) (XFin w)); [|exact Qw]. cbn. now apply Rle_bool_true.
Qed.

(* a <= c exactly when every member of [c, d] is at least some member of [a, b]. *)
Lemma xless_lower_iff :
  forall a b c d : xreal, xnonempty a b -> xnonempty c d ->
  (xle a c = true <->
  forall w : R, xmember c d w -> exists z : R, xmember a b z /\ z <= w).
Proof.
intros a b c d NX NY. split.
- intros K w [Pw Qw]. destruct (xnonempty_member a b NX) as [m [Pm Qm]].
  exists (Rmin m w). split; [split|apply Rmin_r].
  + destruct (Rle_or_lt m w) as [L|L].
    * rewrite (Rmin_left m w L). exact Pm.
    * rewrite (Rmin_right m w (Rlt_le _ _ L)). exact (xle_trans _ _ _ K Pw).
  + apply (xle_trans _ (XFin m)); [|exact Qm]. cbn. apply Rle_bool_true. apply Rmin_l.
- intros H. apply (proj1 (xlower_ge_x c d NY a (xnonempty_refl_l a b NX))).
  intros w Hw. destruct (H w Hw) as [z [[Pz _] L]].
  apply (xle_trans _ (XFin z)); [exact Pz|]. cbn. now apply Rle_bool_true.
Qed.

(* b < d or d = +inf exactly when every member of [a, b] is below some member of [c, d]. *)
Lemma xstrict_upper_iff :
  forall a b c d : xreal, xnonempty a b -> xnonempty c d ->
  (orb (xlt b d) (xeq d (XInf false)) = true <->
  forall z : R, xmember a b z -> exists w : R, xmember c d w /\ z < w).
Proof.
intros a b c d NX NY. split.
- intros K z [Pz Qz]. apply orb_true_iff in K. destruct K as [K|K].
  + assert (L : xlt (XFin z) d = true) by exact (xle_lt_trans _ _ _ Qz K).
    destruct (xmember_approach_upper c d NY z L) as [w [Hw Lw]].
    exists w. split; assumption.
  + apply xeq_eq in K. subst d. destruct (xnonempty_member c (XInf false) NY) as [m [Pm _]].
    exists (Rmax m (z + 1)). split; [split|].
    * apply (xle_trans c (XFin m)); [exact Pm|]. cbn. apply Rle_bool_true. apply Rmax_l.
    * reflexivity.
    * generalize (Rmax_r m (z + 1)). intros. lra.
- intros H. destruct (xeq d (XInf false)) eqn:E; [apply orb_true_r|rewrite orb_false_r].
  assert (NY' := NY). destruct NY' as [_ [_ Ld]].
  destruct d as [|[|]|r]; try discriminate Ld; try discriminate E.
  apply (proj1 (xupper_lt a b NX r)).
  intros z Hz. destruct (H z Hz) as [w [[_ Qw] L]]. cbn in Qw. apply Rle_bool_inv in Qw. lra.
Qed.

(* a < c or a = -inf exactly when every member of [c, d] is above some member of [a, b]. *)
Lemma xstrict_lower_iff :
  forall a b c d : xreal, xnonempty a b -> xnonempty c d ->
  (orb (xlt a c) (xeq a (XInf true)) = true <->
  forall w : R, xmember c d w -> exists z : R, xmember a b z /\ z < w).
Proof.
intros a b c d NX NY. split.
- intros K w [Pw Qw]. apply orb_true_iff in K. destruct K as [K|K].
  + assert (L : xlt a (XFin w) = true) by exact (xlt_le_trans _ _ _ K Pw).
    destruct (xmember_approach_lower a b NX w L) as [z [Hz Lz]].
    exists z. split; assumption.
  + apply xeq_eq in K. subst a. destruct (xnonempty_member (XInf true) b NX) as [m [_ Qm]].
    exists (Rmin m (w - 1)). split; [split|].
    * reflexivity.
    * apply (xle_trans _ (XFin m)); [|exact Qm]. cbn. apply Rle_bool_true. apply Rmin_l.
    * generalize (Rmin_r m (w - 1)). intros. lra.
- intros H. destruct (xeq a (XInf true)) eqn:E; [apply orb_true_r|rewrite orb_false_r].
  assert (NX' := NX). destruct NX' as [_ [La _]].
  destruct a as [|[|]|r]; try discriminate La; try discriminate E.
  apply (proj1 (xlower_gt c d NY r)).
  intros w Hw. destruct (H w Hw) as [z [[Pz _] L]]. cbn in Pz. apply Rle_bool_inv in Pz. lra.
Qed.

(** * The generated statements *)

(* Two members of the empty state would be a contradiction. *)
Local Ltac no_member EX :=
  match goal with
  | H : in_upward_1 _ _ _ |- _ => elim (upward_empty_no_member _ _ _ _ _ EX H)
  end.

Theorem upward_singleton_1_correct : upward_singleton_1_spec.
Proof.
intros prec emax Hp He nan_opp xu xn CX. cbv zeta.
unfold UpwardModel.upward_singleton_1. cbv beta iota zeta.
rewrite (eq_xval prec emax), (xval_neg prec emax).
destruct CX as [EX|NX].
- (* the empty set: a comparison with a NaN is false *)
  destruct (upward_empty_xval prec emax xu xn EX) as [A B]. rewrite A, B. cbn [xopp xeq].
  split; [intros K; discriminate K|intros [z Hz]].
  elim (upward_empty_no_member prec emax xu xn z EX). apply Hz. reflexivity.
- unfold in_upward_1. exact (xsingleton_iff _ _ NX).
Qed.

Theorem upward_common_1_correct : upward_common_1_spec.
Proof.
intros prec emax Hp He xu xn CX. cbv zeta.
unfold UpwardModel.upward_common_1. cbv beta iota zeta.
rewrite 2!(lt_xval prec emax). change (xval (IeeeOperations.pinf prec emax)) with (XInf false).
destruct CX as [EX|NX].
- destruct (upward_empty_xval prec emax xu xn EX) as [A B]. rewrite A, B. cbn [xlt andb].
  split; [intros K; discriminate K|intros [[z Hz] _]].
  elim (upward_empty_no_member prec emax xu xn z EX Hz).
- rewrite <- (upward_xlt_opp (XInf false) (xval xn)). change (xopp (XInf false)) with (XInf true).
  pose proof (xcommon_iff _ _ NX) as C.
  pose proof (upward_nonempty_member prec emax xu xn NX) as M.
  unfold in_upward_1 in *. tauto.
Qed.

Theorem upward_rel_less_1_correct : upward_rel_less_1_spec.
Proof.
intros prec emax Hp He xu xn yu yn CX CY. cbv zeta.
unfold UpwardModel.upward_rel_less_1. cbv beta iota zeta.
rewrite 2!(le_xval prec emax).
destruct CX as [EX|NX]; destruct CY as [EY|NY].
- (* two empty sets: true, and both conditions hold with no member *)
  rewrite (unord_nan_l prec emax xu xu (proj1 EX)), (unord_nan_l prec emax yu yu (proj1 EY)).
  cbn [andb]. rewrite orb_true_r. split; intros _; [split|reflexivity];
    intros t Ht; no_member EX + no_member EY.
- (* x empty, y not: no member of x is below the members of y *)
  destruct (upward_empty_xval prec emax xu xn EX) as [_ B]. rewrite B, upward_xle_nan_r.
  destruct (upward_nonempty_lanes prec emax yu yn NY) as [Nu _].
  rewrite (unord_not_nan prec emax yu yu Nu Nu), andb_false_r. cbn [andb orb].
  split; [intros K; discriminate K|intros [_ H]].
  destruct (upward_nonempty_member prec emax yu yn NY) as [w Hw].
  destruct (H w Hw) as [z [Hz _]]. no_member EX.
- (* y empty, x not *)
  destruct (upward_empty_xval prec emax yu yn EY) as [A _]. rewrite A, upward_xle_nan_r.
  destruct (upward_nonempty_lanes prec emax xu xn NX) as [Nu _].
  rewrite (unord_not_nan prec emax xu xu Nu Nu), andb_false_r. cbn [andb orb].
  split; [intros K; discriminate K|intros [H _]].
  destruct (upward_nonempty_member prec emax xu xn NX) as [z Hz].
  destruct (H z Hz) as [w [Hw _]]. no_member EY.
- destruct (upward_nonempty_lanes prec emax xu xn NX) as [Nu _].
  rewrite (unord_not_nan prec emax xu xu Nu Nu), andb_false_l, orb_false_r.
  rewrite <- (upward_xle_opp (xval xn) (xval yn)), andb_true_iff.
  pose proof (xless_upper_iff _ _ _ _ NX NY) as U.
  pose proof (xless_lower_iff _ _ _ _ NX NY) as L.
  unfold in_upward_1. tauto.
Qed.

Theorem upward_rel_strict_less_1_correct : upward_rel_strict_less_1_spec.
Proof.
intros prec emax Hp He xu xn yu yn CX CY. cbv zeta.
unfold UpwardModel.upward_rel_strict_less_1. cbv beta iota zeta.
rewrite 2!(lt_xval prec emax), 2!(eq_xval prec emax).
change (xval (IeeeOperations.pinf prec emax)) with (XInf false).
destruct CX as [EX|NX]; destruct CY as [EY|NY].
- rewrite (unord_nan_l prec emax xu xu (proj1 EX)), (unord_nan_l prec emax yu yu (proj1 EY)).
  cbn [andb]. rewrite orb_true_r. split; intros _; [split|reflexivity];
    intros t Ht; no_member EX + no_member EY.
- destruct (upward_empty_xval prec emax xu xn EX) as [_ B].
  rewrite B, upward_xlt_nan_r. cbn [xeq orb andb].
  destruct (upward_nonempty_lanes prec emax yu yn NY) as [Nu _].
  rewrite (unord_not_nan prec emax yu yu Nu Nu), andb_false_r.
  split; [intros K; discriminate K|intros [_ H]].
  destruct (upward_nonempty_member prec emax yu yn NY) as [w Hw].
  destruct (H w Hw) as [z [Hz _]]. no_member EX.
- destruct (upward_empty_xval prec emax yu yn EY) as [A _].
  rewrite A, upward_xlt_nan_r. cbn [xeq orb].
  destruct (upward_nonempty_lanes prec emax xu xn NX) as [Nu _].
  rewrite (unord_not_nan prec emax xu xu Nu Nu), andb_false_r, andb_false_l. cbn [orb].
  split; [intros K; discriminate K|intros [H _]].
  destruct (upward_nonempty_member prec emax xu xn NX) as [z Hz].
  destruct (H z Hz) as [w [Hw _]]. no_member EY.
- destruct (upward_nonempty_lanes prec emax xu xn NX) as [Nu _].
  rewrite (unord_not_nan prec emax xu xu Nu Nu), andb_false_l, orb_false_r.
  rewrite <- (upward_xlt_opp (xval xn) (xval yn)), <- (upward_xeq_opp_ninf (xval xn)).
  rewrite andb_true_iff.
  pose proof (xstrict_upper_iff _ _ _ _ NX NY) as U.
  pose proof (xstrict_lower_iff _ _ _ _ NX NY) as L.
  unfold in_upward_1. tauto.
Qed.

Theorem upward_rel_precedes_1_correct : upward_rel_precedes_1_spec.
Proof.
intros prec emax Hp He nan_opp xu xn yu yn CX CY. cbv zeta.
unfold UpwardModel.upward_rel_precedes_1. cbv beta iota zeta.
rewrite (le_xval prec emax), (xval_neg prec emax).
destruct (unord_states prec emax xu xn yu yn CX CY) as [K _].
destruct (upward_states_cases prec emax xu xn yu yn CX CY) as [E|[NX NY]].
- (* an operand is empty: true, and the condition holds with no member *)
  rewrite (proj2 K E), orb_true_r. split; [intros _|intros _; reflexivity].
  intros z w Hz Hw. destruct E as [E|E]; [no_member E|no_member E].
- destruct (upward_nonempty_lanes prec emax xu xn NX) as [Nu _].
  destruct (upward_nonempty_lanes prec emax yu yn NY) as [Mu _].
  rewrite (unord_not_nan prec emax xu yu Nu Mu), orb_false_r.
  unfold in_upward_1. exact (iff_sym (xall_le _ _ _ _ NX NY)).
Qed.

Theorem upward_rel_strict_precedes_1_correct : upward_rel_strict_precedes_1_spec.
Proof.
intros prec emax Hp He nan_opp xu xn yu yn CX CY. cbv zeta.
unfold UpwardModel.upward_rel_strict_precedes_1. cbv beta iota zeta.
rewrite (lt_xval prec emax), (xval_neg prec emax).
destruct (unord_states prec emax xu xn yu yn CX CY) as [K _].
destruct (upward_states_cases prec emax xu xn yu yn CX CY) as [E|[NX NY]].
- rewrite (proj2 K E), orb_true_r. split; [intros _|reflexivity].
  intros z w Hz Hw. destruct E as [E|E]; [no_member E|no_member E].
- destruct (upward_nonempty_lanes prec emax xu xn NX) as [Nu _].
  destruct (upward_nonempty_lanes prec emax yu yn NY) as [Mu _].
  rewrite (unord_not_nan prec emax xu yu Nu Mu), orb_false_r.
  unfold in_upward_1. exact (iff_sym (xall_lt _ _ _ _ NX NY)).
Qed.
