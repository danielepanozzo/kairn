(* Stage S1: the IEEE-model theorems of the interval kernels of this file.

   The predicates isSingleton and isCommonInterval and the relations less, strictLess, precedes
   and strictPrecedes of IEEE 1788, of intervals with bounds of one limb and of two limbs, in the
   IEEE model, on all canonical operands: the twelve kernels interval_singleton_k,
   interval_common_k, interval_rel_less_k, interval_rel_strict_less_k, interval_rel_precedes_k
   and interval_rel_strict_precedes_k, for k = 1 and 2.

   Notation as in IeeeIntervalPredicates.v: xval and xval_2 are the extended real numbers a limb
   and a canonical 2-limb value stand for; an interval and its members are those of
   IeeeIntervalVocabulary.v; xinterval a b says that the extended real numbers a and b are the
   bounds of a canonical interval (the empty pair (+inf, -inf) or a nonempty pair). X = [a, b]
   and Y = [c, d] are the operands. A member is a real number, never an infinity.

   What is proved. Every kernel is exact, for canonical operands and every precision: the mask
   is true exactly when the property of the members holds (the theorems K_correct at the end of
   the file are the generated statements of proofs/gen/IeeeStatements.v).

   The proofs. As in IeeeIntervalPredicates.v, everything is said first of the bounds as extended
   real numbers, one lemma per kernel (xsingleton, xcommon, xrel_less, xrel_strict_less,
   xrel_precedes, xrel_strict_precedes); then a comparison of limbs is the comparison of their
   values (lt_xval, le_xval, eq_xval), a comparison of 2-limb values the comparison of what they
   stand for (lt_2_2_ext, le_2_2_ext, eq_2_2_ext), and a test of a leading limb against an
   infinity the same test of the 2-limb value (lead_tests).

   - isSingleton: equal bounds of a canonical interval are a finite r (the empty set has
     unequal bounds, and no canonical interval has two equal infinite bounds), and [r, r] has
     the one member r. Conversely, if z is the only member, every member is at most z and at
     least z, so the bounds are z (xupper_le, xlower_ge).
   - isCommonInterval: abs(x) < +inf is the test that x is finite (lt_abs_pinf). Two finite
     bounds of a canonical interval make it nonempty, with every member at most
     max(|a|, |b|) in magnitude; an infinite bound of a nonempty interval has members beyond
     every real number (xmember_approach_lower, xmember_approach_upper), so no bound d works.
   - less and strictLess: for nonempty operands, "every member of X is at most some member of
     Y" is b <= d (xsome_le_upper), and "every member of Y is at least some member of X" is
     a <= c (xsome_le_lower). With < instead, it is b < d or both +inf (xsome_lt_upper), and
     a < c or both -inf (xsome_lt_lower): an infinite bound is never reached, but members
     approach it. Both relations hold for two empty operands (nothing to check) and fail when
     exactly one is empty (the members of the other have no partner), and the comparisons of the
     kernel give the same answers on the bounds (+inf, -inf) of the empty set.
   - precedes and strictPrecedes: for nonempty operands they are b <= c and b < c (xall_le,
     xall_lt of IeeeIntervalPredicates.v); they hold vacuously when an operand is empty, which
     b <= c gives on the bounds of the empty set, and strictPrecedes tests directly. *)
From Stdlib Require Import Reals ZArith Bool Lia Lra Psatz.
From Flocq Require Import Core Binary.
From Kairn.Gen Require Import Model Statements IeeeStatements.
From Kairn Require Import Format Normalized IeeeBridge IeeeVocabulary IeeeOps IeeeExt.
From Kairn Require Import Rectangle IeeeIntervalVocabulary IeeeInterval1 IeeeInterval2.
From Kairn Require Import IeeeIntervalExact IeeeIntervalPredicates.
From Kairn Require IeeeOperations.
From Kairn.Gen Require IeeeModel.
Open Scope R_scope.

(** * The predicates, on the bounds *)

(* a is a real number, as a boolean. *)
Definition xfinb (a : xreal) : bool :=
  match a with
  | XFin _ => true
  | _ => false
  end.

(* [a, b] has exactly one member exactly when a = b. *)
Lemma xsingleton :
  forall a b : xreal, xinterval a b ->
  (xeq a b = true <-> exists z : R, forall w : R, xmember a b w <-> w = z).
Proof.
intros a b X. split.
- intros H. apply xeq_eq in H. subst b.
  destruct X as [[E F]|N]; [rewrite E in F; discriminate F|].
  destruct a as [|[|]|r].
  + discriminate (proj1 N).
  + discriminate (proj2 (proj2 N)).
  + discriminate (proj1 (proj2 N)).
  + exists r. intros w. split.
    * intros [K L]. cbn in K, L. apply Rle_bool_inv in K. apply Rle_bool_inv in L. lra.
    * intros E. subst w. split; cbn; apply Rle_bool_true; lra.
- intros [z H].
  assert (Hz : xmember a b z) by exact (proj2 (H z) eq_refl).
  assert (N := xmember_nonempty a b z Hz).
  assert (Lb : xle b (XFin z) = true).
  { apply (xupper_le a b N z). intros x Hx. apply Req_le. exact (proj1 (H x) Hx). }
  assert (La : xle (XFin z) a = true).
  { apply (xlower_ge a b N z). intros x Hx. apply Req_le. symmetry. exact (proj1 (H x) Hx). }
  destruct Hz as [Ha Hb].
  rewrite (xle_antisym a (XFin z) Ha La), (xle_antisym b (XFin z) Lb Hb).
  cbn. now apply Req_bool_true.
Qed.

(* [a, b] is nonempty and bounded exactly when both bounds are real numbers. *)
Lemma xcommon :
  forall a b : xreal, xinterval a b ->
  (andb (xfinb a) (xfinb b) = true <->
   (exists z : R, xmember a b z) /\ (exists e : R, forall z : R, xmember a b z -> Rabs z <= e)).
Proof.
intros a b X. split.
- intros H. apply andb_true_iff in H. destruct H as [Ha Hb].
  destruct a as [|s|ra]; try discriminate Ha. destruct b as [|s|rb]; try discriminate Hb.
  destruct X as [[E _]|N]; [discriminate E|].
  split; [exact (xnonempty_member _ _ N)|].
  exists (Rmax (Rabs ra) (Rabs rb)). intros z [Hz Kz]. cbn in Hz, Kz.
  apply Rle_bool_inv in Hz. apply Rle_bool_inv in Kz.
  assert (Q1 := Rmax_l (Rabs ra) (Rabs rb)). assert (Q2 := Rmax_r (Rabs ra) (Rabs rb)).
  assert (A1 := Rle_abs rb). assert (A2 := Rle_abs (- ra)). rewrite Rabs_Ropp in A2.
  apply Rabs_le. split; lra.
- intros [[z Hz] [e He]]. assert (N := xmember_nonempty a b z Hz).
  assert (Fa : xfinb a = true).
  { destruct a as [|[|]|ra].
    - discriminate (proj1 N).
    - exfalso. destruct (xmember_approach_lower _ _ N (- e) eq_refl) as [x [Hx L]].
      specialize (He x Hx). assert (A := Rle_abs (- x)). rewrite Rabs_Ropp in A. lra.
    - discriminate (proj1 (proj2 N)).
    - reflexivity. }
  assert (Fb : xfinb b = true).
  { destruct b as [|[|]|rb].
    - destruct a; discriminate (proj1 N).
    - discriminate (proj2 (proj2 N)).
    - exfalso. destruct (xmember_approach_upper _ _ N e eq_refl) as [x [Hx L]].
      specialize (He x Hx). assert (A := Rle_abs x). lra.
    - reflexivity. }
  rewrite Fa, Fb. reflexivity.
Qed.

(** * Members reached from the bounds *)

(* A real number at most the upper bound of a nonempty interval is at most one of its members;
   a real number at least the lower bound is at least one of them. *)
Lemma xreach_up :
  forall c d : xreal, xnonempty c d ->
  forall z : R, xle (XFin z) d = true -> exists w : R, xmember c d w /\ z <= w.
Proof.
intros c d N z H. destruct d as [|[|]|r]; cbn in H; try discriminate H.
- destruct (xmember_approach_upper c _ N z eq_refl) as [w [Hw L]].
  exists w. split; [exact Hw|lra].
- exists r. split; [exact (xmember_upper c r N)|now apply Rle_bool_inv].
Qed.

Lemma xreach_down :
  forall a b : xreal, xnonempty a b ->
  forall w : R, xle a (XFin w) = true -> exists z : R, xmember a b z /\ z <= w.
Proof.
intros a b N w H. destruct a as [|[|]|r]; cbn in H; try discriminate H.
- destruct (xmember_approach_lower _ b N w eq_refl) as [z [Hz L]].
  exists z. split; [exact Hz|lra].
- exists r. split; [exact (xmember_lower r b N)|now apply Rle_bool_inv].
Qed.

(** * Two nonempty intervals: every member has a partner *)

(* Every member of [a, b] is at most some member of [c, d] exactly when b <= d. *)
Lemma xsome_le_upper :
  forall a b c d : xreal, xnonempty a b -> xnonempty c d ->
  (forall z : R, xmember a b z -> exists w : R, xmember c d w /\ z <= w) <-> xle b d = true.
Proof.
intros a b c d NX NY. assert (Rd := xle_refl_r _ _ (proj1 NY)). split.
- intros H. apply (xupper_le_x a b NX d Rd). intros z Hz.
  destruct (H z Hz) as [w [[_ Hw] L]].
  apply (xle_trans _ (XFin w) _); [cbn; now apply Rle_bool_true|exact Hw].
- intros H z [_ Hz]. apply (xreach_up c d NY). exact (xle_trans _ _ _ Hz H).
Qed.

(* Every member of [c, d] is at least some member of [a, b] exactly when a <= c. *)
Lemma xsome_le_lower :
  forall a b c d : xreal, xnonempty a b -> xnonempty c d ->
  (forall w : R, xmember c d w -> exists z : R, xmember a b z /\ z <= w) <-> xle a c = true.
Proof.
intros a b c d NX NY. assert (Ra := xle_refl_l _ _ (proj1 NX)). split.
- intros H. apply (xlower_ge_x c d NY a Ra). intros w Hw.
  destruct (H w Hw) as [z [[Hz _] L]].
  apply (xle_trans _ (XFin z) _); [exact Hz|cbn; now apply Rle_bool_true].
- intros H w [Hw _]. apply (xreach_down a b NX). exact (xle_trans _ _ _ H Hw).
Qed.

(* Every member of [a, b] is below some member of [c, d] exactly when b < d, or both are
   +infinity. *)
Lemma xsome_lt_upper :
  forall a b c d : xreal, xnonempty a b -> xnonempty c d ->
  (forall z : R, xmember a b z -> exists w : R, xmember c d w /\ z < w) <->
  orb (xlt b d) (andb (xeq b (XInf false)) (xeq d (XInf false))) = true.
Proof.
intros a b c d NX NY. split.
- intros H. destruct d as [|[|]|rd].
  + destruct c; discriminate (proj1 NY).
  + discriminate (proj2 (proj2 NY)).
  + destruct b as [|[|]|rb].
    * destruct a; discriminate (proj1 NX).
    * discriminate (proj2 (proj2 NX)).
    * reflexivity.
    * reflexivity.
  + apply orb_true_iff. left. apply (xupper_lt a b NX rd). intros z Hz.
    destruct (H z Hz) as [w [[_ Hw] L]]. cbn in Hw. apply Rle_bool_inv in Hw. lra.
- intros H z [_ Hz]. apply (xmember_approach_upper c d NY z).
  apply orb_true_iff in H. destruct H as [H|H].
  + exact (xle_lt_trans _ _ _ Hz H).
  + apply andb_true_iff in H. destruct H as [_ H]. apply xeq_eq in H. rewrite H. reflexivity.
Qed.

(* Every member of [c, d] is above some member of [a, b] exactly when a < c, or both are
   -infinity. *)
Lemma xsome_lt_lower :
  forall a b c d : xreal, xnonempty a b -> xnonempty c d ->
  (forall w : R, xmember c d w -> exists z : R, xmember a b z /\ z < w) <->
  orb (xlt a c) (andb (xeq a (XInf true)) (xeq c (XInf true))) = true.
Proof.
intros a b c d NX NY. split.
- intros H. destruct a as [|[|]|ra].
  + discriminate (proj1 NX).
  + destruct c as [|[|]|rc].
    * discriminate (proj1 NY).
    * reflexivity.
    * discriminate (proj1 (proj2 NY)).
    * reflexivity.
  + discriminate (proj1 (proj2 NX)).
  + apply orb_true_iff. left. apply (xlower_gt c d NY ra). intros w Hw.
    destruct (H w Hw) as [z [[Hz _] L]]. cbn in Hz. apply Rle_bool_inv in Hz. lra.
- intros H w [Hw _]. apply (xmember_approach_lower a b NX w).
  apply orb_true_iff in H. destruct H as [H|H].
  + exact (xlt_le_trans _ _ _ H Hw).
  + apply andb_true_iff in H. destruct H as [H _]. apply xeq_eq in H. rewrite H. reflexivity.
Qed.

(** * The relations, on the bounds *)

(* less: a <= c and b <= d, the empty set included. *)
Lemma xrel_less :
  forall a b c d : xreal, xinterval a b -> xinterval c d ->
  (andb (xle a c) (xle b d) = true <->
   (forall z : R, xmember a b z -> exists w : R, xmember c d w /\ z <= w) /\
   (forall w : R, xmember c d w -> exists z : R, xmember a b z /\ z <= w)).
Proof.
intros a b c d X Y.
destruct X as [[Ea Eb]|NX]; destruct Y as [[Ec Ed]|NY].
- subst a b c d. split; [|intros _; reflexivity].
  intros _. split; intros r Hr; elim (xmember_empty r Hr).
- subst a b. destruct (xnonempty_member c d NY) as [w Hw]. split.
  + intros H. exfalso. apply andb_true_iff in H. destruct H as [H _].
    destruct c as [|[|]|rc]; cbn in H; try discriminate H. discriminate (proj1 (proj2 NY)).
  + intros [_ H]. destruct (H w Hw) as [z [Hz _]]. elim (xmember_empty z Hz).
- subst c d. destruct (xnonempty_member a b NX) as [z Hz]. split.
  + intros H. exfalso. apply andb_true_iff in H. destruct H as [_ H].
    destruct b as [|[|]|rb]; cbn in H; try discriminate H. discriminate (proj2 (proj2 NX)).
  + intros [H _]. destruct (H z Hz) as [w [Hw _]]. elim (xmember_empty w Hw).
- destruct (xsome_le_upper a b c d NX NY) as [U1 U2].
  destruct (xsome_le_lower a b c d NX NY) as [L1 L2].
  rewrite andb_true_iff. split.
  + intros [H K]. split; [exact (U2 K)|exact (L2 H)].
  + intros [H K]. split; [exact (L1 K)|exact (U1 H)].
Qed.

(* strictLess: true for two empty sets; otherwise a < c or both -infinity, and b < d or both
   +infinity. *)
Lemma xrel_strict_less :
  forall a b c d : xreal, xinterval a b -> xinterval c d ->
  (orb (andb (xeq a (XInf false)) (xeq c (XInf false)))
       (andb (orb (xlt a c) (andb (xeq a (XInf true)) (xeq c (XInf true))))
             (orb (xlt b d) (andb (xeq b (XInf false)) (xeq d (XInf false))))) = true <->
   (forall z : R, xmember a b z -> exists w : R, xmember c d w /\ z < w) /\
   (forall w : R, xmember c d w -> exists z : R, xmember a b z /\ z < w)).
Proof.
intros a b c d X Y.
destruct X as [[Ea Eb]|NX]; destruct Y as [[Ec Ed]|NY].
- subst a b c d. split; [|intros _; reflexivity].
  intros _. split; intros r Hr; elim (xmember_empty r Hr).
- subst a b. destruct (xnonempty_member c d NY) as [w Hw]. split.
  + intros H. exfalso.
    destruct c as [|[|]|rc]; cbn in H; try discriminate H. discriminate (proj1 (proj2 NY)).
  + intros [_ H]. destruct (H w Hw) as [z [Hz _]]. elim (xmember_empty z Hz).
- subst c d. destruct (xnonempty_member a b NX) as [z Hz]. split.
  + intros H. exfalso.
    destruct a as [|[|]|ra]; destruct b as [|[|]|rb]; cbn in H; try discriminate H;
      discriminate (proj1 (proj2 NX)).
  + intros [H _]. destruct (H z Hz) as [w [Hw _]]. elim (xmember_empty w Hw).
- assert (Ea : xeq a (XInf false) = false).
  { destruct a as [|[|]|r]; try reflexivity. discriminate (proj1 (proj2 NX)). }
  rewrite Ea, andb_false_l, orb_false_l.
  destruct (xsome_lt_upper a b c d NX NY) as [U1 U2].
  destruct (xsome_lt_lower a b c d NX NY) as [L1 L2].
  rewrite andb_true_iff. split.
  + intros [H K]. split; [exact (U2 K)|exact (L2 H)].
  + intros [H K]. split; [exact (L1 K)|exact (U1 H)].
Qed.

(* precedes: b <= c, which the bounds of the empty set make true. *)
Lemma xrel_precedes :
  forall a b c d : xreal, xinterval a b -> xinterval c d ->
  (xle b c = true <-> (forall z w : R, xmember a b z -> xmember c d w -> z <= w)).
Proof.
intros a b c d X Y.
destruct (xinterval_refl a b X) as [_ Rb]. destruct (xinterval_refl c d Y) as [Rc _].
destruct X as [[Ea Eb]|NX].
- subst a b. split; [intros _ z w Hz; elim (xmember_empty z Hz)|intros _].
  destruct c as [|[|]|rc]; [discriminate Rc|reflexivity|reflexivity|reflexivity].
- destruct Y as [[Ec Ed]|NY].
  + subst c d. split; [intros _ z w _ Hw; elim (xmember_empty w Hw)|intros _].
    destruct b as [|[|]|rb]; [discriminate Rb|reflexivity|reflexivity|reflexivity].
  + split; intros H.
    * exact (proj2 (xall_le a b c d NX NY) H).
    * exact (proj1 (xall_le a b c d NX NY) H).
Qed.

(* strictPrecedes: an operand empty, or b < c. *)
Lemma xrel_strict_precedes :
  forall a b c d : xreal, xinterval a b -> xinterval c d ->
  (orb (orb (xeq a (XInf false)) (xeq c (XInf false))) (xlt b c) = true <->
   (forall z w : R, xmember a b z -> xmember c d w -> z < w)).
Proof.
intros a b c d X Y.
destruct X as [[Ea Eb]|NX].
- subst a b. split; [intros _ z w Hz; elim (xmember_empty z Hz)|intros _; reflexivity].
- destruct Y as [[Ec Ed]|NY].
  + subst c d. split; [intros _ z w _ Hw; elim (xmember_empty w Hw)|intros _].
    apply orb_true_iff. left. apply orb_true_iff. right. reflexivity.
  + assert (Ea : xeq a (XInf false) = false).
    { destruct a as [|[|]|r]; try reflexivity. discriminate (proj1 (proj2 NX)). }
    assert (Ec : xeq c (XInf false) = false).
    { destruct c as [|[|]|r]; try reflexivity. discriminate (proj1 (proj2 NY)). }
    rewrite Ea, Ec, !orb_false_l. split; intros H.
    * exact (proj2 (xall_lt a b c d NX NY) H).
    * exact (proj1 (xall_lt a b c d NX NY) H).
Qed.

(** * Limbs and 2-limb values *)

(* A limb is finite exactly when it stands for a real number; the leading limb of a 2-limb
   value, exactly when the value does. *)
Lemma fin_xfinb :
  forall (prec emax : Z) (a : binary_float prec emax), is_finite prec emax a = xfinb (xval a).
Proof.
intros prec emax a. unfold xval.
destruct (is_finite prec emax a); [reflexivity|]. destruct (is_nan prec emax a); reflexivity.
Qed.

Lemma fin_xfinb_2 :
  forall (prec emax : Z) (x0 x1 : binary_float prec emax),
  is_finite prec emax x0 = xfinb (xval_2 x0 x1).
Proof.
intros prec emax x0 x1. unfold xval_2.
destruct (is_finite prec emax x0); [reflexivity|]. destruct (is_nan prec emax x0); reflexivity.
Qed.

(** * The generated statements: one limb *)

Theorem interval_singleton_1_correct : interval_singleton_1_spec.
Proof.
intros prec emax Hp0 He xl xu CX.
destruct (interval_1_parts prec emax xl xu CX) as [IX _].
unfold IeeeModel.interval_singleton_1. cbv zeta.
rewrite (eq_xval prec emax). exact (xsingleton _ _ IX).
Qed.

Theorem interval_common_1_correct : interval_common_1_spec.
Proof.
intros prec emax Hp0 He nan_abs xl xu CX.
destruct (interval_1_parts prec emax xl xu CX) as [IX _].
unfold IeeeModel.interval_common_1. cbv zeta.
rewrite 2!(lt_abs_pinf prec emax nan_abs), (fin_xfinb prec emax xl), (fin_xfinb prec emax xu).
exact (xcommon _ _ IX).
Qed.

Theorem interval_rel_less_1_correct : interval_rel_less_1_spec.
Proof.
intros prec emax Hp0 He xl xu yl yu CX CY.
destruct (interval_1_parts prec emax xl xu CX) as [IX _].
destruct (interval_1_parts prec emax yl yu CY) as [IY _].
unfold IeeeModel.interval_rel_less_1. cbv zeta.
rewrite 2!(le_xval prec emax). exact (xrel_less _ _ _ _ IX IY).
Qed.

Theorem interval_rel_strict_less_1_correct : interval_rel_strict_less_1_spec.
Proof.
intros prec emax Hp0 He nan_opp xl xu yl yu CX CY.
destruct (interval_1_parts prec emax xl xu CX) as [IX _].
destruct (interval_1_parts prec emax yl yu CY) as [IY _].
unfold IeeeModel.interval_rel_strict_less_1. cbv zeta.
rewrite (neg_pinf prec emax nan_opp), !(eq_xval prec emax), !(lt_xval prec emax).
consts prec emax. exact (xrel_strict_less _ _ _ _ IX IY).
Qed.

Theorem interval_rel_precedes_1_correct : interval_rel_precedes_1_spec.
Proof.
intros prec emax Hp0 He xl xu yl yu CX CY.
destruct (interval_1_parts prec emax xl xu CX) as [IX _].
destruct (interval_1_parts prec emax yl yu CY) as [IY _].
unfold IeeeModel.interval_rel_precedes_1. cbv zeta.
rewrite (le_xval prec emax). exact (xrel_precedes _ _ _ _ IX IY).
Qed.

Theorem interval_rel_strict_precedes_1_correct : interval_rel_strict_precedes_1_spec.
Proof.
intros prec emax Hp0 He xl xu yl yu CX CY.
destruct (interval_1_parts prec emax xl xu CX) as [IX _].
destruct (interval_1_parts prec emax yl yu CY) as [IY _].
unfold IeeeModel.interval_rel_strict_precedes_1. cbv zeta.
rewrite 2!(eq_xval prec emax), (lt_xval prec emax). consts prec emax.
exact (xrel_strict_precedes _ _ _ _ IX IY).
Qed.

(** * The generated statements: two limbs *)

Theorem interval_singleton_2_correct : interval_singleton_2_spec.
Proof.
intros prec emax Hp0 He xl0 xl1 xu0 xu1 CX.
assert (Hp1 : (1 <= prec)%Z) by (generalize Hp0; unfold Prec_gt_0; lia).
destruct (interval_2_parts prec emax _ _ _ _ CX) as [Cl [Ch [IX _]]].
unfold IeeeModel.interval_singleton_2. cbv zeta.
rewrite (eq_2_2_ext prec emax Hp1 _ _ _ _ Cl Ch). exact (xsingleton _ _ IX).
Qed.

Theorem interval_common_2_correct : interval_common_2_spec.
Proof.
intros prec emax Hp0 He nan_abs xl0 xl1 xu0 xu1 CX.
destruct (interval_2_parts prec emax _ _ _ _ CX) as [_ [_ [IX _]]].
unfold IeeeModel.interval_common_2. cbv zeta.
rewrite 2!(lt_abs_pinf prec emax nan_abs), (fin_xfinb_2 prec emax xl0 xl1),
  (fin_xfinb_2 prec emax xu0 xu1).
exact (xcommon _ _ IX).
Qed.

Theorem interval_rel_less_2_correct : interval_rel_less_2_spec.
Proof.
intros prec emax Hp0 He xl0 xl1 xu0 xu1 yl0 yl1 yu0 yu1 CX CY.
assert (Hp1 : (1 <= prec)%Z) by (generalize Hp0; unfold Prec_gt_0; lia).
destruct (interval_2_parts prec emax _ _ _ _ CX) as [Cxl [Cxu [IX _]]].
destruct (interval_2_parts prec emax _ _ _ _ CY) as [Cyl [Cyu [IY _]]].
unfold IeeeModel.interval_rel_less_2. cbv zeta.
rewrite (le_2_2_ext prec emax Hp1 _ _ _ _ Cxl Cyl), (le_2_2_ext prec emax Hp1 _ _ _ _ Cxu Cyu).
exact (xrel_less _ _ _ _ IX IY).
Qed.

Theorem interval_rel_strict_less_2_correct : interval_rel_strict_less_2_spec.
Proof.
intros prec emax Hp0 He nan_opp xl0 xl1 xu0 xu1 yl0 yl1 yu0 yu1 CX CY.
assert (Hp1 : (1 <= prec)%Z) by (generalize Hp0; unfold Prec_gt_0; lia).
destruct (interval_2_parts prec emax _ _ _ _ CX) as [Cxl [Cxu [IX _]]].
destruct (interval_2_parts prec emax _ _ _ _ CY) as [Cyl [Cyu [IY _]]].
destruct (lead_tests prec emax _ _ Cxl) as [_ [_ [_ [Lxl _]]]].
destruct (lead_tests prec emax _ _ Cxu) as [_ [_ [_ [Lxu _]]]].
destruct (lead_tests prec emax _ _ Cyl) as [_ [_ [_ [Lyl _]]]].
destruct (lead_tests prec emax _ _ Cyu) as [_ [_ [_ [Lyu _]]]].
unfold IeeeModel.interval_rel_strict_less_2. cbv zeta.
rewrite (neg_pinf prec emax nan_opp), !(eq_xval prec emax). consts prec emax.
rewrite !Lxl, !Lxu, !Lyl, !Lyu.
rewrite (lt_2_2_ext prec emax Hp1 _ _ _ _ Cxl Cyl), (lt_2_2_ext prec emax Hp1 _ _ _ _ Cxu Cyu).
exact (xrel_strict_less _ _ _ _ IX IY).
Qed.

Theorem interval_rel_precedes_2_correct : interval_rel_precedes_2_spec.
Proof.
intros prec emax Hp0 He xl0 xl1 xu0 xu1 yl0 yl1 yu0 yu1 CX CY.
assert (Hp1 : (1 <= prec)%Z) by (generalize Hp0; unfold Prec_gt_0; lia).
destruct (interval_2_parts prec emax _ _ _ _ CX) as [Cxl [Cxu [IX _]]].
destruct (interval_2_parts prec emax _ _ _ _ CY) as [Cyl [Cyu [IY _]]].
unfold IeeeModel.interval_rel_precedes_2. cbv zeta.
rewrite (le_2_2_ext prec emax Hp1 _ _ _ _ Cxu Cyl).
exact (xrel_precedes _ _ _ _ IX IY).
Qed.

Theorem interval_rel_strict_precedes_2_correct : interval_rel_strict_precedes_2_spec.
Proof.
intros prec emax Hp0 He xl0 xl1 xu0 xu1 yl0 yl1 yu0 yu1 CX CY.
assert (Hp1 : (1 <= prec)%Z) by (generalize Hp0; unfold Prec_gt_0; lia).
destruct (interval_2_parts prec emax _ _ _ _ CX) as [Cxl [Cxu [IX _]]].
destruct (interval_2_parts prec emax _ _ _ _ CY) as [Cyl [Cyu [IY _]]].
destruct (lead_tests prec emax _ _ Cxl) as [_ [_ [_ [Lxl _]]]].
destruct (lead_tests prec emax _ _ Cyl) as [_ [_ [_ [Lyl _]]]].
unfold IeeeModel.interval_rel_strict_precedes_2. cbv zeta.
rewrite 2!(eq_xval prec emax). consts prec emax. rewrite Lxl, Lyl.
rewrite (lt_2_2_ext prec emax Hp1 _ _ _ _ Cxu Cyl).
exact (xrel_strict_precedes _ _ _ _ IX IY).
Qed.
