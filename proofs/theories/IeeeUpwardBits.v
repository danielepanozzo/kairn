(* The tests of the sign and of equality of the two-limb kernels, le0, lt0 and same
   (docs/developer/design/upward-multi.md, "The minimum and the tests of bits"): their machine
   forms have the properties sign_ok and same_ok of IeeeUpwardOperations.v, and what every
   function with the property answers.

   What is proved, for all limbs, signed zeros, infinities and NaN included:
   - sign_ok of the four instances: le0_cmp_ok and lt0_cmp_ok, the IEEE comparisons with zero
     (x86's CMPLEPD and CMPLTPD with +0, the two-number form's a <= 0 and a < 0), and
     le0_bits_ok and lt0_bits_ok, arm64's integer tests of the bits (CMLE #0 and CMLT #0 of the
     64 bits read as a signed integer);
   - what each instance answers on a zero of either sign and on a NaN, as the table of
     IeeeUpwardOperations.v says: le0_cmp_zero, le0_cmp_nan, lt0_cmp_zero, lt0_cmp_nan,
     le0_bits_zero, le0_bits_nan, lt0_bits_zero, lt0_bits_nan; and the IEEE comparisons on every
     value (le0_cmp_xval, lt0_cmp_xval);
   - for every s with sign_ok and every a that is not a NaN: s a = true means a <= 0 and
     s a = false means a >= 0, as extended real numbers (sign_ok_cases), which is what a
     kernel's case split on the sign needs: on a zero both hold, whichever answer s gives;
   - same_ok of the two instances: same_cmp_ok, the IEEE comparison (x86's CMPEQPD, the
     two-number form's a == b), and same_bits_ok, arm64's test of equal bits (CMEQ), which is
     the equality of the data (same_bits_eq);
   - what each answers on zeros and NaNs: same_cmp_zeros (true on two zeros whatever their
     signs), same_cmp_nan_l, same_cmp_nan_r (false on a NaN), same_bits_zeros (true exactly when
     the signs agree), same_bits_refl (true on two equal NaNs); and the IEEE comparison on
     every value (same_cmp_xval);
   - same_refl_ok of the two instances: same_cmp_refl_ok and same_bits_refl_ok, true on one
     operand twice that is not a NaN, a zero included, the property the statement of the
     product of the functions on arrays assumes besides same_ok;
   - for every q with same_ok and two operands that are not NaN: q a b = true means equal
     values, and q a b = false means different values or two zeros (same_ok_cases).

   So a statement of a kernel that holds for every s with sign_ok and every q with same_ok
   holds for the IEEE comparisons and for the tests of bits: the bit tests and the comparisons
   differ only on zeros and NaNs, where the property leaves the answer free.

   The proofs. A comparison of limbs is the comparison of their extended real numbers
   (le_xval, lt_xval, eq_xval, IeeeExt.v); the tests of bits read the sign of Bsign, and a
   finite number that is not zero has the sign of its value (xval_finite_nonzero,
   IeeeUpwardOps.v). *)
From Stdlib Require Import Reals ZArith Bool Lia Lra.
From Flocq Require Import Core Binary.
From Kairn.Gen Require Import Model Statements IeeeStatements.
From Kairn Require Import IeeeVocabulary IeeeExt.
From Kairn Require Import IeeeUpwardVocabulary IeeeUpwardMax IeeeUpwardOps.
From Kairn Require IeeeOperations IeeeUpwardOperations.
Open Scope R_scope.

(** * Extended real numbers *)

(* Away from zero and NaN, a <= 0 and a < 0 agree. *)
Lemma upward_xle_xlt_0 :
  forall v : xreal, v <> XNaN -> v <> XFin 0 -> xle v (XFin 0) = xlt v (XFin 0).
Proof.
intros [|[|]|r] N Nz; cbn; trivial.
destruct (Rle_bool_spec r 0) as [A|A]; destruct (Rlt_bool_spec r 0) as [B|B]; trivial.
- exfalso. apply Nz. f_equal. lra.
- exfalso. lra.
Qed.

(* xeq is the equality of extended real numbers that are not NaN. *)
Lemma upward_xeq_iff :
  forall v w : xreal, v <> XNaN -> w <> XNaN -> (xeq v w = true <-> v = w).
Proof.
intros [|sv|x] [|sw|y] Nv Nw; try (now elim Nv); try (now elim Nw); cbn.
- split; intros H.
  + apply Bool.eqb_prop in H. now subst.
  + injection H. intros E. subst. apply Bool.eqb_reflx.
- split; intros H; discriminate H.
- split; intros H; discriminate H.
- destruct (Req_bool_spec x y) as [E|E]; split; intros H; try discriminate H.
  + now subst.
  + reflexivity.
  + injection H. intros K. now elim E.
Qed.

Section IeeeUpwardBits.
Variable prec emax : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.
Context {prec_lt_emax_ : BinarySingleNaN.Prec_lt_emax prec emax}.

Notation float := (binary_float prec emax).
Notation xv := (@xval prec emax).
Notation sign_ok := (IeeeUpwardOperations.sign_ok prec emax).
Notation same_ok := (IeeeUpwardOperations.same_ok prec emax).
Notation le0_cmp := (IeeeUpwardOperations.le0_cmp prec emax).
Notation lt0_cmp := (IeeeUpwardOperations.lt0_cmp prec emax).
Notation le0_bits := (IeeeUpwardOperations.le0_bits prec emax).
Notation lt0_bits := (IeeeUpwardOperations.lt0_bits prec emax).
Notation same_cmp := (IeeeUpwardOperations.same_cmp prec emax).
Notation same_bits := (IeeeUpwardOperations.same_bits prec emax).

(* A limb that is neither a NaN nor a zero: an infinity, or a finite number whose value is not
   zero and has the limb's sign. *)
Lemma upward_nonzero_cases :
  forall a : float, ~ nan a -> ~ zero a ->
  (exists s : bool, a = B754_infinity prec emax s /\ xv a = XInf s) \/
  (exists r : R, xv a = XFin r /\ r <> 0 /\ Rlt_bool r 0 = Bsign prec emax a).
Proof.
intros [s|s|s pl H|s m e H] Na Za.
- elim Za. now exists s.
- left. now exists s.
- now elim Na.
- right. destruct (xval_finite_nonzero prec emax s m e H) as [r [E [Zr S]]].
  exists r. split; [exact E|split; [|exact S]].
  intros K. subst r. rewrite Req_bool_0_0 in Zr. discriminate Zr.
Qed.

(** * The tests of the sign *)

(* The IEEE comparisons with zero, on every value. *)
Lemma le0_cmp_xval : forall a : float, le0_cmp a = xle (xv a) (XFin 0).
Proof.
intros a. unfold IeeeUpwardOperations.le0_cmp. rewrite le_xval. reflexivity.
Qed.

Lemma lt0_cmp_xval : forall a : float, lt0_cmp a = xlt (xv a) (XFin 0).
Proof.
intros a. unfold IeeeUpwardOperations.lt0_cmp. rewrite lt_xval. reflexivity.
Qed.

Theorem lt0_cmp_ok : sign_ok lt0_cmp.
Proof. intros a _ _. apply lt0_cmp_xval. Qed.

Theorem le0_cmp_ok : sign_ok le0_cmp.
Proof.
intros a Na Za. rewrite le0_cmp_xval. apply upward_xle_xlt_0.
- now apply upward_not_nan_xval.
- intros K. apply Za. now apply (xval_zero_iff prec emax).
Qed.

(* The tests of bits: the sign bit, and +0 for le0_bits. *)
Theorem lt0_bits_ok : sign_ok lt0_bits.
Proof.
intros a Na Za. destruct (upward_nonzero_cases a Na Za) as [[s [E V]]|[r [V [_ S]]]].
- subst a. rewrite V. now destruct s.
- rewrite V. cbn [xlt]. rewrite S. reflexivity.
Qed.

Theorem le0_bits_ok : sign_ok le0_bits.
Proof.
intros a Na Za.
assert (B : le0_bits a = lt0_bits a).
{ destruct a as [[|]|s|s pl H|s m e H]; try reflexivity. elim Za. now exists false. }
rewrite B. exact (lt0_bits_ok a Na Za).
Qed.

(* What each instance answers on a zero of either sign and on a NaN. *)
Lemma le0_cmp_zero : forall s : bool, le0_cmp (B754_zero prec emax s) = true.
Proof.
intros s. rewrite le0_cmp_xval. cbn. apply Rle_bool_true. apply Rle_refl.
Qed.

Lemma le0_cmp_nan : forall a : float, nan a -> le0_cmp a = false.
Proof.
intros a N. rewrite le0_cmp_xval, (proj2 (upward_xval_nan prec emax a) N). reflexivity.
Qed.

Lemma lt0_cmp_zero : forall s : bool, lt0_cmp (B754_zero prec emax s) = false.
Proof.
intros s. rewrite lt0_cmp_xval. cbn. apply Rlt_bool_false. apply Rle_refl.
Qed.

Lemma lt0_cmp_nan : forall a : float, nan a -> lt0_cmp a = false.
Proof.
intros a N. rewrite lt0_cmp_xval, (proj2 (upward_xval_nan prec emax a) N). reflexivity.
Qed.

Lemma le0_bits_zero : forall s : bool, le0_bits (B754_zero prec emax s) = true.
Proof. intros [|]; reflexivity. Qed.

Lemma le0_bits_nan : forall s pl H, le0_bits (B754_nan prec emax s pl H) = s.
Proof. intros s pl H. reflexivity. Qed.

Lemma lt0_bits_zero : forall s : bool, lt0_bits (B754_zero prec emax s) = s.
Proof. intros s. reflexivity. Qed.

Lemma lt0_bits_nan : forall s pl H, lt0_bits (B754_nan prec emax s pl H) = s.
Proof. intros s pl H. reflexivity. Qed.

(* What every test with the property says of an operand that is not a NaN: true means at most
   zero, false at least zero. *)
Theorem sign_ok_cases :
  forall s : float -> bool, sign_ok s ->
  forall a : float, ~ nan a ->
  (s a = true -> xle (xv a) (XFin 0) = true) /\ (s a = false -> xle (XFin 0) (xv a) = true).
Proof.
intros s Hs a Na.
destruct (upward_zero_dec prec emax a) as [[z E]|Za].
- subst a. cbn. split; intros _; apply Rle_bool_true; apply Rle_refl.
- rewrite (Hs a Na Za).
  destruct (upward_nonzero_cases a Na Za) as [[t [_ V]]|[r [V [Z _]]]]; rewrite V.
  + destruct t; cbn; split; intros K; trivial; discriminate K.
  + cbn. destruct (Rlt_bool_spec r 0) as [L|L]; split; intros K; try discriminate K.
    * apply Rle_bool_true. lra.
    * apply Rle_bool_true. exact L.
Qed.

(** * The tests of equality *)

Lemma same_cmp_xval : forall a b : float, same_cmp a b = xeq (xv a) (xv b).
Proof. intros a b. unfold IeeeUpwardOperations.same_cmp. apply eq_xval. Qed.

Theorem same_cmp_ok : same_ok same_cmp.
Proof.
intros a b Na Nb.
assert (Ka := upward_not_nan_xval prec emax a Na).
assert (Kb := upward_not_nan_xval prec emax b Nb).
rewrite same_cmp_xval. split.
- intros H. exact (proj1 (upward_xeq_iff _ _ Ka Kb) H).
- intros E _. exact (proj2 (upward_xeq_iff _ _ Ka Kb) E).
Qed.

(* The same bits are the same datum: Flocq's binary_float has one object per datum. *)
Lemma same_bits_eq : forall a b : float, same_bits a b = true <-> a = b.
Proof.
intros a b. split.
- intros H. apply B2FF_inj.
  destruct a as [sa|sa|sa pa Ha|sa ma ea Ha]; destruct b as [sb|sb|sb pb Hb|sb mb eb Hb];
    cbn in H |- *; try discriminate H.
  + apply Bool.eqb_prop in H. now subst.
  + apply Bool.eqb_prop in H. now subst.
  + apply andb_prop in H. destruct H as [S P].
    apply Bool.eqb_prop in S. apply Pos.eqb_eq in P. now subst.
  + apply andb_prop in H. destruct H as [H E]. apply andb_prop in H. destruct H as [S M].
    apply Bool.eqb_prop in S. apply Pos.eqb_eq in M. apply Z.eqb_eq in E. now subst.
- intros E. subst b.
  destruct a as [sa|sa|sa pa Ha|sa ma ea Ha]; cbn;
    rewrite ?Bool.eqb_reflx, ?Pos.eqb_refl, ?Z.eqb_refl; reflexivity.
Qed.

Lemma same_bits_refl : forall a : float, same_bits a a = true.
Proof. intros a. now apply same_bits_eq. Qed.

(* Two numbers that are not NaN and not zeros, of the same extended real number, are the same
   datum. *)
Lemma upward_xval_inj :
  forall a b : float, ~ nan a -> ~ nan b -> ~ zero a -> xv a = xv b -> a = b.
Proof.
intros a b Na Nb Za E.
destruct (upward_nonzero_cases a Na Za) as [[s [Ea Va]]|[r [Va [Zr _]]]].
- subst a. rewrite Va in E. symmetry in E. apply (upward_xval_inf prec emax) in E.
  now subst b.
- rewrite Va in E. symmetry in E.
  destruct (upward_xval_real prec emax b r E) as [Fb Vb].
  destruct (upward_xval_real prec emax a r Va) as [Fa Ua].
  unfold finite in Fa, Fb. apply B2R_inj.
  + destruct a as [s|s|s pl H|s m e H]; try discriminate Fa; [|reflexivity].
    elim Za. now exists s.
  + destruct b as [s|s|s pl H|s m e H]; try discriminate Fb; [|reflexivity].
    exfalso. apply Zr. rewrite <- Vb. reflexivity.
  + unfold val in Ua, Vb. now rewrite Ua, Vb.
Qed.

Theorem same_bits_ok : same_ok same_bits.
Proof.
intros a b Na Nb. split.
- intros H. apply same_bits_eq in H. now subst b.
- intros E Za. apply same_bits_eq. exact (upward_xval_inj a b Na Nb Za E).
Qed.

(* What each answers on zeros and NaNs. *)
Lemma same_cmp_zeros :
  forall sa sb : bool, same_cmp (B754_zero prec emax sa) (B754_zero prec emax sb) = true.
Proof.
intros sa sb. rewrite same_cmp_xval. cbn. apply Req_bool_true. reflexivity.
Qed.

Lemma same_cmp_nan_l : forall a b : float, nan a -> same_cmp a b = false.
Proof.
intros a b N. rewrite same_cmp_xval, (proj2 (upward_xval_nan prec emax a) N). reflexivity.
Qed.

Lemma same_cmp_nan_r : forall a b : float, nan b -> same_cmp a b = false.
Proof.
intros a b N. rewrite same_cmp_xval, (proj2 (upward_xval_nan prec emax b) N).
destruct (xv a) as [|[|]|r]; reflexivity.
Qed.

Lemma same_bits_zeros :
  forall sa sb : bool,
  same_bits (B754_zero prec emax sa) (B754_zero prec emax sb) = Bool.eqb sa sb.
Proof. intros sa sb. reflexivity. Qed.

(* One operand twice that is not a NaN, a zero included: both answer true (same_refl_ok, which
   the statement of the product of the functions on arrays assumes besides same_ok). *)
Notation same_refl_ok := (IeeeUpwardOperations.same_refl_ok prec emax).

Theorem same_cmp_refl_ok : same_refl_ok same_cmp.
Proof.
intros a Na. rewrite same_cmp_xval.
apply (upward_xeq_iff _ _ (upward_not_nan_xval prec emax a Na) (upward_not_nan_xval prec emax a Na)).
reflexivity.
Qed.

Theorem same_bits_refl_ok : same_refl_ok same_bits.
Proof. intros a _. apply same_bits_refl. Qed.

(* What every test with the property says of two operands that are not NaN: true means equal
   values, false means different values or two zeros. *)
Theorem same_ok_cases :
  forall q : float -> float -> bool, same_ok q ->
  forall a b : float, ~ nan a -> ~ nan b ->
  (q a b = true -> xv a = xv b) /\ (q a b = false -> xv a <> xv b \/ (zero a /\ zero b)).
Proof.
intros q Hq a b Na Nb. destruct (Hq a b Na Nb) as [T F]. split; [exact T|].
intros K. destruct (upward_zero_dec prec emax a) as [Za|Za].
- destruct (upward_zero_dec prec emax b) as [Zb|Zb].
  + right. now split.
  + left. intros E. apply Zb. apply (xval_zero_iff prec emax).
    rewrite <- E. now apply (xval_zero_iff prec emax).
- left. intros E. rewrite (F E Za) in K. discriminate K.
Qed.

End IeeeUpwardBits.
