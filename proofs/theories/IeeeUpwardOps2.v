(* The operations that the two-limb kernels add to those of the round-up interval
   (docs/developer/design/upward-multi.md, "The operations of the IR" and "The two models"): the
   difference and the fused operations rounded upward, sub_ru, fma_ru and fms_ru of
   IeeeUpwardOperations.v, in the IEEE model on all values (finite numbers, signed zeros,
   infinities and NaN); the constant `const max`, cmax; and the upward chain.

   Notation as in IeeeUpwardOps.v: T is the format of IeeeOperations.v; Omega its largest
   number; xval a the extended real number a limb stands for; xadd, xmul and xfma IEEE 754's
   sum, product and fused multiply-add on extended real numbers (IeeeVocabulary.v: a NaN for a
   NaN operand, for inf - inf and for 0 * inf); xru the rounding up in the format with overflow
   (+infinity above Omega, -Omega below -Omega).

   What is proved, for all limbs a, b and c:
   - sub_ru_xval, fma_ru_xval, fms_ru_xval: the result stands for
     xru (xadd (xval a) (xopp (xval b))), xru (xfma (xval a) (xval b) (xval c)) and
     xru (xfma (xval a) (xval b) (xopp (xval c))): for finite operands the exact a - b, a b + c
     or a b - c rounded up once in the format with overflow, never -infinity (sub_ru_finite,
     fma_ru_finite, fms_ru_finite), from Flocq's Bminus_correct and Bfma_correct with mode_UP
     and their overflow case (binary_overflow: +infinity upward, -Omega downward); otherwise
     IEEE 754's operation on the values, an infinity or a NaN (sub_ru_nonfinite,
     fma_ru_nonfinite). fms_ru a b c is fma_ru a b (neg c) (fms_ru_fma);
   - sub_ru_nan_cases, fma_ru_nan_cases, fms_ru_nan_cases: the result is a NaN exactly when an
     operand is a NaN, or a - b is an infinity minus itself, or the product is a zero times an
     infinity, or an infinite product meets the infinity of the other sign (for fms_ru, of the
     same sign as c);
   - sub_ru_ninf, fma_ru_ninf, fms_ru_ninf: the result is -infinity exactly when IEEE 754's
     operation on the values is -infinity; so never for a - b with a not -infinity and b not
     +infinity (sub_ru_not_ninf), and never for a fused operation whose product is not
     -infinity and whose third operand does not bring one (fma_ru_not_ninf, fms_ru_not_ninf);
   - the constant: cmax is finite and its value is omega prec emax (cmax_finite, cmax_val,
     cmax_xval); and the test not(lt(abs(a), const max)) of the listings (the header's `big`):
     lt(abs(a), cmax) is true exactly for a finite a below Omega in magnitude (lt_abs_cmax),
     and false exactly for a NaN, an infinity, or +-Omega (big_cases);
   - the upward chain (upward-multi.md, "The two models"). upper_of z t says that the limb z is
     an upper bound of the real number t: xval z is at least t, so z is +infinity or a finite
     number at least t (upper_of_iff), never a NaN (upper_of_not_nan) nor -infinity
     (upper_of_not_ninf), and an upper bound of every smaller real (upper_of_le). The common
     form: a limb that stands for xru (XFin t) is not a NaN and is an upper bound of t
     (upward_chain). One lemma per operation: on finite operands, add_ru, sub_ru, mul_ru,
     fma_ru and fms_ru are never a NaN and their result is at least the exact value
     (add_ru_chain, sub_ru_chain, mul_ru_chain, fma_ru_chain, fms_ru_chain). And through an
     operand that is itself an upper bound, possibly +infinity: x + y is an upper bound of
     t1 + t2 when x and y are of t1 and t2 (add_ru_upper); x - y of t - y for a finite y
     (sub_ru_upper); a b + z of a b + t for finite a and b (fma_ru_upper).
   No hypothesis on the precision: every statement holds from precision 1. *)
From Stdlib Require Import Reals ZArith Bool Lia Lra Psatz.
From Flocq Require Import Core Binary.
From Kairn.Gen Require Import Model Statements IeeeStatements.
From Kairn Require Import IeeeBridge IeeeVocabulary IeeeOps IeeeExt IeeeDirected.
From Kairn Require Import IeeeUpwardVocabulary IeeeUpwardMax IeeeUpwardOps.
From Kairn Require IeeeOperations IeeeUpwardOperations.
Open Scope R_scope.

(** * Extended real numbers *)

Lemma xopp_nan_iff : forall v : xreal, xopp v = XNaN <-> v = XNaN.
Proof. intros [|[|]|r]; cbn; split; intros H; trivial; discriminate H. Qed.

Lemma xopp_inf_iff : forall (v : xreal) (s : bool), xopp v = XInf s <-> v = XInf (negb s).
Proof.
intros [|sv|r] s; cbn; split; intros H; try discriminate H.
- injection H. intros E. subst s. now rewrite negb_involutive.
- injection H. intros E. subst sv. now rewrite negb_involutive.
Qed.

Lemma xopp_inf_negb : forall (v : xreal) (s : bool), xopp v = XInf (negb s) <-> v = XInf s.
Proof. intros v s. rewrite xopp_inf_iff, negb_involutive. reflexivity. Qed.

(* IEEE 754's operations with an operand that is not a real number are not real numbers. *)
Lemma xopp_nonreal :
  forall v : xreal, (forall r : R, v <> XFin r) -> forall r : R, xopp v <> XFin r.
Proof. intros [|s|x] H r; cbn; try discriminate. elim (H x). reflexivity. Qed.

Lemma xadd_nonreal_l :
  forall v w : xreal, (forall r : R, v <> XFin r) -> forall r : R, xadd v w <> XFin r.
Proof.
intros [|[|]|x] [|[|]|y] H r; cbn; try discriminate.
elim (H x). reflexivity.
Qed.

Lemma xadd_nonreal_r :
  forall v w : xreal, (forall r : R, w <> XFin r) -> forall r : R, xadd v w <> XFin r.
Proof.
intros [|[|]|x] [|[|]|y] H r; cbn; try discriminate.
elim (H y). reflexivity.
Qed.

(* t is at most an extended real number v: v is +infinity or a real at least t. *)
Lemma xle_fin_iff :
  forall (t : R) (v : xreal),
  xle (XFin t) v = true <-> v = XInf false \/ exists r : R, v = XFin r /\ t <= r.
Proof.
intros t [|[|]|r]; cbn.
- split; [intros K; discriminate K|intros [K|[r [K _]]]; discriminate K].
- split; [intros K; discriminate K|intros [K|[r [K _]]]; discriminate K].
- split; [intros _; now left|intros _; reflexivity].
- destruct (Rle_bool_spec t r) as [L|L]; split.
  + intros _. right. exists r. split; [reflexivity|exact L].
  + intros _. reflexivity.
  + intros K. discriminate K.
  + intros [K|[q [K M]]]; [discriminate K|]. injection K. intros E. subst q. exfalso. lra.
Qed.

Section IeeeUpwardOps2.
Variable prec emax : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.
Context {prec_lt_emax_ : BinarySingleNaN.Prec_lt_emax prec emax}.

Notation float := (binary_float prec emax).
Notation nan_of := {x : float | is_nan prec emax x = true}.
Variable nan_plus : float -> float -> nan_of.
Variable nan_mult : float -> float -> nan_of.
Variable nan_minus : float -> float -> nan_of.
Variable nan_opp : float -> nan_of.
Variable nan_fma : float -> float -> float -> nan_of.
Variable nan_abs : float -> nan_of.

Notation emin := (3 - emax - prec)%Z.
Notation fexp := (FLT_exp emin prec).
Notation fin x := (is_finite prec emax x = true).
Notation b2r := (B2R prec emax).
Notation xv := (@xval prec emax).
Notation Om := (Omega prec emax).
Notation ninf := (infinity prec emax true).
Notation pinf := (infinity prec emax false).
Notation add_ru := (IeeeUpwardOperations.add_ru prec emax nan_plus).
Notation mul_ru := (IeeeUpwardOperations.mul_ru prec emax nan_mult).
Notation sub_ru := (IeeeUpwardOperations.sub_ru prec emax nan_minus).
Notation fma_ru := (IeeeUpwardOperations.fma_ru prec emax nan_fma).
Notation fms_ru := (IeeeUpwardOperations.fms_ru prec emax nan_opp nan_fma).
Notation cmax := (IeeeUpwardOperations.cmax prec emax).
Notation fneg := (IeeeOperations.neg prec emax nan_opp).
Notation fabs := (IeeeOperations.abs prec emax nan_abs).
Notation flt := (IeeeOperations.lt prec emax).

(* A limb that is not finite does not stand for a real number. *)
Lemma xval_nonreal :
  forall a : float, is_finite prec emax a = false -> forall r : R, xv a <> XFin r.
Proof.
intros a F r K. destruct (upward_xval_real prec emax a r K) as [Fa _].
unfold finite in Fa. congruence.
Qed.

(* A NaN is not finite. *)
Lemma upward_nan_finite : forall a : float, nan a -> finite a -> False.
Proof. intros [s|s|s pl H|s m e H] N F; unfold nan, finite in *; simpl in *; discriminate. Qed.

(** * The difference *)

Lemma sub_ru_finite :
  forall a b : float, fin a -> fin b ->
  xv (sub_ru a b) = xru prec emax (XFin (b2r a - b2r b)).
Proof.
intros a b Fa Fb.
generalize (Bminus_correct prec emax prec_gt_0_ prec_lt_emax_ nan_minus BinarySingleNaN.mode_UP
              a b Fa Fb).
change (Bminus prec emax prec_gt_0_ prec_lt_emax_ nan_minus BinarySingleNaN.mode_UP a b)
  with (sub_ru a b).
change (round radix2 (SpecFloat.fexp prec emax)
          (BinarySingleNaN.round_mode BinarySingleNaN.mode_UP) (b2r a - b2r b))
  with (RU emin prec (b2r a - b2r b)).
intros H. apply (ru_result_xval prec emax).
- intros In. rewrite (Rlt_bool_true _ _ In) in H. destruct H as [E [F _]]. now split.
- intros Out. rewrite (Rlt_bool_false _ _ Out) in H. destruct H as [E S].
  rewrite E. f_equal. assert (N0 := ru_overflow_nonzero prec emax _ Out).
  destruct (Rlt_bool_spec (b2r a - b2r b) 0) as [Neg|Pos].
  + destruct (Bsign prec emax a) eqn:Sa; [reflexivity|exfalso].
    assert (Sb : Bsign prec emax b = true) by (destruct (Bsign prec emax b); easy).
    generalize (sign_false_nonneg prec emax a Fa Sa) (sign_true_nonpos prec emax b Fb Sb). lra.
  + destruct (Bsign prec emax a) eqn:Sa; [exfalso|reflexivity].
    assert (Sb : Bsign prec emax b = false) by (destruct (Bsign prec emax b); easy).
    generalize (sign_true_nonpos prec emax a Fa Sa) (sign_false_nonneg prec emax b Fb Sb).
    intros A B. apply N0. lra.
Qed.

Lemma sub_ru_nonfinite :
  forall a b : float,
  is_finite prec emax a = false \/ is_finite prec emax b = false ->
  xv (sub_ru a b) = xadd (xv a) (xopp (xv b)).
Proof.
intros [sa|sa|sa pa Ha|sa ma ea Ha] [sb|sb|sb pb Hb|sb mb eb Hb] [H|H];
  try discriminate H;
  repeat match goal with s : bool |- _ => destruct s end;
  reflexivity.
Qed.

(* The difference rounded up, for all operands: the rounding up, in the format with overflow,
   of IEEE 754's difference of the values. *)
Theorem sub_ru_xval :
  forall a b : float, xv (sub_ru a b) = xru prec emax (xadd (xv a) (xopp (xv b))).
Proof.
intros a b.
destruct (finite_dec prec emax a) as [Fa|Fa]; [destruct (finite_dec prec emax b) as [Fb|Fb]|].
- rewrite (xval_fin prec emax a Fa), (xval_fin prec emax b Fb).
  exact (sub_ru_finite a b Fa Fb).
- rewrite (xru_nonreal prec emax _ (xadd_nonreal_r _ _ (xopp_nonreal _ (xval_nonreal b Fb)))).
  apply sub_ru_nonfinite. now right.
- rewrite (xru_nonreal prec emax _ (xadd_nonreal_l _ _ (xval_nonreal a Fa))).
  apply sub_ru_nonfinite. now left.
Qed.

(** * The fused operations *)

Lemma fma_ru_finite :
  forall a b c : float, fin a -> fin b -> fin c ->
  xv (fma_ru a b c) = xru prec emax (XFin (b2r a * b2r b + b2r c)).
Proof.
intros a b c Fa Fb Fc.
generalize (Bfma_correct prec emax prec_gt_0_ prec_lt_emax_ nan_fma BinarySingleNaN.mode_UP
              a b c Fa Fb Fc).
intros H. cbv zeta in H.
change (Bfma prec emax prec_gt_0_ prec_lt_emax_ nan_fma BinarySingleNaN.mode_UP a b c)
  with (fma_ru a b c) in H.
change (round radix2 (SpecFloat.fexp prec emax)
          (BinarySingleNaN.round_mode BinarySingleNaN.mode_UP) (b2r a * b2r b + b2r c))
  with (RU emin prec (b2r a * b2r b + b2r c)) in H.
apply (ru_result_xval prec emax).
- intros In. rewrite (Rlt_bool_true _ _ In) in H. destruct H as [E [F _]]. now split.
- intros Out. rewrite (Rlt_bool_false _ _ Out) in H. exact H.
Qed.

Lemma fma_ru_nonfinite :
  forall a b c : float,
  is_finite prec emax a = false \/ is_finite prec emax b = false \/
  is_finite prec emax c = false ->
  xv (fma_ru a b c) = xfma (xv a) (xv b) (xv c).
Proof.
intros [sa|sa|sa pa Ha|sa ma ea Ha] [sb|sb|sb pb Hb|sb mb eb Hb]
       [sc|sc|sc pc Hc|sc mc ec Hc] H;
  try (exfalso; destruct H as [H|[H|H]]; discriminate H);
  rewrite ?(xval_zero prec emax), ?(xval_inf prec emax), ?(xval_nan_constr prec emax);
  try (destruct (xval_finite_nonzero prec emax sa ma ea Ha) as [ra [Ea [Za Sa]]]; rewrite Ea);
  try (destruct (xval_finite_nonzero prec emax sb mb eb Hb) as [rb [Eb [Zb Sb]]]; rewrite Eb);
  try (destruct (xval_finite_nonzero prec emax sc mc ec Hc) as [rc [Ec [Zc Sc]]]; rewrite Ec);
  unfold xfma; cbn [xmul]; rewrite ?Req_bool_0_0;
  try rewrite Za; try rewrite Zb; try rewrite Sa; try rewrite Sb;
  cbn [xadd];
  repeat match goal with s : bool |- _ => destruct s end;
  reflexivity.
Qed.

(* IEEE 754's fused operation with an operand that is not finite is not a real number. *)
Lemma xfma_nonfinite :
  forall a b c : float,
  is_finite prec emax a = false \/ is_finite prec emax b = false \/
  is_finite prec emax c = false ->
  forall r : R, xfma (xv a) (xv b) (xv c) <> XFin r.
Proof.
intros a b c [H|[H|H]]; unfold xfma.
- apply xadd_nonreal_l. exact (xmul_nonfinite prec emax a b (or_introl H)).
- apply xadd_nonreal_l. exact (xmul_nonfinite prec emax a b (or_intror H)).
- apply xadd_nonreal_r. exact (xval_nonreal c H).
Qed.

(* The fused multiply-add rounded up, for all operands: the rounding up, in the format with
   overflow, of IEEE 754's a b + c on the values. *)
Theorem fma_ru_xval :
  forall a b c : float, xv (fma_ru a b c) = xru prec emax (xfma (xv a) (xv b) (xv c)).
Proof.
intros a b c.
destruct (finite_dec prec emax a) as [Fa|Fa];
  [destruct (finite_dec prec emax b) as [Fb|Fb];
   [destruct (finite_dec prec emax c) as [Fc|Fc]|]|].
- rewrite (xval_fin prec emax a Fa), (xval_fin prec emax b Fb), (xval_fin prec emax c Fc).
  exact (fma_ru_finite a b c Fa Fb Fc).
- rewrite (xru_nonreal prec emax _ (xfma_nonfinite a b c (or_intror (or_intror Fc)))).
  apply fma_ru_nonfinite. now right; right.
- rewrite (xru_nonreal prec emax _ (xfma_nonfinite a b c (or_intror (or_introl Fb)))).
  apply fma_ru_nonfinite. now right; left.
- rewrite (xru_nonreal prec emax _ (xfma_nonfinite a b c (or_introl Fa))).
  apply fma_ru_nonfinite. now left.
Qed.

(* a b - c is the fused operation on the exact negation of c. *)
Lemma fms_ru_fma : forall a b c : float, fms_ru a b c = fma_ru a b (fneg c).
Proof. intros a b c. reflexivity. Qed.

Theorem fms_ru_xval :
  forall a b c : float, xv (fms_ru a b c) = xru prec emax (xfma (xv a) (xv b) (xopp (xv c))).
Proof.
intros a b c. rewrite fms_ru_fma, fma_ru_xval, (xval_neg prec emax nan_opp). reflexivity.
Qed.

Lemma fms_ru_finite :
  forall a b c : float, fin a -> fin b -> fin c ->
  xv (fms_ru a b c) = xru prec emax (XFin (b2r a * b2r b - b2r c)).
Proof.
intros a b c Fa Fb Fc.
rewrite fms_ru_xval, (xval_fin prec emax a Fa), (xval_fin prec emax b Fb),
  (xval_fin prec emax c Fc).
reflexivity.
Qed.

(** * The NaN cases *)

(* The difference is a NaN exactly when an operand is, or the operands are the same
   infinity. *)
Theorem sub_ru_nan_cases :
  forall a b : float,
  nan (sub_ru a b) <->
  nan a \/ nan b \/ (exists s : bool, a = infinity prec emax s /\ b = infinity prec emax s).
Proof.
intros a b.
rewrite <- (upward_xval_nan prec emax), sub_ru_xval, (xru_nan prec emax), xadd_nan_iff.
rewrite xopp_nan_iff, 2!(upward_xval_nan prec emax).
split; intros [H|[H|[s [H K]]]]; auto; right; right; exists s.
- apply (proj1 (xopp_inf_negb _ _)) in K.
  split; now apply (upward_xval_inf prec emax).
- split; [now apply (upward_xval_inf prec emax)|].
  apply (proj2 (xopp_inf_negb _ _)). now apply (upward_xval_inf prec emax).
Qed.

(* The fused operation is a NaN exactly when an operand is, or the product is a zero times an
   infinity, or the product is an infinity and c the infinity of the other sign. *)
Theorem fma_ru_nan_cases :
  forall a b c : float,
  nan (fma_ru a b c) <->
  nan a \/ nan b \/ nan c \/ (zero a /\ exists s : bool, b = infinity prec emax s) \/
  ((exists s : bool, a = infinity prec emax s) /\ zero b) \/
  (exists s : bool, xmul (xv a) (xv b) = XInf s /\ c = infinity prec emax (negb s)).
Proof.
intros a b c.
rewrite <- (upward_xval_nan prec emax), fma_ru_xval, (xru_nan prec emax).
unfold xfma. rewrite xadd_nan_iff, xmul_nan_iff.
rewrite 3!(upward_xval_nan prec emax), 2!(xval_zero_iff prec emax),
  2!(xval_infinite_iff prec emax).
assert (E : (exists s : bool, xmul (xv a) (xv b) = XInf s /\ xv c = XInf (negb s)) <->
            (exists s : bool, xmul (xv a) (xv b) = XInf s /\ c = infinity prec emax (negb s))).
{ split; intros [s [H K]]; exists s; split; trivial; now apply (upward_xval_inf prec emax). }
rewrite E. tauto.
Qed.

(* For a b - c: c the infinity of the same sign as the product. *)
Theorem fms_ru_nan_cases :
  forall a b c : float,
  nan (fms_ru a b c) <->
  nan a \/ nan b \/ nan c \/ (zero a /\ exists s : bool, b = infinity prec emax s) \/
  ((exists s : bool, a = infinity prec emax s) /\ zero b) \/
  (exists s : bool, xmul (xv a) (xv b) = XInf s /\ c = infinity prec emax s).
Proof.
intros a b c.
rewrite <- (upward_xval_nan prec emax), fms_ru_xval, (xru_nan prec emax).
unfold xfma. rewrite xadd_nan_iff, xmul_nan_iff, xopp_nan_iff.
rewrite 3!(upward_xval_nan prec emax), 2!(xval_zero_iff prec emax),
  2!(xval_infinite_iff prec emax).
assert (E : (exists s : bool, xmul (xv a) (xv b) = XInf s /\ xopp (xv c) = XInf (negb s)) <->
            (exists s : bool, xmul (xv a) (xv b) = XInf s /\ c = infinity prec emax s)).
{ split; intros [s [H K]]; exists s; split; trivial.
  - apply (proj1 (xopp_inf_negb _ _)) in K. now apply (upward_xval_inf prec emax).
  - apply (proj2 (xopp_inf_negb _ _)). now apply (upward_xval_inf prec emax). }
rewrite E. tauto.
Qed.

(** * -infinity *)

Theorem sub_ru_ninf :
  forall a b : float, sub_ru a b = ninf <-> xadd (xv a) (xopp (xv b)) = XInf true.
Proof.
intros a b. rewrite <- (upward_xval_inf prec emax), sub_ru_xval. apply (xru_ninf prec emax).
Qed.

Theorem fma_ru_ninf :
  forall a b c : float, fma_ru a b c = ninf <-> xfma (xv a) (xv b) (xv c) = XInf true.
Proof.
intros a b c. rewrite <- (upward_xval_inf prec emax), fma_ru_xval. apply (xru_ninf prec emax).
Qed.

Theorem fms_ru_ninf :
  forall a b c : float, fms_ru a b c = ninf <-> xfma (xv a) (xv b) (xopp (xv c)) = XInf true.
Proof.
intros a b c. rewrite <- (upward_xval_inf prec emax), fms_ru_xval. apply (xru_ninf prec emax).
Qed.

(* a - b is never -infinity when a is not -infinity and b not +infinity. *)
Corollary sub_ru_not_ninf : forall a b : float, a <> ninf -> b <> pinf -> sub_ru a b <> ninf.
Proof.
intros a b Ha Hb E. apply sub_ru_ninf in E.
destruct (xadd_ninf _ _ E) as [K|K].
- apply (upward_xval_inf prec emax) in K. exact (Ha K).
- apply (proj1 (xopp_inf_iff _ _)) in K. apply (upward_xval_inf prec emax) in K. exact (Hb K).
Qed.

(* A fused operation is never -infinity when the product is not -infinity and the third
   operand brings none. *)
Corollary fma_ru_not_ninf :
  forall a b c : float, xmul (xv a) (xv b) <> XInf true -> c <> ninf -> fma_ru a b c <> ninf.
Proof.
intros a b c Hp Hc E. apply fma_ru_ninf in E. unfold xfma in E.
destruct (xadd_ninf _ _ E) as [K|K].
- exact (Hp K).
- apply (upward_xval_inf prec emax) in K. exact (Hc K).
Qed.

Corollary fms_ru_not_ninf :
  forall a b c : float, xmul (xv a) (xv b) <> XInf true -> c <> pinf -> fms_ru a b c <> ninf.
Proof.
intros a b c Hp Hc E. apply fms_ru_ninf in E. unfold xfma in E.
destruct (xadd_ninf _ _ E) as [K|K].
- exact (Hp K).
- apply (proj1 (xopp_inf_iff _ _)) in K. apply (upward_xval_inf prec emax) in K. exact (Hc K).
Qed.

(** * The constant Omega *)

Lemma cmax_finite : finite cmax.
Proof. reflexivity. Qed.

Lemma cmax_val : val cmax = omega prec emax.
Proof.
unfold val, IeeeUpwardOperations.cmax. change (omega prec emax) with Om.
rewrite <- (max_float_value prec emax). reflexivity.
Qed.

Lemma cmax_xval : xv cmax = XFin (omega prec emax).
Proof. rewrite (xval_fin prec emax cmax cmax_finite). f_equal. exact cmax_val. Qed.

(* lt(abs(a), const max): a finite a below Omega in magnitude. *)
Theorem lt_abs_cmax :
  forall a : float, flt (fabs a) cmax = true <-> finite a /\ Rabs (val a) < omega prec emax.
Proof.
intros a. rewrite (lt_xval prec emax), (xval_abs prec emax nan_abs), cmax_xval.
destruct (upward_xval_cases prec emax a) as [[N V]|[[s [E V]]|[F V]]]; rewrite V;
  cbn [xabs xlt].
- split; [intros K; discriminate K|]. intros [F _]. exfalso. exact (upward_nan_finite a N F).
- split; [intros K; discriminate K|]. intros [F _]. subst a. unfold finite in F. discriminate F.
- destruct (Rlt_bool_spec (Rabs (val a)) (omega prec emax)) as [L|L]; split; intros K.
  + now split.
  + reflexivity.
  + discriminate K.
  + destruct K as [_ K]. exfalso. lra.
Qed.

(* not(lt(abs(a), const max)), the header's `big`: a NaN, an infinity, or +-Omega. *)
Theorem big_cases :
  forall a : float,
  flt (fabs a) cmax = false <->
  nan a \/ (exists s : bool, a = infinity prec emax s) \/
  (finite a /\ Rabs (val a) = omega prec emax).
Proof.
intros a. destruct (flt (fabs a) cmax) eqn:L.
- apply lt_abs_cmax in L. destruct L as [F Lt].
  split; [intros K; discriminate K|]. intros [N|[[s E]|[_ K]]].
  + exfalso. exact (upward_nan_finite a N F).
  + subst a. unfold finite in F. discriminate F.
  + exfalso. lra.
- split; [intros _|intros _; reflexivity].
  destruct (upward_xval_cases prec emax a) as [[N _]|[[s [E _]]|[F _]]].
  + now left.
  + right. left. now exists s.
  + right. right. split; [exact F|].
    assert (B := b2r_Omega prec emax a). apply Rabs_le in B.
    apply Rle_antisym; [exact B|].
    apply Rnot_lt_le. intros K.
    assert (T : flt (fabs a) cmax = true) by (apply lt_abs_cmax; now split).
    rewrite L in T. discriminate T.
Qed.

(** * The upward chain *)

(* z is an upper bound of the real number t: xval z is at least t. *)
Definition upper_of (z : float) (t : R) : Prop := xle (XFin t) (xv z) = true.

Lemma upper_of_iff :
  forall (z : float) (t : R), upper_of z t <-> z = pinf \/ (finite z /\ t <= val z).
Proof.
intros z t. unfold upper_of. rewrite xle_fin_iff, (upward_xval_inf prec emax). split.
- intros [E|[r [E L]]]; [now left|right].
  destruct (upward_xval_real prec emax z r E) as [F V]. split; [exact F|]. now rewrite V.
- intros [E|[F L]]; [now left|right]. exists (val z). split; [|exact L].
  now apply (upward_xval_finite prec emax).
Qed.

Lemma upper_of_not_nan : forall (z : float) (t : R), upper_of z t -> ~ nan z.
Proof.
intros z t H N. unfold upper_of in H.
rewrite (proj2 (upward_xval_nan prec emax z) N) in H. cbn in H. discriminate H.
Qed.

Lemma upper_of_not_ninf : forall (z : float) (t : R), upper_of z t -> z <> ninf.
Proof. intros z t H E. subst z. unfold upper_of in H. cbn in H. discriminate H. Qed.

Lemma upper_of_le : forall (z : float) (t t' : R), upper_of z t -> t' <= t -> upper_of z t'.
Proof.
intros z t t' H L. apply upper_of_iff in H. apply upper_of_iff.
destruct H as [E|[F K]]; [now left|right]. split; [exact F|lra].
Qed.

Lemma upper_of_pinf : forall t : R, upper_of pinf t.
Proof. intros t. reflexivity. Qed.

(* The common form: a limb that stands for the rounding up of t is not a NaN and is an upper
   bound of t (an overflow is +infinity or -Omega, both above t). *)
Theorem upward_chain :
  forall (z : float) (t : R), xv z = xru prec emax (XFin t) -> ~ nan z /\ upper_of z t.
Proof.
intros z t E.
assert (U : upper_of z t).
{ unfold upper_of. rewrite E, (xru_real prec emax).
  destruct (Rlt_bool_spec Om t) as [A|A]; [reflexivity|].
  destruct (Rlt_bool_spec t (- Om)) as [B|B]; cbn [xle].
  - apply Rle_bool_true. lra.
  - apply Rle_bool_true. unfold RU. destruct (round_UP_pt radix2 fexp t) as [_ [G _]].
    exact G. }
split; [exact (upper_of_not_nan z t U)|exact U].
Qed.

(* One lemma per operation: on finite operands, never a NaN and at least the exact value. *)
Theorem add_ru_chain :
  forall a b : float, finite a -> finite b ->
  ~ nan (add_ru a b) /\ upper_of (add_ru a b) (val a + val b).
Proof.
intros a b Fa Fb. apply upward_chain. exact (add_ru_finite prec emax nan_plus a b Fa Fb).
Qed.

Theorem sub_ru_chain :
  forall a b : float, finite a -> finite b ->
  ~ nan (sub_ru a b) /\ upper_of (sub_ru a b) (val a - val b).
Proof. intros a b Fa Fb. apply upward_chain. exact (sub_ru_finite a b Fa Fb). Qed.

Theorem mul_ru_chain :
  forall a b : float, finite a -> finite b ->
  ~ nan (mul_ru a b) /\ upper_of (mul_ru a b) (val a * val b).
Proof.
intros a b Fa Fb. apply upward_chain. exact (mul_ru_finite prec emax nan_mult a b Fa Fb).
Qed.

Theorem fma_ru_chain :
  forall a b c : float, finite a -> finite b -> finite c ->
  ~ nan (fma_ru a b c) /\ upper_of (fma_ru a b c) (val a * val b + val c).
Proof. intros a b c Fa Fb Fc. apply upward_chain. exact (fma_ru_finite a b c Fa Fb Fc). Qed.

Theorem fms_ru_chain :
  forall a b c : float, finite a -> finite b -> finite c ->
  ~ nan (fms_ru a b c) /\ upper_of (fms_ru a b c) (val a * val b - val c).
Proof. intros a b c Fa Fb Fc. apply upward_chain. exact (fms_ru_finite a b c Fa Fb Fc). Qed.

(* Through an operand that is itself an upper bound, possibly +infinity. *)
Theorem add_ru_upper :
  forall (x y : float) (t1 t2 : R),
  upper_of x t1 -> upper_of y t2 -> upper_of (add_ru x y) (t1 + t2).
Proof.
intros x y t1 t2 Hx Hy. apply upper_of_iff in Hx. apply upper_of_iff in Hy.
destruct Hx as [Ex|[Fx Lx]].
- subst x. apply upper_of_iff. left. apply (upward_xval_inf prec emax).
  rewrite (add_ru_xval prec emax nan_plus).
  destruct Hy as [Ey|[Fy _]]; [subst y; reflexivity|].
  rewrite (upward_xval_finite prec emax y Fy). reflexivity.
- destruct Hy as [Ey|[Fy Ly]].
  + subst y. apply upper_of_iff. left. apply (upward_xval_inf prec emax).
    rewrite (add_ru_xval prec emax nan_plus), (upward_xval_finite prec emax x Fx).
    reflexivity.
  + apply (upper_of_le _ (val x + val y)); [|lra].
    exact (proj2 (add_ru_chain x y Fx Fy)).
Qed.

Theorem sub_ru_upper :
  forall (x y : float) (t : R),
  upper_of x t -> finite y -> upper_of (sub_ru x y) (t - val y).
Proof.
intros x y t Hx Fy. apply upper_of_iff in Hx. destruct Hx as [Ex|[Fx Lx]].
- subst x. apply upper_of_iff. left. apply (upward_xval_inf prec emax).
  rewrite sub_ru_xval, (upward_xval_finite prec emax y Fy). reflexivity.
- apply (upper_of_le _ (val x - val y)); [|lra].
  exact (proj2 (sub_ru_chain x y Fx Fy)).
Qed.

Theorem fma_ru_upper :
  forall (a b z : float) (t : R),
  finite a -> finite b -> upper_of z t -> upper_of (fma_ru a b z) (val a * val b + t).
Proof.
intros a b z t Fa Fb Hz. apply upper_of_iff in Hz. destruct Hz as [Ez|[Fz Lz]].
- subst z. apply upper_of_iff. left. apply (upward_xval_inf prec emax).
  rewrite fma_ru_xval, (upward_xval_finite prec emax a Fa), (upward_xval_finite prec emax b Fb).
  reflexivity.
- apply (upper_of_le _ (val a * val b + val z)); [|lra].
  exact (proj2 (fma_ru_chain a b z Fa Fb Fz)).
Qed.

End IeeeUpwardOps2.

Arguments upper_of {prec emax} z t.
