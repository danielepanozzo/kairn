(* The quotient of two intervals with bounds of one limb, in the IEEE model, on all values:
   interval_div_1 (stage S3 of docs/developer/design/operation-list-plan.md; the design is
   docs/developer/design/enclosure-divsqrt.md). Also here, because the square root of an interval
   (IeeeIntervalSqrt1.v) uses them: the claims I1 to I5 derived from the bounds of an exact range
   (result_of_range), and the exactness of a remainder above a threshold (exact_remainder).

   Notation: as IeeeInterval1.v. X = [a, b] and Y = [c, d] are the operands, as extended real
   numbers; the exact range of the quotient is the set of the x / y for x in X and y in Y with
   y <> 0 (IEEE 1788: the range of a function is over its domain, and x / 0 is outside it). It
   is qset a b c d below, which is the set of the generated statement. T is 2^(2 prec) eta.

   What is proved (interval_div_1_correct, the generated statement of
   proofs/gen/IeeeStatements.v), for canonical operands, from precision 2, in a format where
   2 prec < emax (format wide; double and float are):
     I1  the result Z is canonical;
     I2  Z is empty exactly when the exact range is: an operand empty, or Y = [0, 0];
     I3  x / y is a member of Z for every member x of X and every member y <> 0 of Y,
         unbounded operands included;
     I4  when the exact range is not empty, with lo and hi its lower and upper bounds as
         extended real numbers: the lower bound of Z is the rounding down of lo in the format
         with overflow or the number of the format before it, the upper bound the rounding up
         of hi or the number after it; and they are the two roundings when each finite bound of
         X is zero or at least T in magnitude (dividend_large);
     I5  Z is bounded exactly when the exact range is not empty and every member of it is at
         most Omega in magnitude (for every operand; the statement asks bounded operands).
   The whole line, a half-line and [0, 0] are among the results: they are the bounds of the
   exact range (a divisor that contains 0 makes the quotients unbounded on a side, or on both),
   so I4 covers them.

   The proofs.
   - One bound (div_low_spec, div_high_spec): the kernel's q = RN(n / d), r = RN(q d - n) by
     one fms, and the step outward when the sign of r says that q is beyond n / d, or when r is
     zero and the dividend is neither zero nor at least T. A nonzero r has the sign of q d - n,
     since rounding is monotone; r = 0 with |n| >= T means q d = n (exact_remainder: either the
     exponents of q and d add up to at least emin, and q d - n is a multiple of eta, which
     rounds to 0 only when it is 0, or |q d| < T / 2 and |q d - n| > T / 2 >= eta). So the
     output is the directed rounding of n / d in the format with overflow, or (only for a
     nonzero dividend below T) the number before or after it; an infinite operand gives the
     quotient of IEEE 754, since the remainder is then a NaN and fails every test.
   - The bounds of the exact range (range_lower_A, range_lower_B, range_lower_B0 for a divisor
     at least 0; the other cases by x / y = (-x) / (-y) = -((-x) / y)): when Y does not contain
     0 they are quotients of bounds, chosen by the signs as the kernel chooses them, with
     x / infinity = 0; a divisor that has 0 at one end and the dividends on one side of 0 give a
     half-line; 0 inside Y with a nonzero member of X, or 0 strictly inside X with 0 in Y, give
     the whole line; X = [0, 0] gives [0, 0].
   - result_of_range turns "Z is empty when the range is, and otherwise its bounds are the
     directed roundings of the range's bounds or one step beyond, the step only below T" into
     I1 to I5. *)
From Stdlib Require Import Reals ZArith Bool Lia Lra Psatz Classical_Prop.
From Flocq Require Import Core Binary.
From Kairn.Gen Require Import Model Statements IeeeStatements.
From Kairn Require Import IeeeBridge IeeeVocabulary IeeeOps IeeeExt.
From Kairn Require Import IeeeDirected IeeeDirectedProd IeeeIntervalVocabulary IeeeInterval1.
From Kairn Require Import IeeeDivSqrtOps.
From Kairn Require IeeeOperations.
From Kairn.Gen Require IeeeModel.
Open Scope R_scope.

(** * Booleans of comparisons *)

Lemma Rlt_bool_false_inv : forall x y : R, Rlt_bool x y = false -> y <= x.
Proof. intros x y. destruct (Rlt_bool_spec x y) as [K|K]; intros H; [discriminate H|exact K]. Qed.

Lemma Rle_bool_false_inv : forall x y : R, Rle_bool x y = false -> y < x.
Proof. intros x y. destruct (Rle_bool_spec x y) as [K|K]; intros H; [discriminate H|exact K]. Qed.

Lemma Req_bool_true_inv : forall x y : R, Req_bool x y = true -> x = y.
Proof. intros x y. destruct (Req_bool_spec x y) as [K|K]; intros H; [exact K|discriminate H]. Qed.

Lemma Req_bool_false_inv : forall x y : R, Req_bool x y = false -> x <> y.
Proof. intros x y. destruct (Req_bool_spec x y) as [K|K]; intros H; [discriminate H|exact K]. Qed.

Lemma pos_of_nonneg : forall y : R, 0 <= y -> y <> 0 -> 0 < y.
Proof. intros y H Z. destruct (Rle_lt_or_eq_dec 0 y H) as [P|P]; [exact P|elim Z; now symmetry]. Qed.

Lemma neg_of_nonpos : forall y : R, y <= 0 -> y <> 0 -> y < 0.
Proof. intros y H Z. destruct (Rle_lt_or_eq_dec y 0 H) as [P|P]; [exact P|elim Z; exact P]. Qed.

Lemma div_le_of : forall x y t : R, 0 < y -> t * y <= x -> t <= x / y.
Proof.
intros x y t Y H. apply (Rmult_le_reg_r y); [exact Y|].
unfold Rdiv. rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra. exact H.
Qed.

Lemma div_lt_of : forall x y t : R, 0 < y -> x < t * y -> x / y < t.
Proof.
intros x y t Y H. apply (Rmult_lt_reg_r y); [exact Y|].
unfold Rdiv. rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra. exact H.
Qed.

(** * The extended quotient and the exact range of a quotient of intervals *)

(* The quotient of two extended real numbers, as IEEE 754 defines it for the operands that
   occur: x / infinity = 0, infinity / y the infinity of the sign of the product of the signs
   (for y <> 0), and a NaN otherwise. *)
Definition xdiv (a b : xreal) : xreal :=
  match a, b with
  | XFin x, XFin y => XFin (x / y)
  | XFin _, XInf _ => XFin 0
  | XInf s, XFin y => XInf (xorb s (Rlt_bool y 0))
  | _, _ => XNaN
  end.

(* The exact range of x / y for x in [a, b] and y in [c, d], y <> 0. *)
Definition qset (a b c d : xreal) : R -> Prop :=
  range_2 (fun x y : R => x / y) (xmember a b) (fun y : R => xmember c d y /\ y <> 0).

(* A nonempty interval whose upper bound is above 0 has a member above 0; one whose lower bound
   is below 0 has a member below 0. *)
Lemma member_pos :
  forall a b : xreal, xnonempty a b -> xlt (XFin 0) b = true ->
  exists x : R, xmember a b x /\ 0 < x.
Proof.
intros a b N P. destruct (xnonempty_member a b N) as [m [M1 M2]].
destruct b as [|[|]|rb]; cbn [xle xlt xeq xopp xdiv xorb negb andb orb] in P; try discriminate P.
- exists (Rmax m 1). split; [split|].
  + apply xle_trans with (XFin m); [exact M1|]. cbn [xle xlt xeq xopp xdiv xorb negb andb orb]. apply Rle_bool_true. apply Rmax_l.
  + reflexivity.
  + generalize (Rmax_r m 1). lra.
- exists rb. split; [exact (xmember_upper a rb N)|now apply Rlt_bool_inv].
Qed.

Lemma member_neg :
  forall a b : xreal, xnonempty a b -> xlt a (XFin 0) = true ->
  exists x : R, xmember a b x /\ x < 0.
Proof.
intros a b N P. destruct (xnonempty_member a b N) as [m [M1 M2]].
destruct a as [|[|]|ra]; cbn [xle xlt xeq xopp xdiv xorb negb andb orb] in P; try discriminate P.
- exists (Rmin m (-1)). split; [split|].
  + reflexivity.
  + apply xle_trans with (XFin m); [|exact M2]. cbn [xle xlt xeq xopp xdiv xorb negb andb orb]. apply Rle_bool_true. apply Rmin_l.
  + generalize (Rmin_r m (-1)). lra.
- exists ra. split; [exact (xmember_lower ra b N)|now apply Rlt_bool_inv].
Qed.

(* An interval [c, d] with c <= 0 < d contains (0, delta] for some delta > 0, and one with
   c < 0 <= d contains [-delta, 0). *)
Lemma near_zero_pos :
  forall c d : xreal, xle c (XFin 0) = true -> xlt (XFin 0) d = true ->
  exists delta : R, 0 < delta /\ forall y : R, 0 < y <= delta -> xmember c d y.
Proof.
intros c d C D.
destruct d as [|[|]|rd]; cbn [xle xlt xeq xopp xdiv xorb negb andb orb] in D; try discriminate D.
- exists 1. split; [lra|]. intros y Y. split; [|reflexivity].
  apply xle_trans with (XFin 0); [exact C|]. cbn [xle xlt xeq xopp xdiv xorb negb andb orb]. apply Rle_bool_true. lra.
- apply Rlt_bool_inv in D. exists rd. split; [exact D|]. intros y Y. split.
  + apply xle_trans with (XFin 0); [exact C|]. cbn [xle xlt xeq xopp xdiv xorb negb andb orb]. apply Rle_bool_true. lra.
  + cbn [xle xlt xeq xopp xdiv xorb negb andb orb]. apply Rle_bool_true. lra.
Qed.

Lemma near_zero_neg :
  forall c d : xreal, xlt c (XFin 0) = true -> xle (XFin 0) d = true ->
  exists delta : R, 0 < delta /\ forall y : R, - delta <= y < 0 -> xmember c d y.
Proof.
intros c d C D.
destruct c as [|[|]|rc]; cbn [xle xlt xeq xopp xdiv xorb negb andb orb] in C; try discriminate C.
- exists 1. split; [lra|]. intros y Y. split; [reflexivity|].
  apply xle_trans with (XFin 0); [|exact D]. cbn [xle xlt xeq xopp xdiv xorb negb andb orb]. apply Rle_bool_true. lra.
- apply Rlt_bool_inv in C. exists (- rc). split; [lra|]. intros y Y. split.
  + cbn [xle xlt xeq xopp xdiv xorb negb andb orb]. apply Rle_bool_true. lra.
  + apply xle_trans with (XFin 0); [|exact D]. cbn [xle xlt xeq xopp xdiv xorb negb andb orb]. apply Rle_bool_true. lra.
Qed.

(* x / y, for x > 0, exceeds any t for some y in (0, delta]. *)
Lemma small_div_pos :
  forall x t delta : R, 0 < x -> 0 < delta -> exists y : R, 0 < y <= delta /\ t < x / y.
Proof.
intros x t delta X D.
assert (A : 0 < Rabs t + 1) by (generalize (Rabs_pos t); lra).
set (y := Rmin delta (x / (Rabs t + 1))).
assert (Y1 : 0 < y).
{ unfold y. apply Rmin_glb_lt; [exact D|]. unfold Rdiv.
  apply Rmult_lt_0_compat; [exact X|]. now apply Rinv_0_lt_compat. }
assert (Y2 : y <= x / (Rabs t + 1)) by apply Rmin_r.
exists y. split; [split; [exact Y1|apply Rmin_l]|].
assert (Y3 : (Rabs t + 1) * y <= x).
{ apply Rmult_le_compat_l with (r := Rabs t + 1) in Y2; [|lra].
  replace ((Rabs t + 1) * (x / (Rabs t + 1))) with x in Y2 by (field; lra). exact Y2. }
assert (Y4 : t * y < x) by (generalize (Rle_abs t); nra).
apply (Rmult_lt_reg_r y); [exact Y1|].
unfold Rdiv. rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra. exact Y4.
Qed.

(* The four ways a quotient is unbounded: x > 0 or x < 0 in X, and y -> 0 from above (c <= 0 < d)
   or from below (c < 0 <= d). *)
Lemma above_pos_pos :
  forall a b c d : xreal, xnonempty a b -> xlt (XFin 0) b = true ->
  xle c (XFin 0) = true -> xlt (XFin 0) d = true ->
  forall t : R, exists z : R, qset a b c d z /\ t < z.
Proof.
intros a b c d NX B C D t.
destruct (member_pos a b NX B) as [x [Xm Xp]].
destruct (near_zero_pos c d C D) as [delta [Dp Ym]].
destruct (small_div_pos x t delta Xp Dp) as [y [Y E]].
exists (x / y). split; [|exact E].
exists x, y. split; [exact Xm|split; [split; [apply Ym; exact Y|lra]|reflexivity]].
Qed.

Lemma below_neg_pos :
  forall a b c d : xreal, xnonempty a b -> xlt a (XFin 0) = true ->
  xle c (XFin 0) = true -> xlt (XFin 0) d = true ->
  forall t : R, exists z : R, qset a b c d z /\ z < t.
Proof.
intros a b c d NX A C D t.
destruct (member_neg a b NX A) as [x [Xm Xn]].
destruct (near_zero_pos c d C D) as [delta [Dp Ym]].
destruct (small_div_pos (- x) (- t) delta ltac:(lra) Dp) as [y [Y E]].
exists (x / y). split.
- exists x, y. split; [exact Xm|split; [split; [apply Ym; exact Y|lra]|reflexivity]].
- assert (K : - x / y = - (x / y)) by (unfold Rdiv; ring). lra.
Qed.

Lemma below_pos_neg :
  forall a b c d : xreal, xnonempty a b -> xlt (XFin 0) b = true ->
  xlt c (XFin 0) = true -> xle (XFin 0) d = true ->
  forall t : R, exists z : R, qset a b c d z /\ z < t.
Proof.
intros a b c d NX B C D t.
destruct (member_pos a b NX B) as [x [Xm Xp]].
destruct (near_zero_neg c d C D) as [delta [Dp Ym]].
destruct (small_div_pos x (- t) delta Xp Dp) as [y [Y E]].
exists (x / - y). split.
- exists x, (- y). split; [exact Xm|split; [split; [apply Ym; lra|lra]|reflexivity]].
- assert (K : x / - y = - (x / y)) by (field; lra). lra.
Qed.

Lemma above_neg_neg :
  forall a b c d : xreal, xnonempty a b -> xlt a (XFin 0) = true ->
  xlt c (XFin 0) = true -> xle (XFin 0) d = true ->
  forall t : R, exists z : R, qset a b c d z /\ t < z.
Proof.
intros a b c d NX A C D t.
destruct (member_neg a b NX A) as [x [Xm Xn]].
destruct (near_zero_neg c d C D) as [delta [Dp Ym]].
destruct (small_div_pos (- x) t delta ltac:(lra) Dp) as [y [Y E]].
exists (x / - y). split.
- exists x, (- y). split; [exact Xm|split; [split; [apply Ym; lra|lra]|reflexivity]].
- assert (K : x / - y = - x / y) by (field; lra). lra.
Qed.

Lemma range_lower_minf :
  forall A : R -> Prop, (forall t : R, exists z : R, A z /\ z < t) -> range_lower A (XInf true).
Proof. intros A H. split; [intros z _; reflexivity|intros t _; exact (H t)]. Qed.

Lemma range_upper_pinf :
  forall A : R -> Prop, (forall t : R, exists z : R, A z /\ t < z) -> range_upper A (XInf false).
Proof. intros A H. split; [intros z _; reflexivity|intros t _; exact (H t)]. Qed.

(* The lower bound of the exact range for a divisor at least 0 (Y in [0, +infinity], not
   [0, 0]): a / d for a dividend at least 0 (0 when d is +infinity), a / c for a dividend
   below 0 and c > 0 (-infinity when a is), and -infinity for a dividend below 0 and c = 0. *)
Lemma range_lower_A :
  forall a b c d : xreal, xnonempty a b -> xnonempty c d ->
  xle (XFin 0) a = true -> xle (XFin 0) c = true -> xlt (XFin 0) d = true ->
  range_lower (qset a b c d) (xdiv a d).
Proof.
intros a b c d NX NY A C D.
assert (NX2 := proj1 (proj2 NX)). assert (NY2 := proj1 (proj2 NY)).
destruct a as [|[|]|ra]; cbn [xle xlt xeq xopp xdiv xorb negb andb orb] in A, NX2; try discriminate A; try discriminate NX2.
apply Rle_bool_inv in A.
destruct c as [|[|]|rc]; cbn [xle xlt xeq xopp xdiv xorb negb andb orb] in C, NY2; try discriminate C; try discriminate NY2.
apply Rle_bool_inv in C.
destruct d as [|[|]|rd]; cbn [xle xlt xeq xopp xdiv xorb negb andb orb] in D; try discriminate D.
- (* d = +infinity: the lower bound 0, approached by ra / y for y large *)
  cbn [xdiv]. split.
  + intros z [x [y [[X1 _] [[[Y1 _] Y0] E]]]]. cbv beta in E. rewrite E. cbn [xle xlt xeq xopp xdiv xorb negb andb orb] in X1, Y1.
    apply Rle_bool_inv in X1. apply Rle_bool_inv in Y1.
    assert (Yp : 0 < y) by (apply pos_of_nonneg; [lra|exact Y0]).
    cbn [xle xlt xeq xopp xdiv xorb negb andb orb]. apply Rle_bool_true. apply div_le_of; [exact Yp|]. lra.
  + intros t Ht. cbn [xle xlt xeq xopp xdiv xorb negb andb orb] in Ht. apply Rlt_bool_inv in Ht.
    set (y := Rmax (Rmax rc 1) (ra / t + 1)).
    assert (Y1 : rc <= y) by (unfold y; generalize (Rmax_l (Rmax rc 1) (ra / t + 1)) (Rmax_l rc 1); lra).
    assert (Y2 : 1 <= y) by (unfold y; generalize (Rmax_l (Rmax rc 1) (ra / t + 1)) (Rmax_r rc 1); lra).
    assert (Y3 : ra / t + 1 <= y) by (unfold y; apply Rmax_r).
    exists (ra / y). split.
    * exists ra, y. split; [exact (xmember_lower ra b NX)|].
      split; [split; [split; [cbn [xle xlt xeq xopp xdiv xorb negb andb orb]; now apply Rle_bool_true|reflexivity]|lra]|reflexivity].
    * apply div_lt_of; [lra|].
      assert (E : ra / t * t = ra) by (field; lra). nra.
- (* d finite: the lower bound ra / rd, a member *)
  apply Rlt_bool_inv in D. cbn [xdiv]. split.
  + intros z [x [y [[X1 _] [[[Y1 Y2] Y0] E]]]]. cbv beta in E. rewrite E. cbn [xle xlt xeq xopp xdiv xorb negb andb orb] in X1, Y1, Y2.
    apply Rle_bool_inv in X1. apply Rle_bool_inv in Y1. apply Rle_bool_inv in Y2.
    assert (Yp : 0 < y) by (apply pos_of_nonneg; [lra|exact Y0]).
    cbn [xle xlt xeq xopp xdiv xorb negb andb orb]. apply Rle_bool_true. apply div_le_of; [exact Yp|].
    assert (K : ra / rd * y <= ra).
    { assert (Q : 0 <= ra / rd).
      { unfold Rdiv. apply Rmult_le_pos; [exact A|]. left. now apply Rinv_0_lt_compat. }
      replace ra with (ra / rd * rd) at 2 by (field; lra).
      apply Rmult_le_compat_l; [exact Q|exact Y2]. }
    lra.
  + intros t Ht. cbn [xle xlt xeq xopp xdiv xorb negb andb orb] in Ht. apply Rlt_bool_inv in Ht.
    exists (ra / rd). split; [|exact Ht].
    exists ra, rd. split; [exact (xmember_lower ra b NX)|].
    split; [split; [exact (xmember_upper (XFin rc) rd NY)|lra]|reflexivity].
Qed.

Lemma range_lower_B :
  forall a b c d : xreal, xnonempty a b -> xnonempty c d ->
  xlt a (XFin 0) = true -> xlt (XFin 0) c = true ->
  range_lower (qset a b c d) (xdiv a c).
Proof.
intros a b c d NX NY A C.
assert (NY2 := proj1 (proj2 NY)).
destruct c as [|[|]|rc]; cbn [xle xlt xeq xopp xdiv xorb negb andb orb] in C, NY2; try discriminate C; try discriminate NY2.
apply Rlt_bool_inv in C.
destruct a as [|[|]|ra]; cbn [xle xlt xeq xopp xdiv xorb negb andb orb] in A; try discriminate A.
- (* a = -infinity: unbounded below *)
  cbn [xdiv]. rewrite (Rlt_bool_false rc 0) by lra. cbn [xorb].
  apply range_lower_minf. intros t.
  destruct (xnonempty_member _ _ NX) as [m [_ M2]].
  set (x := Rmin m (t * rc - 1)).
  assert (X1 : x <= m) by apply Rmin_l.
  assert (X2 : x <= t * rc - 1) by apply Rmin_r.
  exists (x / rc). split.
  + exists x, rc. split.
    * split; [reflexivity|]. apply xle_trans with (XFin m); [|exact M2]. cbn [xle xlt xeq xopp xdiv xorb negb andb orb]. now apply Rle_bool_true.
    * split; [split; [exact (xmember_lower rc d NY)|lra]|reflexivity].
  + apply div_lt_of; [exact C|]. lra.
- apply Rlt_bool_inv in A. cbn [xdiv]. split.
  + intros z [x [y [[X1 _] [[[Y1 _] Y0] E]]]]. cbv beta in E. rewrite E. cbn [xle xlt xeq xopp xdiv xorb negb andb orb] in X1, Y1.
    apply Rle_bool_inv in X1. apply Rle_bool_inv in Y1.
    assert (Yp : 0 < y) by lra.
    cbn [xle xlt xeq xopp xdiv xorb negb andb orb]. apply Rle_bool_true. apply div_le_of; [exact Yp|].
    assert (K : ra / rc * y <= ra).
    { assert (Q : ra / rc <= 0).
      { unfold Rdiv. assert (0 < / rc) by (now apply Rinv_0_lt_compat). nra. }
      replace ra with (ra / rc * rc) at 2 by (field; lra). nra. }
    lra.
  + intros t Ht. cbn [xle xlt xeq xopp xdiv xorb negb andb orb] in Ht. apply Rlt_bool_inv in Ht.
    exists (ra / rc). split; [|exact Ht].
    exists ra, rc. split; [exact (xmember_lower ra b NX)|].
    split; [split; [exact (xmember_lower rc d NY)|lra]|reflexivity].
Qed.

Lemma range_lower_B0 :
  forall a b c d : xreal, xnonempty a b ->
  xlt a (XFin 0) = true -> xle c (XFin 0) = true -> xlt (XFin 0) d = true ->
  range_lower (qset a b c d) (XInf true).
Proof.
intros a b c d NX A C D. apply range_lower_minf. exact (below_neg_pos a b c d NX A C D).
Qed.

(** * Changes of sign *)

Lemma qset_opp_both :
  forall (a b c d : xreal) (z : R),
  qset a b c d z <-> qset (xopp b) (xopp a) (xopp d) (xopp c) z.
Proof.
intros a b c d z. split.
- intros [x [y [Hx [[Hy Y0] E]]]]. exists (- x), (- y).
  split; [now apply xmember_opp|].
  split; [split; [now apply xmember_opp|intros K; apply Y0; lra]|].
  cbv beta in *. rewrite E. field; repeat split; intros K; apply Y0; lra.
- intros [x [y [Hx [[Hy Y0] E]]]]. exists (- x), (- y).
  split; [generalize (xmember_opp _ _ _ Hx); now rewrite 2!xopp_involutive|].
  split; [split; [generalize (xmember_opp _ _ _ Hy); now rewrite 2!xopp_involutive|intros K; apply Y0; lra]|].
  cbv beta in *. rewrite E. field; repeat split; intros K; apply Y0; lra.
Qed.

Lemma qset_opp_num :
  forall (a b c d : xreal) (z : R),
  qset (xopp b) (xopp a) c d z <-> qset a b c d (- z).
Proof.
intros a b c d z. split.
- intros [x [y [Hx [Hy E]]]]. exists (- x), y.
  split; [generalize (xmember_opp _ _ _ Hx); now rewrite 2!xopp_involutive|split; [exact Hy|]].
  cbv beta in *. rewrite E. destruct Hy as [_ Y0]. field; repeat split; intros K; apply Y0; lra.
- intros [x [y [Hx [Hy E]]]]. exists (- x), y.
  split; [now apply xmember_opp|split; [exact Hy|]].
  cbv beta in *. destruct Hy as [_ Y0].
  replace z with (- - z) by ring. rewrite E. field; repeat split; intros K; apply Y0; lra.
Qed.

Lemma qset_opp_den :
  forall (a b c d : xreal) (z : R),
  qset a b (xopp d) (xopp c) z <-> qset a b c d (- z).
Proof.
intros a b c d z. split.
- intros [x [y [Hx [[Hy Y0] E]]]]. exists x, (- y).
  split; [exact Hx|].
  split; [split; [generalize (xmember_opp _ _ _ Hy); now rewrite 2!xopp_involutive|intros K; apply Y0; lra]|].
  cbv beta in *. rewrite E. field; repeat split; intros K; apply Y0; lra.
- intros [x [y [Hx [[Hy Y0] E]]]]. exists x, (- y).
  split; [exact Hx|].
  split; [split; [now apply xmember_opp|intros K; apply Y0; lra]|].
  cbv beta in *. replace z with (- - z) by ring. rewrite E. field; repeat split; intros K; apply Y0; lra.
Qed.

(* The upper bound of a set is the opposite of the lower bound of the set of the opposites. *)
Lemma range_upper_of_lower :
  forall (A B : R -> Prop) (lo : xreal),
  (forall z : R, B z <-> A (- z)) -> range_lower B lo -> range_upper A (xopp lo).
Proof.
intros A B lo E [L G]. split.
- intros z Az. assert (Bz : B (- z)) by (apply E; now rewrite Ropp_involutive).
  generalize (L _ Bz). destruct lo as [|[|]|r]; cbn [xle xlt xeq xopp xdiv xorb negb andb orb]; intros K; try exact K.
  apply Rle_bool_inv in K. apply Rle_bool_true. lra.
- intros t Ht. assert (Ht' : xlt lo (XFin (- t)) = true).
  { revert Ht. destruct lo as [|[|]|r]; cbn [xle xlt xeq xopp xdiv xorb negb andb orb]; intros K; try exact K.
    apply Rlt_bool_inv in K. apply Rlt_bool_true. lra. }
  destruct (G _ Ht') as [w [Bw Lw]]. exists (- w). split; [now apply E|lra].
Qed.

Lemma xdiv_opp_num :
  forall a y : xreal, xopp (xdiv (xopp a) y) = xdiv a y.
Proof.
intros [|[|]|ra] [|[|]|ry]; cbn [xle xlt xeq xopp xdiv xorb negb andb orb]; try reflexivity;
  try (destruct (Rlt_bool ry 0); reflexivity); f_equal; unfold Rdiv; ring.
Qed.

Lemma xdiv_opp_both :
  forall a y : xreal, y <> XFin 0 -> xdiv (xopp a) (xopp y) = xdiv a y.
Proof.
intros [|[|]|ra] [|[|]|ry] Z; cbn [xle xlt xeq xopp xdiv xorb negb andb orb]; try reflexivity.
- assert (R : ry <> 0) by (intros K; apply Z; now rewrite K).
  destruct (Rlt_bool_spec ry 0) as [K|K].
  + rewrite (Rlt_bool_false (- ry) 0) by lra. reflexivity.
  + rewrite (Rlt_bool_true (- ry) 0) by (generalize (pos_of_nonneg ry K R); lra). reflexivity.
- assert (R : ry <> 0) by (intros K; apply Z; now rewrite K).
  destruct (Rlt_bool_spec ry 0) as [K|K].
  + rewrite (Rlt_bool_false (- ry) 0) by lra. reflexivity.
  + rewrite (Rlt_bool_true (- ry) 0) by (generalize (pos_of_nonneg ry K R); lra). reflexivity.
- assert (R : ry <> 0) by (intros K; apply Z; now rewrite K). f_equal. field. exact R.
Qed.

Lemma xdiv_opp_den :
  forall a y : xreal, y <> XFin 0 -> xopp (xdiv a (xopp y)) = xdiv a y.
Proof.
intros [|[|]|ra] [|[|]|ry] Z; cbn [xle xlt xeq xopp xdiv xorb negb andb orb]; try reflexivity.
- assert (R : ry <> 0) by (intros K; apply Z; now rewrite K).
  destruct (Rlt_bool_spec ry 0) as [K|K].
  + rewrite (Rlt_bool_false (- ry) 0) by lra. reflexivity.
  + rewrite (Rlt_bool_true (- ry) 0) by (generalize (pos_of_nonneg ry K R); lra). reflexivity.
- assert (R : ry <> 0) by (intros K; apply Z; now rewrite K).
  destruct (Rlt_bool_spec ry 0) as [K|K].
  + rewrite (Rlt_bool_false (- ry) 0) by lra. reflexivity.
  + rewrite (Rlt_bool_true (- ry) 0) by (generalize (pos_of_nonneg ry K R); lra). reflexivity.
- f_equal. ring.
- f_equal. ring.
- assert (R : ry <> 0) by (intros K; apply Z; now rewrite K). f_equal. field. exact R.
Qed.

(* Facts of the order of extended real numbers used below. *)
Lemma xlt_0_opp_l : forall b : xreal, xlt (XFin 0) b = true -> xlt (xopp b) (XFin 0) = true.
Proof.
intros [|[|]|rb]; cbn [xle xlt xeq xopp xdiv xorb negb andb orb]; intros K; try exact K.
apply Rlt_bool_inv in K. apply Rlt_bool_true. lra.
Qed.

Lemma xlt_0_opp_r : forall b : xreal, xlt b (XFin 0) = true -> xlt (XFin 0) (xopp b) = true.
Proof.
intros [|[|]|rb]; cbn [xle xlt xeq xopp xdiv xorb negb andb orb]; intros K; try exact K.
apply Rlt_bool_inv in K. apply Rlt_bool_true. lra.
Qed.

Lemma xle_0_opp_l : forall b : xreal, xle b (XFin 0) = true -> xle (XFin 0) (xopp b) = true.
Proof.
intros [|[|]|rb]; cbn [xle xlt xeq xopp xdiv xorb negb andb orb]; intros K; try exact K.
apply Rle_bool_inv in K. apply Rle_bool_true. lra.
Qed.

Lemma xle_0_opp_r : forall b : xreal, xle (XFin 0) b = true -> xle (xopp b) (XFin 0) = true.
Proof.
intros [|[|]|rb]; cbn [xle xlt xeq xopp xdiv xorb negb andb orb]; intros K; try exact K.
apply Rle_bool_inv in K. apply Rle_bool_true. lra.
Qed.

Lemma xlt_ne_0_r : forall b : xreal, xlt (XFin 0) b = true -> b <> XFin 0.
Proof. intros b K E. rewrite E in K. cbn [xlt] in K. rewrite Rlt_bool_false in K by lra. discriminate K. Qed.

Lemma xlt_ne_0_l : forall b : xreal, xlt b (XFin 0) = true -> b <> XFin 0.
Proof. intros b K E. rewrite E in K. cbn [xlt] in K. rewrite Rlt_bool_false in K by lra. discriminate K. Qed.

(** * The bounds of the exact range in the other cases of signs *)

(* Lower bounds for a divisor at most 0 (by x / y = (-x) / (-y)). *)
Lemma range_lower_neg_B :
  forall a b c d : xreal, xnonempty a b -> xnonempty c d ->
  xlt (XFin 0) b = true -> xlt d (XFin 0) = true ->
  range_lower (qset a b c d) (xdiv b d).
Proof.
intros a b c d NX NY B D.
apply range_lower_ext with (qset (xopp b) (xopp a) (xopp d) (xopp c)).
- intros z. symmetry. apply qset_opp_both.
- rewrite <- (xdiv_opp_both b d (xlt_ne_0_l d D)).
  apply range_lower_B; [now apply xnonempty_opp|now apply xnonempty_opp|now apply xlt_0_opp_l|now apply xlt_0_opp_r].
Qed.

Lemma range_lower_neg_A :
  forall a b c d : xreal, xnonempty a b -> xnonempty c d ->
  xle b (XFin 0) = true -> xle d (XFin 0) = true -> xlt c (XFin 0) = true ->
  range_lower (qset a b c d) (xdiv b c).
Proof.
intros a b c d NX NY B D C.
apply range_lower_ext with (qset (xopp b) (xopp a) (xopp d) (xopp c)).
- intros z. symmetry. apply qset_opp_both.
- rewrite <- (xdiv_opp_both b c (xlt_ne_0_l c C)).
  apply range_lower_A; [now apply xnonempty_opp|now apply xnonempty_opp|now apply xle_0_opp_l
                       |now apply xle_0_opp_l|now apply xlt_0_opp_r].
Qed.

(* Upper bounds for a divisor at least 0 (by x / y = -((-x) / y)). *)
Lemma range_upper_pos_B :
  forall a b c d : xreal, xnonempty a b -> xnonempty c d ->
  xlt (XFin 0) b = true -> xlt (XFin 0) c = true ->
  range_upper (qset a b c d) (xdiv b c).
Proof.
intros a b c d NX NY B C.
rewrite <- (xdiv_opp_num b c).
apply range_upper_of_lower with (B := qset (xopp b) (xopp a) c d).
- intros z. apply qset_opp_num.
- apply range_lower_B; [now apply xnonempty_opp|exact NY|now apply xlt_0_opp_l|exact C].
Qed.

Lemma range_upper_pos_A :
  forall a b c d : xreal, xnonempty a b -> xnonempty c d ->
  xle b (XFin 0) = true -> xle (XFin 0) c = true -> xlt (XFin 0) d = true ->
  range_upper (qset a b c d) (xdiv b d).
Proof.
intros a b c d NX NY B C D.
rewrite <- (xdiv_opp_num b d).
apply range_upper_of_lower with (B := qset (xopp b) (xopp a) c d).
- intros z. apply qset_opp_num.
- apply range_lower_A; [now apply xnonempty_opp|exact NY|now apply xle_0_opp_l|exact C|exact D].
Qed.

(* Upper bounds for a divisor at most 0 (by x / y = -(x / (-y))). *)
Lemma range_upper_neg_A :
  forall a b c d : xreal, xnonempty a b -> xnonempty c d ->
  xle (XFin 0) a = true -> xle d (XFin 0) = true -> xlt c (XFin 0) = true ->
  range_upper (qset a b c d) (xdiv a c).
Proof.
intros a b c d NX NY A D C.
rewrite <- (xdiv_opp_den a c (xlt_ne_0_l c C)).
apply range_upper_of_lower with (B := qset a b (xopp d) (xopp c)).
- intros z. apply qset_opp_den.
- apply range_lower_A; [exact NX|now apply xnonempty_opp|exact A|now apply xle_0_opp_l|now apply xlt_0_opp_r].
Qed.

Lemma range_upper_neg_B :
  forall a b c d : xreal, xnonempty a b -> xnonempty c d ->
  xlt a (XFin 0) = true -> xlt d (XFin 0) = true ->
  range_upper (qset a b c d) (xdiv a d).
Proof.
intros a b c d NX NY A D.
rewrite <- (xdiv_opp_den a d (xlt_ne_0_l d D)).
apply range_upper_of_lower with (B := qset a b (xopp d) (xopp c)).
- intros z. apply qset_opp_den.
- apply range_lower_B; [exact NX|now apply xnonempty_opp|exact A|now apply xlt_0_opp_r].
Qed.

(* X = [0, 0] with a nonzero member of Y: the exact range is {0}. *)
Lemma range_zero :
  forall c d : xreal, (exists y : R, xmember c d y /\ y <> 0) ->
  range_lower (qset (XFin 0) (XFin 0) c d) (XFin 0) /\
  range_upper (qset (XFin 0) (XFin 0) c d) (XFin 0).
Proof.
intros c d [y0 [Y0 Z0]].
assert (M : forall z : R, qset (XFin 0) (XFin 0) c d z -> z = 0).
{ intros z [x [y [[X1 X2] [_ E]]]]. cbv beta in E. cbn [xle xlt xeq xopp xdiv xorb negb andb orb] in X1, X2.
  apply Rle_bool_inv in X1. apply Rle_bool_inv in X2.
  rewrite E. replace x with 0 by lra. unfold Rdiv. ring. }
assert (W : qset (XFin 0) (XFin 0) c d 0).
{ exists 0, y0. split; [split; cbn [xle xlt xeq xopp xdiv xorb negb andb orb]; apply Rle_bool_true; lra|].
  split; [split; [exact Y0|exact Z0]|]. cbv beta. unfold Rdiv. ring. }
split; split.
- intros z Hz. rewrite (M z Hz). cbn [xle xlt xeq xopp xdiv xorb negb andb orb]. apply Rle_bool_true. lra.
- intros t Ht. exists 0. split; [exact W|]. cbn [xle xlt xeq xopp xdiv xorb negb andb orb] in Ht. now apply Rlt_bool_inv.
- intros z Hz. rewrite (M z Hz). cbn [xle xlt xeq xopp xdiv xorb negb andb orb]. apply Rle_bool_true. lra.
- intros t Ht. exists 0. split; [exact W|]. cbn [xle xlt xeq xopp xdiv xorb negb andb orb] in Ht. now apply Rlt_bool_inv.
Qed.

Section IeeeIntervalDiv1.
Variable prec emax : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.
Context {prec_lt_emax_ : BinarySingleNaN.Prec_lt_emax prec emax}.

Notation float := (binary_float prec emax).
Notation nan_of := {x : float | is_nan prec emax x = true}.
Variable nan_opp : float -> nan_of.
Variable nan_abs : float -> nan_of.
Variable nan_fma : float -> float -> float -> nan_of.
Variable nan_div : float -> float -> nan_of.

Hypothesis prec_ge_2 : (2 <= prec)%Z.

Notation emin := (3 - emax - prec)%Z.
Notation fexp := (FLT_exp emin prec).
Notation format := (generic_format radix2 fexp).
Notation rnd := (round radix2 fexp (Znearest tie_even)).
Notation rdn := (round radix2 fexp Zfloor).
Notation rup := (round radix2 fexp Zceil).
Notation fin x := (is_finite prec emax x = true).
Notation b2r := (B2R prec emax).
Notation neg := (IeeeOperations.neg prec emax nan_opp).
Notation fabs := (IeeeOperations.abs prec emax nan_abs).
Notation fms := (IeeeOperations.fms prec emax nan_opp nan_fma).
Notation fdiv := (IeeeOperations.div prec emax nan_div).
Notation flt := (IeeeOperations.lt prec emax).
Notation fle := (IeeeOperations.le prec emax).
Notation feq := (IeeeOperations.eq prec emax).
Notation fsucc := (IeeeOperations.succ prec emax).
Notation fpred := (IeeeOperations.pred prec emax).
Notation pzero := (IeeeOperations.pzero prec emax).
Notation pinf := (IeeeOperations.pinf prec emax).
Notation ninf := (B754_infinity prec emax true).
Notation xv := (@xval prec emax).
Notation Om := (Omega prec emax).
Notation cT := (IeeeModel.up_interval_div_1_0 prec emax).
Notation T := (bpow radix2 (2 * prec + emin)).
Notation interval_div_1 := (IeeeModel.interval_div_1 prec emax nan_opp nan_abs nan_fma nan_div).

Let Hprec : (0 < prec)%Z.
Proof. exact prec_gt_0_. Qed.
Let Hemax : (prec < emax)%Z.
Proof. exact prec_lt_emax_. Qed.

(** * Numbers of the format *)

Lemma format_bpow_ge : forall e : Z, (emin <= e)%Z -> format (bpow radix2 e).
Proof. intros e H. apply generic_format_bpow. unfold FLT_exp. lia. Qed.

(* The threshold of the listing, up(eta / u^2), is the number T = 2^(2 prec + emin). *)
Lemma cT_spec : fin cT /\ b2r cT = T.
Proof.
assert (E : bpow radix2 emin / (bpow radix2 (- prec) ^ 2) = T).
{ replace (bpow radix2 (- prec) ^ 2) with (bpow radix2 (- prec) * bpow radix2 (- prec)) by ring.
  rewrite <- bpow_plus. unfold Rdiv. rewrite <- bpow_opp, <- bpow_plus. f_equal. ring. }
assert (FT : format T) by (apply format_bpow_ge; lia).
assert (LT : T < bpow radix2 emax) by (apply bpow_lt; lia).
unfold IeeeModel.up_interval_div_1_0. rewrite E.
destruct (const_of_RU prec emax T T (bpow_ge_0 _ _) (Rle_refl _) FT LT) as [F [V _]].
split; [exact F|]. rewrite V. apply round_generic; auto with typeclass_instances.
Qed.

Lemma Omega_gt_half : bpow radix2 (emax - 1) < Om.
Proof.
unfold Omega.
assert (E1 : bpow radix2 emax = 2 * bpow radix2 (emax - 1)).
{ replace emax with (emax - 1 + 1)%Z at 1 by ring. rewrite bpow_plus.
  change (bpow radix2 1) with 2. ring. }
assert (E2 : bpow radix2 (emax - prec) < bpow radix2 (emax - 1)) by (apply bpow_lt; lia).
lra.
Qed.

Lemma cexp_bounds :
  forall x : R, (mag radix2 x - prec <= cexp radix2 fexp x)%Z /\ (emin <= cexp radix2 fexp x)%Z.
Proof. intros x. unfold cexp, FLT_exp. lia. Qed.

Lemma format_mantissa :
  forall x : R, format x -> exists m : Z, x = IZR m * bpow radix2 (cexp radix2 fexp x).
Proof.
intros x F. exists (Ztrunc (scaled_mantissa radix2 fexp x)).
unfold generic_format, F2R in F. cbn [Fnum Fexp] in F. exact F.
Qed.

(* q d - n is a multiple of eta when the exponents of q and d add up to at least emin. *)
Lemma remainder_multiple :
  forall q d n : R, format q -> format d -> format n ->
  (emin <= cexp radix2 fexp q + cexp radix2 fexp d)%Z ->
  exists k : Z, q * d - n = IZR k * bpow radix2 emin.
Proof.
intros q d n Fq Fd Fn H.
destruct (format_mantissa q Fq) as [mq Eq].
destruct (format_mantissa d Fd) as [md Ed].
destruct (format_mantissa n Fn) as [mn En].
destruct (cexp_bounds n) as [_ Hn].
set (cq := cexp radix2 fexp q) in *. set (cd := cexp radix2 fexp d) in *.
set (cn := cexp radix2 fexp n) in *.
exists (mq * md * Zpower radix2 (cq + cd - emin) - mn * Zpower radix2 (cn - emin))%Z.
rewrite minus_IZR, 3!mult_IZR, 2!IZR_Zpower by lia.
rewrite Eq, Ed, En.
assert (E1 : bpow radix2 cq * bpow radix2 cd = bpow radix2 (cq + cd - emin) * bpow radix2 emin)
  by (rewrite <- 2!bpow_plus; f_equal; ring).
assert (E2 : bpow radix2 cn = bpow radix2 (cn - emin) * bpow radix2 emin)
  by (rewrite <- bpow_plus; f_equal; ring).
rewrite E2.
replace (IZR mq * bpow radix2 cq * (IZR md * bpow radix2 cd))
  with (IZR mq * IZR md * (bpow radix2 cq * bpow radix2 cd)) by ring.
rewrite E1. ring.
Qed.

Lemma multiple_large :
  forall k : Z, IZR k * bpow radix2 emin <> 0 ->
  bpow radix2 emin <= Rabs (IZR k * bpow radix2 emin).
Proof.
intros k H.
assert (K : k <> 0%Z) by (intros E; apply H; rewrite E; apply Rmult_0_l).
assert (A : 1 <= Rabs (IZR k)) by (rewrite <- abs_IZR; apply IZR_le; lia).
rewrite Rabs_mult, (Rabs_pos_eq (bpow radix2 emin)) by apply bpow_ge_0.
generalize (bpow_gt_0 radix2 emin). nra.
Qed.

Lemma rnd_eta : forall e : R, bpow radix2 emin <= Rabs e -> rnd e <> 0.
Proof.
intros e H K.
assert (A : bpow radix2 emin <= Rabs (rnd e)).
{ apply (abs_round_ge_generic radix2 fexp).
  - auto with typeclass_instances.
  - apply format_bpow_ge. lia.
  - exact H. }
rewrite K, Rabs_R0 in A. generalize (bpow_gt_0 radix2 emin). lra.
Qed.

(* A remainder q d - n of numbers of the format, with |n| >= T, that rounds to 0 is 0. *)
Lemma exact_remainder :
  forall q d n : R, format q -> format d -> format n -> T <= Rabs n ->
  rnd (q * d - n) = 0 -> q * d - n = 0.
Proof.
intros q d n Fq Fd Fn Big R0.
destruct (Z_lt_le_dec (mag radix2 q + mag radix2 d) (2 * prec + emin)) as [S|L].
- exfalso. apply (rnd_eta (q * d - n)); [|exact R0].
  assert (Aq := bpow_mag_gt radix2 q). assert (Ad := bpow_mag_gt radix2 d).
  assert (P : Rabs q * Rabs d <= bpow radix2 (2 * prec + emin - 1)).
  { apply Rle_trans with (bpow radix2 (mag radix2 q) * bpow radix2 (mag radix2 d)).
    - apply Rmult_le_compat; try apply Rabs_pos; lra.
    - rewrite <- bpow_plus. apply bpow_le. lia. }
  assert (E2 : T = 2 * bpow radix2 (2 * prec + emin - 1)).
  { replace (2 * prec + emin)%Z with (2 * prec + emin - 1 + 1)%Z at 1 by ring.
    rewrite bpow_plus. change (bpow radix2 1) with 2. ring. }
  assert (E1 : bpow radix2 emin <= bpow radix2 (2 * prec + emin - 1)) by (apply bpow_le; lia).
  assert (Tq : Rabs (q * d) = Rabs q * Rabs d) by apply Rabs_mult.
  assert (Tr : Rabs n <= Rabs (q * d) + Rabs (q * d - n)).
  { replace n with (q * d + - (q * d - n)) at 1 by ring.
    rewrite <- (Rabs_Ropp (q * d - n)). apply Rabs_triang. }
  lra.
- destruct (cexp_bounds q) as [Cq _]. destruct (cexp_bounds d) as [Cd _].
  destruct (remainder_multiple q d n Fq Fd Fn ltac:(lia)) as [k Ek].
  destruct (Req_dec (q * d - n) 0) as [Z|Z]; [exact Z|].
  exfalso. rewrite Ek in Z, R0. apply (rnd_eta (IZR k * bpow radix2 emin)); [|exact R0].
  now apply multiple_large.
Qed.

Lemma rnd_pos_inv : forall e : R, 0 < rnd e -> 0 < e.
Proof.
intros e H. apply Rnot_le_lt. intros K.
assert (A : rnd e <= rnd 0) by (apply round_le; auto with typeclass_instances).
rewrite round_0 in A by auto with typeclass_instances. lra.
Qed.

Lemma rnd_neg_inv : forall e : R, rnd e < 0 -> e < 0.
Proof.
intros e H. apply Rnot_le_lt. intros K.
assert (A : rnd 0 <= rnd e) by (apply round_le; auto with typeclass_instances).
rewrite round_0 in A by auto with typeclass_instances. lra.
Qed.

(* A number q of the format that is RD(t) or RU(t): above t, its predecessor is RD(t); at most
   t, it is RD(t). Symmetrically for RU. *)
Lemma low_cases :
  forall t q : R, format q -> (q = rdn t \/ q = rup t) ->
  (t < q -> Ulp.pred radix2 fexp q = rdn t) /\ (q <= t -> q = rdn t).
Proof.
intros t q Fq Hq.
destruct (round_DN_pt radix2 fexp t) as [Fd [Ld _]].
destruct (round_UP_pt radix2 fexp t) as [Fu [Lu _]].
split.
- intros L.
  assert (NF : ~ format t).
  { intros Ft. rewrite (round_generic radix2 fexp Zfloor t Ft), (round_generic radix2 fexp Zceil t Ft) in Hq.
    destruct Hq as [E|E]; lra. }
  destruct Hq as [E|E]; [lra|]. rewrite E. apply pred_UP_eq_DN; auto with typeclass_instances.
- intros L. destruct Hq as [E|E]; [exact E|].
  assert (Et : q = t) by lra. rewrite Et in Fq. rewrite Et.
  symmetry. apply round_generic; auto with typeclass_instances.
Qed.

Lemma high_cases :
  forall t q : R, format q -> (q = rdn t \/ q = rup t) ->
  (q < t -> Ulp.succ radix2 fexp q = rup t) /\ (t <= q -> q = rup t).
Proof.
intros t q Fq Hq.
destruct (round_DN_pt radix2 fexp t) as [Fd [Ld _]].
destruct (round_UP_pt radix2 fexp t) as [Fu [Lu _]].
split.
- intros L.
  assert (NF : ~ format t).
  { intros Ft. rewrite (round_generic radix2 fexp Zfloor t Ft), (round_generic radix2 fexp Zceil t Ft) in Hq.
    destruct Hq as [E|E]; lra. }
  destruct Hq as [E|E]; [|lra]. rewrite E. apply succ_DN_eq_UP; auto with typeclass_instances.
- intros L. destruct Hq as [E|E]; [|exact E].
  assert (Et : q = t) by lra. rewrite Et in Fq. rewrite Et.
  symmetry. apply round_generic; auto with typeclass_instances.
Qed.

(** * The decision of the step, on real numbers *)

(* The tests of the listing on the remainder re, the divisor dd and the dividend nn: step down
   (low_test) or up (high_test). *)
Definition low_test (re dd nn : R) : bool :=
  orb (orb (andb (Rlt_bool 0 re) (Rlt_bool 0 dd)) (andb (Rlt_bool re 0) (Rlt_bool dd 0)))
      (andb (Req_bool re 0) (negb (orb (Req_bool nn 0) (Rle_bool T (Rabs nn))))).

Definition high_test (re dd nn : R) : bool :=
  orb (orb (andb (Rlt_bool 0 re) (Rlt_bool dd 0)) (andb (Rlt_bool re 0) (Rlt_bool 0 dd)))
      (andb (Req_bool re 0) (negb (orb (Req_bool nn 0) (Rle_bool T (Rabs nn))))).

Lemma small_of_test :
  forall re nn : R,
  andb (Req_bool re 0) (negb (orb (Req_bool nn 0) (Rle_bool T (Rabs nn)))) = true ->
  nn <> 0 /\ Rabs nn < T.
Proof.
intros re nn H. apply andb_true_iff in H. destruct H as [_ H].
apply negb_true_iff, orb_false_iff in H. destruct H as [H1 H2].
split; [exact (Req_bool_false_inv _ _ H1)|exact (Rle_bool_false_inv _ _ H2)].
Qed.

Lemma exact_of_test :
  forall nn dd : R, format nn -> format dd -> dd <> 0 ->
  rnd (rnd (nn / dd) * dd + - nn) = 0 ->
  andb (Req_bool (rnd (rnd (nn / dd) * dd + - nn)) 0)
       (negb (orb (Req_bool nn 0) (Rle_bool T (Rabs nn)))) = false ->
  rnd (nn / dd) = nn / dd.
Proof.
intros nn dd Fn Fd D A H.
rewrite A, Req_bool_true, andb_true_l in H by reflexivity.
apply negb_false_iff, orb_true_iff in H.
destruct H as [H|H].
- apply Req_bool_true_inv in H. rewrite H. unfold Rdiv. rewrite Rmult_0_l.
  apply round_0; auto with typeclass_instances.
- apply Rle_bool_inv in H.
  assert (Fq : format (rnd (nn / dd))) by (apply generic_format_round; auto with typeclass_instances).
  assert (X := exact_remainder (rnd (nn / dd)) dd nn Fq Fd Fn H A).
  apply (Rmult_eq_reg_r dd); [|exact D].
  replace (nn / dd * dd) with nn by (field; exact D). lra.
Qed.

Lemma low_test_spec :
  forall nn dd : R, format nn -> format dd -> dd <> 0 ->
  (low_test (rnd (rnd (nn / dd) * dd + - nn)) dd nn = true ->
   nn / dd < rnd (nn / dd) \/ (nn <> 0 /\ Rabs nn < T)) /\
  (low_test (rnd (rnd (nn / dd) * dd + - nn)) dd nn = false -> rnd (nn / dd) <= nn / dd).
Proof.
intros nn dd Fn Fd D.
set (q := rnd (nn / dd)). set (re := rnd (q * dd + - nn)).
assert (E : q * dd + - nn = dd * (q - nn / dd)) by (field; exact D).
assert (Pos : 0 < re -> 0 < dd * (q - nn / dd)) by (intros H; rewrite <- E; now apply rnd_pos_inv).
assert (Neg : re < 0 -> dd * (q - nn / dd) < 0) by (intros H; rewrite <- E; now apply rnd_neg_inv).
unfold low_test. split.
- intros H. apply orb_true_iff in H. destruct H as [H|H].
  + left. apply orb_true_iff in H.
    destruct H as [H|H]; apply andb_true_iff in H; destruct H as [H1 H2];
      apply Rlt_bool_inv in H1; apply Rlt_bool_inv in H2.
    * specialize (Pos H1). nra.
    * specialize (Neg H1). nra.
  + right. exact (small_of_test re nn H).
- intros H. apply orb_false_iff in H. destruct H as [H H3].
  apply orb_false_iff in H. destruct H as [H1 H2].
  destruct (Rtotal_order re 0) as [A|[A|A]].
  + rewrite (Rlt_bool_true _ _ A), andb_true_l in H2. apply Rlt_bool_false_inv in H2.
    specialize (Neg A). assert (0 < dd) by (apply pos_of_nonneg; [exact H2|exact D]). nra.
  + assert (X := exact_of_test nn dd Fn Fd D A H3). fold q in X. lra.
  + rewrite (Rlt_bool_true _ _ A), andb_true_l in H1. apply Rlt_bool_false_inv in H1.
    specialize (Pos A). assert (dd < 0) by (apply neg_of_nonpos; [exact H1|exact D]). nra.
Qed.

Lemma high_test_spec :
  forall nn dd : R, format nn -> format dd -> dd <> 0 ->
  (high_test (rnd (rnd (nn / dd) * dd + - nn)) dd nn = true ->
   rnd (nn / dd) < nn / dd \/ (nn <> 0 /\ Rabs nn < T)) /\
  (high_test (rnd (rnd (nn / dd) * dd + - nn)) dd nn = false -> nn / dd <= rnd (nn / dd)).
Proof.
intros nn dd Fn Fd D.
set (q := rnd (nn / dd)). set (re := rnd (q * dd + - nn)).
assert (E : q * dd + - nn = dd * (q - nn / dd)) by (field; exact D).
assert (Pos : 0 < re -> 0 < dd * (q - nn / dd)) by (intros H; rewrite <- E; now apply rnd_pos_inv).
assert (Neg : re < 0 -> dd * (q - nn / dd) < 0) by (intros H; rewrite <- E; now apply rnd_neg_inv).
unfold high_test. split.
- intros H. apply orb_true_iff in H. destruct H as [H|H].
  + left. apply orb_true_iff in H.
    destruct H as [H|H]; apply andb_true_iff in H; destruct H as [H1 H2];
      apply Rlt_bool_inv in H1; apply Rlt_bool_inv in H2.
    * specialize (Pos H1). nra.
    * specialize (Neg H1). nra.
  + right. exact (small_of_test re nn H).
- intros H. apply orb_false_iff in H. destruct H as [H H3].
  apply orb_false_iff in H. destruct H as [H1 H2].
  destruct (Rtotal_order re 0) as [A|[A|A]].
  + rewrite (Rlt_bool_true _ _ A), andb_true_l in H2. apply Rlt_bool_false_inv in H2.
    specialize (Neg A). assert (dd < 0) by (apply neg_of_nonpos; [exact H2|exact D]). nra.
  + assert (X := exact_of_test nn dd Fn Fd D A H3). fold q in X. lra.
  + rewrite (Rlt_bool_true _ _ A), andb_true_l in H1. apply Rlt_bool_false_inv in H1.
    specialize (Pos A). assert (0 < dd) by (apply pos_of_nonneg; [exact H1|exact D]). nra.
Qed.

(** * The neighbors of a finite number, as extended real numbers *)

Lemma xv_fpred : forall q : float, fin q -> xv (fpred q) = xpred prec emax (XFin (b2r q)).
Proof.
intros q Fq. generalize (b2r_Omega prec emax q). intros [B1 B2].
generalize (Omega_lt_top prec emax) (bpow_gt_0 radix2 emax). intros OT P.
unfold xpred, xsucc. cbn [xopp]. change (ieee_emin prec emax) with emin. unfold overflow_of.
assert (E : Ulp.succ radix2 fexp (- b2r q) = - Ulp.pred radix2 fexp (b2r q)).
{ unfold Ulp.pred. ring. }
rewrite E, Rabs_Ropp.
destruct (pred_finite prec emax q Fq) as [[F [V L]]|[N L]].
- rewrite (xval_fin prec emax _ F), V.
  assert (L2 : Ulp.pred radix2 fexp (b2r q) <= b2r q) by apply pred_le_id.
  rewrite Rlt_bool_true by (apply Rabs_lt; lra). cbn [xopp]. now rewrite Ropp_involutive.
- rewrite N. rewrite Rlt_bool_false by (rewrite Rabs_left1 by lra; lra).
  rewrite Rlt_bool_false by lra. reflexivity.
Qed.

Lemma xv_fsucc : forall q : float, fin q -> xv (fsucc q) = xsucc prec emax (XFin (b2r q)).
Proof.
intros q Fq. generalize (b2r_Omega prec emax q). intros [B1 B2].
generalize (Omega_lt_top prec emax) (bpow_gt_0 radix2 emax). intros OT P.
unfold xsucc. change (ieee_emin prec emax) with emin. unfold overflow_of.
destruct (succ_finite prec emax q Fq) as [[F [V L]]|[N L]].
- rewrite (xval_fin prec emax _ F), V.
  assert (L2 : b2r q <= Ulp.succ radix2 fexp (b2r q)) by apply succ_ge_id.
  rewrite Rlt_bool_true by (apply Rabs_lt; lra). reflexivity.
- rewrite N. rewrite Rlt_bool_false by (rewrite Rabs_pos_eq by lra; lra).
  rewrite Rlt_bool_false by lra. reflexivity.
Qed.

(** * One bound of the quotient: the listing's lines *)

(* The tests of the listing on the remainder r, the divisor d and the dividend n. *)
Definition ftest_low (r d n : float) : bool :=
  orb (orb (andb (flt pzero r) (flt pzero d)) (andb (flt r pzero) (flt d pzero)))
      (andb (feq r pzero) (negb (orb (feq n pzero) (fle cT (fabs n))))).

Definition ftest_high (r d n : float) : bool :=
  orb (orb (andb (flt pzero r) (flt d pzero)) (andb (flt r pzero) (flt pzero d)))
      (andb (feq r pzero) (negb (orb (feq n pzero) (fle cT (fabs n))))).

Definition div_low (n d : float) : float :=
  if ftest_low (fms (fdiv n d) d n) d n then fpred (fdiv n d) else fdiv n d.

Definition div_high (n d : float) : float :=
  if ftest_high (fms (fdiv n d) d n) d n then fsucc (fdiv n d) else fdiv n d.

Lemma flt_0_inf : forall s : bool, flt pzero (B754_infinity prec emax s) = negb s.
Proof. intros [|]; reflexivity. Qed.

Lemma flt_inf_0 : forall s : bool, flt (B754_infinity prec emax s) pzero = s.
Proof. intros [|]; reflexivity. Qed.

Lemma feq_inf_0 : forall s : bool, feq (B754_infinity prec emax s) pzero = false.
Proof. intros [|]; reflexivity. Qed.

(* The tests with an infinite remainder. *)
Lemma ftest_low_inf :
  forall (s : bool) (d n : float), fin d ->
  ftest_low (B754_infinity prec emax s) d n =
  orb (andb (negb s) (Rlt_bool 0 (b2r d))) (andb s (Rlt_bool (b2r d) 0)).
Proof.
intros s d n Fd. unfold ftest_low.
rewrite flt_0_inf, flt_inf_0, feq_inf_0.
rewrite (lt_finite prec emax pzero d eq_refl Fd), (lt_finite prec emax d pzero Fd eq_refl).
cbn [andb]. rewrite orb_false_r. reflexivity.
Qed.

Lemma ftest_high_inf :
  forall (s : bool) (d n : float), fin d ->
  ftest_high (B754_infinity prec emax s) d n =
  orb (andb (negb s) (Rlt_bool (b2r d) 0)) (andb s (Rlt_bool 0 (b2r d))).
Proof.
intros s d n Fd. unfold ftest_high.
rewrite flt_0_inf, flt_inf_0, feq_inf_0.
rewrite (lt_finite prec emax pzero d eq_refl Fd), (lt_finite prec emax d pzero Fd eq_refl).
cbn [andb]. rewrite orb_false_r. reflexivity.
Qed.

(* fms of an infinity, a finite nonzero number and a finite number: the infinity of the sign of
   the product. *)
Lemma fms_inf_l :
  forall (s : bool) (d n : float), fin d -> b2r d <> 0 -> fin n ->
  fms (B754_infinity prec emax s) d n = B754_infinity prec emax (xorb s (Bsign prec emax d)).
Proof.
intros s d n Fd Zd Fn.
destruct d as [sd|sd|sd pd Hd|sd md ed Hd]; try discriminate Fd.
- elim Zd. reflexivity.
- destruct n as [sn|sn|sn pn Hn|sn mn en Hn]; try discriminate Fn; reflexivity.
Qed.

(* With an infinite dividend or divisor, the remainder is a NaN and both bounds are the
   quotient of IEEE 754. *)
Lemma div_low_inf_num :
  forall (s : bool) (d : float), fin d -> b2r d <> 0 ->
  div_low (B754_infinity prec emax s) d = B754_infinity prec emax (xorb s (Bsign prec emax d)).
Proof.
intros s d Fd Zd. destruct d as [sd|sd|sd pd Hd|sd md ed Hd]; try discriminate Fd.
- elim Zd. reflexivity.
- destruct s, sd; reflexivity.
Qed.

Lemma div_high_inf_num :
  forall (s : bool) (d : float), fin d -> b2r d <> 0 ->
  div_high (B754_infinity prec emax s) d = B754_infinity prec emax (xorb s (Bsign prec emax d)).
Proof.
intros s d Fd Zd. destruct d as [sd|sd|sd pd Hd|sd md ed Hd]; try discriminate Fd.
- elim Zd. reflexivity.
- destruct s, sd; reflexivity.
Qed.

Lemma div_low_inf_den :
  forall (n : float) (s : bool), fin n -> xv (div_low n (B754_infinity prec emax s)) = XFin 0.
Proof.
intros n s Fn. destruct n as [sn|sn|sn pn Hn|sn mn en Hn]; try discriminate Fn; destruct s; reflexivity.
Qed.

Lemma div_high_inf_den :
  forall (n : float) (s : bool), fin n -> xv (div_high n (B754_infinity prec emax s)) = XFin 0.
Proof.
intros n s Fn. destruct n as [sn|sn|sn pn Hn|sn mn en Hn]; try discriminate Fn; destruct s; reflexivity.
Qed.

(* The tests of the listing on finite values. *)
Lemma ftest_low_finite :
  forall r d n : float, fin r -> fin d -> fin n ->
  ftest_low r d n = low_test (b2r r) (b2r d) (b2r n).
Proof.
intros r d n Fr Fd Fn. destruct cT_spec as [Fc Vc].
assert (Fa : fin (fabs n)) by (rewrite (abs_finite prec emax nan_abs); exact Fn).
unfold ftest_low, low_test.
rewrite (lt_finite prec emax pzero r eq_refl Fr), (lt_finite prec emax pzero d eq_refl Fd),
        (lt_finite prec emax r pzero Fr eq_refl), (lt_finite prec emax d pzero Fd eq_refl),
        (eq_finite prec emax r pzero Fr eq_refl), (eq_finite prec emax n pzero Fn eq_refl),
        (le_finite prec emax cT (fabs n) Fc Fa), (abs_val prec emax nan_abs), Vc.
reflexivity.
Qed.

Lemma ftest_high_finite :
  forall r d n : float, fin r -> fin d -> fin n ->
  ftest_high r d n = high_test (b2r r) (b2r d) (b2r n).
Proof.
intros r d n Fr Fd Fn. destruct cT_spec as [Fc Vc].
assert (Fa : fin (fabs n)) by (rewrite (abs_finite prec emax nan_abs); exact Fn).
unfold ftest_high, high_test.
rewrite (lt_finite prec emax pzero r eq_refl Fr), (lt_finite prec emax pzero d eq_refl Fd),
        (lt_finite prec emax r pzero Fr eq_refl), (lt_finite prec emax d pzero Fd eq_refl),
        (eq_finite prec emax r pzero Fr eq_refl), (eq_finite prec emax n pzero Fn eq_refl),
        (le_finite prec emax cT (fabs n) Fc Fa), (abs_val prec emax nan_abs), Vc.
reflexivity.
Qed.

(* The remainder of a quotient that does not overflow is finite. *)
Lemma remainder_finite :
  forall n d : float, fin n -> fin d -> b2r d <> 0 -> fin (fdiv n d) ->
  fin (fms (fdiv n d) d n) /\
  b2r (fms (fdiv n d) d n) = rnd (rnd (b2r n / b2r d) * b2r d + - b2r n).
Proof.
intros n d Fn Fd Zd Fq.
destruct (div_spec prec emax nan_div n d Fn Fd Zd) as [_ Vq].
specialize (Vq Fq).
destruct (fms_spec prec emax nan_opp nan_fma (fdiv n d) d n Fq Fd Fn) as [Ir Vr].
rewrite Vq in Ir, Vr.
assert (B : Rabs (rnd (b2r n / b2r d) * b2r d + - b2r n) <= Om).
{ assert (E : rnd (b2r n / b2r d) * b2r d + - b2r n
              = b2r d * (rnd (b2r n / b2r d) - b2r n / b2r d)) by (field; exact Zd).
  rewrite E, Rabs_mult.
  assert (Er := rnd_err_le prec emax (b2r n / b2r d)).
  assert (Et : Rabs (b2r d) * Rabs (b2r n / b2r d) = Rabs (b2r n)).
  { rewrite <- Rabs_mult. f_equal. field. exact Zd. }
  assert (U : u prec <= / 2).
  { unfold u. change (/ 2) with (bpow radix2 (-1)). apply bpow_le. lia. }
  assert (Eta : eta emin <= 1).
  { unfold eta. change 1 with (bpow radix2 0). apply bpow_le. lia. }
  assert (Bn := b2r_Omega prec emax n). assert (Bd := b2r_Omega prec emax d).
  assert (An : Rabs (b2r n) <= Om) by (apply Rabs_le; lra).
  assert (Ad : Rabs (b2r d) <= Om) by (apply Rabs_le; lra).
  assert (U0 : 0 <= u prec) by apply bpow_ge_0.
  assert (E0 : 0 <= eta emin) by apply bpow_ge_0.
  assert (D0 := Rabs_pos (b2r d)). assert (N0 := Rabs_pos (b2r n)).
  assert (T0 := Rabs_pos (b2r n / b2r d)).
  apply Rle_trans with (Rabs (b2r d) * (u prec * Rabs (b2r n / b2r d) + / 2 * eta emin)).
  - apply Rmult_le_compat_l; [exact D0|exact Er].
  - assert (K1 : Rabs (b2r d) * (u prec * Rabs (b2r n / b2r d)) = u prec * Rabs (b2r n))
      by (rewrite <- Et; ring).
    assert (K2 : u prec * Rabs (b2r n) <= / 2 * Om) by nra.
    assert (K3 : Rabs (b2r d) * (/ 2 * eta emin) <= / 2 * Om) by nra.
    rewrite Rmult_plus_distr_l, K1. lra. }
assert (F : fin (fms (fdiv n d) d n)) by (apply Ir; now apply (rnd_le_Omega prec emax)).
split; [exact F|exact (Vr F)].
Qed.

(* A quotient of finite numbers that overflows: its dividend is not zero, and the quotient is
   above Omega in magnitude. *)
Lemma overflow_facts :
  forall n d : float, fin n -> fin d -> b2r d <> 0 -> is_finite prec emax (fdiv n d) = false ->
  b2r n <> 0 /\ Om < Rabs (b2r n / b2r d).
Proof.
intros n d Fn Fd Zd Fq.
destruct (div_spec prec emax nan_div n d Fn Fd Zd) as [Iq _].
split.
- intros K. assert (I : IeeeBridge.inrange emax (rnd (b2r n / b2r d))).
  { rewrite K. unfold Rdiv. rewrite Rmult_0_l.
    rewrite round_0 by auto with typeclass_instances. unfold IeeeBridge.inrange.
    rewrite Rabs_R0. apply bpow_gt_0. }
  apply Iq in I. rewrite I in Fq. discriminate Fq.
- apply Rnot_le_lt. intros K.
  assert (I : IeeeBridge.inrange emax (rnd (b2r n / b2r d))) by now apply (rnd_le_Omega prec emax).
  apply Iq in I. rewrite I in Fq. discriminate Fq.
Qed.

Lemma sign_div_pos :
  forall x y : R, (x < 0 /\ y < 0) \/ (0 < x /\ 0 < y) -> 0 < x / y.
Proof.
intros x y [[X Y]|[X Y]]; unfold Rdiv.
- assert (/ y < 0) by (now apply Rinv_lt_0_compat). nra.
- assert (0 < / y) by (now apply Rinv_0_lt_compat). nra.
Qed.

Lemma sign_div_neg :
  forall x y : R, (x < 0 /\ 0 < y) \/ (0 < x /\ y < 0) -> x / y < 0.
Proof.
intros x y [[X Y]|[X Y]]; unfold Rdiv.
- assert (0 < / y) by (now apply Rinv_0_lt_compat). nra.
- assert (/ y < 0) by (now apply Rinv_lt_0_compat). nra.
Qed.

(* The lower output on finite operands: the rounding down of n / d in the format with
   overflow, or, for a nonzero dividend below T, the number before it. *)
Lemma div_low_finite :
  forall n d : float, fin n -> fin d -> b2r d <> 0 ->
  xv (div_low n d) = xrd prec emax (XFin (b2r n / b2r d)) \/
  (b2r n <> 0 /\ Rabs (b2r n) < T /\
   xv (div_low n d) = xpred prec emax (xrd prec emax (XFin (b2r n / b2r d)))).
Proof.
intros n d Fn Fd Zd.
assert (Fbn := b2r_format prec emax n). assert (Fbd := b2r_format prec emax d).
generalize (Omega_lt_top prec emax) (Omega_gt_0 prec emax). intros OT O0.
unfold div_low.
destruct (finite_dec prec emax (fdiv n d)) as [Fq|Fq].
- (* no overflow *)
  destruct (div_spec prec emax nan_div n d Fn Fd Zd) as [_ Vq].
  specialize (Vq Fq).
  destruct (remainder_finite n d Fn Fd Zd Fq) as [Fr Vr].
  rewrite (ftest_low_finite _ _ _ Fr Fd Fn), Vr.
  assert (Fq' : format (b2r (fdiv n d))) by apply b2r_format.
  assert (Bq := b2r_Omega prec emax (fdiv n d)).
  assert (Cq : b2r (fdiv n d) = rdn (b2r n / b2r d) \/ b2r (fdiv n d) = rup (b2r n / b2r d))
    by (rewrite Vq; apply round_DN_or_UP; auto with typeclass_instances).
  destruct (low_cases (b2r n / b2r d) (b2r (fdiv n d)) Fq' Cq) as [Above Below].
  destruct (low_test_spec (b2r n) (b2r d) Fbn Fbd Zd) as [Ltrue Lfalse].
  assert (Step : b2r n / b2r d < b2r (fdiv n d) ->
                 xv (fpred (fdiv n d)) = xrd prec emax (XFin (b2r n / b2r d))).
  { intros A. specialize (Above A).
    destruct (pred_finite prec emax (fdiv n d) Fq) as [[F [V L]]|[N L]].
    - rewrite (xval_fin prec emax _ F), V, Above. symmetry. apply (xrd_finite prec emax).
      rewrite <- Above. split; [exact L|].
      generalize (pred_le_id radix2 fexp (b2r (fdiv n d))). lra.
    - rewrite N, xval_inf. symmetry. apply (xrd_low prec emax). rewrite <- Above. exact L. }
  assert (Keep : b2r (fdiv n d) <= b2r n / b2r d ->
                 XFin (b2r (fdiv n d)) = xrd prec emax (XFin (b2r n / b2r d))).
  { intros A. specialize (Below A). rewrite (xrd_finite prec emax (b2r n / b2r d)).
    - now rewrite <- Below.
    - rewrite <- Below. split; lra. }
  destruct (low_test (rnd (rnd (b2r n / b2r d) * b2r d + - b2r n)) (b2r d) (b2r n)) eqn:Sd.
  + destruct (Ltrue eq_refl) as [A|[Nz Sm]].
    * left. rewrite <- Vq in A. exact (Step A).
    * destruct (Rlt_le_dec (b2r n / b2r d) (b2r (fdiv n d))) as [A|A].
      -- left. exact (Step A).
      -- right. split; [exact Nz|split; [exact Sm|]].
         rewrite (xv_fpred _ Fq). f_equal. exact (Keep A).
  + left. rewrite (xval_fin prec emax _ Fq). apply Keep. rewrite Vq. exact (Lfalse eq_refl).
- (* overflow: q is the infinity of the sign of the quotient, and r that of n *)
  destruct (overflow_facts n d Fn Fd Zd Fq) as [Nn Big].
  assert (Eq := div_overflow prec emax nan_div n d Fn Fd Zd Fq).
  rewrite (sign_val prec emax n Fn Nn), (sign_val prec emax d Fd Zd) in Eq.
  left. rewrite Eq, (fms_inf_l _ d n Fd Zd Fn), (sign_val prec emax d Fd Zd), (ftest_low_inf _ d n Fd).
  destruct (Rlt_bool_spec (b2r n) 0) as [Sn|Sn]; destruct (Rlt_bool_spec (b2r d) 0) as [Sd|Sd].
  + (* t > 0 *)
    assert (Tp : 0 < b2r n / b2r d) by (apply sign_div_pos; left; lra).
    rewrite Rabs_pos_eq in Big by lra.
    rewrite (Rlt_bool_false 0 (b2r d)) by lra. cbn [xorb negb andb orb].
    destruct (pred_pinf prec emax) as [Fp Vp].
    change (IeeeOperations.pinf prec emax) with (B754_infinity prec emax false) in Fp, Vp.
    rewrite (xval_fin prec emax _ Fp), Vp, (xrd_real prec emax).
    rewrite Rlt_bool_false by lra. rewrite Rlt_bool_true by lra. reflexivity.
  + (* t < 0 *)
    assert (Dp : 0 < b2r d) by (apply pos_of_nonneg; [exact Sd|exact Zd]).
    assert (Tn : b2r n / b2r d < 0) by (apply sign_div_neg; left; lra).
    rewrite Rabs_left in Big by lra.
    rewrite (Rlt_bool_true 0 (b2r d)) by lra. cbn [xorb negb andb orb].
    rewrite xval_inf, (xrd_real prec emax). rewrite Rlt_bool_true by lra. reflexivity.
  + (* t < 0 *)
    assert (Np : 0 < b2r n) by (apply pos_of_nonneg; [exact Sn|exact Nn]).
    assert (Tn : b2r n / b2r d < 0) by (apply sign_div_neg; right; lra).
    rewrite Rabs_left in Big by lra.
    rewrite (Rlt_bool_false 0 (b2r d)) by lra. cbn [xorb negb andb orb].
    rewrite xval_inf, (xrd_real prec emax). rewrite Rlt_bool_true by lra. reflexivity.
  + (* t > 0 *)
    assert (Np : 0 < b2r n) by (apply pos_of_nonneg; [exact Sn|exact Nn]).
    assert (Dp : 0 < b2r d) by (apply pos_of_nonneg; [exact Sd|exact Zd]).
    assert (Tp : 0 < b2r n / b2r d) by (apply sign_div_pos; right; lra).
    rewrite Rabs_pos_eq in Big by lra.
    rewrite (Rlt_bool_true 0 (b2r d)) by lra. cbn [xorb negb andb orb].
    destruct (pred_pinf prec emax) as [Fp Vp].
    change (IeeeOperations.pinf prec emax) with (B754_infinity prec emax false) in Fp, Vp.
    rewrite (xval_fin prec emax _ Fp), Vp, (xrd_real prec emax).
    rewrite Rlt_bool_false by lra. rewrite Rlt_bool_true by lra. reflexivity.
Qed.

Lemma div_high_finite :
  forall n d : float, fin n -> fin d -> b2r d <> 0 ->
  xv (div_high n d) = xru prec emax (XFin (b2r n / b2r d)) \/
  (b2r n <> 0 /\ Rabs (b2r n) < T /\
   xv (div_high n d) = xsucc prec emax (xru prec emax (XFin (b2r n / b2r d)))).
Proof.
intros n d Fn Fd Zd.
assert (Fbn := b2r_format prec emax n). assert (Fbd := b2r_format prec emax d).
generalize (Omega_lt_top prec emax) (Omega_gt_0 prec emax). intros OT O0.
unfold div_high.
destruct (finite_dec prec emax (fdiv n d)) as [Fq|Fq].
- destruct (div_spec prec emax nan_div n d Fn Fd Zd) as [_ Vq].
  specialize (Vq Fq).
  destruct (remainder_finite n d Fn Fd Zd Fq) as [Fr Vr].
  rewrite (ftest_high_finite _ _ _ Fr Fd Fn), Vr.
  assert (Fq' : format (b2r (fdiv n d))) by apply b2r_format.
  assert (Bq := b2r_Omega prec emax (fdiv n d)).
  assert (Cq : b2r (fdiv n d) = rdn (b2r n / b2r d) \/ b2r (fdiv n d) = rup (b2r n / b2r d))
    by (rewrite Vq; apply round_DN_or_UP; auto with typeclass_instances).
  destruct (high_cases (b2r n / b2r d) (b2r (fdiv n d)) Fq' Cq) as [Below Above].
  destruct (high_test_spec (b2r n) (b2r d) Fbn Fbd Zd) as [Htrue Hfalse].
  assert (Step : b2r (fdiv n d) < b2r n / b2r d ->
                 xv (fsucc (fdiv n d)) = xru prec emax (XFin (b2r n / b2r d))).
  { intros A. specialize (Below A).
    destruct (succ_finite prec emax (fdiv n d) Fq) as [[F [V L]]|[N L]].
    - rewrite (xval_fin prec emax _ F), V, Below. symmetry. apply (xru_finite prec emax).
      rewrite <- Below. split; [|exact L].
      generalize (succ_ge_id radix2 fexp (b2r (fdiv n d))). lra.
    - assert (Hp : xv pinf = XInf false) by reflexivity.
      rewrite N, Hp. symmetry. apply (xru_high prec emax). rewrite <- Below. exact L. }
  assert (Keep : b2r n / b2r d <= b2r (fdiv n d) ->
                 XFin (b2r (fdiv n d)) = xru prec emax (XFin (b2r n / b2r d))).
  { intros A. specialize (Above A). rewrite (xru_finite prec emax (b2r n / b2r d)).
    - now rewrite <- Above.
    - rewrite <- Above. split; lra. }
  destruct (high_test (rnd (rnd (b2r n / b2r d) * b2r d + - b2r n)) (b2r d) (b2r n)) eqn:Sd.
  + destruct (Htrue eq_refl) as [A|[Nz Sm]].
    * left. rewrite <- Vq in A. exact (Step A).
    * destruct (Rlt_le_dec (b2r (fdiv n d)) (b2r n / b2r d)) as [A|A].
      -- left. exact (Step A).
      -- right. split; [exact Nz|split; [exact Sm|]].
         rewrite (xv_fsucc _ Fq). f_equal. exact (Keep A).
  + left. rewrite (xval_fin prec emax _ Fq). apply Keep. rewrite Vq. exact (Hfalse eq_refl).
- destruct (overflow_facts n d Fn Fd Zd Fq) as [Nn Big].
  assert (Eq := div_overflow prec emax nan_div n d Fn Fd Zd Fq).
  rewrite (sign_val prec emax n Fn Nn), (sign_val prec emax d Fd Zd) in Eq.
  left. rewrite Eq, (fms_inf_l _ d n Fd Zd Fn), (sign_val prec emax d Fd Zd), (ftest_high_inf _ d n Fd).
  destruct (Rlt_bool_spec (b2r n) 0) as [Sn|Sn]; destruct (Rlt_bool_spec (b2r d) 0) as [Sd|Sd].
  + (* t > 0 *)
    assert (Tp : 0 < b2r n / b2r d) by (apply sign_div_pos; left; lra).
    rewrite Rabs_pos_eq in Big by lra.
    rewrite (Rlt_bool_false 0 (b2r d)) by lra. cbn [xorb negb andb orb].
    rewrite xval_inf, (xru_real prec emax). rewrite Rlt_bool_true by lra. reflexivity.
  + (* t < 0 *)
    assert (Dp : 0 < b2r d) by (apply pos_of_nonneg; [exact Sd|exact Zd]).
    assert (Tn : b2r n / b2r d < 0) by (apply sign_div_neg; left; lra).
    rewrite Rabs_left in Big by lra.
    rewrite (Rlt_bool_true 0 (b2r d)) by lra. cbn [xorb negb andb orb].
    destruct (succ_ninf prec emax) as [Fs Vs].
    rewrite (xval_fin prec emax _ Fs), Vs, (xru_real prec emax).
    rewrite Rlt_bool_false by lra. rewrite Rlt_bool_true by lra. reflexivity.
  + (* t < 0 *)
    assert (Np : 0 < b2r n) by (apply pos_of_nonneg; [exact Sn|exact Nn]).
    assert (Tn : b2r n / b2r d < 0) by (apply sign_div_neg; right; lra).
    rewrite Rabs_left in Big by lra.
    rewrite (Rlt_bool_false 0 (b2r d)) by lra. cbn [xorb negb andb orb].
    destruct (succ_ninf prec emax) as [Fs Vs].
    rewrite (xval_fin prec emax _ Fs), Vs, (xru_real prec emax).
    rewrite Rlt_bool_false by lra. rewrite Rlt_bool_true by lra. reflexivity.
  + (* t > 0 *)
    assert (Np : 0 < b2r n) by (apply pos_of_nonneg; [exact Sn|exact Nn]).
    assert (Dp : 0 < b2r d) by (apply pos_of_nonneg; [exact Sd|exact Zd]).
    assert (Tp : 0 < b2r n / b2r d) by (apply sign_div_pos; right; lra).
    rewrite Rabs_pos_eq in Big by lra.
    rewrite (Rlt_bool_true 0 (b2r d)) by lra. cbn [xorb negb andb orb].
    rewrite xval_inf, (xru_real prec emax). rewrite Rlt_bool_true by lra. reflexivity.
Qed.

(* The condition dividend_large of the claim, for one limb. *)
Definition div_large (n : float) : Prop := fin n -> b2r n = 0 \/ T <= Rabs (b2r n).

(* One bound of the quotient on all the operands it is used with: neither is a NaN, the divisor
   is not zero, and they are not both infinite. t is the extended quotient; the output is its
   directed rounding, or (finite operands, a nonzero dividend below T, then |t| < 2^(emax-1))
   one step beyond. *)
Lemma div_low_spec :
  (2 * prec < emax)%Z ->
  forall n d : float, is_nan prec emax n = false -> is_nan prec emax d = false ->
  xv d <> XFin 0 -> fin n \/ fin d ->
  xle (xdiv (xv n) (xv d)) (xdiv (xv n) (xv d)) = true /\
  (xv (div_low n d) = xrd prec emax (xdiv (xv n) (xv d)) \/
   (~ div_large n /\
    (exists r, xdiv (xv n) (xv d) = XFin r /\ Rabs r < bpow radix2 (emax - 1)) /\
    xv (div_low n d) = xpred prec emax (xrd prec emax (xdiv (xv n) (xv d))))).
Proof.
intros W n d Nn Nd Zd F.
destruct (finite_dec prec emax n) as [Fn|Fn]; destruct (finite_dec prec emax d) as [Fd|Fd].
- assert (Zd' : b2r d <> 0) by (intros K; apply Zd; rewrite (xval_fin prec emax d Fd), K; reflexivity).
  rewrite (xval_fin prec emax n Fn), (xval_fin prec emax d Fd). cbn [xdiv xle].
  split; [apply Rle_bool_true; apply Rle_refl|].
  destruct (div_low_finite n d Fn Fd Zd') as [E|[Nz [Sm E]]]; [now left|right].
  split; [intros K; destruct (K Fn) as [K'|K']; lra|].
  split; [|exact E].
  exists (b2r n / b2r d). split; [reflexivity|].
  assert (Ed := eta_le_abs prec emax (b2r d) (b2r_format prec emax d) Zd').
  unfold eta in Ed.
  assert (Ad : 0 < Rabs (b2r d)) by (apply Rabs_pos_lt; exact Zd').
  assert (E1 : T = bpow radix2 (2 * prec) * bpow radix2 emin) by (rewrite <- bpow_plus; f_equal; ring).
  assert (E2 : bpow radix2 (2 * prec) <= bpow radix2 (emax - 1)) by (apply bpow_le; lia).
  assert (P2 : 0 < bpow radix2 (2 * prec)) by apply bpow_gt_0.
  unfold Rdiv. rewrite Rabs_mult, Rabs_inv.
  apply Rle_lt_trans with (Rabs (b2r n) * / bpow radix2 emin).
  + apply Rmult_le_compat_l; [apply Rabs_pos|]. apply Rinv_le_contravar; [apply bpow_gt_0|exact Ed].
  + apply Rlt_le_trans with (bpow radix2 (2 * prec)); [|exact E2].
    apply (Rmult_lt_reg_r (bpow radix2 emin)); [apply bpow_gt_0|].
    rewrite Rmult_assoc, Rinv_l, Rmult_1_r by (generalize (bpow_gt_0 radix2 emin); lra).
    lra.
- (* infinite divisor: the quotient 0 *)
  destruct (not_finite_cases prec emax d Fd) as [N|[s E]]; [rewrite N in Nd; discriminate Nd|].
  subst d. rewrite (xval_fin prec emax n Fn), xval_inf. cbn [xdiv xle].
  split; [apply Rle_bool_true; apply Rle_refl|left].
  rewrite (div_low_inf_den n s Fn). symmetry. apply (xrd_0 prec emax).
- (* infinite dividend *)
  destruct (not_finite_cases prec emax n Fn) as [N|[s E]]; [rewrite N in Nn; discriminate Nn|].
  subst n.
  assert (Zd' : b2r d <> 0) by (intros K; apply Zd; rewrite (xval_fin prec emax d Fd), K; reflexivity).
  rewrite xval_inf, (xval_fin prec emax d Fd). cbn [xdiv].
  split; [destruct s, (Rlt_bool (b2r d) 0); reflexivity|left].
  rewrite (div_low_inf_num s d Fd Zd'), xval_inf, (sign_val prec emax d Fd Zd'). reflexivity.
- destruct F as [F|F]; [rewrite F in Fn; discriminate Fn|rewrite F in Fd; discriminate Fd].
Qed.

Lemma div_high_spec :
  (2 * prec < emax)%Z ->
  forall n d : float, is_nan prec emax n = false -> is_nan prec emax d = false ->
  xv d <> XFin 0 -> fin n \/ fin d ->
  xle (xdiv (xv n) (xv d)) (xdiv (xv n) (xv d)) = true /\
  (xv (div_high n d) = xru prec emax (xdiv (xv n) (xv d)) \/
   (~ div_large n /\
    (exists r, xdiv (xv n) (xv d) = XFin r /\ Rabs r < bpow radix2 (emax - 1)) /\
    xv (div_high n d) = xsucc prec emax (xru prec emax (xdiv (xv n) (xv d))))).
Proof.
intros W n d Nn Nd Zd F.
destruct (finite_dec prec emax n) as [Fn|Fn]; destruct (finite_dec prec emax d) as [Fd|Fd].
- assert (Zd' : b2r d <> 0) by (intros K; apply Zd; rewrite (xval_fin prec emax d Fd), K; reflexivity).
  rewrite (xval_fin prec emax n Fn), (xval_fin prec emax d Fd). cbn [xdiv xle].
  split; [apply Rle_bool_true; apply Rle_refl|].
  destruct (div_high_finite n d Fn Fd Zd') as [E|[Nz [Sm E]]]; [now left|right].
  split; [intros K; destruct (K Fn) as [K'|K']; lra|].
  split; [|exact E].
  exists (b2r n / b2r d). split; [reflexivity|].
  assert (Ed := eta_le_abs prec emax (b2r d) (b2r_format prec emax d) Zd').
  unfold eta in Ed.
  assert (Ad : 0 < Rabs (b2r d)) by (apply Rabs_pos_lt; exact Zd').
  assert (E1 : T = bpow radix2 (2 * prec) * bpow radix2 emin) by (rewrite <- bpow_plus; f_equal; ring).
  assert (E2 : bpow radix2 (2 * prec) <= bpow radix2 (emax - 1)) by (apply bpow_le; lia).
  assert (P2 : 0 < bpow radix2 (2 * prec)) by apply bpow_gt_0.
  unfold Rdiv. rewrite Rabs_mult, Rabs_inv.
  apply Rle_lt_trans with (Rabs (b2r n) * / bpow radix2 emin).
  + apply Rmult_le_compat_l; [apply Rabs_pos|]. apply Rinv_le_contravar; [apply bpow_gt_0|exact Ed].
  + apply Rlt_le_trans with (bpow radix2 (2 * prec)); [|exact E2].
    apply (Rmult_lt_reg_r (bpow radix2 emin)); [apply bpow_gt_0|].
    rewrite Rmult_assoc, Rinv_l, Rmult_1_r by (generalize (bpow_gt_0 radix2 emin); lra).
    lra.
- destruct (not_finite_cases prec emax d Fd) as [N|[s E]]; [rewrite N in Nd; discriminate Nd|].
  subst d. rewrite (xval_fin prec emax n Fn), xval_inf. cbn [xdiv xle].
  split; [apply Rle_bool_true; apply Rle_refl|left].
  rewrite (div_high_inf_den n s Fn). symmetry. apply (xru_0 prec emax).
- destruct (not_finite_cases prec emax n Fn) as [N|[s E]]; [rewrite N in Nn; discriminate Nn|].
  subst n.
  assert (Zd' : b2r d <> 0) by (intros K; apply Zd; rewrite (xval_fin prec emax d Fd), K; reflexivity).
  rewrite xval_inf, (xval_fin prec emax d Fd). cbn [xdiv].
  split; [destruct s, (Rlt_bool (b2r d) 0); reflexivity|left].
  rewrite (div_high_inf_num s d Fd Zd'), xval_inf, (sign_val prec emax d Fd Zd').
  destruct s, (Rlt_bool (b2r d) 0); reflexivity.
- destruct F as [F|F]; [rewrite F in Fn; discriminate Fn|rewrite F in Fd; discriminate Fd].
Qed.

(** * From the bounds of an exact range to the claims I1 to I5 *)

(* What an output bound is: the directed rounding of the bound of the exact range, or (when the
   condition large fails, for a finite bound of the range below 2^(emax - 1)) one step beyond. *)
Definition low_ok (zl : float) (lo : xreal) (large : Prop) : Prop :=
  xv zl = xrd prec emax lo \/
  (~ large /\ (exists r, lo = XFin r /\ Rabs r < bpow radix2 (emax - 1)) /\
   xv zl = xpred prec emax (xrd prec emax lo)).

Definition high_ok (zu : float) (hi : xreal) (large : Prop) : Prop :=
  xv zu = xru prec emax hi \/
  (~ large /\ (exists r, hi = XFin r /\ Rabs r < bpow radix2 (emax - 1)) /\
   xv zu = xsucc prec emax (xru prec emax hi)).

Lemma low_ok_finite :
  forall (zl : float) (r : R) (large : Prop), low_ok zl (XFin r) large -> - Om <= r <= Om -> fin zl.
Proof.
intros zl r large [E|[_ [[r' [Er' Br]] E]]] B.
- rewrite (xrd_in prec emax r B) in E. exact (xval_fin_inv prec emax zl _ E).
- inversion Er'; subst r'. rewrite (xrd_in prec emax r B) in E.
  assert (Hh := Omega_gt_half). generalize (Omega_lt_top prec emax). intros OT.
  assert (Fq : format (RD emin prec r)) by (unfold RD; apply generic_format_round; auto with typeclass_instances).
  assert (Lq : - bpow radix2 (emax - 1) <= RD emin prec r).
  { unfold RD. apply round_ge_generic; auto with typeclass_instances.
    - apply generic_format_opp. apply format_bpow_ge. lia.
    - apply Rabs_lt_inv in Br. lra. }
  assert (Uq : RD emin prec r <= Om).
  { unfold RD. apply round_le_generic; auto with typeclass_instances; [apply (format_Omega prec emax)|lra]. }
  assert (Pq : - Om <= Ulp.pred radix2 fexp (RD emin prec r)).
  { apply pred_ge_gt; auto with typeclass_instances.
    - apply generic_format_opp. apply (format_Omega prec emax).
    - lra. }
  assert (Pq2 : Ulp.pred radix2 fexp (RD emin prec r) <= RD emin prec r) by apply pred_le_id.
  rewrite (xpred_fin prec emax (RD emin prec r)) in E.
  + exact (xval_fin_inv prec emax zl _ E).
  + apply Rabs_lt. lra.
Qed.

Lemma high_ok_finite :
  forall (zu : float) (r : R) (large : Prop), high_ok zu (XFin r) large -> - Om <= r <= Om -> fin zu.
Proof.
intros zu r large [E|[_ [[r' [Er' Br]] E]]] B.
- rewrite (xru_in prec emax r B) in E. exact (xval_fin_inv prec emax zu _ E).
- inversion Er'; subst r'. rewrite (xru_in prec emax r B) in E.
  assert (Hh := Omega_gt_half). generalize (Omega_lt_top prec emax). intros OT.
  assert (Fq : format (RU emin prec r)) by (unfold RU; apply generic_format_round; auto with typeclass_instances).
  assert (Lq : RU emin prec r <= bpow radix2 (emax - 1)).
  { unfold RU. apply round_le_generic; auto with typeclass_instances.
    - apply format_bpow_ge. lia.
    - apply Rabs_lt_inv in Br. lra. }
  assert (Uq : - Om <= RU emin prec r).
  { unfold RU. apply round_ge_generic; auto with typeclass_instances;
      [apply generic_format_opp; apply (format_Omega prec emax)|lra]. }
  assert (Pq : Ulp.succ radix2 fexp (RU emin prec r) <= Om).
  { apply succ_le_lt; auto with typeclass_instances.
    - apply (format_Omega prec emax).
    - lra. }
  assert (Pq2 : RU emin prec r <= Ulp.succ radix2 fexp (RU emin prec r)) by apply succ_ge_id.
  rewrite (xsucc_fin prec emax (RU emin prec r)) in E.
  + exact (xval_fin_inv prec emax zu _ E).
  + apply Rabs_lt. lra.
Qed.

Lemma result_of_range :
  forall (S : R -> Prop) (large : Prop) (zl zu : float),
  ((forall z : R, ~ S z) -> zl = pinf /\ zu = ninf) ->
  ((exists z : R, S z) -> exists lo hi : xreal,
     range_lower S lo /\ range_upper S hi /\ low_ok zl lo large /\ high_ok zu hi large) ->
  interval_1 zl zu /\
  (interval_empty_1 zl zu <-> forall z : R, ~ S z) /\
  (forall z : R, S z -> in_interval_1 zl zu z) /\
  ((exists z : R, S z) -> forall lo hi : xreal, range_lower S lo -> range_upper S hi ->
     xle (xpred prec emax (xrd prec emax lo)) (xv zl) = true /\
     xle (xv zl) (xrd prec emax lo) = true /\
     xle (xru prec emax hi) (xv zu) = true /\
     xle (xv zu) (xsucc prec emax (xru prec emax hi)) = true /\
     (large -> xv zl = xrd prec emax lo /\ xv zu = xru prec emax hi)) /\
  (interval_bounded_1 zl zu <-> (exists z : R, S z) /\ (forall z : R, S z -> Rabs z <= omega prec emax)).
Proof.
intros S large zl zu Emp Rng.
destruct (classic (exists z : R, S z)) as [Ne|Em].
2: { assert (Em' : forall z : R, ~ S z) by (intros z Hz; apply Em; now exists z).
     destruct (Emp Em') as [Zl Zu]. rewrite Zl, Zu.
     split; [left; split; reflexivity|].
     split; [split; [intros _; exact Em'|intros _; split; reflexivity]|].
     split; [intros z Hz; elim (Em' z Hz)|].
     split; [intros K; elim (Em K)|].
     split; [intros [F _]; discriminate F|intros [K _]; elim (Em K)]. }
destruct (Rng Ne) as [lo [hi [Lo [Hi [Ol Oh]]]]].
destruct Ne as [z0 S0].
assert (Llo := proj1 Lo z0 S0). assert (Lhi := proj1 Hi z0 S0).
assert (Bl : xle (xpred prec emax (xrd prec emax lo)) (xv zl) = true /\
             xle (xv zl) (xrd prec emax lo) = true /\ (large -> xv zl = xrd prec emax lo)).
{ assert (R1 : xle lo lo = true) by exact (xle_refl_l _ _ Llo).
  assert (R2 : xle (xrd prec emax lo) (xrd prec emax lo) = true) by exact (xrd_mono prec emax _ _ R1).
  assert (P1 := xpred_xrd_le prec emax lo R1).
  destruct Ol as [E|[NL [_ E]]]; rewrite E.
  - split; [exact P1|split; [exact R2|intros _; reflexivity]].
  - split; [exact (xle_refl_l _ _ P1)|split; [exact P1|intros L; elim (NL L)]]. }
assert (Bh : xle (xru prec emax hi) (xv zu) = true /\
             xle (xv zu) (xsucc prec emax (xru prec emax hi)) = true /\ (large -> xv zu = xru prec emax hi)).
{ assert (R1 : xle hi hi = true) by exact (xle_refl_r _ _ Lhi).
  assert (R2 : xle (xru prec emax hi) (xru prec emax hi) = true) by exact (xru_mono prec emax _ _ R1).
  assert (P1 := xsucc_xru_ge prec emax hi R1).
  destruct Oh as [E|[NL [_ E]]]; rewrite E.
  - split; [exact R2|split; [exact P1|intros _; reflexivity]].
  - split; [exact P1|split; [exact (xle_refl_r _ _ P1)|intros L; elim (NL L)]]. }
assert (Cont : forall z : R, S z -> in_interval_1 zl zu z).
{ intros z Sz. unfold in_interval_1, xmember. split.
  - apply xle_trans with (xrd prec emax lo); [exact (proj1 (proj2 Bl))|].
    apply (xrd_below prec emax). exact (proj1 Lo z Sz).
  - apply xle_trans with (xru prec emax hi); [|exact (proj1 Bh)].
    apply (xru_above prec emax). exact (proj1 Hi z Sz). }
assert (NZ : interval_nonempty_1 zl zu) by exact (member_interval prec emax zl zu z0 (Cont z0 S0)).
split; [now right|].
split; [split; [intros E; elim (nonempty_not_empty prec emax zl zu NZ E)|intros K; elim (K z0 S0)]|].
split; [exact Cont|].
split.
- intros _ lo' hi' Lo' Hi'.
  rewrite (range_lower_unique S lo' lo (ex_intro _ z0 S0) Lo' Lo).
  rewrite (range_upper_unique S hi' hi (ex_intro _ z0 S0) Hi' Hi).
  destruct Bl as [A [B C]]. destruct Bh as [D [E F]].
  split; [exact A|split; [exact B|split; [exact D|split; [exact E|]]]].
  intros L. split; [exact (C L)|exact (F L)].
- split.
  + intros Bd. split; [now exists z0|].
    intros z Sz. exact (bounded_within prec emax zl zu z Bd (Cont z Sz)).
  + intros [_ W]. generalize (Omega_gt_0 prec emax). intros O0.
    assert (Wz := W z0 S0). change (omega prec emax) with Om in W, Wz. apply Rabs_le_inv in Wz.
    split.
    * destruct lo as [|[|]|r]; cbn [xle xlt xeq xopp xdiv xorb negb andb orb] in Llo; try discriminate Llo.
      -- exfalso. destruct (proj2 Lo (- Om - 1) eq_refl) as [z [Sz Lz]].
         generalize (W z Sz). intros K. apply Rabs_le_inv in K. lra.
      -- apply (low_ok_finite zl r large Ol). split.
         ++ apply Rnot_lt_le. intros K.
            destruct (proj2 Lo (- Om) ltac:(cbn [xle xlt xeq xopp xdiv xorb negb andb orb]; now apply Rlt_bool_true)) as [z [Sz Lz]].
            generalize (W z Sz). intros J. apply Rabs_le_inv in J. lra.
         ++ apply Rle_bool_inv in Llo. lra.
    * destruct hi as [|[|]|r]; cbn [xle xlt xeq xopp xdiv xorb negb andb orb] in Lhi; try discriminate Lhi.
      -- exfalso. destruct (proj2 Hi (Om + 1) eq_refl) as [z [Sz Lz]].
         generalize (W z Sz). intros K. apply Rabs_le_inv in K. lra.
      -- apply (high_ok_finite zu r large Oh). split.
         ++ apply Rle_bool_inv in Lhi. lra.
         ++ apply Rnot_lt_le. intros K.
            destruct (proj2 Hi Om ltac:(cbn [xle xlt xeq xopp xdiv xorb negb andb orb]; now apply Rlt_bool_true)) as [z [Sz Lz]].
            generalize (W z Sz). intros J. apply Rabs_le_inv in J. lra.
Qed.

(** * The kernel *)

(* The tests of the listing, by name. *)
Definition b_pos (yl : float) : bool := fle pzero yl.
Definition b_yc (yl yu : float) : bool := andb (fle yl pzero) (fle pzero yu).
Definition b_yi (yl yu : float) : bool := andb (flt yl pzero) (flt pzero yu).
Definition b_xs (xl xu : float) : bool := andb (flt xl pzero) (flt pzero xu).
Definition b_xz (xl xu : float) : bool := andb (feq xl pzero) (feq xu pzero).
Definition b_xp (xl : float) : bool := fle pzero xl.
Definition b_li (xl yl : float) : bool :=
  orb (andb (b_xp xl) (negb (b_pos yl))) (andb (negb (b_xp xl)) (b_pos yl)).
Definition b_wh (xl xu yl yu : float) : bool :=
  andb (b_yc yl yu) (andb (orb (b_xs xl xu) (b_yi yl yu)) (negb (b_xz xl xu))).
Definition b_ok (xl yl yu : float) : bool :=
  andb (andb (flt xl pinf) (flt yl pinf)) (negb (andb (feq yl pzero) (feq yu pzero))).

(* The dividends and divisors of the two bounds. *)
Definition n_low (xl xu yl : float) : float := if b_pos yl then xl else xu.
Definition d_low (xl xu yl yu : float) : float :=
  if orb (andb (b_pos yl) (fle pzero (n_low xl xu yl))) (andb (negb (b_pos yl)) (flt pzero (n_low xl xu yl)))
  then yu else yl.
Definition n_high (xl xu yl : float) : float := if b_pos yl then xu else xl.
Definition d_high (xl xu yl yu : float) : float :=
  if orb (andb (b_pos yl) (flt pzero (n_high xl xu yl))) (andb (negb (b_pos yl)) (fle pzero (n_high xl xu yl)))
  then yl else yu.

Definition sel_low (xl xu yl yu : float) : float :=
  if negb (b_wh xl xu yl yu) then
    (if negb (b_xz xl xu) then
       (if negb (andb (b_yc yl yu) (b_li xl yl)) then div_low (n_low xl xu yl) (d_low xl xu yl yu)
        else neg pinf)
     else pzero)
  else neg pinf.

Definition sel_high (xl xu yl yu : float) : float :=
  if negb (b_wh xl xu yl yu) then
    (if negb (b_xz xl xu) then
       (if negb (andb (b_yc yl yu) (negb (b_li xl yl))) then div_high (n_high xl xu yl) (d_high xl xu yl yu)
        else pinf)
     else pzero)
  else pinf.

Lemma interval_div_1_eq :
  forall xl xu yl yu : float,
  interval_div_1 xl xu yl yu =
  (if b_ok xl yl yu then sel_low xl xu yl yu else pinf,
   if b_ok xl yl yu then sel_high xl xu yl yu else neg pinf).
Proof. intros xl xu yl yu. reflexivity. Qed.

(* The tests as comparisons of extended real numbers. *)
Lemma b_pos_x : forall yl : float, b_pos yl = xle (XFin 0) (xv yl).
Proof. intros yl. unfold b_pos. now rewrite le_xval, xval_pzero. Qed.
Lemma b_xp_x : forall xl : float, b_xp xl = xle (XFin 0) (xv xl).
Proof. intros xl. unfold b_xp. now rewrite le_xval, xval_pzero. Qed.
Lemma b_yc_x : forall yl yu : float, b_yc yl yu = andb (xle (xv yl) (XFin 0)) (xle (XFin 0) (xv yu)).
Proof. intros yl yu. unfold b_yc. now rewrite 2!le_xval, xval_pzero. Qed.
Lemma b_yi_x : forall yl yu : float, b_yi yl yu = andb (xlt (xv yl) (XFin 0)) (xlt (XFin 0) (xv yu)).
Proof. intros yl yu. unfold b_yi. now rewrite 2!lt_xval, xval_pzero. Qed.
Lemma b_xs_x : forall xl xu : float, b_xs xl xu = andb (xlt (xv xl) (XFin 0)) (xlt (XFin 0) (xv xu)).
Proof. intros xl xu. unfold b_xs. now rewrite 2!lt_xval, xval_pzero. Qed.
Lemma b_xz_x : forall xl xu : float, b_xz xl xu = andb (xeq (xv xl) (XFin 0)) (xeq (xv xu) (XFin 0)).
Proof. intros xl xu. unfold b_xz. now rewrite 2!eq_xval, xval_pzero. Qed.

(* xeq with 0, xle and xlt that fail, on values that are not NaN. *)
Lemma xeq_0_true : forall a : xreal, xeq a (XFin 0) = true -> a = XFin 0.
Proof.
intros [|[|]|r]; cbn [xle xlt xeq xopp xdiv xorb negb andb orb]; intros K; try discriminate K. apply Req_bool_true_inv in K. now rewrite K.
Qed.

Lemma xeq_0_false : forall a : xreal, xeq a (XFin 0) = false -> a <> XFin 0.
Proof.
intros a K E. rewrite E in K. cbn [xle xlt xeq xopp xdiv xorb negb andb orb] in K. rewrite Req_bool_true in K by reflexivity. discriminate K.
Qed.

Lemma xle_0_false : forall a : xreal, a <> XNaN -> xle (XFin 0) a = false -> xlt a (XFin 0) = true.
Proof.
intros [|[|]|r] N K; cbn [xle xlt xeq xopp xdiv xorb negb andb orb] in *; try discriminate K; try reflexivity.
- now elim N.
- apply Rle_bool_false_inv in K. now apply Rlt_bool_true.
Qed.

Lemma xle_0_false_r : forall a : xreal, a <> XNaN -> xle a (XFin 0) = false -> xlt (XFin 0) a = true.
Proof.
intros [|[|]|r] N K; cbn [xle xlt xeq xopp xdiv xorb negb andb orb] in *; try discriminate K; try reflexivity.
- now elim N.
- apply Rle_bool_false_inv in K. now apply Rlt_bool_true.
Qed.

Lemma xlt_0_false : forall a : xreal, a <> XNaN -> xlt (XFin 0) a = false -> xle a (XFin 0) = true.
Proof.
intros [|[|]|r] N K; cbn [xle xlt xeq xopp xdiv xorb negb andb orb] in *; try discriminate K; try reflexivity.
- now elim N.
- apply Rlt_bool_false_inv in K. now apply Rle_bool_true.
Qed.

Lemma xlt_0_false_r : forall a : xreal, a <> XNaN -> xlt a (XFin 0) = false -> xle (XFin 0) a = true.
Proof.
intros [|[|]|r] N K; cbn [xle xlt xeq xopp xdiv xorb negb andb orb] in *; try discriminate K; try reflexivity.
- now elim N.
- apply Rlt_bool_false_inv in K. now apply Rle_bool_true.
Qed.

Lemma xlt_xle : forall a b : xreal, xlt a b = true -> xle a b = true.
Proof.
intros [|[|]|ra] [|[|]|rb]; cbn [xle xlt xeq xopp xdiv xorb negb andb orb]; intros K; try exact K; try discriminate K.
apply Rlt_bool_inv in K. apply Rle_bool_true. lra.
Qed.

(* The bounds of a nonempty interval are not NaN; the lower one is below +infinity and the upper
   one above -infinity. *)
Lemma nonempty_facts :
  forall a b : xreal, xnonempty a b ->
  a <> XNaN /\ b <> XNaN /\ xle a b = true /\ xlt a (XInf false) = true /\ xlt (XInf true) b = true.
Proof.
intros a b [H [K L]]. split; [|split; [|split; [exact H|split; [exact K|exact L]]]].
- intros E. rewrite E in H. discriminate H.
- intros E. rewrite E in H. destruct a as [|[|]|r]; discriminate H.
Qed.

(* A limb whose value is at least 0 and below +infinity, or at most 0 and above -infinity, is
   finite. *)
Lemma fin_of_nonneg :
  forall x : float, xle (XFin 0) (xv x) = true -> xlt (xv x) (XInf false) = true -> fin x.
Proof.
intros x A B. apply (finite_xfin prec emax). revert A B.
destruct (xv x) as [|[|]|r]; cbn [xle xlt xeq xopp xdiv xorb negb andb orb]; intros A B; try discriminate A; try discriminate B; exact I.
Qed.

Lemma fin_of_nonpos :
  forall x : float, xle (xv x) (XFin 0) = true -> xlt (XInf true) (xv x) = true -> fin x.
Proof.
intros x A B. apply (finite_xfin prec emax). revert A B.
destruct (xv x) as [|[|]|r]; cbn [xle xlt xeq xopp xdiv xorb negb andb orb]; intros A B; try discriminate A; try discriminate B; exact I.
Qed.

(* Y nonempty and not [0, 0] has a nonzero member. *)
Lemma nonzero_member :
  forall c d : xreal, xnonempty c d -> ~ (c = XFin 0 /\ d = XFin 0) ->
  exists y : R, xmember c d y /\ y <> 0.
Proof.
intros c d NY Z.
destruct (nonempty_facts c d NY) as [Nc [Nd [Lcd _]]].
destruct (xlt (XFin 0) d) eqn:D.
- destruct (member_pos c d NY D) as [y [Y P]]. exists y. split; [exact Y|lra].
- destruct (xlt c (XFin 0)) eqn:C.
  + destruct (member_neg c d NY C) as [y [Y P]]. exists y. split; [exact Y|lra].
  + exfalso. apply Z. apply xlt_0_false in D; [|exact Nd]. apply xlt_0_false_r in C; [|exact Nc].
    destruct c as [|[|]|rc]; destruct d as [|[|]|rd]; cbn [xle xlt xeq xopp xdiv xorb negb andb orb] in *; try discriminate.
    apply Rle_bool_inv in D. apply Rle_bool_inv in C. apply Rle_bool_inv in Lcd.
    split; f_equal; lra.
Qed.

(* X nonempty and not [0, 0] with 0 <= a has a member above 0, as has one with b <= 0... *)
Lemma not_zero_pos :
  forall a b : xreal, xnonempty a b -> xle (XFin 0) a = true -> ~ (a = XFin 0 /\ b = XFin 0) ->
  xlt (XFin 0) b = true.
Proof.
intros a b NX A Z. destruct (nonempty_facts a b NX) as [Na [Nb [Lab _]]].
destruct (xlt (XFin 0) b) eqn:B; [reflexivity|].
exfalso. apply Z. apply xlt_0_false in B; [|exact Nb].
destruct a as [|[|]|ra]; destruct b as [|[|]|rb]; cbn [xle xlt xeq xopp xdiv xorb negb andb orb] in *; try discriminate.
apply Rle_bool_inv in A. apply Rle_bool_inv in B. apply Rle_bool_inv in Lab.
split; f_equal; lra.
Qed.

Lemma not_zero_neg :
  forall a b : xreal, xnonempty a b -> xle b (XFin 0) = true -> ~ (a = XFin 0 /\ b = XFin 0) ->
  xlt a (XFin 0) = true.
Proof.
intros a b NX B Z. destruct (nonempty_facts a b NX) as [Na [Nb [Lab _]]].
destruct (xlt a (XFin 0)) eqn:A; [reflexivity|].
exfalso. apply Z. apply xlt_0_false_r in A; [|exact Na].
destruct a as [|[|]|ra]; destruct b as [|[|]|rb]; cbn [xle xlt xeq xopp xdiv xorb negb andb orb] in *; try discriminate.
apply Rle_bool_inv in A. apply Rle_bool_inv in B. apply Rle_bool_inv in Lab.
split; f_equal; lra.
Qed.

(* A divisor at least 0 that is not [0, 0] has d > 0. *)
Lemma pos_divisor :
  forall c d : xreal, xnonempty c d -> xle (XFin 0) c = true -> ~ (c = XFin 0 /\ d = XFin 0) ->
  xlt (XFin 0) d = true.
Proof. intros c d NY C Z. exact (not_zero_pos c d NY C Z). Qed.

Lemma neg_divisor :
  forall c d : xreal, xnonempty c d -> xle d (XFin 0) = true -> ~ (c = XFin 0 /\ d = XFin 0) ->
  xlt c (XFin 0) = true.
Proof. intros c d NY D Z. exact (not_zero_neg c d NY D Z). Qed.

(* yc false with c >= 0 gives c > 0; with d <= 0, d < 0. *)
Lemma yc_false_pos :
  forall c d : xreal, xnonempty c d -> xle (XFin 0) c = true ->
  andb (xle c (XFin 0)) (xle (XFin 0) d) = false -> xlt (XFin 0) c = true.
Proof.
intros c d NY C Y. destruct (nonempty_facts c d NY) as [Nc [Nd [Lcd _]]].
destruct (xle c (XFin 0)) eqn:K.
- rewrite ?K, andb_true_l in Y. exfalso.
  assert (D : xle (XFin 0) d = true) by exact (xle_trans _ _ _ C Lcd). congruence.
- exact (xle_0_false_r c Nc K).
Qed.

Lemma yc_false_neg :
  forall c d : xreal, xnonempty c d -> xle d (XFin 0) = true ->
  andb (xle c (XFin 0)) (xle (XFin 0) d) = false -> xlt d (XFin 0) = true.
Proof.
intros c d NY D Y. destruct (nonempty_facts c d NY) as [Nc [Nd [Lcd _]]].
destruct (xle (XFin 0) d) eqn:K.
- rewrite ?K, andb_true_r in Y. exfalso.
  assert (C : xle c (XFin 0) = true) by exact (xle_trans _ _ _ Lcd D). congruence.
- exact (xle_0_false d Nd K).
Qed.

(* The lower bound of the result, for nonempty operands with Y not [0, 0]. *)
Lemma sel_low_spec :
  (2 * prec < emax)%Z ->
  forall xl xu yl yu : float,
  interval_nonempty_1 xl xu -> interval_nonempty_1 yl yu ->
  ~ (xv yl = XFin 0 /\ xv yu = XFin 0) ->
  exists lo : xreal, range_lower (qset (xv xl) (xv xu) (xv yl) (xv yu)) lo /\
    low_ok (sel_low xl xu yl yu) lo (div_large xl /\ div_large xu).
Proof.
intros W xl xu yl yu NX NY NZ.
destruct (xnonempty_not_nan prec emax xl xu NX) as [Nxl Nxu].
destruct (xnonempty_not_nan prec emax yl yu NY) as [Nyl Nyu].
destruct (nonempty_facts _ _ NX) as [Na [Nb [Lab [Ua Lb]]]].
destruct (nonempty_facts _ _ NY) as [Nc [Nd [Lcd [Uc Ld]]]].
assert (Inf : low_ok (neg pinf) (XInf true) (div_large xl /\ div_large xu)) by (left; reflexivity).
assert (Div : forall n d : float, (n = xl \/ n = xu) ->
              is_nan prec emax n = false -> is_nan prec emax d = false ->
              xv d <> XFin 0 -> fin n \/ fin d ->
              low_ok (div_low n d) (xdiv (xv n) (xv d)) (div_large xl /\ div_large xu)).
{ intros n d En Nn Nd' Zd F.
  destruct (div_low_spec W n d Nn Nd' Zd F) as [_ [E|[NL [R E]]]]; [now left|right].
  split; [|split; [exact R|exact E]]. intros [L1 L2].
  destruct En as [En|En]; rewrite En in NL; contradiction. }
unfold sel_low.
destruct (b_wh xl xu yl yu) eqn:WH; cbn [negb].
- (* the whole line *)
  exists (XInf true). split; [|exact Inf]. apply range_lower_minf.
  unfold b_wh in WH. rewrite (b_yc_x yl yu), (b_xs_x xl xu), (b_yi_x yl yu), (b_xz_x xl xu) in WH.
  apply andb_true_iff in WH. destruct WH as [Yc WH]. apply andb_true_iff in Yc. destruct Yc as [C D].
  apply andb_true_iff in WH. destruct WH as [Wa Xz]. apply negb_true_iff in Xz.
  apply orb_true_iff in Wa. destruct Wa as [Xs|Yi].
  + apply andb_true_iff in Xs. destruct Xs as [A B].
    destruct (xlt (XFin 0) (xv yu)) eqn:Dp.
    * exact (below_neg_pos _ _ _ _ NX A C Dp).
    * apply xlt_0_false in Dp; [|exact Nd].
      exact (below_pos_neg _ _ _ _ NX B (neg_divisor _ _ NY Dp NZ) D).
  + apply andb_true_iff in Yi. destruct Yi as [C' D'].
    destruct (xlt (XFin 0) (xv xu)) eqn:B.
    * exact (below_pos_neg _ _ _ _ NX B C' D).
    * apply xlt_0_false in B; [|exact Nb].
      assert (A : xlt (xv xl) (XFin 0) = true).
      { apply (not_zero_neg _ _ NX B). intros [E1 E2]. rewrite E1, E2 in Xz. cbn [xeq] in Xz.
        rewrite Req_bool_true in Xz by reflexivity. discriminate Xz. }
      exact (below_neg_pos _ _ _ _ NX A C D').
- destruct (b_xz xl xu) eqn:XZ; cbn [negb].
  + (* X = [0, 0] *)
    rewrite (b_xz_x xl xu) in XZ. apply andb_true_iff in XZ. destruct XZ as [E1 E2].
    apply xeq_0_true in E1. apply xeq_0_true in E2.
    exists (XFin 0). split.
    * rewrite E1, E2. exact (proj1 (range_zero _ _ (nonzero_member _ _ NY NZ))).
    * left. rewrite xval_pzero. symmetry. apply (xrd_0 prec emax).
  + assert (XZ' : ~ (xv xl = XFin 0 /\ xv xu = XFin 0)).
    { intros [E1 E2]. rewrite (b_xz_x xl xu), E1, E2 in XZ. cbn [xeq] in XZ.
      rewrite Req_bool_true in XZ by reflexivity. discriminate XZ. }
    destruct (andb (b_yc yl yu) (b_li xl yl)) eqn:SL; cbn [negb].
    * (* a half-line below *)
      exists (XInf true). split; [|exact Inf]. apply range_lower_minf.
      unfold b_li in SL. rewrite (b_yc_x yl yu), (b_xp_x xl), (b_pos_x yl) in SL.
      apply andb_true_iff in SL. destruct SL as [Yc Li]. apply andb_true_iff in Yc. destruct Yc as [C D].
      apply orb_true_iff in Li. destruct Li as [Li|Li]; apply andb_true_iff in Li; destruct Li as [Xp Pn].
      -- (* a >= 0 and c < 0: then b > 0, and x / y for y -> 0 from below *)
         apply negb_true_iff in Pn. apply xle_0_false in Pn; [|exact Nc].
         exact (below_pos_neg _ _ _ _ NX (not_zero_pos _ _ NX Xp XZ') Pn D).
      -- (* a < 0 and c = 0 < d *)
         apply negb_true_iff in Xp. apply xle_0_false in Xp; [|exact Na].
         exact (below_neg_pos _ _ _ _ NX Xp C (pos_divisor _ _ NY Pn NZ)).
    * unfold d_low, n_low.
      destruct (b_pos yl) eqn:Pos; cbn [negb andb orb].
      -- (* divisor at least 0 *)
         assert (PosX : xle (XFin 0) (xv yl) = true) by (rewrite <- (b_pos_x yl); exact Pos).
         assert (D := pos_divisor _ _ NY PosX NZ).
         destruct (fle pzero xl) eqn:Xp; cbn [orb].
         ++ rewrite le_xval, xval_pzero in Xp.
            exists (xdiv (xv xl) (xv yu)). split.
            ** exact (range_lower_A _ _ _ _ NX NY Xp PosX D).
            ** apply Div; [now left|exact Nxl|exact Nyu|exact (xlt_ne_0_r _ D)|left].
               exact (fin_of_nonneg xl Xp Ua).
         ++ assert (Yc : b_yc yl yu = false).
            { unfold b_li, b_xp in SL. rewrite Pos, Xp in SL. cbn [negb andb orb] in SL.
              rewrite andb_true_r in SL. exact SL. }
            rewrite (b_yc_x yl yu) in Yc.
            assert (C := yc_false_pos _ _ NY PosX Yc).
            rewrite le_xval, xval_pzero in Xp. apply xle_0_false in Xp; [|exact Na].
            exists (xdiv (xv xl) (xv yl)). split.
            ** exact (range_lower_B _ _ _ _ NX NY Xp C).
            ** apply Div; [now left|exact Nxl|exact Nyl|exact (xlt_ne_0_r _ C)|right].
               exact (fin_of_nonneg yl (xlt_xle _ _ C) Uc).
      -- (* divisor below 0 *)
         assert (PosX : xle (XFin 0) (xv yl) = false) by (rewrite <- (b_pos_x yl); exact Pos).
         apply xle_0_false in PosX; [|exact Nc].
         assert (D0 : xle (xv yu) (XFin 0) = true).
         { destruct (xle (xv yu) (XFin 0)) eqn:K; [reflexivity|]. exfalso.
           apply xle_0_false_r in K; [|exact Nd].
           unfold b_wh in WH. rewrite XZ, (b_yc_x yl yu), (b_yi_x yl yu) in WH.
           rewrite (xlt_xle _ _ PosX), (xlt_xle _ _ K), PosX, K in WH.
           cbn [andb negb] in WH. rewrite orb_true_r in WH. cbn [andb] in WH. discriminate WH. }
         destruct (flt pzero xu) eqn:B; cbn [orb].
         ++ (* b > 0: the divisor yu, and d < 0 *)
            rewrite lt_xval, xval_pzero in B.
            assert (Dn : xlt (xv yu) (XFin 0) = true).
            { destruct (xlt (xv yu) (XFin 0)) eqn:K; [reflexivity|]. exfalso.
              apply xlt_0_false_r in K; [|exact Nd].
              assert (Yc : b_yc yl yu = true) by (rewrite (b_yc_x yl yu), (xlt_xle _ _ PosX), K; reflexivity).
              unfold b_li in SL. rewrite Yc, Pos in SL. cbn [negb andb orb] in SL.
              rewrite andb_true_r, andb_false_r, orb_false_r in SL.
              rewrite (b_xp_x xl) in SL. apply xle_0_false in SL; [|exact Na].
              unfold b_wh in WH. rewrite Yc, XZ, (b_xs_x xl xu), SL, B in WH. cbn [andb orb negb] in WH.
              discriminate WH. }
            exists (xdiv (xv xu) (xv yu)). split.
            ** exact (range_lower_neg_B _ _ _ _ NX NY B Dn).
            ** apply Div; [now right|exact Nxu|exact Nyu|exact (xlt_ne_0_l _ Dn)|right].
               exact (fin_of_nonpos yu (xlt_xle _ _ Dn) Ld).
         ++ (* b <= 0: the divisor yl *)
            rewrite lt_xval, xval_pzero in B. apply xlt_0_false in B; [|exact Nb].
            exists (xdiv (xv xu) (xv yl)). split.
            ** exact (range_lower_neg_A _ _ _ _ NX NY B D0 PosX).
            ** apply Div; [now right|exact Nxu|exact Nyl|exact (xlt_ne_0_l _ PosX)|left].
               exact (fin_of_nonpos xu B Lb).
Qed.

(* The upper bound of the result, for nonempty operands with Y not [0, 0]. *)
Lemma sel_high_spec :
  (2 * prec < emax)%Z ->
  forall xl xu yl yu : float,
  interval_nonempty_1 xl xu -> interval_nonempty_1 yl yu ->
  ~ (xv yl = XFin 0 /\ xv yu = XFin 0) ->
  exists hi : xreal, range_upper (qset (xv xl) (xv xu) (xv yl) (xv yu)) hi /\
    high_ok (sel_high xl xu yl yu) hi (div_large xl /\ div_large xu).
Proof.
intros W xl xu yl yu NX NY NZ.
destruct (xnonempty_not_nan prec emax xl xu NX) as [Nxl Nxu].
destruct (xnonempty_not_nan prec emax yl yu NY) as [Nyl Nyu].
destruct (nonempty_facts _ _ NX) as [Na [Nb [Lab [Ua Lb]]]].
destruct (nonempty_facts _ _ NY) as [Nc [Nd [Lcd [Uc Ld]]]].
assert (Inf : high_ok pinf (XInf false) (div_large xl /\ div_large xu)) by (left; reflexivity).
assert (Div : forall n d : float, (n = xl \/ n = xu) ->
              is_nan prec emax n = false -> is_nan prec emax d = false ->
              xv d <> XFin 0 -> fin n \/ fin d ->
              high_ok (div_high n d) (xdiv (xv n) (xv d)) (div_large xl /\ div_large xu)).
{ intros n d En Nn Nd' Zd F.
  destruct (div_high_spec W n d Nn Nd' Zd F) as [_ [E|[NL [R E]]]]; [now left|right].
  split; [|split; [exact R|exact E]]. intros [L1 L2].
  destruct En as [En|En]; rewrite En in NL; contradiction. }
unfold sel_high.
destruct (b_wh xl xu yl yu) eqn:WH; cbn [negb].
- (* the whole line *)
  exists (XInf false). split; [|exact Inf]. apply range_upper_pinf.
  unfold b_wh in WH. rewrite (b_yc_x yl yu), (b_xs_x xl xu), (b_yi_x yl yu), (b_xz_x xl xu) in WH.
  apply andb_true_iff in WH. destruct WH as [Yc WH]. apply andb_true_iff in Yc. destruct Yc as [C D].
  apply andb_true_iff in WH. destruct WH as [Wa Xz]. apply negb_true_iff in Xz.
  apply orb_true_iff in Wa. destruct Wa as [Xs|Yi].
  + apply andb_true_iff in Xs. destruct Xs as [A B].
    destruct (xlt (XFin 0) (xv yu)) eqn:Dp.
    * exact (above_pos_pos _ _ _ _ NX B C Dp).
    * apply xlt_0_false in Dp; [|exact Nd].
      exact (above_neg_neg _ _ _ _ NX A (neg_divisor _ _ NY Dp NZ) D).
  + apply andb_true_iff in Yi. destruct Yi as [C' D'].
    destruct (xlt (XFin 0) (xv xu)) eqn:B.
    * exact (above_pos_pos _ _ _ _ NX B C D').
    * apply xlt_0_false in B; [|exact Nb].
      assert (A : xlt (xv xl) (XFin 0) = true).
      { apply (not_zero_neg _ _ NX B). intros [E1 E2]. rewrite E1, E2 in Xz. cbn [xeq] in Xz.
        rewrite Req_bool_true in Xz by reflexivity. discriminate Xz. }
      exact (above_neg_neg _ _ _ _ NX A C' D).
- destruct (b_xz xl xu) eqn:XZ; cbn [negb].
  + (* X = [0, 0] *)
    rewrite (b_xz_x xl xu) in XZ. apply andb_true_iff in XZ. destruct XZ as [E1 E2].
    apply xeq_0_true in E1. apply xeq_0_true in E2.
    exists (XFin 0). split.
    * rewrite E1, E2. exact (proj2 (range_zero _ _ (nonzero_member _ _ NY NZ))).
    * left. rewrite xval_pzero. symmetry. apply (xru_0 prec emax).
  + assert (XZ' : ~ (xv xl = XFin 0 /\ xv xu = XFin 0)).
    { intros [E1 E2]. rewrite (b_xz_x xl xu), E1, E2 in XZ. cbn [xeq] in XZ.
      rewrite Req_bool_true in XZ by reflexivity. discriminate XZ. }
    destruct (andb (b_yc yl yu) (negb (b_li xl yl))) eqn:SV; cbn [negb].
    * (* a half-line above *)
      exists (XInf false). split; [|exact Inf]. apply range_upper_pinf.
      unfold b_li in SV. apply andb_true_iff in SV. destruct SV as [Yc Li].
      apply negb_true_iff in Li. rewrite (b_yc_x yl yu) in Yc.
      apply andb_true_iff in Yc. destruct Yc as [C D].
      apply orb_false_iff in Li. destruct Li as [L1 L2].
      destruct (b_pos yl) eqn:Pos.
      -- (* c = 0 < d, and then a >= 0 *)
         assert (PosX : xle (XFin 0) (xv yl) = true) by (rewrite <- (b_pos_x yl); exact Pos).
         rewrite andb_true_r in L2. apply negb_false_iff in L2. rewrite (b_xp_x xl) in L2.
         exact (above_pos_pos _ _ _ _ NX (not_zero_pos _ _ NX L2 XZ') C (pos_divisor _ _ NY PosX NZ)).
      -- (* c < 0 <= d, and then a < 0 *)
         assert (PosX : xle (XFin 0) (xv yl) = false) by (rewrite <- (b_pos_x yl); exact Pos).
         apply xle_0_false in PosX; [|exact Nc].
         cbn [negb] in L1. rewrite andb_true_r, (b_xp_x xl) in L1. apply xle_0_false in L1; [|exact Na].
         exact (above_neg_neg _ _ _ _ NX L1 PosX D).
    * unfold d_high, n_high.
      destruct (b_pos yl) eqn:Pos; cbn [negb andb orb].
      -- (* divisor at least 0 *)
         assert (PosX : xle (XFin 0) (xv yl) = true) by (rewrite <- (b_pos_x yl); exact Pos).
         assert (D := pos_divisor _ _ NY PosX NZ).
         destruct (flt pzero xu) eqn:B; cbn [orb].
         ++ (* b > 0: the divisor yl, and c > 0 *)
            rewrite lt_xval, xval_pzero in B.
            assert (C : xlt (XFin 0) (xv yl) = true).
            { destruct (xle (xv yl) (XFin 0)) eqn:K; [|exact (xle_0_false_r _ Nc K)]. exfalso.
              assert (Yc : b_yc yl yu = true) by (rewrite (b_yc_x yl yu), K, (xlt_xle _ _ D); reflexivity).
              unfold b_li in SV. rewrite Yc, Pos in SV. cbn [negb andb orb] in SV.
              rewrite andb_false_r, andb_true_r in SV. cbn [orb] in SV. rewrite negb_involutive in SV.
              rewrite (b_xp_x xl) in SV. apply xle_0_false in SV; [|exact Na].
              unfold b_wh in WH. rewrite Yc, XZ, (b_xs_x xl xu), SV, B in WH. cbn [andb orb negb] in WH.
              discriminate WH. }
            exists (xdiv (xv xu) (xv yl)). split.
            ** exact (range_upper_pos_B _ _ _ _ NX NY B C).
            ** apply Div; [now right|exact Nxu|exact Nyl|exact (xlt_ne_0_r _ C)|right].
               exact (fin_of_nonneg yl (xlt_xle _ _ C) Uc).
         ++ (* b <= 0: the divisor yu *)
            rewrite lt_xval, xval_pzero in B. apply xlt_0_false in B; [|exact Nb].
            exists (xdiv (xv xu) (xv yu)). split.
            ** exact (range_upper_pos_A _ _ _ _ NX NY B PosX D).
            ** apply Div; [now right|exact Nxu|exact Nyu|exact (xlt_ne_0_r _ D)|left].
               exact (fin_of_nonpos xu B Lb).
      -- (* divisor below 0 *)
         assert (PosX : xle (XFin 0) (xv yl) = false) by (rewrite <- (b_pos_x yl); exact Pos).
         apply xle_0_false in PosX; [|exact Nc].
         assert (D0 : xle (xv yu) (XFin 0) = true).
         { destruct (xle (xv yu) (XFin 0)) eqn:K; [reflexivity|]. exfalso.
           apply xle_0_false_r in K; [|exact Nd].
           unfold b_wh in WH. rewrite XZ, (b_yc_x yl yu), (b_yi_x yl yu) in WH.
           rewrite (xlt_xle _ _ PosX), (xlt_xle _ _ K), PosX, K in WH.
           cbn [andb negb] in WH. rewrite orb_true_r in WH. cbn [andb] in WH. discriminate WH. }
         destruct (fle pzero xl) eqn:Xp.
         ++ (* a >= 0: the divisor yl *)
            rewrite le_xval, xval_pzero in Xp.
            exists (xdiv (xv xl) (xv yl)). split.
            ** exact (range_upper_neg_A _ _ _ _ NX NY Xp D0 PosX).
            ** apply Div; [now left|exact Nxl|exact Nyl|exact (xlt_ne_0_l _ PosX)|left].
               exact (fin_of_nonneg xl Xp Ua).
         ++ (* a < 0: the divisor yu, and d < 0 *)
            assert (Dn : xlt (xv yu) (XFin 0) = true).
            { destruct (xlt (xv yu) (XFin 0)) eqn:K; [reflexivity|]. exfalso.
              apply xlt_0_false_r in K; [|exact Nd].
              assert (Yc : b_yc yl yu = true) by (rewrite (b_yc_x yl yu), (xlt_xle _ _ PosX), K; reflexivity).
              unfold b_li, b_xp in SV. rewrite Yc, Pos, Xp in SV. cbn [negb andb orb] in SV.
              discriminate SV. }
            rewrite le_xval, xval_pzero in Xp. apply xle_0_false in Xp; [|exact Na].
            exists (xdiv (xv xl) (xv yu)). split.
            ** exact (range_upper_neg_B _ _ _ _ NX NY Xp Dn).
            ** apply Div; [now left|exact Nxl|exact Nyu|exact (xlt_ne_0_l _ Dn)|right].
               exact (fin_of_nonpos yu (xlt_xle _ _ Dn) Ld).
Qed.

(* The kernel on canonical operands, with the exact range of the quotient: the claims I1 to I5
   (I3 and I5 in the forms of result_of_range). *)
Lemma interval_div_1_all :
  (2 * prec < emax)%Z ->
  forall xl xu yl yu : float, interval_1 xl xu -> interval_1 yl yu ->
  let '(zl, zu) := interval_div_1 xl xu yl yu in
  interval_1 zl zu /\
  (interval_empty_1 zl zu <-> forall z : R, ~ qset (xv xl) (xv xu) (xv yl) (xv yu) z) /\
  (forall z : R, qset (xv xl) (xv xu) (xv yl) (xv yu) z -> in_interval_1 zl zu z) /\
  ((exists z : R, qset (xv xl) (xv xu) (xv yl) (xv yu) z) -> forall lo hi : xreal,
     range_lower (qset (xv xl) (xv xu) (xv yl) (xv yu)) lo ->
     range_upper (qset (xv xl) (xv xu) (xv yl) (xv yu)) hi ->
     xle (xpred prec emax (xrd prec emax lo)) (xv zl) = true /\
     xle (xv zl) (xrd prec emax lo) = true /\
     xle (xru prec emax hi) (xv zu) = true /\
     xle (xv zu) (xsucc prec emax (xru prec emax hi)) = true /\
     (div_large xl /\ div_large xu -> xv zl = xrd prec emax lo /\ xv zu = xru prec emax hi)) /\
  (interval_bounded_1 zl zu <-> (exists z : R, qset (xv xl) (xv xu) (xv yl) (xv yu) z) /\
     (forall z : R, qset (xv xl) (xv xu) (xv yl) (xv yu) z -> Rabs z <= omega prec emax)).
Proof.
intros W xl xu yl yu IX IY. rewrite interval_div_1_eq. cbv beta iota.
apply result_of_range.
- intros E.
  assert (K : b_ok xl yl yu = false).
  { destruct (b_ok xl yl yu) eqn:K; [|reflexivity]. exfalso.
    unfold b_ok in K. apply andb_true_iff in K. destruct K as [K Z].
    apply andb_true_iff in K. destruct K as [Kx Ky].
    apply negb_true_iff in Z. rewrite 2!eq_xval, xval_pzero in Z.
    assert (NX : interval_nonempty_1 xl xu).
    { destruct IX as [[E1 _]|NX]; [|exact NX]. rewrite E1 in Kx. elim (diff_false_true Kx). }
    assert (NY : interval_nonempty_1 yl yu).
    { destruct IY as [[E1 _]|NY]; [|exact NY]. rewrite E1 in Ky. elim (diff_false_true Ky). }
    assert (NZ : ~ (xv yl = XFin 0 /\ xv yu = XFin 0)).
    { intros [E1 E2]. rewrite E1, E2 in Z. cbn [xeq] in Z.
      rewrite Req_bool_true in Z by reflexivity. discriminate Z. }
    destruct (xnonempty_member _ _ NX) as [x Hx].
    destruct (nonzero_member _ _ NY NZ) as [y [Hy Zy]].
    apply (E (x / y)). exists x, y.
    split; [exact Hx|split; [split; [exact Hy|exact Zy]|reflexivity]]. }
  rewrite K. split; reflexivity.
- intros [z [x [y [Hx [[Hy Zy] Ez]]]]].
  assert (NX := xmember_nonempty _ _ _ Hx). assert (NY := xmember_nonempty _ _ _ Hy).
  assert (NZ : ~ (xv yl = XFin 0 /\ xv yu = XFin 0)).
  { intros [E1 E2]. rewrite E1, E2 in Hy. destruct Hy as [H1 H2]. cbn [xle] in H1, H2.
    apply Rle_bool_inv in H1. apply Rle_bool_inv in H2. apply Zy. lra. }
  assert (K : b_ok xl yl yu = true).
  { unfold b_ok.
    destruct (nonempty_facts _ _ NX) as [_ [_ [_ [Ux _]]]].
    destruct (nonempty_facts _ _ NY) as [_ [_ [_ [Uy _]]]].
    rewrite (lt_pinf_xval prec emax xl), (lt_pinf_xval prec emax yl), Ux, Uy, 2!eq_xval, xval_pzero.
    destruct (xeq (xv yl) (XFin 0)) eqn:E1; [|reflexivity].
    destruct (xeq (xv yu) (XFin 0)) eqn:E2; [|reflexivity].
    exfalso. apply NZ. split; apply xeq_0_true; assumption. }
  rewrite K. cbv iota.
  destruct (sel_low_spec W xl xu yl yu NX NY NZ) as [lo [Lo Ol]].
  destruct (sel_high_spec W xl xu yl yu NX NY NZ) as [hi [Hi Oh]].
  exists lo, hi. split; [exact Lo|split; [exact Hi|split; [exact Ol|exact Oh]]].
Qed.

End IeeeIntervalDiv1.

(** * The generated statement *)

Theorem interval_div_1_correct : interval_div_1_spec.
Proof.
intros prec emax Hp0 He nan_opp nan_abs nan_fma nan_div Hp xl xu yl yu IX IY W.
generalize (interval_div_1_all prec emax nan_opp nan_abs nan_fma nan_div Hp W xl xu yl yu IX IY).
destruct (IeeeModel.interval_div_1 prec emax nan_opp nan_abs nan_fma nan_div xl xu yl yu)
  as [zl zu].
intros [I1 [I2 [I3 [I4 I5]]]].
split; [exact I1|split; [exact I2|split; [|split; [|intros _ _; exact I5]]]].
- intros x y Hx Hy Zy. apply I3. exists x, y.
  split; [exact Hx|split; [split; [exact Hy|exact Zy]|reflexivity]].
- intros Ne lo hi Lo Hi. destruct (I4 Ne lo hi Lo Hi) as [A [B [C [D E]]]].
  split; [exact A|split; [exact B|split; [exact C|split; [exact D|]]]].
  intros L1 L2. apply E.
  assert (ET : bpow radix2 (2 * prec) * eta (ieee_emin prec emax)
               = bpow radix2 (2 * prec + (3 - emax - prec))).
  { unfold eta, ieee_emin. rewrite <- bpow_plus. reflexivity. }
  split; intros F.
  + destruct (L1 F) as [K|K]; [now left|right]. rewrite <- ET. exact K.
  + destruct (L2 F) as [K|K]; [now left|right]. rewrite <- ET. exact K.
Qed.
