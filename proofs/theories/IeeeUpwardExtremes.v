(* The kernels of the round-up interval built on the extremes of its members, in the IEEE model,
   on all values (docs/developer/design/upward.md, "The exact operations of stage S1"): abs,
   min, max and sqr, which return a state, and width, magnitude and mignitude, which return a
   number. The theorems K_correct establish the generated statements K_spec of
   proofs/gen/UpwardStatements.v about the generated models of proofs/gen/UpwardModel.v:
   upward_abs_1, upward_min_1, upward_max_1, upward_sqr_1, upward_width_1 and
   upward_mignitude_1, upward_magnitude_1, for canonical operands, every precision and every
   choice of the NaN each operation returns.

   The statement of upward_magnitude_1 also assumes max_nl_nan_ok of max_nl (its kernel's
   "assumes:", as the statement of upward_sqr_2 does): max_nl_ok alone says nothing when the
   second operand is a NaN, so it does not give the NaN the statement asks for the empty set
   (NaN, NaN). Without it the statement would be false: a max_nl that returns +0 for a NaN
   second operand, and MAXPD's choice otherwise, has max_nl_ok (a counterexample checked in
   Rocq while this file was written). Both machine forms have max_nl_nan_ok (IeeeUpwardMax.v).

   Notation: as in IeeeUpwardExact.v. A state (u, n) is the interval [-n, u]; for the operands
   x = (xu, xn) = [a, b] and y = (yu, yn) = [c, d], a = -xval xn, b = xval xu, c = -xval yn,
   d = xval yu as extended real numbers. The empty set is (NaN, NaN). For x nonempty, with
   U = xval xu and N = xval xn, the magnitude max(U, N) is the greatest |t| for t in x, and the
   mignitude -min(U, N, 0) the least.

   What each kernel computes, and what is proved.
   - abs: the lanes (max(U, N), min(U, N, 0)), by comparisons and selections (the listing
     also compares the first lane with +inf, a test that never succeeds, and the second with
     0, which takes 0 when the lane is above it). The result is [mig, mag], exactly the set of
     the |t| for t in x: canonical, empty exactly when x is, with exact bounds, and bounded
     exactly when x is.
   - min, max: each lane the lesser (or the greater) of the two lanes, by a comparison of u
     and of -n; a NaN constant when a test of unord finds an empty operand. The results are
     [min(a, c), min(b, d)] and [max(a, c), max(b, d)], exactly the sets of the min(s, t)
     and of the max(s, t) for s in x and t in y.
   - sqr: the lanes of abs, (mag, -mig), times (mag, mig), rounded up: RU(mag^2) and
     RU(-mig^2), the stored pair of [RD(mig^2), RU(mag^2)]. Each bound is the exact bound of
     {t^2 : t in x} rounded outward.
   - width: u + n rounded up, RU(b - a): the least upper bound of the differences t - s of
     members, rounded up; a NaN for the empty set.
   - magnitude: max_nl(u, n) = max(U, N); mignitude: max(-min(u, n), 0), both exact; a NaN for
     the empty set (for magnitude, under max_nl_nan_ok).

   The proofs. A selection of floats by a comparison is the minimum or the maximum of their
   values (select_lt_xmin, select_lt_xmax of Rectangle.v), a negation the opposite
   (xval_neg), a sum or a product rounded up the exact one rounded up (add_ru_xval,
   mul_ru_xval, mul_ru_lower of IeeeUpwardOps.v). The lanes of a nonempty state are +inf or
   real numbers (xlane of IeeeUpwardProduct.v), so each lemma on extended real numbers is
   proved by the cases of the lanes and of the comparisons of real numbers that remain.
   - The set of the |t|: every |t| lies in [mig, mag] (xabs_member), and every r in [mig, mag]
     is |t| for t = r or t = -r in x (xabs_range).
   - The sets of the min(s, t) and of the max(s, t): one direction bounds min(s, t) by the
     bounds of x and y; for the other, a value z in the result is min(z, t) or min(s, z) with
     the other operand taken from y or x above z (xmin_set, xmax_set).
   - The set of the t^2: the squares of [mig, mag], with mig >= 0, have the least value
     mig^2 and the least upper bound mag^2 (+inf for an unbounded mag) (xsqr_bounds,
     xsqr_range).
   - The width is the bound of the differences of range_sub_upper (IeeeInterval1.v).
   Once the result of an exact kernel has the members of the image, the five conclusions of
   its statement follow in the same way for all of them (upward_exact_core, and its forms for
   one operand and for two): the bounds by their uniqueness (upward_bounds_of of
   IeeeUpwardExact.v), and the boundedness since the bounds of a bounded result are floats,
   at most omega in magnitude. For sqr, IeeeUpwardRange.upward_arith_facts does the same with
   rounded bounds. *)
From Stdlib Require Import Reals ZArith Bool Lia Lra Psatz.
From Flocq Require Import Core Binary.
From Kairn Require Import IeeeBridge IeeeVocabulary IeeeOps IeeeExt IeeeDirected.
From Kairn Require Import Rectangle IeeeIntervalVocabulary IeeeInterval1 IeeeIntervalExact.
From Kairn Require Import IeeeUpwardVocabulary IeeeUpwardMax IeeeUpwardOps IeeeUpwardProduct.
From Kairn Require Import IeeeUpwardExact IeeeUpwardRange.
From Kairn Require IeeeOperations IeeeUpwardOperations IeeeUpwardOps2.
From Kairn.Gen Require Import UpwardStatements.
From Kairn.Gen Require UpwardModel.
Open Scope R_scope.

(** * Facts on extended real numbers *)

(* The comparisons of real numbers left once the extended real numbers are given by cases,
   then linear arithmetic. *)
Local Ltac xr_finish :=
  repeat match goal with
         | |- _ -> _ => intro
         | |- _ /\ _ => split
         | H : _ /\ _ |- _ => destruct H
         end;
  try discriminate; try reflexivity; try assumption;
  try lra; try (exfalso; lra); try (f_equal; lra).

Local Ltac xr :=
  try unfold xmember in *; try unfold xnonempty in *;
  try unfold xmax in *; try unfold xmin in *;
  repeat match goal with
  | H : context [xle _ _] |- _ => revert H
  | H : context [xlt _ _] |- _ => revert H
  | H : context [xeq _ _] |- _ => revert H
  end;
  cbn;
  repeat match goal with
  | |- context [Rle_bool ?x ?y] => destruct (Rle_bool_spec x y); cbn
  | |- context [Rlt_bool ?x ?y] => destruct (Rlt_bool_spec x y); cbn
  | |- context [Req_bool ?x ?y] => destruct (Req_bool_spec x y); cbn
  end;
  xr_finish.

(* The bounds of a nonempty interval are not NaN, so each is at most itself. *)
Lemma xnonempty_refl_l : forall a b : xreal, xnonempty a b -> xle a a = true.
Proof. intros a b [H _]. exact (xle_refl_l a b H). Qed.

Lemma xnonempty_refl_r : forall a b : xreal, xnonempty a b -> xle b b = true.
Proof. intros a b [H _]. exact (xle_refl_r a b H). Qed.

Lemma xmin_pinf : forall v : xreal, xmin v (XInf false) = v.
Proof. intros [|[|]|r]; reflexivity. Qed.

Lemma xle_xmin :
  forall v w1 w2 : xreal, xle v w1 = true -> xle v w2 = true -> xle v (xmin w1 w2) = true.
Proof. intros v w1 w2 H K. unfold xmin. now destruct (xlt w2 w1). Qed.

Lemma xmax_xle :
  forall v w1 w2 : xreal, xle w1 v = true -> xle w2 v = true -> xle (xmax w1 w2) v = true.
Proof. intros v w1 w2 H K. unfold xmax. now destruct (xlt w1 w2). Qed.

(* A lane is +inf or a real number; so is the lesser of two, and with 0 a real number <= 0. *)
Lemma xmin_lane : forall v w : xreal, xlane v -> xlane w -> xlane (xmin v w).
Proof. intros v w Lv Lw. destruct (xmin_cases v w) as [E|E]; rewrite E; assumption. Qed.

Lemma xmin_lane_0 : forall v : xreal, xlane v -> exists r : R, xmin v (XFin 0) = XFin r /\ r <= 0.
Proof.
intros v [E|[r E]]; subst v; unfold xmin; cbn.
- exists 0. split; [reflexivity|lra].
- destruct (Rlt_bool_spec 0 r); [exists 0|exists r]; split; (reflexivity || lra).
Qed.

Lemma upward_abs_sq : forall x : R, Rabs x * Rabs x = x * x.
Proof.
intros x. destruct (Rle_or_lt 0 x) as [H|H]; [rewrite (Rabs_pos_eq x H)|rewrite (Rabs_left x H)];
  ring.
Qed.

(* A member of [c, d] stays one when it is raised to a value at most d, or lowered to a value
   at least c. *)
Lemma xmember_max_r :
  forall (c d : xreal) (m z : R), xmember c d m -> xle (XFin z) d = true -> xmember c d (Rmax z m).
Proof.
intros c d m z [Pm Qm] Qz. split.
- apply (xle_trans c (XFin m)); [exact Pm|]. cbn. apply Rle_bool_true. apply Rmax_r.
- destruct (Rle_or_lt z m) as [L|L].
  + rewrite (Rmax_right z m L). exact Qm.
  + rewrite (Rmax_left z m (Rlt_le _ _ L)). exact Qz.
Qed.

Lemma xmember_min_r :
  forall (c d : xreal) (m z : R), xmember c d m -> xle c (XFin z) = true -> xmember c d (Rmin z m).
Proof.
intros c d m z [Pm Qm] Pz. split.
- destruct (Rle_or_lt z m) as [L|L].
  + rewrite (Rmin_left z m L). exact Pz.
  + rewrite (Rmin_right z m (Rlt_le _ _ L)). exact Pm.
- apply (xle_trans _ (XFin m)); [|exact Qm]. cbn. apply Rle_bool_true. apply Rmin_r.
Qed.

(** ** The absolute values of the members *)

(* For the lanes U and N of a nonempty state, [-N, U]: every |t| lies in [mig, mag], with
   mag = max(U, N) and mig = -min(U, N, 0). *)
Lemma xabs_member :
  forall (U N : xreal) (x : R), xlane U -> xlane N ->
  xmember (xopp N) U x -> xmember (xopp (xmin (xmin U N) (XFin 0))) (xmax U N) (Rabs x).
Proof.
intros U N x LU LN Hx.
destruct (Rle_or_lt 0 x) as [S|S]; [rewrite (Rabs_pos_eq x S)|rewrite (Rabs_left x S)];
  revert Hx; destruct LU as [EU|[u EU]]; destruct LN as [EN|[n EN]]; subst; xr.
Qed.

Lemma xmig_nonneg :
  forall (U N : xreal) (z : R), xlane U -> xlane N ->
  xle (xopp (xmin (xmin U N) (XFin 0))) (XFin z) = true -> 0 <= z.
Proof.
intros U N z LU LN H. revert H.
destruct LU as [EU|[u EU]]; destruct LN as [EN|[n EN]]; subst; xr.
Qed.

(* Every r in [mig, mag] is |t| for a t of [-N, U]: t = r when r <= U, else t = -r. *)
Lemma xabs_range :
  forall (U N : xreal) (z : R), xlane U -> xlane N ->
  xmember (xopp (xmin (xmin U N) (XFin 0))) (xmax U N) z ->
  exists x : R, xmember (xopp N) U x /\ z = Rabs x.
Proof.
intros U N z LU LN H.
assert (Z : 0 <= z) by exact (xmig_nonneg U N z LU LN (proj1 H)).
destruct (xle (XFin z) U) eqn:K.
- exists z. rewrite (Rabs_pos_eq z Z). split; [|reflexivity].
  revert H K. destruct LU as [EU|[u EU]]; destruct LN as [EN|[n EN]]; subst; xr.
- exists (- z). rewrite Rabs_Ropp, (Rabs_pos_eq z Z). split; [|reflexivity].
  revert H K. destruct LU as [EU|[u EU]]; destruct LN as [EN|[n EN]]; subst; xr.
Qed.

Lemma xabs_set :
  forall U N : xreal, xlane U -> xlane N ->
  forall z : R,
  range_1 (fun x : R => Rabs x) (xmember (xopp N) U) z <->
  xmember (xopp (xmin (xmin U N) (XFin 0))) (xmax U N) z.
Proof.
intros U N LU LN z. split.
- intros [x [Hx E]]. cbv beta in E. subst z. exact (xabs_member U N x LU LN Hx).
- intros Hz. exact (xabs_range U N z LU LN Hz).
Qed.

Lemma xabs_nonempty :
  forall U N : xreal, xlane U -> xlane N -> xnonempty (xopp N) U ->
  xnonempty (xopp (xmin (xmin U N) (XFin 0))) (xmax U N).
Proof.
intros U N LU LN NX. destruct (xnonempty_member _ _ NX) as [m Hm].
exact (upward_xmember_xnonempty _ _ _ (xabs_member U N m LU LN Hm)).
Qed.

(* So mig and mag are the bounds of the set of the |t|. *)
Lemma xabs_bounds :
  forall U N : xreal, xlane U -> xlane N -> xnonempty (xopp N) U ->
  (forall lo : xreal, range_lower (range_1 (fun x : R => Rabs x) (xmember (xopp N) U)) lo ->
   lo = xopp (xmin (xmin U N) (XFin 0))) /\
  (forall hi : xreal, range_upper (range_1 (fun x : R => Rabs x) (xmember (xopp N) U)) hi ->
   hi = xmax U N).
Proof.
intros U N LU LN NX.
assert (MN := xabs_nonempty U N LU LN NX).
destruct (xnonempty_member _ _ NX) as [m Hm].
assert (Ex : exists z : R, range_1 (fun x : R => Rabs x) (xmember (xopp N) U) z)
  by (exists (Rabs m), m; split; [exact Hm|reflexivity]).
assert (S : forall z : R, xmember (xopp (xmin (xmin U N) (XFin 0))) (xmax U N) z <->
                          range_1 (fun x : R => Rabs x) (xmember (xopp N) U) z)
  by (intros z; exact (iff_sym (xabs_set U N LU LN z))).
split.
- intros lo L. apply (range_lower_unique _ _ _ Ex L).
  exact (range_lower_ext _ _ _ S (range_member_lower _ _ MN)).
- intros hi H. apply (range_upper_unique _ _ _ Ex H).
  exact (range_upper_ext _ _ _ S (range_member_upper _ _ MN)).
Qed.

(* The lesser of two lanes with the selections of the listing of mignitude. *)
Lemma xmig_eq :
  forall U N : xreal, xlane U -> xlane N ->
  xmax (xopp (xmin N U)) (XFin 0) = xopp (xmin (xmin U N) (XFin 0)).
Proof.
intros U N [EU|[u EU]] [EN|[n EN]]; subst; xr.
Qed.

(** ** The least and the greatest of two members *)

Lemma xmin_set :
  forall a b c d : xreal, xnonempty a b -> xnonempty c d ->
  forall z : R,
  range_2 (fun x y : R => Rmin x y) (xmember a b) (xmember c d) z <->
  xmember (xmin c a) (xmin d b) z.
Proof.
intros a b c d NX NY z.
assert (Ra := xnonempty_refl_l a b NX). assert (Rb := xnonempty_refl_r a b NX).
assert (Rc := xnonempty_refl_l c d NY). assert (Rd := xnonempty_refl_r c d NY).
split.
- intros [x [y [[Px Qx] [[Py Qy] E]]]]. cbv beta in E. subst z.
  destruct (Rle_or_lt x y) as [L|L].
  + rewrite (Rmin_left x y L). split.
    * exact (xle_trans _ _ _ (xmin_le_r c a Rc Ra) Px).
    * apply xle_xmin; [|exact Qx].
      apply (xle_trans _ (XFin y)); [cbn; now apply Rle_bool_true|exact Qy].
  + rewrite (Rmin_right x y (Rlt_le _ _ L)). split.
    * exact (xle_trans _ _ _ (xmin_le_l c a Rc Ra) Py).
    * apply xle_xmin; [exact Qy|].
      apply (xle_trans _ (XFin x)); [cbn; apply Rle_bool_true; lra|exact Qx].
- intros [P Q].
  assert (Qd : xle (XFin z) d = true) by exact (xle_trans _ _ _ Q (xmin_le_l d b Rd Rb)).
  assert (Qb : xle (XFin z) b = true) by exact (xle_trans _ _ _ Q (xmin_le_r d b Rd Rb)).
  unfold xmin in P. revert P. destruct (xlt a c); intros P.
  + destruct (xnonempty_member c d NY) as [m Hm].
    exists z, (Rmax z m). split; [split; assumption|split; [exact (xmember_max_r c d m z Hm Qd)|]].
    cbv beta. symmetry. apply Rmin_left. apply Rmax_l.
  + destruct (xnonempty_member a b NX) as [m Hm].
    exists (Rmax z m), z. split; [exact (xmember_max_r a b m z Hm Qb)|split; [split; assumption|]].
    cbv beta. symmetry. apply Rmin_right. apply Rmax_l.
Qed.

Lemma xmax_set :
  forall a b c d : xreal, xnonempty a b -> xnonempty c d ->
  forall z : R,
  range_2 (fun x y : R => Rmax x y) (xmember a b) (xmember c d) z <->
  xmember (xmax a c) (xmax b d) z.
Proof.
intros a b c d NX NY z.
assert (Ra := xnonempty_refl_l a b NX). assert (Rb := xnonempty_refl_r a b NX).
assert (Rc := xnonempty_refl_l c d NY). assert (Rd := xnonempty_refl_r c d NY).
split.
- intros [x [y [[Px Qx] [[Py Qy] E]]]]. cbv beta in E. subst z.
  destruct (Rle_or_lt x y) as [L|L].
  + rewrite (Rmax_right x y L). split.
    * apply xmax_xle; [|exact Py].
      apply (xle_trans _ (XFin x)); [exact Px|cbn; now apply Rle_bool_true].
    * exact (xle_trans _ _ _ Qy (xmax_ge_r b d Rb Rd)).
  + rewrite (Rmax_left x y (Rlt_le _ _ L)). split.
    * apply xmax_xle; [exact Px|].
      apply (xle_trans _ (XFin y)); [exact Py|cbn; apply Rle_bool_true; lra].
    * exact (xle_trans _ _ _ Qx (xmax_ge_l b d Rb Rd)).
- intros [P Q].
  assert (Pa : xle a (XFin z) = true) by exact (xle_trans _ _ _ (xmax_ge_l a c Ra Rc) P).
  assert (Pc : xle c (XFin z) = true) by exact (xle_trans _ _ _ (xmax_ge_r a c Ra Rc) P).
  unfold xmax in Q. revert Q. destruct (xlt b d); intros Q.
  + destruct (xnonempty_member a b NX) as [m Hm].
    exists (Rmin z m), z. split; [exact (xmember_min_r a b m z Hm Pa)|split; [split; assumption|]].
    cbv beta. symmetry. apply Rmax_right. apply Rmin_l.
  + destruct (xnonempty_member c d NY) as [m Hm].
    exists z, (Rmin z m). split; [split; assumption|split; [exact (xmember_min_r c d m z Hm Pc)|]].
    cbv beta. symmetry. apply Rmax_left. apply Rmin_l.
Qed.

(** ** The squares of the members *)

(* The squares of [p, q], with 0 <= p: the least is p^2, the least upper bound q^2. *)
Lemma xsqr_bounds :
  forall (p : R) (q : xreal), 0 <= p -> xnonempty (XFin p) q ->
  range_lower (range_1 (fun w : R => w * w) (xmember (XFin p) q)) (XFin (p * p)) /\
  range_upper (range_1 (fun w : R => w * w) (xmember (XFin p) q)) (xmul q q).
Proof.
intros p q P N. split; [split|].
- intros z [w [[Pw _] E]]. cbv beta in E. subst z. cbn in Pw. apply Rle_bool_inv in Pw.
  cbn. apply Rle_bool_true. apply Rmult_le_compat; lra.
- intros t T. cbn in T. apply Rlt_bool_inv in T. exists (p * p). split; [|exact T].
  exists p. split; [exact (xmember_lower p q N)|reflexivity].
- assert (N' := N). destruct N' as [Hpq [_ Hq]].
  destruct q as [|[|]|r]; try discriminate Hq; try discriminate Hpq.
  + (* q = +inf: the squares are unbounded *)
    split; [intros z _; reflexivity|].
    intros t _. set (w := Rmax p (Rabs t + 1)).
    assert (W : Rabs t + 1 <= w) by apply Rmax_r.
    exists (w * w). split.
    * exists w. split; [split|reflexivity].
      -- cbn. apply Rle_bool_true. apply Rmax_l.
      -- reflexivity.
    * generalize (Rle_abs t) (Rabs_pos t). intros A B.
      apply Rlt_le_trans with w; [lra|].
      rewrite <- (Rmult_1_r w) at 1. apply Rmult_le_compat_l; lra.
  + (* q = r *)
    cbn [xmul]. cbn in Hpq. apply Rle_bool_inv in Hpq. split.
    * intros z [w [[Pw Qw] E]]. cbv beta in E. subst z. cbn in Pw, Qw.
      apply Rle_bool_inv in Pw. apply Rle_bool_inv in Qw.
      cbn. apply Rle_bool_true. apply Rmult_le_compat; lra.
    * intros t T. cbn in T. apply Rlt_bool_inv in T. exists (r * r). split; [|exact T].
      exists r. split; [exact (xmember_upper (XFin p) r N)|reflexivity].
Qed.

(* The squares of the members of [-N, U] are the squares of [mig, mag]: their bounds are
   q^2 and mag^2, with q = min(U, N, 0) = -mig. *)
Lemma xsqr_range :
  forall U N : xreal, xlane U -> xlane N -> xnonempty (xopp N) U ->
  range_lower (range_1 (fun x : R => x * x) (xmember (xopp N) U))
              (xmul (xmin (xmin U N) (XFin 0)) (xmin (xmin U N) (XFin 0))) /\
  range_upper (range_1 (fun x : R => x * x) (xmember (xopp N) U)) (xmul (xmax U N) (xmax U N)).
Proof.
intros U N LU LN NX.
destruct (xmin_lane_0 (xmin U N) (xmin_lane U N LU LN)) as [q [Eq Hq]].
assert (S : forall z : R,
            range_1 (fun w : R => w * w) (xmember (XFin (- q)) (xmax U N)) z <->
            range_1 (fun x : R => x * x) (xmember (xopp N) U) z).
{ intros z. split.
  - intros [w [Hw E]]. cbv beta in E.
    assert (Hw' : xmember (xopp (xmin (xmin U N) (XFin 0))) (xmax U N) w)
      by (rewrite Eq; exact Hw).
    destruct (xabs_range U N w LU LN Hw') as [x [Hx Ew]].
    exists x. split; [exact Hx|]. cbv beta. rewrite E, Ew. apply upward_abs_sq.
  - intros [x [Hx E]]. cbv beta in E. exists (Rabs x). split.
    + generalize (xabs_member U N x LU LN Hx). rewrite Eq. intros H. exact H.
    + cbv beta. rewrite E. symmetry. apply upward_abs_sq. }
assert (Nm : xnonempty (XFin (- q)) (xmax U N)).
{ generalize (xabs_nonempty U N LU LN NX). rewrite Eq. intros H. exact H. }
destruct (xsqr_bounds (- q) (xmax U N) ltac:(lra) Nm) as [L H].
rewrite Eq. cbn [xmul]. split.
- replace (q * q) with (- q * - q) by ring. exact (range_lower_ext _ _ _ S L).
- exact (range_upper_ext _ _ _ S H).
Qed.

(** * The five conclusions of an exact kernel *)

Section Exact.
Variable prec emax : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.
Context {prec_lt_emax_ : BinarySingleNaN.Prec_lt_emax prec emax}.
Notation float := (binary_float prec emax).
Notation xv := (@xval prec emax).

(* A result whose members are those of [lo, hi] when the operands are nonempty: E stands for
   an empty operand, N for nonempty operands, A for the image of the operands. *)
Lemma upward_exact_core :
  forall (A : R -> Prop) (E N : Prop) (zu zn : float) (lo hi : xreal),
  E \/ N -> (N -> exists z : R, A z) ->
  (E -> upward_empty_1 zu zn) ->
  (N -> xopp (xv zn) = lo /\ xv zu = hi /\ forall z : R, A z <-> xmember lo hi z) ->
  upward_1 zu zn /\
  (upward_empty_1 zu zn <-> E) /\
  (N -> forall z : R, A z -> in_upward_1 zu zn z) /\
  (N -> forall lo' hi' : xreal, range_lower A lo' -> range_upper A hi' ->
        xopp (xv zn) = lo' /\ xv zu = hi') /\
  (N -> upward_bounded_1 zu zn -> forall z : R, A z -> Rabs z <= omega prec emax).
Proof.
intros A E N zu zn lo hi EN NA EZ NZ.
assert (MZ : N -> upward_nonempty_1 zu zn /\ forall z : R, A z <-> in_upward_1 zu zn z).
{ intros HN. destruct (NZ HN) as [El [Eu Rm]].
  assert (S : forall z : R, A z <-> in_upward_1 zu zn z)
    by (intros z; unfold in_upward_1; rewrite El, Eu; exact (Rm z)).
  split; [|exact S].
  destruct (NA HN) as [m Hm].
  exact (upward_xmember_xnonempty _ _ m (proj1 (S m) Hm)). }
split; [|split; [|split; [|split]]].
- destruct EN as [HE|HN]; [left; exact (EZ HE)|right; exact (proj1 (MZ HN))].
- split; [|exact EZ]. intros K. destruct EN as [HE|HN]; [exact HE|].
  elim (upward_empty_not_nonempty prec emax zu zn K (proj1 (MZ HN))).
- intros HN z Hz. exact (proj1 (proj2 (MZ HN) z) Hz).
- intros HN lo' hi' L H.
  exact (upward_bounds_of prec emax A zu zn (proj1 (MZ HN)) (proj2 (MZ HN)) lo' hi' L H).
- intros HN [Fu Fn] z Hz. apply (proj2 (MZ HN)) in Hz. unfold in_upward_1, xmember in Hz.
  rewrite (upward_xval_finite prec emax zu Fu), (upward_xval_finite prec emax zn Fn) in Hz.
  cbn [xopp xle] in Hz. destruct Hz as [H1 H2].
  apply Rle_bool_inv in H1. apply Rle_bool_inv in H2.
  generalize (b2r_Omega prec emax zu) (b2r_Omega prec emax zn). unfold val in *.
  intros P Q. change (omega prec emax) with (Omega prec emax). apply Rabs_le. lra.
Qed.

(* The statement of an exact kernel of one operand, f its function. *)
Lemma upward_unary_exact :
  forall (f : R -> R) (xu xn zu zn : float) (lo hi : xreal),
  upward_1 xu xn ->
  (upward_empty_1 xu xn -> upward_empty_1 zu zn) ->
  (upward_nonempty_1 xu xn -> xopp (xv zn) = lo /\ xv zu = hi /\
   forall z : R, range_1 f (in_upward_1 xu xn) z <-> xmember lo hi z) ->
  (upward_bounded_1 xu xn -> upward_bounded_1 zu zn) ->
  upward_1 zu zn /\
  (upward_empty_1 zu zn <-> upward_empty_1 xu xn) /\
  (forall x : R, in_upward_1 xu xn x -> in_upward_1 zu zn (f x)) /\
  (upward_nonempty_1 xu xn ->
   forall lo hi : xreal,
   range_lower (range_1 f (in_upward_1 xu xn)) lo ->
   range_upper (range_1 f (in_upward_1 xu xn)) hi ->
   xopp (xv zn) = lo /\ xv zu = hi) /\
  (upward_bounded_1 xu xn ->
   (upward_bounded_1 zu zn <->
    forall z : R, range_1 f (in_upward_1 xu xn) z -> Rabs z <= omega prec emax)).
Proof.
intros f xu xn zu zn lo hi CX EZ NZ BZ.
assert (NA : upward_nonempty_1 xu xn -> exists z : R, range_1 f (in_upward_1 xu xn) z).
{ intros NX. destruct (upward_nonempty_member prec emax xu xn NX) as [m Hm].
  exists (f m), m. split; [exact Hm|reflexivity]. }
destruct (upward_exact_core (range_1 f (in_upward_1 xu xn)) (upward_empty_1 xu xn)
            (upward_nonempty_1 xu xn) zu zn lo hi CX NA EZ NZ) as [I1 [I2 [I3 [I4 I5]]]].
split; [exact I1|split; [exact I2|split; [|split; [exact I4|]]]].
- intros x Hx. destruct CX as [EX|NX].
  + elim (upward_empty_no_member prec emax xu xn x EX Hx).
  + apply (I3 NX). exists x. split; [exact Hx|reflexivity].
- intros BX. assert (NX := upward_bounded_nonempty prec emax xu xn CX BX).
  split; [exact (I5 NX)|intros _; exact (BZ BX)].
Qed.

(* The statement of an exact kernel of two operands, f its function. *)
Lemma upward_binary_exact :
  forall (f : R -> R -> R) (xu xn yu yn zu zn : float) (lo hi : xreal),
  upward_1 xu xn -> upward_1 yu yn ->
  (upward_empty_1 xu xn \/ upward_empty_1 yu yn -> upward_empty_1 zu zn) ->
  (upward_nonempty_1 xu xn -> upward_nonempty_1 yu yn ->
   xopp (xv zn) = lo /\ xv zu = hi /\
   forall z : R, range_2 f (in_upward_1 xu xn) (in_upward_1 yu yn) z <-> xmember lo hi z) ->
  (upward_bounded_1 xu xn -> upward_bounded_1 yu yn -> upward_bounded_1 zu zn) ->
  upward_1 zu zn /\
  (upward_empty_1 zu zn <-> upward_empty_1 xu xn \/ upward_empty_1 yu yn) /\
  (forall x y : R, in_upward_1 xu xn x -> in_upward_1 yu yn y -> in_upward_1 zu zn (f x y)) /\
  (upward_nonempty_1 xu xn -> upward_nonempty_1 yu yn ->
   forall lo hi : xreal,
   range_lower (range_2 f (in_upward_1 xu xn) (in_upward_1 yu yn)) lo ->
   range_upper (range_2 f (in_upward_1 xu xn) (in_upward_1 yu yn)) hi ->
   xopp (xv zn) = lo /\ xv zu = hi) /\
  (upward_bounded_1 xu xn -> upward_bounded_1 yu yn ->
   (upward_bounded_1 zu zn <->
    forall z : R, range_2 f (in_upward_1 xu xn) (in_upward_1 yu yn) z ->
    Rabs z <= omega prec emax)).
Proof.
intros f xu xn yu yn zu zn lo hi CX CY EZ NZ BZ.
assert (NA : upward_nonempty_1 xu xn /\ upward_nonempty_1 yu yn ->
             exists z : R, range_2 f (in_upward_1 xu xn) (in_upward_1 yu yn) z).
{ intros [NX NY].
  destruct (upward_nonempty_member prec emax xu xn NX) as [m Hm].
  destruct (upward_nonempty_member prec emax yu yn NY) as [p Hp].
  exists (f m p), m, p. split; [exact Hm|split; [exact Hp|reflexivity]]. }
destruct (upward_exact_core (range_2 f (in_upward_1 xu xn) (in_upward_1 yu yn))
            (upward_empty_1 xu xn \/ upward_empty_1 yu yn)
            (upward_nonempty_1 xu xn /\ upward_nonempty_1 yu yn) zu zn lo hi
            (upward_states_cases prec emax xu xn yu yn CX CY) NA EZ
            (fun H => NZ (proj1 H) (proj2 H))) as [I1 [I2 [I3 [I4 I5]]]].
split; [exact I1|split; [exact I2|split; [|split]]].
- intros x y Hx Hy. destruct CX as [EX|NX].
  + elim (upward_empty_no_member prec emax xu xn x EX Hx).
  + destruct CY as [EY|NY]; [elim (upward_empty_no_member prec emax yu yn y EY Hy)|].
    apply (I3 (conj NX NY)). exists x, y. split; [exact Hx|split; [exact Hy|reflexivity]].
- intros NX NY. exact (I4 (conj NX NY)).
- intros BX BY.
  assert (NX := upward_bounded_nonempty prec emax xu xn CX BX).
  assert (NY := upward_bounded_nonempty prec emax yu yn CY BY).
  split; [exact (I5 (conj NX NY))|intros _; exact (BZ BX BY)].
Qed.

(** * The lanes of the listings *)

Notation flt := (IeeeOperations.lt prec emax).
Notation pinf := (IeeeOperations.pinf prec emax).
Notation pzero := (IeeeOperations.pzero prec emax).

(* The lanes of abs: (max(U, N), min(U, N, 0)), whatever the operand. *)
Lemma abs_lane_values :
  forall xu xn : float,
  xv (if flt pinf (if flt xu xn then xn else xu) then pinf else (if flt xu xn then xn else xu)) =
  xmax (xv xu) (xv xn) /\
  xv (if flt pzero (if flt xn xu then xn else xu) then pzero else (if flt xn xu then xn else xu)) =
  xmin (xmin (xv xu) (xv xn)) (XFin 0).
Proof.
intros xu xn. split.
- rewrite (select_lt_xmin prec emax _ pinf), (select_lt_xmax prec emax xu xn).
  change (xv pinf) with (XInf false). apply xmin_pinf.
- rewrite (select_lt_xmin prec emax _ pzero), (select_lt_xmin prec emax xu xn). reflexivity.
Qed.

End Exact.

(** * The generated statements *)

Theorem upward_abs_1_correct : upward_abs_1_spec.
Proof.
intros prec emax Hp He xu xn CX.
unfold UpwardModel.upward_abs_1. cbv beta iota zeta.
destruct (abs_lane_values prec emax xu xn) as [Vu Vn].
apply (upward_unary_exact prec emax (fun x : R => Rabs x) xu xn _ _
         (xopp (xmin (xmin (xval xu) (xval xn)) (XFin 0))) (xmax (xval xu) (xval xn)) CX).
- (* the empty set stays empty: max and min of NaNs *)
  intros E. destruct (upward_empty_xval prec emax xu xn E) as [A B].
  split; apply (proj1 (upward_xval_nan prec emax _)); [rewrite Vu|rewrite Vn];
    rewrite A, B; reflexivity.
- (* [mig, mag] *)
  intros NX. destruct (upward_nonempty_xlane prec emax xu xn NX) as [LU LN].
  rewrite Vu, Vn. split; [reflexivity|split; [reflexivity|]].
  intros z. exact (xabs_set _ _ LU LN z).
- (* finite lanes give finite lanes *)
  intros BX. destruct (upward_bounded_values prec emax xu xn BX) as [Fu Fn].
  rewrite Fu, Fn in Vu, Vn.
  destruct (xmax_real (XFin (val xu)) (XFin (val xn)) (ex_intro _ _ eq_refl) (ex_intro _ _ eq_refl))
    as [r Er].
  destruct (xmin_real (xmin (XFin (val xu)) (XFin (val xn))) (XFin 0)
              (xmin_real _ _ (ex_intro _ _ eq_refl) (ex_intro _ _ eq_refl)) (ex_intro _ _ eq_refl))
    as [s Es].
  rewrite Er in Vu. rewrite Es in Vn.
  split; [exact (proj1 (upward_xval_real prec emax _ r Vu))|
          exact (proj1 (upward_xval_real prec emax _ s Vn))].
Qed.

Theorem upward_min_1_correct : upward_min_1_spec.
Proof.
intros prec emax Hp He nan_opp nan_const xu xn yu yn CX CY.
unfold UpwardModel.upward_min_1. cbv beta iota zeta.
destruct (unord_states prec emax xu xn yu yn CX CY) as [Ku Kn].
apply (upward_binary_exact prec emax (fun x y : R => Rmin x y) xu xn yu yn _ _
         (xmin (xopp (xval yn)) (xopp (xval xn))) (xmin (xval yu) (xval xu)) CX CY).
- (* an empty operand: the NaN constant on both lanes *)
  intros E. rewrite (proj2 Ku E), (proj2 Kn E).
  split; apply (cnan_nan prec emax nan_const).
- intros NX NY.
  destruct (upward_nonempty_lanes prec emax xu xn NX) as [Nu [Nn _]].
  destruct (upward_nonempty_lanes prec emax yu yn NY) as [Mu [Mn _]].
  rewrite (unord_not_nan prec emax xu yu Nu Mu), (unord_not_nan prec emax xn yn Nn Mn).
  cbv iota. split; [|split].
  + rewrite (lt_xval prec emax), 2!(xval_neg prec emax). unfold xmin.
    destruct (xlt (xopp (xval xn)) (xopp (xval yn))); reflexivity.
  + exact (select_lt_xmin prec emax yu xu).
  + intros z. exact (xmin_set _ _ _ _ NX NY z).
- intros [Fu Fn] [Gu Gn].
  pose proof (IeeeUpwardOps2.upward_nan_finite prec emax) as NF.
  rewrite (unord_not_nan prec emax xu yu (fun K => NF _ K Fu) (fun K => NF _ K Gu)).
  rewrite (unord_not_nan prec emax xn yn (fun K => NF _ K Fn) (fun K => NF _ K Gn)).
  cbv iota. split.
  + destruct (IeeeOperations.lt prec emax xu yu); first [exact Fu|exact Gu].
  + match goal with |- finite (if ?c then _ else _) => destruct c end;
      first [exact Fn|exact Gn].
Qed.

Theorem upward_max_1_correct : upward_max_1_spec.
Proof.
intros prec emax Hp He nan_opp nan_const xu xn yu yn CX CY.
unfold UpwardModel.upward_max_1. cbv beta iota zeta.
destruct (unord_states prec emax xu xn yu yn CX CY) as [Ku Kn].
apply (upward_binary_exact prec emax (fun x y : R => Rmax x y) xu xn yu yn _ _
         (xmax (xopp (xval xn)) (xopp (xval yn))) (xmax (xval xu) (xval yu)) CX CY).
- intros E. rewrite (proj2 Ku E), (proj2 Kn E).
  split; apply (cnan_nan prec emax nan_const).
- intros NX NY.
  destruct (upward_nonempty_lanes prec emax xu xn NX) as [Nu [Nn _]].
  destruct (upward_nonempty_lanes prec emax yu yn NY) as [Mu [Mn _]].
  rewrite (unord_not_nan prec emax xu yu Nu Mu), (unord_not_nan prec emax xn yn Nn Mn).
  cbv iota. split; [|split].
  + rewrite (lt_xval prec emax), 2!(xval_neg prec emax). unfold xmax.
    destruct (xlt (xopp (xval xn)) (xopp (xval yn))); reflexivity.
  + exact (select_lt_xmax prec emax xu yu).
  + intros z. exact (xmax_set _ _ _ _ NX NY z).
- intros [Fu Fn] [Gu Gn].
  pose proof (IeeeUpwardOps2.upward_nan_finite prec emax) as NF.
  rewrite (unord_not_nan prec emax xu yu (fun K => NF _ K Fu) (fun K => NF _ K Gu)).
  rewrite (unord_not_nan prec emax xn yn (fun K => NF _ K Fn) (fun K => NF _ K Gn)).
  cbv iota. split.
  + destruct (IeeeOperations.lt prec emax xu yu); first [exact Fu|exact Gu].
  + match goal with |- finite (if ?c then _ else _) => destruct c end;
      first [exact Fn|exact Gn].
Qed.

Theorem upward_sqr_1_correct : upward_sqr_1_spec.
Proof.
intros prec emax Hp He nan_mult nan_opp xu xn CX.
unfold UpwardModel.upward_sqr_1. cbv beta iota zeta.
destruct (abs_lane_values prec emax xu xn) as [Vu Vn].
match goal with |- upward_1 ?u ?n /\ _ => set (zu := u); set (zn := n) end.
assert (EA : upward_empty_1 xu xn ->
             forall z : R, ~ range_1 (fun x : R => x * x) (in_upward_1 xu xn) z).
{ intros E z [x [Hx _]]. exact (upward_empty_no_member prec emax xu xn x E Hx). }
assert (NA : upward_nonempty_1 xu xn ->
             exists z : R, range_1 (fun x : R => x * x) (in_upward_1 xu xn) z).
{ intros NX. destruct (upward_nonempty_member prec emax xu xn NX) as [m Hm].
  exists (m * m), m. split; [exact Hm|reflexivity]. }
assert (EZ : upward_empty_1 xu xn -> upward_empty_1 zu zn).
{ (* the empty set: a NaN times anything is a NaN *)
  intros E. destruct (upward_empty_xval prec emax xu xn E) as [A B]. unfold zu, zn.
  split; [apply mul_ru_nan_l|apply mul_ru_nan_r]; apply (proj1 (upward_xval_nan prec emax _));
    [rewrite Vu|rewrite Vn]; rewrite A, B; reflexivity. }
assert (NZ : upward_nonempty_1 xu xn ->
             range_lower (range_1 (fun x : R => x * x) (in_upward_1 xu xn))
               (xmul (xmin (xmin (xval xu) (xval xn)) (XFin 0))
                     (xmin (xmin (xval xu) (xval xn)) (XFin 0))) /\
             range_upper (range_1 (fun x : R => x * x) (in_upward_1 xu xn))
               (xmul (xmax (xval xu) (xval xn)) (xmax (xval xu) (xval xn))) /\
             xopp (xval zn) = xrd prec emax (xmul (xmin (xmin (xval xu) (xval xn)) (XFin 0))
                                                  (xmin (xmin (xval xu) (xval xn)) (XFin 0))) /\
             xval zu = xru prec emax (xmul (xmax (xval xu) (xval xn)) (xmax (xval xu) (xval xn)))).
{ (* the lanes RU(mag^2) and RU(-mig^2), the bounds of the squares *)
  intros NX. destruct (upward_nonempty_xlane prec emax xu xn NX) as [LU LN].
  destruct (xsqr_range _ _ LU LN NX) as [L H].
  split; [exact L|split; [exact H|split]]; unfold zu, zn.
  - rewrite (mul_ru_lower prec emax nan_mult), (xval_neg prec emax), xopp_involutive, Vn.
    reflexivity.
  - rewrite (mul_ru_xval prec emax nan_mult), Vu. reflexivity. }
assert (BN : upward_bounded_1 xu xn ->
             upward_nonempty_1 xu xn /\
             (exists r : R, xmul (xmin (xmin (xval xu) (xval xn)) (XFin 0))
                                 (xmin (xmin (xval xu) (xval xn)) (XFin 0)) = XFin r) /\
             (exists r : R, xmul (xmax (xval xu) (xval xn)) (xmax (xval xu) (xval xn)) = XFin r)).
{ (* a bounded operand: mig and mag are real numbers *)
  intros BX. split; [exact (upward_bounded_nonempty prec emax xu xn CX BX)|].
  destruct (upward_bounded_values prec emax xu xn BX) as [Fu Fn]. rewrite Fu, Fn.
  destruct (xmax_real (XFin (val xu)) (XFin (val xn)) (ex_intro _ _ eq_refl) (ex_intro _ _ eq_refl))
    as [r Er].
  destruct (xmin_real (xmin (XFin (val xu)) (XFin (val xn))) (XFin 0)
              (xmin_real _ _ (ex_intro _ _ eq_refl) (ex_intro _ _ eq_refl)) (ex_intro _ _ eq_refl))
    as [s Es].
  rewrite Er, Es. split; [exists (s * s)|exists (r * r)]; reflexivity. }
destruct (upward_arith_facts prec emax _ _ _ _ zu zn _ _ CX EA NA EZ NZ BN)
  as [I1 [I2 [I3 [I4 I5]]]].
split; [exact I1|split; [exact I2|split; [|split; [exact I4|exact I5]]]].
intros x Hx. apply I3. exists x. split; [exact Hx|reflexivity].
Qed.

Theorem upward_width_1_correct : upward_width_1_spec.
Proof.
intros prec emax Hp He nan_plus xu xn CX. cbv zeta.
unfold UpwardModel.upward_width_1. cbv beta iota zeta.
split.
- intros [Nu _]. exact (add_ru_nan_l prec emax nan_plus xu xn Nu).
- intros NX v Hv. rewrite (add_ru_xval prec emax nan_plus). f_equal.
  (* b - a = U + N is the least upper bound of the differences of members *)
  pose proof (range_sub_upper (xopp (xval xn)) (xval xu) (xopp (xval xn)) (xval xu) NX NX) as U.
  rewrite xopp_involutive in U.
  destruct (upward_nonempty_member prec emax xu xn NX) as [m Hm].
  assert (Ex : exists z : R,
               range_2 (fun s t : R => t - s) (in_upward_1 xu xn) (in_upward_1 xu xn) z)
    by (exists (m - m), m, m; split; [exact Hm|split; [exact Hm|reflexivity]]).
  apply (range_upper_unique _ _ _ Ex); [|exact Hv].
  refine (range_upper_ext _ _ _ _ U).
  intros z. split; intros [x [y [Hx [Hy E]]]]; exists y, x;
    (split; [exact Hy|split; [exact Hx|exact E]]).
Qed.

Theorem upward_mignitude_1_correct : upward_mignitude_1_spec.
Proof.
intros prec emax Hp He nan_opp xu xn CX. cbv zeta.
unfold UpwardModel.upward_mignitude_1. cbv beta iota zeta.
assert (V : forall c : bool,
            xval (if IeeeOperations.lt prec emax
                       (IeeeOperations.neg prec emax nan_opp (if c then xu else xn))
                       (IeeeOperations.pzero prec emax)
                  then IeeeOperations.pzero prec emax
                  else IeeeOperations.neg prec emax nan_opp (if c then xu else xn)) =
            xmax (xopp (xval (if c then xu else xn))) (XFin 0)).
{ intros c. rewrite (select_lt_xmax prec emax _ (IeeeOperations.pzero prec emax)).
  rewrite (xval_neg prec emax). reflexivity. }
split.
- (* a NaN for the empty set *)
  intros E. destruct (upward_empty_xval prec emax xu xn E) as [A B].
  apply (proj1 (upward_xval_nan prec emax _)). rewrite V, (select_lt_xmin prec emax xn xu), A, B.
  reflexivity.
- intros NX v Hv. destruct (upward_nonempty_xlane prec emax xu xn NX) as [LU LN].
  rewrite V, (select_lt_xmin prec emax xn xu), (xmig_eq _ _ LU LN).
  symmetry. exact (proj1 (xabs_bounds _ _ LU LN NX) v Hv).
Qed.

(* The statement of upward_magnitude_1 with the hypothesis max_nl_nan_ok, which its empty
   case needs (see the top of the file). *)
Theorem upward_magnitude_1_with_nan_ok :
  forall (prec emax : Z) (prec_gt_0_ : Prec_gt_0 prec)
         (prec_lt_emax_ : BinarySingleNaN.Prec_lt_emax prec emax)
         (max_nl : binary_float prec emax -> binary_float prec emax -> binary_float prec emax)
         (max_nl_ok_ : IeeeUpwardOperations.max_nl_ok prec emax max_nl)
         (max_nl_nan_ok_ : IeeeUpwardOperations.max_nl_nan_ok prec emax max_nl),
  forall xu xn : binary_float prec emax,
  upward_1 xu xn ->
  let m := UpwardModel.upward_magnitude_1 prec emax max_nl xu xn in
  (upward_empty_1 xu xn -> nan m) /\
  (upward_nonempty_1 xu xn ->
   forall v : xreal, range_upper (range_1 (fun t : R => Rabs t) (in_upward_1 xu xn)) v ->
   xval m = v).
Proof.
intros prec emax Hp He max_nl Hm Hmn xu xn CX. cbv zeta.
unfold UpwardModel.upward_magnitude_1. cbv beta iota zeta.
split.
- intros [Nu Nn]. exact (Hmn xu xn Nu Nn).
- intros NX v Hv. destruct (upward_nonempty_lanes prec emax xu xn NX) as [Nu [Nn _]].
  destruct (upward_nonempty_xlane prec emax xu xn NX) as [LU LN].
  rewrite (max_nl_xval prec emax max_nl Hm xu xn Nu Nn).
  symmetry. exact (proj2 (xabs_bounds _ _ LU LN NX) v Hv).
Qed.

Theorem upward_magnitude_1_correct : upward_magnitude_1_spec.
Proof. exact upward_magnitude_1_with_nan_ok. Qed.
