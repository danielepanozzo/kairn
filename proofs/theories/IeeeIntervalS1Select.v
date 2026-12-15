(* Stage S1: the interval kernels that only compare, select, negate and take absolute
   values, in the IEEE model, on all values: the absolute value, the minimum and the maximum of
   intervals with bounds of one limb and of two (interval_abs_k, interval_min_k,
   interval_max_k), and the magnitude and the mignitude of an interval (interval_magnitude_k,
   interval_mignitude_k), for k = 1 and 2 (IEEE 1788: abs, min, max, mag, mig). The theorems
   K_correct at the end of the file establish their generated statements
   (proofs/gen/IeeeStatements.v), for every precision.

   Notation as in IeeeIntervalExact.v and IeeeIntervalPredicates.v: xval and xval_2 are the
   extended real numbers a limb and a canonical 2-limb value stand for; an interval, its
   members, its emptiness and the bounds of a set of real numbers are those of
   IeeeIntervalVocabulary.v. X = [a, b] and Y = [c, d] are the operands, Z the result.

   What is proved.

   - abs, min, max (tight=exact). Z is canonical; it is empty exactly when an operand is; it
     contains |x|, min(x, y) or max(x, y) for all members x of X and y of Y; for nonempty
     operands its bounds are the bounds (range_lower, range_upper) of the exact range, the
     set of those values; and for bounded operands Z is bounded and every member of the
     exact range is at most the largest finite number (one limb) or 2^emax (two limbs) in
     magnitude, so that both sides of the equivalence I5 hold.

   - magnitude and mignitude (interval_number). For the empty set the leading limb of the
     result is a NaN, whatever NaN the addition returns: the kernel adds the two bounds of the
     empty set, +infinity and -infinity. For a nonempty X the result stands for the supremum
     (magnitude) or the infimum (mignitude) of {|t| : t member of X}, as an extended real
     number (+infinity for the magnitude of an unbounded X); for two limbs it is also a
     canonical 2-limb value. The sign of a zero is not claimed (xval of +0 and of -0 is 0).

   The proofs. Everything is said first of extended real numbers, as exact images:

     the image of [a, b] by the absolute value is [mig, mag] (xabs_image), with
       mag = max(|a|, |b|) and mig = a when a > 0, -b when b < 0, 0 otherwise;
     the image of [a, b] x [c, d] by min is [min(a, c), min(b, d)] (xmin_image), and by
       max [max(a, c), max(b, d)] (xmax_image).

   "Image" means: every member of the interval on the left is the value at some members of
   the operands, and the value at every choice of members is in it. Its bounds are then the
   bounds of the exact range (range_member_lower, range_member_upper with range_lower_ext,
   IeeeInterval1.v), which gives I4, and its members are those of the exact range, which
   gives I3 and I5. The cases of the absolute value are checked by the case analysis of
   IeeeInterval1.v (xcase) once the absolute values of reals are replaced by x or -x
   (rabs_cases); the min and the max pick, for a member z of the claimed interval, z itself
   in one operand and a member at most (at least) z in the other (xmember_below,
   xmember_above).

   On limbs: a comparison and a select of limbs, or of 2-limb values (lt_2_2), is the minimum
   or the maximum of what they stand for (select_lt_xmin, select_lt_xmax of Rectangle.v;
   select_lt_2_xmin, select_lt_2_xmax of IeeeIntervalExact.v); abs and neg are the absolute
   value and the opposite (xval_fabs here, xval_neg of IeeeDirected.v; abs_2_ext and
   neg_2_ext of IeeeExt.v); and a test of the leading limb of a canonical 2-limb value
   against 0 is the same test of its value (lead_tests of IeeeIntervalPredicates.v). The
   empty set and the containment of min and max are the shared tails of the sum,
   interval_tail and interval_tail_2 (IeeeInterval1.v, IeeeInterval2.v); the absolute value
   has one operand, and its tail is here (tail_1_of, tail_2_of). *)
From Stdlib Require Import Reals ZArith Bool Lia Lra Psatz.
From Flocq Require Import Core Binary.
From Kairn.Gen Require Import Model Statements IeeeStatements.
From Kairn Require Import Format Normalized IeeeBridge IeeeVocabulary IeeeOps IeeeExt IeeeFull.
From Kairn Require Import Rectangle IeeeDirected IeeeIntervalVocabulary IeeeInterval1 IeeeInterval2.
From Kairn Require Import IeeeBallConvert IeeeMake IeeeIntervalExact IeeeIntervalPredicates.
From Kairn Require IeeeOperations.
From Kairn.Gen Require IeeeModel.
Open Scope R_scope.

(** * Extended real numbers *)

(* The absolute values of reals in the goal replaced by x or -x, by the sign of x. *)
Ltac rabs_cases :=
  repeat match goal with
  | |- context [Rabs ?t] =>
      let H := fresh "Hs" in
      destruct (Rle_or_lt 0 t) as [H|H];
      [rewrite (Rabs_pos_eq t H)|rewrite (Rabs_left t H)]
  end.

(* xcase of IeeeInterval1.v, with a branch closed as soon as one of the premises in the goal
   has become false = true: the same proofs, with fewer cases. *)
Ltac xprune :=
  try (intros; repeat match goal with H : _ /\ _ |- _ => destruct H end; discriminate).

Ltac xcase_pruned :=
  cbn; xprune;
  repeat match goal with
  | |- context [Rle_bool ?x ?y] => destruct (Rle_bool_spec x y); cbn; xprune
  | |- context [Rlt_bool ?x ?y] => destruct (Rlt_bool_spec x y); cbn; xprune
  end;
  xfinish.

(* For upper bounds that are not NaN: z is at most the larger of two exactly when it is at most
   one of them; and z is at least the smaller of two lower bounds exactly when it is at least
   one of them (xmax_le_iff and xmin_ge_iff of IeeeIntervalExact.v are the other two). *)
Lemma xmax_ge_iff :
  forall (b d : xreal) (z : R), xle b b = true -> xle d d = true ->
  xle (XFin z) (xmax b d) = orb (xle (XFin z) b) (xle (XFin z) d).
Proof. intros [|[|]|b] [|[|]|d] z; unfold xmax; xcase. Qed.

Lemma xmin_le_iff :
  forall (a c : xreal) (z : R), xle a a = true -> xle c c = true ->
  xle (xmin a c) (XFin z) = orb (xle a (XFin z)) (xle c (XFin z)).
Proof. intros [|[|]|a] [|[|]|c] z; unfold xmin; xcase. Qed.

(* A nonempty interval whose lower bound is at most z has a member at most z; one whose upper
   bound is at least z has a member at least z. *)
Lemma xmember_below :
  forall (c d : xreal) (z : R), xnonempty c d -> xle c (XFin z) = true ->
  exists y : R, xmember c d y /\ y <= z.
Proof.
intros c d z N H. destruct c as [|[|]|r]; cbn in H; try discriminate H.
- destruct (xmember_approach_lower _ _ N z eq_refl) as [y [Hy L]].
  exists y. split; [exact Hy|lra].
- exists r. split; [exact (xmember_lower r d N)|exact (Rle_bool_inv _ _ H)].
Qed.

Lemma xmember_above :
  forall (c d : xreal) (z : R), xnonempty c d -> xle (XFin z) d = true ->
  exists y : R, xmember c d y /\ z <= y.
Proof.
intros c d z N H. destruct d as [|[|]|r]; cbn in H; try discriminate H.
- destruct (xmember_approach_upper _ _ N z eq_refl) as [y [Hy L]].
  exists y. split; [exact Hy|lra].
- exists r. split; [exact (xmember_upper c r N)|exact (Rle_bool_inv _ _ H)].
Qed.

(** * The image of an interval by the absolute value *)

(* The magnitude and the mignitude of [a, b]: the largest and the least absolute value of a
   member, as extended real numbers. *)
Definition xmag (a b : xreal) : xreal := xmax (xabs a) (xabs b).
Definition xmig (a b : xreal) : xreal :=
  if xlt (XFin 0) a then a else if xlt b (XFin 0) then xopp b else XFin 0.

(* The absolute value of a member is between them. *)
Lemma xabs_member :
  forall (a b : xreal) (x : R), xmember a b x -> xmember (xmig a b) (xmag a b) (Rabs x).
Proof.
intros a b x [H K].
destruct a as [|[|]|a]; cbn in H; try discriminate H;
  destruct b as [|[|]|b]; cbn in K; try discriminate K;
  revert H K; unfold xmember, xmig, xmag, xmax; cbn [xabs xopp xlt]; rabs_cases; xcase_pruned.
Qed.

(* A real number between them is z >= 0 with z or -z a member. *)
Lemma xabs_member_inv :
  forall (a b : xreal) (z : R), xnonempty a b -> xmember (xmig a b) (xmag a b) z ->
  0 <= z /\
  orb (andb (xle a (XFin z)) (xle (XFin z) b))
      (andb (xle a (XFin (- z))) (xle (XFin (- z)) b)) = true.
Proof.
intros a b z [N1 [N2 N3]].
destruct a as [|[|]|a]; cbn in N2; try discriminate N2;
  destruct b as [|[|]|b]; cbn in N3; try discriminate N3;
  revert N1; unfold xmember, xmig, xmag, xmax; cbn [xabs xopp xlt]; rabs_cases; xcase_pruned.
Qed.

(* The image of a nonempty [a, b] by the absolute value is the nonempty interval
   [mig, mag]. *)
Lemma xabs_image :
  forall a b : xreal, xnonempty a b ->
  xnonempty (xmig a b) (xmag a b) /\
  (forall z : R, xmember (xmig a b) (xmag a b) z <->
   range_1 (fun x : R => Rabs x) (xmember a b) z).
Proof.
intros a b N.
assert (Img : forall z : R, xmember (xmig a b) (xmag a b) z <->
                            range_1 (fun x : R => Rabs x) (xmember a b) z).
{ intros z. split.
  - intros Hz. destruct (xabs_member_inv a b z N Hz) as [P O].
    apply orb_true_iff in O. destruct O as [O|O]; apply andb_true_iff in O.
    + exists z. split; [exact O|]. cbv beta. symmetry. now apply Rabs_pos_eq.
    + exists (- z). split; [exact O|]. cbv beta. rewrite Rabs_Ropp. symmetry.
      now apply Rabs_pos_eq.
  - intros [x [Hx E]]. cbv beta in E. rewrite E. now apply xabs_member. }
split; [|exact Img].
destruct (xnonempty_member a b N) as [x Hx].
exact (xmember_nonempty _ _ _ (xabs_member a b x Hx)).
Qed.

(* So mag is the upper bound of the set of the absolute values of the members, and mig its
   lower bound. *)
Lemma xmag_upper :
  forall a b : xreal, xnonempty a b ->
  forall v : xreal, range_upper (range_1 (fun t : R => Rabs t) (xmember a b)) v -> xmag a b = v.
Proof.
intros a b N v Hv. destruct (xabs_image a b N) as [NZ M].
destruct (xnonempty_member a b N) as [x Hx].
assert (Ex : exists z : R, range_1 (fun t : R => Rabs t) (xmember a b) z).
{ exists (Rabs x), x. split; [exact Hx|reflexivity]. }
exact (range_upper_unique _ _ _ Ex (range_upper_ext _ _ _ M (range_member_upper _ _ NZ)) Hv).
Qed.

Lemma xmig_lower :
  forall a b : xreal, xnonempty a b ->
  forall v : xreal, range_lower (range_1 (fun t : R => Rabs t) (xmember a b)) v -> xmig a b = v.
Proof.
intros a b N v Hv. destruct (xabs_image a b N) as [NZ M].
destruct (xnonempty_member a b N) as [x Hx].
assert (Ex : exists z : R, range_1 (fun t : R => Rabs t) (xmember a b) z).
{ exists (Rabs x), x. split; [exact Hx|reflexivity]. }
exact (range_lower_unique _ _ _ Ex (range_lower_ext _ _ _ M (range_member_lower _ _ NZ)) Hv).
Qed.

(** * The images of two intervals by min and max *)

Lemma xmax_member :
  forall (a b c d : xreal) (x y : R), xmember a b x -> xmember c d y ->
  xmember (xmax a c) (xmax b d) (Rmax x y).
Proof.
intros a b c d x y [Hax Hxb] [Hcy Hyd]. split.
- rewrite (xmax_le_iff a c _ (xle_refl_l _ _ Hax) (xle_refl_l _ _ Hcy)).
  apply andb_true_iff. split.
  + apply (xle_trans _ (XFin x)); [exact Hax|]. cbn [xle]. apply Rle_bool_true. apply Rmax_l.
  + apply (xle_trans _ (XFin y)); [exact Hcy|]. cbn [xle]. apply Rle_bool_true. apply Rmax_r.
- rewrite (xmax_ge_iff b d _ (xle_refl_r _ _ Hxb) (xle_refl_r _ _ Hyd)).
  apply orb_true_iff. destruct (Rle_or_lt x y) as [L|L].
  + right. rewrite Rmax_right by exact L. exact Hyd.
  + left. rewrite Rmax_left by lra. exact Hxb.
Qed.

Lemma xmin_member :
  forall (a b c d : xreal) (x y : R), xmember a b x -> xmember c d y ->
  xmember (xmin a c) (xmin b d) (Rmin x y).
Proof.
intros a b c d x y [Hax Hxb] [Hcy Hyd]. split.
- rewrite (xmin_le_iff a c _ (xle_refl_l _ _ Hax) (xle_refl_l _ _ Hcy)).
  apply orb_true_iff. destruct (Rle_or_lt x y) as [L|L].
  + left. rewrite Rmin_left by exact L. exact Hax.
  + right. rewrite Rmin_right by lra. exact Hcy.
- rewrite (xmin_ge_iff b d _ (xle_refl_r _ _ Hxb) (xle_refl_r _ _ Hyd)).
  apply andb_true_iff. split.
  + apply (xle_trans _ (XFin x)); [|exact Hxb]. cbn [xle]. apply Rle_bool_true. apply Rmin_l.
  + apply (xle_trans _ (XFin y)); [|exact Hyd]. cbn [xle]. apply Rle_bool_true. apply Rmin_r.
Qed.

Lemma xmax_image :
  forall a b c d : xreal, xnonempty a b -> xnonempty c d ->
  xnonempty (xmax a c) (xmax b d) /\
  (forall z : R, xmember (xmax a c) (xmax b d) z <->
   range_2 (fun x y : R => Rmax x y) (xmember a b) (xmember c d) z).
Proof.
intros a b c d NX NY.
assert (Ra := xle_refl_l _ _ (proj1 NX)). assert (Rb := xle_refl_r _ _ (proj1 NX)).
assert (Rc := xle_refl_l _ _ (proj1 NY)). assert (Rd := xle_refl_r _ _ (proj1 NY)).
assert (Img : forall z : R, xmember (xmax a c) (xmax b d) z <->
                            range_2 (fun x y : R => Rmax x y) (xmember a b) (xmember c d) z).
{ intros z. split.
  - intros [H K].
    rewrite (xmax_le_iff a c z Ra Rc) in H. apply andb_true_iff in H. destruct H as [Ha Hc].
    rewrite (xmax_ge_iff b d z Rb Rd) in K. apply orb_true_iff in K. destruct K as [Kb|Kd].
    + destruct (xmember_below c d z NY Hc) as [y [Hy Ly]].
      exists z, y. split; [exact (conj Ha Kb)|split; [exact Hy|]].
      cbv beta. symmetry. now apply Rmax_left.
    + destruct (xmember_below a b z NX Ha) as [x [Hx Lx]].
      exists x, z. split; [exact Hx|split; [exact (conj Hc Kd)|]].
      cbv beta. symmetry. now apply Rmax_right.
  - intros [x [y [Hx [Hy E]]]]. cbv beta in E. rewrite E. now apply xmax_member. }
split; [|exact Img].
destruct (xnonempty_member a b NX) as [x Hx]. destruct (xnonempty_member c d NY) as [y Hy].
exact (xmember_nonempty _ _ _ (xmax_member a b c d x y Hx Hy)).
Qed.

Lemma xmin_image :
  forall a b c d : xreal, xnonempty a b -> xnonempty c d ->
  xnonempty (xmin a c) (xmin b d) /\
  (forall z : R, xmember (xmin a c) (xmin b d) z <->
   range_2 (fun x y : R => Rmin x y) (xmember a b) (xmember c d) z).
Proof.
intros a b c d NX NY.
assert (Ra := xle_refl_l _ _ (proj1 NX)). assert (Rb := xle_refl_r _ _ (proj1 NX)).
assert (Rc := xle_refl_l _ _ (proj1 NY)). assert (Rd := xle_refl_r _ _ (proj1 NY)).
assert (Img : forall z : R, xmember (xmin a c) (xmin b d) z <->
                            range_2 (fun x y : R => Rmin x y) (xmember a b) (xmember c d) z).
{ intros z. split.
  - intros [H K].
    rewrite (xmin_le_iff a c z Ra Rc) in H. apply orb_true_iff in H.
    rewrite (xmin_ge_iff b d z Rb Rd) in K. apply andb_true_iff in K. destruct K as [Kb Kd].
    destruct H as [Ha|Hc].
    + destruct (xmember_above c d z NY Kd) as [y [Hy Ly]].
      exists z, y. split; [exact (conj Ha Kb)|split; [exact Hy|]].
      cbv beta. symmetry. now apply Rmin_left.
    + destruct (xmember_above a b z NX Kb) as [x [Hx Lx]].
      exists x, z. split; [exact Hx|split; [exact (conj Hc Kd)|]].
      cbv beta. symmetry. now apply Rmin_right.
  - intros [x [y [Hx [Hy E]]]]. cbv beta in E. rewrite E. now apply xmin_member. }
split; [|exact Img].
destruct (xnonempty_member a b NX) as [x Hx]. destruct (xnonempty_member c d NY) as [y Hy].
exact (xmember_nonempty _ _ _ (xmin_member a b c d x y Hx Hy)).
Qed.

(** * Limbs and 2-limb values *)

Section IeeeIntervalS1Select.
Variable prec emax : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.
Context {prec_lt_emax_ : BinarySingleNaN.Prec_lt_emax prec emax}.

Notation float := (binary_float prec emax).
Notation nan_of := {x : float | is_nan prec emax x = true}.
Variable nan_opp : float -> nan_of.
Variable nan_abs : float -> nan_of.

Notation emin := (3 - emax - prec)%Z.
Notation fin x := (is_finite prec emax x = true).
Notation b2r := (B2R prec emax).
Notation neg := (IeeeOperations.neg prec emax nan_opp).
Notation fabs := (IeeeOperations.abs prec emax nan_abs).
Notation flt := (IeeeOperations.lt prec emax).
Notation pzero := (IeeeOperations.pzero prec emax).
Notation pinf := (IeeeOperations.pinf prec emax).
Notation ninf := (B754_infinity prec emax true).
Notation xv := (@xval prec emax).
Notation xv2 := (@xval_2 prec emax).

(* abs stands for the absolute value of what its operand stands for (the same lemma as
   xval_abs of IeeeTwoExecutions.v and IeeeUpwardOps.v, which this file does not import). *)
Lemma xval_fabs : forall a : float, xv (fabs a) = xabs (xv a).
Proof.
intros a. destruct (finite_dec prec emax a) as [F|F].
- assert (F' : fin (fabs a)) by (rewrite (abs_finite prec emax nan_abs); exact F).
  rewrite (xval_fin prec emax _ F'), (xval_fin prec emax _ F). cbn [xabs]. f_equal.
  apply (abs_val prec emax nan_abs).
- destruct a as [s|s|s pl H|s m e H]; try discriminate F; reflexivity.
Qed.

Lemma fin_select : forall (c : bool) (a b : float), fin a -> fin b -> fin (if c then a else b).
Proof. intros [|] a b Ha Hb; assumption. Qed.

(* A 2-limb value that stands for a real number has a finite leading limb. *)
Lemma xval_2_lead_fin : forall (x0 x1 : float) (r : R), xv2 x0 x1 = XFin r -> fin x0.
Proof.
intros x0 x1 r. unfold xval_2. destruct (is_finite prec emax x0); [intros _; reflexivity|].
destruct (is_nan prec emax x0); intros K; discriminate K.
Qed.

(* (+0, +0) is a canonical 2-limb value, and stands for 0. *)
Lemma zero_pair_canonical : canonical_2 pzero pzero.
Proof.
left. split; [reflexivity|split; [reflexivity|]]. exact (normalized_2_lead prec emax pzero).
Qed.

(* A member of an interval with finite canonical bounds is below 2^emax in magnitude (the
   value of a finite canonical 2-limb value is: normalized_inrange). *)
Lemma bounded_within_2 :
  forall (l0 l1 h0 h1 : float) (z : R),
  canonical_2 l0 l1 -> canonical_2 h0 h1 -> fin l0 -> fin h0 ->
  xmember (xv2 l0 l1) (xv2 h0 h1) z -> Rabs z <= bpow radix2 emax.
Proof.
intros l0 l1 h0 h1 z Cl Ch Fl Fh [H K].
destruct (canonical_2_finite prec emax l0 l1 Cl Fl) as [_ Nl].
destruct (canonical_2_finite prec emax h0 h1 Ch Fh) as [_ Nh].
assert (Ql := normalized_inrange prec emax l0 l1 Nl).
assert (Qh := normalized_inrange prec emax h0 h1 Nh).
rewrite (xval_2_fin prec emax l0 l1 Fl) in H. rewrite (xval_2_fin prec emax h0 h1 Fh) in K.
cbn [xle] in H, K. apply Rle_bool_inv in H. apply Rle_bool_inv in K.
apply Rabs_lt_inv in Ql. apply Rabs_lt_inv in Qh. apply Rabs_le. lra.
Qed.

(** * The values the kernels select *)

(* One limb: "p = lt(0, xl); n = lt(xu, 0); w = neg(xu); q = select(n, w, 0);
   s = select(p, xl, q)" stands for the mignitude, and "a = abs(xl); b = abs(xu);
   c = lt(a, b); g = select(c, b, a)" for the magnitude. *)
Lemma mig_1_value :
  forall xl xu : float,
  xv (if flt pzero xl then xl else if flt xu pzero then neg xu else pzero) = xmig (xv xl) (xv xu).
Proof.
intros xl xu. rewrite (lt_xval prec emax pzero xl), (lt_xval prec emax xu pzero).
change (xv pzero) with (XFin 0). unfold xmig.
destruct (xlt (XFin 0) (xv xl)); [reflexivity|].
destruct (xlt (xv xu) (XFin 0)); [exact (xval_neg prec emax nan_opp xu)|reflexivity].
Qed.

Lemma mag_1_value :
  forall xl xu : float,
  xv (if flt (fabs xl) (fabs xu) then fabs xu else fabs xl) = xmag (xv xl) (xv xu).
Proof.
intros xl xu. rewrite (select_lt_xmax prec emax), 2!xval_fabs. reflexivity.
Qed.

(* Two limbs: the same lines on the leading limbs, with the two limbs selected together and
   neg_2 for the opposite, give a canonical value that stands for the mignitude. *)
Lemma mig_2_value :
  forall xl0 xl1 xu0 xu1 : float, canonical_2 xl0 xl1 -> canonical_2 xu0 xu1 ->
  canonical_2 (if flt pzero xl0 then xl0 else if flt xu0 pzero then neg xu0 else pzero)
              (if flt pzero xl0 then xl1 else if flt xu0 pzero then neg xu1 else pzero) /\
  xv2 (if flt pzero xl0 then xl0 else if flt xu0 pzero then neg xu0 else pzero)
      (if flt pzero xl0 then xl1 else if flt xu0 pzero then neg xu1 else pzero) =
  xmig (xv2 xl0 xl1) (xv2 xu0 xu1).
Proof.
intros xl0 xl1 xu0 xu1 Cl Cu.
destruct (lead_tests prec emax xl0 xl1 Cl) as [_ [Lp _]].
destruct (lead_tests prec emax xu0 xu1 Cu) as [Ln _].
rewrite (lt_xval prec emax pzero xl0), (lt_xval prec emax xu0 pzero).
change (xv pzero) with (XFin 0). rewrite Lp, Ln. unfold xmig.
destruct (xlt (XFin 0) (xv2 xl0 xl1)); [split; [exact Cl|reflexivity]|].
destruct (xlt (xv2 xu0 xu1) (XFin 0)).
- generalize (neg_2_ext prec emax nan_opp xu0 xu1 Cu). unfold IeeeModel.neg_2.
  cbv beta iota zeta. intros [C E]. exact (conj C E).
- split; [exact zero_pair_canonical|]. exact (f_equal XFin (Rplus_0_r 0)).
Qed.

(** * The last lines of a kernel of one operand *)

(* With l and h the bounds computed for a nonempty operand, the lines
       ne = lt(xl, inf); mi = neg(inf); zl = select(ne, l, inf); zu = select(ne, h, mi)
   return the empty set exactly when the operand is empty, and (l, h) otherwise. If [l, h]
   is nonempty and its members are the exact range of f when X is nonempty, and bounded when
   X is, the five claims of an exact enclosure of f hold. *)
Lemma tail_1_of :
  forall (f : R -> R) (xl xu l h : float),
  interval_1 xl xu ->
  (interval_nonempty_1 xl xu ->
   xnonempty (xv l) (xv h) /\
   (forall z : R, xmember (xv l) (xv h) z <-> range_1 f (in_interval_1 xl xu) z)) ->
  (interval_bounded_1 xl xu -> interval_bounded_1 l h) ->
  interval_1 (if flt xl pinf then l else pinf) (if flt xl pinf then h else neg pinf) /\
  (interval_empty_1 (if flt xl pinf then l else pinf) (if flt xl pinf then h else neg pinf) <->
   interval_empty_1 xl xu) /\
  (forall x : R, in_interval_1 xl xu x ->
   in_interval_1 (if flt xl pinf then l else pinf) (if flt xl pinf then h else neg pinf) (f x)) /\
  (interval_nonempty_1 xl xu ->
   forall lo hi : xreal,
   range_lower (range_1 f (in_interval_1 xl xu)) lo ->
   range_upper (range_1 f (in_interval_1 xl xu)) hi ->
   xval (if flt xl pinf then l else pinf) = lo /\ xval (if flt xl pinf then h else neg pinf) = hi) /\
  (interval_bounded_1 xl xu ->
   (interval_bounded_1 (if flt xl pinf then l else pinf) (if flt xl pinf then h else neg pinf) <->
    forall z : R, range_1 f (in_interval_1 xl xu) z -> Rabs z <= omega prec emax)).
Proof.
intros f xl xu l h CX Img Bnd.
rewrite (neg_pinf prec emax nan_opp).
destruct CX as [E|N].
- (* the empty set *)
  assert (Ne : flt xl pinf = false) by (destruct E as [E _]; rewrite E; reflexivity).
  rewrite Ne.
  assert (EZ : interval_empty_1 pinf ninf) by (split; reflexivity).
  split; [left; exact EZ|].
  split; [split; intros _; [exact E|exact EZ]|].
  split; [intros x Hx; elim (empty_no_member prec emax xl xu x E Hx)|].
  split; [intros NX; elim (nonempty_not_empty prec emax xl xu NX E)|].
  intros [F _]. destruct E as [E _]. rewrite E in F. discriminate F.
- (* a nonempty operand *)
  assert (Ne : flt xl pinf = true)
    by (rewrite (lt_pinf_xval prec emax); exact (proj1 (proj2 N))).
  rewrite Ne.
  destruct (Img N) as [NZ M].
  split; [right; exact NZ|].
  split.
  { split; intros K.
    - elim (nonempty_not_empty prec emax l h NZ K).
    - elim (nonempty_not_empty prec emax xl xu N K). }
  split.
  { intros x Hx. apply (proj2 (M (f x))). exists x. split; [exact Hx|reflexivity]. }
  split.
  + intros _ lo hi Hlo Hhi.
    destruct (xnonempty_member _ _ N) as [m Hm].
    assert (Ex : exists z : R, range_1 f (in_interval_1 xl xu) z).
    { exists (f m), m. split; [exact Hm|reflexivity]. }
    split.
    * exact (range_lower_unique _ _ _ Ex (range_lower_ext _ _ _ M (range_member_lower _ _ NZ)) Hlo).
    * exact (range_upper_unique _ _ _ Ex (range_upper_ext _ _ _ M (range_member_upper _ _ NZ)) Hhi).
  + intros BX. assert (BZ := Bnd BX).
    split; [intros _|intros _; exact BZ].
    intros z Hz. exact (bounded_within prec emax l h z BZ (proj2 (M z) Hz)).
Qed.

(* The same with bounds of two limbs: the second limbs of the empty set are +0. *)
Lemma tail_2_of :
  forall (f : R -> R) (xl0 xl1 xu0 xu1 l0 l1 h0 h1 : float),
  interval_2 xl0 xl1 xu0 xu1 ->
  (interval_nonempty_2 xl0 xl1 xu0 xu1 ->
   canonical_2 l0 l1 /\ canonical_2 h0 h1 /\ xnonempty (xv2 l0 l1) (xv2 h0 h1) /\
   (forall z : R, xmember (xv2 l0 l1) (xv2 h0 h1) z <->
    range_1 f (in_interval_2 xl0 xl1 xu0 xu1) z)) ->
  (interval_bounded_2 xl0 xl1 xu0 xu1 -> fin l0 /\ fin h0) ->
  interval_2 (if flt xl0 pinf then l0 else pinf) (if flt xl0 pinf then l1 else pzero)
             (if flt xl0 pinf then h0 else ninf) (if flt xl0 pinf then h1 else pzero) /\
  (interval_empty_2 (if flt xl0 pinf then l0 else pinf) (if flt xl0 pinf then l1 else pzero)
                    (if flt xl0 pinf then h0 else ninf) (if flt xl0 pinf then h1 else pzero) <->
   interval_empty_2 xl0 xl1 xu0 xu1) /\
  (forall x : R, in_interval_2 xl0 xl1 xu0 xu1 x ->
   in_interval_2 (if flt xl0 pinf then l0 else pinf) (if flt xl0 pinf then l1 else pzero)
                 (if flt xl0 pinf then h0 else ninf) (if flt xl0 pinf then h1 else pzero) (f x)) /\
  (interval_nonempty_2 xl0 xl1 xu0 xu1 ->
   forall lo hi : xreal,
   range_lower (range_1 f (in_interval_2 xl0 xl1 xu0 xu1)) lo ->
   range_upper (range_1 f (in_interval_2 xl0 xl1 xu0 xu1)) hi ->
   xval_2 (if flt xl0 pinf then l0 else pinf) (if flt xl0 pinf then l1 else pzero) = lo /\
   xval_2 (if flt xl0 pinf then h0 else ninf) (if flt xl0 pinf then h1 else pzero) = hi) /\
  (interval_bounded_2 xl0 xl1 xu0 xu1 ->
   (interval_bounded_2 (if flt xl0 pinf then l0 else pinf) (if flt xl0 pinf then l1 else pzero)
                       (if flt xl0 pinf then h0 else ninf) (if flt xl0 pinf then h1 else pzero) <->
    forall z : R, range_1 f (in_interval_2 xl0 xl1 xu0 xu1) z -> Rabs z <= bpow radix2 emax)).
Proof.
intros f xl0 xl1 xu0 xu1 l0 l1 h0 h1 CX Img Bnd.
assert (EmptyZ : interval_empty_2 pinf pzero ninf pzero).
{ split; [reflexivity|split; [exists false; reflexivity|split; [reflexivity|]]].
  exists false; reflexivity. }
assert (NoMem : forall (a0 a1 b0 b1 : float) (x : R),
                interval_empty_2 a0 a1 b0 b1 -> ~ in_interval_2 a0 a1 b0 b1 x).
{ intros a0 a1 b0 b1 x [E _] [H _]. rewrite E in H. discriminate H. }
assert (NotEmpty : forall a0 a1 b0 b1 : float,
                   interval_nonempty_2 a0 a1 b0 b1 -> ~ interval_empty_2 a0 a1 b0 b1).
{ intros a0 a1 b0 b1 [_ [_ N]] E. destruct (xnonempty_member _ _ N) as [x Hx].
  exact (NoMem a0 a1 b0 b1 x E Hx). }
destruct CX as [E|N].
- (* the empty set *)
  assert (Ne : flt xl0 pinf = false) by (destruct E as [E _]; rewrite E; reflexivity).
  rewrite Ne.
  split; [left; exact EmptyZ|].
  split; [split; intros _; [exact E|exact EmptyZ]|].
  split; [intros x Hx; elim (NoMem _ _ _ _ x E Hx)|].
  split; [intros NX; elim (NotEmpty _ _ _ _ NX E)|].
  intros [F _]. destruct E as [E _]. rewrite E in F. discriminate F.
- (* a nonempty operand *)
  assert (Ne : flt xl0 pinf = true).
  { rewrite (lt_pinf_xval prec emax), <- (xlt_xval_2_pinf prec emax xl0 xl1).
    exact (proj1 (proj2 (proj2 (proj2 N)))). }
  rewrite Ne.
  destruct (Img N) as [Cl [Ch [NZ M]]].
  assert (NZ2 : interval_nonempty_2 l0 l1 h0 h1) by exact (conj Cl (conj Ch NZ)).
  split; [right; exact NZ2|].
  split.
  { split; intros K.
    - elim (NotEmpty _ _ _ _ NZ2 K).
    - elim (NotEmpty _ _ _ _ N K). }
  split.
  { intros x Hx. apply (proj2 (M (f x))). exists x. split; [exact Hx|reflexivity]. }
  split.
  + intros _ lo hi Hlo Hhi.
    destruct (xnonempty_member _ _ (proj2 (proj2 N))) as [m Hm].
    assert (Ex : exists z : R, range_1 f (in_interval_2 xl0 xl1 xu0 xu1) z).
    { exists (f m), m. split; [exact Hm|reflexivity]. }
    split.
    * exact (range_lower_unique _ _ _ Ex (range_lower_ext _ _ _ M (range_member_lower _ _ NZ)) Hlo).
    * exact (range_upper_unique _ _ _ Ex (range_upper_ext _ _ _ M (range_member_upper _ _ NZ)) Hhi).
  + intros BX. destruct (Bnd BX) as [Fl Fh].
    split; [intros _|intros _; exact (conj Fl Fh)].
    intros z Hz. exact (bounded_within_2 l0 l1 h0 h1 z Cl Ch Fl Fh (proj2 (M z) Hz)).
Qed.

(** * The last lines of a kernel of two operands *)

(* interval_tail (one limb) and interval_tail_2 (two limbs) give I1, I2 and I3 of the five
   claims and the bounds (l, h) for nonempty operands; when [l, h] is the exact range of op,
   I4 follows as for one operand, and I5 when [l, h] is bounded for bounded operands. *)
Lemma tail_image_1 :
  forall (op : R -> R -> R) (xl xu yl yu l h : float),
  interval_1 xl xu -> interval_1 yl yu ->
  (interval_nonempty_1 xl xu -> interval_nonempty_1 yl yu ->
   xnonempty (xv l) (xv h) /\
   (forall z : R, xmember (xv l) (xv h) z <->
    range_2 op (in_interval_1 xl xu) (in_interval_1 yl yu) z)) ->
  (interval_bounded_1 xl xu -> interval_bounded_1 yl yu -> interval_bounded_1 l h) ->
  interval_1 (if andb (flt xl pinf) (flt yl pinf) then l else pinf)
             (if andb (flt xl pinf) (flt yl pinf) then h else neg pinf) /\
  (interval_empty_1 (if andb (flt xl pinf) (flt yl pinf) then l else pinf)
                    (if andb (flt xl pinf) (flt yl pinf) then h else neg pinf) <->
   interval_empty_1 xl xu \/ interval_empty_1 yl yu) /\
  (forall x y : R, in_interval_1 xl xu x -> in_interval_1 yl yu y ->
   in_interval_1 (if andb (flt xl pinf) (flt yl pinf) then l else pinf)
                 (if andb (flt xl pinf) (flt yl pinf) then h else neg pinf) (op x y)) /\
  (interval_nonempty_1 xl xu -> interval_nonempty_1 yl yu ->
   forall lo hi : xreal,
   range_lower (range_2 op (in_interval_1 xl xu) (in_interval_1 yl yu)) lo ->
   range_upper (range_2 op (in_interval_1 xl xu) (in_interval_1 yl yu)) hi ->
   xval (if andb (flt xl pinf) (flt yl pinf) then l else pinf) = lo /\
   xval (if andb (flt xl pinf) (flt yl pinf) then h else neg pinf) = hi) /\
  (interval_bounded_1 xl xu -> interval_bounded_1 yl yu ->
   (interval_bounded_1 (if andb (flt xl pinf) (flt yl pinf) then l else pinf)
                       (if andb (flt xl pinf) (flt yl pinf) then h else neg pinf) <->
    forall z : R, range_2 op (in_interval_1 xl xu) (in_interval_1 yl yu) z ->
    Rabs z <= omega prec emax)).
Proof.
intros op xl xu yl yu l h CX CY Img Bnd.
assert (Core : interval_nonempty_1 xl xu -> interval_nonempty_1 yl yu ->
               forall x y : R, in_interval_1 xl xu x -> in_interval_1 yl yu y ->
               in_interval_1 l h (op x y)).
{ intros NX NY x y Hx Hy. destruct (Img NX NY) as [_ M].
  apply (proj2 (M (op x y))). exists x, y. split; [exact Hx|split; [exact Hy|reflexivity]]. }
destruct (interval_tail prec emax nan_opp op xl xu yl yu l h CX CY Core _ _ eq_refl eq_refl)
  as [I1 [I2 [I3 Eq]]].
split; [exact I1|split; [exact I2|split; [exact I3|split]]].
- intros NX NY lo hi Hlo Hhi.
  destruct (Img NX NY) as [NZ M]. destruct (Eq NX NY) as [El Eu]. rewrite El, Eu.
  destruct (xnonempty_member _ _ NX) as [mx Mx]. destruct (xnonempty_member _ _ NY) as [my My].
  assert (Ex : exists z : R, range_2 op (in_interval_1 xl xu) (in_interval_1 yl yu) z).
  { exists (op mx my), mx, my. split; [exact Mx|split; [exact My|reflexivity]]. }
  split.
  + exact (range_lower_unique _ _ _ Ex (range_lower_ext _ _ _ M (range_member_lower _ _ NZ)) Hlo).
  + exact (range_upper_unique _ _ _ Ex (range_upper_ext _ _ _ M (range_member_upper _ _ NZ)) Hhi).
- intros BX BY.
  assert (NX := bounded_nonempty prec emax xl xu CX BX).
  assert (NY := bounded_nonempty prec emax yl yu CY BY).
  destruct (Img NX NY) as [NZ M]. destruct (Eq NX NY) as [El Eu]. rewrite El, Eu.
  assert (BZ := Bnd BX BY).
  split; [intros _|intros _; exact BZ].
  intros z Hz. exact (bounded_within prec emax l h z BZ (proj2 (M z) Hz)).
Qed.

Lemma tail_image_2 :
  forall (op : R -> R -> R) (xl0 xl1 xu0 xu1 yl0 yl1 yu0 yu1 l0 l1 h0 h1 : float),
  interval_2 xl0 xl1 xu0 xu1 -> interval_2 yl0 yl1 yu0 yu1 ->
  (interval_nonempty_2 xl0 xl1 xu0 xu1 -> interval_nonempty_2 yl0 yl1 yu0 yu1 ->
   canonical_2 l0 l1 /\ canonical_2 h0 h1 /\ xnonempty (xv2 l0 l1) (xv2 h0 h1) /\
   (forall z : R, xmember (xv2 l0 l1) (xv2 h0 h1) z <->
    range_2 op (in_interval_2 xl0 xl1 xu0 xu1) (in_interval_2 yl0 yl1 yu0 yu1) z)) ->
  (interval_bounded_2 xl0 xl1 xu0 xu1 -> interval_bounded_2 yl0 yl1 yu0 yu1 -> fin l0 /\ fin h0) ->
  interval_2 (if andb (flt xl0 pinf) (flt yl0 pinf) then l0 else pinf)
             (if andb (flt xl0 pinf) (flt yl0 pinf) then l1 else pzero)
             (if andb (flt xl0 pinf) (flt yl0 pinf) then h0 else ninf)
             (if andb (flt xl0 pinf) (flt yl0 pinf) then h1 else pzero) /\
  (interval_empty_2 (if andb (flt xl0 pinf) (flt yl0 pinf) then l0 else pinf)
                    (if andb (flt xl0 pinf) (flt yl0 pinf) then l1 else pzero)
                    (if andb (flt xl0 pinf) (flt yl0 pinf) then h0 else ninf)
                    (if andb (flt xl0 pinf) (flt yl0 pinf) then h1 else pzero) <->
   interval_empty_2 xl0 xl1 xu0 xu1 \/ interval_empty_2 yl0 yl1 yu0 yu1) /\
  (forall x y : R, in_interval_2 xl0 xl1 xu0 xu1 x -> in_interval_2 yl0 yl1 yu0 yu1 y ->
   in_interval_2 (if andb (flt xl0 pinf) (flt yl0 pinf) then l0 else pinf)
                 (if andb (flt xl0 pinf) (flt yl0 pinf) then l1 else pzero)
                 (if andb (flt xl0 pinf) (flt yl0 pinf) then h0 else ninf)
                 (if andb (flt xl0 pinf) (flt yl0 pinf) then h1 else pzero) (op x y)) /\
  (interval_nonempty_2 xl0 xl1 xu0 xu1 -> interval_nonempty_2 yl0 yl1 yu0 yu1 ->
   forall lo hi : xreal,
   range_lower (range_2 op (in_interval_2 xl0 xl1 xu0 xu1) (in_interval_2 yl0 yl1 yu0 yu1)) lo ->
   range_upper (range_2 op (in_interval_2 xl0 xl1 xu0 xu1) (in_interval_2 yl0 yl1 yu0 yu1)) hi ->
   xval_2 (if andb (flt xl0 pinf) (flt yl0 pinf) then l0 else pinf)
          (if andb (flt xl0 pinf) (flt yl0 pinf) then l1 else pzero) = lo /\
   xval_2 (if andb (flt xl0 pinf) (flt yl0 pinf) then h0 else ninf)
          (if andb (flt xl0 pinf) (flt yl0 pinf) then h1 else pzero) = hi) /\
  (interval_bounded_2 xl0 xl1 xu0 xu1 -> interval_bounded_2 yl0 yl1 yu0 yu1 ->
   (interval_bounded_2 (if andb (flt xl0 pinf) (flt yl0 pinf) then l0 else pinf)
                       (if andb (flt xl0 pinf) (flt yl0 pinf) then l1 else pzero)
                       (if andb (flt xl0 pinf) (flt yl0 pinf) then h0 else ninf)
                       (if andb (flt xl0 pinf) (flt yl0 pinf) then h1 else pzero) <->
    forall z : R, range_2 op (in_interval_2 xl0 xl1 xu0 xu1) (in_interval_2 yl0 yl1 yu0 yu1) z ->
    Rabs z <= bpow radix2 emax)).
Proof.
intros op xl0 xl1 xu0 xu1 yl0 yl1 yu0 yu1 l0 l1 h0 h1 CX CY Img Bnd.
assert (Core : interval_nonempty_2 xl0 xl1 xu0 xu1 -> interval_nonempty_2 yl0 yl1 yu0 yu1 ->
               canonical_2 l0 l1 /\ canonical_2 h0 h1 /\
               forall x y : R, in_interval_2 xl0 xl1 xu0 xu1 x -> in_interval_2 yl0 yl1 yu0 yu1 y ->
               in_interval_2 l0 l1 h0 h1 (op x y)).
{ intros NX NY. destruct (Img NX NY) as [Cl [Ch [_ M]]].
  split; [exact Cl|split; [exact Ch|]].
  intros x y Hx Hy. apply (proj2 (M (op x y))).
  exists x, y. split; [exact Hx|split; [exact Hy|reflexivity]]. }
destruct (interval_tail_2 prec emax op xl0 xl1 xu0 xu1 yl0 yl1 yu0 yu1 l0 l1 h0 h1 CX CY Core
            _ _ _ _ eq_refl eq_refl eq_refl eq_refl) as [I1 [I2 [I3 Eq]]].
split; [exact I1|split; [exact I2|split; [exact I3|split]]].
- intros NX NY lo hi Hlo Hhi.
  destruct (Img NX NY) as [_ [_ [NZ M]]].
  destruct (Eq NX NY) as [E0 [E1 [E2 E3]]]. rewrite E0, E1, E2, E3.
  destruct (xnonempty_member _ _ (proj2 (proj2 NX))) as [mx Mx].
  destruct (xnonempty_member _ _ (proj2 (proj2 NY))) as [my My].
  assert (Ex : exists z : R,
               range_2 op (in_interval_2 xl0 xl1 xu0 xu1) (in_interval_2 yl0 yl1 yu0 yu1) z).
  { exists (op mx my), mx, my. split; [exact Mx|split; [exact My|reflexivity]]. }
  split.
  + exact (range_lower_unique _ _ _ Ex (range_lower_ext _ _ _ M (range_member_lower _ _ NZ)) Hlo).
  + exact (range_upper_unique _ _ _ Ex (range_upper_ext _ _ _ M (range_member_upper _ _ NZ)) Hhi).
- intros BX BY.
  assert (NX := bounded_nonempty_2 prec emax _ _ _ _ CX BX).
  assert (NY := bounded_nonempty_2 prec emax _ _ _ _ CY BY).
  destruct (Img NX NY) as [Cl [Ch [_ M]]].
  destruct (Eq NX NY) as [E0 [E1 [E2 E3]]]. rewrite E0, E1, E2, E3.
  destruct (Bnd BX BY) as [Fl Fh].
  split; [intros _|intros _; exact (conj Fl Fh)].
  intros z Hz. exact (bounded_within_2 l0 l1 h0 h1 z Cl Ch Fl Fh (proj2 (M z) Hz)).
Qed.

End IeeeIntervalS1Select.

(** * The generated statements *)

(* interval_abs_1: the bounds are the mignitude and the magnitude of X (mig_1_value,
   mag_1_value), the bounds of the image of X by the absolute value (xabs_image). *)
Theorem interval_abs_1_correct : interval_abs_1_spec.
Proof.
intros prec emax Hp0 He nan_opp nan_abs xl xu CX.
unfold IeeeModel.interval_abs_1. cbv beta iota zeta.
apply (tail_1_of prec emax nan_opp (fun x : R => Rabs x) xl xu _ _ CX).
- intros N. rewrite (mig_1_value prec emax nan_opp), (mag_1_value prec emax nan_abs).
  exact (xabs_image (xval xl) (xval xu) N).
- unfold interval_bounded_1, finite. intros [Fl Fu]. split.
  + apply fin_select; [exact Fl|apply fin_select; [|reflexivity]].
    rewrite (IeeeExt.neg_finite prec emax nan_opp). exact Fu.
  + apply fin_select; rewrite (abs_finite prec emax nan_abs); assumption.
Qed.

(* interval_abs_2: the same with abs_2, neg_2 and lt_2_2 on canonical values (abs_2_ext,
   neg_2_ext, select_lt_2_xmax), and the tests of the leading limbs against 0 (lead_tests). *)
Theorem interval_abs_2_correct : interval_abs_2_spec.
Proof.
intros prec emax Hp0 He nan_opp xl0 xl1 xu0 xu1 CX.
assert (Hp1 : (1 <= prec)%Z) by (generalize Hp0; unfold Prec_gt_0; lia).
destruct (interval_2_canonical prec emax _ _ _ _ CX) as [Cl Cu].
unfold IeeeModel.interval_abs_2, IeeeModel.neg_2.
generalize (abs_2_ext prec emax nan_opp Hp1 xl0 xl1 Cl) (abs_2_ext prec emax nan_opp Hp1 xu0 xu1 Cu).
destruct (IeeeModel.abs_2 prec emax nan_opp xl0 xl1) as [a0 a1].
destruct (IeeeModel.abs_2 prec emax nan_opp xu0 xu1) as [b0 b1].
intros [Ca Ea] [Cb Eb]. cbv beta iota zeta.
rewrite (neg_pinf prec emax nan_opp).
destruct (select_lt_2_xmax prec emax a0 a1 b0 b1 Ca Cb) as [Cg Eg].
destruct (mig_2_value prec emax nan_opp xl0 xl1 xu0 xu1 Cl Cu) as [Cs Es].
apply (tail_2_of prec emax (fun x : R => Rabs x) xl0 xl1 xu0 xu1 _ _ _ _ CX).
- intros N. split; [exact Cs|split; [exact Cg|]].
  rewrite Es, Eg, Ea, Eb. exact (xabs_image _ _ (proj2 (proj2 N))).
- unfold interval_bounded_2, finite. intros [F0 F1]. split.
  + apply fin_select; [exact F0|apply fin_select; [|reflexivity]].
    rewrite (IeeeExt.neg_finite prec emax nan_opp). exact F1.
  + apply fin_select.
    * rewrite (xval_2_fin prec emax xu0 xu1 F1) in Eb.
      exact (xval_2_lead_fin prec emax b0 b1 _ Eb).
    * rewrite (xval_2_fin prec emax xl0 xl1 F0) in Ea.
      exact (xval_2_lead_fin prec emax a0 a1 _ Ea).
Qed.

(* interval_min_1 and interval_max_1: the bounds are the minima, or the maxima, of the bounds
   (select_lt_xmin, select_lt_xmax), the bounds of the image (xmin_image, xmax_image). *)
Theorem interval_min_1_correct : interval_min_1_spec.
Proof.
intros prec emax Hp0 He nan_opp xl xu yl yu CX CY.
unfold IeeeModel.interval_min_1. cbv beta iota zeta.
apply (tail_image_1 prec emax nan_opp (fun x y : R => Rmin x y) xl xu yl yu _ _ CX CY).
- intros NX NY. rewrite (select_lt_xmin prec emax xl yl), (select_lt_xmin prec emax xu yu).
  exact (xmin_image (xval xl) (xval xu) (xval yl) (xval yu) NX NY).
- unfold interval_bounded_1, finite. intros [Fxl Fxu] [Fyl Fyu].
  split; apply fin_select; assumption.
Qed.

Theorem interval_max_1_correct : interval_max_1_spec.
Proof.
intros prec emax Hp0 He nan_opp xl xu yl yu CX CY.
unfold IeeeModel.interval_max_1. cbv beta iota zeta.
apply (tail_image_1 prec emax nan_opp (fun x y : R => Rmax x y) xl xu yl yu _ _ CX CY).
- intros NX NY. rewrite (select_lt_xmax prec emax xl yl), (select_lt_xmax prec emax xu yu).
  exact (xmax_image (xval xl) (xval xu) (xval yl) (xval yu) NX NY).
- unfold interval_bounded_1, finite. intros [Fxl Fxu] [Fyl Fyu].
  split; apply fin_select; assumption.
Qed.

(* interval_min_2 and interval_max_2: the same with lt_2_2 on canonical values
   (select_lt_2_xmin, select_lt_2_xmax). *)
Theorem interval_min_2_correct : interval_min_2_spec.
Proof.
intros prec emax Hp0 He nan_opp xl0 xl1 xu0 xu1 yl0 yl1 yu0 yu1 CX CY.
destruct (interval_2_canonical prec emax _ _ _ _ CX) as [Cxl Cxu].
destruct (interval_2_canonical prec emax _ _ _ _ CY) as [Cyl Cyu].
unfold IeeeModel.interval_min_2. cbv beta iota zeta.
rewrite (neg_pinf prec emax nan_opp).
destruct (select_lt_2_xmin prec emax xl0 xl1 yl0 yl1 Cxl Cyl) as [Cl El].
destruct (select_lt_2_xmin prec emax xu0 xu1 yu0 yu1 Cxu Cyu) as [Ch Eh].
apply (tail_image_2 prec emax (fun x y : R => Rmin x y)
         xl0 xl1 xu0 xu1 yl0 yl1 yu0 yu1 _ _ _ _ CX CY).
- intros NX NY. split; [exact Cl|split; [exact Ch|]]. rewrite El, Eh.
  exact (xmin_image _ _ _ _ (proj2 (proj2 NX)) (proj2 (proj2 NY))).
- unfold interval_bounded_2, finite. intros [Fxl Fxu] [Fyl Fyu].
  split; apply fin_select; assumption.
Qed.

Theorem interval_max_2_correct : interval_max_2_spec.
Proof.
intros prec emax Hp0 He nan_opp xl0 xl1 xu0 xu1 yl0 yl1 yu0 yu1 CX CY.
destruct (interval_2_canonical prec emax _ _ _ _ CX) as [Cxl Cxu].
destruct (interval_2_canonical prec emax _ _ _ _ CY) as [Cyl Cyu].
unfold IeeeModel.interval_max_2. cbv beta iota zeta.
rewrite (neg_pinf prec emax nan_opp).
destruct (select_lt_2_xmax prec emax xl0 xl1 yl0 yl1 Cxl Cyl) as [Cl El].
destruct (select_lt_2_xmax prec emax xu0 xu1 yu0 yu1 Cxu Cyu) as [Ch Eh].
apply (tail_image_2 prec emax (fun x y : R => Rmax x y)
         xl0 xl1 xu0 xu1 yl0 yl1 yu0 yu1 _ _ _ _ CX CY).
- intros NX NY. split; [exact Cl|split; [exact Ch|]]. rewrite El, Eh.
  exact (xmax_image _ _ _ _ (proj2 (proj2 NX)) (proj2 (proj2 NY))).
- unfold interval_bounded_2, finite. intros [Fxl Fxu] [Fyl Fyu].
  split; apply fin_select; assumption.
Qed.

(* interval_magnitude_1 and interval_mignitude_1: for the empty set the kernel returns
   +infinity + -infinity, a NaN whatever NaN the addition returns (the computation is that of
   Flocq's Bplus); for a nonempty X, mag and mig (mag_1_value, mig_1_value), the bounds of the
   set of the absolute values of the members (xmag_upper, xmig_lower). *)
Theorem interval_magnitude_1_correct : interval_magnitude_1_spec.
Proof.
intros prec emax Hp0 He nan_plus nan_abs xl xu CX.
unfold IeeeModel.interval_magnitude_1. cbv beta iota zeta.
split.
- intros [E1 E2]. rewrite E1, E2. unfold nan. reflexivity.
- intros N v Hv.
  rewrite (lt_pinf_xval prec emax xl), (proj1 (proj2 N)). cbv iota.
  rewrite (mag_1_value prec emax nan_abs). exact (xmag_upper (xval xl) (xval xu) N v Hv).
Qed.

Theorem interval_mignitude_1_correct : interval_mignitude_1_spec.
Proof.
intros prec emax Hp0 He nan_plus nan_opp xl xu CX.
unfold IeeeModel.interval_mignitude_1. cbv beta iota zeta.
split.
- intros [E1 E2]. rewrite E1, E2. unfold nan. reflexivity.
- intros N v Hv.
  rewrite (lt_pinf_xval prec emax xl), (proj1 (proj2 N)). cbv iota.
  rewrite (mig_1_value prec emax nan_opp). exact (xmig_lower (xval xl) (xval xu) N v Hv).
Qed.

(* interval_magnitude_2 and interval_mignitude_2: the same with abs_2 and lt_2_2
   (abs_2_ext, select_lt_2_xmax), and with neg_2 and the tests of the leading limbs
   (mig_2_value): the result is a canonical 2-limb value. *)
Theorem interval_magnitude_2_correct : interval_magnitude_2_spec.
Proof.
intros prec emax Hp0 He nan_plus nan_opp xl0 xl1 xu0 xu1 CX.
assert (Hp1 : (1 <= prec)%Z) by (generalize Hp0; unfold Prec_gt_0; lia).
destruct (interval_2_canonical prec emax _ _ _ _ CX) as [Cl Cu].
unfold IeeeModel.interval_magnitude_2.
generalize (abs_2_ext prec emax nan_opp Hp1 xl0 xl1 Cl) (abs_2_ext prec emax nan_opp Hp1 xu0 xu1 Cu).
destruct (IeeeModel.abs_2 prec emax nan_opp xl0 xl1) as [a0 a1].
destruct (IeeeModel.abs_2 prec emax nan_opp xu0 xu1) as [b0 b1].
intros [Ca Ea] [Cb Eb]. cbv beta iota zeta.
split.
- intros [E0 [_ [E2 _]]]. rewrite E0, E2. unfold nan. reflexivity.
- intros N v Hv.
  assert (Ne : IeeeOperations.lt prec emax xl0 (IeeeOperations.pinf prec emax) = true).
  { rewrite (lt_pinf_xval prec emax), <- (xlt_xval_2_pinf prec emax xl0 xl1).
    exact (proj1 (proj2 (proj2 (proj2 N)))). }
  rewrite Ne. cbv iota.
  destruct (select_lt_2_xmax prec emax a0 a1 b0 b1 Ca Cb) as [Cg Eg].
  split; [exact Cg|]. rewrite Eg, Ea, Eb.
  exact (xmag_upper _ _ (proj2 (proj2 N)) v Hv).
Qed.

Theorem interval_mignitude_2_correct : interval_mignitude_2_spec.
Proof.
intros prec emax Hp0 He nan_plus nan_opp xl0 xl1 xu0 xu1 CX.
destruct (interval_2_canonical prec emax _ _ _ _ CX) as [Cl Cu].
unfold IeeeModel.interval_mignitude_2, IeeeModel.neg_2. cbv beta iota zeta.
split.
- intros [E0 [_ [E2 _]]]. rewrite E0, E2. unfold nan. reflexivity.
- intros N v Hv.
  assert (Ne : IeeeOperations.lt prec emax xl0 (IeeeOperations.pinf prec emax) = true).
  { rewrite (lt_pinf_xval prec emax), <- (xlt_xval_2_pinf prec emax xl0 xl1).
    exact (proj1 (proj2 (proj2 (proj2 N)))). }
  rewrite Ne. cbv iota.
  destruct (mig_2_value prec emax nan_opp xl0 xl1 xu0 xu1 Cl Cu) as [Cs Es].
  split; [exact Cs|]. rewrite Es.
  exact (xmig_lower _ _ (proj2 (proj2 N)) v Hv).
Qed.
