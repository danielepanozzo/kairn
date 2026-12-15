(* The square and the width of an interval, in the IEEE model, on all values: interval_sqr_1,
   interval_sqr_2, interval_width_1 and interval_width_2 (stage S1 listing). The kernels are
   the generated models of proofs/gen/IeeeModel.v; the theorems are the generated statements
   of proofs/gen/IeeeStatements.v, word for word.

   Notation as in IeeeInterval1.v and IeeeInterval2.v: xval and xval_2 are the extended real
   numbers that a limb and a canonical 2-limb value stand for; the members, the emptiness and
   the exact range of an interval are those of IeeeIntervalVocabulary.v; xmul0 is the
   product of extended real numbers with 0 * infinity = 0 (Rectangle.v).

   What is proved.

   - interval_sqr_1 (interval_sqr_1_correct), for every precision from 2: I1 the result is
     canonical; I2 it is empty exactly when the operand is; I3 it contains x x for every
     member x; I4 its bounds are the rounding down of the least square and the rounding up
     of the greatest one, or one number of the format beyond, and exactly those when each of
     the four products of two bounds is zero, has an infinite factor or is at least
     2^(2 prec - 1) eta in magnitude (product_large); I5 for a
     bounded operand it is bounded exactly when every square is at most Omega.

   - interval_sqr_2 (interval_sqr_2_correct), from precision 4: I1 to I3 likewise; I4 for a
     bounded operand, a bounded result is within A |lo| + B below the least square lo and
     within A |hi| + B above the greatest square hi (A and B the constants of the directed
     product, mul_outward_rel and mul_outward_abs of Directed2.v), and an infinite greatest
     square gives +infinity; [0, 0] gives [0, 0], limb by limb; I5 the result is bounded
     when every square is at most 2^(emax - 2).

   - interval_width_1 (interval_width_1_correct), from precision 2: a NaN for the empty
     set, and otherwise the rounding up (with overflow) of the greatest difference t - s of
     two members, which is xu - xl.

   - interval_width_2 (interval_width_2_correct), from precision 3: a NaN for the empty set;
     otherwise a value at least the greatest difference W of two members (+infinity for an
     unbounded operand), and, when W is at most 2^(emax - 2), a finite number at most the
     rounding up of W + A W + B (A and B the constants of the directed sum,
     add_outward_rel and add_outward_abs).

   The proofs, in plain words.

   The square. The least square of the members of [a, b] is m m, with m the member of least
   magnitude: a when 0 < a, -b when b < 0, and 0 otherwise (sqw_mig); the greatest square
   is M M, with M = max(|a|, |b|) (sqw_mag), +infinity for an unbounded interval. The
   listing computes exactly these: s = a, -b or 0 by the same two tests, and
   g = max(|a|, |b|) by one comparison (lt, select). So the square is the product of an
   interval by itself in which the four products of bounds collapse to two, s s below and
   g g above, and the theorems of the product of intervals apply to those two products:
   mul_dir_1 (IeeeInterval1.v) for one limb, mul_ext_2_2 through `corner`
   (IeeeIntervalMul2.v) for two. The bounds of the exact range of x x are identified once,
   for any nonempty [a, b] of extended real numbers (sqw_lower, sqw_upper), by cases on
   the signs of a and b.

   The width. The greatest difference t - s of two members of [a, b] is b - a, +infinity
   for an unbounded interval: it is the upper bound of the range of x - y over X and X
   (range_sub_upper), the same set read with the operands exchanged (sqw_range_swap). One
   limb: the listing is sub_up_1(xu, xl), whose value is the rounding up of that
   difference (sub_up_1_ieee). Two limbs: the listing computes the upper limb pair of the
   difference interval X - X, the same lines as interval_sub_2 on X and X, and rounds it up
   to one limb (to_up_2). The theorem of interval_sub_2 (IeeeIntervalSub2.v) then gives
   that the pair is at least W, at most W + A W + B when it is finite, and finite when
   every difference is at most 2^(emax - 2) in magnitude; W + A W + B is then at most
   3 2^(emax - 2) < Omega (A <= 1 and B <= 2^(emax - 2) from precision 3:
   sqw_add_rel_bounds, sqw_add_abs_le), so the rounding up does not overflow, and it keeps
   the order. *)
From Stdlib Require Import Reals ZArith Bool Lia Lra Psatz.
From Flocq Require Import Core Binary.
From Kairn.Gen Require Import Model Statements IeeeStatements.
From Kairn Require Import Format Normalized Directed2 IeeeBridge IeeeVocabulary IeeeEFT.
From Kairn Require Import IeeeOps IeeeExt IeeeMake IeeeBallFinite.
From Kairn Require Import Rectangle IeeeDirected IeeeDirectedProd.
From Kairn Require Import IeeeIntervalVocabulary IeeeInterval1 IeeeInterval2 IeeeIntervalExact.
From Kairn Require Import IeeeIntervalSub2 IeeeIntervalMul2 IeeeIntervalPredicates.
From Kairn Require Ball2 IeeeOperations.
From Kairn.Gen Require IeeeModel.
Open Scope R_scope.

(** * Extended real numbers: the least and the greatest square of the members of [a, b] *)

(* The member of least magnitude, as the listing chooses it: a when 0 < a, -b when b < 0,
   and 0 otherwise. *)
Definition sqw_mig (a b : xreal) : xreal :=
  if xlt (XFin 0) a then a else if xlt b (XFin 0) then xopp b else XFin 0.

(* The greatest magnitude of a member. *)
Definition sqw_mag (a b : xreal) : xreal := xmax (xabs a) (xabs b).

Lemma sqw_abs_sq : forall r : R, Rabs r * Rabs r = r * r.
Proof. intros r. rewrite <- Rabs_mult. apply Rabs_pos_eq. nra. Qed.

(* For a nonempty [a, b], sqw_mig is a real number m whose square is the square of a member
   and at most the square of every member. *)
Lemma sqw_mig_spec :
  forall a b : xreal, xnonempty a b ->
  exists m x0 : R, sqw_mig a b = XFin m /\ xmember a b x0 /\ x0 * x0 = m * m /\
  (forall x : R, xmember a b x -> m * m <= x * x).
Proof.
intros [|[|]|ra] [|[|]|rb] [H1 [H2 H3]]; cbn in H1, H2, H3; try discriminate.
- (* (-inf, +inf) *)
  exists 0, 0. unfold sqw_mig. cbn.
  split; [reflexivity|]. split; [unfold xmember; cbn; split; reflexivity|].
  split; [ring|]. intros x _. nra.
- (* (-inf, rb) *)
  unfold sqw_mig. cbn. destruct (Rlt_bool_spec rb 0) as [C|C].
  + exists (- rb), rb. split; [reflexivity|].
    split; [unfold xmember; cbn; split; [reflexivity|apply Rle_bool_true; lra]|].
    split; [ring|]. intros x [_ K]. cbn in K. apply Rle_bool_inv in K. nra.
  + exists 0, 0. split; [reflexivity|].
    split; [unfold xmember; cbn; split; [reflexivity|apply Rle_bool_true; lra]|].
    split; [ring|]. intros x _. nra.
- (* (ra, +inf) *)
  unfold sqw_mig. cbn. destruct (Rlt_bool_spec 0 ra) as [C|C].
  + exists ra, ra. split; [reflexivity|].
    split; [unfold xmember; cbn; split; [apply Rle_bool_true; lra|reflexivity]|].
    split; [ring|]. intros x [K _]. cbn in K. apply Rle_bool_inv in K. nra.
  + exists 0, 0. split; [reflexivity|].
    split; [unfold xmember; cbn; split; [apply Rle_bool_true; lra|reflexivity]|].
    split; [ring|]. intros x _. nra.
- (* (ra, rb) *)
  apply Rle_bool_inv in H1. unfold sqw_mig. cbn.
  destruct (Rlt_bool_spec 0 ra) as [C|C]; [|destruct (Rlt_bool_spec rb 0) as [D|D]].
  + exists ra, ra. split; [reflexivity|].
    split; [unfold xmember; cbn; split; apply Rle_bool_true; lra|].
    split; [ring|]. intros x [K _]. cbn in K. apply Rle_bool_inv in K. nra.
  + exists (- rb), rb. split; [reflexivity|].
    split; [unfold xmember; cbn; split; apply Rle_bool_true; lra|].
    split; [ring|]. intros x [_ K]. cbn in K. apply Rle_bool_inv in K. nra.
  + exists 0, 0. split; [reflexivity|].
    split; [unfold xmember; cbn; split; apply Rle_bool_true; lra|].
    split; [ring|]. intros x _. nra.
Qed.

(* For a nonempty [a, b], sqw_mag is +infinity and the squares of the members are
   unbounded, or it is a real number M whose square is the square of a member and at least
   the square of every member. *)
Lemma sqw_mag_spec :
  forall a b : xreal, xnonempty a b ->
  (sqw_mag a b = XInf false /\ forall t : R, exists x : R, xmember a b x /\ t < x * x) \/
  (exists M x1 : R, sqw_mag a b = XFin M /\ xmember a b x1 /\ x1 * x1 = M * M /\
   (forall x : R, xmember a b x -> x * x <= M * M)).
Proof.
intros [|[|]|ra] [|[|]|rb] [H1 [H2 H3]]; cbn in H1, H2, H3; try discriminate.
- (* (-inf, +inf) *)
  left. split; [reflexivity|]. intros t. exists (Rabs t + 1).
  split; [unfold xmember; cbn; split; reflexivity|].
  generalize (Rabs_neg_le t) (Rabs_pos t). intros [K1 K2] K3. nra.
- (* (-inf, rb) *)
  left. split; [reflexivity|]. intros t. exists (- (Rabs t + Rabs rb + 1)).
  split.
  + unfold xmember. cbn. split; [reflexivity|]. apply Rle_bool_true.
    generalize (Rabs_neg_le rb) (Rabs_pos t). intros [K1 K2] K3. lra.
  + generalize (Rabs_neg_le t) (Rabs_pos t) (Rabs_pos rb). intros [K1 K2] K3 K4. nra.
- (* (ra, +inf) *)
  left. split; [reflexivity|]. intros t. exists (Rabs t + Rabs ra + 1).
  split.
  + unfold xmember. cbn. split; [|reflexivity]. apply Rle_bool_true.
    generalize (Rabs_neg_le ra) (Rabs_pos t). intros [K1 K2] K3. lra.
  + generalize (Rabs_neg_le t) (Rabs_pos t) (Rabs_pos ra). intros [K1 K2] K3 K4. nra.
- (* (ra, rb) *)
  right. apply Rle_bool_inv in H1.
  generalize (sqw_abs_sq ra) (sqw_abs_sq rb) (Rabs_pos ra) (Rabs_pos rb). intros Sa Sb Pa Pb.
  unfold sqw_mag, xmax. cbn.
  destruct (Rlt_bool_spec (Rabs ra) (Rabs rb)) as [C|C].
  + exists (Rabs rb), rb. split; [reflexivity|].
    split; [unfold xmember; cbn; split; apply Rle_bool_true; lra|].
    split; [lra|].
    intros x [K1 K2]. cbn in K1, K2. apply Rle_bool_inv in K1. apply Rle_bool_inv in K2.
    assert (S2 : ra * ra <= rb * rb) by nra.
    destruct (Rle_or_lt 0 x); nra.
  + exists (Rabs ra), ra. split; [reflexivity|].
    split; [unfold xmember; cbn; split; apply Rle_bool_true; lra|].
    split; [lra|].
    intros x [K1 K2]. cbn in K1, K2. apply Rle_bool_inv in K1. apply Rle_bool_inv in K2.
    assert (S2 : rb * rb <= ra * ra) by nra.
    destruct (Rle_or_lt 0 x); nra.
Qed.

Lemma sqw_mag_fin : forall ra rb : R, exists M : R, sqw_mag (XFin ra) (XFin rb) = XFin M.
Proof.
intros ra rb. unfold sqw_mag, xmax. cbn.
destruct (Rlt_bool (Rabs ra) (Rabs rb)); eexists; reflexivity.
Qed.

(* The bounds of the exact range of x x over a nonempty [a, b]: the squares of sqw_mig and
   of sqw_mag, taken with 0 * infinity = 0. *)
Lemma sqw_lower :
  forall a b : xreal, xnonempty a b ->
  range_lower (range_1 (fun x : R => x * x) (xmember a b)) (xmul0 (sqw_mig a b) (sqw_mig a b)).
Proof.
intros a b H. destruct (sqw_mig_spec a b H) as [m [x0 [E [M0 [Q L]]]]].
rewrite E. cbn [xmul0]. split.
- intros z [x [Hx Ez]]. rewrite Ez. cbn. apply Rle_bool_true. exact (L x Hx).
- intros t Ht. cbn in Ht. apply Rlt_bool_inv in Ht.
  exists (x0 * x0). split; [exists x0; split; [exact M0|reflexivity]|lra].
Qed.

Lemma sqw_upper :
  forall a b : xreal, xnonempty a b ->
  range_upper (range_1 (fun x : R => x * x) (xmember a b)) (xmul0 (sqw_mag a b) (sqw_mag a b)).
Proof.
intros a b H.
destruct (sqw_mag_spec a b H) as [[E T]|[M [x1 [E [M1 [Q L]]]]]]; rewrite E; cbn [xmul0 xorb].
- split.
  + intros z _. reflexivity.
  + intros t _. destruct (T t) as [x [Hx Lt]].
    exists (x * x). split; [exists x; split; [exact Hx|reflexivity]|exact Lt].
- split.
  + intros z [x [Hx Ez]]. rewrite Ez. cbn. apply Rle_bool_true. exact (L x Hx).
  + intros t Ht. cbn in Ht. apply Rlt_bool_inv in Ht.
    exists (x1 * x1). split; [exists x1; split; [exact M1|reflexivity]|lra].
Qed.

(* Neither is a NaN when the bounds are not NaN. *)
Lemma sqw_mig_nn : forall a b : xreal, a <> XNaN -> b <> XNaN -> sqw_mig a b <> XNaN.
Proof.
intros a b Ha Hb. unfold sqw_mig.
destruct (xlt (XFin 0) a); [exact Ha|].
destruct (xlt b (XFin 0)); [|discriminate].
destruct b as [|s|r]; cbn; [elim Hb; reflexivity|discriminate|discriminate].
Qed.

Lemma sqw_mag_nn : forall a b : xreal, a <> XNaN -> b <> XNaN -> sqw_mag a b <> XNaN.
Proof.
intros a b Ha Hb. unfold sqw_mag.
destruct (xmax_cases (xabs a) (xabs b)) as [E|E]; rewrite E.
- destruct a as [|s|r]; cbn; [elim Ha; reflexivity|discriminate|discriminate].
- destruct b as [|s|r]; cbn; [elim Hb; reflexivity|discriminate|discriminate].
Qed.

Lemma sqw_ne_nn : forall a b : xreal, xnonempty a b -> a <> XNaN /\ b <> XNaN.
Proof.
intros a b [H _].
split; intros E; rewrite E in H; [discriminate H|destruct a as [|[|]|r]; discriminate H].
Qed.

Lemma sqw_mig_00 : sqw_mig (XFin 0) (XFin 0) = XFin 0.
Proof. unfold sqw_mig. cbn. destruct (Rlt_bool 0 0); reflexivity. Qed.

Lemma sqw_mag_00 : sqw_mag (XFin 0) (XFin 0) = XFin 0.
Proof. unfold sqw_mag, xmax. cbn. rewrite Rabs_R0. destruct (Rlt_bool 0 0); reflexivity. Qed.

(** * Extended real numbers: the greatest difference of two members *)

(* The exact range of x - y over X and X is the exact range of t - s over X and X. *)
Lemma sqw_range_swap :
  forall (X : R -> Prop) (z : R),
  range_2 (fun x y : R => x - y) X X z <-> range_2 (fun s t : R => t - s) X X z.
Proof.
intros X z. split; intros [x [y [Hx [Hy E]]]]; exists y, x; exact (conj Hy (conj Hx E)).
Qed.

(* b - a is +infinity for a nonempty [a, b] with an infinite bound. *)
Lemma sqw_width_inf :
  forall a b : xreal, xnonempty a b ->
  (forall r : R, a <> XFin r) \/ (forall r : R, b <> XFin r) ->
  xadd b (xopp a) = XInf false.
Proof.
intros [|[|]|ra] [|[|]|rb] [H1 [H2 H3]] K; cbn in H1, H2, H3; try discriminate; try reflexivity.
destruct K as [K|K]; [elim (K ra)|elim (K rb)]; reflexivity.
Qed.

(** * Limbs *)

Section IeeeIntervalS1SqrWidth.
Variable prec emax : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.
Context {prec_lt_emax_ : BinarySingleNaN.Prec_lt_emax prec emax}.

Notation float := (binary_float prec emax).
Notation nan_of := {x : float | is_nan prec emax x = true}.
Variable nan_plus : float -> float -> nan_of.
Variable nan_minus : float -> float -> nan_of.
Variable nan_opp : float -> nan_of.
Variable nan_abs : float -> nan_of.
Variable nan_fma : float -> float -> float -> nan_of.

Notation emin := (3 - emax - prec)%Z.
Notation fexp := (FLT_exp emin prec).
Notation format := (generic_format radix2 fexp).
Notation fin x := (is_finite prec emax x = true).
Notation b2r := (B2R prec emax).
Notation neg := (IeeeOperations.neg prec emax nan_opp).
Notation fabs := (IeeeOperations.abs prec emax nan_abs).
Notation flt := (IeeeOperations.lt prec emax).
Notation feq := (IeeeOperations.eq prec emax).
Notation pzero := (IeeeOperations.pzero prec emax).
Notation pinf := (IeeeOperations.pinf prec emax).
Notation ninf := (B754_infinity prec emax true).
Notation xv := (@xval prec emax).
Notation xv2 := (@xval_2 prec emax).
Notation Om := (Omega prec emax).
Notation mul_down_1 := (IeeeModel.mul_down_1 prec emax nan_opp nan_abs nan_fma).
Notation mul_up_1 := (IeeeModel.mul_up_1 prec emax nan_opp nan_abs nan_fma).
Notation mul_dir_1 := (IeeeModel.mul_dir_1 prec emax nan_opp nan_abs nan_fma).
Notation lt_2_2 := (IeeeModel.lt_2_2 prec emax).

Let Hprec : (0 < prec)%Z.
Proof. exact prec_gt_0_. Qed.
Let Hemax : (prec < emax)%Z.
Proof. exact prec_lt_emax_. Qed.
Let Hp1 : (1 <= prec)%Z.
Proof. generalize prec_gt_0_. unfold Prec_gt_0. lia. Qed.

Lemma sqw_not_nan : forall a : float, xv a <> XNaN -> is_nan prec emax a = false.
Proof.
intros a H. destruct (is_nan prec emax a) eqn:N; [|reflexivity].
elim H. exact (xval_nan prec emax a N).
Qed.

Lemma sqw_fin_xv : forall a b : float, xv a = xv b -> fin b -> fin a.
Proof.
intros a b E F. apply (xval_fin_inv prec emax a (b2r b)). rewrite E. exact (xval_fin prec emax b F).
Qed.

Lemma sqw_xval_fabs : forall a : float, xv (fabs a) = xabs (xv a).
Proof.
intros a. destruct (finite_dec prec emax a) as [F|F].
- assert (F' : fin (fabs a)) by (rewrite (abs_finite prec emax nan_abs); exact F).
  rewrite (xval_fin prec emax _ F'), (xval_fin prec emax _ F). cbn [xabs]. f_equal.
  apply (abs_val prec emax nan_abs).
- destruct a as [s|s|s pl H|s m e H]; try discriminate F; reflexivity.
Qed.

(* mul_down_1 and mul_up_1 of a value by itself stand for the same extended real numbers as
   the outputs of mul_dir_1, which returns +0 for a zero factor. *)
Lemma sqw_down_dir : forall a : float, xv (mul_down_1 a a) = xv (fst (mul_dir_1 a a)).
Proof.
intros a. rewrite (mul_dir_1_ieee_eq prec emax nan_opp nan_abs nan_fma a a). cbn [fst].
destruct (orb (feq a pzero) (feq a pzero)) eqn:Z; [|reflexivity].
apply (zero_factor_test prec emax) in Z.
assert (Za : zero a) by (destruct Z as [Z|Z]; exact Z).
destruct Za as [s E]. subst a.
destruct (mul_down_1_ieee_finite prec emax nan_opp nan_abs nan_fma
            (B754_zero prec emax s) (B754_zero prec emax s) eq_refl eq_refl) as [_ [_ X]].
change (b2r (B754_zero prec emax s)) with 0 in X.
rewrite Rmult_0_l, (xrd_0 prec emax) in X.
rewrite X by (left; reflexivity). reflexivity.
Qed.

Lemma sqw_up_dir : forall a : float, xv (mul_up_1 a a) = xv (snd (mul_dir_1 a a)).
Proof.
intros a. rewrite (mul_dir_1_ieee_eq prec emax nan_opp nan_abs nan_fma a a). cbn [snd].
destruct (orb (feq a pzero) (feq a pzero)) eqn:Z; [|reflexivity].
apply (zero_factor_test prec emax) in Z.
assert (Za : zero a) by (destruct Z as [Z|Z]; exact Z).
destruct Za as [s E]. subst a.
destruct (mul_up_1_ieee_finite prec emax nan_opp nan_abs nan_fma
            (B754_zero prec emax s) (B754_zero prec emax s) eq_refl eq_refl) as [_ [_ X]].
change (b2r (B754_zero prec emax s)) with 0 in X.
rewrite Rmult_0_l, (xru_0 prec emax) in X.
rewrite X by (left; reflexivity). reflexivity.
Qed.

(* The two limbs of interval_sqr_1 that are squared stand for sqw_mig and sqw_mag. *)
Lemma sqw_s_eq :
  forall xl xu : float,
  xv (if flt pzero xl then xl else if flt xu pzero then neg xu else pzero)
  = sqw_mig (xv xl) (xv xu).
Proof.
intros xl xu.
rewrite (lt_xval prec emax pzero xl), (lt_xval prec emax xu pzero), (xval_pzero prec emax).
unfold sqw_mig. destruct (xlt (XFin 0) (xv xl)); [reflexivity|].
destruct (xlt (xv xu) (XFin 0)); [apply (xval_neg prec emax nan_opp)|exact (xval_pzero prec emax)].
Qed.

Lemma sqw_g_eq :
  forall xl xu : float,
  xv (if flt (fabs xl) (fabs xu) then fabs xu else fabs xl) = sqw_mag (xv xl) (xv xu).
Proof.
intros xl xu. rewrite (select_lt_xmax prec emax), 2!sqw_xval_fabs. reflexivity.
Qed.

(* The condition product_large of the squared limbs, from that of the bounds. *)
Lemma sqw_s_large :
  forall xl xu : float,
  product_large prec emax xl xl -> product_large prec emax xu xu ->
  product_large prec emax (if flt pzero xl then xl else if flt xu pzero then neg xu else pzero)
                          (if flt pzero xl then xl else if flt xu pzero then neg xu else pzero).
Proof.
intros xl xu Pl Pu. destruct (flt pzero xl); [exact Pl|]. destruct (flt xu pzero).
- unfold product_large in *. intros [F _]. rewrite (IeeeExt.neg_finite prec emax nan_opp) in F.
  rewrite (IeeeExt.neg_value prec emax nan_opp).
  replace (- b2r xu * - b2r xu) with (b2r xu * b2r xu) by ring. exact (Pu (conj F F)).
- unfold product_large. intros _. left. change (b2r pzero) with 0. ring.
Qed.

Lemma sqw_abs_large :
  forall a : float, product_large prec emax a a -> product_large prec emax (fabs a) (fabs a).
Proof.
intros a P. unfold product_large in *. intros [F _].
rewrite (abs_finite prec emax nan_abs) in F. rewrite (abs_val prec emax nan_abs), sqw_abs_sq.
exact (P (conj F F)).
Qed.

Lemma sqw_g_large :
  forall xl xu : float,
  product_large prec emax xl xl -> product_large prec emax xu xu ->
  product_large prec emax (if flt (fabs xl) (fabs xu) then fabs xu else fabs xl)
                          (if flt (fabs xl) (fabs xu) then fabs xu else fabs xl).
Proof.
intros xl xu Pl Pu. destruct (flt (fabs xl) (fabs xu)); apply sqw_abs_large; assumption.
Qed.

(** * interval_sqr_1 *)

(* The listing for any limbs s and g that stand for sqw_mig and sqw_mag. *)
Lemma sqw_sqr_1_of :
  forall xl xu s g : float,
  interval_1 xl xu ->
  xv s = sqw_mig (xv xl) (xv xu) ->
  xv g = sqw_mag (xv xl) (xv xu) ->
  (product_large prec emax xl xl -> product_large prec emax xu xu -> product_large prec emax s s) ->
  (product_large prec emax xl xl -> product_large prec emax xu xu -> product_large prec emax g g) ->
  forall zl zu : float,
  zl = (if flt xl pinf then mul_down_1 s s else pinf) ->
  zu = (if flt xl pinf then mul_up_1 g g else neg pinf) ->
  interval_1 zl zu /\
  (interval_empty_1 zl zu <-> interval_empty_1 xl xu) /\
  (forall x : R, in_interval_1 xl xu x -> in_interval_1 zl zu (x * x)) /\
  (interval_nonempty_1 xl xu ->
   forall lo hi : xreal,
   range_lower (range_1 (fun x : R => x * x) (in_interval_1 xl xu)) lo ->
   range_upper (range_1 (fun x : R => x * x) (in_interval_1 xl xu)) hi ->
   xle (xpred prec emax (xrd prec emax lo)) (xv zl) = true /\
   xle (xv zl) (xrd prec emax lo) = true /\
   xle (xru prec emax hi) (xv zu) = true /\
   xle (xv zu) (xsucc prec emax (xru prec emax hi)) = true /\
   (product_large prec emax xl xl -> product_large prec emax xl xu ->
    product_large prec emax xu xl -> product_large prec emax xu xu ->
    xv zl = xrd prec emax lo /\ xv zu = xru prec emax hi)) /\
  (interval_bounded_1 xl xu ->
   (interval_bounded_1 zl zu <->
    forall z : R,
    range_1 (fun x : R => x * x) (in_interval_1 xl xu) z ->
    Rabs z <= omega prec emax)).
Proof.
intros xl xu s g CX Es Eg PLs PLg zl zu Zl Zu.
assert (NN : interval_nonempty_1 xl xu ->
             is_nan prec emax s = false /\ is_nan prec emax g = false).
{ intros NX. destruct (sqw_ne_nn (xv xl) (xv xu) NX) as [Va Vb].
  split; apply sqw_not_nan; [rewrite Es; exact (sqw_mig_nn _ _ Va Vb)
                             |rewrite Eg; exact (sqw_mag_nn _ _ Va Vb)]. }
assert (Core : interval_nonempty_1 xl xu -> interval_nonempty_1 xl xu ->
               forall x y : R, in_interval_1 xl xu x -> in_interval_1 xl xu y ->
               in_interval_1 (mul_down_1 s s) (mul_up_1 g g) (x * x)).
{ intros NX _ x y Hx _. destruct (NN NX) as [Ns Ng].
  assert (Rz : range_1 (fun x : R => x * x) (xmember (xv xl) (xv xu)) (x * x))
    by (exists x; split; [exact Hx|reflexivity]).
  assert (L := proj1 (sqw_lower (xv xl) (xv xu) NX) _ Rz).
  assert (U := proj1 (sqw_upper (xv xl) (xv xu) NX) _ Rz).
  rewrite <- Es in L. rewrite <- Eg in U.
  destruct (mul_dir_1_encloses prec emax nan_opp nan_abs nan_fma s s Ns Ns) as [Ls _].
  destruct (mul_dir_1_encloses prec emax nan_opp nan_abs nan_fma g g Ng Ng) as [_ Ug].
  split.
  - rewrite sqw_down_dir. exact (xle_trans _ _ _ Ls L).
  - rewrite sqw_up_dir. exact (xle_trans _ _ _ U Ug). }
assert (Zl' : zl = (if andb (flt xl pinf) (flt xl pinf) then mul_down_1 s s else pinf))
  by (rewrite andb_diag; exact Zl).
assert (Zu' : zu = (if andb (flt xl pinf) (flt xl pinf) then mul_up_1 g g else neg pinf))
  by (rewrite andb_diag; exact Zu).
destruct (interval_tail prec emax nan_opp (fun x _ : R => x * x) xl xu xl xu
            (mul_down_1 s s) (mul_up_1 g g) CX CX Core zl zu Zl' Zu') as [I1 [I2 [I3 EQ]]].
split; [exact I1|].
split.
{ split.
  - intros E. destruct (proj1 I2 E) as [K|K]; exact K.
  - intros E. exact (proj2 I2 (or_introl E)). }
split; [intros x Hx; exact (I3 x x Hx Hx)|].
split.
{ (* I4 *)
  intros NX lo hi Hlo Hhi.
  destruct (EQ NX NX) as [Ql Qu]. rewrite Ql, Qu, sqw_down_dir, sqw_up_dir.
  destruct (NN NX) as [Ns Ng].
  destruct (xnonempty_member (xv xl) (xv xu) NX) as [mx Mx].
  assert (Ex : exists z : R, range_1 (fun x : R => x * x) (in_interval_1 xl xu) z)
    by (exists (mx * mx), mx; split; [exact Mx|reflexivity]).
  assert (Elo := range_lower_unique _ _ _ Ex Hlo (sqw_lower (xv xl) (xv xu) NX)).
  assert (Ehi := range_upper_unique _ _ _ Ex Hhi (sqw_upper (xv xl) (xv xu) NX)).
  rewrite <- Es in Elo. rewrite <- Eg in Ehi. subst lo hi.
  destruct (mul_dir_1_lower prec emax nan_opp nan_abs nan_fma s s Ns Ns) as [Rs [As [Bs Cs]]].
  destruct (mul_dir_1_lower prec emax nan_opp nan_abs nan_fma g g Ng Ng) as [Rg _].
  destruct (mul_dir_1_upper prec emax nan_opp nan_abs nan_fma g g Ng Ng) as [Ag [Bg Cg]].
  split; [exact (As _ Rs)|split; [exact Bs|split; [exact Bg|split; [exact (Ag _ Rg)|]]]].
  intros P1 _ _ P4. split; [exact (Cs (PLs P1 P4))|exact (Cg (PLg P1 P4))]. }
(* I5 *)
intros BX.
assert (NX := bounded_nonempty prec emax xl xu CX BX).
split.
- intros BZ z [x [Hx E]]. cbv beta in E. rewrite E.
  exact (bounded_within prec emax zl zu _ BZ (I3 x x Hx Hx)).
- intros W. change (omega prec emax) with Om in W.
  destruct (EQ NX NX) as [Ql Qu]. rewrite Ql, Qu.
  destruct BX as [Fxl Fxu].
  assert (EL := xval_fin prec emax xl Fxl). assert (EU := xval_fin prec emax xu Fxu).
  destruct (sqw_mig_spec (xv xl) (xv xu) NX) as [m [x0 [Em [M0 [Q0 _]]]]].
  rewrite <- Es in Em.
  assert (Fs := xval_fin_inv prec emax s m Em).
  rewrite (xval_fin prec emax s Fs) in Em. injection Em as Em.
  destruct (sqw_mag_spec (xv xl) (xv xu) NX) as [[Einf _]|[M [x1 [EM [M1 [Q1 _]]]]]].
  { exfalso. destruct (sqw_mag_fin (b2r xl) (b2r xu)) as [M' EM'].
    rewrite <- EL, <- EU in EM'. rewrite EM' in Einf. discriminate Einf. }
  rewrite <- Eg in EM.
  assert (Fg := xval_fin_inv prec emax g M EM).
  rewrite (xval_fin prec emax g Fg) in EM. injection EM as EM.
  assert (Ws : Rabs (b2r s * b2r s) <= Om).
  { rewrite Em, <- Q0. apply W. exists x0. split; [exact M0|reflexivity]. }
  assert (Wg : Rabs (b2r g * b2r g) <= Om).
  { rewrite EM, <- Q1. apply W. exists x1. split; [exact M1|reflexivity]. }
  destruct (mul_dir_1_finite prec emax nan_opp nan_abs nan_fma s s Fs Fs Ws) as [Fd _].
  destruct (mul_dir_1_finite prec emax nan_opp nan_abs nan_fma g g Fg Fg Wg) as [_ Fu].
  split; unfold finite.
  + exact (sqw_fin_xv _ _ (sqw_down_dir s) Fd).
  + exact (sqw_fin_xv _ _ (sqw_up_dir g) Fu).
Qed.

Theorem sqw_sqr_1_all :
  forall xl xu : float,
  interval_1 xl xu ->
  let '(zl, zu) := IeeeModel.interval_sqr_1 prec emax nan_opp nan_abs nan_fma xl xu in
  interval_1 zl zu /\
  (interval_empty_1 zl zu <-> interval_empty_1 xl xu) /\
  (forall x : R, in_interval_1 xl xu x -> in_interval_1 zl zu (x * x)) /\
  (interval_nonempty_1 xl xu ->
   forall lo hi : xreal,
   range_lower (range_1 (fun x : R => x * x) (in_interval_1 xl xu)) lo ->
   range_upper (range_1 (fun x : R => x * x) (in_interval_1 xl xu)) hi ->
   xle (xpred prec emax (xrd prec emax lo)) (xv zl) = true /\
   xle (xv zl) (xrd prec emax lo) = true /\
   xle (xru prec emax hi) (xv zu) = true /\
   xle (xv zu) (xsucc prec emax (xru prec emax hi)) = true /\
   (product_large prec emax xl xl -> product_large prec emax xl xu ->
    product_large prec emax xu xl -> product_large prec emax xu xu ->
    xv zl = xrd prec emax lo /\ xv zu = xru prec emax hi)) /\
  (interval_bounded_1 xl xu ->
   (interval_bounded_1 zl zu <->
    forall z : R,
    range_1 (fun x : R => x * x) (in_interval_1 xl xu) z ->
    Rabs z <= omega prec emax)).
Proof.
intros xl xu CX. unfold IeeeModel.interval_sqr_1. cbv beta iota zeta.
exact (sqw_sqr_1_of xl xu _ _ CX (sqw_s_eq xl xu) (sqw_g_eq xl xu)
         (sqw_s_large xl xu) (sqw_g_large xl xu) _ _ eq_refl eq_refl).
Qed.

(** * interval_width_1 *)

Theorem sqw_width_1_all :
  (2 <= prec)%Z ->
  forall xl xu : float,
  interval_1 xl xu ->
  let w := IeeeModel.interval_width_1 prec emax nan_plus nan_minus nan_opp nan_abs xl xu in
  (interval_empty_1 xl xu -> nan w) /\
  (interval_nonempty_1 xl xu ->
   forall v : xreal,
   range_upper (range_2 (fun s t : R => t - s) (in_interval_1 xl xu) (in_interval_1 xl xu)) v ->
   xv w = xru prec emax v).
Proof.
intros Hp xl xu CX. unfold IeeeModel.interval_width_1. cbv zeta. split.
- intros [El Eu]. unfold nan. rewrite El, Eu. reflexivity.
- intros NX v Hv.
  assert (NX2 : xlt (xv xl) (XInf false) = true) by exact (proj1 (proj2 NX)).
  rewrite (lt_pinf_xval prec emax xl), NX2. cbv beta iota.
  rewrite (sub_up_1_ieee prec emax nan_plus nan_minus nan_opp nan_abs Hp).
  destruct (xnonempty_member (xv xl) (xv xu) NX) as [mx Mx].
  assert (Ex : exists z : R, range_2 (fun x y : R => x - y) (in_interval_1 xl xu)
                               (in_interval_1 xl xu) z)
    by (exists (mx - mx), mx, mx; exact (conj Mx (conj Mx eq_refl))).
  assert (Hv' : range_upper (range_2 (fun x y : R => x - y) (in_interval_1 xl xu)
                               (in_interval_1 xl xu)) v).
  { apply (range_upper_ext (range_2 (fun s t : R => t - s) (in_interval_1 xl xu)
                              (in_interval_1 xl xu))); [|exact Hv].
    intros z. apply iff_sym. apply sqw_range_swap. }
  rewrite (range_upper_unique _ _ _ Ex Hv'
             (range_sub_upper (xv xl) (xv xu) (xv xl) (xv xu) NX NX)).
  reflexivity.
Qed.

(** * Two limbs: the squared values *)

Lemma sqw_zero_canonical : canonical_2 pzero pzero.
Proof.
left. split; [reflexivity|split; [reflexivity|]]. exact (normalized_2_lead prec emax pzero).
Qed.

Lemma sqw_xv2_zero : xv2 pzero pzero = XFin 0.
Proof.
rewrite (xval_2_fin prec emax pzero pzero eq_refl). f_equal. change (b2r pzero) with 0. ring.
Qed.

(* A canonical value that stands for 0 has a zero leading limb. *)
Lemma sqw_canonical_zero :
  forall x0 x1 : float, canonical_2 x0 x1 -> xv2 x0 x1 = XFin 0 -> zero x0.
Proof.
intros x0 x1 C E. destruct x0 as [s|s|s pl Hpl|s m e He].
- exists s. reflexivity.
- unfold xval_2 in E. cbn in E. discriminate E.
- unfold xval_2 in E. cbn in E. discriminate E.
- exfalso. apply (xval_2_nonzero prec emax _ x1 C);
    [intros K; discriminate K|intros [s' K]; discriminate K|exact E].
Qed.

Lemma sqw_xv2_notfin :
  forall x0 x1 : float, is_finite prec emax x0 = false -> forall r : R, xv2 x0 x1 <> XFin r.
Proof.
intros x0 x1 F r. unfold xval_2. rewrite F. destruct (is_nan prec emax x0); discriminate.
Qed.

(* The pair s of interval_sqr_2 is canonical and stands for sqw_mig. *)
Lemma sqw_s_2 :
  forall xl0 xl1 xu0 xu1 w0 w1 : float,
  canonical_2 xl0 xl1 -> canonical_2 xu0 xu1 ->
  canonical_2 w0 w1 -> xv2 w0 w1 = xopp (xv2 xu0 xu1) ->
  canonical_2 (if flt pzero xl0 then xl0 else if flt xu0 pzero then w0 else pzero)
              (if flt pzero xl0 then xl1 else if flt xu0 pzero then w1 else pzero) /\
  xv2 (if flt pzero xl0 then xl0 else if flt xu0 pzero then w0 else pzero)
      (if flt pzero xl0 then xl1 else if flt xu0 pzero then w1 else pzero)
  = sqw_mig (xv2 xl0 xl1) (xv2 xu0 xu1).
Proof.
intros xl0 xl1 xu0 xu1 w0 w1 Cl Cu Cw Ew.
destruct (lead_tests prec emax xl0 xl1 Cl) as [_ [Pl _]].
destruct (lead_tests prec emax xu0 xu1 Cu) as [Nu _].
rewrite (lt_xval prec emax pzero xl0), (lt_xval prec emax xu0 pzero), (xval_pzero prec emax).
rewrite Pl, Nu. unfold sqw_mig.
destruct (xlt (XFin 0) (xv2 xl0 xl1)); [split; [exact Cl|reflexivity]|].
destruct (xlt (xv2 xu0 xu1) (XFin 0)); [split; [exact Cw|exact Ew]|].
split; [exact sqw_zero_canonical|exact sqw_xv2_zero].
Qed.

(* The pair g of interval_sqr_2 is canonical and stands for sqw_mag. *)
Lemma sqw_g_2 :
  forall a0 a1 b0 b1 xl0 xl1 xu0 xu1 : float,
  canonical_2 a0 a1 -> xv2 a0 a1 = xabs (xv2 xl0 xl1) ->
  canonical_2 b0 b1 -> xv2 b0 b1 = xabs (xv2 xu0 xu1) ->
  canonical_2 (if lt_2_2 a0 a1 b0 b1 then b0 else a0) (if lt_2_2 a0 a1 b0 b1 then b1 else a1) /\
  xv2 (if lt_2_2 a0 a1 b0 b1 then b0 else a0) (if lt_2_2 a0 a1 b0 b1 then b1 else a1)
  = sqw_mag (xv2 xl0 xl1) (xv2 xu0 xu1).
Proof.
intros a0 a1 b0 b1 xl0 xl1 xu0 xu1 Ca Ea Cb Eb.
destruct (select_lt_2_xmax prec emax a0 a1 b0 b1 Ca Cb) as [C E].
split; [exact C|]. rewrite E, Ea, Eb. reflexivity.
Qed.

(** * interval_sqr_2 *)

(* The listing for any canonical pairs s and g that stand for sqw_mig and sqw_mag, with the
   outputs (l, e) of mul_ext_2_2 on s and s and (f, h) on g and g. *)
Lemma sqw_sqr_2_of :
  (4 <= prec)%Z ->
  forall xl0 xl1 xu0 xu1 s0 s1 g0 g1 l0 l1 e0 e1 f0 f1 h0 h1 : float,
  interval_2 xl0 xl1 xu0 xu1 ->
  canonical_2 s0 s1 -> xv2 s0 s1 = sqw_mig (xv2 xl0 xl1) (xv2 xu0 xu1) ->
  canonical_2 g0 g1 -> xv2 g0 g1 = sqw_mag (xv2 xl0 xl1) (xv2 xu0 xu1) ->
  corner prec emax s0 s1 s0 s1 l0 l1 e0 e1 -> corner prec emax g0 g1 g0 g1 f0 f1 h0 h1 ->
  forall zl0 zl1 zu0 zu1 : float,
  zl0 = (if flt xl0 pinf then (if lt_2_2 f0 f1 l0 l1 then f0 else l0) else pinf) ->
  zl1 = (if flt xl0 pinf then (if lt_2_2 f0 f1 l0 l1 then f1 else l1) else pzero) ->
  zu0 = (if flt xl0 pinf then (if lt_2_2 e0 e1 h0 h1 then h0 else e0) else ninf) ->
  zu1 = (if flt xl0 pinf then (if lt_2_2 e0 e1 h0 h1 then h1 else e1) else pzero) ->
  interval_2 zl0 zl1 zu0 zu1 /\
  (interval_empty_2 zl0 zl1 zu0 zu1 <-> interval_empty_2 xl0 xl1 xu0 xu1) /\
  (forall x : R, in_interval_2 xl0 xl1 xu0 xu1 x -> in_interval_2 zl0 zl1 zu0 zu1 (x * x)) /\
  (interval_bounded_2 xl0 xl1 xu0 xu1 ->
   forall lo hi : R,
   range_lower (range_1 (fun x : R => x * x) (in_interval_2 xl0 xl1 xu0 xu1)) (XFin lo) ->
   range_upper (range_1 (fun x : R => x * x) (in_interval_2 xl0 xl1 xu0 xu1)) (XFin hi) ->
   (interval_bounded_2 zl0 zl1 zu0 zu1 ->
    lo - (b2r zl0 + b2r zl1) <= mul_outward_rel emin prec * Rabs lo + mul_outward_abs emin prec /\
    (b2r zu0 + b2r zu1) - hi <= mul_outward_rel emin prec * Rabs hi + mul_outward_abs emin prec)) /\
  (interval_nonempty_2 xl0 xl1 xu0 xu1 ->
   (range_lower (range_1 (fun x : R => x * x) (in_interval_2 xl0 xl1 xu0 xu1)) (XInf true) ->
    xval_2 zl0 zl1 = XInf true) /\
   (range_upper (range_1 (fun x : R => x * x) (in_interval_2 xl0 xl1 xu0 xu1)) (XInf false) ->
    xval_2 zu0 zu1 = XInf false)) /\
  (interval_nonempty_2 xl0 xl1 xu0 xu1 ->
   (zero xl0 /\ zero xu0) ->
   zero zl0 /\ zero zl1 /\ zero zu0 /\ zero zu1) /\
  (interval_bounded_2 xl0 xl1 xu0 xu1 ->
   (forall z : R,
    range_1 (fun x : R => x * x) (in_interval_2 xl0 xl1 xu0 xu1) z ->
    Rabs z <= bpow radix2 (emax - 2)) ->
   interval_bounded_2 zl0 zl1 zu0 zu1).
Proof.
intros Hp xl0 xl1 xu0 xu1 s0 s1 g0 g1 l0 l1 e0 e1 f0 f1 h0 h1 CX Cs Es Cg Eg KS KG
       zl0 zl1 zu0 zu1 Z0 Z1 Z2 Z3.
destruct (mul_rel_bounds prec emax Hp) as [A0 A1].
destruct KS as [Cl [Ce [Ks1 [Ks2 [Ts1 [Ts2 [Zs Fs]]]]]]].
destruct KG as [Cf [Ch [Kg1 [Kg2 [Tg1 [Tg2 [Zg Fg]]]]]]].
destruct (select_lt_2_xmin prec emax l0 l1 f0 f1 Cl Cf) as [Cp Ep].
destruct (select_lt_2_xmax prec emax e0 e1 h0 h1 Ce Ch) as [Cr Er].
set (p0 := if lt_2_2 f0 f1 l0 l1 then f0 else l0) in *.
set (p1 := if lt_2_2 f0 f1 l0 l1 then f1 else l1) in *.
set (r0 := if lt_2_2 e0 e1 h0 h1 then h0 else e0) in *.
set (r1 := if lt_2_2 e0 e1 h0 h1 then h1 else e1) in *.
assert (Rl := xle_refl_l _ _ Ks1). assert (Rf := xle_refl_l _ _ Kg1).
assert (Re := xle_refl_r _ _ Ks2). assert (Rh := xle_refl_r _ _ Kg2).
assert (Core : interval_nonempty_2 xl0 xl1 xu0 xu1 -> interval_nonempty_2 xl0 xl1 xu0 xu1 ->
               canonical_2 p0 p1 /\ canonical_2 r0 r1 /\
               forall x y : R, in_interval_2 xl0 xl1 xu0 xu1 x -> in_interval_2 xl0 xl1 xu0 xu1 y ->
               in_interval_2 p0 p1 r0 r1 (x * x)).
{ intros NX _. split; [exact Cp|split; [exact Cr|]].
  intros x y Hx _.
  assert (Nn : xnonempty (xv2 xl0 xl1) (xv2 xu0 xu1)) by exact (proj2 (proj2 NX)).
  assert (Rz : range_1 (fun x : R => x * x) (xmember (xv2 xl0 xl1) (xv2 xu0 xu1)) (x * x))
    by (exists x; split; [exact Hx|reflexivity]).
  assert (L := proj1 (sqw_lower _ _ Nn) _ Rz). assert (U := proj1 (sqw_upper _ _ Nn) _ Rz).
  rewrite <- Es in L. rewrite <- Eg in U.
  split.
  - rewrite Ep. apply xle_trans with (xv2 l0 l1); [exact (xmin_le_l _ _ Rl Rf)|].
    exact (xle_trans _ _ _ Ks1 L).
  - rewrite Er. apply xle_trans with (xv2 h0 h1); [exact (xle_trans _ _ _ U Kg2)|].
    exact (xmax_ge_r _ _ Re Rh). }
assert (Z0' : zl0 = (if andb (flt xl0 pinf) (flt xl0 pinf) then p0 else pinf))
  by (rewrite andb_diag; exact Z0).
assert (Z1' : zl1 = (if andb (flt xl0 pinf) (flt xl0 pinf) then p1 else pzero))
  by (rewrite andb_diag; exact Z1).
assert (Z2' : zu0 = (if andb (flt xl0 pinf) (flt xl0 pinf) then r0 else ninf))
  by (rewrite andb_diag; exact Z2).
assert (Z3' : zu1 = (if andb (flt xl0 pinf) (flt xl0 pinf) then r1 else pzero))
  by (rewrite andb_diag; exact Z3).
destruct (interval_tail_2 prec emax (fun x _ : R => x * x) xl0 xl1 xu0 xu1 xl0 xl1 xu0 xu1
            p0 p1 r0 r1 CX CX Core zl0 zl1 zu0 zu1 Z0' Z1' Z2' Z3') as [I1 [I2 [I3 EQ]]].
split; [exact I1|].
split.
{ split.
  - intros E. destruct (proj1 I2 E) as [K|K]; exact K.
  - intros E. exact (proj2 I2 (or_introl E)). }
split; [intros x Hx; exact (I3 x x Hx Hx)|].
(* What a bounded operand gives: s and g finite, and their squares squares of members. *)
assert (Bnd : interval_bounded_2 xl0 xl1 xu0 xu1 ->
  interval_nonempty_2 xl0 xl1 xu0 xu1 /\ fin s0 /\ fin g0 /\
  xv2 s0 s1 = XFin (b2r s0 + b2r s1) /\ xv2 g0 g1 = XFin (b2r g0 + b2r g1) /\
  (exists x0 : R, in_interval_2 xl0 xl1 xu0 xu1 x0 /\
     x0 * x0 = (b2r s0 + b2r s1) * (b2r s0 + b2r s1)) /\
  (exists x1 : R, in_interval_2 xl0 xl1 xu0 xu1 x1 /\
     x1 * x1 = (b2r g0 + b2r g1) * (b2r g0 + b2r g1))).
{ intros BX. assert (NX := bounded_nonempty_2 prec emax _ _ _ _ CX BX).
  destruct BX as [Fxl Fxu].
  assert (EL := xval_2_fin prec emax xl0 xl1 Fxl). assert (EU := xval_2_fin prec emax xu0 xu1 Fxu).
  assert (Nn : xnonempty (xv2 xl0 xl1) (xv2 xu0 xu1)) by exact (proj2 (proj2 NX)).
  destruct (sqw_mig_spec _ _ Nn) as [m [x0 [Em [M0 [Q0 _]]]]].
  rewrite <- Es in Em. destruct (xval_2_fin_inv prec emax s0 s1 m Em) as [Fs0 Vm].
  destruct (sqw_mag_spec _ _ Nn) as [[Einf _]|[M [x1 [EM [M1 [Q1 _]]]]]].
  { exfalso. destruct (sqw_mag_fin (b2r xl0 + b2r xl1) (b2r xu0 + b2r xu1)) as [M' EM'].
    rewrite <- EL, <- EU in EM'. rewrite EM' in Einf. discriminate Einf. }
  rewrite <- Eg in EM. destruct (xval_2_fin_inv prec emax g0 g1 M EM) as [Fg0 VM].
  split; [exact NX|split; [exact Fs0|split; [exact Fg0|]]].
  split; [rewrite Em, Vm; reflexivity|split; [rewrite EM, VM; reflexivity|]].
  split.
  - exists x0. split; [exact M0|]. rewrite <- Vm. exact Q0.
  - exists x1. split; [exact M1|]. rewrite <- VM. exact Q1. }
split.
{ (* I4, a bounded operand *)
  intros BX lo hi Hlo Hhi.
  destruct (Bnd BX) as [NX [Fs0 [Fg0 [ES [EG [[x0 [M0 Q0]] [x1 [M1 Q1]]]]]]]].
  destruct (EQ NX NX) as [Q0' [Q1' [Q2' Q3']]]. rewrite Q0', Q1', Q2', Q3'.
  assert (Nn : xnonempty (xv2 xl0 xl1) (xv2 xu0 xu1)) by exact (proj2 (proj2 NX)).
  assert (Ex : exists z : R, range_1 (fun x : R => x * x) (in_interval_2 xl0 xl1 xu0 xu1) z)
    by (exists (x0 * x0), x0; split; [exact M0|reflexivity]).
  assert (Elo := range_lower_unique _ _ _ Ex Hlo (sqw_lower _ _ Nn)).
  assert (Ehi := range_upper_unique _ _ _ Ex Hhi (sqw_upper _ _ Nn)).
  rewrite <- Es, ES in Elo. rewrite <- Eg, EG in Ehi. cbn [xmul0] in Elo, Ehi.
  injection Elo as Elo. injection Ehi as Ehi.
  set (Sv := b2r s0 + b2r s1) in *. set (Gv := b2r g0 + b2r g1) in *.
  assert (InR : forall x : R, in_interval_2 xl0 xl1 xu0 xu1 x -> lo <= x * x <= hi).
  { intros x Hx.
    assert (Rz : range_1 (fun x : R => x * x) (in_interval_2 xl0 xl1 xu0 xu1) (x * x))
      by (exists x; split; [exact Hx|reflexivity]).
    generalize (proj1 Hlo _ Rz) (proj1 Hhi _ Rz). cbn [xle]. intros K1 K2.
    split; [exact (Rle_bool_inv _ _ K1)|exact (Rle_bool_inv _ _ K2)]. }
  intros [Fz0 Fz1]. split.
  - assert (Ez := xval_2_fin prec emax p0 p1 Fz0). rewrite Ep in Ez.
    destruct (xmin_cases (xv2 l0 l1) (xv2 f0 f1)) as [E|E]; rewrite E in Ez.
    + rewrite Elo. exact (Ts1 Fs0 Fs0 _ Ez).
    + apply (min_tight _ _ lo _ (Gv * Gv) (conj A0 A1)).
      * rewrite <- Q1. exact (proj1 (InR x1 M1)).
      * exact (Tg1 Fg0 Fg0 _ Ez).
  - assert (Ez := xval_2_fin prec emax r0 r1 Fz1). rewrite Er in Ez.
    destruct (xmax_cases (xv2 e0 e1) (xv2 h0 h1)) as [E|E]; rewrite E in Ez.
    + apply (max_tight _ _ hi _ (Sv * Sv) (conj A0 A1)).
      * rewrite <- Q0. exact (proj2 (InR x0 M0)).
      * exact (Ts2 Fs0 Fs0 _ Ez).
    + rewrite Ehi. exact (Tg2 Fg0 Fg0 _ Ez). }
split.
{ (* an infinite bound of the exact range *)
  intros NX. destruct (EQ NX NX) as [Q0' [Q1' [Q2' Q3']]]. rewrite Q0', Q1', Q2', Q3'.
  assert (Nn : xnonempty (xv2 xl0 xl1) (xv2 xu0 xu1)) by exact (proj2 (proj2 NX)).
  destruct (xnonempty_member _ _ Nn) as [mx Mx].
  assert (Ex : exists z : R, range_1 (fun x : R => x * x) (in_interval_2 xl0 xl1 xu0 xu1) z)
    by (exists (mx * mx), mx; split; [exact Mx|reflexivity]).
  split.
  - intros Hlo. exfalso.
    assert (Elo := range_lower_unique _ _ _ Ex Hlo (sqw_lower _ _ Nn)).
    destruct (sqw_mig_spec _ _ Nn) as [m [_ [Em _]]]. rewrite Em in Elo.
    cbn [xmul0] in Elo. discriminate Elo.
  - intros Hhi.
    assert (Ehi := range_upper_unique _ _ _ Ex Hhi (sqw_upper _ _ Nn)). rewrite <- Eg in Ehi.
    apply xle_pinf. rewrite Ehi, Er.
    apply xle_trans with (xv2 h0 h1); [exact Kg2|exact (xmax_ge_r _ _ Re Rh)]. }
split.
{ (* the operand [0, 0] *)
  intros NX [Zl Zu]. destruct (EQ NX NX) as [Q0' [Q1' [Q2' Q3']]]. rewrite Q0', Q1', Q2', Q3'.
  destruct (xval_2_zero prec emax xl0 xl1 (proj1 NX) Zl) as [EL0 _].
  destruct (xval_2_zero prec emax xu0 xu1 (proj1 (proj2 NX)) Zu) as [EU0 _].
  assert (Zs0 : zero s0).
  { apply (sqw_canonical_zero s0 s1 Cs). rewrite Es, EL0, EU0. exact sqw_mig_00. }
  assert (Zg0 : zero g0).
  { apply (sqw_canonical_zero g0 g1 Cg). rewrite Eg, EL0, EU0. exact sqw_mag_00. }
  destruct (Zs (or_introl Zs0)) as [zl0' [zl1' [ze0 ze1]]].
  destruct (Zg (or_introl Zg0)) as [zf0 [zf1 [zh0 zh1]]].
  unfold p0, p1, r0, r1.
  destruct (lt_2_2 f0 f1 l0 l1); destruct (lt_2_2 e0 e1 h0 h1);
    refine (conj _ (conj _ (conj _ _))); assumption. }
(* I5 *)
intros BX W.
destruct (Bnd BX) as [NX [Fs0 [Fg0 [ES [EG [[x0 [M0 Q0]] [x1 [M1 Q1]]]]]]]].
destruct (EQ NX NX) as [Q0' [Q1' [Q2' Q3']]]. rewrite Q0', Q1', Q2', Q3'.
assert (Ws : Rabs ((b2r s0 + b2r s1) * (b2r s0 + b2r s1)) <= bpow radix2 (emax - 2)).
{ rewrite <- Q0. apply W. exists x0. split; [exact M0|reflexivity]. }
assert (Wg : Rabs ((b2r g0 + b2r g1) * (b2r g0 + b2r g1)) <= bpow radix2 (emax - 2)).
{ rewrite <- Q1. apply W. exists x1. split; [exact M1|reflexivity]. }
destruct (Fs Fs0 Fs0 Ws) as [Fl0 Fe0]. destruct (Fg Fg0 Fg0 Wg) as [Ff0 Fh0].
split; unfold finite;
  [unfold p0; destruct (lt_2_2 f0 f1 l0 l1)|unfold r0; destruct (lt_2_2 e0 e1 h0 h1)];
  assumption.
Qed.

Theorem sqw_sqr_2_all :
  (4 <= prec)%Z ->
  forall xl0 xl1 xu0 xu1 : float,
  interval_2 xl0 xl1 xu0 xu1 ->
  let '(zl0, zl1, zu0, zu1) :=
    IeeeModel.interval_sqr_2 prec emax nan_plus nan_minus nan_opp nan_abs nan_fma xl0 xl1 xu0 xu1 in
  interval_2 zl0 zl1 zu0 zu1 /\
  (interval_empty_2 zl0 zl1 zu0 zu1 <-> interval_empty_2 xl0 xl1 xu0 xu1) /\
  (forall x : R, in_interval_2 xl0 xl1 xu0 xu1 x -> in_interval_2 zl0 zl1 zu0 zu1 (x * x)) /\
  (interval_bounded_2 xl0 xl1 xu0 xu1 ->
   forall lo hi : R,
   range_lower (range_1 (fun x : R => x * x) (in_interval_2 xl0 xl1 xu0 xu1)) (XFin lo) ->
   range_upper (range_1 (fun x : R => x * x) (in_interval_2 xl0 xl1 xu0 xu1)) (XFin hi) ->
   (interval_bounded_2 zl0 zl1 zu0 zu1 ->
    lo - (b2r zl0 + b2r zl1) <= mul_outward_rel emin prec * Rabs lo + mul_outward_abs emin prec /\
    (b2r zu0 + b2r zu1) - hi <= mul_outward_rel emin prec * Rabs hi + mul_outward_abs emin prec)) /\
  (interval_nonempty_2 xl0 xl1 xu0 xu1 ->
   (range_lower (range_1 (fun x : R => x * x) (in_interval_2 xl0 xl1 xu0 xu1)) (XInf true) ->
    xval_2 zl0 zl1 = XInf true) /\
   (range_upper (range_1 (fun x : R => x * x) (in_interval_2 xl0 xl1 xu0 xu1)) (XInf false) ->
    xval_2 zu0 zu1 = XInf false)) /\
  (interval_nonempty_2 xl0 xl1 xu0 xu1 ->
   (zero xl0 /\ zero xu0) ->
   zero zl0 /\ zero zl1 /\ zero zu0 /\ zero zu1) /\
  (interval_bounded_2 xl0 xl1 xu0 xu1 ->
   (forall z : R,
    range_1 (fun x : R => x * x) (in_interval_2 xl0 xl1 xu0 xu1) z ->
    Rabs z <= bpow radix2 (emax - 2)) ->
   interval_bounded_2 zl0 zl1 zu0 zu1).
Proof.
intros Hp xl0 xl1 xu0 xu1 CX.
destruct (interval_2_canonical prec emax _ _ _ _ CX) as [Cxl Cxu].
assert (NN : ~ nan xl0 /\ ~ nan xu0).
{ destruct CX as [[E0 [_ [E2 _]]]|[_ [_ N]]].
  - rewrite E0, E2. split; intros K; discriminate K.
  - split; intros K.
    + rewrite (xval_2_nan prec emax xl0 xl1 K) in N. destruct N as [N _]. discriminate N.
    + rewrite (xval_2_nan prec emax xu0 xu1 K) in N. destruct N as [N _].
      destruct (xv2 xl0 xl1) as [|[|]|r]; discriminate N. }
destruct NN as [Nxl Nxu].
assert (Vl := xval_2_not_nan prec emax xl0 xl1 Cxl Nxl).
assert (Vu := xval_2_not_nan prec emax xu0 xu1 Cxu Nxu).
unfold IeeeModel.interval_sqr_2.
generalize (abs_2_ext prec emax nan_opp Hp1 xl0 xl1 Cxl) (abs_2_ext prec emax nan_opp Hp1 xu0 xu1 Cxu)
           (neg_2_ext prec emax nan_opp xu0 xu1 Cxu).
destruct (IeeeModel.abs_2 prec emax nan_opp xl0 xl1) as [a0 a1].
destruct (IeeeModel.abs_2 prec emax nan_opp xu0 xu1) as [b0 b1].
destruct (IeeeModel.neg_2 prec emax nan_opp xu0 xu1) as [w0 w1].
intros [Ca Ea] [Cb Eb] [Cw Ew].
destruct (sqw_s_2 xl0 xl1 xu0 xu1 w0 w1 Cxl Cxu Cw Ew) as [Cs Es].
destruct (sqw_g_2 a0 a1 b0 b1 xl0 xl1 xu0 xu1 Ca Ea Cb Eb) as [Cg Eg].
cbv beta iota zeta.
set (S0 := if flt pzero xl0 then xl0 else if flt xu0 pzero then w0 else pzero) in *.
set (S1 := if flt pzero xl0 then xl1 else if flt xu0 pzero then w1 else pzero) in *.
set (G0 := if lt_2_2 a0 a1 b0 b1 then b0 else a0) in *.
set (G1 := if lt_2_2 a0 a1 b0 b1 then b1 else a1) in *.
assert (NS : ~ nan S0).
{ intros K. apply (sqw_mig_nn _ _ Vl Vu). rewrite <- Es. exact (xval_2_nan prec emax S0 S1 K). }
assert (NG : ~ nan G0).
{ intros K. apply (sqw_mag_nn _ _ Vl Vu). rewrite <- Eg. exact (xval_2_nan prec emax G0 G1 K). }
generalize (mul_ext_corner prec emax nan_plus nan_minus nan_opp nan_abs nan_fma Hp
              S0 S1 S0 S1 Cs Cs NS NS)
           (mul_ext_corner prec emax nan_plus nan_minus nan_opp nan_abs nan_fma Hp
              G0 G1 G0 G1 Cg Cg NG NG).
destruct (IeeeModel.mul_ext_2_2 prec emax nan_plus nan_minus nan_opp nan_abs nan_fma S0 S1 S0 S1)
  as [[[l0 l1] e0] e1].
destruct (IeeeModel.mul_ext_2_2 prec emax nan_plus nan_minus nan_opp nan_abs nan_fma G0 G1 G0 G1)
  as [[[f0 f1] h0] h1].
intros KS KG. cbv beta iota zeta. rewrite (neg_pinf prec emax nan_opp).
exact (sqw_sqr_2_of Hp xl0 xl1 xu0 xu1 S0 S1 G0 G1 l0 l1 e0 e1 f0 f1 h0 h1 CX Cs Es Cg Eg KS KG
         _ _ _ _ eq_refl eq_refl eq_refl eq_refl).
Qed.

(** * interval_width_2 *)

(* The constants A and B of the directed sum, from precision 3: A <= 1 and
   B <= 2^(emax - 2). *)
Lemma sqw_add_rel_bounds : (3 <= prec)%Z -> 0 <= add_outward_rel emin prec <= 1.
Proof.
intros Hp. assert (Hp2 : (2 <= prec)%Z) by lia.
destruct (E_add_2_le_eighth prec emax Hp) as [E0 E1].
destruct (G_3_le prec emax Hp2) as [G0 G1].
assert (Ut : 0 < u prec <= / 8) by exact (Ball2.u_bounds prec 3 Hp). destruct Ut as [U0 U1].
unfold add_outward_rel, outward_rel.
set (t := u prec) in *. set (E := Model.up_ball_add_2_0 emin prec) in *.
set (G := Model.up_ball_add_1_1 emin prec) in *.
assert (P3 : 1 <= (1 + t) ^ 3 <= 729 / 512).
{ replace ((1 + t) ^ 3) with ((1 + t) * ((1 + t) * (1 + t))) by ring.
  assert (S2 : (1 + t) * (1 + t) <= 9 / 8 * (9 / 8)) by (apply Rmult_le_compat; lra).
  assert (S2' : 1 <= (1 + t) * (1 + t)) by nra.
  split; [nra|]. apply Rle_trans with (9 / 8 * (9 / 8 * (9 / 8))); [apply Rmult_le_compat; nra|lra]. }
assert (T2 : 0 <= t ^ 2 <= / 64).
{ replace (t ^ 2) with (t * t) by ring.
  split; [apply Rmult_le_pos; lra|]. apply Rle_trans with (/ 8 * / 8); [apply Rmult_le_compat; lra|lra]. }
assert (A1 : 0 <= 2 * (1 + t) ^ 3 * G <= 2 * (729 / 512) * 2)
  by (split; [apply Rmult_le_pos; lra|apply Rmult_le_compat; lra]).
assert (A2 : 0 <= 2 * (1 + t) ^ 3 * G * E <= 2 * (729 / 512) * 2 * / 8)
  by (split; [apply Rmult_le_pos; lra|apply Rmult_le_compat; lra]).
set (N := 2 * (1 + t) ^ 3 * G * E + 2 * t ^ 2).
assert (QN : 0 <= N <= 761 / 1024) by (unfold N; lra).
assert (R3 : 0 <= 3 / (1 - 4 * t) * t ^ 2 <= 3 / 32).
{ assert (I : 0 < / (1 - 4 * t)) by (apply Rinv_0_lt_compat; lra).
  assert (Hq : 0 <= t * t) by (apply Rmult_le_pos; lra).
  assert (Hq2 : t * t <= / 8 * / 8) by (apply Rmult_le_compat; lra).
  replace (3 / (1 - 4 * t) * t ^ 2) with (3 * (t * t) / (1 - 4 * t)) by (field; lra).
  split.
  - unfold Rdiv. apply Rmult_le_pos; lra.
  - apply Rmult_le_reg_r with (1 - 4 * t); [lra|].
    unfold Rdiv. rewrite Rmult_assoc, Rinv_l by lra. lra. }
set (rel := 3 / (1 - 4 * t) * t ^ 2) in *.
assert (I0 : 0 < / (1 - t)) by (apply Rinv_0_lt_compat; lra).
assert (I1 : / (1 - t) <= 8 / 7).
{ apply Rmult_le_reg_r with (1 - t); [lra|]. rewrite Rinv_l by lra. lra. }
assert (K1 : 0 <= N * (1 + rel) <= 761 / 1024 * (35 / 32))
  by (split; [apply Rmult_le_pos; lra|apply Rmult_le_compat; lra]).
assert (K2 : N * (1 + rel) * / (1 - t) <= 761 / 1024 * (35 / 32) * (8 / 7))
  by (apply Rmult_le_compat; lra).
unfold Rdiv. split; [apply Rmult_le_pos; lra|lra].
Qed.

Lemma sqw_add_abs_le : (3 <= prec)%Z -> add_outward_abs emin prec <= bpow radix2 (emax - 2).
Proof.
intros Hp. assert (Hp2 : (2 <= prec)%Z) by lia.
destruct (G_3_le prec emax Hp2) as [G0 G1].
destruct (H_add_le_tiny prec emax Hp) as [H0 H1].
assert (Ut : 0 < u prec <= / 8) by exact (Ball2.u_bounds prec 3 Hp). destruct Ut as [U0 U1].
assert (Eq : eta emin <= bpow radix2 (emax - 8)) by (unfold eta; apply bpow_le; lia).
assert (Ep : 0 < eta emin) by (unfold eta; apply bpow_gt_0).
assert (B4 : bpow radix2 (emax - 4) = 16 * bpow radix2 (emax - 8)).
{ replace (emax - 4)%Z with (4 + (emax - 8))%Z by ring. rewrite bpow_plus. reflexivity. }
assert (B2 : bpow radix2 (emax - 2) = 64 * bpow radix2 (emax - 8)).
{ replace (emax - 2)%Z with (6 + (emax - 8))%Z by ring. rewrite bpow_plus. reflexivity. }
unfold add_outward_abs, outward_abs. rewrite Rmult_0_r, Rplus_0_r, B2.
rewrite B4 in H1.
set (t := u prec) in *. set (G := Model.up_ball_add_1_1 emin prec) in *.
set (Hc := Model.up_ball_add_1_2 emin prec) in *. set (e := eta emin) in *.
set (q := bpow radix2 (emax - 8)) in *.
assert (P2 : 1 <= (1 + t) ^ 2 <= 81 / 64).
{ replace ((1 + t) ^ 2) with ((1 + t) * (1 + t)) by ring. split; [nra|].
  apply Rle_trans with (9 / 8 * (9 / 8)); [apply Rmult_le_compat; lra|lra]. }
assert (Ge : 0 <= / 2 * G * e <= e).
{ split; [apply Rmult_le_pos; [apply Rmult_le_pos; lra|lra]|].
  apply Rle_trans with (/ 2 * 2 * e); [|lra].
  apply Rmult_le_compat_r; [lra|]. apply Rmult_le_compat_l; lra. }
assert (K : (1 + t) ^ 2 * (/ 2 * G * e + Hc) <= 81 / 64 * (17 * q))
  by (apply Rmult_le_compat; lra).
lra.
Qed.

Theorem sqw_width_2_all :
  (3 <= prec)%Z ->
  forall xl0 xl1 xu0 xu1 : float,
  interval_2 xl0 xl1 xu0 xu1 ->
  let w := IeeeModel.interval_width_2 prec emax nan_plus nan_minus nan_opp nan_abs nan_fma
             xl0 xl1 xu0 xu1 in
  (interval_empty_2 xl0 xl1 xu0 xu1 -> nan w) /\
  (interval_nonempty_2 xl0 xl1 xu0 xu1 ->
   forall v : xreal,
   range_upper (range_2 (fun s t : R => t - s) (in_interval_2 xl0 xl1 xu0 xu1)
                  (in_interval_2 xl0 xl1 xu0 xu1)) v ->
   xle v (xv w) = true /\
   (forall W : R, v = XFin W -> W <= bpow radix2 (emax - 2) ->
    finite w /\
    b2r w <= RU emin prec (W + add_outward_rel emin prec * W + add_outward_abs emin prec))).
Proof.
intros Hp xl0 xl1 xu0 xu1 CX. cbv zeta.
destruct (sqw_add_rel_bounds Hp) as [A0 A1]. assert (B1 := sqw_add_abs_le Hp).
generalize (interval_sub_2_all prec emax nan_plus nan_minus nan_opp nan_abs nan_fma Hp
              xl0 xl1 xu0 xu1 xl0 xl1 xu0 xu1 CX CX).
unfold IeeeModel.interval_width_2, IeeeModel.interval_sub_2.
destruct (IeeeModel.sub_down_2_2 prec emax nan_plus nan_minus nan_opp nan_abs nan_fma
            xl0 xl1 xu0 xu1) as [l0 l1].
destruct (IeeeModel.sub_up_2_2 prec emax nan_plus nan_minus nan_opp nan_abs nan_fma
            xu0 xu1 xl0 xl1) as [h0 h1].
cbv beta iota zeta. rewrite andb_diag.
intros Sub. split.
{ intros [E0 [_ [E2 _]]]. unfold nan. rewrite E0, E2. reflexivity. }
intros NX v Hv. revert Sub.
assert (Nn : xnonempty (xv2 xl0 xl1) (xv2 xu0 xu1)) by exact (proj2 (proj2 NX)).
assert (L : flt xl0 pinf = true).
{ rewrite (lt_pinf_xval prec emax xl0), <- (xlt_xval_2_pinf prec emax xl0 xl1).
  exact (proj1 (proj2 Nn)). }
rewrite L. cbv beta iota.
rewrite !(lt_abs_pinf prec emax nan_abs).
destruct (xnonempty_member _ _ Nn) as [mx Mx].
assert (Ex : exists z : R, range_2 (fun x y : R => x - y) (in_interval_2 xl0 xl1 xu0 xu1)
                             (in_interval_2 xl0 xl1 xu0 xu1) z)
  by (exists (mx - mx), mx, mx; exact (conj Mx (conj Mx eq_refl))).
assert (Hv' : range_upper (range_2 (fun x y : R => x - y) (in_interval_2 xl0 xl1 xu0 xu1)
                             (in_interval_2 xl0 xl1 xu0 xu1)) v).
{ apply (range_upper_ext (range_2 (fun s t : R => t - s) (in_interval_2 xl0 xl1 xu0 xu1)
                            (in_interval_2 xl0 xl1 xu0 xu1))); [|exact Hv].
  intros z. apply iff_sym. apply sqw_range_swap. }
assert (Ev := range_upper_unique _ _ _ Ex Hv' (range_sub_upper _ _ _ _ Nn Nn)).
destruct (is_finite prec emax xl0) eqn:Fl; [destruct (is_finite prec emax xu0) eqn:Fu|];
  cbn [andb].
- (* a bounded operand *)
  assert (BX : interval_bounded_2 xl0 xl1 xu0 xu1) by (split; [exact Fl|exact Fu]).
  assert (EL := xval_2_fin prec emax xl0 xl1 Fl). assert (EU := xval_2_fin prec emax xu0 xu1 Fu).
  rewrite EL, EU in Ev. cbn [xadd xopp] in Ev.
  set (Lr := b2r xl0 + b2r xl1) in *. set (Ur := b2r xu0 + b2r xu1) in *.
  assert (NL : xnonempty (XFin Lr) (XFin Ur)) by (rewrite <- EL, <- EU; exact Nn).
  assert (ML : in_interval_2 xl0 xl1 xu0 xu1 Lr)
    by (unfold in_interval_2; rewrite EL, EU; exact (xmember_lower _ _ NL)).
  assert (MU : in_interval_2 xl0 xl1 xu0 xu1 Ur)
    by (unfold in_interval_2; rewrite EL, EU; exact (xmember_upper _ _ NL)).
  assert (InR : forall x : R, in_interval_2 xl0 xl1 xu0 xu1 x -> Lr <= x <= Ur).
  { intros x [K1 K2]. rewrite EL in K1. rewrite EU in K2. cbn [xle] in K1, K2.
    split; [exact (Rle_bool_inv _ _ K1)|exact (Rle_bool_inv _ _ K2)]. }
  assert (LU : Lr <= Ur) by (destruct (InR Lr ML); lra).
  assert (Wz : Ur + - Lr <= bpow radix2 (emax - 2) ->
               forall z : R,
               range_2 (fun x y : R => x - y) (in_interval_2 xl0 xl1 xu0 xu1)
                 (in_interval_2 xl0 xl1 xu0 xu1) z -> Rabs z <= bpow radix2 (emax - 2)).
  { intros HW z [x [y [Hx [Hy E]]]]. cbv beta in E. rewrite E.
    destruct (InR x Hx) as [X1 X2]. destruct (InR y Hy) as [Y1 Y2]. apply Rabs_le. lra. }
  destruct (is_finite prec emax h0) eqn:Fh; cbv beta iota; intros [I1 [I2 [I3 [I4 [I4' I5]]]]].
  + (* the upper limb pair is finite: rounded up to one limb *)
    assert (Ch := proj2 (interval_2_canonical prec emax _ _ _ _ I1)).
    assert (Hfin := xval_2_fin prec emax h0 h1 Fh).
    assert (T := to_up_2_ext prec emax Hp1 h0 h1 Ch).
    rewrite Hfin in T. cbn [xround] in T. unfold overflow_of in T.
    assert (D : Ur - Lr <= b2r h0 + b2r h1).
    { destruct (I3 Ur Lr MU ML) as [_ K]. rewrite Hfin in K. cbn [xle] in K.
      exact (Rle_bool_inv _ _ K). }
    assert (RG : b2r h0 + b2r h1 <= RU emin prec (b2r h0 + b2r h1)).
    { unfold RU. destruct (round_UP_pt radix2 fexp (b2r h0 + b2r h1)) as [_ [K _]]. exact K. }
    split.
    * rewrite Ev. revert T.
      destruct (Rlt_bool_spec (Rabs (RU emin prec (b2r h0 + b2r h1))) (bpow radix2 emax))
        as [C|C]; intros T; rewrite T.
      -- cbn [xle]. apply Rle_bool_true. lra.
      -- rewrite (Rlt_bool_false (RU emin prec (b2r h0 + b2r h1)) 0) by lra. reflexivity.
    * intros W EW HW. rewrite Ev in EW. injection EW as EW. subst W.
      assert (BZ := I5 BX BX (Wz HW)).
      assert (Hlo := range_sub_lower _ _ _ _ Nn Nn).
      replace (xadd (xv2 xl0 xl1) (xopp (xv2 xu0 xu1))) with (XFin (Lr + - Ur)) in Hlo
        by (rewrite EL, EU; reflexivity).
      rewrite Ev in Hv'.
      destruct (I4 BX BX (Lr + - Ur) (Ur + - Lr) Hlo Hv') as [T4 _].
      destruct (T4 BZ) as [_ T5].
      rewrite Rabs_pos_eq in T5 by lra.
      assert (T0 : 0 < bpow radix2 (emax - 3)) by apply bpow_gt_0.
      assert (Q2 : bpow radix2 (emax - 2) = 2 * bpow radix2 (emax - 3)).
      { replace (emax - 2)%Z with (1 + (emax - 3))%Z by ring. rewrite bpow_plus. reflexivity. }
      assert (O7 := Omega_ge_7_eighths prec emax Hp).
      assert (AW : add_outward_rel emin prec * (Ur + - Lr) <= 1 * (Ur + - Lr))
        by (apply Rmult_le_compat_r; lra).
      assert (SO : b2r h0 + b2r h1 <= Om) by lra.
      assert (R1 : RU emin prec (b2r h0 + b2r h1) <= Om)
        by (apply (RU_le prec emax); [apply (format_Omega prec emax)|exact SO]).
      assert (OT := Omega_lt_top prec emax).
      rewrite (Rlt_bool_true (Rabs (RU emin prec (b2r h0 + b2r h1))) (bpow radix2 emax)) in T
        by (rewrite Rabs_pos_eq by lra; lra).
      cbv beta iota in T.
      assert (Fw := xval_fin_inv prec emax _ _ T).
      rewrite (xval_fin prec emax _ Fw) in T. injection T as T.
      split; [exact Fw|]. rewrite T.
      unfold RU. apply round_le; auto with typeclass_instances; lra.
  + (* the upper limb pair is +infinity: the operand is too wide *)
    split; [rewrite Ev; reflexivity|].
    intros W EW HW. exfalso. rewrite Ev in EW. injection EW as EW. subst W.
    destruct (I5 BX BX (Wz HW)) as [_ K]. unfold finite in K. cbn in K. discriminate K.
- (* xu0 is not finite *)
  intros _. rewrite (sqw_width_inf _ _ Nn (or_intror (sqw_xv2_notfin xu0 xu1 Fu))) in Ev.
  rewrite Ev. split; [reflexivity|intros W K; discriminate K].
- (* xl0 is not finite *)
  intros _. rewrite (sqw_width_inf _ _ Nn (or_introl (sqw_xv2_notfin xl0 xl1 Fl))) in Ev.
  rewrite Ev. split; [reflexivity|intros W K; discriminate K].
Qed.

End IeeeIntervalS1SqrWidth.

(** * The generated statements *)

(* interval_sqr_1: the generated statement prints the condition product_large unfolded. *)
Theorem interval_sqr_1_correct : interval_sqr_1_spec.
Proof.
intros prec emax Hp0 He nan_opp nan_abs nan_fma Hp xl xu CX.
exact (sqw_sqr_1_all prec emax nan_opp nan_abs nan_fma xl xu CX).
Qed.

Theorem interval_width_1_correct : interval_width_1_spec.
Proof.
intros prec emax Hp0 He nan_plus nan_minus nan_opp nan_abs Hp xl xu CX.
exact (sqw_width_1_all prec emax nan_plus nan_minus nan_opp nan_abs Hp xl xu CX).
Qed.

(* interval_sqr_2: the generated statement prints the constants A and B of the directed
   product unfolded. *)
Theorem interval_sqr_2_correct : interval_sqr_2_spec.
Proof.
intros prec emax Hp0 He nan_plus nan_minus nan_opp nan_abs nan_fma Hp xl0 xl1 xu0 xu1 CX.
exact (sqw_sqr_2_all prec emax nan_plus nan_minus nan_opp nan_abs nan_fma Hp xl0 xl1 xu0 xu1 CX).
Qed.

(* interval_width_2: the generated statement prints the constants A and B of the directed sum
   unfolded. *)
Theorem interval_width_2_correct : interval_width_2_spec.
Proof.
intros prec emax Hp0 He nan_plus nan_minus nan_opp nan_abs nan_fma Hp xl0 xl1 xu0 xu1 CX.
exact (sqw_width_2_all prec emax nan_plus nan_minus nan_opp nan_abs nan_fma Hp
         xl0 xl1 xu0 xu1 CX).
Qed.
