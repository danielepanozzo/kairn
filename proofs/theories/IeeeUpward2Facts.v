(* Facts about the states of the two-limb round-up interval in the IEEE model, on all values
   (docs/developer/design/upward-multi.md, "Values" and "The vocabulary"), for the proofs of the
   two-limb kernels of kairn::upward::Interval<double, 2> (IeeeUpward2Predicates.v,
   IeeeUpward2Exact.v, and those of the sums and the products).

   A state is two bounds, (uh, ul) of value b and (nh, nl) of value -a, for the interval [a, b]
   (IeeeUpwardVocabulary2.v). What is here, for every precision and every emax:
   - upper pairs: an upper pair (h, l) is upper-normalized in the real model
     (Upward2RealDefs.upper_normalized), so the facts of Upward2RealOrder.v hold of its values:
     l <= 0, pred(h) < h + l <= h, the sign of the head is the sign of the value, the order of
     the values is the lexicographic order of the pairs, and a value has one pair. Also:
     |l| <= |h|, the value is in [-Omega, Omega], and h is the value rounded upward in the format
     with overflow (upper_pair_xru);
   - bounds: an upward_bound_2 is an upper pair or (+infinity, a zero); its head is its value
     rounded upward (upward_bound_head), at least its value, and compares with zero as its
     value does (upward_bound_sign);
   - states: the empty set has NaN heads and no member; a nonempty state has heads that are not
     NaN, a member, and its bounds are those of every set with its members
     (upward_2_bounds_of); its heads are a nonempty state of one limb whose bounds are the
     roundings of its bounds (upward_2_heads); with finite heads every member is within Omega
     (upward_2_bounded_range). *)
From Stdlib Require Import Reals ZArith Bool Lia Lra.
From Flocq Require Import Core Binary.
From Kairn.Gen Require Import Statements.
From Kairn Require Import IeeeBridge IeeeVocabulary IeeeOps IeeeDirected.
From Kairn Require Import IeeeIntervalVocabulary IeeeInterval1.
From Kairn Require Import IeeeUpwardVocabulary IeeeUpwardVocabulary2 IeeeUpwardExact.
From Kairn Require IeeeOperations Upward2RealDefs Upward2RealOrder.
Open Scope R_scope.

(** * Extended real numbers *)

Lemma upward2_xle_fin : forall x y : R, xle (XFin x) (XFin y) = true <-> x <= y.
Proof.
intros x y. cbn. destruct (Rle_bool_spec x y) as [H|H]; split; intros K; trivial; try lra; discriminate K.
Qed.

Lemma upward2_xlt_fin : forall x y : R, xlt (XFin x) (XFin y) = true <-> x < y.
Proof.
intros x y. cbn. destruct (Rlt_bool_spec x y) as [H|H]; split; intros K; trivial; try lra; discriminate K.
Qed.

(* A set with the members of a nonempty interval of extended real numbers has its bounds. *)
Lemma upward2_xbounds_of :
  forall (A : R -> Prop) (a b : xreal), xnonempty a b -> (forall z : R, A z <-> xmember a b z) ->
  forall lo hi : xreal, range_lower A lo -> range_upper A hi -> a = lo /\ b = hi.
Proof.
intros A a b N E lo hi L H.
destruct (upward_xnonempty_xmember a b N) as [m Hm].
assert (Ex : exists z : R, A z) by (exists m; now apply E).
assert (E' : forall z : R, xmember a b z <-> A z) by (intros z; symmetry; apply E).
split.
- apply (range_lower_unique A _ _ Ex); [|exact L].
  exact (range_lower_ext _ _ _ E' (range_member_lower _ _ N)).
- apply (range_upper_unique A _ _ Ex); [|exact H].
  exact (range_upper_ext _ _ _ E' (range_member_upper _ _ N)).
Qed.

(* The range of the identity is the set. *)
Lemma upward2_range_id : forall (X : R -> Prop) (z : R), range_1 (fun x : R => x) X z <-> X z.
Proof. intros X z. split; [intros [x [K E]]; now subst z|intros K; now exists z]. Qed.

Section Upward2Facts.
Variable prec emax : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.
Context {prec_lt_emax_ : BinarySingleNaN.Prec_lt_emax prec emax}.

Notation float := (binary_float prec emax).
Notation emin := (3 - emax - prec)%Z.
Notation fexp := (FLT_exp emin prec).
Notation format := (generic_format radix2 fexp).
Notation xv := (@xval prec emax).
Notation xv2 := (@xval_2 prec emax).
Notation Om := (omega prec emax).
Notation pinf := (infinity prec emax false).

(** * Limbs *)

Lemma upward2_val_format : forall x : float, format (val x).
Proof. intros x. exact (b2r_format prec emax x). Qed.

Lemma upward2_val_omega : forall x : float, - Om <= val x <= Om.
Proof. intros x. exact (b2r_Omega prec emax x). Qed.

Lemma upward2_omega_pos : 0 < Om.
Proof. exact (Omega_gt_0 prec emax). Qed.

Lemma upward2_format_omega : format Om.
Proof. exact (format_Omega prec emax). Qed.

Lemma upward2_val_zero : forall s : bool, val (B754_zero prec emax s) = 0.
Proof. intros s. reflexivity. Qed.

Lemma upward2_pzero_zero : zero (IeeeOperations.pzero prec emax).
Proof. exists false. reflexivity. Qed.

Lemma upward2_nan_not_finite : forall a : float, nan a -> ~ finite a.
Proof. intros a N F. unfold nan, finite in *. destruct a; discriminate. Qed.

Lemma upward2_xval_2_nan : forall h l : float, nan h -> xv2 h l = XNaN.
Proof.
intros h l N. unfold nan in N. unfold xval_2. rewrite (nan_not_finite prec emax h N), N.
reflexivity.
Qed.

(* A zero second limb adds nothing. *)
Lemma upward2_xval_2_zero : forall h l : float, zero l -> xv2 h l = xv h.
Proof.
intros h l [s E]. subst l. unfold xval_2, xval.
destruct (is_finite prec emax h); [|reflexivity].
f_equal. rewrite upward2_val_zero. ring.
Qed.

(** * Upper pairs *)

Lemma upper_pair_normalized :
  forall h l : float, upper_pair h l -> Upward2RealDefs.upper_normalized emin prec (val h) (val l).
Proof.
intros h l [_ [_ [E _]]].
split; [apply upward2_val_format|split; [apply upward2_val_format|exact E]].
Qed.

Lemma upper_pair_ru : forall h l : float, upper_pair h l -> RU emin prec (val h + val l) = val h.
Proof. intros h l [_ [_ [E _]]]. exact E. Qed.

Lemma upper_pair_sign :
  forall h l : float, upper_pair h l ->
  (val h <= 0 <-> val h + val l <= 0) /\ (val h < 0 <-> val h + val l < 0) /\
  (val h = 0 -> val l = 0).
Proof.
intros h l H.
exact (Upward2RealOrder.upper_normalized_sign emin prec _ _ (upper_pair_normalized h l H)).
Qed.

Lemma upper_pair_bounds :
  forall h l : float, upper_pair h l -> pred radix2 fexp (val h) < val h + val l <= val h.
Proof.
intros h l H.
exact (Upward2RealOrder.upper_normalized_bounds emin prec _ _ (upper_pair_normalized h l H)).
Qed.

Lemma upper_pair_l_nonpos : forall h l : float, upper_pair h l -> val l <= 0.
Proof. intros h l H. generalize (upper_pair_bounds h l H). lra. Qed.

(* The value of an upper pair is in [-Omega, Omega]: below the head, and above the number of the
   format before it, which is -Omega or more unless the head is -Omega, whose second limb is
   zero. *)
Lemma upper_pair_range : forall h l : float, upper_pair h l -> - Om <= val h + val l <= Om.
Proof.
intros h l H. destruct (upper_pair_bounds h l H) as [B1 B2].
destruct (upward2_val_omega h) as [O1 O2].
split; [|lra].
destruct (Req_dec (val h) (- Om)) as [E|E].
- destruct H as [_ [_ [_ K]]]. rewrite K; [lra|].
  rewrite E, Rabs_Ropp. apply Rabs_pos_eq. generalize upward2_omega_pos. lra.
- assert (P : - Om <= pred radix2 fexp (val h)).
  { apply pred_ge_gt; auto with typeclass_instances.
    - apply generic_format_opp. exact upward2_format_omega.
    - apply upward2_val_format.
    - lra. }
  lra.
Qed.

(* |l| <= |h|: l is the error of rounding h + l upward, less than a unit in the last place of
   h, which is at most |h|. *)
Lemma upper_pair_tail : forall h l : float, upper_pair h l -> Rabs (val l) <= Rabs (val h).
Proof.
intros h l H. destruct (upper_pair_sign h l H) as [[S1 S2] [[S3 S4] Z]].
destruct (Req_dec (val h) 0) as [Z0|Z0].
- rewrite (Z Z0), Z0, Rabs_R0. lra.
- assert (Nb : val h + val l <> 0).
  { intros K. apply Z0. destruct (Rle_or_lt (val h) 0) as [L|L].
    - destruct L as [L|L]; [|exact L]. apply S3 in L. lra.
    - assert (K' : val h + val l <= 0) by lra. apply S2 in K'. lra. }
  assert (E : round radix2 fexp Zceil (val h + val l) = val h) by exact (upper_pair_ru h l H).
  generalize (error_lt_ulp_round radix2 fexp Zceil (val h + val l) Nb). rewrite E.
  replace (val h - (val h + val l)) with (- val l) by ring. rewrite Rabs_Ropp. intros K.
  generalize (ulp_le_abs radix2 fexp (val h) Z0 (upward2_val_format h)). lra.
Qed.

Lemma upper_pair_xval_2 : forall h l : float, upper_pair h l -> xv2 h l = XFin (val h + val l).
Proof. intros h l [F _]. unfold xval_2. unfold finite in F. now rewrite F. Qed.

Lemma upper_pair_xval : forall h l : float, upper_pair h l -> xv h = XFin (val h).
Proof. intros h l [F _]. exact (upward_xval_finite prec emax h F). Qed.

(* The head is the value rounded upward in the format with overflow. *)
Lemma upper_pair_xru :
  forall h l : float, upper_pair h l -> xru prec emax (XFin (val h + val l)) = XFin (val h).
Proof.
intros h l H. rewrite (xru_in prec emax) by exact (upper_pair_range h l H).
f_equal. exact (upper_pair_ru h l H).
Qed.

(* A finite head with a zero second limb. *)
Lemma upper_pair_zero : forall h l : float, finite h -> zero l -> upper_pair h l.
Proof.
intros h l F [s E]. subst l. split; [exact F|split; [reflexivity|split]].
- rewrite upward2_val_zero, Rplus_0_r. unfold ru_real.
  apply round_generic; auto with typeclass_instances. exact (upward2_val_format h).
- intros _. apply upward2_val_zero.
Qed.

(* The order of the values is the lexicographic order of the pairs, and a value has one pair. *)
Lemma upper_pair_order :
  forall h1 l1 h2 l2 : float, upper_pair h1 l1 -> upper_pair h2 l2 ->
  (val h1 + val l1 <= val h2 + val l2 <-> val h1 < val h2 \/ (val h1 = val h2 /\ val l1 <= val l2)).
Proof.
intros h1 l1 h2 l2 H1 H2.
exact (Upward2RealOrder.upper_normalized_order emin prec _ _ _ _
         (upper_pair_normalized _ _ H1) (upper_pair_normalized _ _ H2)).
Qed.

Lemma upper_pair_unique :
  forall h1 l1 h2 l2 : float, upper_pair h1 l1 -> upper_pair h2 l2 ->
  val h1 + val l1 = val h2 + val l2 -> val h1 = val h2 /\ val l1 = val l2.
Proof.
intros h1 l1 h2 l2 H1 H2.
exact (Upward2RealOrder.upper_normalized_unique emin prec _ _ _ _
         (upper_pair_normalized _ _ H1) (upper_pair_normalized _ _ H2)).
Qed.

(** * Bounds *)

Lemma upward_bound_inf : forall l : float, zero l -> upward_bound_2 pinf l.
Proof. intros l Z. right. split; [reflexivity|exact Z]. Qed.

Lemma upward_bound_cases :
  forall h l : float, upward_bound_2 h l ->
  (upper_pair h l /\ xv2 h l = XFin (val h + val l) /\ xv h = XFin (val h)) \/
  (h = pinf /\ zero l /\ xv2 h l = XInf false /\ xv h = XInf false).
Proof.
intros h l [H|[E Z]].
- left. split; [exact H|split; [exact (upper_pair_xval_2 h l H)|exact (upper_pair_xval h l H)]].
- right. subst h. split; [reflexivity|split; [exact Z|split; reflexivity]].
Qed.

Lemma upward_bound_not_nan : forall h l : float, upward_bound_2 h l -> ~ nan h.
Proof.
intros h l [[F _]|[E _]] N.
- exact (upward2_nan_not_finite h N F).
- subst h. discriminate N.
Qed.

(* The head of a bound is its value rounded upward. *)
Lemma upward_bound_head : forall h l : float, upward_bound_2 h l -> xv h = xru prec emax (xv2 h l).
Proof.
intros h l B. destruct (upward_bound_cases h l B) as [[H [E1 E2]]|[_ [_ [E1 E2]]]].
- rewrite E1, E2. symmetry. exact (upper_pair_xru h l H).
- rewrite E1, E2. reflexivity.
Qed.

Lemma upward_bound_head_le : forall h l : float, upward_bound_2 h l -> xle (xv2 h l) (xv h) = true.
Proof.
intros h l B. destruct (upward_bound_cases h l B) as [[H [E1 E2]]|[_ [_ [E1 E2]]]].
- rewrite E1, E2. apply upward2_xle_fin. generalize (upper_pair_l_nonpos h l H). lra.
- rewrite E1, E2. reflexivity.
Qed.

Lemma upward_bound_gt_ninf :
  forall h l : float, upward_bound_2 h l ->
  xlt (XInf true) (xv h) = true /\ xlt (XInf true) (xv2 h l) = true.
Proof.
intros h l B.
destruct (upward_bound_cases h l B) as [[_ [E1 E2]]|[_ [_ [E1 E2]]]]; rewrite E1, E2;
  split; reflexivity.
Qed.

(* The head compares with zero as the value does. *)
Lemma upward_bound_sign :
  forall h l : float, upward_bound_2 h l ->
  xlt (xv h) (XFin 0) = xlt (xv2 h l) (XFin 0) /\
  xle (XFin 0) (xv h) = xle (XFin 0) (xv2 h l).
Proof.
intros h l B.
destruct (upward_bound_cases h l B) as [[H [E1 E2]]|[_ [_ [E1 E2]]]]; rewrite E1, E2;
  [|split; reflexivity].
destruct (upper_pair_sign h l H) as [[S1 S2] [[S3 S4] _]].
cbn. split.
- destruct (Rlt_bool_spec (val h) 0) as [L|L];
    destruct (Rlt_bool_spec (val h + val l) 0) as [K|K]; trivial.
  + apply S3 in L. lra.
  + apply S4 in K. lra.
- destruct (Rle_bool_spec 0 (val h)) as [L|L];
    destruct (Rle_bool_spec 0 (val h + val l)) as [K|K]; trivial.
  + apply S4 in K. lra.
  + apply S3 in L. lra.
Qed.

(** * States *)

Lemma upward_empty_2_heads :
  forall uh ul nh nl : float, upward_empty_2 uh ul nh nl -> nan uh /\ nan nh.
Proof. intros uh ul nh nl [Nu [Nn _]]. now split. Qed.

Lemma upward_nonempty_2_heads :
  forall uh ul nh nl : float, upward_nonempty_2 uh ul nh nl -> ~ nan uh /\ ~ nan nh.
Proof.
intros uh ul nh nl [Bu [Bn _]].
split; [exact (upward_bound_not_nan _ _ Bu)|exact (upward_bound_not_nan _ _ Bn)].
Qed.

Lemma upward_empty_not_nonempty_2 :
  forall uh ul nh nl : float, upward_empty_2 uh ul nh nl -> ~ upward_nonempty_2 uh ul nh nl.
Proof. intros uh ul nh nl E N. exact (proj1 (upward_nonempty_2_heads _ _ _ _ N) (proj1 E)). Qed.

(* A canonical state is empty exactly when its upper head is a NaN. *)
Lemma upward_2_empty_iff :
  forall uh ul nh nl : float, upward_2 uh ul nh nl -> (upward_empty_2 uh ul nh nl <-> nan uh).
Proof.
intros uh ul nh nl [E|N]; split; intros K.
- exact (proj1 E).
- exact E.
- elim (upward_empty_not_nonempty_2 _ _ _ _ K N).
- elim (proj1 (upward_nonempty_2_heads _ _ _ _ N) K).
Qed.

Lemma upward_empty_2_no_member :
  forall (uh ul nh nl : float) (x : R), upward_empty_2 uh ul nh nl -> ~ in_upward_2 uh ul nh nl x.
Proof.
intros uh ul nh nl x [_ [Nn _]] [K _].
rewrite (upward2_xval_2_nan nh nl Nn) in K. discriminate K.
Qed.

Lemma in_upward_2_nonempty :
  forall (uh ul nh nl : float) (x : R),
  upward_2 uh ul nh nl -> in_upward_2 uh ul nh nl x -> upward_nonempty_2 uh ul nh nl.
Proof.
intros uh ul nh nl x [E|N] K; [elim (upward_empty_2_no_member _ _ _ _ x E K)|exact N].
Qed.

Lemma upward_nonempty_2_member :
  forall uh ul nh nl : float, upward_nonempty_2 uh ul nh nl -> exists x : R, in_upward_2 uh ul nh nl x.
Proof. intros uh ul nh nl [_ [_ N]]. exact (upward_xnonempty_xmember _ _ N). Qed.

(* A set with the members of a nonempty state has the bounds of the state. *)
Lemma upward_2_bounds_of :
  forall (A : R -> Prop) (uh ul nh nl : float), upward_nonempty_2 uh ul nh nl ->
  (forall z : R, A z <-> in_upward_2 uh ul nh nl z) ->
  forall lo hi : xreal, range_lower A lo -> range_upper A hi ->
  xopp (xv2 nh nl) = lo /\ xv2 uh ul = hi.
Proof. intros A uh ul nh nl [_ [_ N]] E. exact (upward2_xbounds_of A _ _ N E). Qed.

(* The heads of a nonempty state: the bounds rounded outward, and a nonempty state of one limb
   around the state. *)
Lemma upward_2_heads :
  forall uh ul nh nl : float, upward_nonempty_2 uh ul nh nl ->
  xopp (xv nh) = xrd prec emax (xopp (xv2 nh nl)) /\ xv uh = xru prec emax (xv2 uh ul) /\
  xle (xopp (xv nh)) (xopp (xv2 nh nl)) = true /\ xle (xv2 uh ul) (xv uh) = true /\
  xnonempty (xopp (xv nh)) (xv uh).
Proof.
intros uh ul nh nl [Bu [Bn N]].
assert (Hn : xopp (xv nh) = xrd prec emax (xopp (xv2 nh nl))).
{ rewrite (upward_bound_head nh nl Bn). unfold xru. apply xopp_involutive. }
assert (Ln : xle (xopp (xv nh)) (xopp (xv2 nh nl)) = true)
  by (rewrite upward_xle_opp; exact (upward_bound_head_le nh nl Bn)).
assert (Lu := upward_bound_head_le uh ul Bu).
split; [exact Hn|split; [exact (upward_bound_head uh ul Bu)|split; [exact Ln|split; [exact Lu|]]]].
destruct N as [N1 [N2 N3]].
split; [|split].
- exact (xle_trans _ _ _ Ln (xle_trans _ _ _ N1 Lu)).
- change (XInf false) with (xopp (XInf true)). rewrite upward_xlt_opp.
  exact (proj1 (upward_bound_gt_ninf nh nl Bn)).
- exact (proj1 (upward_bound_gt_ninf uh ul Bu)).
Qed.

(* The members of a state with finite heads are within Omega. *)
Lemma upward_2_bounded_range :
  forall uh ul nh nl : float, upward_nonempty_2 uh ul nh nl -> finite uh -> finite nh ->
  forall z : R, in_upward_2 uh ul nh nl z -> Rabs z <= Om.
Proof.
intros uh ul nh nl [Bu [Bn _]] Fu Fn z [K1 K2].
destruct (upward_bound_cases uh ul Bu) as [[Hu [Eu _]]|[Iu _]];
  [|subst uh; discriminate Fu].
destruct (upward_bound_cases nh nl Bn) as [[Hn [En _]]|[In _]];
  [|subst nh; discriminate Fn].
rewrite Eu in K2. rewrite En in K1. cbn [xopp] in K1.
apply upward2_xle_fin in K1. apply upward2_xle_fin in K2.
generalize (upper_pair_range uh ul Hu) (upper_pair_range nh nl Hn). intros R1 R2.
apply Rabs_le. lra.
Qed.

End Upward2Facts.
