(* Stage S1: the IEEE-model theorem of interval_cancel_minus_1, the cancellative
   subtraction of IEEE 1788 (cancelMinus) of two intervals with one-limb bounds: the inner
   (Hukuhara) difference of S. M. Markov, "On directed interval arithmetic and its
   applications", J. UCS 1(7), 1995.

   Notation as in IeeeInterval1.v. X = [xl, xu] and Y = [yl, yu] are canonical operands, Z the
   result, and S the set of the real numbers t such that t + b is in X for every b in Y.

   What is proved (interval_cancel_minus_1_correct, the generated statement, from precision 2):
   Z is canonical; Z is empty when X is empty and Y is empty or bounded; Z is the whole line
   when X is nonempty and Y empty, when an operand is nonempty and unbounded, and when both are
   bounded and S is empty; and when both are bounded and S is not empty, S lies in Z and the
   bounds of Z are the rounding down of the lower bound of S and the rounding up of its upper
   bound, in the format with overflow (tight = rounded).

   The proof.
   - S for bounded operands (cancel_inner_set). For nonempty bounded X and Y, t is in S exactly
     when xl <= t + yl and t + yu <= xu (the two ends of Y are its extreme members), so S is the
     interval [xl - yl, xu - yu]: nonempty exactly when wid(Y) = yu - yl <= xu - xl = wid(X),
     with these two numbers as its bounds.
   - The kernel decides wid(Y) <= wid(X) exactly (cancel_ok_iff). Each two_sum_ord of two
     finite numbers is either an exact pair whose rounded sum is in range, or the pair of
     opposite infinities of the side of the sum when its rounding overflows (tso_pair of
     IeeeBallPredicates.v). The widths are nonnegative, so a width that overflows is
     +infinity. Both widths exact: le_2_2 compares the exact widths. Only wid(Y) overflowing:
     wid(X) < wid(Y), since rounding is monotone (overflow_order), and the kernel answers no.
     Only wid(X) overflowing: wid(Y) < wid(X), and the kernel answers yes. Both overflowing:
     then xl < 0 < xu and yl < 0 < yu, because the difference of two finite numbers of the same
     sign is at most Omega in magnitude; so xl - yl and xu - yu, differences of numbers of the
     same sign, are at most Omega in magnitude, their pairs are exact, and le_2_2 compares
     xl - yl with xu - yu, which is the same condition.
   - The bounds when S is not empty are sub_down_1(xl, yl) and sub_up_1(xu, yu), the rounding
     down of xl - yl and the rounding up of xu - yu (sub_down_1_ieee, sub_up_1_ieee of
     IeeeDirected.v); the bounds of S are unique (range_lower_unique, range_upper_unique).
   - Otherwise the kernel returns the empty set exactly when xl = +infinity (X empty: a
     nonempty X has xl < +infinity) and -infinity < yl and yu < +infinity (Y empty, or
     nonempty with finite bounds), and the whole line in every other case
     (cancel_em_nonempty, cancel_em_empty, cancel_em_unbounded). *)
From Stdlib Require Import Reals ZArith Bool Lia Lra Psatz.
From Flocq Require Import Core Binary.
From Kairn.Gen Require Import Model Statements IeeeStatements.
From Kairn Require Import Format Normalized IeeeBridge IeeeVocabulary IeeeOps IeeeExt.
From Kairn Require Import Rectangle IeeeDirected IeeeIntervalVocabulary IeeeInterval1.
From Kairn Require Import IeeeBallPredicates.
From Kairn Require IeeeOperations.
From Kairn.Gen Require IeeeModel.
Open Scope R_scope.

(** * Real numbers *)

(* Two comparisons that hold together give the same answer. *)
Lemma cancel_Rle_bool_iff :
  forall a b c d : R, (a <= b <-> c <= d) -> Rle_bool a b = Rle_bool c d.
Proof.
intros a b c d H.
destruct (Rle_bool_spec a b) as [H1|H1]; destruct (Rle_bool_spec c d) as [H2|H2]; trivial.
- exfalso. generalize (proj1 H H1). lra.
- exfalso. generalize (proj2 H H2). lra.
Qed.

(* The members of an interval with two real bounds. *)
Lemma cancel_xmember_fin :
  forall a b x : R, xmember (XFin a) (XFin b) x <-> a <= x <= b.
Proof.
intros a b x. unfold xmember. cbn [xle]. split.
- intros [H K]. split; now apply Rle_bool_inv.
- intros [H K]. split; now apply Rle_bool_true.
Qed.

(* t + y is in [a, b] for every y of [c, d] (c <= d) exactly when a - c <= t <= b - d: the
   two ends of [c, d] are the extreme cases. *)
Lemma cancel_inner_real :
  forall a b c d t : R, c <= d ->
  ((forall y : R, c <= y <= d -> a <= t + y <= b) <-> a - c <= t <= b - d).
Proof.
intros a b c d t Hcd. split.
- intros H. destruct (H c (conj (Rle_refl c) Hcd)) as [H1 _].
  destruct (H d (conj Hcd (Rle_refl d))) as [_ H2]. lra.
- intros [H1 H2] y [Y1 Y2]. lra.
Qed.

Section IeeeIntervalS1Cancel.
Variable prec emax : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.
Context {prec_lt_emax_ : BinarySingleNaN.Prec_lt_emax prec emax}.

Notation float := (binary_float prec emax).
Notation nan_of := {x : float | is_nan prec emax x = true}.
Variable nan_plus : float -> float -> nan_of.
Variable nan_minus : float -> float -> nan_of.
Variable nan_opp : float -> nan_of.
Variable nan_abs : float -> nan_of.

Notation fin x := (is_finite prec emax x = true).
Notation b2r := (B2R prec emax).
Notation neg := (IeeeOperations.neg prec emax nan_opp).
Notation fabs := (IeeeOperations.abs prec emax nan_abs).
Notation flt := (IeeeOperations.lt prec emax).
Notation feq := (IeeeOperations.eq prec emax).
Notation pinf := (IeeeOperations.pinf prec emax).
Notation xv := (@xval prec emax).
Notation xv2 := (@xval_2 prec emax).
Notation Om := (Omega prec emax).
Notation two_sum_ord := (IeeeModel.two_sum_ord prec emax nan_plus nan_minus nan_abs).
Notation le_2_2 := (IeeeModel.le_2_2 prec emax).
Notation sub_down_1 := (IeeeModel.sub_down_1 prec emax nan_plus nan_minus nan_opp nan_abs).
Notation sub_up_1 := (IeeeModel.sub_up_1 prec emax nan_plus nan_minus nan_opp nan_abs).
Notation interval_cancel_minus_1 :=
  (IeeeModel.interval_cancel_minus_1 prec emax nan_plus nan_minus nan_opp nan_abs).

(** * The listing, by its three tests *)

(* The test ok of the listing, on the four pairs c = xu - xl, d = yu - yl, a = xl - yl and
   b = xu - yu: ok = (fc and fd and d <= c) or (not fc and (fd or a <= b)), where fc and fd say
   that the leading limbs of c and d are below +infinity. *)
Definition cancel_ok_of (c0 c1 d0 d1 a0 a1 b0 b1 : float) : bool :=
  orb (andb (flt c0 pinf) (andb (flt d0 pinf) (le_2_2 d0 d1 c0 c1)))
      (andb (negb (flt c0 pinf)) (orb (flt d0 pinf) (le_2_2 a0 a1 b0 b1))).

Definition cancel_ok (xl xu yl yu : float) : bool :=
  cancel_ok_of (fst (two_sum_ord xu (neg xl))) (snd (two_sum_ord xu (neg xl)))
               (fst (two_sum_ord yu (neg yl))) (snd (two_sum_ord yu (neg yl)))
               (fst (two_sum_ord xl (neg yl))) (snd (two_sum_ord xl (neg yl)))
               (fst (two_sum_ord xu (neg yu))) (snd (two_sum_ord xu (neg yu))).

(* The test bb: the four bounds are finite. *)
Definition cancel_fin (xl xu yl yu : float) : bool :=
  andb (andb (flt (fabs xl) pinf) (flt (fabs xu) pinf))
       (andb (flt (fabs yl) pinf) (flt (fabs yu) pinf)).

(* The test em: xl = +infinity, -infinity < yl and yu < +infinity. *)
Definition cancel_em (xl yl yu : float) : bool :=
  andb (feq xl pinf) (andb (flt (neg pinf) yl) (flt yu pinf)).

Lemma cancel_eq :
  forall xl xu yl yu : float,
  interval_cancel_minus_1 xl xu yl yu =
  (if andb (cancel_fin xl xu yl yu) (cancel_ok xl xu yl yu) then sub_down_1 xl yl
   else if cancel_em xl yl yu then pinf else neg pinf,
   if andb (cancel_fin xl xu yl yu) (cancel_ok xl xu yl yu) then sub_up_1 xu yu
   else if cancel_em xl yl yu then neg pinf else pinf).
Proof.
intros xl xu yl yu.
unfold IeeeModel.interval_cancel_minus_1, cancel_ok, cancel_fin, cancel_em, cancel_ok_of.
cbv zeta.
destruct (two_sum_ord xu (neg xl)) as [c0 c1].
destruct (two_sum_ord yu (neg yl)) as [d0 d1].
destruct (two_sum_ord xl (neg yl)) as [a0 a1].
destruct (two_sum_ord xu (neg yu)) as [b0 b1].
reflexivity.
Qed.

Lemma cancel_fin_true :
  forall xl xu yl yu : float,
  cancel_fin xl xu yl yu = true <-> fin xl /\ fin xu /\ fin yl /\ fin yu.
Proof.
intros xl xu yl yu. unfold cancel_fin. rewrite !(lt_abs_pinf prec emax nan_abs).
rewrite !andb_true_iff. tauto.
Qed.

(** * The test of the empty result *)

(* A nonempty X has xl < +infinity: em is false. *)
Lemma cancel_em_nonempty :
  forall xl xu yl yu : float, interval_nonempty_1 xl xu -> cancel_em xl yl yu = false.
Proof.
intros xl xu yl yu [_ [K _]]. unfold cancel_em.
rewrite (eq_xval prec emax xl pinf). change (xv pinf) with (XInf false).
revert K. destruct (xv xl) as [|[|]|r]; cbn [xlt xeq andb negb Bool.eqb]; intros K;
  try discriminate K; reflexivity.
Qed.

(* X empty, and Y empty or bounded: em is true. *)
Lemma cancel_em_empty :
  forall xl xu yl yu : float, interval_empty_1 xl xu ->
  (interval_empty_1 yl yu \/ interval_bounded_1 yl yu) -> cancel_em xl yl yu = true.
Proof.
intros xl xu yl yu [E _] HY. subst xl. unfold cancel_em.
destruct HY as [[E1 E2]|[Fl Fu]].
- subst yl yu. reflexivity.
- rewrite (lt_xval prec emax (neg pinf) yl), (lt_xval prec emax yu pinf).
  rewrite (xval_fin prec emax yl Fl), (xval_fin prec emax yu Fu). reflexivity.
Qed.

(* A nonempty Y that is not bounded has yl = -infinity or yu = +infinity: em is false. *)
Lemma cancel_em_unbounded :
  forall xl yl yu : float, interval_nonempty_1 yl yu -> ~ interval_bounded_1 yl yu ->
  cancel_em xl yl yu = false.
Proof.
intros xl yl yu [_ [K1 K2]] NB. unfold cancel_em.
rewrite (lt_xval prec emax (neg pinf) yl), (lt_xval prec emax yu pinf).
change (xv (neg pinf)) with (XInf true). change (xv pinf) with (XInf false).
destruct (feq xl pinf); [|reflexivity].
destruct (xval_cases prec emax yl) as [[Fl El]|[[sl El]|El]];
destruct (xval_cases prec emax yu) as [[Fu Eu]|[[su Eu]|Eu]];
  rewrite El in K1 |- *; rewrite Eu in K2 |- *;
  try (exfalso; exact (NB (conj Fl Fu)));
  repeat match goal with s : bool |- _ => destruct s end;
  cbn [xlt andb negb] in K1, K2 |- *; try discriminate K1; try discriminate K2; reflexivity.
Qed.

(** * Bounded operands *)

Lemma cancel_bounded_le :
  forall l h : float, interval_1 l h -> fin l -> fin h -> b2r l <= b2r h.
Proof.
intros l h C Fl Fh.
destruct (bounded_nonempty prec emax l h C (conj Fl Fh)) as [H _].
rewrite (xval_fin prec emax l Fl), (xval_fin prec emax h Fh) in H.
cbn [xle] in H. now apply Rle_bool_inv.
Qed.

(* S, for bounded operands: the interval [xl - yl, xu - yu]. *)
Lemma cancel_inner_set :
  forall xl xu yl yu : float, fin xl -> fin xu -> fin yl -> fin yu -> b2r yl <= b2r yu ->
  forall t : R,
  (forall b : R, in_interval_1 yl yu b -> in_interval_1 xl xu (t + b)) <->
  xmember (XFin (b2r xl - b2r yl)) (XFin (b2r xu - b2r yu)) t.
Proof.
intros xl xu yl yu Fxl Fxu Fyl Fyu Hy t. unfold in_interval_1.
rewrite (xval_fin prec emax xl Fxl), (xval_fin prec emax xu Fxu),
        (xval_fin prec emax yl Fyl), (xval_fin prec emax yu Fyu).
split.
- intros H. apply (proj2 (cancel_xmember_fin _ _ _)).
  apply (proj1 (cancel_inner_real (b2r xl) (b2r xu) (b2r yl) (b2r yu) t Hy)).
  intros y Y. apply (proj1 (cancel_xmember_fin _ _ _)). apply H.
  exact (proj2 (cancel_xmember_fin _ _ _) Y).
- intros Ht y Y. apply (proj2 (cancel_xmember_fin _ _ _)).
  apply (proj1 (cancel_xmember_fin _ _ _)) in Ht.
  apply (proj1 (cancel_xmember_fin _ _ _)) in Y.
  exact (proj2 (cancel_inner_real (b2r xl) (b2r xu) (b2r yl) (b2r yu) t Hy) Ht y Y).
Qed.

(* The test ok decides wid(Y) <= wid(X) exactly, for finite bounds xl <= xu and yl <= yu. *)
Lemma cancel_ok_iff :
  (2 <= prec)%Z ->
  forall xl xu yl yu : float, fin xl -> fin xu -> fin yl -> fin yu ->
  b2r xl <= b2r xu -> b2r yl <= b2r yu ->
  cancel_ok xl xu yl yu = Rle_bool (b2r yu - b2r yl) (b2r xu - b2r xl).
Proof.
intros Hp xl xu yl yu Fxl Fxu Fyl Fyu Lx Ly.
assert (Hp1 : (1 <= prec)%Z) by lia.
assert (Nf : forall y : float, fin y -> fin (neg y)).
{ intros y F. rewrite (IeeeExt.neg_finite prec emax nan_opp). exact F. }
assert (Nv : forall y : float, b2r (neg y) = - b2r y).
{ intros y. exact (IeeeExt.neg_value prec emax nan_opp y). }
generalize (tso_pair_of prec emax nan_plus nan_minus nan_abs Hp xu (neg xl) Fxu (Nf xl Fxl))
           (tso_pair_of prec emax nan_plus nan_minus nan_abs Hp yu (neg yl) Fyu (Nf yl Fyl))
           (tso_pair_of prec emax nan_plus nan_minus nan_abs Hp xl (neg yl) Fxl (Nf yl Fyl))
           (tso_pair_of prec emax nan_plus nan_minus nan_abs Hp xu (neg yu) Fxu (Nf yu Fyu)).
rewrite !Nv.
unfold cancel_ok, cancel_ok_of.
destruct (two_sum_ord xu (neg xl)) as [c0 c1].
destruct (two_sum_ord yu (neg yl)) as [d0 d1].
destruct (two_sum_ord xl (neg yl)) as [a0 a1].
destruct (two_sum_ord xu (neg yu)) as [b0 b1].
cbn [fst snd]. intros C D A B.
assert (Pf : flt (B754_infinity prec emax false) pinf = false) by reflexivity.
assert (Wx : 0 <= b2r xu + - b2r xl) by lra.
assert (Wy : 0 <= b2r yu + - b2r yl) by lra.
destruct C as [[Fc [Cc [Ec Ic]]]|[sc [Ec0 [Ec1 [Nc Sc]]]]];
destruct D as [[Fd [Cd [Ed Id]]]|[sd [Ed0 [Ed1 [Nd Sd]]]]].
- (* both widths are exact pairs: le_2_2 compares them *)
  rewrite (lt_pinf_finite prec emax c0 Fc), (lt_pinf_finite prec emax d0 Fd).
  cbn [andb orb negb]. rewrite orb_false_r.
  rewrite (le_2_2_ext prec emax Hp1 d0 d1 c0 c1 Cd Cc), Ed, Ec. reflexivity.
- (* only wid(Y) overflows: wid(X) < wid(Y) *)
  destruct sd; cbv iota in Sd; [exfalso; lra|]. subst d0 d1.
  rewrite (lt_pinf_finite prec emax c0 Fc), Pf. cbn [andb orb negb].
  symmetry. apply Rle_bool_false.
  destruct (overflow_order prec emax _ _ Ic Nd) as [P _]. specialize (P Sd). lra.
- (* only wid(X) overflows: wid(Y) < wid(X) *)
  destruct sc; cbv iota in Sc; [exfalso; lra|]. subst c0 c1.
  rewrite Pf, (lt_pinf_finite prec emax d0 Fd). cbn [andb orb negb].
  symmetry. apply Rle_bool_true.
  destruct (overflow_order prec emax _ _ Id Nc) as [P _]. specialize (P Sc). lra.
- (* both widths overflow: X and Y straddle zero, and xl - yl, xu - yu are exact pairs *)
  destruct sc; cbv iota in Sc; [exfalso; lra|].
  destruct sd; cbv iota in Sd; [exfalso; lra|].
  subst c0 c1 d0 d1. rewrite Pf. cbn [andb orb negb].
  assert (Bx := overflow_big prec emax _ Nc). assert (By := overflow_big prec emax _ Nd).
  rewrite Rabs_pos_eq in Bx by exact Wx. rewrite Rabs_pos_eq in By by exact Wy.
  generalize (b2r_Omega prec emax xl) (b2r_Omega prec emax xu)
             (b2r_Omega prec emax yl) (b2r_Omega prec emax yu).
  intros Rxl Rxu Ryl Ryu.
  assert (Ha : Rabs (b2r xl + - b2r yl) <= Om) by (apply Rabs_le; lra).
  assert (Hb : Rabs (b2r xu + - b2r yu) <= Om) by (apply Rabs_le; lra).
  destruct (tso_pair_small prec emax _ _ _ A Ha) as [Fa [Ca [Ea Ia]]].
  destruct (tso_pair_small prec emax _ _ _ B Hb) as [Fb [Cb [Eb Ib]]].
  rewrite (le_2_2_ext prec emax Hp1 a0 a1 b0 b1 Ca Cb), Ea, Eb. cbn [xle].
  apply cancel_Rle_bool_iff. split; intros; lra.
Qed.

(** * interval_cancel_minus_1 *)

Theorem interval_cancel_minus_1_all :
  (2 <= prec)%Z ->
  forall xl xu yl yu : float,
  interval_1 xl xu -> interval_1 yl yu ->
  let '(zl, zu) := interval_cancel_minus_1 xl xu yl yu in
  interval_1 zl zu /\
  (interval_empty_1 xl xu -> (interval_empty_1 yl yu \/ interval_bounded_1 yl yu) ->
   interval_empty_1 zl zu) /\
  (interval_nonempty_1 xl xu -> interval_empty_1 yl yu ->
   xval zl = XInf true /\ xval zu = XInf false) /\
  ((interval_nonempty_1 xl xu /\ ~ interval_bounded_1 xl xu) \/
   (interval_nonempty_1 yl yu /\ ~ interval_bounded_1 yl yu) ->
   xval zl = XInf true /\ xval zu = XInf false) /\
  (interval_bounded_1 xl xu -> interval_bounded_1 yl yu ->
   ~ (exists t : R, forall b : R, in_interval_1 yl yu b -> in_interval_1 xl xu (t + b)) ->
   xval zl = XInf true /\ xval zu = XInf false) /\
  (interval_bounded_1 xl xu -> interval_bounded_1 yl yu ->
   (exists t : R, forall b : R, in_interval_1 yl yu b -> in_interval_1 xl xu (t + b)) ->
   (forall t : R, (forall b : R, in_interval_1 yl yu b -> in_interval_1 xl xu (t + b)) ->
    in_interval_1 zl zu t) /\
   forall lo hi : xreal,
   range_lower (fun t : R => forall b : R, in_interval_1 yl yu b -> in_interval_1 xl xu (t + b)) lo ->
   range_upper (fun t : R => forall b : R, in_interval_1 yl yu b -> in_interval_1 xl xu (t + b)) hi ->
   xval zl = xrd prec emax lo /\ xval zu = xru prec emax hi).
Proof.
intros Hp xl xu yl yu CX CY. rewrite cancel_eq. cbv beta iota.
destruct (andb (cancel_fin xl xu yl yu) (cancel_ok xl xu yl yu)) eqn:DF; cbv iota.
- (* S is not empty: the directed differences *)
  apply andb_true_iff in DF. destruct DF as [FIN OK].
  apply cancel_fin_true in FIN. destruct FIN as [Fxl [Fxu [Fyl Fyu]]].
  assert (Lx := cancel_bounded_le xl xu CX Fxl Fxu).
  assert (Ly := cancel_bounded_le yl yu CY Fyl Fyu).
  rewrite (cancel_ok_iff Hp xl xu yl yu Fxl Fxu Fyl Fyu Lx Ly) in OK.
  apply Rle_bool_inv in OK.
  assert (Hne : xnonempty (XFin (b2r xl - b2r yl)) (XFin (b2r xu - b2r yu))).
  { unfold xnonempty. cbn [xle xlt negb andb].
    split; [apply Rle_bool_true; lra|split; reflexivity]. }
  assert (Iset := cancel_inner_set xl xu yl yu Fxl Fxu Fyl Fyu Ly).
  assert (El : xv (sub_down_1 xl yl) = xrd prec emax (XFin (b2r xl - b2r yl))).
  { rewrite (sub_down_1_ieee prec emax nan_plus nan_minus nan_opp nan_abs Hp xl yl).
    rewrite (xval_fin prec emax xl Fxl), (xval_fin prec emax yl Fyl). reflexivity. }
  assert (Eh : xv (sub_up_1 xu yu) = xru prec emax (XFin (b2r xu - b2r yu))).
  { rewrite (sub_up_1_ieee prec emax nan_plus nan_minus nan_opp nan_abs Hp xu yu).
    rewrite (xval_fin prec emax xu Fxu), (xval_fin prec emax yu Fyu). reflexivity. }
  assert (Mem : forall t : R, xmember (XFin (b2r xl - b2r yl)) (XFin (b2r xu - b2r yu)) t ->
                in_interval_1 (sub_down_1 xl yl) (sub_up_1 xu yu) t).
  { intros t [H1 H2]. unfold in_interval_1, xmember. rewrite El, Eh. split.
    - apply (xrd_below prec emax). exact H1.
    - apply (xru_above prec emax). exact H2. }
  assert (M0 := xmember_lower _ _ Hne).
  split.
  { right. exact (member_interval prec emax _ _ _ (Mem _ M0)). }
  split.
  { intros [E _]. rewrite E in Fxl. discriminate Fxl. }
  split.
  { intros _ [E _]. rewrite E in Fyl. discriminate Fyl. }
  split.
  { intros [[_ K]|[_ K]]; elim K; [exact (conj Fxl Fxu)|exact (conj Fyl Fyu)]. }
  split.
  { intros _ _ K. elim K. exists (b2r xl - b2r yl). exact (proj2 (Iset _) M0). }
  intros _ _ _. split.
  { intros t Ht. apply Mem. exact (proj1 (Iset t) Ht). }
  intros lo hi Hlo Hhi.
  assert (Ex : exists z : R, forall b : R, in_interval_1 yl yu b -> in_interval_1 xl xu (z + b)).
  { exists (b2r xl - b2r yl). exact (proj2 (Iset _) M0). }
  assert (L : range_lower (fun t : R => forall b : R, in_interval_1 yl yu b ->
                                        in_interval_1 xl xu (t + b))
                (XFin (b2r xl - b2r yl))).
  { apply (range_lower_ext (xmember (XFin (b2r xl - b2r yl)) (XFin (b2r xu - b2r yu)))).
    - intros z. exact (iff_sym (Iset z)).
    - exact (range_member_lower _ _ Hne). }
  assert (U : range_upper (fun t : R => forall b : R, in_interval_1 yl yu b ->
                                        in_interval_1 xl xu (t + b))
                (XFin (b2r xu - b2r yu))).
  { apply (range_upper_ext (xmember (XFin (b2r xl - b2r yl)) (XFin (b2r xu - b2r yu)))).
    - intros z. exact (iff_sym (Iset z)).
    - exact (range_member_upper _ _ Hne). }
  rewrite <- (range_lower_unique _ _ _ Ex L Hlo), <- (range_upper_unique _ _ _ Ex U Hhi).
  exact (conj El Eh).
- destruct (cancel_em xl yl yu) eqn:EM; cbv iota.
  + (* X empty, and Y empty or bounded: the empty set *)
    assert (NX : ~ interval_nonempty_1 xl xu).
    { intros N. rewrite (cancel_em_nonempty xl xu yl yu N) in EM. discriminate EM. }
    assert (NY : ~ (interval_nonempty_1 yl yu /\ ~ interval_bounded_1 yl yu)).
    { intros [N B]. rewrite (cancel_em_unbounded xl yl yu N B) in EM. discriminate EM. }
    split; [left; split; reflexivity|].
    split; [intros _ _; split; reflexivity|].
    split; [intros N _; elim (NX N)|].
    split; [intros [[N _]|K]; [elim (NX N)|elim (NY K)]|].
    split; intros BX; elim NX; exact (bounded_nonempty prec emax xl xu CX BX).
  + (* every other case: the whole line *)
    assert (W : xval (neg pinf) = XInf true /\ xval pinf = XInf false) by (split; reflexivity).
    split.
    { right. unfold interval_nonempty_1, xnonempty. split; [reflexivity|split; reflexivity]. }
    split.
    { intros E HY. rewrite (cancel_em_empty xl xu yl yu E HY) in EM. discriminate EM. }
    split; [intros _ _; exact W|].
    split; [intros _; exact W|].
    split; [intros _ _ _; exact W|].
    intros BX BY [t Ht]. exfalso.
    destruct BX as [Fxl Fxu]. destruct BY as [Fyl Fyu].
    assert (Lx := cancel_bounded_le xl xu CX Fxl Fxu).
    assert (Ly := cancel_bounded_le yl yu CY Fyl Fyu).
    apply (proj1 (cancel_inner_set xl xu yl yu Fxl Fxu Fyl Fyu Ly t)) in Ht.
    apply (proj1 (cancel_xmember_fin _ _ _)) in Ht.
    assert (OK : cancel_ok xl xu yl yu = true).
    { rewrite (cancel_ok_iff Hp xl xu yl yu Fxl Fxu Fyl Fyu Lx Ly).
      apply Rle_bool_true. lra. }
    assert (FIN : cancel_fin xl xu yl yu = true).
    { apply cancel_fin_true. exact (conj Fxl (conj Fxu (conj Fyl Fyu))). }
    rewrite FIN, OK in DF. cbn [andb] in DF. discriminate DF.
Qed.

End IeeeIntervalS1Cancel.

(** * The generated statement *)

Theorem interval_cancel_minus_1_correct : interval_cancel_minus_1_spec.
Proof.
intros prec emax Hp0 He nan_plus nan_minus nan_opp nan_abs Hp xl xu yl yu CX CY.
exact (interval_cancel_minus_1_all prec emax nan_plus nan_minus nan_opp nan_abs Hp
         xl xu yl yu CX CY).
Qed.
