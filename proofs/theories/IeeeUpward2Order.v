(* The exact operations of stage S1 on the round-up interval of two limbs, in the IEEE model, on all
   values (docs/developer/design/upward-multi.md, "The exact operations of stage S1"): the six
   kernels upward_abs_2, upward_min_2, upward_max_2, upward_rel_less_2, upward_rel_strict_less_2 and
   upward_common_2. The theorems K_correct establish the generated statements K_spec of
   proofs/gen/Upward2Statements.v about the generated models of proofs/gen/Upward2Model.v. Every
   kernel is exact, for canonical operands, every precision, every emax and every choice of the NaN
   that the negation and the NaN constant return; none of them reads min_nl, max_nl, le0, lt0 or
   same, so no property of those is assumed.

   Notation: a state is two bounds, U = (uh, ul) of value b and N = (nh, nl) of value -a, for the
   interval [a, b] (IeeeUpwardVocabulary2.v); xval_2 h l is the value of a bound as an extended
   real number. For the operands x = [a, b] and y = [c, d].

   The one fact everything rests on (lex_2): for two bounds (upward_bound_2: an upper pair, or
   +inf followed by a zero), the lexicographic comparison of their limbs by IEEE comparisons,
     lt h1 h2 || (eq h1 h2 && lt l1 l2)    (and with le for the second limbs)
   is the comparison of their values. For two upper pairs it is the real model's
   upper_normalized_order (Upward2RealOrder.v, through IeeeUpward2Facts.upper_pair_order): the
   order of the values is the lexicographic order of (h, l); a bound +inf is above every upper pair
   (its head is above every finite head) and equal to itself (its second limbs are zeros). The
   lower bounds are compared through their negations (lex_2_neg): an IEEE comparison of two
   negations is the reversed comparison (xval_neg, upward_xlt_opp), so the lexicographic comparison
   of (-nh, -nl) is that of the values a = -(nh + nl). A comparison with a NaN head is false
   (lex_nan), which is what the empty set gives.

   Then each kernel is the one-limb lemma of the same operation on extended real numbers
   (IeeeUpwardExtremes.v and IeeeUpwardOrder.v, stage S1's one-limb proofs), with the bounds of two
   limbs in place of the lanes:
   - abs: lane 0 selects the greater of U and N and lane 1 the lesser, raised to (0, 0) when its
     head is above 0 (a head compares with 0 as its value does, upward_bound_sign's argument:
     ord2_head_pos), so the result is [mig, mag] = [-min(U, N, 0), max(U, N)] (xabs_set);
   - min, max: each side's bound is selected whole, one mask for both its limbs, so the result's
     bounds are bounds of the operands, (min(b, d), -min(a, c)) and (max(b, d), -max(a, c))
     (xmin_set, xmax_set); an operand empty: the NaN constant and +0 after unord;
   - less: a <= c and b <= d (xless_lower_iff, xless_upper_iff); strictLess: (a < c or a = -inf)
     and (b < d or d = +inf) (xstrict_lower_iff, xstrict_upper_iff), a head is +inf exactly when
     its bound is (ord2_head_inf); both true for two empty sets and false for one;
   - common: both heads below +inf (xcommon_iff).
   The five conclusions of an exact kernel (canonical, empty exactly when an operand is, the
   members, the bounds, bounded exactly when the range is within Omega) follow from the bounds of a
   nonempty result as those of the two-limb neg (ord2_exact_core: upward_2_bounds_of and
   upward_2_bounded_range of IeeeUpward2Facts.v). *)
From Stdlib Require Import Reals ZArith Bool Lia Lra.
From Flocq Require Import Core Binary.
From Kairn Require Import IeeeBridge IeeeVocabulary IeeeOps IeeeExt IeeeDirected.
From Kairn Require Import Rectangle IeeeIntervalVocabulary IeeeInterval1 IeeeIntervalPredicates.
From Kairn Require Import IeeeUpwardVocabulary IeeeUpwardVocabulary2 IeeeUpwardOps IeeeUpwardExact.
From Kairn Require Import IeeeUpwardProduct IeeeUpwardExtremes IeeeUpwardOrder IeeeUpward2Facts.
From Kairn Require IeeeOperations IeeeUpwardOperations.
From Kairn.Gen Require Import Upward2Statements.
From Kairn.Gen Require Upward2Model.
Open Scope R_scope.

(** * The lexicographic order of two upper pairs, on real numbers *)

(* With the order of the values of two upper pairs in both directions (upper_normalized_order),
   the lexicographic comparison of the limbs is the comparison of the values. *)
Lemma ord2_lex_real :
  forall h1 l1 h2 l2 : R,
  (h2 + l2 <= h1 + l1 -> h2 < h1 \/ (h2 = h1 /\ l2 <= l1)) ->
  (h1 + l1 <= h2 + l2 -> h1 < h2 \/ (h1 = h2 /\ l1 <= l2)) ->
  orb (Rlt_bool h1 h2) (andb (Req_bool h1 h2) (Rlt_bool l1 l2)) = Rlt_bool (h1 + l1) (h2 + l2) /\
  orb (Rlt_bool h1 h2) (andb (Req_bool h1 h2) (Rle_bool l1 l2)) = Rle_bool (h1 + l1) (h2 + l2).
Proof.
intros h1 l1 h2 l2 O21 O12.
destruct (Rtotal_order h1 h2) as [H|[H|H]].
- assert (V : h1 + l1 < h2 + l2).
  { destruct (Rlt_or_le (h1 + l1) (h2 + l2)) as [V|V]; [exact V|].
    destruct (O21 V) as [K|[K _]]; lra. }
  rewrite (Rlt_bool_true _ _ H), (Rlt_bool_true _ _ V), (Rle_bool_true _ _ (Rlt_le _ _ V)).
  split; reflexivity.
- subst h2. rewrite (Rlt_bool_false h1 h1 (Rle_refl _)), (Req_bool_true h1 h1 eq_refl).
  cbn [orb andb]. split.
  + destruct (Rlt_bool_spec l1 l2); destruct (Rlt_bool_spec (h1 + l1) (h1 + l2));
      (reflexivity || (exfalso; lra)).
  + destruct (Rle_bool_spec l1 l2); destruct (Rle_bool_spec (h1 + l1) (h1 + l2));
      (reflexivity || (exfalso; lra)).
- assert (V : h2 + l2 < h1 + l1).
  { destruct (Rlt_or_le (h2 + l2) (h1 + l1)) as [V|V]; [exact V|].
    destruct (O12 V) as [K|[K _]]; lra. }
  rewrite (Rlt_bool_false h1 h2 (Rlt_le _ _ H)), (Req_bool_false h1 h2 (Rgt_not_eq h1 h2 H)).
  rewrite (Rlt_bool_false _ _ (Rlt_le _ _ V)), (Rle_bool_false _ _ V). split; reflexivity.
Qed.

Lemma ord2_xeq_comm : forall a b : xreal, xeq a b = xeq b a.
Proof.
intros [|[|]|x] [|[|]|y]; cbn; trivial.
destruct (Req_bool_spec x y) as [H|H]; destruct (Req_bool_spec y x) as [K|K]; trivial.
- elim K. now symmetry.
- elim H. now symmetry.
Qed.

Lemma ord2_xlt_pinf_l : forall v : xreal, xlt (XInf false) v = false.
Proof. intros [|[|]|r]; reflexivity. Qed.

Section Order2.
Variable prec emax : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.
Context {prec_lt_emax_ : BinarySingleNaN.Prec_lt_emax prec emax}.

Notation float := (binary_float prec emax).
Notation xv := (@xval prec emax).
Notation xv2 := (@xval_2 prec emax).
Notation flt := (IeeeOperations.lt prec emax).
Notation fle := (IeeeOperations.le prec emax).
Notation feq := (IeeeOperations.eq prec emax).
Notation pinf := (IeeeOperations.pinf prec emax).
Notation pzero := (IeeeOperations.pzero prec emax).
Notation unord := (IeeeUpwardOperations.unord prec emax).
Notation Om := (omega prec emax).

(** * Bounds *)

(* The head, the second limb and the value of a bound: an upper pair, all finite; or +inf, a
   zero, +inf. *)
Lemma ord2_bound_x :
  forall h l : float, upward_bound_2 h l ->
  (upper_pair h l /\ xv h = XFin (val h) /\ xv l = XFin (val l) /\ xv2 h l = XFin (val h + val l)) \/
  (xv h = XInf false /\ xv l = XFin 0 /\ xv2 h l = XInf false).
Proof.
intros h l B.
destruct (upward_bound_cases prec emax h l B) as [[P [E1 E2]]|[E [[s Z] [E1 E2]]]].
- left. split; [exact P|split; [exact E2|split; [|exact E1]]].
  destruct P as [_ [Fl _]]. exact (upward_xval_finite prec emax l Fl).
- right. split; [exact E2|split; [subst l; reflexivity|exact E1]].
Qed.

Lemma ord2_bound_xlane : forall h l : float, upward_bound_2 h l -> xlane (xv2 h l).
Proof.
intros h l B. destruct (ord2_bound_x h l B) as [[_ [_ [_ V]]]|[_ [_ V]]]; rewrite V;
  [right; eexists; reflexivity|left; reflexivity].
Qed.

(* A select of two bounds by one mask for both limbs is a bound, of the selected value. *)
Lemma ord2_sel_bound :
  forall (c : bool) (h1 l1 h2 l2 : float), upward_bound_2 h1 l1 -> upward_bound_2 h2 l2 ->
  upward_bound_2 (if c then h1 else h2) (if c then l1 else l2) /\
  xv2 (if c then h1 else h2) (if c then l1 else l2) = if c then xv2 h1 l1 else xv2 h2 l2.
Proof. intros [|] h1 l1 h2 l2 B1 B2; cbv iota; (split; [assumption|reflexivity]). Qed.

(* (+0, +0) is a bound, of value 0. *)
Lemma ord2_zero_bound : upward_bound_2 pzero pzero /\ xv2 pzero pzero = XFin 0.
Proof.
split.
- left. apply (upper_pair_zero prec emax); [reflexivity|exact (upward2_pzero_zero prec emax)].
- rewrite (upward2_xval_2_zero prec emax _ _ (upward2_pzero_zero prec emax)). reflexivity.
Qed.

(** * The comparisons of bounds *)

(* The lexicographic comparison of two bounds is the comparison of their values. *)
Lemma ord2_xlex :
  forall h1 l1 h2 l2 : float, upward_bound_2 h1 l1 -> upward_bound_2 h2 l2 ->
  orb (xlt (xv h1) (xv h2)) (andb (xeq (xv h1) (xv h2)) (xlt (xv l1) (xv l2))) =
    xlt (xv2 h1 l1) (xv2 h2 l2) /\
  orb (xlt (xv h1) (xv h2)) (andb (xeq (xv h1) (xv h2)) (xle (xv l1) (xv l2))) =
    xle (xv2 h1 l1) (xv2 h2 l2).
Proof.
intros h1 l1 h2 l2 B1 B2.
destruct (ord2_bound_x h1 l1 B1) as [[P1 [E1 [K1 V1]]]|[E1 [K1 V1]]];
  destruct (ord2_bound_x h2 l2 B2) as [[P2 [E2 [K2 V2]]]|[E2 [K2 V2]]];
  rewrite E1, K1, V1, E2, K2, V2; cbn [xlt xle xeq negb andb orb Bool.eqb].
- apply ord2_lex_real.
  + exact (proj1 (upper_pair_order prec emax h2 l2 h1 l1 P2 P1)).
  + exact (proj1 (upper_pair_order prec emax h1 l1 h2 l2 P1 P2)).
- split; reflexivity.
- split; reflexivity.
- split; [apply Rlt_bool_false|apply Rle_bool_true]; apply Rle_refl.
Qed.

Lemma ord2_lex :
  forall h1 l1 h2 l2 : float, upward_bound_2 h1 l1 -> upward_bound_2 h2 l2 ->
  orb (flt h1 h2) (andb (feq h1 h2) (flt l1 l2)) = xlt (xv2 h1 l1) (xv2 h2 l2) /\
  orb (flt h1 h2) (andb (feq h1 h2) (fle l1 l2)) = xle (xv2 h1 l1) (xv2 h2 l2).
Proof.
intros h1 l1 h2 l2 B1 B2.
rewrite !(lt_xval prec emax), !(eq_xval prec emax), !(le_xval prec emax).
exact (ord2_xlex h1 l1 h2 l2 B1 B2).
Qed.

(* A head is +inf, or below +inf, exactly when its bound is. *)
Lemma ord2_head_inf :
  forall h l : float, upward_bound_2 h l ->
  feq h pinf = xeq (xv2 h l) (XInf false) /\ flt h pinf = xlt (xv2 h l) (XInf false).
Proof.
intros h l B. rewrite (eq_xval prec emax), (lt_xval prec emax). change (xv pinf) with (XInf false).
destruct (ord2_bound_x h l B) as [[_ [E1 [_ V]]]|[E1 [_ V]]]; rewrite E1, V; split; reflexivity.
Qed.

(* A head is above 0 exactly when its bound is. *)
Lemma ord2_head_pos :
  forall h l : float, upward_bound_2 h l -> flt pzero h = xlt (XFin 0) (xv2 h l).
Proof.
intros h l B. rewrite (lt_xval prec emax). change (xv pzero) with (XFin 0).
destruct (ord2_bound_x h l B) as [[P [E1 [_ V]]]|[E1 [_ V]]]; rewrite E1, V; [|reflexivity].
cbn [xlt]. destruct (upper_pair_sign prec emax h l P) as [[S1 S2] _].
destruct (Rlt_bool_spec 0 (val h)) as [A|A]; destruct (Rlt_bool_spec 0 (val h + val l)) as [C|C];
  trivial.
- apply S2 in C. lra.
- apply S1 in A. lra.
Qed.

Lemma ord2_flt_pinf_l : forall a : float, flt pinf a = false.
Proof.
intros a. rewrite (lt_xval prec emax). change (xv pinf) with (XInf false). apply ord2_xlt_pinf_l.
Qed.

(** * Comparisons with a NaN *)

Lemma ord2_flt_nan_l : forall a b : float, nan a -> flt a b = false.
Proof. intros a b N. rewrite (lt_xval prec emax), (proj2 (upward_xval_nan prec emax a) N). reflexivity. Qed.

Lemma ord2_flt_nan_r : forall a b : float, nan b -> flt a b = false.
Proof.
intros a b N. rewrite (lt_xval prec emax), (proj2 (upward_xval_nan prec emax b) N).
apply upward_xlt_nan_r.
Qed.

Lemma ord2_feq_nan_l : forall a b : float, nan a -> feq a b = false.
Proof. intros a b N. rewrite (eq_xval prec emax), (proj2 (upward_xval_nan prec emax a) N). reflexivity. Qed.

(* A lexicographic comparison of two limbs one of which is a NaN is false. *)
Lemma ord2_lex_nan :
  forall (a b : float) (c : bool), nan a \/ nan b -> orb (flt a b) (andb (feq a b) c) = false.
Proof.
intros a b c N. rewrite (lt_xval prec emax), (eq_xval prec emax).
destruct N as [N|N]; rewrite (proj2 (upward_xval_nan prec emax _) N); [reflexivity|].
rewrite upward_xlt_nan_r, upward_xeq_nan_r. reflexivity.
Qed.

(** * States *)

Lemma ord2_states_cases :
  forall xuh xul xnh xnl yuh yul ynh ynl : float,
  upward_2 xuh xul xnh xnl -> upward_2 yuh yul ynh ynl ->
  (upward_empty_2 xuh xul xnh xnl \/ upward_empty_2 yuh yul ynh ynl) \/
  (upward_nonempty_2 xuh xul xnh xnl /\ upward_nonempty_2 yuh yul ynh ynl).
Proof. intros xuh xul xnh xnl yuh yul ynh ynl [E|N] [F|M]; tauto. Qed.

Lemma ord2_bounded_nonempty :
  forall uh ul nh nl : float, upward_2 uh ul nh nl -> upward_bounded_2 uh ul nh nl ->
  upward_nonempty_2 uh ul nh nl.
Proof.
intros uh ul nh nl [E|N] [Fu _]; [|exact N].
elim (upward2_nan_not_finite prec emax uh (proj1 E) Fu).
Qed.

(* The tests of emptiness of min and max: unord of the heads of each lane. *)
Lemma ord2_unord :
  forall xuh xul xnh xnl yuh yul ynh ynl : float,
  (upward_empty_2 xuh xul xnh xnl \/ upward_empty_2 yuh yul ynh ynl ->
   unord xuh yuh = true /\ unord xnh ynh = true) /\
  (upward_nonempty_2 xuh xul xnh xnl -> upward_nonempty_2 yuh yul ynh ynl ->
   unord xuh yuh = false /\ unord xnh ynh = false).
Proof.
intros xuh xul xnh xnl yuh yul ynh ynl. split.
- intros [[Nu [Nn _]]|[Nu [Nn _]]].
  + split; apply (unord_nan_l prec emax); assumption.
  + split; apply (unord_nan_r prec emax); assumption.
- intros NX NY.
  destruct (upward_nonempty_2_heads prec emax _ _ _ _ NX) as [Au An].
  destruct (upward_nonempty_2_heads prec emax _ _ _ _ NY) as [Bu Bn].
  split; apply (unord_not_nan prec emax); assumption.
Qed.

(** * The five conclusions of an exact kernel *)

(* A result whose members are those of [lo, hi] when the operands are nonempty: E stands for an
   empty operand, N for nonempty operands, A for the image of the operands. *)
Lemma ord2_exact_core :
  forall (A : R -> Prop) (E N : Prop) (zuh zul znh znl : float) (lo hi : xreal),
  E \/ N -> (N -> exists z : R, A z) ->
  (E -> upward_empty_2 zuh zul znh znl) ->
  (N -> upward_bound_2 zuh zul /\ upward_bound_2 znh znl /\
        xopp (xv2 znh znl) = lo /\ xv2 zuh zul = hi /\ forall z : R, A z <-> xmember lo hi z) ->
  upward_2 zuh zul znh znl /\
  (upward_empty_2 zuh zul znh znl <-> E) /\
  (N -> forall z : R, A z -> in_upward_2 zuh zul znh znl z) /\
  (N -> forall lo' hi' : xreal, range_lower A lo' -> range_upper A hi' ->
        xopp (xv2 znh znl) = lo' /\ xv2 zuh zul = hi') /\
  (N -> upward_bounded_2 zuh zul znh znl -> forall z : R, A z -> Rabs z <= Om).
Proof.
intros A E N zuh zul znh znl lo hi EN NA EZ NZ.
assert (MZ : N -> upward_nonempty_2 zuh zul znh znl /\
                  forall z : R, A z <-> in_upward_2 zuh zul znh znl z).
{ intros HN. destruct (NZ HN) as [Bu [Bn [El [Eu Rm]]]].
  assert (S : forall z : R, A z <-> in_upward_2 zuh zul znh znl z)
    by (intros z; unfold in_upward_2; rewrite El, Eu; exact (Rm z)).
  split; [|exact S].
  destruct (NA HN) as [m Hm].
  split; [exact Bu|split; [exact Bn|]].
  exact (upward_xmember_xnonempty (xopp (xv2 znh znl)) (xv2 zuh zul) m (proj1 (S m) Hm)). }
split; [|split; [|split; [|split]]].
- destruct EN as [HE|HN]; [left; exact (EZ HE)|right; exact (proj1 (MZ HN))].
- split; [|exact EZ]. intros K. destruct EN as [HE|HN]; [exact HE|].
  elim (upward_empty_not_nonempty_2 prec emax _ _ _ _ K (proj1 (MZ HN))).
- intros HN z Hz. exact (proj1 (proj2 (MZ HN) z) Hz).
- intros HN lo' hi' L H.
  exact (upward_2_bounds_of prec emax A zuh zul znh znl (proj1 (MZ HN)) (proj2 (MZ HN)) lo' hi' L H).
- intros HN [Fu Fn] z Hz.
  exact (upward_2_bounded_range prec emax zuh zul znh znl (proj1 (MZ HN)) Fu Fn z
           (proj1 (proj2 (MZ HN) z) Hz)).
Qed.

(* The statement of an exact kernel of one operand, f its function. *)
Lemma ord2_unary_exact :
  forall (f : R -> R) (xuh xul xnh xnl zuh zul znh znl : float) (lo hi : xreal),
  upward_2 xuh xul xnh xnl ->
  (upward_empty_2 xuh xul xnh xnl -> upward_empty_2 zuh zul znh znl) ->
  (upward_nonempty_2 xuh xul xnh xnl ->
   upward_bound_2 zuh zul /\ upward_bound_2 znh znl /\ xopp (xv2 znh znl) = lo /\ xv2 zuh zul = hi /\
   forall z : R, range_1 f (in_upward_2 xuh xul xnh xnl) z <-> xmember lo hi z) ->
  (upward_bounded_2 xuh xul xnh xnl -> upward_bounded_2 zuh zul znh znl) ->
  upward_2 zuh zul znh znl /\
  (upward_empty_2 zuh zul znh znl <-> upward_empty_2 xuh xul xnh xnl) /\
  (forall x : R, in_upward_2 xuh xul xnh xnl x -> in_upward_2 zuh zul znh znl (f x)) /\
  (upward_nonempty_2 xuh xul xnh xnl ->
   forall lo hi : xreal,
   range_lower (range_1 f (in_upward_2 xuh xul xnh xnl)) lo ->
   range_upper (range_1 f (in_upward_2 xuh xul xnh xnl)) hi ->
   xopp (xv2 znh znl) = lo /\ xv2 zuh zul = hi) /\
  (upward_bounded_2 xuh xul xnh xnl ->
   (upward_bounded_2 zuh zul znh znl <->
    forall z : R, range_1 f (in_upward_2 xuh xul xnh xnl) z -> Rabs z <= Om)).
Proof.
intros f xuh xul xnh xnl zuh zul znh znl lo hi CX EZ NZ BZ.
assert (NA : upward_nonempty_2 xuh xul xnh xnl ->
             exists z : R, range_1 f (in_upward_2 xuh xul xnh xnl) z).
{ intros NX. destruct (upward_nonempty_2_member prec emax _ _ _ _ NX) as [m Hm].
  exists (f m), m. split; [exact Hm|reflexivity]. }
destruct (ord2_exact_core (range_1 f (in_upward_2 xuh xul xnh xnl)) (upward_empty_2 xuh xul xnh xnl)
            (upward_nonempty_2 xuh xul xnh xnl) zuh zul znh znl lo hi CX NA EZ NZ)
  as [I1 [I2 [I3 [I4 I5]]]].
split; [exact I1|split; [exact I2|split; [|split; [exact I4|]]]].
- intros x Hx. destruct CX as [EX|NX].
  + elim (upward_empty_2_no_member prec emax _ _ _ _ x EX Hx).
  + apply (I3 NX). exists x. split; [exact Hx|reflexivity].
- intros BX. assert (NX := ord2_bounded_nonempty _ _ _ _ CX BX).
  split; [exact (I5 NX)|intros _; exact (BZ BX)].
Qed.

(* The statement of an exact kernel of two operands, f its function. *)
Lemma ord2_binary_exact :
  forall (f : R -> R -> R) (xuh xul xnh xnl yuh yul ynh ynl zuh zul znh znl : float) (lo hi : xreal),
  upward_2 xuh xul xnh xnl -> upward_2 yuh yul ynh ynl ->
  (upward_empty_2 xuh xul xnh xnl \/ upward_empty_2 yuh yul ynh ynl -> upward_empty_2 zuh zul znh znl) ->
  (upward_nonempty_2 xuh xul xnh xnl -> upward_nonempty_2 yuh yul ynh ynl ->
   upward_bound_2 zuh zul /\ upward_bound_2 znh znl /\ xopp (xv2 znh znl) = lo /\ xv2 zuh zul = hi /\
   forall z : R,
   range_2 f (in_upward_2 xuh xul xnh xnl) (in_upward_2 yuh yul ynh ynl) z <-> xmember lo hi z) ->
  (upward_bounded_2 xuh xul xnh xnl -> upward_bounded_2 yuh yul ynh ynl ->
   upward_bounded_2 zuh zul znh znl) ->
  upward_2 zuh zul znh znl /\
  (upward_empty_2 zuh zul znh znl <-> upward_empty_2 xuh xul xnh xnl \/ upward_empty_2 yuh yul ynh ynl) /\
  (forall x y : R, in_upward_2 xuh xul xnh xnl x -> in_upward_2 yuh yul ynh ynl y ->
   in_upward_2 zuh zul znh znl (f x y)) /\
  (upward_nonempty_2 xuh xul xnh xnl -> upward_nonempty_2 yuh yul ynh ynl ->
   forall lo hi : xreal,
   range_lower (range_2 f (in_upward_2 xuh xul xnh xnl) (in_upward_2 yuh yul ynh ynl)) lo ->
   range_upper (range_2 f (in_upward_2 xuh xul xnh xnl) (in_upward_2 yuh yul ynh ynl)) hi ->
   xopp (xv2 znh znl) = lo /\ xv2 zuh zul = hi) /\
  (upward_bounded_2 xuh xul xnh xnl -> upward_bounded_2 yuh yul ynh ynl ->
   (upward_bounded_2 zuh zul znh znl <->
    forall z : R, range_2 f (in_upward_2 xuh xul xnh xnl) (in_upward_2 yuh yul ynh ynl) z ->
    Rabs z <= Om)).
Proof.
intros f xuh xul xnh xnl yuh yul ynh ynl zuh zul znh znl lo hi CX CY EZ NZ BZ.
assert (NA : upward_nonempty_2 xuh xul xnh xnl /\ upward_nonempty_2 yuh yul ynh ynl ->
             exists z : R, range_2 f (in_upward_2 xuh xul xnh xnl) (in_upward_2 yuh yul ynh ynl) z).
{ intros [NX NY].
  destruct (upward_nonempty_2_member prec emax _ _ _ _ NX) as [m Hm].
  destruct (upward_nonempty_2_member prec emax _ _ _ _ NY) as [p Hp].
  exists (f m p), m, p. split; [exact Hm|split; [exact Hp|reflexivity]]. }
destruct (ord2_exact_core (range_2 f (in_upward_2 xuh xul xnh xnl) (in_upward_2 yuh yul ynh ynl))
            (upward_empty_2 xuh xul xnh xnl \/ upward_empty_2 yuh yul ynh ynl)
            (upward_nonempty_2 xuh xul xnh xnl /\ upward_nonempty_2 yuh yul ynh ynl) zuh zul znh znl lo hi
            (ord2_states_cases _ _ _ _ _ _ _ _ CX CY) NA EZ
            (fun H => NZ (proj1 H) (proj2 H))) as [I1 [I2 [I3 [I4 I5]]]].
split; [exact I1|split; [exact I2|split; [|split]]].
- intros x y Hx Hy. destruct CX as [EX|NX].
  + elim (upward_empty_2_no_member prec emax _ _ _ _ x EX Hx).
  + destruct CY as [EY|NY]; [elim (upward_empty_2_no_member prec emax _ _ _ _ y EY Hy)|].
    apply (I3 (conj NX NY)). exists x, y. split; [exact Hx|split; [exact Hy|reflexivity]].
- intros NX NY. exact (I4 (conj NX NY)).
- intros BX BY.
  assert (NX := ord2_bounded_nonempty _ _ _ _ CX BX).
  assert (NY := ord2_bounded_nonempty _ _ _ _ CY BY).
  split; [exact (I5 (conj NX NY))|intros _; exact (BZ BX BY)].
Qed.

(** * The lanes of abs *)

(* Lane 0 the greater of the bounds U and N, lane 1 the lesser raised to (0, 0) when it is above
   0: the bounds of [mig, mag], max(U, N) and min(U, N, 0). *)
Lemma ord2_abs_lanes :
  forall uh ul nh nl : float, upward_bound_2 uh ul -> upward_bound_2 nh nl ->
  let cu := xlt (xv2 uh ul) (xv2 nh nl) in
  let cn := xlt (xv2 nh nl) (xv2 uh ul) in
  upward_bound_2 (if cu then nh else uh) (if cu then nl else ul) /\
  upward_bound_2 (if flt pzero (if cn then nh else uh) then pzero else (if cn then nh else uh))
                 (if flt pzero (if cn then nh else uh) then pzero else (if cn then nl else ul)) /\
  xopp (xv2 (if flt pzero (if cn then nh else uh) then pzero else (if cn then nh else uh))
            (if flt pzero (if cn then nh else uh) then pzero else (if cn then nl else ul))) =
    xopp (xmin (xmin (xv2 uh ul) (xv2 nh nl)) (XFin 0)) /\
  xv2 (if cu then nh else uh) (if cu then nl else ul) = xmax (xv2 uh ul) (xv2 nh nl).
Proof.
intros uh ul nh nl Bu Bn. cbv zeta.
destruct ord2_zero_bound as [BZ VZ].
destruct (ord2_sel_bound (xlt (xv2 uh ul) (xv2 nh nl)) nh nl uh ul Bn Bu) as [B0 V0].
destruct (ord2_sel_bound (xlt (xv2 nh nl) (xv2 uh ul)) nh nl uh ul Bn Bu) as [B1 V1].
rewrite (ord2_head_pos _ _ B1).
destruct (ord2_sel_bound
            (xlt (XFin 0) (xv2 (if xlt (xv2 nh nl) (xv2 uh ul) then nh else uh)
                               (if xlt (xv2 nh nl) (xv2 uh ul) then nl else ul)))
            pzero pzero _ _ BZ B1) as [B2 V2].
split; [exact B0|split; [exact B2|split]].
- rewrite V2, V1, VZ. reflexivity.
- rewrite V0. reflexivity.
Qed.

Variable nan_opp : float -> {x : float | is_nan prec emax x = true}.
Notation fneg := (IeeeOperations.neg prec emax nan_opp).

(* The lexicographic comparison of the negated limbs of two bounds is the comparison of the
   negated values: that of the lower bounds a = -(nh + nl). *)
Lemma ord2_lex_neg :
  forall h1 l1 h2 l2 : float, upward_bound_2 h1 l1 -> upward_bound_2 h2 l2 ->
  orb (flt (fneg h1) (fneg h2)) (andb (feq (fneg h1) (fneg h2)) (flt (fneg l1) (fneg l2))) =
    xlt (xopp (xv2 h1 l1)) (xopp (xv2 h2 l2)) /\
  orb (flt (fneg h1) (fneg h2)) (andb (feq (fneg h1) (fneg h2)) (fle (fneg l1) (fneg l2))) =
    xle (xopp (xv2 h1 l1)) (xopp (xv2 h2 l2)).
Proof.
intros h1 l1 h2 l2 B1 B2.
rewrite !(lt_xval prec emax), !(eq_xval prec emax), !(le_xval prec emax), !(xval_neg prec emax nan_opp).
rewrite !upward_xlt_opp, !upward_xle_opp, upward_xeq_opp, ord2_xeq_comm.
exact (ord2_xlex h2 l2 h1 l1 B2 B1).
Qed.

Lemma ord2_nan_neg : forall a : float, nan a -> nan (fneg a).
Proof.
intros a N. apply (proj1 (upward_xval_nan prec emax _)).
rewrite (xval_neg prec emax nan_opp), (proj2 (upward_xval_nan prec emax a) N). reflexivity.
Qed.

End Order2.

(** * The generated statements *)

(* A member of an empty state would be a contradiction. *)
Local Ltac no_member2 :=
  match goal with
  | E : upward_empty_2 ?a ?b ?c ?d, H : in_upward_2 ?a ?b ?c ?d _ |- _ =>
      exfalso; exact (upward_empty_2_no_member _ _ _ _ _ _ _ E H)
  end.

(* The finite limbs of a select of finite limbs. *)
Local Ltac finite_sel :=
  repeat match goal with |- finite (if ?c then _ else _) => destruct c end;
  first [assumption|reflexivity].

Theorem upward_abs_2_correct : upward_abs_2_spec.
Proof.
intros prec emax Hp He xuh xul xnh xnl CX.
unfold Upward2Model.upward_abs_2. cbv beta iota zeta.
rewrite !(ord2_flt_pinf_l prec emax). cbv iota.
apply (ord2_unary_exact prec emax (fun x : R => Rabs x) xuh xul xnh xnl _ _ _ _
         (xopp (xmin (xmin (xval_2 xuh xul) (xval_2 xnh xnl)) (XFin 0)))
         (xmax (xval_2 xuh xul) (xval_2 xnh xnl)) CX).
- (* the empty set: every comparison false, so lane 1 takes the NaN head of lane 0 *)
  intros E. assert (E' := E). destruct E' as [Nu [Nn [Lu _]]].
  rewrite (ord2_lex_nan prec emax xuh xnh _ (or_introl Nu)), (ord2_lex_nan prec emax xnh xuh _ (or_introl Nn)).
  cbv iota. rewrite (ord2_flt_nan_r prec emax _ xuh Nu). cbv iota.
  split; [exact Nu|split; [exact Nu|split; exact Lu]].
- (* [mig, mag] *)
  intros NX. assert (NX' := NX). destruct NX' as [Bu [Bn _]].
  rewrite (proj1 (ord2_lex prec emax xuh xul xnh xnl Bu Bn)), (proj1 (ord2_lex prec emax xnh xnl xuh xul Bn Bu)).
  pose proof (ord2_abs_lanes prec emax xuh xul xnh xnl Bu Bn) as H. cbv zeta in H.
  destruct H as [B0 [B1 [V1 V0]]].
  split; [exact B0|split; [exact B1|split; [exact V1|split; [exact V0|]]]].
  intros z.
  exact (xabs_set _ _ (ord2_bound_xlane prec emax _ _ Bu) (ord2_bound_xlane prec emax _ _ Bn) z).
- (* finite heads give finite heads *)
  intros [Fu Fn]. split; finite_sel.
Qed.

Theorem upward_min_2_correct : upward_min_2_spec.
Proof.
intros prec emax Hp He nan_opp nan_const xuh xul xnh xnl yuh yul ynh ynl CX CY.
unfold Upward2Model.upward_min_2. cbv beta iota zeta.
destruct (ord2_unord prec emax xuh xul xnh xnl yuh yul ynh ynl) as [UE UN].
apply (ord2_binary_exact prec emax (fun x y : R => Rmin x y) xuh xul xnh xnl yuh yul ynh ynl _ _ _ _
         (xmin (xopp (xval_2 ynh ynl)) (xopp (xval_2 xnh xnl))) (xmin (xval_2 yuh yul) (xval_2 xuh xul))
         CX CY).
- (* an operand empty: the NaN constant, later limbs +0 *)
  intros E. destruct (UE E) as [K1 K2]. rewrite K1, K2. cbv iota.
  split; [apply cnan_nan|split; [apply cnan_nan|split; right; apply upward2_pzero_zero]].
- intros NX NY. destruct (UN NX NY) as [K1 K2]. rewrite K1, K2. cbv iota.
  assert (NX' := NX). destruct NX' as [Bxu [Bxn X]].
  assert (NY' := NY). destruct NY' as [Byu [Byn Y]].
  rewrite (proj1 (ord2_lex prec emax xuh xul yuh yul Bxu Byu)).
  rewrite (proj1 (ord2_lex_neg prec emax nan_opp xnh xnl ynh ynl Bxn Byn)).
  destruct (ord2_sel_bound prec emax (xlt (xval_2 xuh xul) (xval_2 yuh yul)) xuh xul yuh yul Bxu Byu)
    as [B0 V0].
  destruct (ord2_sel_bound prec emax (xlt (xopp (xval_2 xnh xnl)) (xopp (xval_2 ynh ynl)))
              xnh xnl ynh ynl Bxn Byn) as [B1 V1].
  split; [exact B0|split; [exact B1|split; [|split]]].
  + rewrite V1. unfold xmin. destruct (xlt (xopp (xval_2 xnh xnl)) (xopp (xval_2 ynh ynl))); reflexivity.
  + rewrite V0. reflexivity.
  + intros z. exact (xmin_set _ _ _ _ X Y z).
- intros BX BY.
  destruct (UN (ord2_bounded_nonempty prec emax _ _ _ _ CX BX) (ord2_bounded_nonempty prec emax _ _ _ _ CY BY))
    as [K1 K2].
  rewrite K1, K2. cbv iota. destruct BX as [Fxu Fxn]. destruct BY as [Fyu Fyn].
  split; finite_sel.
Qed.

Theorem upward_max_2_correct : upward_max_2_spec.
Proof.
intros prec emax Hp He nan_opp nan_const xuh xul xnh xnl yuh yul ynh ynl CX CY.
unfold Upward2Model.upward_max_2. cbv beta iota zeta.
destruct (ord2_unord prec emax xuh xul xnh xnl yuh yul ynh ynl) as [UE UN].
apply (ord2_binary_exact prec emax (fun x y : R => Rmax x y) xuh xul xnh xnl yuh yul ynh ynl _ _ _ _
         (xmax (xopp (xval_2 xnh xnl)) (xopp (xval_2 ynh ynl))) (xmax (xval_2 xuh xul) (xval_2 yuh yul))
         CX CY).
- intros E. destruct (UE E) as [K1 K2]. rewrite K1, K2. cbv iota.
  split; [apply cnan_nan|split; [apply cnan_nan|split; right; apply upward2_pzero_zero]].
- intros NX NY. destruct (UN NX NY) as [K1 K2]. rewrite K1, K2. cbv iota.
  assert (NX' := NX). destruct NX' as [Bxu [Bxn X]].
  assert (NY' := NY). destruct NY' as [Byu [Byn Y]].
  rewrite (proj1 (ord2_lex prec emax xuh xul yuh yul Bxu Byu)).
  rewrite (proj1 (ord2_lex_neg prec emax nan_opp xnh xnl ynh ynl Bxn Byn)).
  destruct (ord2_sel_bound prec emax (xlt (xval_2 xuh xul) (xval_2 yuh yul)) yuh yul xuh xul Byu Bxu)
    as [B0 V0].
  destruct (ord2_sel_bound prec emax (xlt (xopp (xval_2 xnh xnl)) (xopp (xval_2 ynh ynl)))
              ynh ynl xnh xnl Byn Bxn) as [B1 V1].
  split; [exact B0|split; [exact B1|split; [|split]]].
  + rewrite V1. unfold xmax. destruct (xlt (xopp (xval_2 xnh xnl)) (xopp (xval_2 ynh ynl))); reflexivity.
  + rewrite V0. reflexivity.
  + intros z. exact (xmax_set _ _ _ _ X Y z).
- intros BX BY.
  destruct (UN (ord2_bounded_nonempty prec emax _ _ _ _ CX BX) (ord2_bounded_nonempty prec emax _ _ _ _ CY BY))
    as [K1 K2].
  rewrite K1, K2. cbv iota. destruct BX as [Fxu Fxn]. destruct BY as [Fyu Fyn].
  split; finite_sel.
Qed.

Theorem upward_common_2_correct : upward_common_2_spec.
Proof.
intros prec emax Hp He xuh xul xnh xnl CX. cbv zeta.
unfold Upward2Model.upward_common_2. cbv beta iota zeta.
destruct CX as [EX|NX].
- (* the empty set: a NaN head, and no member *)
  rewrite (ord2_flt_nan_l prec emax xuh _ (proj1 EX)). cbn [andb].
  split; [intros K; discriminate K|intros [[z Hz] _]]. no_member2.
- assert (NX' := NX). destruct NX' as [Bu [Bn X]].
  rewrite (proj2 (ord2_head_inf prec emax _ _ Bu)), (proj2 (ord2_head_inf prec emax _ _ Bn)).
  rewrite <- (upward_xlt_opp (XInf false) (xval_2 xnh xnl)). change (xopp (XInf false)) with (XInf true).
  pose proof (xcommon_iff _ _ X) as C.
  pose proof (upward_nonempty_2_member prec emax _ _ _ _ NX) as M.
  unfold in_upward_2 in *. tauto.
Qed.

Theorem upward_rel_less_2_correct : upward_rel_less_2_spec.
Proof.
intros prec emax Hp He nan_opp xuh xul xnh xnl yuh yul ynh ynl CX CY. cbv zeta.
unfold Upward2Model.upward_rel_less_2. cbv beta iota zeta.
destruct CX as [EX|NX]; destruct CY as [EY|NY].
- (* two empty sets: true, and both conditions hold with no member *)
  rewrite (unord_nan_l prec emax xuh xuh (proj1 EX)), (unord_nan_l prec emax yuh yuh (proj1 EY)).
  cbn [andb]. rewrite orb_true_r. split; intros _; [split|reflexivity]; intros t Ht; no_member2.
- (* x empty, y not: no member of x is below the members of y *)
  destruct (upward_nonempty_2_heads prec emax _ _ _ _ NY) as [Nyu _].
  rewrite (unord_nan_l prec emax xuh xuh (proj1 EX)), (unord_not_nan prec emax yuh yuh Nyu Nyu).
  rewrite (ord2_lex_nan prec emax xuh yuh _ (or_introl (proj1 EX))). cbn [andb orb].
  split; [intros K; discriminate K|intros [_ H]].
  destruct (upward_nonempty_2_member prec emax _ _ _ _ NY) as [w Hw].
  destruct (H w Hw) as [z [Hz _]]. no_member2.
- (* y empty, x not *)
  destruct (upward_nonempty_2_heads prec emax _ _ _ _ NX) as [Nxu _].
  rewrite (unord_not_nan prec emax xuh xuh Nxu Nxu), (unord_nan_l prec emax yuh yuh (proj1 EY)).
  rewrite (ord2_lex_nan prec emax xuh yuh _ (or_intror (proj1 EY))). cbn [andb orb].
  split; [intros K; discriminate K|intros [H _]].
  destruct (upward_nonempty_2_member prec emax _ _ _ _ NX) as [z Hz].
  destruct (H z Hz) as [w [Hw _]]. no_member2.
- assert (NX' := NX). destruct NX' as [Bxu [Bxn X]].
  assert (NY' := NY). destruct NY' as [Byu [Byn Y]].
  destruct (upward_nonempty_2_heads prec emax _ _ _ _ NX) as [Nxu _].
  destruct (upward_nonempty_2_heads prec emax _ _ _ _ NY) as [Nyu _].
  rewrite (unord_not_nan prec emax xuh xuh Nxu Nxu), (unord_not_nan prec emax yuh yuh Nyu Nyu).
  rewrite (proj2 (ord2_lex prec emax xuh xul yuh yul Bxu Byu)).
  rewrite (proj2 (ord2_lex_neg prec emax nan_opp xnh xnl ynh ynl Bxn Byn)).
  rewrite andb_false_l, orb_false_r, andb_true_iff.
  pose proof (xless_upper_iff _ _ _ _ X Y) as U.
  pose proof (xless_lower_iff _ _ _ _ X Y) as L.
  unfold in_upward_2. tauto.
Qed.

Theorem upward_rel_strict_less_2_correct : upward_rel_strict_less_2_spec.
Proof.
intros prec emax Hp He nan_opp xuh xul xnh xnl yuh yul ynh ynl CX CY. cbv zeta.
unfold Upward2Model.upward_rel_strict_less_2. cbv beta iota zeta.
destruct CX as [EX|NX]; destruct CY as [EY|NY].
- rewrite (unord_nan_l prec emax xuh xuh (proj1 EX)), (unord_nan_l prec emax yuh yuh (proj1 EY)).
  cbn [andb]. rewrite orb_true_r. split; intros _; [split|reflexivity]; intros t Ht; no_member2.
- (* x empty, y not: the lower lane of x is a NaN *)
  destruct (upward_nonempty_2_heads prec emax _ _ _ _ NY) as [Nyu _].
  rewrite (unord_nan_l prec emax xuh xuh (proj1 EX)), (unord_not_nan prec emax yuh yuh Nyu Nyu).
  rewrite (ord2_lex_nan prec emax _ _ _
             (or_introl (ord2_nan_neg prec emax nan_opp xnh (proj1 (proj2 EX))))).
  rewrite (ord2_feq_nan_l prec emax xnh _ (proj1 (proj2 EX))). cbn [orb].
  rewrite !andb_false_r. cbn [orb].
  split; [intros K; discriminate K|intros [_ H]].
  destruct (upward_nonempty_2_member prec emax _ _ _ _ NY) as [w Hw].
  destruct (H w Hw) as [z [Hz _]]. no_member2.
- (* y empty, x not: the upper lane of y is a NaN *)
  destruct (upward_nonempty_2_heads prec emax _ _ _ _ NX) as [Nxu _].
  rewrite (unord_not_nan prec emax xuh xuh Nxu Nxu), (unord_nan_l prec emax yuh yuh (proj1 EY)).
  rewrite (ord2_lex_nan prec emax xuh yuh _ (or_intror (proj1 EY))).
  rewrite (ord2_feq_nan_l prec emax yuh _ (proj1 EY)). cbn [andb orb].
  split; [intros K; discriminate K|intros [H _]].
  destruct (upward_nonempty_2_member prec emax _ _ _ _ NX) as [z Hz].
  destruct (H z Hz) as [w [Hw _]]. no_member2.
- assert (NX' := NX). destruct NX' as [Bxu [Bxn X]].
  assert (NY' := NY). destruct NY' as [Byu [Byn Y]].
  destruct (upward_nonempty_2_heads prec emax _ _ _ _ NX) as [Nxu _].
  destruct (upward_nonempty_2_heads prec emax _ _ _ _ NY) as [Nyu _].
  rewrite (unord_not_nan prec emax xuh xuh Nxu Nxu), (unord_not_nan prec emax yuh yuh Nyu Nyu).
  rewrite (proj1 (ord2_lex prec emax xuh xul yuh yul Bxu Byu)).
  rewrite (proj1 (ord2_lex_neg prec emax nan_opp xnh xnl ynh ynl Bxn Byn)).
  rewrite (proj1 (ord2_head_inf prec emax _ _ Byu)), (proj1 (ord2_head_inf prec emax _ _ Bxn)).
  rewrite <- (upward_xeq_opp_ninf (xval_2 xnh xnl)).
  rewrite andb_false_l, orb_false_r, andb_true_iff.
  pose proof (xstrict_upper_iff _ _ _ _ X Y) as U.
  pose proof (xstrict_lower_iff _ _ _ _ X Y) as L.
  unfold in_upward_2. tauto.
Qed.
