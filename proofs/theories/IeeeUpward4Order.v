(* The exact operations of stage S1 on the round-up interval of four limbs, in the IEEE model, on
   all values (docs/developer/design/upward-multi.md, "The exact operations of stage S1"): the six
   kernels upward_abs_4, upward_min_4, upward_max_4, upward_rel_less_4, upward_rel_strict_less_4
   and upward_common_4. The theorems K_correct establish the generated statements K_spec of
   proofs/gen/Upward4Statements.v about the generated models of proofs/gen/Upward4Model.v. Every
   kernel is exact, for canonical operands, every precision, every emax and every choice of the NaN
   that the negation and the NaN constant return; none of them reads min_nl, max_nl, le0, lt0 or
   same, so no property of those is assumed. The proofs are those of the two-limb kernels
   (IeeeUpward2Order.v), with bounds of four limbs in place of pairs.

   Notation: a state is two bounds, U = [u0; u1; u2; u3] of value b and N = [n0; n1; n2; n3] of
   value -a, for the interval [a, b] (IeeeUpwardVocabularyK.v); xval_k l is the value of a bound
   as an extended real number. For the operands x = [a, b] and y = [c, d].

   The one fact everything rests on (ord4_lex): for two bounds (upward_bound_k: an upper
   expansion, or +inf followed by zeros), the lexicographic comparison of their limbs by IEEE
   comparisons, as the listings fold it from the last limb,
     lt h1 h2 || (eq h1 h2 && (lt a1 a2 || (eq a1 a2 && (lt b1 b2 || (eq b1 b2 && lt c1 c2)))))
   (and with le for the last limbs), is the comparison of their values. For two upper expansions
   it is the real model's order of canonical lists (UpwardKRealInvariant.lexlt_iff: for canonical
   lists of one length, the lexicographic order of the limbs is the order of the values); the
   form with le on the last limbs is the negation of the reversed form with lt (ord4_lexb_le). A
   bound +inf is above every upper expansion (its head is above every finite head) and equal to
   itself (its later limbs are zeros). The lower bounds are compared through their negations
   (ord4_lex_neg): an IEEE comparison of two negations is the reversed comparison (xval_neg,
   upward_xlt_opp), so the lexicographic comparison of (-n0, -n1, -n2, -n3) is that of the values
   a = -(n0 + n1 + n2 + n3). A comparison with a NaN head is false (ord4_lex_nan), which is what
   the empty set gives.

   Then each kernel is the one-limb lemma of the same operation on extended real numbers
   (IeeeUpwardExtremes.v and IeeeUpwardOrder.v, stage S1's one-limb proofs), with the bounds of four
   limbs in place of the lanes:
   - abs: lane 0 selects the greater of U and N and lane 1 the lesser, raised to (0, 0, 0, 0) when
     its head is above 0 (a head compares with 0 as its value does, upper_exp_sign of
     IeeeUpwardKFacts.v: ord4_head_pos), so the result is [mig, mag] = [-min(U, N, 0), max(U, N)]
     (xabs_set);
   - min, max: each side's bound is selected whole, one mask for its four limbs, so the result's
     bounds are bounds of the operands, (min(b, d), -min(a, c)) and (max(b, d), -max(a, c))
     (xmin_set, xmax_set); an operand empty: the NaN constant and +0 after unord;
   - less: a <= c and b <= d (xless_lower_iff, xless_upper_iff); strictLess: (a < c or a = -inf)
     and (b < d or d = +inf) (xstrict_lower_iff, xstrict_upper_iff), a head is +inf exactly when
     its bound is (ord4_head_inf); both true for two empty sets and false for one;
   - common: both heads below +inf (xcommon_iff).
   The five conclusions of an exact kernel (canonical, empty exactly when an operand is, the
   members, the bounds, bounded exactly when the range is within Omega) follow from the bounds of a
   nonempty result (ord4_exact_core: upward_k_bounds_of and upward_k_bounded_members of
   IeeeUpwardKFacts.v).

   Reused: the bounds and states of four limbs from IeeeUpwardKFacts.v (upward_bound_k_cases,
   upper_exp_canonical, upper_exp_sign, upward_empty_k_heads, upward_nonempty_k_heads, ...), the
   IEEE comparisons as comparisons of extended reals from IeeeExt.v (lt_xval, le_xval, eq_xval),
   the negation from IeeeDirected.v (xval_neg), the extended-real facts of IeeeUpwardExact.v, the
   unord tests of IeeeUpwardOps.v, and the one-limb set lemmas named above. *)
From Stdlib Require Import Reals ZArith Bool List Lia Lra.
From Flocq Require Import Core Binary.
From Kairn Require Import IeeeBridge IeeeVocabulary IeeeOps IeeeExt IeeeDirected.
From Kairn Require Import Rectangle IeeeIntervalVocabulary IeeeInterval1 IeeeIntervalPredicates.
From Kairn Require Import IeeeUpwardVocabulary IeeeUpwardVocabulary2 IeeeUpwardVocabularyK.
From Kairn Require Import IeeeUpwardOps IeeeUpwardExact.
From Kairn Require Import IeeeUpwardProduct IeeeUpwardExtremes IeeeUpwardOrder IeeeUpwardKFacts.
From Kairn Require IeeeOperations IeeeUpwardOperations IeeeUpward2Facts.
From Kairn Require UpwardKReal UpwardKRealInvariant Ulet.
From Kairn.Gen Require Import Upward4Statements.
From Kairn.Gen Require Upward4Model.
Import ListNotations.
Open Scope R_scope.

(* The comparison of the listings: limbs (x0, x1, x2, x3) against (y0, y1, y2, y3) by the
   comparisons L (less) and E (equal), decided by the first limbs that differ; last is the
   comparison of the last limbs (L x3 y3 for less, a <= for less or equal). *)
Local Notation lex4 L E x0 y0 x1 y1 x2 y2 last :=
  (orb (L x0 y0) (andb (E x0 y0) (orb (L x1 y1) (andb (E x1 y1)
     (orb (L x2 y2) (andb (E x2 y2) last))))))
  (only parsing).

(** * The lexicographic order of four limbs, on real numbers *)

Lemma ord4_rlt_iff : forall x y : R, Rlt_bool x y = true <-> x < y.
Proof.
intros x y. destruct (Rlt_bool_spec x y) as [H|H]; split; intros K;
  first [exact H|reflexivity|discriminate K|lra].
Qed.

(* One limb of the comparison: less, or equal and the rest. *)
Lemma ord4_step :
  forall (a b : R) (c : bool) (P : Prop), (c = true <-> P) ->
  (orb (Rlt_bool a b) (andb (Req_bool a b) c) = true <-> a < b \/ (a = b /\ P)).
Proof.
intros a b c P HP.
destruct (Rlt_bool_spec a b) as [H|H]; destruct (Req_bool_spec a b) as [E|E]; cbn [orb andb].
- exfalso. lra.
- split; intros _; [left; exact H|reflexivity].
- split.
  + intros K. right. split; [exact E|exact (proj1 HP K)].
  + intros [K|[_ K]]; [lra|exact (proj2 HP K)].
- split; intros K; [discriminate K|].
  destruct K as [K|[K _]]; [lra|elim E; exact K].
Qed.

(* The comparison with < on the last limbs is the lexicographic order lexlt of the real model. *)
Lemma ord4_lexb_iff :
  forall z0 z1 z2 z3 w0 w1 w2 w3 : R,
  lex4 Rlt_bool Req_bool z0 w0 z1 w1 z2 w2 (Rlt_bool z3 w3) = true <->
  UpwardKRealInvariant.lexlt [z0; z1; z2; z3] [w0; w1; w2; w3].
Proof.
intros z0 z1 z2 z3 w0 w1 w2 w3. cbn [UpwardKRealInvariant.lexlt].
apply ord4_step. apply ord4_step. apply ord4_step.
split; intros K.
- left. apply ord4_rlt_iff. exact K.
- destruct K as [K|[_ K]]; [apply ord4_rlt_iff; exact K|destruct K].
Qed.

(* One limb of the comparison, negated: less or equal is not greater. *)
Lemma ord4_step_neg :
  forall (a b : R) (c : bool),
  orb (Rlt_bool a b) (andb (Req_bool a b) c) =
  negb (orb (Rlt_bool b a) (andb (Req_bool b a) (negb c))).
Proof.
intros a b c.
destruct (Rlt_bool_spec a b) as [H|H]; destruct (Rlt_bool_spec b a) as [K|K];
  destruct (Req_bool_spec a b) as [E|E]; destruct (Req_bool_spec b a) as [F|F];
  cbn [orb andb negb];
  first [reflexivity|(exfalso; lra)|(exfalso; congruence)|
         (exfalso; apply E; apply Rle_antisym; assumption)|(destruct c; reflexivity)].
Qed.

Lemma ord4_negb_rle : forall a b : R, negb (Rle_bool a b) = Rlt_bool b a.
Proof.
intros a b. destruct (Rle_bool_spec a b) as [H|H]; destruct (Rlt_bool_spec b a) as [K|K];
  first [reflexivity|(exfalso; lra)].
Qed.

Lemma ord4_negb_rlt : forall a b : R, negb (Rlt_bool a b) = Rle_bool b a.
Proof.
intros a b. destruct (Rlt_bool_spec a b) as [H|H]; destruct (Rle_bool_spec b a) as [K|K];
  first [reflexivity|(exfalso; lra)].
Qed.

(* The comparison with <= on the last limbs is the negation of the reversed one with <. *)
Lemma ord4_lexb_le :
  forall z0 z1 z2 z3 w0 w1 w2 w3 : R,
  lex4 Rlt_bool Req_bool z0 w0 z1 w1 z2 w2 (Rle_bool z3 w3) =
  negb (lex4 Rlt_bool Req_bool w0 z0 w1 z1 w2 z2 (Rlt_bool w3 z3)).
Proof.
intros z0 z1 z2 z3 w0 w1 w2 w3.
rewrite (ord4_step_neg z0 w0), (ord4_step_neg z1 w1), (ord4_step_neg z2 w2), ord4_negb_rle.
rewrite !negb_involutive. reflexivity.
Qed.

Lemma ord4_xeq_comm : forall a b : xreal, xeq a b = xeq b a.
Proof.
intros [|[|]|x] [|[|]|y]; cbn; trivial.
destruct (Req_bool_spec x y) as [H|H]; destruct (Req_bool_spec y x) as [K|K]; trivial.
- elim K. now symmetry.
- elim H. now symmetry.
Qed.

Lemma ord4_xlt_pinf_l : forall v : xreal, xlt (XInf false) v = false.
Proof. intros [|[|]|r]; reflexivity. Qed.

Section Order4.
Variable prec emax : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.
Context {prec_lt_emax_ : BinarySingleNaN.Prec_lt_emax prec emax}.

Notation float := (binary_float prec emax).
Notation xv := (@xval prec emax).
Notation flt := (IeeeOperations.lt prec emax).
Notation fle := (IeeeOperations.le prec emax).
Notation feq := (IeeeOperations.eq prec emax).
Notation pinf := (IeeeOperations.pinf prec emax).
Notation pzero := (IeeeOperations.pzero prec emax).
Notation unord := (IeeeUpwardOperations.unord prec emax).
Notation Om := (omega prec emax).
Notation canonical := (UpwardKReal.canonical_k (3 - emax - prec) prec).

(* For two canonical lists of four limbs, the comparison of the limbs is that of the values. *)
Lemma ord4_lex_real :
  forall z0 z1 z2 z3 w0 w1 w2 w3 : R,
  canonical [z0; z1; z2; z3] -> canonical [w0; w1; w2; w3] ->
  lex4 Rlt_bool Req_bool z0 w0 z1 w1 z2 w2 (Rlt_bool z3 w3) =
    Rlt_bool (UpwardKReal.lsum [z0; z1; z2; z3]) (UpwardKReal.lsum [w0; w1; w2; w3]) /\
  lex4 Rlt_bool Req_bool z0 w0 z1 w1 z2 w2 (Rle_bool z3 w3) =
    Rle_bool (UpwardKReal.lsum [z0; z1; z2; z3]) (UpwardKReal.lsum [w0; w1; w2; w3]).
Proof.
assert (LT : forall z0 z1 z2 z3 w0 w1 w2 w3 : R,
             canonical [z0; z1; z2; z3] -> canonical [w0; w1; w2; w3] ->
             lex4 Rlt_bool Req_bool z0 w0 z1 w1 z2 w2 (Rlt_bool z3 w3) =
             Rlt_bool (UpwardKReal.lsum [z0; z1; z2; z3]) (UpwardKReal.lsum [w0; w1; w2; w3])).
{ intros z0 z1 z2 z3 w0 w1 w2 w3 Cz Cw. apply eq_true_iff_eq.
  assert (I := UpwardKRealInvariant.lexlt_iff (3 - emax - prec) prec _ _ Cz Cw eq_refl).
  split; intros K.
  - apply ord4_rlt_iff. apply I. apply ord4_lexb_iff. exact K.
  - apply ord4_lexb_iff. apply I. apply ord4_rlt_iff. exact K. }
intros z0 z1 z2 z3 w0 w1 w2 w3 Cz Cw. split; [exact (LT _ _ _ _ _ _ _ _ Cz Cw)|].
rewrite ord4_lexb_le, (LT _ _ _ _ _ _ _ _ Cw Cz). apply ord4_negb_rlt.
Qed.

(** * Bounds *)

Lemma ord4_xval_zero : forall a : float, zero a -> xv a = XFin 0.
Proof.
intros a Z. rewrite (upward_xval_finite prec emax a (upwardk_zero_finite prec emax a Z)).
rewrite (upwardk_zero_val prec emax a Z). reflexivity.
Qed.

(* The limbs and the value of a bound: an upper expansion, all finite, its limbs a canonical list;
   or +inf, then zeros, of value +inf. *)
Lemma ord4_bound_x :
  forall h a b c : float, upward_bound_k [h; a; b; c] ->
  (canonical [val h; val a; val b; val c] /\
   xv h = XFin (val h) /\ xv a = XFin (val a) /\ xv b = XFin (val b) /\ xv c = XFin (val c) /\
   xval_k [h; a; b; c] = XFin (UpwardKReal.lsum [val h; val a; val b; val c])) \/
  (xv h = XInf false /\ xv a = XFin 0 /\ xv b = XFin 0 /\ xv c = XFin 0 /\
   xval_k [h; a; b; c] = XInf false).
Proof.
intros h a b c B.
destruct (upward_bound_k_cases prec emax h [a; b; c] B) as [[U [E1 E2]]|[_ [Z [E1 E2]]]].
- left.
  destruct (upper_exp_finite prec emax h [a; b; c] U) as [_ Ft].
  assert (Fa : finite a) by exact (Forall_inv Ft).
  assert (Fb : finite b) by exact (Forall_inv (Forall_inv_tail Ft)).
  assert (Fc : finite c) by exact (Forall_inv (Forall_inv_tail (Forall_inv_tail Ft))).
  split; [exact (upper_exp_canonical prec emax _ U)|].
  split; [exact E2|split; [exact (upward_xval_finite prec emax a Fa)|]].
  split; [exact (upward_xval_finite prec emax b Fb)|split; [exact (upward_xval_finite prec emax c Fc)|]].
  rewrite E1, (val_k_lsum prec emax). reflexivity.
- right.
  assert (Za : zero a) by exact (Forall_inv Z).
  assert (Zb : zero b) by exact (Forall_inv (Forall_inv_tail Z)).
  assert (Zc : zero c) by exact (Forall_inv (Forall_inv_tail (Forall_inv_tail Z))).
  split; [exact E2|split; [exact (ord4_xval_zero a Za)|split; [exact (ord4_xval_zero b Zb)|]]].
  split; [exact (ord4_xval_zero c Zc)|exact E1].
Qed.

Lemma ord4_bound_xlane : forall (h : float) t, upward_bound_k (h :: t) -> xlane (xval_k (h :: t)).
Proof.
intros h t B. destruct (upward_bound_k_cases prec emax h t B) as [[_ [E1 _]]|[_ [_ [E1 _]]]];
  rewrite E1; [right; eexists; reflexivity|left; reflexivity].
Qed.

(* A select of two bounds by one mask for the four limbs is a bound, of the selected value. *)
Lemma ord4_sel_bound :
  forall (g : bool) (h1 a1 b1 c1 h2 a2 b2 c2 : float),
  upward_bound_k [h1; a1; b1; c1] -> upward_bound_k [h2; a2; b2; c2] ->
  upward_bound_k [if g then h1 else h2; if g then a1 else a2; if g then b1 else b2;
                  if g then c1 else c2] /\
  xval_k [if g then h1 else h2; if g then a1 else a2; if g then b1 else b2; if g then c1 else c2] =
    if g then xval_k [h1; a1; b1; c1] else xval_k [h2; a2; b2; c2].
Proof. intros [|] h1 a1 b1 c1 h2 a2 b2 c2 B1 B2; cbv iota; (split; [assumption|reflexivity]). Qed.

(* (+0, +0, +0, +0) is a bound, of value 0. *)
Lemma ord4_zero_bound :
  upward_bound_k [pzero; pzero; pzero; pzero] /\ xval_k [pzero; pzero; pzero; pzero] = XFin 0.
Proof.
assert (Z : zero pzero) by exact (IeeeUpward2Facts.upward2_pzero_zero prec emax).
assert (Zs : Forall (fun a => zero a) [pzero; pzero; pzero])
  by (constructor; [exact Z|constructor; [exact Z|constructor; [exact Z|constructor]]]).
split.
- left. apply (upper_exp_zeros prec emax); [reflexivity|exact Zs].
- rewrite (xval_k_fin prec emax _ _ (upwardk_zero_finite prec emax _ Z)).
  rewrite (val_k_zeros prec emax [pzero; pzero; pzero; pzero]); [reflexivity|].
  constructor; [exact Z|exact Zs].
Qed.

(* The later limbs of the empty result of min and max. *)
Lemma ord4_pzeros : Forall (fun a => nan a \/ zero a) [pzero; pzero; pzero].
Proof.
assert (Z : zero pzero) by exact (IeeeUpward2Facts.upward2_pzero_zero prec emax).
constructor; [right; exact Z|constructor; [right; exact Z|constructor; [right; exact Z|constructor]]].
Qed.

(** * The comparisons of bounds *)

(* The lexicographic comparison of two bounds is the comparison of their values. *)
Lemma ord4_xlex :
  forall h1 a1 b1 c1 h2 a2 b2 c2 : float,
  upward_bound_k [h1; a1; b1; c1] -> upward_bound_k [h2; a2; b2; c2] ->
  lex4 xlt xeq (xv h1) (xv h2) (xv a1) (xv a2) (xv b1) (xv b2) (xlt (xv c1) (xv c2)) =
    xlt (xval_k [h1; a1; b1; c1]) (xval_k [h2; a2; b2; c2]) /\
  lex4 xlt xeq (xv h1) (xv h2) (xv a1) (xv a2) (xv b1) (xv b2) (xle (xv c1) (xv c2)) =
    xle (xval_k [h1; a1; b1; c1]) (xval_k [h2; a2; b2; c2]).
Proof.
intros h1 a1 b1 c1 h2 a2 b2 c2 B1 B2.
assert (L0 : Rlt_bool 0 0 = false) by (apply Rlt_bool_false; apply Rle_refl).
assert (Q0 : Req_bool 0 0 = true) by (apply Req_bool_true; reflexivity).
assert (E0 : Rle_bool 0 0 = true) by (apply Rle_bool_true; apply Rle_refl).
destruct (ord4_bound_x h1 a1 b1 c1 B1)
  as [[C1 [Eh1 [Ea1 [Eb1 [Ec1 V1]]]]]|[Eh1 [Ea1 [Eb1 [Ec1 V1]]]]];
  destruct (ord4_bound_x h2 a2 b2 c2 B2)
  as [[C2 [Eh2 [Ea2 [Eb2 [Ec2 V2]]]]]|[Eh2 [Ea2 [Eb2 [Ec2 V2]]]]];
  rewrite Eh1, Ea1, Eb1, Ec1, V1, Eh2, Ea2, Eb2, Ec2, V2;
  cbn [xlt xle xeq negb andb orb Bool.eqb].
- (* two upper expansions: the order of canonical lists *)
  exact (ord4_lex_real _ _ _ _ _ _ _ _ C1 C2).
- (* a finite head below +inf *)
  split; reflexivity.
- (* +inf above a finite head *)
  split; reflexivity.
- (* two bounds +inf: equal heads, and zeros after them *)
  rewrite L0, Q0, E0. split; reflexivity.
Qed.

Lemma ord4_lex :
  forall h1 a1 b1 c1 h2 a2 b2 c2 : float,
  upward_bound_k [h1; a1; b1; c1] -> upward_bound_k [h2; a2; b2; c2] ->
  lex4 flt feq h1 h2 a1 a2 b1 b2 (flt c1 c2) =
    xlt (xval_k [h1; a1; b1; c1]) (xval_k [h2; a2; b2; c2]) /\
  lex4 flt feq h1 h2 a1 a2 b1 b2 (fle c1 c2) =
    xle (xval_k [h1; a1; b1; c1]) (xval_k [h2; a2; b2; c2]).
Proof.
intros h1 a1 b1 c1 h2 a2 b2 c2 B1 B2.
rewrite !(lt_xval prec emax), !(eq_xval prec emax), !(le_xval prec emax).
exact (ord4_xlex h1 a1 b1 c1 h2 a2 b2 c2 B1 B2).
Qed.

(* A head is +inf, or below +inf, exactly when its bound is. *)
Lemma ord4_head_inf :
  forall (h : float) t, upward_bound_k (h :: t) ->
  feq h pinf = xeq (xval_k (h :: t)) (XInf false) /\ flt h pinf = xlt (xval_k (h :: t)) (XInf false).
Proof.
intros h t B. rewrite (eq_xval prec emax), (lt_xval prec emax). change (xv pinf) with (XInf false).
destruct (upward_bound_k_cases prec emax h t B) as [[_ [E1 E2]]|[_ [_ [E1 E2]]]]; rewrite E1, E2;
  split; reflexivity.
Qed.

(* A head is above 0 exactly when its bound is. *)
Lemma ord4_head_pos :
  forall (h : float) t, upward_bound_k (h :: t) -> flt pzero h = xlt (XFin 0) (xval_k (h :: t)).
Proof.
intros h t B. rewrite (lt_xval prec emax). change (xv pzero) with (XFin 0).
destruct (upward_bound_k_cases prec emax h t B) as [[U [E1 E2]]|[_ [_ [E1 E2]]]];
  rewrite E1, E2; [|reflexivity].
cbn [xlt]. destruct (upper_exp_sign prec emax h t U) as [[S1 S2] _].
destruct (Rlt_bool_spec 0 (val h)) as [A|A];
  destruct (Rlt_bool_spec 0 (val_k (h :: t))) as [C|C]; trivial.
- apply S2 in C. lra.
- apply S1 in A. lra.
Qed.

Lemma ord4_flt_pinf_l : forall a : float, flt pinf a = false.
Proof.
intros a. rewrite (lt_xval prec emax). change (xv pinf) with (XInf false). apply ord4_xlt_pinf_l.
Qed.

(** * Comparisons with a NaN *)

Lemma ord4_flt_nan_l : forall a b : float, nan a -> flt a b = false.
Proof.
intros a b N. rewrite (lt_xval prec emax), (proj2 (upward_xval_nan prec emax a) N). reflexivity.
Qed.

Lemma ord4_flt_nan_r : forall a b : float, nan b -> flt a b = false.
Proof.
intros a b N. rewrite (lt_xval prec emax), (proj2 (upward_xval_nan prec emax b) N).
apply upward_xlt_nan_r.
Qed.

Lemma ord4_feq_nan_l : forall a b : float, nan a -> feq a b = false.
Proof.
intros a b N. rewrite (eq_xval prec emax), (proj2 (upward_xval_nan prec emax a) N). reflexivity.
Qed.

(* A lexicographic comparison whose first limbs include a NaN is false: the first limbs are
   neither less nor equal. *)
Lemma ord4_lex_nan :
  forall (a b : float) (c : bool), nan a \/ nan b -> orb (flt a b) (andb (feq a b) c) = false.
Proof.
intros a b c N. rewrite (lt_xval prec emax), (eq_xval prec emax).
destruct N as [N|N]; rewrite (proj2 (upward_xval_nan prec emax _) N); [reflexivity|].
rewrite upward_xlt_nan_r, upward_xeq_nan_r. reflexivity.
Qed.

(** * States *)

Lemma ord4_states_cases :
  forall (xu xn yu yn : float) xus xns yus yns,
  upward_k (xu :: xus) (xn :: xns) -> upward_k (yu :: yus) (yn :: yns) ->
  (upward_empty_k (xu :: xus) (xn :: xns) \/ upward_empty_k (yu :: yus) (yn :: yns)) \/
  (upward_nonempty_k (xu :: xus) (xn :: xns) /\ upward_nonempty_k (yu :: yus) (yn :: yns)).
Proof. intros xu xn yu yn xus xns yus yns [E|N] [F|M]; tauto. Qed.

(* The tests of emptiness of min and max: unord of the heads of each lane. *)
Lemma ord4_unord :
  forall (xu xn yu yn : float) xus xns yus yns,
  (upward_empty_k (xu :: xus) (xn :: xns) \/ upward_empty_k (yu :: yus) (yn :: yns) ->
   unord xu yu = true /\ unord xn yn = true) /\
  (upward_nonempty_k (xu :: xus) (xn :: xns) -> upward_nonempty_k (yu :: yus) (yn :: yns) ->
   unord xu yu = false /\ unord xn yn = false).
Proof.
intros xu xn yu yn xus xns yus yns. split.
- intros [EX|EY].
  + destruct (upward_empty_k_heads prec emax _ _ _ _ EX) as [Nu Nn].
    split; apply (unord_nan_l prec emax); assumption.
  + destruct (upward_empty_k_heads prec emax _ _ _ _ EY) as [Nu Nn].
    split; apply (unord_nan_r prec emax); assumption.
- intros NX NY.
  destruct (upward_nonempty_k_heads prec emax _ _ _ _ NX) as [Au An].
  destruct (upward_nonempty_k_heads prec emax _ _ _ _ NY) as [Bu Bn].
  split; apply (unord_not_nan prec emax); assumption.
Qed.

(** * The five conclusions of an exact kernel *)

(* A result whose members are those of [lo, hi] when the operands are nonempty: E stands for an
   empty operand, N for nonempty operands, A for the image of the operands. *)
Lemma ord4_exact_core :
  forall (A : R -> Prop) (E N : Prop) (zu zn : float) (zus zns : list float) (lo hi : xreal),
  E \/ N -> (N -> exists z : R, A z) ->
  (E -> upward_empty_k (zu :: zus) (zn :: zns)) ->
  (N -> upward_bound_k (zu :: zus) /\ upward_bound_k (zn :: zns) /\
        xopp (xval_k (zn :: zns)) = lo /\ xval_k (zu :: zus) = hi /\
        forall z : R, A z <-> xmember lo hi z) ->
  upward_k (zu :: zus) (zn :: zns) /\
  (upward_empty_k (zu :: zus) (zn :: zns) <-> E) /\
  (N -> forall z : R, A z -> in_upward_k (zu :: zus) (zn :: zns) z) /\
  (N -> forall lo' hi' : xreal, range_lower A lo' -> range_upper A hi' ->
        xopp (xval_k (zn :: zns)) = lo' /\ xval_k (zu :: zus) = hi') /\
  (N -> upward_bounded_k (zu :: zus) (zn :: zns) -> forall z : R, A z -> Rabs z <= Om).
Proof.
intros A E N zu zn zus zns lo hi EN NA EZ NZ.
assert (MZ : N -> upward_nonempty_k (zu :: zus) (zn :: zns) /\
                  forall z : R, A z <-> in_upward_k (zu :: zus) (zn :: zns) z).
{ intros HN. destruct (NZ HN) as [Bu [Bn [El [Eu Rm]]]].
  assert (S : forall z : R, A z <-> in_upward_k (zu :: zus) (zn :: zns) z)
    by (intros z; unfold in_upward_k; rewrite El, Eu; exact (Rm z)).
  split; [|exact S].
  destruct (NA HN) as [m Hm].
  split; [exact Bu|split; [exact Bn|]].
  exact (upward_xmember_xnonempty (xopp (xval_k (zn :: zns))) (xval_k (zu :: zus)) m
           (proj1 (S m) Hm)). }
split; [|split; [|split; [|split]]].
- destruct EN as [HE|HN]; [left; exact (EZ HE)|right; exact (proj1 (MZ HN))].
- split; [|exact EZ]. intros K. destruct EN as [HE|HN]; [exact HE|].
  elim (upward_empty_not_nonempty_k prec emax _ _ _ _ K (proj1 (MZ HN))).
- intros HN z Hz. exact (proj1 (proj2 (MZ HN) z) Hz).
- intros HN lo' hi' L H.
  exact (upward_k_bounds_of prec emax A zu zn zus zns (proj1 (MZ HN)) (proj2 (MZ HN)) lo' hi' L H).
- intros HN BZ z Hz.
  assert (CZ : upward_k (zu :: zus) (zn :: zns)) by (right; exact (proj1 (MZ HN))).
  exact (upward_k_bounded_members prec emax _ _ _ _ CZ BZ z (proj1 (proj2 (MZ HN) z) Hz)).
Qed.

(* The statement of an exact kernel of one operand, f its function. *)
Lemma ord4_unary_exact :
  forall (f : R -> R) (xu xn zu zn : float) (xus xns zus zns : list float) (lo hi : xreal),
  upward_k (xu :: xus) (xn :: xns) ->
  (upward_empty_k (xu :: xus) (xn :: xns) -> upward_empty_k (zu :: zus) (zn :: zns)) ->
  (upward_nonempty_k (xu :: xus) (xn :: xns) ->
   upward_bound_k (zu :: zus) /\ upward_bound_k (zn :: zns) /\
   xopp (xval_k (zn :: zns)) = lo /\ xval_k (zu :: zus) = hi /\
   forall z : R, range_1 f (in_upward_k (xu :: xus) (xn :: xns)) z <-> xmember lo hi z) ->
  (upward_bounded_k (xu :: xus) (xn :: xns) -> upward_bounded_k (zu :: zus) (zn :: zns)) ->
  upward_k (zu :: zus) (zn :: zns) /\
  (upward_empty_k (zu :: zus) (zn :: zns) <-> upward_empty_k (xu :: xus) (xn :: xns)) /\
  (forall x : R, in_upward_k (xu :: xus) (xn :: xns) x -> in_upward_k (zu :: zus) (zn :: zns) (f x)) /\
  (upward_nonempty_k (xu :: xus) (xn :: xns) ->
   forall lo hi : xreal,
   range_lower (range_1 f (in_upward_k (xu :: xus) (xn :: xns))) lo ->
   range_upper (range_1 f (in_upward_k (xu :: xus) (xn :: xns))) hi ->
   xopp (xval_k (zn :: zns)) = lo /\ xval_k (zu :: zus) = hi) /\
  (upward_bounded_k (xu :: xus) (xn :: xns) ->
   (upward_bounded_k (zu :: zus) (zn :: zns) <->
    forall z : R, range_1 f (in_upward_k (xu :: xus) (xn :: xns)) z -> Rabs z <= Om)).
Proof.
intros f xu xn zu zn xus xns zus zns lo hi CX EZ NZ BZ.
assert (NA : upward_nonempty_k (xu :: xus) (xn :: xns) ->
             exists z : R, range_1 f (in_upward_k (xu :: xus) (xn :: xns)) z).
{ intros NX. destruct (upward_nonempty_k_member prec emax _ _ _ _ NX) as [m Hm].
  exists (f m), m. split; [exact Hm|reflexivity]. }
destruct (ord4_exact_core (range_1 f (in_upward_k (xu :: xus) (xn :: xns)))
            (upward_empty_k (xu :: xus) (xn :: xns)) (upward_nonempty_k (xu :: xus) (xn :: xns))
            zu zn zus zns lo hi CX NA EZ NZ) as [I1 [I2 [I3 [I4 I5]]]].
split; [exact I1|split; [exact I2|split; [|split; [exact I4|]]]].
- intros x Hx. destruct CX as [EX|NX].
  + elim (upward_empty_k_no_member prec emax _ _ _ _ x EX Hx).
  + apply (I3 NX). exists x. split; [exact Hx|reflexivity].
- intros BX. assert (NX := upward_k_bounded_nonempty prec emax _ _ _ _ CX BX).
  split; [exact (I5 NX)|intros _; exact (BZ BX)].
Qed.

(* The statement of an exact kernel of two operands, f its function. *)
Lemma ord4_binary_exact :
  forall (f : R -> R -> R) (xu xn yu yn zu zn : float) (xus xns yus yns zus zns : list float)
         (lo hi : xreal),
  upward_k (xu :: xus) (xn :: xns) -> upward_k (yu :: yus) (yn :: yns) ->
  (upward_empty_k (xu :: xus) (xn :: xns) \/ upward_empty_k (yu :: yus) (yn :: yns) ->
   upward_empty_k (zu :: zus) (zn :: zns)) ->
  (upward_nonempty_k (xu :: xus) (xn :: xns) -> upward_nonempty_k (yu :: yus) (yn :: yns) ->
   upward_bound_k (zu :: zus) /\ upward_bound_k (zn :: zns) /\
   xopp (xval_k (zn :: zns)) = lo /\ xval_k (zu :: zus) = hi /\
   forall z : R,
   range_2 f (in_upward_k (xu :: xus) (xn :: xns)) (in_upward_k (yu :: yus) (yn :: yns)) z <->
   xmember lo hi z) ->
  (upward_bounded_k (xu :: xus) (xn :: xns) -> upward_bounded_k (yu :: yus) (yn :: yns) ->
   upward_bounded_k (zu :: zus) (zn :: zns)) ->
  upward_k (zu :: zus) (zn :: zns) /\
  (upward_empty_k (zu :: zus) (zn :: zns) <->
   upward_empty_k (xu :: xus) (xn :: xns) \/ upward_empty_k (yu :: yus) (yn :: yns)) /\
  (forall x y : R, in_upward_k (xu :: xus) (xn :: xns) x -> in_upward_k (yu :: yus) (yn :: yns) y ->
   in_upward_k (zu :: zus) (zn :: zns) (f x y)) /\
  (upward_nonempty_k (xu :: xus) (xn :: xns) -> upward_nonempty_k (yu :: yus) (yn :: yns) ->
   forall lo hi : xreal,
   range_lower (range_2 f (in_upward_k (xu :: xus) (xn :: xns))
                          (in_upward_k (yu :: yus) (yn :: yns))) lo ->
   range_upper (range_2 f (in_upward_k (xu :: xus) (xn :: xns))
                          (in_upward_k (yu :: yus) (yn :: yns))) hi ->
   xopp (xval_k (zn :: zns)) = lo /\ xval_k (zu :: zus) = hi) /\
  (upward_bounded_k (xu :: xus) (xn :: xns) -> upward_bounded_k (yu :: yus) (yn :: yns) ->
   (upward_bounded_k (zu :: zus) (zn :: zns) <->
    forall z : R,
    range_2 f (in_upward_k (xu :: xus) (xn :: xns)) (in_upward_k (yu :: yus) (yn :: yns)) z ->
    Rabs z <= Om)).
Proof.
intros f xu xn yu yn zu zn xus xns yus yns zus zns lo hi CX CY EZ NZ BZ.
assert (NA : upward_nonempty_k (xu :: xus) (xn :: xns) /\ upward_nonempty_k (yu :: yus) (yn :: yns) ->
             exists z : R,
             range_2 f (in_upward_k (xu :: xus) (xn :: xns)) (in_upward_k (yu :: yus) (yn :: yns)) z).
{ intros [NX NY].
  destruct (upward_nonempty_k_member prec emax _ _ _ _ NX) as [m Hm].
  destruct (upward_nonempty_k_member prec emax _ _ _ _ NY) as [p Hp].
  exists (f m p), m, p. split; [exact Hm|split; [exact Hp|reflexivity]]. }
destruct (ord4_exact_core
            (range_2 f (in_upward_k (xu :: xus) (xn :: xns)) (in_upward_k (yu :: yus) (yn :: yns)))
            (upward_empty_k (xu :: xus) (xn :: xns) \/ upward_empty_k (yu :: yus) (yn :: yns))
            (upward_nonempty_k (xu :: xus) (xn :: xns) /\ upward_nonempty_k (yu :: yus) (yn :: yns))
            zu zn zus zns lo hi
            (ord4_states_cases _ _ _ _ _ _ _ _ CX CY) NA EZ
            (fun H => NZ (proj1 H) (proj2 H))) as [I1 [I2 [I3 [I4 I5]]]].
split; [exact I1|split; [exact I2|split; [|split]]].
- intros x y Hx Hy. destruct CX as [EX|NX].
  + elim (upward_empty_k_no_member prec emax _ _ _ _ x EX Hx).
  + destruct CY as [EY|NY]; [elim (upward_empty_k_no_member prec emax _ _ _ _ y EY Hy)|].
    apply (I3 (conj NX NY)). exists x, y. split; [exact Hx|split; [exact Hy|reflexivity]].
- intros NX NY. exact (I4 (conj NX NY)).
- intros BX BY.
  assert (NX := upward_k_bounded_nonempty prec emax _ _ _ _ CX BX).
  assert (NY := upward_k_bounded_nonempty prec emax _ _ _ _ CY BY).
  split; [exact (I5 (conj NX NY))|intros _; exact (BZ BX BY)].
Qed.

(** * The lanes of abs *)

(* Lane 0 the greater of the bounds U and N, lane 1 the lesser raised to (0, 0, 0, 0) when it is
   above 0: the bounds of [mig, mag], max(U, N) and min(U, N, 0). *)
Lemma ord4_abs_lanes :
  forall u0 u1 u2 u3 n0 n1 n2 n3 : float,
  upward_bound_k [u0; u1; u2; u3] -> upward_bound_k [n0; n1; n2; n3] ->
  let cu := xlt (xval_k [u0; u1; u2; u3]) (xval_k [n0; n1; n2; n3]) in
  let cn := xlt (xval_k [n0; n1; n2; n3]) (xval_k [u0; u1; u2; u3]) in
  let g := flt pzero (if cn then n0 else u0) in
  upward_bound_k [if cu then n0 else u0; if cu then n1 else u1; if cu then n2 else u2;
                  if cu then n3 else u3] /\
  upward_bound_k [if g then pzero else (if cn then n0 else u0);
                  if g then pzero else (if cn then n1 else u1);
                  if g then pzero else (if cn then n2 else u2);
                  if g then pzero else (if cn then n3 else u3)] /\
  xopp (xval_k [if g then pzero else (if cn then n0 else u0);
                if g then pzero else (if cn then n1 else u1);
                if g then pzero else (if cn then n2 else u2);
                if g then pzero else (if cn then n3 else u3)]) =
    xopp (xmin (xmin (xval_k [u0; u1; u2; u3]) (xval_k [n0; n1; n2; n3])) (XFin 0)) /\
  xval_k [if cu then n0 else u0; if cu then n1 else u1; if cu then n2 else u2;
          if cu then n3 else u3] =
    xmax (xval_k [u0; u1; u2; u3]) (xval_k [n0; n1; n2; n3]).
Proof.
intros u0 u1 u2 u3 n0 n1 n2 n3 Bu Bn cu cn g.
destruct ord4_zero_bound as [BZ VZ].
destruct (ord4_sel_bound cu n0 n1 n2 n3 u0 u1 u2 u3 Bn Bu) as [B0 V0].
destruct (ord4_sel_bound cn n0 n1 n2 n3 u0 u1 u2 u3 Bn Bu) as [B1 V1].
assert (G : g = xlt (XFin 0) (xval_k [if cn then n0 else u0; if cn then n1 else u1;
                                      if cn then n2 else u2; if cn then n3 else u3]))
  by exact (ord4_head_pos _ _ B1).
destruct (ord4_sel_bound g pzero pzero pzero pzero _ _ _ _ BZ B1) as [B2 V2].
split; [exact B0|split; [exact B2|split]].
- rewrite V2, G, V1, VZ. reflexivity.
- rewrite V0. reflexivity.
Qed.

Variable nan_opp : float -> {x : float | is_nan prec emax x = true}.
Notation fneg := (IeeeOperations.neg prec emax nan_opp).

(* The lexicographic comparison of the negated limbs of two bounds is the comparison of the
   negated values: that of the lower bounds a = -(n0 + n1 + n2 + n3). *)
Lemma ord4_lex_neg :
  forall h1 a1 b1 c1 h2 a2 b2 c2 : float,
  upward_bound_k [h1; a1; b1; c1] -> upward_bound_k [h2; a2; b2; c2] ->
  lex4 flt feq (fneg h1) (fneg h2) (fneg a1) (fneg a2) (fneg b1) (fneg b2) (flt (fneg c1) (fneg c2)) =
    xlt (xopp (xval_k [h1; a1; b1; c1])) (xopp (xval_k [h2; a2; b2; c2])) /\
  lex4 flt feq (fneg h1) (fneg h2) (fneg a1) (fneg a2) (fneg b1) (fneg b2) (fle (fneg c1) (fneg c2)) =
    xle (xopp (xval_k [h1; a1; b1; c1])) (xopp (xval_k [h2; a2; b2; c2])).
Proof.
intros h1 a1 b1 c1 h2 a2 b2 c2 B1 B2.
rewrite !(lt_xval prec emax), !(eq_xval prec emax), !(le_xval prec emax).
rewrite !(xval_neg prec emax nan_opp).
rewrite !upward_xlt_opp, !upward_xle_opp, !upward_xeq_opp.
rewrite (ord4_xeq_comm (xv h1) (xv h2)), (ord4_xeq_comm (xv a1) (xv a2)),
  (ord4_xeq_comm (xv b1) (xv b2)).
exact (ord4_xlex h2 a2 b2 c2 h1 a1 b1 c1 B2 B1).
Qed.

Lemma ord4_nan_neg : forall a : float, nan a -> nan (fneg a).
Proof.
intros a N. apply (proj1 (upward_xval_nan prec emax _)).
rewrite (xval_neg prec emax nan_opp), (proj2 (upward_xval_nan prec emax a) N). reflexivity.
Qed.

End Order4.

(** * The generated statements *)

(* A member of an empty state would be a contradiction. *)
Local Ltac no_member4 :=
  match goal with
  | E : upward_empty_k ?a ?b, H : in_upward_k ?a ?b _ |- _ =>
      exfalso; exact (upward_empty_k_no_member _ _ _ _ _ _ _ E H)
  end.

(* The finite limbs of a select of finite limbs. *)
Local Ltac finite_sel :=
  repeat match goal with |- finite (if ?c then _ else _) => destruct c end;
  first [assumption|reflexivity].

Theorem upward_abs_4_correct : upward_abs_4_spec.
Proof.
intros prec emax Hp He xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 CX.
unfold Upward4Model.upward_abs_4, Ulet.ulet. cbv beta iota zeta.
rewrite !(ord4_flt_pinf_l prec emax). cbv iota.
apply (ord4_unary_exact prec emax (fun x : R => Rabs x) xu0 xn0 _ _ [xu1; xu2; xu3] [xn1; xn2; xn3]
         _ _
         (xopp (xmin (xmin (xval_k [xu0; xu1; xu2; xu3]) (xval_k [xn0; xn1; xn2; xn3])) (XFin 0)))
         (xmax (xval_k [xu0; xu1; xu2; xu3]) (xval_k [xn0; xn1; xn2; xn3])) CX).
- (* the empty set: every comparison false, so lane 1 takes the NaN head of lane 0 *)
  intros E. assert (E' := E). destruct E' as [Nu [Nn [Lu _]]].
  rewrite (ord4_lex_nan prec emax xu0 xn0 _ (or_introl Nu)),
    (ord4_lex_nan prec emax xn0 xu0 _ (or_introl Nn)).
  cbv iota. rewrite (ord4_flt_nan_r prec emax _ xu0 Nu). cbv iota.
  split; [exact Nu|split; [exact Nu|split; exact Lu]].
- (* [mig, mag] *)
  intros NX. assert (NX' := NX). destruct NX' as [Bu [Bn _]].
  rewrite (proj1 (ord4_lex prec emax xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 Bu Bn)),
    (proj1 (ord4_lex prec emax xn0 xn1 xn2 xn3 xu0 xu1 xu2 xu3 Bn Bu)).
  pose proof (ord4_abs_lanes prec emax xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 Bu Bn) as H. cbv zeta in H.
  destruct H as [B0 [B1 [V1 V0]]].
  split; [exact B0|split; [exact B1|split; [exact V1|split; [exact V0|]]]].
  intros z.
  exact (xabs_set _ _ (ord4_bound_xlane prec emax _ _ Bu) (ord4_bound_xlane prec emax _ _ Bn) z).
- (* finite heads give finite heads *)
  intros [Fu Fn]. split; finite_sel.
Qed.

Theorem upward_min_4_correct : upward_min_4_spec.
Proof.
intros prec emax Hp He nan_opp nan_const xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3
  yu0 yu1 yu2 yu3 yn0 yn1 yn2 yn3 CX CY.
unfold Upward4Model.upward_min_4, Ulet.ulet. cbv beta iota zeta.
destruct (ord4_unord prec emax xu0 xn0 yu0 yn0 [xu1; xu2; xu3] [xn1; xn2; xn3]
            [yu1; yu2; yu3] [yn1; yn2; yn3]) as [UE UN].
apply (ord4_binary_exact prec emax (fun x y : R => Rmin x y) xu0 xn0 yu0 yn0 _ _
         [xu1; xu2; xu3] [xn1; xn2; xn3] [yu1; yu2; yu3] [yn1; yn2; yn3] _ _
         (xmin (xopp (xval_k [yn0; yn1; yn2; yn3])) (xopp (xval_k [xn0; xn1; xn2; xn3])))
         (xmin (xval_k [yu0; yu1; yu2; yu3]) (xval_k [xu0; xu1; xu2; xu3])) CX CY).
- (* an operand empty: the NaN constant, later limbs +0 *)
  intros E. destruct (UE E) as [K1 K2]. rewrite K1, K2. cbv iota.
  split; [apply cnan_nan|split; [apply cnan_nan|split; apply ord4_pzeros]].
- intros NX NY. destruct (UN NX NY) as [K1 K2]. rewrite K1, K2. cbv iota.
  assert (NX' := NX). destruct NX' as [Bxu [Bxn X]].
  assert (NY' := NY). destruct NY' as [Byu [Byn Y]].
  rewrite (proj1 (ord4_lex prec emax xu0 xu1 xu2 xu3 yu0 yu1 yu2 yu3 Bxu Byu)).
  rewrite (proj1 (ord4_lex_neg prec emax nan_opp xn0 xn1 xn2 xn3 yn0 yn1 yn2 yn3 Bxn Byn)).
  destruct (ord4_sel_bound prec emax
              (xlt (xval_k [xu0; xu1; xu2; xu3]) (xval_k [yu0; yu1; yu2; yu3]))
              xu0 xu1 xu2 xu3 yu0 yu1 yu2 yu3 Bxu Byu) as [B0 V0].
  destruct (ord4_sel_bound prec emax
              (xlt (xopp (xval_k [xn0; xn1; xn2; xn3])) (xopp (xval_k [yn0; yn1; yn2; yn3])))
              xn0 xn1 xn2 xn3 yn0 yn1 yn2 yn3 Bxn Byn) as [B1 V1].
  split; [exact B0|split; [exact B1|split; [|split]]].
  + rewrite V1. unfold xmin.
    destruct (xlt (xopp (xval_k [xn0; xn1; xn2; xn3])) (xopp (xval_k [yn0; yn1; yn2; yn3])));
      reflexivity.
  + rewrite V0. reflexivity.
  + intros z. exact (xmin_set _ _ _ _ X Y z).
- intros BX BY.
  destruct (UN (upward_k_bounded_nonempty prec emax _ _ _ _ CX BX)
               (upward_k_bounded_nonempty prec emax _ _ _ _ CY BY)) as [K1 K2].
  rewrite K1, K2. cbv iota. destruct BX as [Fxu Fxn]. destruct BY as [Fyu Fyn].
  split; finite_sel.
Qed.

Theorem upward_max_4_correct : upward_max_4_spec.
Proof.
intros prec emax Hp He nan_opp nan_const xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3
  yu0 yu1 yu2 yu3 yn0 yn1 yn2 yn3 CX CY.
unfold Upward4Model.upward_max_4, Ulet.ulet. cbv beta iota zeta.
destruct (ord4_unord prec emax xu0 xn0 yu0 yn0 [xu1; xu2; xu3] [xn1; xn2; xn3]
            [yu1; yu2; yu3] [yn1; yn2; yn3]) as [UE UN].
apply (ord4_binary_exact prec emax (fun x y : R => Rmax x y) xu0 xn0 yu0 yn0 _ _
         [xu1; xu2; xu3] [xn1; xn2; xn3] [yu1; yu2; yu3] [yn1; yn2; yn3] _ _
         (xmax (xopp (xval_k [xn0; xn1; xn2; xn3])) (xopp (xval_k [yn0; yn1; yn2; yn3])))
         (xmax (xval_k [xu0; xu1; xu2; xu3]) (xval_k [yu0; yu1; yu2; yu3])) CX CY).
- intros E. destruct (UE E) as [K1 K2]. rewrite K1, K2. cbv iota.
  split; [apply cnan_nan|split; [apply cnan_nan|split; apply ord4_pzeros]].
- intros NX NY. destruct (UN NX NY) as [K1 K2]. rewrite K1, K2. cbv iota.
  assert (NX' := NX). destruct NX' as [Bxu [Bxn X]].
  assert (NY' := NY). destruct NY' as [Byu [Byn Y]].
  rewrite (proj1 (ord4_lex prec emax xu0 xu1 xu2 xu3 yu0 yu1 yu2 yu3 Bxu Byu)).
  rewrite (proj1 (ord4_lex_neg prec emax nan_opp xn0 xn1 xn2 xn3 yn0 yn1 yn2 yn3 Bxn Byn)).
  destruct (ord4_sel_bound prec emax
              (xlt (xval_k [xu0; xu1; xu2; xu3]) (xval_k [yu0; yu1; yu2; yu3]))
              yu0 yu1 yu2 yu3 xu0 xu1 xu2 xu3 Byu Bxu) as [B0 V0].
  destruct (ord4_sel_bound prec emax
              (xlt (xopp (xval_k [xn0; xn1; xn2; xn3])) (xopp (xval_k [yn0; yn1; yn2; yn3])))
              yn0 yn1 yn2 yn3 xn0 xn1 xn2 xn3 Byn Bxn) as [B1 V1].
  split; [exact B0|split; [exact B1|split; [|split]]].
  + rewrite V1. unfold xmax.
    destruct (xlt (xopp (xval_k [xn0; xn1; xn2; xn3])) (xopp (xval_k [yn0; yn1; yn2; yn3])));
      reflexivity.
  + rewrite V0. reflexivity.
  + intros z. exact (xmax_set _ _ _ _ X Y z).
- intros BX BY.
  destruct (UN (upward_k_bounded_nonempty prec emax _ _ _ _ CX BX)
               (upward_k_bounded_nonempty prec emax _ _ _ _ CY BY)) as [K1 K2].
  rewrite K1, K2. cbv iota. destruct BX as [Fxu Fxn]. destruct BY as [Fyu Fyn].
  split; finite_sel.
Qed.

Theorem upward_common_4_correct : upward_common_4_spec.
Proof.
intros prec emax Hp He xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 CX. cbv zeta.
unfold Upward4Model.upward_common_4, Ulet.ulet. cbv beta iota zeta.
destruct CX as [EX|NX].
- (* the empty set: a NaN head, and no member *)
  rewrite (ord4_flt_nan_l prec emax xu0 _ (proj1 EX)). cbn [andb].
  split; [intros K; discriminate K|intros [[z Hz] _]]. no_member4.
- assert (NX' := NX). destruct NX' as [Bu [Bn X]].
  rewrite (proj2 (ord4_head_inf prec emax _ _ Bu)), (proj2 (ord4_head_inf prec emax _ _ Bn)).
  rewrite <- (upward_xlt_opp (XInf false) (xval_k [xn0; xn1; xn2; xn3])).
  change (xopp (XInf false)) with (XInf true).
  pose proof (xcommon_iff _ _ X) as C.
  pose proof (upward_nonempty_k_member prec emax _ _ _ _ NX) as M.
  unfold in_upward_k in *. tauto.
Qed.

Theorem upward_rel_less_4_correct : upward_rel_less_4_spec.
Proof.
intros prec emax Hp He nan_opp xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3
  yu0 yu1 yu2 yu3 yn0 yn1 yn2 yn3 CX CY. cbv zeta.
unfold Upward4Model.upward_rel_less_4, Ulet.ulet. cbv beta iota zeta.
destruct CX as [EX|NX]; destruct CY as [EY|NY].
- (* two empty sets: true, and both conditions hold with no member *)
  rewrite (unord_nan_l prec emax xu0 xu0 (proj1 EX)), (unord_nan_l prec emax yu0 yu0 (proj1 EY)).
  cbn [andb]. rewrite orb_true_r. split; intros _; [split|reflexivity]; intros t Ht; no_member4.
- (* x empty, y not: no member of x is below the members of y *)
  destruct (upward_nonempty_k_heads prec emax _ _ _ _ NY) as [Nyu _].
  rewrite (unord_nan_l prec emax xu0 xu0 (proj1 EX)), (unord_not_nan prec emax yu0 yu0 Nyu Nyu).
  rewrite (ord4_lex_nan prec emax xu0 yu0 _ (or_introl (proj1 EX))). cbn [andb orb].
  split; [intros K; discriminate K|intros [_ H]].
  destruct (upward_nonempty_k_member prec emax _ _ _ _ NY) as [w Hw].
  destruct (H w Hw) as [z [Hz _]]. no_member4.
- (* y empty, x not *)
  destruct (upward_nonempty_k_heads prec emax _ _ _ _ NX) as [Nxu _].
  rewrite (unord_not_nan prec emax xu0 xu0 Nxu Nxu), (unord_nan_l prec emax yu0 yu0 (proj1 EY)).
  rewrite (ord4_lex_nan prec emax xu0 yu0 _ (or_intror (proj1 EY))). cbn [andb orb].
  split; [intros K; discriminate K|intros [H _]].
  destruct (upward_nonempty_k_member prec emax _ _ _ _ NX) as [z Hz].
  destruct (H z Hz) as [w [Hw _]]. no_member4.
- (* two nonempty sets: b <= d and a <= c *)
  assert (NX' := NX). destruct NX' as [Bxu [Bxn X]].
  assert (NY' := NY). destruct NY' as [Byu [Byn Y]].
  destruct (upward_nonempty_k_heads prec emax _ _ _ _ NX) as [Nxu _].
  destruct (upward_nonempty_k_heads prec emax _ _ _ _ NY) as [Nyu _].
  rewrite (unord_not_nan prec emax xu0 xu0 Nxu Nxu), (unord_not_nan prec emax yu0 yu0 Nyu Nyu).
  rewrite (proj2 (ord4_lex prec emax xu0 xu1 xu2 xu3 yu0 yu1 yu2 yu3 Bxu Byu)).
  rewrite (proj2 (ord4_lex_neg prec emax nan_opp xn0 xn1 xn2 xn3 yn0 yn1 yn2 yn3 Bxn Byn)).
  rewrite andb_false_l, orb_false_r, andb_true_iff.
  pose proof (xless_upper_iff _ _ _ _ X Y) as U.
  pose proof (xless_lower_iff _ _ _ _ X Y) as L.
  unfold in_upward_k. tauto.
Qed.

Theorem upward_rel_strict_less_4_correct : upward_rel_strict_less_4_spec.
Proof.
intros prec emax Hp He nan_opp xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3
  yu0 yu1 yu2 yu3 yn0 yn1 yn2 yn3 CX CY. cbv zeta.
unfold Upward4Model.upward_rel_strict_less_4, Ulet.ulet. cbv beta iota zeta.
destruct CX as [EX|NX]; destruct CY as [EY|NY].
- rewrite (unord_nan_l prec emax xu0 xu0 (proj1 EX)), (unord_nan_l prec emax yu0 yu0 (proj1 EY)).
  cbn [andb]. rewrite orb_true_r. split; intros _; [split|reflexivity]; intros t Ht; no_member4.
- (* x empty, y not: the lower lane of x is a NaN *)
  destruct (upward_nonempty_k_heads prec emax _ _ _ _ NY) as [Nyu _].
  rewrite (unord_nan_l prec emax xu0 xu0 (proj1 EX)), (unord_not_nan prec emax yu0 yu0 Nyu Nyu).
  rewrite (ord4_lex_nan prec emax _ _ _
             (or_introl (ord4_nan_neg prec emax nan_opp xn0 (proj1 (proj2 EX))))).
  rewrite (ord4_feq_nan_l prec emax xn0 _ (proj1 (proj2 EX))). cbn [orb].
  rewrite !andb_false_r. cbn [orb].
  split; [intros K; discriminate K|intros [_ H]].
  destruct (upward_nonempty_k_member prec emax _ _ _ _ NY) as [w Hw].
  destruct (H w Hw) as [z [Hz _]]. no_member4.
- (* y empty, x not: the upper lane of y is a NaN *)
  destruct (upward_nonempty_k_heads prec emax _ _ _ _ NX) as [Nxu _].
  rewrite (unord_not_nan prec emax xu0 xu0 Nxu Nxu), (unord_nan_l prec emax yu0 yu0 (proj1 EY)).
  rewrite (ord4_lex_nan prec emax xu0 yu0 _ (or_intror (proj1 EY))).
  rewrite (ord4_feq_nan_l prec emax yu0 _ (proj1 EY)). cbn [andb orb].
  split; [intros K; discriminate K|intros [H _]].
  destruct (upward_nonempty_k_member prec emax _ _ _ _ NX) as [z Hz].
  destruct (H z Hz) as [w [Hw _]]. no_member4.
- (* two nonempty sets: (b < d or d = +inf) and (a < c or a = -inf) *)
  assert (NX' := NX). destruct NX' as [Bxu [Bxn X]].
  assert (NY' := NY). destruct NY' as [Byu [Byn Y]].
  destruct (upward_nonempty_k_heads prec emax _ _ _ _ NX) as [Nxu _].
  destruct (upward_nonempty_k_heads prec emax _ _ _ _ NY) as [Nyu _].
  rewrite (unord_not_nan prec emax xu0 xu0 Nxu Nxu), (unord_not_nan prec emax yu0 yu0 Nyu Nyu).
  rewrite (proj1 (ord4_lex prec emax xu0 xu1 xu2 xu3 yu0 yu1 yu2 yu3 Bxu Byu)).
  rewrite (proj1 (ord4_lex_neg prec emax nan_opp xn0 xn1 xn2 xn3 yn0 yn1 yn2 yn3 Bxn Byn)).
  rewrite (proj1 (ord4_head_inf prec emax _ _ Byu)), (proj1 (ord4_head_inf prec emax _ _ Bxn)).
  rewrite <- (upward_xeq_opp_ninf (xval_k [xn0; xn1; xn2; xn3])).
  rewrite andb_false_l, orb_false_r, andb_true_iff.
  pose proof (xstrict_upper_iff _ _ _ _ X Y) as U.
  pose proof (xstrict_lower_iff _ _ _ _ X Y) as L.
  unfold in_upward_k. tauto.
Qed.
