(* Facts about the states of the round-up interval of k limbs in the IEEE model, on all values
   (docs/developer/design/upward-k.md, "The invariant" and "The vocabulary"), for the proofs of the
   four-limb kernels of kairn::upward::Interval<double, 4> (stage 1: I1, I2, I3 and I5').
   Written for lists of any length, as the vocabulary is (IeeeUpwardVocabularyK.v); the four-limb
   statements apply them to [u0; u1; u2; u3] and [n0; n1; n2; n3].

   What is here, for every precision and every emax:
   - upper expansions: the values of an upper expansion are a canonical list of the generic real
     model (upper_exp_canonical: UpwardKReal.canonical_k), so the theorems of
     UpwardKRealInvariant.v hold of them: the head is the value rounded up and within one gap
     of it (upper_exp_head), the later limbs sum to at most 0, the sign of the head is the sign
     of the value; and the value is in [-Omega, Omega] (upper_exp_range), so the head is the
     value rounded upward in the format with overflow (upper_exp_xru);
   - bounds: an upward_bound_k is an upper expansion or +infinity followed by zeros; its head is
     its value rounded upward (upward_bound_k_head), at least its value, and compares with zero
     as its value does (upward_bound_k_sign);
   - states: the empty set has NaN heads and no member; a nonempty state has heads that are not
     NaN, a member, and its bounds are those of every set with its members
     (upward_k_bounds_of); its heads are a nonempty state of one limb whose bounds are the
     roundings of its bounds (upward_k_heads); with finite heads its bounds are upper
     expansions and every member is within Omega (upward_k_bounded_members);
   - the four conclusions of stage 1 (upwardk_arith_facts: I1 a state, I2 empty exactly when an
     operand is, I3 every member of the exact range a member, I5' a bounded result has the
     exact range within Omega), from what a kernel computes, and its corollaries in the shapes
     of the generated statements (proofs/gen/Upward4Statements.v): two states and an operation
     of two real numbers (upwardk_binary_facts), a state and a number (upwardk_number_facts),
     one state and an operation of one real number (upwardk_unary_facts);
   - the exact ranges of -x and of x + t over lists (upwardk_range_neg, upwardk_range_add_num,
     upwardk_range_add_whole). *)
From Stdlib Require Import Reals ZArith List Lia Lra.
From Flocq Require Import Core Binary.
From Kairn Require Import IeeeBridge IeeeVocabulary IeeeOps IeeeDirected.
From Kairn Require Import IeeeIntervalVocabulary IeeeInterval1.
From Kairn Require Import IeeeUpwardVocabulary IeeeUpwardVocabulary2 IeeeUpwardVocabularyK.
From Kairn Require Import IeeeUpwardExact.
From Kairn Require Import UpwardKReal UpwardKRealInvariant.
From Kairn Require IeeeOperations IeeeUpwardRange IeeeUpward2Facts.
Import ListNotations.
Open Scope R_scope.

Section KFacts.
Variable prec emax : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.
Context {prec_lt_emax_ : BinarySingleNaN.Prec_lt_emax prec emax}.

Notation float := (binary_float prec emax).
Notation emin := (ieee_emin prec emax).
Notation fexp := (FLT_exp (3 - emax - prec) prec).
Notation format := (generic_format radix2 fexp).
Notation Om := (omega prec emax).
Notation pinf := (infinity prec emax false).
Notation canonical := (UpwardKReal.canonical_k (3 - emax - prec) prec).

(** * Limbs and values *)

Lemma upwardk_nan_not_finite : forall a : float, nan a -> ~ finite a.
Proof. intros [s|s|s pl K|s m e K] N F; unfold nan, finite in *; simpl in *; discriminate. Qed.

Lemma upwardk_zero_val : forall a : float, zero a -> val a = 0.
Proof. intros a [s E]. subst a. reflexivity. Qed.

Lemma upwardk_zero_finite : forall a : float, zero a -> finite a.
Proof. intros a [s E]. subst a. reflexivity. Qed.

Lemma val_k_nil : val_k (@nil float) = 0.
Proof. reflexivity. Qed.

Lemma val_k_cons : forall (a : float) l, val_k (a :: l) = val a + val_k l.
Proof. reflexivity. Qed.

Lemma val_k_lsum : forall l : list float, val_k l = lsum (map val l).
Proof. induction l as [|a l IH]; [reflexivity|]. rewrite val_k_cons, IH. reflexivity. Qed.

Lemma val_k_zeros : forall l : list float, Forall (fun a => zero a) l -> val_k l = 0.
Proof.
induction l as [|a l IH]; intros Z; [reflexivity|].
inversion Z as [|? ? Za Zl]; subst. rewrite val_k_cons, (upwardk_zero_val a Za), (IH Zl). ring.
Qed.

Lemma xval_k_fin : forall (h : float) t, finite h -> xval_k (h :: t) = XFin (val_k (h :: t)).
Proof. intros h t F. unfold finite in F. unfold xval_k. rewrite F. reflexivity. Qed.

Lemma xval_k_nan : forall (h : float) t, nan h -> xval_k (h :: t) = XNaN.
Proof.
intros h t N. unfold nan in N. unfold xval_k. rewrite (nan_not_finite prec emax h N), N.
reflexivity.
Qed.

Lemma xval_k_pinf : forall t : list float, xval_k (pinf :: t) = XInf false.
Proof. reflexivity. Qed.

(** * Upper expansions *)

Lemma upper_pairs_canonical :
  forall l : list float, Forall (fun a => finite a) l -> upper_pairs l -> canonical (map val l).
Proof.
induction l as [|h t IH]; intros F P.
- split; [constructor|exact I].
- inversion F as [|? ? Fh Ft]; subst.
  destruct t as [|l1 t'].
  + split; [constructor; [exact (b2r_format prec emax h)|constructor]|exact I].
  + destruct P as [[_ [_ [E _]]] Pt].
    destruct (IH Ft Pt) as [Fm Pm].
    split; [constructor; [exact (b2r_format prec emax h)|exact Fm]|].
    cbn [map] in Pm |- *. split; [|exact Pm].
    unfold Upward2RealSum.upper_normalized. symmetry. exact E.
Qed.

Lemma upper_exp_canonical : forall l : list float, upper_exp l -> canonical (map val l).
Proof.
intros [|h t] U; [elim U|]. destruct U as [F [P _]]. exact (upper_pairs_canonical _ F P).
Qed.

Lemma upper_exp_finite : forall (h : float) t, upper_exp (h :: t) -> finite h /\ Forall (fun a => finite a) t.
Proof. intros h t [F _]. inversion F; subst. now split. Qed.

(* The head is the value rounded up, within one gap of it; the later limbs sum to at most 0. *)
Lemma upper_exp_head :
  forall (h : float) t, upper_exp (h :: t) ->
  ru_real prec emax (val_k (h :: t)) = val h /\ val_k (h :: t) <= val h /\
  Ulp.pred radix2 fexp (val h) < val_k (h :: t) /\ val_k t <= 0.
Proof.
intros h t U. assert (C := upper_exp_canonical _ U). cbn [map] in C.
destruct (head_round (3 - emax - prec) prec (val h) (map val t) C) as [E [L1 [L2 L3]]].
rewrite !val_k_lsum. cbn [map].
split; [symmetry; exact E|split; [exact L1|split; [exact L2|exact L3]]].
Qed.

Lemma upper_exp_le_head : forall (h : float) t, upper_exp (h :: t) -> val_k (h :: t) <= val h.
Proof. intros h t U. exact (proj1 (proj2 (upper_exp_head h t U))). Qed.

(* The value of an upper expansion is in [-Omega, Omega]: below the head, and above the number
   of the format before it, which is -Omega or more unless the head is -Omega, whose later limbs
   are zeros. *)
Lemma upper_exp_range : forall (h : float) t, upper_exp (h :: t) -> - Om <= val_k (h :: t) <= Om.
Proof.
intros h t U. destruct (upper_exp_head h t U) as [_ [B2 [B1 _]]].
assert (O : - Om <= val h <= Om) by exact (b2r_Omega prec emax h).
destruct O as [O1 O2]. unfold val in *.
split; [|lra].
destruct (Req_dec (B2R prec emax h) (- Om)) as [E|E].
- destruct U as [_ [_ K]]. rewrite val_k_cons, (val_k_zeros t).
  + unfold val. lra.
  + apply K. unfold val. rewrite E, Rabs_Ropp. apply Rabs_pos_eq.
    generalize (Omega_gt_0 prec emax). lra.
- assert (P : - Om <= Ulp.pred radix2 fexp (B2R prec emax h)).
  { apply pred_ge_gt; auto with typeclass_instances.
    - apply generic_format_opp. exact (format_Omega prec emax).
    - exact (b2r_format prec emax h).
    - lra. }
  lra.
Qed.

(* The head is the value rounded upward in the format with overflow. *)
Lemma upper_exp_xru :
  forall (h : float) t, upper_exp (h :: t) -> xru prec emax (XFin (val_k (h :: t))) = XFin (val h).
Proof.
intros h t U. rewrite (xru_in prec emax) by exact (upper_exp_range h t U).
f_equal. exact (proj1 (upper_exp_head h t U)).
Qed.

(* The head compares with zero as the value does. *)
Lemma upper_exp_sign :
  forall (h : float) t, upper_exp (h :: t) ->
  (val h <= 0 <-> val_k (h :: t) <= 0) /\ (val h < 0 <-> val_k (h :: t) < 0) /\
  (val h = 0 -> val_k (h :: t) = 0).
Proof.
intros h t U. assert (C := upper_exp_canonical _ U). cbn [map] in C.
rewrite val_k_lsum. cbn [map]. exact (head_sign (3 - emax - prec) prec (val h) (map val t) C).
Qed.

(* A finite head followed by zeros. *)
Lemma upper_exp_zeros :
  forall (h : float) t, finite h -> Forall (fun a => zero a) t -> upper_exp (h :: t).
Proof.
intros h t F Z. split; [|split].
- constructor; [exact F|]. eapply Forall_impl; [|exact Z]. exact upwardk_zero_finite.
- revert h F. induction t as [|a t IH]; intros h F; [exact I|].
  inversion Z as [|? ? Za Zt]; subst.
  split; [|apply IH; [exact Zt|exact (upwardk_zero_finite a Za)]].
  exact (IeeeUpward2Facts.upper_pair_zero prec emax h a F Za).
- intros _. exact Z.
Qed.

(** * Bounds *)

Lemma upward_bound_k_cases :
  forall (h : float) t, upward_bound_k (h :: t) ->
  (upper_exp (h :: t) /\ xval_k (h :: t) = XFin (val_k (h :: t)) /\ xval h = XFin (val h)) \/
  (h = pinf /\ Forall (fun a => zero a) t /\ xval_k (h :: t) = XInf false /\ xval h = XInf false).
Proof.
intros h t [U|[E Z]].
- left. destruct (upper_exp_finite h t U) as [F _].
  split; [exact U|split; [exact (xval_k_fin h t F)|exact (upward_xval_finite prec emax h F)]].
- right. subst h. split; [reflexivity|split; [exact Z|split; reflexivity]].
Qed.

Lemma upward_bound_k_not_nan : forall (h : float) t, upward_bound_k (h :: t) -> ~ nan h.
Proof.
intros h t [U|[E _]] N.
- exact (upwardk_nan_not_finite h N (proj1 (upper_exp_finite h t U))).
- subst h. discriminate N.
Qed.

Lemma upward_bound_k_finite :
  forall (h : float) t, upward_bound_k (h :: t) -> finite h -> upper_exp (h :: t).
Proof. intros h t [U|[E _]] F; [exact U|]. subst h. discriminate F. Qed.

Lemma upward_bound_k_inf :
  forall t : list float, Forall (fun a => zero a) t -> upward_bound_k (pinf :: t).
Proof. intros t Z. right. split; [reflexivity|exact Z]. Qed.

(* The head of a bound is its value rounded upward. *)
Lemma upward_bound_k_head :
  forall (h : float) t, upward_bound_k (h :: t) -> xval h = xru prec emax (xval_k (h :: t)).
Proof.
intros h t B. destruct (upward_bound_k_cases h t B) as [[U [E1 E2]]|[_ [_ [E1 E2]]]].
- rewrite E1, E2. symmetry. exact (upper_exp_xru h t U).
- rewrite E1, E2. reflexivity.
Qed.

Lemma upward_bound_k_head_le :
  forall (h : float) t, upward_bound_k (h :: t) -> xle (xval_k (h :: t)) (xval h) = true.
Proof.
intros h t B. destruct (upward_bound_k_cases h t B) as [[U [E1 E2]]|[_ [_ [E1 E2]]]].
- rewrite E1, E2. apply IeeeUpward2Facts.upward2_xle_fin. exact (upper_exp_le_head h t U).
- rewrite E1, E2. reflexivity.
Qed.

Lemma upward_bound_k_gt_ninf :
  forall (h : float) t, upward_bound_k (h :: t) ->
  xlt (XInf true) (xval h) = true /\ xlt (XInf true) (xval_k (h :: t)) = true.
Proof.
intros h t B.
destruct (upward_bound_k_cases h t B) as [[_ [E1 E2]]|[_ [_ [E1 E2]]]]; rewrite E1, E2;
  split; reflexivity.
Qed.

Lemma upward_bound_k_below :
  forall (h : float) t, upward_bound_k (h :: t) -> xlt (xopp (xval_k (h :: t))) (XInf false) = true.
Proof.
intros h t B.
destruct (upward_bound_k_cases h t B) as [[_ [E1 _]]|[_ [_ [E1 _]]]]; rewrite E1; reflexivity.
Qed.

(* The head compares with zero as the value does. *)
Lemma upward_bound_k_sign :
  forall (h : float) t, upward_bound_k (h :: t) ->
  xlt (xval h) (XFin 0) = xlt (xval_k (h :: t)) (XFin 0) /\
  xle (XFin 0) (xval h) = xle (XFin 0) (xval_k (h :: t)).
Proof.
intros h t B.
destruct (upward_bound_k_cases h t B) as [[U [E1 E2]]|[_ [_ [E1 E2]]]]; rewrite E1, E2;
  [|split; reflexivity].
destruct (upper_exp_sign h t U) as [[S1 S2] [[S3 S4] _]].
cbn [xlt xle]. split.
- destruct (Rlt_bool_spec (val h) 0) as [L|L];
    destruct (Rlt_bool_spec (val_k (h :: t)) 0) as [K|K]; trivial.
  + apply S3 in L. lra.
  + apply S4 in K. lra.
- destruct (Rle_bool_spec 0 (val h)) as [L|L];
    destruct (Rle_bool_spec 0 (val_k (h :: t))) as [K|K]; trivial.
  + apply S4 in K. lra.
  + apply S3 in L. lra.
Qed.

(** * States *)

Lemma upward_empty_k_heads :
  forall (u n : float) us ns, upward_empty_k (u :: us) (n :: ns) -> nan u /\ nan n.
Proof. intros u n us ns [Nu [Nn _]]. now split. Qed.

Lemma upward_nonempty_k_heads :
  forall (u n : float) us ns, upward_nonempty_k (u :: us) (n :: ns) -> ~ nan u /\ ~ nan n.
Proof.
intros u n us ns [Bu [Bn _]].
split; [exact (upward_bound_k_not_nan _ _ Bu)|exact (upward_bound_k_not_nan _ _ Bn)].
Qed.

Lemma upward_empty_not_nonempty_k :
  forall (u n : float) us ns,
  upward_empty_k (u :: us) (n :: ns) -> ~ upward_nonempty_k (u :: us) (n :: ns).
Proof.
intros u n us ns E N. exact (proj1 (upward_nonempty_k_heads _ _ _ _ N) (proj1 E)).
Qed.

(* A canonical state is empty exactly when its upper head is a NaN. *)
Lemma upward_k_empty_iff :
  forall (u n : float) us ns,
  upward_k (u :: us) (n :: ns) -> (upward_empty_k (u :: us) (n :: ns) <-> nan u).
Proof.
intros u n us ns [E|N]; split; intros K.
- exact (proj1 E).
- exact E.
- elim (upward_empty_not_nonempty_k _ _ _ _ K N).
- elim (proj1 (upward_nonempty_k_heads _ _ _ _ N) K).
Qed.

Lemma upward_empty_k_no_member :
  forall (u n : float) us ns (x : R),
  upward_empty_k (u :: us) (n :: ns) -> ~ in_upward_k (u :: us) (n :: ns) x.
Proof.
intros u n us ns x [_ [Nn _]] [K _].
rewrite (xval_k_nan n ns Nn) in K. discriminate K.
Qed.

Lemma in_upward_k_nonempty :
  forall (u n : float) us ns (x : R),
  upward_k (u :: us) (n :: ns) -> in_upward_k (u :: us) (n :: ns) x ->
  upward_nonempty_k (u :: us) (n :: ns).
Proof.
intros u n us ns x [E|N] K; [elim (upward_empty_k_no_member _ _ _ _ x E K)|exact N].
Qed.

Lemma upward_nonempty_k_member :
  forall (u n : float) us ns,
  upward_nonempty_k (u :: us) (n :: ns) -> exists x : R, in_upward_k (u :: us) (n :: ns) x.
Proof. intros u n us ns [_ [_ N]]. exact (xnonempty_member _ _ N). Qed.

(* A set with the members of a nonempty state has the bounds of the state. *)
Lemma upward_k_bounds_of :
  forall (A : R -> Prop) (u n : float) us ns, upward_nonempty_k (u :: us) (n :: ns) ->
  (forall z : R, A z <-> in_upward_k (u :: us) (n :: ns) z) ->
  forall lo hi : xreal, range_lower A lo -> range_upper A hi ->
  xopp (xval_k (n :: ns)) = lo /\ xval_k (u :: us) = hi.
Proof.
intros A u n us ns [_ [_ N]] E. exact (IeeeUpward2Facts.upward2_xbounds_of A _ _ N E).
Qed.

(* The heads of a nonempty state: the bounds rounded outward, and a nonempty state of one limb
   around the state. *)
Lemma upward_k_heads :
  forall (u n : float) us ns, upward_nonempty_k (u :: us) (n :: ns) ->
  xopp (xval n) = xrd prec emax (xopp (xval_k (n :: ns))) /\
  xval u = xru prec emax (xval_k (u :: us)) /\
  xle (xopp (xval n)) (xopp (xval_k (n :: ns))) = true /\
  xle (xval_k (u :: us)) (xval u) = true /\
  xnonempty (xopp (xval n)) (xval u).
Proof.
intros u n us ns [Bu [Bn N]].
assert (Hn : xopp (xval n) = xrd prec emax (xopp (xval_k (n :: ns)))).
{ rewrite (upward_bound_k_head n ns Bn). unfold xru. apply xopp_involutive. }
assert (Ln : xle (xopp (xval n)) (xopp (xval_k (n :: ns))) = true)
  by (rewrite upward_xle_opp; exact (upward_bound_k_head_le n ns Bn)).
assert (Lu := upward_bound_k_head_le u us Bu).
split; [exact Hn|split; [exact (upward_bound_k_head u us Bu)|split; [exact Ln|split; [exact Lu|]]]].
destruct N as [N1 [N2 N3]].
split; [|split].
- exact (xle_trans _ _ _ Ln (xle_trans _ _ _ N1 Lu)).
- change (XInf false) with (xopp (XInf true)). rewrite upward_xlt_opp.
  exact (proj1 (upward_bound_k_gt_ninf n ns Bn)).
- exact (proj1 (upward_bound_k_gt_ninf u us Bu)).
Qed.

(* A bounded state is nonempty, and its two bounds are upper expansions. *)
Lemma upward_k_bounded_nonempty :
  forall (u n : float) us ns,
  upward_k (u :: us) (n :: ns) -> upward_bounded_k (u :: us) (n :: ns) ->
  upward_nonempty_k (u :: us) (n :: ns).
Proof.
intros u n us ns [[Nu _]|K] [Fu _]; [|exact K].
elim (upwardk_nan_not_finite u Nu Fu).
Qed.

Lemma upward_k_bounded_exps :
  forall (u n : float) us ns,
  upward_k (u :: us) (n :: ns) -> upward_bounded_k (u :: us) (n :: ns) ->
  upper_exp (u :: us) /\ upper_exp (n :: ns).
Proof.
intros u n us ns C B.
destruct (upward_k_bounded_nonempty u n us ns C B) as [Bu [Bn _]]. destruct B as [Fu Fn].
split; now apply upward_bound_k_finite.
Qed.

(* The members of a bounded state are within Omega: its bounds are, since the later limbs sum
   to at most 0. *)
Lemma upward_k_bounded_members :
  forall (u n : float) us ns,
  upward_k (u :: us) (n :: ns) -> upward_bounded_k (u :: us) (n :: ns) ->
  forall x : R, in_upward_k (u :: us) (n :: ns) x -> Rabs x <= Om.
Proof.
intros u n us ns C B x [K1 K2].
destruct (upward_k_bounded_exps _ _ _ _ C B) as [Pu Pn]. destruct B as [Fu Fn].
rewrite (xval_k_fin _ _ Fu) in K2. rewrite (xval_k_fin _ _ Fn) in K1.
cbn [xopp xle] in K1, K2. apply Rle_bool_inv in K1. apply Rle_bool_inv in K2.
generalize (upper_exp_le_head _ _ Pu) (upper_exp_le_head _ _ Pn)
  (b2r_Omega prec emax u) (b2r_Omega prec emax n).
change (IeeeBridge.Omega prec emax) with Om. unfold val in *. intros P Q R S.
apply Rabs_le. lra.
Qed.

(** * The four conclusions of stage 1 *)

Theorem upwardk_arith_facts :
  forall (A : R -> Prop) (E N : Prop) (zu zn : float) (zus zns : list float) (lo hi : xreal),
  E \/ N ->
  (E -> forall z : R, ~ A z) ->
  (N -> exists z : R, A z) ->
  (E -> upward_empty_k (zu :: zus) (zn :: zns)) ->
  (N -> range_lower A lo /\ range_upper A hi /\
        upward_bound_k (zu :: zus) /\ upward_bound_k (zn :: zns) /\
        xle (xopp (xval_k (zn :: zns))) lo = true /\ xle hi (xval_k (zu :: zus)) = true) ->
  upward_k (zu :: zus) (zn :: zns) /\
  (upward_empty_k (zu :: zus) (zn :: zns) <-> E) /\
  (forall z : R, A z -> in_upward_k (zu :: zus) (zn :: zns) z) /\
  (upward_bounded_k (zu :: zus) (zn :: zns) -> forall z : R, A z -> Rabs z <= Om).
Proof.
intros A E N zu zn zus zns lo hi EN EA NA EZ NZ.
(* I3 *)
assert (I3 : forall z : R, A z -> in_upward_k (zu :: zus) (zn :: zns) z).
{ intros z Hz. destruct EN as [HE|HN]; [elim (EA HE z Hz)|].
  destruct (NZ HN) as [[L _] [[U _] [_ [_ [Kl Ku]]]]]. split.
  - exact (xle_trans _ _ _ Kl (L z Hz)).
  - exact (xle_trans _ _ _ (U z Hz) Ku). }
assert (NE : N -> upward_nonempty_k (zu :: zus) (zn :: zns)).
{ intros HN. destruct (NZ HN) as [_ [_ [Bu [Bn _]]]]. destruct (NA HN) as [z Hz].
  split; [exact Bu|split; [exact Bn|]]. exact (xmember_nonempty _ _ _ (I3 z Hz)). }
assert (I1 : upward_k (zu :: zus) (zn :: zns)).
{ destruct EN as [HE|HN]; [left; exact (EZ HE)|right; exact (NE HN)]. }
split; [exact I1|split; [|split; [exact I3|]]].
- (* I2 *)
  split; [|exact EZ].
  intros Z. destruct EN as [HE|HN]; [exact HE|].
  exfalso. exact (upward_empty_not_nonempty_k _ _ _ _ Z (NE HN)).
- (* I5' *)
  intros HB z Hz. exact (upward_k_bounded_members _ _ _ _ I1 HB z (I3 z Hz)).
Qed.

(** * In the shapes of the generated statements *)

(* Two states, op of two real numbers: the sum, the difference, the product. *)
Corollary upwardk_binary_facts :
  forall (op : R -> R -> R) (xu xn yu yn zu zn : float) (xus xns yus yns zus zns : list float)
         (lo hi : xreal),
  upward_k (xu :: xus) (xn :: xns) -> upward_k (yu :: yus) (yn :: yns) ->
  (upward_empty_k (xu :: xus) (xn :: xns) \/ upward_empty_k (yu :: yus) (yn :: yns) ->
   upward_empty_k (zu :: zus) (zn :: zns)) ->
  (upward_nonempty_k (xu :: xus) (xn :: xns) -> upward_nonempty_k (yu :: yus) (yn :: yns) ->
   range_lower (range_2 op (in_upward_k (xu :: xus) (xn :: xns))
                           (in_upward_k (yu :: yus) (yn :: yns))) lo /\
   range_upper (range_2 op (in_upward_k (xu :: xus) (xn :: xns))
                           (in_upward_k (yu :: yus) (yn :: yns))) hi /\
   upward_bound_k (zu :: zus) /\ upward_bound_k (zn :: zns) /\
   xle (xopp (xval_k (zn :: zns))) lo = true /\ xle hi (xval_k (zu :: zus)) = true) ->
  upward_k (zu :: zus) (zn :: zns) /\
  (upward_empty_k (zu :: zus) (zn :: zns) <->
   upward_empty_k (xu :: xus) (xn :: xns) \/ upward_empty_k (yu :: yus) (yn :: yns)) /\
  (forall x y : R, in_upward_k (xu :: xus) (xn :: xns) x -> in_upward_k (yu :: yus) (yn :: yns) y ->
   in_upward_k (zu :: zus) (zn :: zns) (op x y)) /\
  (upward_bounded_k (zu :: zus) (zn :: zns) ->
   forall z : R,
   range_2 op (in_upward_k (xu :: xus) (xn :: xns)) (in_upward_k (yu :: yus) (yn :: yns)) z ->
   Rabs z <= Om).
Proof.
intros op xu xn yu yn zu zn xus xns yus yns zus zns lo hi CX CY EZ NZ.
set (X := in_upward_k (xu :: xus) (xn :: xns)). set (Y := in_upward_k (yu :: yus) (yn :: yns)).
assert (EN : (upward_empty_k (xu :: xus) (xn :: xns) \/ upward_empty_k (yu :: yus) (yn :: yns)) \/
             (upward_nonempty_k (xu :: xus) (xn :: xns) /\ upward_nonempty_k (yu :: yus) (yn :: yns))).
{ destruct CX as [EX|NX]; [left; now left|]. destruct CY as [EY|NY]; [left; now right|].
  right. now split. }
destruct (upwardk_arith_facts (range_2 op X Y)
            (upward_empty_k (xu :: xus) (xn :: xns) \/ upward_empty_k (yu :: yus) (yn :: yns))
            (upward_nonempty_k (xu :: xus) (xn :: xns) /\ upward_nonempty_k (yu :: yus) (yn :: yns))
            zu zn zus zns lo hi EN)
  as [I1 [I2 [I3 I5]]].
- intros [EX|EY] z [x [y [Hx [Hy _]]]].
  + exact (upward_empty_k_no_member _ _ _ _ x EX Hx).
  + exact (upward_empty_k_no_member _ _ _ _ y EY Hy).
- intros [NX NY]. destruct (upward_nonempty_k_member _ _ _ _ NX) as [x Hx].
  destruct (upward_nonempty_k_member _ _ _ _ NY) as [y Hy].
  exists (op x y), x, y. now split.
- exact EZ.
- intros [NX NY]. exact (NZ NX NY).
- split; [exact I1|split; [exact I2|split; [|exact I5]]].
  intros x y Hx Hy. apply I3. exists x, y. now split.
Qed.

(* A state and a number t: the sum with a number, the product by a number. *)
Corollary upwardk_number_facts :
  forall (op : R -> R -> R) (xu xn t zu zn : float) (xus xns zus zns : list float) (lo hi : xreal),
  upward_k (xu :: xus) (xn :: xns) ->
  (upward_empty_k (xu :: xus) (xn :: xns) -> upward_empty_k (zu :: zus) (zn :: zns)) ->
  (upward_nonempty_k (xu :: xus) (xn :: xns) ->
   range_lower (range_2 op (in_upward_k (xu :: xus) (xn :: xns)) (in_number_1 t)) lo /\
   range_upper (range_2 op (in_upward_k (xu :: xus) (xn :: xns)) (in_number_1 t)) hi /\
   upward_bound_k (zu :: zus) /\ upward_bound_k (zn :: zns) /\
   xle (xopp (xval_k (zn :: zns))) lo = true /\ xle hi (xval_k (zu :: zus)) = true) ->
  upward_k (zu :: zus) (zn :: zns) /\
  (upward_empty_k (zu :: zus) (zn :: zns) <-> upward_empty_k (xu :: xus) (xn :: xns)) /\
  (forall x t' : R, in_upward_k (xu :: xus) (xn :: xns) x -> in_number_1 t t' ->
   in_upward_k (zu :: zus) (zn :: zns) (op x t')) /\
  (upward_bounded_k (zu :: zus) (zn :: zns) ->
   forall z : R, range_2 op (in_upward_k (xu :: xus) (xn :: xns)) (in_number_1 t) z -> Rabs z <= Om).
Proof.
intros op xu xn t zu zn xus xns zus zns lo hi CX EZ NZ.
destruct (upwardk_arith_facts (range_2 op (in_upward_k (xu :: xus) (xn :: xns)) (in_number_1 t))
            (upward_empty_k (xu :: xus) (xn :: xns)) (upward_nonempty_k (xu :: xus) (xn :: xns))
            zu zn zus zns lo hi CX)
  as [I1 [I2 [I3 I5]]].
- intros EX z [x [y [Hx _]]]. exact (upward_empty_k_no_member _ _ _ _ x EX Hx).
- intros NX. destruct (upward_nonempty_k_member _ _ _ _ NX) as [x Hx].
  exists (op x (val t)), x, (val t).
  split; [exact Hx|split; [apply in_number_1_member|reflexivity]].
- exact EZ.
- exact NZ.
- split; [exact I1|split; [exact I2|split; [|exact I5]]].
  intros x y Hx Hy. apply I3. exists x, y. now split.
Qed.

(* One state, op of one real number: the square. *)
Corollary upwardk_unary_facts :
  forall (op : R -> R) (xu xn zu zn : float) (xus xns zus zns : list float) (lo hi : xreal),
  upward_k (xu :: xus) (xn :: xns) ->
  (upward_empty_k (xu :: xus) (xn :: xns) -> upward_empty_k (zu :: zus) (zn :: zns)) ->
  (upward_nonempty_k (xu :: xus) (xn :: xns) ->
   range_lower (range_1 op (in_upward_k (xu :: xus) (xn :: xns))) lo /\
   range_upper (range_1 op (in_upward_k (xu :: xus) (xn :: xns))) hi /\
   upward_bound_k (zu :: zus) /\ upward_bound_k (zn :: zns) /\
   xle (xopp (xval_k (zn :: zns))) lo = true /\ xle hi (xval_k (zu :: zus)) = true) ->
  upward_k (zu :: zus) (zn :: zns) /\
  (upward_empty_k (zu :: zus) (zn :: zns) <-> upward_empty_k (xu :: xus) (xn :: xns)) /\
  (forall x : R, in_upward_k (xu :: xus) (xn :: xns) x -> in_upward_k (zu :: zus) (zn :: zns) (op x)) /\
  (upward_bounded_k (zu :: zus) (zn :: zns) ->
   forall z : R, range_1 op (in_upward_k (xu :: xus) (xn :: xns)) z -> Rabs z <= Om).
Proof.
intros op xu xn zu zn xus xns zus zns lo hi CX EZ NZ.
destruct (upwardk_arith_facts (range_1 op (in_upward_k (xu :: xus) (xn :: xns)))
            (upward_empty_k (xu :: xus) (xn :: xns)) (upward_nonempty_k (xu :: xus) (xn :: xns))
            zu zn zus zns lo hi CX)
  as [I1 [I2 [I3 I5]]].
- intros EX z [x [Hx _]]. exact (upward_empty_k_no_member _ _ _ _ x EX Hx).
- intros NX. destruct (upward_nonempty_k_member _ _ _ _ NX) as [x Hx].
  exists (op x), x. now split.
- exact EZ.
- exact NZ.
- split; [exact I1|split; [exact I2|split; [|exact I5]]].
  intros x Hx. apply I3. exists x. now split.
Qed.

(** * Exact ranges *)

(* -x: the bounds of x exchanged and negated (IeeeInterval1.range_neg_lower and
   range_neg_upper). *)
Lemma upwardk_range_neg :
  forall (xu xn : float) xus xns,
  upward_nonempty_k (xu :: xus) (xn :: xns) ->
  range_lower (range_1 Ropp (in_upward_k (xu :: xus) (xn :: xns))) (xopp (xval_k (xu :: xus))) /\
  range_upper (range_1 Ropp (in_upward_k (xu :: xus) (xn :: xns))) (xval_k (xn :: xns)).
Proof.
intros xu xn xus xns [_ [_ HX]]. split.
- exact (range_neg_lower (xopp (xval_k (xn :: xns))) (xval_k (xu :: xus)) HX).
- generalize (range_neg_upper (xopp (xval_k (xn :: xns))) (xval_k (xu :: xus)) HX).
  rewrite xopp_involutive. intros K. exact K.
Qed.

(* x + t for a finite t: the bounds of x shifted by t (IeeeInterval1.range_add_lower and
   range_add_upper on the interval [t, t], as for one limb in IeeeUpwardRange.v). *)
Lemma upwardk_range_add_num :
  forall (xu xn t : float) xus xns,
  upward_nonempty_k (xu :: xus) (xn :: xns) -> finite t ->
  range_lower (range_2 Rplus (in_upward_k (xu :: xus) (xn :: xns)) (in_number_1 t))
    (xadd (xopp (xval_k (xn :: xns))) (xval t)) /\
  range_upper (range_2 Rplus (in_upward_k (xu :: xus) (xn :: xns)) (in_number_1 t))
    (xadd (xval_k (xu :: xus)) (xval t)).
Proof.
intros xu xn t xus xns [_ [_ HX]] F.
assert (HT := IeeeUpwardRange.number_nonempty prec emax t F). split.
- apply range_lower_ext with (1 := IeeeUpwardRange.number_range_ext prec emax Rplus _ t F).
  exact (range_add_lower (xopp (xval_k (xn :: xns))) (xval_k (xu :: xus)) (xval t) (xval t) HX HT).
- apply range_upper_ext with (1 := IeeeUpwardRange.number_range_ext prec emax Rplus _ t F).
  exact (range_add_upper (xopp (xval_k (xn :: xns))) (xval_k (xu :: xus)) (xval t) (xval t) HX HT).
Qed.

(* A number t that is infinite or a NaN stands for the whole line: x + t is the whole line. *)
Lemma upwardk_range_add_whole :
  forall (xu xn t : float) xus xns,
  upward_nonempty_k (xu :: xus) (xn :: xns) -> ~ finite t ->
  range_lower (range_2 Rplus (in_upward_k (xu :: xus) (xn :: xns)) (in_number_1 t)) (XInf true) /\
  range_upper (range_2 Rplus (in_upward_k (xu :: xus) (xn :: xns)) (in_number_1 t)) (XInf false).
Proof.
intros xu xn t xus xns HX F. destruct (upward_nonempty_k_member _ _ _ _ HX) as [x0 Hx0].
split; split.
- intros z _. reflexivity.
- intros s _. exists (s - 1). split; [|lra].
  exists x0, (s - 1 - x0). split; [exact Hx0|split; [now apply in_number_1_not_finite|]].
  ring.
- intros z _. reflexivity.
- intros s _. exists (s + 1). split; [|lra].
  exists x0, (s + 1 - x0). split; [exact Hx0|split; [now apply in_number_1_not_finite|]].
  ring.
Qed.

End KFacts.
