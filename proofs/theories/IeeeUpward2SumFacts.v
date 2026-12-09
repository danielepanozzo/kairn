(* What the statements of the two-limb arithmetic kernels of the round-up interval share
   (docs/developer/design/upward-multi.md, "Statements": I1, I2, I3, I4' and I5'), in the manner
   of IeeeUpwardRange.upward_arith_facts for one limb: the five conclusions of a statement, from
   what a kernel computes.

   A kernel's proof gives, for its result z = (zuh, zul, znh, znl) and the exact range A of its
   operation with bounds lo and hi (extended real numbers):
   - when an operand is empty (E): z is empty;
   - when the operands are nonempty (N): both bounds of z are bounds (an upper pair, or
     +infinity followed by a zero), the lower one at most lo and the upper one at least hi
     (-(znh + znl) <= lo and hi <= zuh + zul, as extended real numbers): z encloses the range;
   - when the operands are bounded (Bd): N, and when lo and hi are real numbers of magnitude at
     most 2^(emax-1), z is bounded and each of its bounds is within Ac |v| + Bc of the exact
     bound v on its side.
   upward2_arith_facts concludes I1 (z is a state), I2 (z is empty exactly when E), I3 (every
   member of A is a member of z), I4' (for every real lower bound lo and upper bound hi of A
   within 2^(emax-1): the width bound) and I5' (a bounded z has every member of A within
   Omega: its bounds are, since a second limb is at most 0).

   The corollaries are in the shapes of the generated statements (proofs/gen/Upward2Statements.v)
   after their lets are reduced (cbv zeta), with the constants Ac and Bc as arguments:
   - upward2_binary_facts: two states x and y and an operation op of two real numbers (the sum
     Rplus, the difference Rminus; the product Rmult with Ac = 40 u^2 and Bc = 8 eta);
   - upward2_number_facts: a state x and a number t, op of x and t (the sum with a number; the
     product by a number), with I4' for bounded x and finite t;
   - upward2_unary_facts: one state x and op of one real number (the square,
     fun x => x * x).
   How a kernel uses one: rewrite the generated function into its result (for the sum, the two
   lanes of IeeeUpward2SumLane.v), cbv beta iota zeta, then apply the corollary with op, Ac,
   Bc, the result's four limbs and the bounds lo and hi of the exact range (IeeeInterval1.v:
   range_add_lower and the others), and prove its four hypotheses. *)
From Stdlib Require Import Reals ZArith Lia Lra.
From Flocq Require Import Core Binary.
From Kairn Require Import IeeeVocabulary IeeeIntervalVocabulary IeeeInterval1 IeeeDirected.
From Kairn Require Import IeeeUpwardVocabulary IeeeUpwardVocabulary2.
From Kairn Require IeeeUpwardRange.
Open Scope R_scope.

Section Facts.
Variable prec emax : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.
Context {prec_lt_emax_ : BinarySingleNaN.Prec_lt_emax prec emax}.

Notation float := (binary_float prec emax).
Notation Om := (omega prec emax).
Notation H := (bpow radix2 (emax - 1)).

(** * States *)

Lemma upward2_nan_not_finite : forall a : float, nan a -> ~ finite a.
Proof. intros [s|s|s pl K|s m e K] N F; unfold nan, finite in *; simpl in *; discriminate. Qed.

Lemma upward2_xval_fin : forall h l : float, finite h -> xval_2 h l = XFin (val h + val l).
Proof. intros h l F. unfold finite in F. unfold xval_2. rewrite F. reflexivity. Qed.

Lemma upward2_xval_nan : forall h l : float, nan h -> xval_2 h l = XNaN.
Proof. intros [s|s|s pl K|s m e K] l N; unfold nan in N; simpl in N; try discriminate; reflexivity. Qed.

Lemma upward2_bound_not_nan : forall h l : float, upward_bound_2 h l -> ~ nan h.
Proof.
intros h l [[F _]|[E _]] N.
- exact (upward2_nan_not_finite h N F).
- subst h. discriminate N.
Qed.

(* The value of a bound is a real number or +infinity, never -infinity nor NaN. *)
Lemma upward2_bound_above : forall h l : float, upward_bound_2 h l -> xlt (XInf true) (xval_2 h l) = true.
Proof.
intros h l [[F _]|[E _]].
- rewrite (upward2_xval_fin h l F). reflexivity.
- subst h. reflexivity.
Qed.

Lemma upward2_bound_below :
  forall h l : float, upward_bound_2 h l -> xlt (xopp (xval_2 h l)) (XInf false) = true.
Proof.
intros h l [[F _]|[E _]].
- rewrite (upward2_xval_fin h l F). reflexivity.
- subst h. reflexivity.
Qed.

(* The second limb of an upper pair is at most 0, and its head at most Omega in magnitude. *)
Lemma upward2_pair_le : forall h l : float, upper_pair h l -> val h + val l <= val h.
Proof.
intros h l [_ [_ [E _]]].
assert (G : val h + val l <= round radix2 (FLT_exp (ieee_emin prec emax) prec) Zceil (val h + val l)).
{ destruct (round_UP_pt radix2 (FLT_exp (ieee_emin prec emax) prec) (val h + val l)) as [_ [K _]].
  exact K. }
unfold ru_real in E. lra.
Qed.

Lemma upward2_empty_no_member :
  forall (uh ul nh nl : float) (x : R), upward_empty_2 uh ul nh nl -> ~ in_upward_2 uh ul nh nl x.
Proof.
intros uh ul nh nl x [Nu _] [_ K]. rewrite (upward2_xval_nan uh ul Nu) in K. discriminate K.
Qed.

Lemma upward2_nonempty_member :
  forall uh ul nh nl : float, upward_nonempty_2 uh ul nh nl -> exists x : R, in_upward_2 uh ul nh nl x.
Proof. intros uh ul nh nl [_ [_ K]]. exact (xnonempty_member _ _ K). Qed.

Lemma upward2_empty_not_nonempty :
  forall uh ul nh nl : float, upward_empty_2 uh ul nh nl -> upward_nonempty_2 uh ul nh nl -> False.
Proof. intros uh ul nh nl [Nu _] [Bu _]. exact (upward2_bound_not_nan uh ul Bu Nu). Qed.

(* A bounded state is nonempty, and its two bounds are upper pairs. *)
Lemma upward2_bounded_nonempty :
  forall uh ul nh nl : float,
  upward_2 uh ul nh nl -> upward_bounded_2 uh ul nh nl -> upward_nonempty_2 uh ul nh nl.
Proof.
intros uh ul nh nl [[Nu _]|K] [Fu _]; [|exact K].
elim (upward2_nan_not_finite uh Nu Fu).
Qed.

Lemma upward2_bound_finite : forall h l : float, upward_bound_2 h l -> finite h -> upper_pair h l.
Proof. intros h l [P|[E _]] F; [exact P|]. subst h. discriminate F. Qed.

Lemma upward2_bounded_pairs :
  forall uh ul nh nl : float,
  upward_2 uh ul nh nl -> upward_bounded_2 uh ul nh nl -> upper_pair uh ul /\ upper_pair nh nl.
Proof.
intros uh ul nh nl C B.
destruct (upward2_bounded_nonempty uh ul nh nl C B) as [Bu [Bn _]]. destruct B as [Fu Fn].
split; now apply upward2_bound_finite.
Qed.

(** * The five conclusions *)

Theorem upward2_arith_facts :
  forall (A : R -> Prop) (E N Bd : Prop) (zuh zul znh znl : float) (lo hi : xreal) (Ac Bc : R),
  E \/ N ->
  (E -> forall z : R, ~ A z) ->
  (N -> exists z : R, A z) ->
  (E -> upward_empty_2 zuh zul znh znl) ->
  (N -> range_lower A lo /\ range_upper A hi /\
        upward_bound_2 zuh zul /\ upward_bound_2 znh znl /\
        xle (xopp (xval_2 znh znl)) lo = true /\ xle hi (xval_2 zuh zul) = true) ->
  (Bd -> N /\
   forall rlo rhi : R, lo = XFin rlo -> hi = XFin rhi -> Rabs rlo <= H -> Rabs rhi <= H ->
   upward_bounded_2 zuh zul znh znl /\
   rlo - (- (val znh + val znl)) <= Ac * Rabs rlo + Bc /\
   (val zuh + val zul) - rhi <= Ac * Rabs rhi + Bc) ->
  upward_2 zuh zul znh znl /\
  (upward_empty_2 zuh zul znh znl <-> E) /\
  (forall z : R, A z -> in_upward_2 zuh zul znh znl z) /\
  (Bd -> forall rlo rhi : R, range_lower A (XFin rlo) -> range_upper A (XFin rhi) ->
   Rabs rlo <= H -> Rabs rhi <= H ->
   upward_bounded_2 zuh zul znh znl /\
   rlo - (- (val znh + val znl)) <= Ac * Rabs rlo + Bc /\
   (val zuh + val zul) - rhi <= Ac * Rabs rhi + Bc) /\
  (upward_bounded_2 zuh zul znh znl -> forall z : R, A z -> Rabs z <= Om).
Proof.
intros A E N Bd zuh zul znh znl lo hi Ac Bc EN EA NA EZ NZ BZ.
(* I3 *)
assert (I3 : forall z : R, A z -> in_upward_2 zuh zul znh znl z).
{ intros z Hz. destruct EN as [HE|HN]; [elim (EA HE z Hz)|].
  destruct (NZ HN) as [[L _] [[U _] [_ [_ [Kl Ku]]]]]. split.
  - exact (xle_trans _ _ _ Kl (L z Hz)).
  - exact (xle_trans _ _ _ (U z Hz) Ku). }
assert (NE : N -> upward_nonempty_2 zuh zul znh znl).
{ intros HN. destruct (NZ HN) as [_ [_ [Bu [Bn _]]]]. destruct (NA HN) as [z Hz].
  split; [exact Bu|split; [exact Bn|]]. exact (xmember_nonempty _ _ _ (I3 z Hz)). }
assert (I1 : upward_2 zuh zul znh znl).
{ destruct EN as [HE|HN]; [left; exact (EZ HE)|right; exact (NE HN)]. }
split; [exact I1|split; [|split; [exact I3|split]]].
- (* I2 *)
  split; [|exact EZ].
  intros Z. destruct EN as [HE|HN]; [exact HE|].
  exfalso. exact (upward2_empty_not_nonempty _ _ _ _ Z (NE HN)).
- (* I4' *)
  intros HB rlo rhi Hlo Hhi Blo Bhi. destruct (BZ HB) as [HN K].
  destruct (NZ HN) as [L [U _]].
  apply K; [| |exact Blo|exact Bhi]; symmetry.
  + exact (range_lower_unique A (XFin rlo) lo (NA HN) Hlo L).
  + exact (range_upper_unique A (XFin rhi) hi (NA HN) Hhi U).
- (* I5' *)
  intros HB z Hz. destruct (upward2_bounded_pairs _ _ _ _ I1 HB) as [Pu Pn].
  destruct HB as [Fu Fn]. destruct (I3 z Hz) as [K1 K2].
  rewrite (upward2_xval_fin _ _ Fu) in K2. rewrite (upward2_xval_fin _ _ Fn) in K1.
  cbn [xopp xle] in K1, K2. apply Rle_bool_inv in K1. apply Rle_bool_inv in K2.
  generalize (upward2_pair_le _ _ Pu) (upward2_pair_le _ _ Pn)
    (b2r_Omega prec emax zuh) (b2r_Omega prec emax znh).
  change (IeeeBridge.Omega prec emax) with Om. unfold val in *. intros P Q R S.
  apply Rabs_le. lra.
Qed.

(** * In the shapes of the generated statements *)

(* Two states, op of two real numbers: the sum, the difference, the product. *)
Corollary upward2_binary_facts :
  forall (op : R -> R -> R) (Ac Bc : R) (xuh xul xnh xnl yuh yul ynh ynl zuh zul znh znl : float)
         (lo hi : xreal),
  upward_2 xuh xul xnh xnl -> upward_2 yuh yul ynh ynl ->
  (upward_empty_2 xuh xul xnh xnl \/ upward_empty_2 yuh yul ynh ynl ->
   upward_empty_2 zuh zul znh znl) ->
  (upward_nonempty_2 xuh xul xnh xnl -> upward_nonempty_2 yuh yul ynh ynl ->
   range_lower (range_2 op (in_upward_2 xuh xul xnh xnl) (in_upward_2 yuh yul ynh ynl)) lo /\
   range_upper (range_2 op (in_upward_2 xuh xul xnh xnl) (in_upward_2 yuh yul ynh ynl)) hi /\
   upward_bound_2 zuh zul /\ upward_bound_2 znh znl /\
   xle (xopp (xval_2 znh znl)) lo = true /\ xle hi (xval_2 zuh zul) = true) ->
  (upward_bounded_2 xuh xul xnh xnl -> upward_bounded_2 yuh yul ynh ynl ->
   forall rlo rhi : R, lo = XFin rlo -> hi = XFin rhi -> Rabs rlo <= H -> Rabs rhi <= H ->
   upward_bounded_2 zuh zul znh znl /\
   rlo - (- (val znh + val znl)) <= Ac * Rabs rlo + Bc /\
   (val zuh + val zul) - rhi <= Ac * Rabs rhi + Bc) ->
  upward_2 zuh zul znh znl /\
  (upward_empty_2 zuh zul znh znl <->
   upward_empty_2 xuh xul xnh xnl \/ upward_empty_2 yuh yul ynh ynl) /\
  (forall x y : R, in_upward_2 xuh xul xnh xnl x -> in_upward_2 yuh yul ynh ynl y ->
   in_upward_2 zuh zul znh znl (op x y)) /\
  (upward_bounded_2 xuh xul xnh xnl -> upward_bounded_2 yuh yul ynh ynl ->
   forall lo hi : R,
   range_lower (range_2 op (in_upward_2 xuh xul xnh xnl) (in_upward_2 yuh yul ynh ynl)) (XFin lo) ->
   range_upper (range_2 op (in_upward_2 xuh xul xnh xnl) (in_upward_2 yuh yul ynh ynl)) (XFin hi) ->
   Rabs lo <= H -> Rabs hi <= H ->
   upward_bounded_2 zuh zul znh znl /\
   lo - (- (val znh + val znl)) <= Ac * Rabs lo + Bc /\
   (val zuh + val zul) - hi <= Ac * Rabs hi + Bc) /\
  (upward_bounded_2 zuh zul znh znl ->
   forall z : R,
   range_2 op (in_upward_2 xuh xul xnh xnl) (in_upward_2 yuh yul ynh ynl) z -> Rabs z <= Om).
Proof.
intros op Ac Bc xuh xul xnh xnl yuh yul ynh ynl zuh zul znh znl lo hi CX CY EZ NZ BZ.
set (X := in_upward_2 xuh xul xnh xnl). set (Y := in_upward_2 yuh yul ynh ynl).
assert (EN : (upward_empty_2 xuh xul xnh xnl \/ upward_empty_2 yuh yul ynh ynl) \/
             (upward_nonempty_2 xuh xul xnh xnl /\ upward_nonempty_2 yuh yul ynh ynl)).
{ destruct CX as [EX|NX]; [left; now left|]. destruct CY as [EY|NY]; [left; now right|].
  right. now split. }
destruct (upward2_arith_facts (range_2 op X Y)
            (upward_empty_2 xuh xul xnh xnl \/ upward_empty_2 yuh yul ynh ynl)
            (upward_nonempty_2 xuh xul xnh xnl /\ upward_nonempty_2 yuh yul ynh ynl)
            (upward_bounded_2 xuh xul xnh xnl /\ upward_bounded_2 yuh yul ynh ynl)
            zuh zul znh znl lo hi Ac Bc EN)
  as [I1 [I2 [I3 [I4 I5]]]].
- intros [EX|EY] z [x [y [Hx [Hy _]]]].
  + exact (upward2_empty_no_member _ _ _ _ x EX Hx).
  + exact (upward2_empty_no_member _ _ _ _ y EY Hy).
- intros [NX NY]. destruct (upward2_nonempty_member _ _ _ _ NX) as [x Hx].
  destruct (upward2_nonempty_member _ _ _ _ NY) as [y Hy].
  exists (op x y), x, y. now split.
- exact EZ.
- intros [NX NY]. exact (NZ NX NY).
- intros [BX BY]. split; [split; now apply upward2_bounded_nonempty|exact (BZ BX BY)].
- split; [exact I1|split; [exact I2|split; [|split]]].
  + intros x y Hx Hy. apply I3. exists x, y. now split.
  + intros BX BY. exact (I4 (conj BX BY)).
  + exact I5.
Qed.

(* A state and a number t: the sum with a number, the product by a number. *)
Corollary upward2_number_facts :
  forall (op : R -> R -> R) (Ac Bc : R) (xuh xul xnh xnl t zuh zul znh znl : float) (lo hi : xreal),
  upward_2 xuh xul xnh xnl ->
  (upward_empty_2 xuh xul xnh xnl -> upward_empty_2 zuh zul znh znl) ->
  (upward_nonempty_2 xuh xul xnh xnl ->
   range_lower (range_2 op (in_upward_2 xuh xul xnh xnl) (in_number_1 t)) lo /\
   range_upper (range_2 op (in_upward_2 xuh xul xnh xnl) (in_number_1 t)) hi /\
   upward_bound_2 zuh zul /\ upward_bound_2 znh znl /\
   xle (xopp (xval_2 znh znl)) lo = true /\ xle hi (xval_2 zuh zul) = true) ->
  (upward_bounded_2 xuh xul xnh xnl -> finite t ->
   forall rlo rhi : R, lo = XFin rlo -> hi = XFin rhi -> Rabs rlo <= H -> Rabs rhi <= H ->
   upward_bounded_2 zuh zul znh znl /\
   rlo - (- (val znh + val znl)) <= Ac * Rabs rlo + Bc /\
   (val zuh + val zul) - rhi <= Ac * Rabs rhi + Bc) ->
  upward_2 zuh zul znh znl /\
  (upward_empty_2 zuh zul znh znl <-> upward_empty_2 xuh xul xnh xnl) /\
  (forall x t' : R, in_upward_2 xuh xul xnh xnl x -> in_number_1 t t' ->
   in_upward_2 zuh zul znh znl (op x t')) /\
  (upward_bounded_2 xuh xul xnh xnl -> finite t ->
   forall lo hi : R,
   range_lower (range_2 op (in_upward_2 xuh xul xnh xnl) (in_number_1 t)) (XFin lo) ->
   range_upper (range_2 op (in_upward_2 xuh xul xnh xnl) (in_number_1 t)) (XFin hi) ->
   Rabs lo <= H -> Rabs hi <= H ->
   upward_bounded_2 zuh zul znh znl /\
   lo - (- (val znh + val znl)) <= Ac * Rabs lo + Bc /\
   (val zuh + val zul) - hi <= Ac * Rabs hi + Bc) /\
  (upward_bounded_2 zuh zul znh znl ->
   forall z : R, range_2 op (in_upward_2 xuh xul xnh xnl) (in_number_1 t) z -> Rabs z <= Om).
Proof.
intros op Ac Bc xuh xul xnh xnl t zuh zul znh znl lo hi CX EZ NZ BZ.
destruct (upward2_arith_facts (range_2 op (in_upward_2 xuh xul xnh xnl) (in_number_1 t))
            (upward_empty_2 xuh xul xnh xnl) (upward_nonempty_2 xuh xul xnh xnl)
            (upward_bounded_2 xuh xul xnh xnl /\ finite t)
            zuh zul znh znl lo hi Ac Bc CX)
  as [I1 [I2 [I3 [I4 I5]]]].
- intros EX z [x [y [Hx _]]]. exact (upward2_empty_no_member _ _ _ _ x EX Hx).
- intros NX. destruct (upward2_nonempty_member _ _ _ _ NX) as [x Hx].
  exists (op x (val t)), x, (val t).
  split; [exact Hx|split; [apply in_number_1_member|reflexivity]].
- exact EZ.
- exact NZ.
- intros [BX Ft]. split; [now apply upward2_bounded_nonempty|exact (BZ BX Ft)].
- split; [exact I1|split; [exact I2|split; [|split]]].
  + intros x y Hx Hy. apply I3. exists x, y. now split.
  + intros BX Ft. exact (I4 (conj BX Ft)).
  + exact I5.
Qed.

(* One state, op of one real number: the square. *)
Corollary upward2_unary_facts :
  forall (op : R -> R) (Ac Bc : R) (xuh xul xnh xnl zuh zul znh znl : float) (lo hi : xreal),
  upward_2 xuh xul xnh xnl ->
  (upward_empty_2 xuh xul xnh xnl -> upward_empty_2 zuh zul znh znl) ->
  (upward_nonempty_2 xuh xul xnh xnl ->
   range_lower (range_1 op (in_upward_2 xuh xul xnh xnl)) lo /\
   range_upper (range_1 op (in_upward_2 xuh xul xnh xnl)) hi /\
   upward_bound_2 zuh zul /\ upward_bound_2 znh znl /\
   xle (xopp (xval_2 znh znl)) lo = true /\ xle hi (xval_2 zuh zul) = true) ->
  (upward_bounded_2 xuh xul xnh xnl ->
   forall rlo rhi : R, lo = XFin rlo -> hi = XFin rhi -> Rabs rlo <= H -> Rabs rhi <= H ->
   upward_bounded_2 zuh zul znh znl /\
   rlo - (- (val znh + val znl)) <= Ac * Rabs rlo + Bc /\
   (val zuh + val zul) - rhi <= Ac * Rabs rhi + Bc) ->
  upward_2 zuh zul znh znl /\
  (upward_empty_2 zuh zul znh znl <-> upward_empty_2 xuh xul xnh xnl) /\
  (forall x : R, in_upward_2 xuh xul xnh xnl x -> in_upward_2 zuh zul znh znl (op x)) /\
  (upward_bounded_2 xuh xul xnh xnl ->
   forall lo hi : R,
   range_lower (range_1 op (in_upward_2 xuh xul xnh xnl)) (XFin lo) ->
   range_upper (range_1 op (in_upward_2 xuh xul xnh xnl)) (XFin hi) ->
   Rabs lo <= H -> Rabs hi <= H ->
   upward_bounded_2 zuh zul znh znl /\
   lo - (- (val znh + val znl)) <= Ac * Rabs lo + Bc /\
   (val zuh + val zul) - hi <= Ac * Rabs hi + Bc) /\
  (upward_bounded_2 zuh zul znh znl ->
   forall z : R, range_1 op (in_upward_2 xuh xul xnh xnl) z -> Rabs z <= Om).
Proof.
intros op Ac Bc xuh xul xnh xnl zuh zul znh znl lo hi CX EZ NZ BZ.
destruct (upward2_arith_facts (range_1 op (in_upward_2 xuh xul xnh xnl))
            (upward_empty_2 xuh xul xnh xnl) (upward_nonempty_2 xuh xul xnh xnl)
            (upward_bounded_2 xuh xul xnh xnl)
            zuh zul znh znl lo hi Ac Bc CX)
  as [I1 [I2 [I3 [I4 I5]]]].
- intros EX z [x [Hx _]]. exact (upward2_empty_no_member _ _ _ _ x EX Hx).
- intros NX. destruct (upward2_nonempty_member _ _ _ _ NX) as [x Hx].
  exists (op x), x. now split.
- exact EZ.
- exact NZ.
- intros BX. split; [now apply upward2_bounded_nonempty|exact (BZ BX)].
- split; [exact I1|split; [exact I2|split; [|split; [exact I4|exact I5]]]].
  intros x Hx. apply I3. exists x. now split.
Qed.

(** * Members and exact ranges *)

(* The members of a bounded state are within Omega: its bounds are, since a second limb is at
   most 0 (the argument of I5' in upward2_arith_facts). *)
Lemma upward2_bounded_members :
  forall uh ul nh nl : float, upward_2 uh ul nh nl -> upward_bounded_2 uh ul nh nl ->
  forall x : R, in_upward_2 uh ul nh nl x -> Rabs x <= Om.
Proof.
intros uh ul nh nl C B x [K1 K2].
destruct (upward2_bounded_pairs _ _ _ _ C B) as [Pu Pn]. destruct B as [Fu Fn].
rewrite (upward2_xval_fin _ _ Fu) in K2. rewrite (upward2_xval_fin _ _ Fn) in K1.
cbn [xopp xle] in K1, K2. apply Rle_bool_inv in K1. apply Rle_bool_inv in K2.
generalize (upward2_pair_le _ _ Pu) (upward2_pair_le _ _ Pn)
  (b2r_Omega prec emax uh) (b2r_Omega prec emax nh).
change (IeeeBridge.Omega prec emax) with Om. unfold val in *. intros P Q R S.
apply Rabs_le. lra.
Qed.

(* -x: the bounds of x exchanged and negated (IeeeInterval1.range_neg_lower and
   range_neg_upper). *)
Lemma upward2_range_neg :
  forall xuh xul xnh xnl : float,
  upward_nonempty_2 xuh xul xnh xnl ->
  range_lower (range_1 Ropp (in_upward_2 xuh xul xnh xnl)) (xopp (xval_2 xuh xul)) /\
  range_upper (range_1 Ropp (in_upward_2 xuh xul xnh xnl)) (xval_2 xnh xnl).
Proof.
intros xuh xul xnh xnl [_ [_ HX]]. split.
- exact (range_neg_lower (xopp (xval_2 xnh xnl)) (xval_2 xuh xul) HX).
- generalize (range_neg_upper (xopp (xval_2 xnh xnl)) (xval_2 xuh xul) HX).
  rewrite xopp_involutive. intros K. exact K.
Qed.

(* x + t for a finite t: the bounds of x shifted by t (IeeeInterval1.range_add_lower and
   range_add_upper on the interval [t, t], as for one limb in IeeeUpwardRange.v). *)
Lemma upward2_range_add_num :
  forall xuh xul xnh xnl t : float,
  upward_nonempty_2 xuh xul xnh xnl -> finite t ->
  range_lower (range_2 Rplus (in_upward_2 xuh xul xnh xnl) (in_number_1 t))
    (xadd (xopp (xval_2 xnh xnl)) (xval t)) /\
  range_upper (range_2 Rplus (in_upward_2 xuh xul xnh xnl) (in_number_1 t))
    (xadd (xval_2 xuh xul) (xval t)).
Proof.
intros xuh xul xnh xnl t [_ [_ HX]] F.
assert (HT := IeeeUpwardRange.number_nonempty prec emax t F). split.
- apply range_lower_ext with (1 := IeeeUpwardRange.number_range_ext prec emax Rplus _ t F).
  exact (range_add_lower (xopp (xval_2 xnh xnl)) (xval_2 xuh xul) (xval t) (xval t) HX HT).
- apply range_upper_ext with (1 := IeeeUpwardRange.number_range_ext prec emax Rplus _ t F).
  exact (range_add_upper (xopp (xval_2 xnh xnl)) (xval_2 xuh xul) (xval t) (xval t) HX HT).
Qed.

(* A number t that is infinite or a NaN stands for the whole line: x + t is the whole line. *)
Lemma upward2_range_add_whole :
  forall xuh xul xnh xnl t : float,
  upward_nonempty_2 xuh xul xnh xnl -> ~ finite t ->
  range_lower (range_2 Rplus (in_upward_2 xuh xul xnh xnl) (in_number_1 t)) (XInf true) /\
  range_upper (range_2 Rplus (in_upward_2 xuh xul xnh xnl) (in_number_1 t)) (XInf false).
Proof.
intros xuh xul xnh xnl t HX F. destruct (upward2_nonempty_member _ _ _ _ HX) as [x0 Hx0].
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

End Facts.
