(* The product of two states of four limbs of the round-up interval, upward_mul_4
   (gen/kernels/upward_mul_4.kernel; docs/developer/design/upward-k.md, "The IEEE layer at four
   limbs" and "The minimum precision of the products"), in the IEEE model: the theorem of its
   generated statement, upward_mul_4_correct, from precision 4.

   The walk (IeeeUpward4MulWalk.upward_mul_4_parts) gives the result in pieces: the two lanes of
   the candidate f on the operands the sign tests select, the lexmax of the candidates k and h,
   the slow path, and the tests ok and okz that choose between them. Here:
   - on ok: the two leading products of f pass the test, so their operands are finite, and so is
     every head (a used head by the test, an unused one by its sign test, which the row makes
     true: row_heads); both operands are then nonempty with four upper expansions as bounds, and
     the row's lanes are of the two kinds of IeeeUpward4MulSteps (plus_kind, minus_kind) with
     the exact products the greatest and minus the least of the four corners (row_ok); each lane
     is above its exact product (IeeeUpward4MulLane.mul4_lane_full, through the walk);
   - on okz: both operands contain 0 in their interior, the four leading products of k and h
     pass the test, every lane is of the first kind, and the lexmax of k and h is above both on
     each side: above the greater of the two positive corners, and minus the lesser of the two
     negative ones;
   - the four conclusions then follow from IeeeUpwardKFacts.upwardk_binary_facts with the exact
     range's bounds of IeeeInterval1 (range_mul_lower, range_mul_upper);
   - otherwise the result is the slow path's, whose theorem
     (IeeeUpward4MulSpecial.upward_mul_special_4_correct) is the statement. *)
From Stdlib Require Import Reals ZArith List Bool Lia Lra Psatz.
From Flocq Require Import Core Binary.
From Kairn Require Import IeeeVocabulary IeeeIntervalVocabulary IeeeInterval1 IeeeDirected.
From Kairn Require Import IeeeUpwardVocabulary IeeeUpwardVocabulary2 IeeeUpwardVocabularyK.
From Kairn Require Import Rectangle IeeeUpwardExact IeeeUpwardKFacts.
From Kairn Require IeeeOperations IeeeUpwardOperations Upward2RealSum IeeeUpward2MulLane.
From Kairn Require IeeeUpward4MulSteps IeeeUpward4MulWalk IeeeUpward4MulSpecial.
From Kairn.Gen Require Import Upward4Statements.
From Kairn.Gen Require Upward4Model.
Import ListNotations.
Open Scope R_scope.

Section Mul4.
Variable prec emax : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.
Context {prec_lt_emax_ : BinarySingleNaN.Prec_lt_emax prec emax}.

Notation float := (binary_float prec emax).
Notation nan_of := {x : float | is_nan prec emax x = true}.
Variable nan_plus nan_minus nan_mult : float -> float -> nan_of.
Variable nan_fma : float -> float -> float -> nan_of.
Variable nan_opp nan_abs : float -> nan_of.
Variable nan_const : nan_of.
Variable min_nl max_nl : float -> float -> float.
Hypothesis min_ok : IeeeUpwardOperations.min_nl_ok prec emax min_nl.
Hypothesis max_ok : IeeeUpwardOperations.max_nl_ok prec emax max_nl.
Variable le0 : float -> bool.
Hypothesis le0_ok : IeeeUpwardOperations.sign_ok prec emax le0.

Notation emin := (3 - emax - prec)%Z.
Notation RUf := (round radix2 (FLT_exp emin prec) Zceil).
Notation r := (bpow radix2 (1 - prec)).
Notation fneg := (IeeeOperations.neg prec emax nan_opp).
Notation tot := (IeeeUpward4MulWalk.tot prec emax).
Notation small := (IeeeUpward4MulWalk.small prec emax nan_mult nan_abs).
Notation plus_kind := (IeeeUpward4MulSteps.plus_kind prec).
Notation minus_kind := IeeeUpward4MulSteps.minus_kind.
Notation sel_zz := IeeeUpward4MulWalk.sel_zz.
Notation sel_sa := IeeeUpward4MulWalk.sel_sa.
Notation sel_sb := IeeeUpward4MulWalk.sel_sb.
Notation sel_pu := (IeeeUpward4MulWalk.sel_pu prec emax).
Notation sel_pn := (IeeeUpward4MulWalk.sel_pn prec emax).
Notation sel_cu := (IeeeUpward4MulWalk.sel_cu prec emax).
Notation sel_cn := (IeeeUpward4MulWalk.sel_cn prec emax).
Notation sel_qu := (IeeeUpward4MulWalk.sel_qu prec emax nan_opp).
Notation sel_qn := (IeeeUpward4MulWalk.sel_qn prec emax nan_opp).
Local Set Default Proof Using "All".

(** * Single values *)

Lemma fneg_finite : forall a : float, finite (fneg a) -> finite a.
Proof. intros a F. unfold finite, IeeeOperations.neg in *. rewrite is_finite_Bopp in F. exact F. Qed.

Lemma fneg_finite' : forall a : float, finite a -> finite (fneg a).
Proof. intros a F. unfold finite, IeeeOperations.neg in *. rewrite is_finite_Bopp. exact F. Qed.

Lemma fneg_val : forall a : float, val (fneg a) = - val a.
Proof. intros a. unfold val, IeeeOperations.neg. apply B2R_Bopp. Qed.

Lemma tot_neg : forall a0 a1 a2 a3 : float,
  tot (fneg a0) (fneg a1) (fneg a2) (fneg a3) = - tot a0 a1 a2 a3.
Proof.
intros. unfold IeeeUpward4MulWalk.tot. rewrite !fneg_val. ring.
Qed.

Lemma xval_tot : forall a0 a1 a2 a3 : float, finite a0 ->
  xval_k [a0; a1; a2; a3] = XFin (tot a0 a1 a2 a3).
Proof.
intros a0 a1 a2 a3 F. rewrite (xval_k_fin prec emax _ _ F). f_equal.
unfold val_k, IeeeUpward4MulWalk.tot. cbn [fold_right]. ring.
Qed.

Lemma val_k_tot : forall a0 a1 a2 a3 : float, val_k [a0; a1; a2; a3] = tot a0 a1 a2 a3.
Proof. intros. unfold val_k, IeeeUpward4MulWalk.tot. cbn [fold_right]. ring. Qed.

Lemma rle_inv : forall x y : R, Rle_bool x y = true -> x <= y.
Proof.
intros x y E. revert E. destruct (Rle_bool_spec x y) as [H|H]; intros E; [exact H|discriminate E].
Qed.

Lemma small_fin : forall p q : float, small p q = true -> finite p /\ finite q.
Proof.
intros p q K.
destruct (IeeeUpward2MulLane.notbig_mul prec emax nan_mult nan_abs p q K) as [A [B _]].
split; assumption.
Qed.

(* What a sign test says of a finite head. *)
Definition sgn (b : bool) (v : R) : Prop := (b = true -> v <= 0) /\ (b = false -> 0 <= v).

Lemma le0_sgn : forall h : float, finite h -> sgn (le0 h) (val h).
Proof.
intros h F. unfold sgn.
destruct h as [s|s|s pl Hpl|s m e He]; try discriminate F.
- unfold val. cbn [B2R]. split; intros _; lra.
- assert (Nn : ~ nan (B754_finite prec emax s m e He)) by (unfold nan; cbn; discriminate).
  assert (Nz : ~ zero (B754_finite prec emax s m e He)) by (intros [s' K]; discriminate K).
  rewrite (le0_ok _ Nn Nz), (upward_xval_finite prec emax _ F). cbn [xlt].
  destruct (Rlt_bool_spec (val (B754_finite prec emax s m e He)) 0) as [K|K];
    split; intros E; try discriminate E; lra.
Qed.

Lemma le0_pinf : le0 (infinity prec emax false) = false.
Proof.
assert (Nn : ~ nan (infinity prec emax false)) by (unfold nan; cbn; discriminate).
assert (Nz : ~ zero (infinity prec emax false)) by (intros [s' K]; discriminate K).
rewrite (le0_ok _ Nn Nz). reflexivity.
Qed.

(* A bound whose head is finite, or tests <= 0, is an upper expansion: +infinity is neither. *)
Lemma bound_exp : forall (h : float) t, upward_bound_k (h :: t) -> finite h \/ le0 h = true ->
  upper_exp (h :: t).
Proof.
intros h t [P|[E _]] [F|T]; [exact P|exact P| |].
- subst h. discriminate F.
- subst h. rewrite le0_pinf in T. discriminate T.
Qed.

(** * Upper expansions of four limbs *)

(* The facts of an upper expansion of four limbs that the lanes use. *)
Definition exp4 (a0 a1 a2 a3 : float) : Prop :=
  finite a0 /\ finite a1 /\ finite a2 /\ finite a3 /\
  val a1 <= 0 /\ val a2 <= 0 /\ val a3 <= 0 /\
  Rabs (val a1) <= r * Rabs (val a0) /\ Rabs (val a2) <= r * Rabs (val a1) /\
  Rabs (val a3) <= r * Rabs (val a2).

Lemma pair_facts : forall h l : float, upper_pair h l -> val l <= 0 /\ Rabs (val l) <= r * Rabs (val h).
Proof.
intros h l [Fh [Fl [E _]]].
unfold ru_real, ieee_emin in E.
split.
- generalize (Upward2RealSum.RU_ge emin prec (val h + val l)). rewrite E. lra.
- exact (IeeeUpward4MulSteps.pair_ratio prec emax (val h) (val l)
           (generic_format_B2R prec emax h) (generic_format_B2R prec emax l) E).
Qed.

Lemma exp4_of : forall a0 a1 a2 a3 : float, upper_exp [a0; a1; a2; a3] -> exp4 a0 a1 a2 a3.
Proof.
intros a0 a1 a2 a3 [F [P _]].
inversion F as [|? ? F0 F']; subst. inversion F' as [|? ? F1 F'']; subst.
inversion F'' as [|? ? F2 F''']; subst. inversion F''' as [|? ? F3 _]; subst.
cbn [upper_pairs] in P. destruct P as [P1 [P2 [P3 _]]].
destruct (pair_facts _ _ P1) as [N1 R1]. destruct (pair_facts _ _ P2) as [N2 R2].
destruct (pair_facts _ _ P3) as [N3 R3].
unfold exp4. repeat (split; [assumption|]). exact R3.
Qed.

(* The sign of the value is the sign of the head. *)
Lemma tot_sign : (4 <= prec)%Z -> forall a0 a1 a2 a3 : float, exp4 a0 a1 a2 a3 ->
  (val a0 <= 0 -> tot a0 a1 a2 a3 <= 0) /\ (0 <= val a0 -> 0 <= tot a0 a1 a2 a3).
Proof.
intros H4 a0 a1 a2 a3 [_ [_ [_ [_ [N1 [N2 [N3 [R1 [R2 R3]]]]]]]]].
unfold IeeeUpward4MulWalk.tot. split; intros S; [lra|].
assert (R8 := IeeeUpward4MulSteps.r_le prec H4). assert (Rp := IeeeUpward4MulSteps.r_pos prec).
assert (K : forall X, 0 <= X -> r * X <= X / 8) by (intros X HX; nra).
rewrite (Rabs_left1 (val a1)) in R1, R2 by exact N1. rewrite (Rabs_left1 (val a2)) in R2, R3 by exact N2.
rewrite (Rabs_left1 (val a3)) in R3 by exact N3. rewrite (Rabs_pos_eq (val a0)) in R1 by exact S.
generalize (K _ S) (K (- val a1) ltac:(lra)) (K (- val a2) ltac:(lra)). lra.
Qed.

Lemma plus_of : forall p0 p1 p2 p3 q0 q1 q2 q3 : float, exp4 p0 p1 p2 p3 -> exp4 q0 q1 q2 q3 ->
  0 <= val p0 -> 0 <= val q0 ->
  plus_kind (val p0) (val p1) (val p2) (val p3) (val q0) (val q1) (val q2) (val q3).
Proof.
intros p0 p1 p2 p3 q0 q1 q2 q3 [_ [_ [_ [_ [N1 [N2 [N3 [R1 [R2 R3]]]]]]]]]
  [_ [_ [_ [_ [M1 [M2 [M3 [S1 [S2 S3]]]]]]]]] P Q.
rewrite (Rabs_pos_eq (val p0)) in R1 by exact P. rewrite (Rabs_pos_eq (val q0)) in S1 by exact Q.
unfold IeeeUpward4MulSteps.plus_kind. repeat (split; [assumption|]). exact S3.
Qed.

Lemma minus_of : forall p0 p1 p2 p3 q0 q1 q2 q3 : float, exp4 p0 p1 p2 p3 -> exp4 q0 q1 q2 q3 ->
  val p0 <= 0 -> val q0 <= 0 ->
  minus_kind (val p0) (val p1) (val p2) (val p3)
    (val (fneg q0)) (val (fneg q1)) (val (fneg q2)) (val (fneg q3)).
Proof.
intros p0 p1 p2 p3 q0 q1 q2 q3 [_ [_ [_ [_ [N1 [N2 [N3 _]]]]]]] [_ [_ [_ [_ [M1 [M2 [M3 _]]]]]]] P Q.
unfold IeeeUpward4MulSteps.minus_kind. rewrite !fneg_val. lra.
Qed.

(** * The operands *)

(* An operand one of whose heads is finite is nonempty, and its bounds are upper expansions when
   each head is finite or tests <= 0. *)
Lemma state_exps :
  forall u0 u1 u2 u3 n0 n1 n2 n3 : float,
  upward_k [u0; u1; u2; u3] [n0; n1; n2; n3] -> finite u0 \/ finite n0 ->
  finite u0 \/ le0 u0 = true -> finite n0 \/ le0 n0 = true ->
  upward_nonempty_k [u0; u1; u2; u3] [n0; n1; n2; n3] /\
  upper_exp [u0; u1; u2; u3] /\ upper_exp [n0; n1; n2; n3].
Proof.
intros u0 u1 u2 u3 n0 n1 n2 n3 [E|N] F Hu Hn.
- exfalso. destruct E as [Nu [Nn _]].
  destruct F as [F|F]; [exact (upwardk_nan_not_finite prec emax u0 Nu F)|].
  exact (upwardk_nan_not_finite prec emax n0 Nn F).
- split; [exact N|]. destruct N as [Bu [Bn _]].
  split; [exact (bound_exp _ _ Bu Hu)|exact (bound_exp _ _ Bn Hn)].
Qed.

Lemma nonempty_le :
  forall u0 u1 u2 u3 n0 n1 n2 n3 : float,
  upward_nonempty_k [u0; u1; u2; u3] [n0; n1; n2; n3] -> finite u0 -> finite n0 ->
  - tot n0 n1 n2 n3 <= tot u0 u1 u2 u3.
Proof.
intros u0 u1 u2 u3 n0 n1 n2 n3 [_ [_ [K _]]] Fu Fn.
rewrite (xval_tot _ _ _ _ Fu), (xval_tot _ _ _ _ Fn) in K. cbn [xopp xle] in K.
revert K. destruct (Rle_bool_spec (- tot n0 n1 n2 n3) (tot u0 u1 u2 u3)) as [L|L]; intros K;
  [exact L|discriminate K].
Qed.

(** * The row of the table *)

Definition cmax_le (a b c d V : R) : Prop := a * c <= V /\ a * d <= V /\ b * c <= V /\ b * d <= V.
Definition cmin_ge (a b c d L : R) : Prop := L <= a * c /\ L <= a * d /\ L <= b * c /\ L <= b * d.

(* On ok, every head is finite or tests <= 0: a used one by the test of its leading product, an
   unused one by the row. *)
Lemma row_heads :
  forall (bx ax dy cy : bool) (xu0 xn0 yu0 yn0 : float),
  sel_zz bx ax dy cy = false ->
  let sa := sel_sa bx ax dy cy in
  let sb := sel_sb bx ax dy cy in
  finite (sel_pu ax cy dy xu0 xn0) ->
  finite (sel_qu sa sb
            (sel_cu bx ax cy yu0 yn0)) ->
  finite (sel_pn ax cy dy xu0 xn0) ->
  finite (sel_qn sa sb
            (sel_cn bx ax cy yu0 yn0)) ->
  (finite xu0 \/ finite xn0) /\ (finite yu0 \/ finite yn0) /\
  (finite xu0 \/ bx = true) /\ (finite xn0 \/ ax = true) /\
  (finite yu0 \/ dy = true) /\ (finite yn0 \/ cy = true).
Proof.
intros bx ax dy cy xu0 xn0 yu0 yn0 Z. cbv zeta. intros A B C D.
destruct bx, ax, dy, cy; cbn [IeeeUpward4MulWalk.sel_zz andb orb negb] in Z; try discriminate Z;
  cbn [IeeeUpward4MulWalk.sel_pu IeeeUpward4MulWalk.sel_pn IeeeUpward4MulWalk.sel_cu
       IeeeUpward4MulWalk.sel_cn IeeeUpward4MulWalk.sel_qu IeeeUpward4MulWalk.sel_qn
       IeeeUpward4MulWalk.sel_sa IeeeUpward4MulWalk.sel_sb andb orb negb] in A, B, C, D;
  repeat match goal with H : finite (fneg _) |- _ => apply fneg_finite in H end;
  repeat split; first [left; assumption | right; assumption | right; reflexivity].
Qed.

(* The row's two lanes: finite operands of the two kinds, the exact products the greatest
   corner and minus the least one. *)
Lemma row_ok : (4 <= prec)%Z ->
  forall (bx ax dy cy : bool)
         (xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 yu0 yu1 yu2 yu3 yn0 yn1 yn2 yn3 : float),
  sel_zz bx ax dy cy = false ->
  sgn bx (val xu0) -> sgn ax (val xn0) -> sgn dy (val yu0) -> sgn cy (val yn0) ->
  exp4 xu0 xu1 xu2 xu3 -> exp4 xn0 xn1 xn2 xn3 -> exp4 yu0 yu1 yu2 yu3 -> exp4 yn0 yn1 yn2 yn3 ->
  - tot xn0 xn1 xn2 xn3 <= tot xu0 xu1 xu2 xu3 -> - tot yn0 yn1 yn2 yn3 <= tot yu0 yu1 yu2 yu3 ->
  let sa := sel_sa bx ax dy cy in
  let sb := sel_sb bx ax dy cy in
  let pu0 := sel_pu ax cy dy xu0 xn0 in
  let pu1 := sel_pu ax cy dy xu1 xn1 in
  let pu2 := sel_pu ax cy dy xu2 xn2 in
  let pu3 := sel_pu ax cy dy xu3 xn3 in
  let pn0 := sel_pn ax cy dy xu0 xn0 in
  let pn1 := sel_pn ax cy dy xu1 xn1 in
  let pn2 := sel_pn ax cy dy xu2 xn2 in
  let pn3 := sel_pn ax cy dy xu3 xn3 in
  let qu0 := sel_qu sa sb (sel_cu bx ax cy yu0 yn0) in
  let qu1 := sel_qu sa sb (sel_cu bx ax cy yu1 yn1) in
  let qu2 := sel_qu sa sb (sel_cu bx ax cy yu2 yn2) in
  let qu3 := sel_qu sa sb (sel_cu bx ax cy yu3 yn3) in
  let qn0 := sel_qn sa sb (sel_cn bx ax cy yu0 yn0) in
  let qn1 := sel_qn sa sb (sel_cn bx ax cy yu1 yn1) in
  let qn2 := sel_qn sa sb (sel_cn bx ax cy yu2 yn2) in
  let qn3 := sel_qn sa sb (sel_cn bx ax cy yu3 yn3) in
  (finite pu0 /\ finite pu1 /\ finite pu2 /\ finite pu3 /\
   finite qu0 /\ finite qu1 /\ finite qu2 /\ finite qu3 /\
   finite pn0 /\ finite pn1 /\ finite pn2 /\ finite pn3 /\
   finite qn0 /\ finite qn1 /\ finite qn2 /\ finite qn3) /\
  (plus_kind (val pu0) (val pu1) (val pu2) (val pu3) (val qu0) (val qu1) (val qu2) (val qu3) \/
   minus_kind (val pu0) (val pu1) (val pu2) (val pu3) (val qu0) (val qu1) (val qu2) (val qu3)) /\
  (plus_kind (val pn0) (val pn1) (val pn2) (val pn3) (val qn0) (val qn1) (val qn2) (val qn3) \/
   minus_kind (val pn0) (val pn1) (val pn2) (val pn3) (val qn0) (val qn1) (val qn2) (val qn3)) /\
  cmax_le (- tot xn0 xn1 xn2 xn3) (tot xu0 xu1 xu2 xu3) (- tot yn0 yn1 yn2 yn3) (tot yu0 yu1 yu2 yu3)
    (tot pu0 pu1 pu2 pu3 * tot qu0 qu1 qu2 qu3) /\
  cmin_ge (- tot xn0 xn1 xn2 xn3) (tot xu0 xu1 xu2 xu3) (- tot yn0 yn1 yn2 yn3) (tot yu0 yu1 yu2 yu3)
    (- (tot pn0 pn1 pn2 pn3 * tot qn0 qn1 qn2 qn3)).
Proof.
intros H4 bx ax dy cy xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 yu0 yu1 yu2 yu3 yn0 yn1 yn2 yn3 Z
  [Sx1 Sx0] [Sa1 Sa0] [Sd1 Sd0] [Sc1 Sc0] Exu Exn Eyu Eyn Lx Ly.
cbv zeta.
destruct (tot_sign H4 _ _ _ _ Exu) as [Txu1 Txu0].
destruct (tot_sign H4 _ _ _ _ Exn) as [Txn1 Txn0].
destruct (tot_sign H4 _ _ _ _ Eyu) as [Tyu1 Tyu0].
destruct (tot_sign H4 _ _ _ _ Eyn) as [Tyn1 Tyn0].
pose proof Exu as [Fxu0 [Fxu1 [Fxu2 [Fxu3 _]]]]. pose proof Exn as [Fxn0 [Fxn1 [Fxn2 [Fxn3 _]]]].
pose proof Eyu as [Fyu0 [Fyu1 [Fyu2 [Fyu3 _]]]]. pose proof Eyn as [Fyn0 [Fyn1 [Fyn2 [Fyn3 _]]]].
(* A nonempty operand one of whose heads is <= 0 has its other head >= 0 (both are 0 when both
   heads test <= 0: the operand is {0}). *)
assert (Dxu : val xn0 <= 0 -> 0 <= val xu0).
{ intros S. specialize (Txn1 S). destruct Exu as [_ [_ [_ [_ [N1 [N2 [N3 _]]]]]]].
  unfold IeeeUpward4MulWalk.tot in *. lra. }
assert (Dxn : val xu0 <= 0 -> 0 <= val xn0).
{ intros S. specialize (Txu1 S). destruct Exn as [_ [_ [_ [_ [N1 [N2 [N3 _]]]]]]].
  unfold IeeeUpward4MulWalk.tot in *. lra. }
assert (Dyu : val yn0 <= 0 -> 0 <= val yu0).
{ intros S. specialize (Tyn1 S). destruct Eyu as [_ [_ [_ [_ [N1 [N2 [N3 _]]]]]]].
  unfold IeeeUpward4MulWalk.tot in *. lra. }
assert (Dyn : val yu0 <= 0 -> 0 <= val yn0).
{ intros S. specialize (Tyu1 S). destruct Eyn as [_ [_ [_ [_ [N1 [N2 [N3 _]]]]]]].
  unfold IeeeUpward4MulWalk.tot in *. lra. }
destruct bx, ax, dy, cy; cbn [IeeeUpward4MulWalk.sel_zz andb orb negb] in Z; try discriminate Z;
  cbn [IeeeUpward4MulWalk.sel_pu IeeeUpward4MulWalk.sel_pn IeeeUpward4MulWalk.sel_cu
       IeeeUpward4MulWalk.sel_cn IeeeUpward4MulWalk.sel_qu IeeeUpward4MulWalk.sel_qn
       IeeeUpward4MulWalk.sel_sa IeeeUpward4MulWalk.sel_sb andb orb negb];
  repeat match goal with
         | K : true = true -> _ |- _ => specialize (K eq_refl)
         | K : false = false -> _ |- _ => specialize (K eq_refl)
         | K : true = false -> _ |- _ => clear K
         | K : false = true -> _ |- _ => clear K
         end;
  repeat match goal with
         | K : val ?a <= 0 -> _, L : val ?a <= 0 |- _ => specialize (K L)
         | K : 0 <= val ?a -> _, L : 0 <= val ?a |- _ => specialize (K L)
         end;
  rewrite ?tot_neg;
  (split; [repeat split; first [assumption | apply fneg_finite'; assumption]|]);
  (split; [first [left; apply plus_of; assumption | right; apply minus_of; assumption]|]);
  (split; [first [left; apply plus_of; assumption | right; apply minus_of; assumption]|]);
  unfold cmax_le, cmin_ge; repeat split; nra.
Qed.

(** * The bounds of the exact range *)

Lemma hi_le : forall A B C D V : R, A <= V -> B <= V -> C <= V -> D <= V ->
  xle (xmax (xmax (XFin A) (XFin B)) (xmax (XFin C) (XFin D))) (XFin V) = true.
Proof.
intros A B C D V HA HB HC HD.
destruct (xmax_cases (XFin A) (XFin B)) as [E1|E1]; rewrite E1;
  destruct (xmax_cases (XFin C) (XFin D)) as [E2|E2]; rewrite E2;
  match goal with |- xle (xmax ?P ?Q) _ = true => destruct (xmax_cases P Q) as [E3|E3] end;
  rewrite E3; cbn [xle]; apply Rle_bool_true; assumption.
Qed.

Lemma lo_ge : forall A B C D L : R, L <= A -> L <= B -> L <= C -> L <= D ->
  xle (XFin L) (xmin (xmin (XFin A) (XFin B)) (xmin (XFin C) (XFin D))) = true.
Proof.
intros A B C D L HA HB HC HD.
destruct (xmin_cases (XFin A) (XFin B)) as [E1|E1]; rewrite E1;
  destruct (xmin_cases (XFin C) (XFin D)) as [E2|E2]; rewrite E2;
  match goal with |- xle _ (xmin ?P ?Q) = true => destruct (xmin_cases P Q) as [E3|E3] end;
  rewrite E3; cbn [xle]; apply Rle_bool_true; assumption.
Qed.

(* Nonempty operands with finite heads, and two bounds above the corners: the four conclusions. *)
Lemma finish :
  forall (xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 yu0 yu1 yu2 yu3 yn0 yn1 yn2 yn3 : float)
         (zu0 zu1 zu2 zu3 zn0 zn1 zn2 zn3 : float) (VU VN : R),
  upward_nonempty_k [xu0; xu1; xu2; xu3] [xn0; xn1; xn2; xn3] ->
  upward_nonempty_k [yu0; yu1; yu2; yu3] [yn0; yn1; yn2; yn3] ->
  finite xu0 -> finite xn0 -> finite yu0 -> finite yn0 ->
  upward_bound_k [zu0; zu1; zu2; zu3] -> upward_bound_k [zn0; zn1; zn2; zn3] ->
  xle (XFin VU) (xval_k [zu0; zu1; zu2; zu3]) = true ->
  xle (XFin VN) (xval_k [zn0; zn1; zn2; zn3]) = true ->
  cmax_le (- tot xn0 xn1 xn2 xn3) (tot xu0 xu1 xu2 xu3) (- tot yn0 yn1 yn2 yn3) (tot yu0 yu1 yu2 yu3) VU ->
  cmin_ge (- tot xn0 xn1 xn2 xn3) (tot xu0 xu1 xu2 xu3) (- tot yn0 yn1 yn2 yn3) (tot yu0 yu1 yu2 yu3) (- VN) ->
  let X := in_upward_k [xu0; xu1; xu2; xu3] [xn0; xn1; xn2; xn3] in
  let Y := in_upward_k [yu0; yu1; yu2; yu3] [yn0; yn1; yn2; yn3] in
  upward_k [zu0; zu1; zu2; zu3] [zn0; zn1; zn2; zn3] /\
  (upward_empty_k [zu0; zu1; zu2; zu3] [zn0; zn1; zn2; zn3] <->
   upward_empty_k [xu0; xu1; xu2; xu3] [xn0; xn1; xn2; xn3] \/
   upward_empty_k [yu0; yu1; yu2; yu3] [yn0; yn1; yn2; yn3]) /\
  (forall x y : R, X x -> Y y -> in_upward_k [zu0; zu1; zu2; zu3] [zn0; zn1; zn2; zn3] (x * y)) /\
  (upward_bounded_k [zu0; zu1; zu2; zu3] [zn0; zn1; zn2; zn3] ->
   forall z : R, range_2 Rmult X Y z -> Rabs z <= omega prec emax).
Proof.
intros xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 yu0 yu1 yu2 yu3 yn0 yn1 yn2 yn3
  zu0 zu1 zu2 zu3 zn0 zn1 zn2 zn3 VU VN NX NY Fxu Fxn Fyu Fyn Bu Bn Lu Ln CU CN.
cbv zeta.
set (a := xopp (xval_k [xn0; xn1; xn2; xn3])). set (b := xval_k [xu0; xu1; xu2; xu3]).
set (c := xopp (xval_k [yn0; yn1; yn2; yn3])). set (d := xval_k [yu0; yu1; yu2; yu3]).
assert (CX : upward_k [xu0; xu1; xu2; xu3] [xn0; xn1; xn2; xn3]) by (right; exact NX).
assert (CY : upward_k [yu0; yu1; yu2; yu3] [yn0; yn1; yn2; yn3]) by (right; exact NY).
apply (upwardk_binary_facts prec emax Rmult xu0 xn0 yu0 yn0 zu0 zn0
         [xu1; xu2; xu3] [xn1; xn2; xn3] [yu1; yu2; yu3] [yn1; yn2; yn3] [zu1; zu2; zu3] [zn1; zn2; zn3]
         (xmin (xmin (xmul0 a c) (xmul0 a d)) (xmin (xmul0 b c) (xmul0 b d)))
         (xmax (xmax (xmul0 a c) (xmul0 a d)) (xmax (xmul0 b c) (xmul0 b d))) CX CY).
- intros [EX|EY]; exfalso.
  + exact (upward_empty_not_nonempty_k prec emax _ _ _ _ EX NX).
  + exact (upward_empty_not_nonempty_k prec emax _ _ _ _ EY NY).
- intros _ _. destruct NX as [_ [_ Xx]]. destruct NY as [_ [_ Xy]].
  split; [exact (range_mul_lower a b c d Xx Xy)|].
  split; [exact (range_mul_upper a b c d Xx Xy)|].
  split; [exact Bu|split; [exact Bn|]].
  unfold a, b, c, d. rewrite (xval_tot _ _ _ _ Fxu), (xval_tot _ _ _ _ Fxn).
  rewrite (xval_tot _ _ _ _ Fyu), (xval_tot _ _ _ _ Fyn). cbn [xopp xmul0].
  destruct CU as [U1 [U2 [U3 U4]]]. destruct CN as [N1 [N2 [N3 N4]]].
  split.
  + apply (xle_trans _ (XFin (- VN))).
    * change (XFin (- VN)) with (xopp (XFin VN)). apply xle_opp. exact Ln.
    * apply lo_ge; assumption.
  + apply (xle_trans _ (XFin VU)); [apply hi_le; assumption|exact Lu].
Qed.

(* Both operands across 0: the four candidates' lanes and their lexmax above the corners. *)
Lemma zz_corners : forall XU XN YU YN KU KN HU HN MU MN : R,
  0 <= XU -> 0 <= XN -> 0 <= YU -> 0 <= YN ->
  XN * YN <= KU -> XN * YU <= KN -> XU * YU <= HU -> XU * YN <= HN ->
  KU <= MU -> HU <= MU -> KN <= MN -> HN <= MN ->
  cmax_le (- XN) XU (- YN) YU MU /\ cmin_ge (- XN) XU (- YN) YU (- MN).
Proof. intros. unfold cmax_le, cmin_ge. repeat split; nra. Qed.

(** * The two fast paths and the slow path *)

Lemma mul4_main : (4 <= prec)%Z ->
  forall (xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 yu0 yu1 yu2 yu3 yn0 yn1 yn2 yn3 : float)
         (zu0 zu1 zu2 zu3 zn0 zn1 zn2 zn3 : float),
  upward_k [xu0; xu1; xu2; xu3] [xn0; xn1; xn2; xn3] ->
  upward_k [yu0; yu1; yu2; yu3] [yn0; yn1; yn2; yn3] ->
  IeeeUpward4MulWalk.mul4_parts prec emax nan_mult nan_opp nan_abs nan_const max_nl
    (le0 xu0) (le0 xn0) (le0 yu0) (le0 yn0)
    xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 yu0 yu1 yu2 yu3 yn0 yn1 yn2 yn3
    zu0 zu1 zu2 zu3 zn0 zn1 zn2 zn3 ->
  let X := in_upward_k [xu0; xu1; xu2; xu3] [xn0; xn1; xn2; xn3] in
  let Y := in_upward_k [yu0; yu1; yu2; yu3] [yn0; yn1; yn2; yn3] in
  upward_k [zu0; zu1; zu2; zu3] [zn0; zn1; zn2; zn3] /\
  (upward_empty_k [zu0; zu1; zu2; zu3] [zn0; zn1; zn2; zn3] <->
   upward_empty_k [xu0; xu1; xu2; xu3] [xn0; xn1; xn2; xn3] \/
   upward_empty_k [yu0; yu1; yu2; yu3] [yn0; yn1; yn2; yn3]) /\
  (forall x y : R, X x -> Y y -> in_upward_k [zu0; zu1; zu2; zu3] [zn0; zn1; zn2; zn3] (x * y)) /\
  (upward_bounded_k [zu0; zu1; zu2; zu3] [zn0; zn1; zn2; zn3] ->
   forall z : R, range_2 Rmult X Y z -> Rabs z <= omega prec emax).
Proof.
intros H4 xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 yu0 yu1 yu2 yu3 yn0 yn1 yn2 yn3
  zu0 zu1 zu2 zu3 zn0 zn1 zn2 zn3 CX CY W.
unfold IeeeUpward4MulWalk.mul4_parts in W. cbv zeta in W.
destruct W as [ok [okz [fu0 [fu1 [fu2 [fu3 [fn0 [fn1 [fn2 [fn3 [ku0 [ku1 [ku2 [ku3 [kn0 [kn1 [kn2 [kn3
  [hu0 [hu1 [hu2 [hu3 [hn0 [hn1 [hn2 [hn3 [mu0 [mu1 [mu2 [mu3 [mn0 [mn1 [mn2 [mn3
  [su0 [su1 [su2 [su3 [sn0 [sn1 [sn2 [sn3 W]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
destruct W as [Eok [Eokz [Esp [Lfu [Lfn [Lku [Lkn [Lhu [Lhn [LXu [LXn
  [Ezu0 [Ezn0 [Ezu1 [Ezn1 [Ezu2 [Ezn2 [Ezu3 Ezn3]]]]]]]]]]]]]]]]]].
destruct ok.
- (* ok: the row's lanes *)
  cbv iota in Ezu0, Ezn0, Ezu1, Ezn1, Ezu2, Ezn2, Ezu3, Ezn3. subst zu0 zn0 zu1 zn1 zu2 zn2 zu3 zn3.
  symmetry in Eok. apply andb_prop in Eok. destruct Eok as [Z Eok].
  apply negb_true_iff in Z. apply negb_true_iff in Eok. apply orb_false_iff in Eok.
  destruct Eok as [Su Sn]. apply negb_false_iff in Su. apply negb_false_iff in Sn.
  destruct (small_fin _ _ Su) as [Fpu0 Fqu0]. destruct (small_fin _ _ Sn) as [Fpn0 Fqn0].
  destruct (row_heads (le0 xu0) (le0 xn0) (le0 yu0) (le0 yn0) xu0 xn0 yu0 yn0 Z Fpu0 Fqu0 Fpn0 Fqn0)
    as [Hx [Hy [Hxu [Hxn [Hyu Hyn]]]]].
  destruct (state_exps _ _ _ _ _ _ _ _ CX Hx Hxu Hxn) as [NX [Uxu Uxn]].
  destruct (state_exps _ _ _ _ _ _ _ _ CY Hy Hyu Hyn) as [NY [Uyu Uyn]].
  assert (Exu := exp4_of _ _ _ _ Uxu). assert (Exn := exp4_of _ _ _ _ Uxn).
  assert (Eyu := exp4_of _ _ _ _ Uyu). assert (Eyn := exp4_of _ _ _ _ Uyn).
  assert (Fxu := proj1 Exu). assert (Fxn := proj1 Exn).
  assert (Fyu := proj1 Eyu). assert (Fyn := proj1 Eyn).
  destruct (row_ok H4 (le0 xu0) (le0 xn0) (le0 yu0) (le0 yn0)
              xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 yu0 yu1 yu2 yu3 yn0 yn1 yn2 yn3 Z
              (le0_sgn _ Fxu) (le0_sgn _ Fxn) (le0_sgn _ Fyu) (le0_sgn _ Fyn) Exu Exn Eyu Eyn
              (nonempty_le _ _ _ _ _ _ _ _ NX Fxu Fxn) (nonempty_le _ _ _ _ _ _ _ _ NY Fyu Fyn))
    as [[F0 [F1 [F2 [F3 [F4 [F5 [F6 [F7 [F8 [F9 [F10 [F11 [F12 [F13 [F14 F15]]]]]]]]]]]]]]] [Ku [Kn [CU CN]]]].
  destruct (Lfu F0 F1 F2 F3 F4 F5 F6 F7 Ku Su) as [_ [Bu Lu]].
  destruct (Lfn F8 F9 F10 F11 F12 F13 F14 F15 Kn Sn) as [_ [Bn Ln]].
  exact (finish _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ NX NY Fxu Fxn Fyu Fyn
           Bu Bn Lu Ln CU CN).
- destruct okz.
  + (* okz: both operands across 0, the lexmax of k and h *)
    cbv iota in Ezu0, Ezn0, Ezu1, Ezn1, Ezu2, Ezn2, Ezu3, Ezn3.
    subst zu0 zn0 zu1 zn1 zu2 zn2 zu3 zn3.
    symmetry in Eokz. apply andb_prop in Eokz. destruct Eokz as [Z Eokz].
    apply negb_true_iff in Eokz. apply orb_false_iff in Eokz. destruct Eokz as [Ek Eh].
    apply orb_false_iff in Ek. apply orb_false_iff in Eh.
    destruct Ek as [Sku Skn]. destruct Eh as [Shu Shn].
    apply negb_false_iff in Sku. apply negb_false_iff in Skn.
    apply negb_false_iff in Shu. apply negb_false_iff in Shn.
    destruct (small_fin _ _ Sku) as [Fxn Fyn]. destruct (small_fin _ _ Shu) as [Fxu Fyu].
    unfold IeeeUpward4MulWalk.sel_zz in Z.
    apply andb_prop in Z. destruct Z as [Zx Zy]. apply andb_prop in Zx. apply andb_prop in Zy.
    destruct Zx as [Ax Bx]. destruct Zy as [Cy Dy].
    apply negb_true_iff in Ax. apply negb_true_iff in Bx.
    apply negb_true_iff in Cy. apply negb_true_iff in Dy.
    destruct (state_exps _ _ _ _ _ _ _ _ CX (or_introl Fxu) (or_introl Fxu) (or_introl Fxn))
      as [NX [Uxu Uxn]].
    destruct (state_exps _ _ _ _ _ _ _ _ CY (or_introl Fyu) (or_introl Fyu) (or_introl Fyn))
      as [NY [Uyu Uyn]].
    assert (Exu := exp4_of _ _ _ _ Uxu). assert (Exn := exp4_of _ _ _ _ Uxn).
    assert (Eyu := exp4_of _ _ _ _ Uyu). assert (Eyn := exp4_of _ _ _ _ Uyn).
    assert (Pxu := proj2 (le0_sgn _ Fxu) Bx). assert (Pxn := proj2 (le0_sgn _ Fxn) Ax).
    assert (Pyu := proj2 (le0_sgn _ Fyu) Dy). assert (Pyn := proj2 (le0_sgn _ Fyn) Cy).
    pose proof Exu as [_ [Fxu1 [Fxu2 [Fxu3 _]]]]. pose proof Exn as [_ [Fxn1 [Fxn2 [Fxn3 _]]]].
    pose proof Eyu as [_ [Fyu1 [Fyu2 [Fyu3 _]]]]. pose proof Eyn as [_ [Fyn1 [Fyn2 [Fyn3 _]]]].
    destruct (Lku Fxn Fxn1 Fxn2 Fxn3 Fyn Fyn1 Fyn2 Fyn3
                (or_introl (plus_of _ _ _ _ _ _ _ _ Exn Eyn Pxn Pyn)) Sku) as [Gku [Bku Lku']].
    destruct (Lkn Fxn Fxn1 Fxn2 Fxn3 Fyu Fyu1 Fyu2 Fyu3
                (or_introl (plus_of _ _ _ _ _ _ _ _ Exn Eyu Pxn Pyu)) Skn) as [Gkn [Bkn Lkn']].
    destruct (Lhu Fxu Fxu1 Fxu2 Fxu3 Fyu Fyu1 Fyu2 Fyu3
                (or_introl (plus_of _ _ _ _ _ _ _ _ Exu Eyu Pxu Pyu)) Shu) as [Ghu [Bhu Lhu']].
    destruct (Lhn Fxu Fxu1 Fxu2 Fxu3 Fyn Fyn1 Fyn2 Fyn3
                (or_introl (plus_of _ _ _ _ _ _ _ _ Exu Eyn Pxu Pyn)) Shn) as [Ghn [Bhn Lhn']].
    destruct (LXu (upward_bound_k_finite prec emax _ _ Bku Gku)
                  (upward_bound_k_finite prec emax _ _ Bhu Ghu)) as [Mu [Mu1 Mu2]].
    destruct (LXn (upward_bound_k_finite prec emax _ _ Bkn Gkn)
                  (upward_bound_k_finite prec emax _ _ Bhn Ghn)) as [Mn [Mn1 Mn2]].
    assert (Bmu : upward_bound_k [mu0; mu1; mu2; mu3] /\ finite mu0)
      by (destruct Mu as [E|E]; injection E as E0 E1 E2 E3; subst mu0 mu1 mu2 mu3;
          split; assumption).
    assert (Bmn : upward_bound_k [mn0; mn1; mn2; mn3] /\ finite mn0)
      by (destruct Mn as [E|E]; injection E as E0 E1 E2 E3; subst mn0 mn1 mn2 mn3;
          split; assumption).
    destruct Bmu as [Bmu Gmu]. destruct Bmn as [Bmn Gmn].
    rewrite (xval_tot _ _ _ _ Gku) in Lku'. rewrite (xval_tot _ _ _ _ Gkn) in Lkn'.
    rewrite (xval_tot _ _ _ _ Ghu) in Lhu'. rewrite (xval_tot _ _ _ _ Ghn) in Lhn'.
    cbn [xle] in Lku', Lkn', Lhu', Lhn'.
    apply rle_inv in Lku'. apply rle_inv in Lkn'. apply rle_inv in Lhu'. apply rle_inv in Lhn'.
    rewrite !val_k_tot in Mu1, Mu2, Mn1, Mn2.
    assert (Txu := proj2 (tot_sign H4 _ _ _ _ Exu) Pxu).
    assert (Txn := proj2 (tot_sign H4 _ _ _ _ Exn) Pxn).
    assert (Tyu := proj2 (tot_sign H4 _ _ _ _ Eyu) Pyu).
    assert (Tyn := proj2 (tot_sign H4 _ _ _ _ Eyn) Pyn).
    assert (Lmu : xle (XFin (tot mu0 mu1 mu2 mu3)) (xval_k [mu0; mu1; mu2; mu3]) = true).
    { rewrite (xval_tot _ _ _ _ Gmu). cbn [xle]. apply Rle_bool_true. lra. }
    assert (Lmn : xle (XFin (tot mn0 mn1 mn2 mn3)) (xval_k [mn0; mn1; mn2; mn3]) = true).
    { rewrite (xval_tot _ _ _ _ Gmn). cbn [xle]. apply Rle_bool_true. lra. }
    destruct (zz_corners _ _ _ _ _ _ _ _ _ _ Txu Txn Tyu Tyn Lku' Lkn' Lhu' Lhn' Mu1 Mu2 Mn1 Mn2)
      as [CU CN].
    exact (finish _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ NX NY Fxu Fxn Fyu Fyn
             Bmu Bmn Lmu Lmn CU CN).
  + (* the slow path *)
    cbv iota in Ezu0, Ezn0, Ezu1, Ezn1, Ezu2, Ezn2, Ezu3, Ezn3.
    subst zu0 zn0 zu1 zn1 zu2 zn2 zu3 zn3.
    generalize (IeeeUpward4MulSpecial.upward_mul_special_4_correct prec emax prec_gt_0_
                  prec_lt_emax_ nan_mult nan_opp nan_const max_nl max_ok
                  xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 yu0 yu1 yu2 yu3 yn0 yn1 yn2 yn3 CX CY).
    rewrite <- Esp. cbv beta iota zeta. intros H. exact H.
Qed.

End Mul4.

Theorem upward_mul_4_correct : upward_mul_4_spec.
Proof.
intros prec emax Hp He nan_plus nan_minus nan_mult nan_fma nan_opp nan_abs nan_const min_nl max_nl
  Hmin Hmax le0 Hle0 H4 xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 yu0 yu1 yu2 yu3 yn0 yn1 yn2 yn3 CX CY.
generalize (IeeeUpward4MulWalk.upward_mul_4_parts prec emax nan_plus nan_minus nan_mult nan_fma
              nan_opp nan_abs nan_const min_nl max_nl Hmin Hmax le0 H4
              xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 yu0 yu1 yu2 yu3 yn0 yn1 yn2 yn3 _ eq_refl).
destruct (Upward4Model.upward_mul_4 prec emax nan_plus nan_minus nan_mult nan_fma nan_opp nan_abs
            nan_const min_nl max_nl le0 xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 yu0 yu1 yu2 yu3 yn0 yn1 yn2 yn3)
  as [[[[[[[zu0 zu1] zu2] zu3] zn0] zn1] zn2] zn3].
intros W. cbv beta iota in W. cbv beta iota zeta.
exact (mul4_main prec emax nan_plus nan_minus nan_mult nan_fma nan_opp nan_abs nan_const min_nl
         max_nl Hmin Hmax le0 Hle0 H4 xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 yu0 yu1 yu2 yu3 yn0 yn1 yn2 yn3
         zu0 zu1 zu2 zu3 zn0 zn1 zn2 zn3 CX CY W).
Qed.
