(* The theorems of the generated statements of the two-limb sum family of the round-up interval
   (proofs/gen/Upward2Statements.v; docs/developer/design/upward-multi.md, "Statements"), in the
   IEEE model on all values: finite limbs, signed zeros, infinities, NaN and overflow, every
   choice of the NaN each operation returns, every min_nl and max_nl with their properties.

   Each theorem has exactly the generated statement as its type (the audit, Upward2Audit.v,
   checks it):
   - upward_add_2_correct: upward_add_2_spec. The kernel is its two lanes
     (IeeeUpward2SumLane.upward_add_2_lanes); on an empty operand each lane has a NaN head and
     the second limb +0 (add_lane_nan); on nonempty operands each lane is a bound at least the
     sum of the operands' bounds on its side (add_lane_bound), which are the bounds of the exact
     range (IeeeInterval1.range_add_lower, range_add_upper); on bounded operands whose exact
     bounds are within 2^(emax-1), the excess of each lane is at most 64 u^2 |v| + 16 eta
     (upward_add_2_in_range). IeeeUpward2SumFacts.upward2_binary_facts turns these into I1, I2,
     I3, I4' and I5'.
   - upward_sub_2_correct: upward_sub_2_spec. The kernel is upward_add_2 of x and of y with its
     bounds exchanged (upward_sub_2_add), so its lanes are those of the sum, on the bounds of the
     exact range of x - y (range_sub_lower, range_sub_upper).
   - upward_neg_2_correct: upward_neg_2_spec. The kernel exchanges the bounds: they are the
     bounds of the exact range of -x (upward2_range_neg), and the members of a bounded x are
     within Omega (upward2_bounded_members).
   - upward_add_num_2_correct: upward_add_num_2_spec. On a finite t, the two lanes of the sum
     with a number (t on lane 0, -t on lane 1; IeeeUpward2SumLane.add_num_lane_bound,
     add_num_lane_in_range) on the bounds of x + [t, t] (upward2_range_add_num); on a t that is
     infinite or a NaN, the select gives +infinity on both lanes, and x + t is the whole line
     (upward2_range_add_whole). IeeeUpward2SumFacts.upward2_number_facts gives the five
     conclusions.
   - upward_width_2_correct and upward_radius_2_correct: upward_width_2_spec and
     upward_radius_2_spec. The width is the head of the upper lane of x + (-x)
     (upward_width_2_lane): NaN on an empty x, +infinity on an unbounded one
     (upward2_width_unbounded), and on a bounded one a bound at least the width W >= 0, finite
     and at most RU(W + A W + B) in range (upward2_width_lane: the head of an upper pair is
     RU(h + l), and RU is monotone). The radius is the width times up(1/2) = 1/2 rounded up:
     at least W / 2, and at most RU(RU(W + A W + B) / 2) in range. *)
From Stdlib Require Import Reals ZArith Lia Lra.
From Flocq Require Import Core Binary.
From Kairn Require Import IeeeVocabulary IeeeIntervalVocabulary IeeeInterval1 IeeeDirected.
From Kairn Require Import IeeeUpwardVocabulary IeeeUpwardVocabulary2 IeeeUpwardOps.
From Kairn Require IeeeOps IeeeOperations IeeeUpwardOperations.
From Kairn Require Import IeeeUpward2SumFacts IeeeUpward2SumLane.
From Kairn.Gen Require Import Upward2Statements.
From Kairn.Gen Require Upward2Model.
Open Scope R_scope.

(* The upper bound of the exact range of a sum of two states, and its opposite lower bound, are
   real numbers when the states are bounded. *)
Lemma upward2_lower_real :
  forall (prec emax : Z) (xh xl yh yl : binary_float prec emax) (r : R),
  finite xh -> finite yh ->
  xadd (xopp (xval_2 xh xl)) (xopp (xval_2 yh yl)) = XFin r ->
  r = - ((val xh + val xl) + (val yh + val yl)).
Proof.
intros prec emax xh xl yh yl r Fx Fy E.
rewrite (upward2_xval_fin prec emax xh xl Fx), (upward2_xval_fin prec emax yh yl Fy) in E.
cbn in E. injection E as E. rewrite <- E. ring.
Qed.

Lemma upward2_upper_real :
  forall (prec emax : Z) (xh xl yh yl : binary_float prec emax) (r : R),
  finite xh -> finite yh ->
  xadd (xval_2 xh xl) (xval_2 yh yl) = XFin r ->
  r = (val xh + val xl) + (val yh + val yl).
Proof.
intros prec emax xh xl yh yl r Fx Fy E.
rewrite (upward2_xval_fin prec emax xh xl Fx), (upward2_xval_fin prec emax yh yl Fy) in E.
cbn in E. injection E as E. rewrite <- E. reflexivity.
Qed.

Theorem upward_add_2_correct : upward_add_2_spec.
Proof.
intros prec emax Hp He nan_plus nan_minus nan_abs min_nl max_nl Hmin Hmax Hp6
  xuh xul xnh xnl yuh yul ynh ynl CX CY.
rewrite (upward_add_2_lanes prec emax nan_plus nan_minus nan_abs min_nl max_nl).
destruct (add_lane prec emax nan_plus nan_minus nan_abs min_nl max_nl xuh xul yuh yul)
  as [zuh zul] eqn:Eu.
destruct (add_lane prec emax nan_plus nan_minus nan_abs min_nl max_nl xnh xnl ynh ynl)
  as [znh znl] eqn:En.
cbn [fst snd]. cbv beta iota zeta.
apply (upward2_binary_facts prec emax Rplus
         (64 * bpow radix2 (- prec) ^ 2) (16 * bpow radix2 (ieee_emin prec emax))
         xuh xul xnh xnl yuh yul ynh ynl zuh zul znh znl
         (xadd (xopp (xval_2 xnh xnl)) (xopp (xval_2 ynh ynl)))
         (xadd (xval_2 xuh xul) (xval_2 yuh yul)) CX CY).
- (* an empty operand: NaN heads, second limbs +0 *)
  intros EXY.
  assert (Nu : nan xuh \/ nan yuh) by (destruct EXY as [[N _]|[N _]]; [left|right]; exact N).
  assert (Nn : nan xnh \/ nan ynh) by (destruct EXY as [[_ [N _]]|[_ [N _]]]; [left|right]; exact N).
  destruct (add_lane_nan prec emax nan_plus nan_minus nan_abs min_nl max_nl xuh xul yuh yul Nu) as [Au Bu].
  destruct (add_lane_nan prec emax nan_plus nan_minus nan_abs min_nl max_nl xnh xnl ynh ynl Nn) as [An Bn].
  rewrite Eu in Au, Bu. rewrite En in An, Bn. cbn [fst snd] in Au, Bu, An, Bn. subst zul znl.
  split; [exact Au|split; [exact An|split; right; exists false; reflexivity]].
- (* nonempty operands: each lane a bound above the exact bound on its side *)
  intros NX NY. pose proof NX as [Bxu [Bxn Xx]]. pose proof NY as [Byu [Byn Xy]].
  destruct (add_lane_bound prec emax nan_plus nan_minus nan_abs min_nl max_nl Hmin Hmax
              xuh xul yuh yul Bxu Byu) as [Bu Lu].
  destruct (add_lane_bound prec emax nan_plus nan_minus nan_abs min_nl max_nl Hmin Hmax
              xnh xnl ynh ynl Bxn Byn) as [Bn Ln].
  rewrite Eu in Bu, Lu. rewrite En in Bn, Ln. cbn [fst snd] in Bu, Lu, Bn, Ln.
  split; [exact (range_add_lower _ _ _ _ Xx Xy)|].
  split; [exact (range_add_upper _ _ _ _ Xx Xy)|].
  split; [exact Bu|split; [exact Bn|split; [|exact Lu]]].
  rewrite xadd_opp. apply xle_opp. exact Ln.
- (* bounded operands: the excess of each lane *)
  intros BX BY rlo rhi Elo Ehi Blo Bhi.
  destruct (upward2_bounded_pairs prec emax _ _ _ _ CX BX) as [Pxu Pxn].
  destruct (upward2_bounded_pairs prec emax _ _ _ _ CY BY) as [Pyu Pyn].
  apply (upward2_lower_real prec emax _ _ _ _ _ (proj1 Pxn) (proj1 Pyn)) in Elo.
  apply (upward2_upper_real prec emax _ _ _ _ _ (proj1 Pxu) (proj1 Pyu)) in Ehi.
  subst rlo rhi. rewrite Rabs_Ropp in Blo |- *.
  generalize (upward_add_2_in_range prec emax nan_plus nan_minus nan_abs min_nl max_nl Hmin Hmax Hp6
                xuh xul xnh xnl yuh yul ynh ynl Pxu Pxn Pyu Pyn Bhi Blo).
  rewrite (upward_add_2_lanes prec emax nan_plus nan_minus nan_abs min_nl max_nl), Eu, En.
  cbn [fst snd]. cbv beta iota.
  intros [Fu [Fn [Ku Kn]]]. split; [split; assumption|split; lra].
Qed.

Theorem upward_sub_2_correct : upward_sub_2_spec.
Proof.
intros prec emax Hp He nan_plus nan_minus nan_abs min_nl max_nl Hmin Hmax Hp6
  xuh xul xnh xnl yuh yul ynh ynl CX CY.
rewrite (upward_sub_2_add prec emax nan_plus nan_minus nan_abs min_nl max_nl).
rewrite (upward_add_2_lanes prec emax nan_plus nan_minus nan_abs min_nl max_nl).
destruct (add_lane prec emax nan_plus nan_minus nan_abs min_nl max_nl xuh xul ynh ynl)
  as [zuh zul] eqn:Eu.
destruct (add_lane prec emax nan_plus nan_minus nan_abs min_nl max_nl xnh xnl yuh yul)
  as [znh znl] eqn:En.
cbn [fst snd]. cbv beta iota zeta.
apply (upward2_binary_facts prec emax Rminus
         (64 * bpow radix2 (- prec) ^ 2) (16 * bpow radix2 (ieee_emin prec emax))
         xuh xul xnh xnl yuh yul ynh ynl zuh zul znh znl
         (xadd (xopp (xval_2 xnh xnl)) (xopp (xval_2 yuh yul)))
         (xadd (xval_2 xuh xul) (xval_2 ynh ynl)) CX CY).
- (* an empty operand: NaN heads, second limbs +0 *)
  intros EXY.
  assert (Nu : nan xuh \/ nan ynh)
    by (destruct EXY as [[N _]|[_ [N _]]]; [left|right]; exact N).
  assert (Nn : nan xnh \/ nan yuh)
    by (destruct EXY as [[_ [N _]]|[N _]]; [left|right]; exact N).
  destruct (add_lane_nan prec emax nan_plus nan_minus nan_abs min_nl max_nl xuh xul ynh ynl Nu)
    as [Au Bu].
  destruct (add_lane_nan prec emax nan_plus nan_minus nan_abs min_nl max_nl xnh xnl yuh yul Nn)
    as [An Bn].
  rewrite Eu in Au, Bu. rewrite En in An, Bn. cbn [fst snd] in Au, Bu, An, Bn. subst zul znl.
  split; [exact Au|split; [exact An|split; right; exists false; reflexivity]].
- (* nonempty operands: the lanes of the sum, on the bounds of x - y *)
  intros NX NY. pose proof NX as [Bxu [Bxn Xx]]. pose proof NY as [Byu [Byn Xy]].
  destruct (add_lane_bound prec emax nan_plus nan_minus nan_abs min_nl max_nl Hmin Hmax
              xuh xul ynh ynl Bxu Byn) as [Bu Lu].
  destruct (add_lane_bound prec emax nan_plus nan_minus nan_abs min_nl max_nl Hmin Hmax
              xnh xnl yuh yul Bxn Byu) as [Bn Ln].
  rewrite Eu in Bu, Lu. rewrite En in Bn, Ln. cbn [fst snd] in Bu, Lu, Bn, Ln.
  split; [exact (range_sub_lower _ _ _ _ Xx Xy)|].
  split; [generalize (range_sub_upper _ _ _ _ Xx Xy); rewrite xopp_involutive; intros K; exact K|].
  split; [exact Bu|split; [exact Bn|split; [|exact Lu]]].
  rewrite xadd_opp. apply xle_opp. exact Ln.
- (* bounded operands: the excess of each lane *)
  intros BX BY rlo rhi Elo Ehi Blo Bhi.
  destruct (upward2_bounded_pairs prec emax _ _ _ _ CX BX) as [Pxu Pxn].
  destruct (upward2_bounded_pairs prec emax _ _ _ _ CY BY) as [Pyu Pyn].
  apply (upward2_lower_real prec emax _ _ _ _ _ (proj1 Pxn) (proj1 Pyu)) in Elo.
  apply (upward2_upper_real prec emax _ _ _ _ _ (proj1 Pxu) (proj1 Pyn)) in Ehi.
  subst rlo rhi. rewrite Rabs_Ropp in Blo |- *.
  generalize (upward_add_2_in_range prec emax nan_plus nan_minus nan_abs min_nl max_nl Hmin Hmax Hp6
                xuh xul xnh xnl ynh ynl yuh yul Pxu Pxn Pyn Pyu Bhi Blo).
  rewrite (upward_add_2_lanes prec emax nan_plus nan_minus nan_abs min_nl max_nl), Eu, En.
  cbn [fst snd]. cbv beta iota.
  intros [Fu [Fn [Ku Kn]]]. split; [split; assumption|split; lra].
Qed.

Theorem upward_neg_2_correct : upward_neg_2_spec.
Proof.
intros prec emax Hp He xuh xul xnh xnl CX.
unfold Upward2Model.upward_neg_2. cbv beta iota zeta.
assert (EE : upward_empty_2 xnh xnl xuh xul <-> upward_empty_2 xuh xul xnh xnl)
  by (unfold upward_empty_2; tauto).
assert (NN : upward_nonempty_2 xuh xul xnh xnl -> upward_nonempty_2 xnh xnl xuh xul).
{ intros [Bu [Bn K]]. split; [exact Bn|split; [exact Bu|]].
  generalize (xnonempty_opp _ _ K). rewrite xopp_involutive. intros M. exact M. }
assert (I3 : forall x : R, in_upward_2 xuh xul xnh xnl x -> in_upward_2 xnh xnl xuh xul (- x)).
{ intros x K. generalize (xmember_opp _ _ x K). rewrite xopp_involutive. intros M. exact M. }
split; [|split; [exact EE|split; [exact I3|split]]].
- destruct CX as [E|N]; [left; now apply EE|right; now apply NN].
- (* the bounds of -x are those of x, exchanged and negated *)
  intros NX lo hi L U.
  destruct (upward2_range_neg prec emax xuh xul xnh xnl NX) as [L' U'].
  assert (Ex : exists z : R, range_1 Ropp (in_upward_2 xuh xul xnh xnl) z).
  { destruct (upward2_nonempty_member prec emax _ _ _ _ NX) as [x Hx].
    exists (- x), x. split; [exact Hx|reflexivity]. }
  split.
  + exact (range_lower_unique _ _ _ Ex L' L).
  + exact (range_upper_unique _ _ _ Ex U' U).
- (* a bounded x: -x is bounded, and every member of -x is within Omega *)
  intros BX. split.
  + intros _ z [x [Hx Ez]]. subst z. rewrite Rabs_Ropp.
    exact (upward2_bounded_members prec emax _ _ _ _ CX BX x Hx).
  + intros _. destruct BX as [Fu Fn]. split; assumption.
Qed.

Theorem upward_add_num_2_correct : upward_add_num_2_spec.
Proof.
intros prec emax Hp He nan_plus nan_minus nan_opp nan_abs min_nl Hmin Hp6 xuh xul xnh xnl t CX.
rewrite (upward_add_num_2_lanes prec emax nan_plus nan_minus nan_opp nan_abs min_nl).
destruct (is_finite prec emax t) eqn:Ft.
- (* a finite t: x + [t, t], lane by lane *)
  assert (FT : finite t) by exact Ft.
  set (nt := IeeeOperations.neg prec emax nan_opp t).
  assert (Xn : xval nt = XFin (- val t)).
  { unfold nt. rewrite (xval_neg prec emax nan_opp), (upward_xval_finite prec emax t FT).
    reflexivity. }
  destruct (upward_xval_real prec emax nt _ Xn) as [FN VN].
  destruct (add_num_lane prec emax nan_plus nan_minus nan_abs min_nl xuh xul t)
    as [zuh zul] eqn:Eu.
  destruct (add_num_lane prec emax nan_plus nan_minus nan_abs min_nl xnh xnl nt)
    as [znh znl] eqn:En.
  cbn [fst snd]. cbv beta iota zeta.
  apply (upward2_number_facts prec emax Rplus
           (64 * bpow radix2 (- prec) ^ 2) (16 * bpow radix2 (ieee_emin prec emax))
           xuh xul xnh xnl t zuh zul znh znl
           (xadd (xopp (xval_2 xnh xnl)) (xval t)) (xadd (xval_2 xuh xul) (xval t)) CX).
  + intros [Nu [Nn _]].
    destruct (add_num_lane_nan prec emax nan_plus nan_minus nan_abs min_nl xuh xul t Nu)
      as [Au Bu].
    destruct (add_num_lane_nan prec emax nan_plus nan_minus nan_abs min_nl xnh xnl nt Nn)
      as [An Bn].
    rewrite Eu in Au, Bu. rewrite En in An, Bn. cbn [fst snd] in Au, Bu, An, Bn. subst zul znl.
    split; [exact Au|split; [exact An|split; right; exists false; reflexivity]].
  + intros NX. pose proof NX as [Bxu [Bxn _]].
    destruct (upward2_range_add_num prec emax xuh xul xnh xnl t NX FT) as [L U].
    destruct (add_num_lane_bound prec emax nan_plus nan_minus nan_abs min_nl Hmin
                xuh xul t Bxu FT) as [Bu Lu].
    destruct (add_num_lane_bound prec emax nan_plus nan_minus nan_abs min_nl Hmin
                xnh xnl nt Bxn FN) as [Bn Ln].
    rewrite Eu in Bu, Lu. rewrite En in Bn, Ln. cbn [fst snd] in Bu, Lu, Bn, Ln.
    split; [exact L|split; [exact U|split; [exact Bu|split; [exact Bn|split]]]].
    * rewrite VN in Ln. rewrite (upward_xval_finite prec emax t FT).
      replace (XFin (val t)) with (xopp (XFin (- val t)))
        by (cbn [xopp]; rewrite Ropp_involutive; reflexivity).
      rewrite xadd_opp. apply xle_opp. exact Ln.
    * rewrite (upward_xval_finite prec emax t FT). exact Lu.
  + intros BX _ rlo rhi Elo Ehi Blo Bhi.
    destruct (upward2_bounded_pairs prec emax _ _ _ _ CX BX) as [Pxu Pxn].
    rewrite (upward_xval_finite prec emax t FT) in Elo, Ehi.
    rewrite (upward2_xval_fin prec emax _ _ (proj1 Pxn)) in Elo.
    rewrite (upward2_xval_fin prec emax _ _ (proj1 Pxu)) in Ehi.
    cbn [xadd xopp] in Elo, Ehi. injection Elo as Elo. injection Ehi as Ehi. subst rlo rhi.
    assert (Rn : Rabs ((val xnh + val xnl) + val nt) <= bpow radix2 (emax - 1)).
    { rewrite VN, <- Rabs_Ropp.
      replace (- (val xnh + val xnl + - val t)) with (- (val xnh + val xnl) + val t) by ring.
      exact Blo. }
    destruct (add_num_lane_in_range prec emax nan_plus nan_minus nan_abs min_nl Hmin Hp6
                xuh xul t Pxu FT Bhi) as [Fu Ku].
    destruct (add_num_lane_in_range prec emax nan_plus nan_minus nan_abs min_nl Hmin Hp6
                xnh xnl nt Pxn FN Rn) as [Fn Kn].
    rewrite Eu in Fu, Ku. rewrite En in Fn, Kn. cbn [fst snd] in Fu, Ku, Fn, Kn.
    rewrite VN in Kn.
    replace (Rabs (val xnh + val xnl + - val t)) with (Rabs (- (val xnh + val xnl) + val t)) in Kn
      by (rewrite <- Rabs_Ropp; f_equal; ring).
    split; [split; assumption|split; lra].
- (* t infinite or a NaN: x + the whole line, +infinity on both lanes *)
  cbv beta iota zeta.
  assert (NF : ~ finite t) by (unfold finite; rewrite Ft; discriminate).
  apply (upward2_number_facts prec emax Rplus
           (64 * bpow radix2 (- prec) ^ 2) (16 * bpow radix2 (ieee_emin prec emax))
           xuh xul xnh xnl t _ _ _ _ (XInf true) (XInf false) CX).
  + intros [Nu [Nn _]].
    split; [now apply add_ru_nan_l|split; [now apply add_ru_nan_l|]].
    split; right; exists false; reflexivity.
  + intros NX. destruct (upward2_range_add_whole prec emax xuh xul xnh xnl t NX NF) as [L U].
    pose proof NX as [Bxu [Bxn _]].
    assert (Pu : IeeeUpwardOperations.add_ru prec emax nan_plus xuh (IeeeOperations.pinf prec emax)
                 = IeeeOperations.pinf prec emax).
    { eapply add_ru_pinf_r; [reflexivity|exact (upward2_bound_not_nan prec emax _ _ Bxu)|].
      eapply bound_not_ninf. exact Bxu. }
    assert (Pn : IeeeUpwardOperations.add_ru prec emax nan_plus xnh (IeeeOperations.pinf prec emax)
                 = IeeeOperations.pinf prec emax).
    { eapply add_ru_pinf_r; [reflexivity|exact (upward2_bound_not_nan prec emax _ _ Bxn)|].
      eapply bound_not_ninf. exact Bxn. }
    rewrite Pu, Pn.
    split; [exact L|split; [exact U|split; [apply pinf_bound|split; [apply pinf_bound|]]]].
    split; reflexivity.
  + intros _ K. exfalso. exact (NF K).
Qed.

(** * The width and the radius: the upper lane of x + (-x) *)

Section Width.
Variable prec emax : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.
Context {prec_lt_emax_ : BinarySingleNaN.Prec_lt_emax prec emax}.

Notation float := (binary_float prec emax).
Notation nan_of := {x : float | is_nan prec emax x = true}.
Variable nan_plus nan_minus : float -> float -> nan_of.
Variable nan_abs : float -> nan_of.
Variable min_nl max_nl : float -> float -> float.
Hypothesis min_ok : IeeeUpwardOperations.min_nl_ok prec emax min_nl.
Hypothesis max_ok : IeeeUpwardOperations.max_nl_ok prec emax max_nl.

Notation lane := (add_lane prec emax nan_plus nan_minus nan_abs min_nl max_nl).

(* A nonempty x that is not bounded has a bound +infinity: the upper lane of x + (-x) is
   +infinity. *)
Theorem upward2_width_unbounded :
  forall xuh xul xnh xnl : float,
  upward_nonempty_2 xuh xul xnh xnl -> ~ upward_bounded_2 xuh xul xnh xnl ->
  fst (lane xuh xul xnh xnl) = infinity prec emax false.
Proof.
intros xuh xul xnh xnl [Bu [Bn _]] NB.
destruct Bu as [Pu|[Eu _]].
- destruct Bn as [Pn|[En _]].
  + elim NB. split; [exact (proj1 Pu)|exact (proj1 Pn)].
  + rewrite (add_lane_pinf prec emax nan_plus nan_minus nan_abs min_nl max_nl xuh xul xnh xnl);
      [reflexivity|].
    eapply add_ru_pinf_r; [exact En|exact (upward2_bound_not_nan prec emax xuh xul (or_introl Pu))|].
    eapply bound_not_ninf. left. exact Pu.
- rewrite (add_lane_pinf prec emax nan_plus nan_minus nan_abs min_nl max_nl xuh xul xnh xnl);
    [reflexivity|].
  eapply add_ru_pinf_l; [exact Eu|exact (upward2_bound_not_nan prec emax xnh xnl Bn)|].
  eapply bound_not_ninf. exact Bn.
Qed.

(* On a nonempty bounded x of width W: W >= 0; the upper lane of x + (-x) is +infinity or a
   finite head at least W; when W <= 2^(emax-1), a finite head at most RU(W + A W + B). *)
Theorem upward2_width_lane :
  (6 <= prec)%Z ->
  forall xuh xul xnh xnl : float,
  upward_2 xuh xul xnh xnl -> upward_nonempty_2 xuh xul xnh xnl ->
  upward_bounded_2 xuh xul xnh xnl ->
  0 <= (val xuh + val xul) + (val xnh + val xnl) /\
  (fst (lane xuh xul xnh xnl) = infinity prec emax false \/
   (finite (fst (lane xuh xul xnh xnl)) /\
    (val xuh + val xul) + (val xnh + val xnl) <= val (fst (lane xuh xul xnh xnl)))) /\
  ((val xuh + val xul) + (val xnh + val xnl) <= bpow radix2 (emax - 1) ->
   finite (fst (lane xuh xul xnh xnl)) /\
   val (fst (lane xuh xul xnh xnl)) <=
     ru_real prec emax ((val xuh + val xul) + (val xnh + val xnl)
       + 64 * bpow radix2 (- prec) ^ 2 * ((val xuh + val xul) + (val xnh + val xnl))
       + 16 * bpow radix2 (ieee_emin prec emax))).
Proof.
intros Hp6 xuh xul xnh xnl CX NX BX.
pose proof NX as [Bu [Bn Xx]].
destruct (upward2_bounded_pairs prec emax _ _ _ _ CX BX) as [Pu Pn].
assert (W0 : 0 <= (val xuh + val xul) + (val xnh + val xnl)).
{ destruct Xx as [K _].
  rewrite (upward2_xval_fin prec emax _ _ (proj1 Pu)), (upward2_xval_fin prec emax _ _ (proj1 Pn)) in K.
  cbn [xopp xle] in K. apply Rle_bool_inv in K. lra. }
destruct (add_lane_bound prec emax nan_plus nan_minus nan_abs min_nl max_nl min_ok max_ok
            xuh xul xnh xnl Bu Bn) as [Bw Lw].
rewrite (upward2_xval_fin prec emax _ _ (proj1 Pu)), (upward2_xval_fin prec emax _ _ (proj1 Pn))
  in Lw.
cbn [xadd] in Lw.
assert (R1 : (val xuh + val xul) + (val xnh + val xnl) <= bpow radix2 (emax - 1) ->
             Rabs ((val xuh + val xul) + (val xnh + val xnl)) <= bpow radix2 (emax - 1))
  by (intros HW; rewrite Rabs_pos_eq by exact W0; exact HW).
generalize (fun HW => upward_add_2_in_range prec emax nan_plus nan_minus nan_abs min_nl max_nl
              min_ok max_ok Hp6 xuh xul xnh xnl xnh xnl xuh xul Pu Pn Pn Pu (R1 HW)
              ltac:(rewrite Rplus_comm; exact (R1 HW))).
rewrite (upward_add_2_lanes prec emax nan_plus nan_minus nan_abs min_nl max_nl).
cbv beta iota.
revert Bw Lw. destruct (lane xuh xul xnh xnl) as [w wl]. cbn [fst snd]. intros Bw Lw IR.
split; [exact W0|split].
- destruct Bw as [Pw|[Ew _]]; [right|left; exact Ew].
  rewrite (upward2_xval_fin prec emax _ _ (proj1 Pw)) in Lw. cbn [xle] in Lw.
  apply Rle_bool_inv in Lw.
  split; [exact (proj1 Pw)|]. generalize (upward2_pair_le prec emax _ _ Pw). lra.
- intros HW. destruct (IR HW) as [Fw [_ [Ku _]]].
  rewrite Rabs_pos_eq in Ku by exact W0.
  destruct (upward2_bound_finite prec emax w wl Bw Fw) as [_ [_ [Ew _]]].
  split; [exact Fw|]. rewrite <- Ew. unfold ru_real. apply round_le; [typeclasses eauto|typeclasses eauto|lra].
Qed.

End Width.

Theorem upward_width_2_correct : upward_width_2_spec.
Proof.
intros prec emax Hp He nan_plus nan_minus nan_abs min_nl max_nl Hmin Hmax Hp6
  xuh xul xnh xnl CX.
cbv zeta. rewrite (upward_width_2_lane prec emax nan_plus nan_minus nan_abs min_nl max_nl).
split; [|split].
- intros [Nu _].
  exact (proj1 (add_lane_nan prec emax nan_plus nan_minus nan_abs min_nl max_nl
                  xuh xul xnh xnl (or_introl Nu))).
- intros NX NB.
  exact (upward2_width_unbounded prec emax nan_plus nan_minus nan_abs min_nl max_nl
           xuh xul xnh xnl NX NB).
- intros NX BX.
  destruct (upward2_width_lane prec emax nan_plus nan_minus nan_abs min_nl max_nl Hmin Hmax Hp6
              xuh xul xnh xnl CX NX BX) as [W0 [Wc Wr]].
  split; [|exact Wr].
  destruct Wc as [E|[Fw Lw]].
  + rewrite E. reflexivity.
  + rewrite (upward_xval_finite prec emax _ Fw). cbn [xle]. apply Rle_bool_true. exact Lw.
Qed.

(* up_half: 1/2, a number of the format, rounded up is itself. *)
Lemma upward2_up_half :
  forall (prec emax : Z) {prec_gt_0_ : Prec_gt_0 prec}
         {prec_lt_emax_ : BinarySingleNaN.Prec_lt_emax prec emax},
  (6 <= prec)%Z ->
  finite (Upward2Model.up_half prec emax) /\ val (Upward2Model.up_half prec emax) = 1 / 2.
Proof.
intros prec emax Hp He Hp6.
assert (He' : (prec < emax)%Z) by exact He.
assert (F2 : generic_format radix2 (FLT_exp (3 - emax - prec) prec) (1 / 2)).
{ replace (1 / 2) with (bpow radix2 (-1)) by (simpl; lra).
  apply generic_format_bpow. unfold FLT_exp. apply Z.max_lub; lia. }
assert (L2 : 1 / 2 < bpow radix2 emax).
{ apply Rlt_le_trans with 1; [lra|]. change 1 with (bpow radix2 0). apply bpow_le. lia. }
destruct (IeeeOps.const_of_RU prec emax (1 / 2) (1 / 2) ltac:(lra) (Rle_refl _) F2 L2)
  as [Fh [Vh _]].
unfold Upward2Model.up_half. split; [exact Fh|]. unfold val. rewrite Vh.
apply round_generic; try exact F2; typeclasses eauto.
Qed.

Theorem upward_radius_2_correct : upward_radius_2_spec.
Proof.
intros prec emax Hp He nan_plus nan_minus nan_mult nan_abs min_nl max_nl Hmin Hmax Hp6
  xuh xul xnh xnl CX.
cbv zeta. unfold Upward2Model.upward_radius_2.
rewrite (upward_add_2_lanes prec emax nan_plus nan_minus nan_abs min_nl max_nl).
cbv beta iota zeta.
destruct (upward2_up_half prec emax Hp6) as [Fh Vh].
set (h := Upward2Model.up_half prec emax) in *.
(* +infinity times 1/2 *)
assert (Ei : IeeeUpwardOperations.mul_ru prec emax nan_mult (infinity prec emax false) h
             = infinity prec emax false).
{ apply (upward_xval_inf prec emax).
  rewrite (mul_ru_xval prec emax nan_mult), (upward_xval_finite prec emax h Fh), Vh.
  change (xval (infinity prec emax false)) with (XInf false). cbn [xmul].
  rewrite Req_bool_false by (intros K; lra). rewrite Rlt_bool_false by lra. reflexivity. }
split; [|split].
- intros [Nu _]. apply (mul_ru_nan_l prec emax nan_mult).
  exact (proj1 (add_lane_nan prec emax nan_plus nan_minus nan_abs min_nl max_nl
                  xuh xul xnh xnl (or_introl Nu))).
- intros NX NB.
  rewrite (upward2_width_unbounded prec emax nan_plus nan_minus nan_abs min_nl max_nl
             xuh xul xnh xnl NX NB).
  exact Ei.
- intros NX BX.
  destruct (upward2_width_lane prec emax nan_plus nan_minus nan_abs min_nl max_nl Hmin Hmax Hp6
              xuh xul xnh xnl CX NX BX) as [W0 [Wc Wr]].
  set (w := fst (add_lane prec emax nan_plus nan_minus nan_abs min_nl max_nl xuh xul xnh xnl))
    in *.
  set (W := (val xuh + val xul) + (val xnh + val xnl)) in *.
  (* a finite w >= 0 times 1/2 rounded up *)
  assert (Rr : finite w -> 0 <= val w ->
     finite (IeeeUpwardOperations.mul_ru prec emax nan_mult w h) /\
     val w * (1 / 2) <= val (IeeeUpwardOperations.mul_ru prec emax nan_mult w h) /\
     (forall g : R, generic_format radix2 (FLT_exp (3 - emax - prec) prec) g ->
      - omega prec emax <= g -> val w * (1 / 2) <= g ->
      val (IeeeUpwardOperations.mul_ru prec emax nan_mult w h) <= g)).
  { intros Fw P.
    assert (Bw := b2r_Omega prec emax w).
    change (IeeeBridge.Omega prec emax) with (omega prec emax) in Bw.
    assert (Er := mul_ru_finite prec emax nan_mult w h Fw Fh).
    assert (K : val w * val h <= omega prec emax) by (rewrite Vh; unfold val in *; lra).
    destruct (IeeeUpward2SumLane.ru_step prec emax _ (val w * val h) Er K) as [Fr [Lr [Gr _]]].
    rewrite Vh in Lr, Gr. split; [exact Fr|split; [exact Lr|exact Gr]]. }
  split.
  + destruct Wc as [E|[Fw Lw]].
    * rewrite E, Ei. reflexivity.
    * destruct (Rr Fw ltac:(lra)) as [Fr [Lr _]].
      rewrite (upward_xval_finite prec emax _ Fr). cbn [xle]. apply Rle_bool_true. lra.
  + intros HW. destruct (Wr HW) as [Fw Lw].
    assert (P : 0 <= val w).
    { destruct Wc as [E|[_ K]]; [|lra]. rewrite E in Fw. unfold finite in Fw. simpl in Fw.
      discriminate Fw. }
    destruct (Rr Fw P) as [Fr [_ Gr]].
    split; [exact Fr|]. unfold ru_real, ieee_emin in *.
    assert (A0 : 0 <= 64 * bpow radix2 (- prec) ^ 2 * W).
    { apply Rmult_le_pos; [|exact W0].
      apply Rmult_le_pos; [lra|]. apply pow_le, bpow_ge_0. }
    assert (B0 : 0 <= 16 * bpow radix2 (3 - emax - prec)) by (generalize (bpow_ge_0 radix2 (3 - emax - prec)); lra).
    set (X := W + 64 * bpow radix2 (- prec) ^ 2 * W + 16 * bpow radix2 (3 - emax - prec)) in *.
    assert (G1 := Upward2RealSum.RU_ge (3 - emax - prec) prec X).
    assert (G2 := Upward2RealSum.RU_ge (3 - emax - prec) prec
                    (round radix2 (FLT_exp (3 - emax - prec) prec) Zceil X / 2)).
    assert (Om0 := IeeeUpward2SumLane.Om_pos prec emax).
    apply Gr.
    * apply generic_format_round; typeclasses eauto.
    * unfold X in *. lra.
    * unfold X in *. lra.
Qed.
