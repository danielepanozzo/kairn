(* The division and the square root of a ball and of a round-up interval, of one limb and of two,
   in the IEEE model, as compositions of proved kernels (stage S3,
   docs/developer/design/enclosure-divsqrt.md, "The compositions"): one theorem for each.

   Notation as in IeeeBallHull.v: a ball, its states and its members are those of
   IeeeVocabulary.v, an interval and its members those of IeeeIntervalVocabulary.v, a round-up
   interval and its members those of IeeeUpwardVocabulary.v and IeeeUpwardVocabulary2.v.

   What C++ computes (include/kairn/interval.hpp, detail::ball_div and detail::ball_sqrt;
   include/kairn/upward.hpp and include/kairn/upward2.hpp, detail::div and detail::sqrt), and
   what the definitions below are:

   - a ball: the interval of each operand (ball_to_interval_k), the quotient or the root of the
     intervals (interval_div_k, interval_sqrt_k), the ball of the result (interval_to_ball_k).
     C++ returns the empty ball at once when an operand is empty; the composition gives an empty
     ball then too (the second part of each theorem), so the two have the same members. recip(Y)
     is Ball(1) / Y, the point ball of 1 (a proved constructor) over Y;

   - a round-up interval: the default interval of each operand (upward_to_interval_k), the
     quotient or the root of the default intervals, rounded to nearest, and the round-up interval
     of the result (upward_from_interval_k). With one limb both conversions are exact; with two,
     upward_to_interval_2 rounds to nearest and upward_from_interval_2 upward, and C++ computes
     each step in its mode: the conversion in and the quotient inside a scope that sets the
     register's mode to nearest (as kairn::upward::NearestScope does, the C library's mode left
     alone), the conversion out after it, in the caller's upward scope. The listings of
     upward_to_interval_2 and upward_from_interval_2 in gen/Upward2Model.v are those of these
     two modes.

   What is proved, for canonical operands, from precision 2 with one limb (and 2p < emax for the
   quotient, as interval_div_1 requires) and from precision 7 with two (as interval_div_2 and
   interval_sqrt_2 require; float and double have 24 and 53).

   - ball_div_1_contains, ball_div_2_contains, ball_sqrt_1_contains, ball_sqrt_2_contains: the
     result is a canonical ball; it is empty when an operand is; and it contains x / y for every
     member x of X and member y of Y other than 0 (sqrt x for every member x of X with x >= 0).

   - upward_div_1_contains, upward_div_2_contains, upward_sqrt_1_contains,
     upward_sqrt_2_contains: the result is a canonical round-up interval; it is empty exactly
     when the exact range over the domain is (no quotient x / y with y <> 0, no root of an
     x >= 0); and it contains that range. With one limb its bounds are those of the default
     interval's quotient or root, the conversions being exact (upward_from_interval_1,
     upward_to_interval_1: the same set), so I4 of interval_div_1 and interval_sqrt_1 holds of
     them as stated there; with two, upward_from_interval_2 moves each bound outward by at most
     4u^2 of it, for bounds at most 2^(emax-1) in magnitude (its claim, gen/kernels/).

   The proofs. Each step contains what it is given: the interval of a ball contains its members
   (ball_to_interval_k), the quotient and the root contain the exact range (I3 of
   interval_div_k and interval_sqrt_k), the ball of a canonical interval contains its members
   (IeeeBallHull.to_ball_k_members: a bounded interval by its radius, an unbounded one as the
   whole line, the empty set having none), and the conversions of a round-up interval keep the
   set (with two limbs, the conversion out contains it). The emptiness follows each step's: an
   empty operand has no member, so the exact range is empty, so the quotient or the root is the
   empty interval, whose ball is the empty ball; and for the round-up interval the members of
   the operand and of its default interval are the same, so the ranges over them are. *)
From Stdlib Require Import Reals ZArith Bool Lia Lra Psatz.
From Flocq Require Import Core Binary.
From Kairn.Gen Require Import Statements IeeeStatements UpwardStatements Upward2Statements.
From Kairn Require Import IeeeVocabulary IeeeIntervalVocabulary IeeeUpwardVocabulary.
From Kairn Require Import IeeeUpwardVocabulary2.
From Kairn Require IeeeBallHull IeeeInterval1 IeeeUpward2Facts.
From Kairn Require IeeeIntervalConvert IeeeBallConvert2 IeeeIntervalConvert2.
From Kairn Require IeeeIntervalDiv1 IeeeIntervalDiv2 IeeeIntervalSqrt1 IeeeIntervalSqrt2.
From Kairn Require IeeeUpwardExact IeeeUpward2Exact.
From Kairn.Gen Require IeeeModel UpwardModel Upward2Model.

Open Scope R_scope.

Section IeeeComposed.
Variable prec emax : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.
Context {prec_lt_emax_ : BinarySingleNaN.Prec_lt_emax prec emax}.

Notation float := (binary_float prec emax).
Notation nan_of := {x : float | is_nan prec emax x = true}.
Variable nan_plus : float -> float -> nan_of.
Variable nan_minus : float -> float -> nan_of.
Variable nan_div : float -> float -> nan_of.
Variable nan_opp : float -> nan_of.
Variable nan_abs : float -> nan_of.
Variable nan_sqrt : float -> nan_of.
Variable nan_fma : float -> float -> float -> nan_of.
Variable nan_const : nan_of.

Notation ball_to_interval_1 :=
  (IeeeModel.ball_to_interval_1 prec emax nan_plus nan_minus nan_opp nan_abs).
Notation interval_to_ball_1 :=
  (IeeeModel.interval_to_ball_1 prec emax nan_plus nan_minus nan_opp nan_abs nan_fma nan_const).
Notation ball_to_interval_2 :=
  (IeeeModel.ball_to_interval_2 prec emax nan_plus nan_minus nan_opp nan_abs nan_fma).
Notation interval_to_ball_2 :=
  (IeeeModel.interval_to_ball_2 prec emax nan_plus nan_minus nan_opp nan_abs nan_fma nan_const).
Notation interval_div_1 := (IeeeModel.interval_div_1 prec emax nan_opp nan_abs nan_fma nan_div).
Notation interval_div_2 :=
  (IeeeModel.interval_div_2 prec emax nan_plus nan_minus nan_opp nan_abs nan_fma nan_div).
Notation interval_sqrt_1 := (IeeeModel.interval_sqrt_1 prec emax nan_opp nan_fma nan_sqrt).
Notation interval_sqrt_2 :=
  (IeeeModel.interval_sqrt_2 prec emax nan_plus nan_minus nan_opp nan_abs nan_fma nan_div nan_sqrt).
Notation upward_to_interval_1 := (UpwardModel.upward_to_interval_1 prec emax nan_opp).
Notation upward_from_interval_1 := (UpwardModel.upward_from_interval_1 prec emax nan_opp nan_const).
Notation upward_to_interval_2 :=
  (Upward2Model.upward_to_interval_2 prec emax nan_plus nan_minus nan_opp nan_abs).
Notation upward_from_interval_2 :=
  (Upward2Model.upward_from_interval_2 prec emax nan_plus nan_minus nan_opp nan_abs nan_const).

(** * The compositions *)

Definition ball_div_1 (cx rx cy ry : float) : float * float :=
  let '(xl, xu) := ball_to_interval_1 cx rx in
  let '(yl, yu) := ball_to_interval_1 cy ry in
  let '(zl, zu) := interval_div_1 xl xu yl yu in
  interval_to_ball_1 zl zu.

Definition ball_sqrt_1 (cx rx : float) : float * float :=
  let '(xl, xu) := ball_to_interval_1 cx rx in
  let '(zl, zu) := interval_sqrt_1 xl xu in
  interval_to_ball_1 zl zu.

Definition ball_div_2 (cx0 cx1 rx cy0 cy1 ry : float) : float * float * float :=
  let '(xl0, xl1, xu0, xu1) := ball_to_interval_2 cx0 cx1 rx in
  let '(yl0, yl1, yu0, yu1) := ball_to_interval_2 cy0 cy1 ry in
  let '(zl0, zl1, zu0, zu1) := interval_div_2 xl0 xl1 xu0 xu1 yl0 yl1 yu0 yu1 in
  interval_to_ball_2 zl0 zl1 zu0 zu1.

Definition ball_sqrt_2 (cx0 cx1 rx : float) : float * float * float :=
  let '(xl0, xl1, xu0, xu1) := ball_to_interval_2 cx0 cx1 rx in
  let '(zl0, zl1, zu0, zu1) := interval_sqrt_2 xl0 xl1 xu0 xu1 in
  interval_to_ball_2 zl0 zl1 zu0 zu1.

Definition upward_div_1 (xu xn yu yn : float) : float * float :=
  let '(xl, xh) := upward_to_interval_1 xu xn in
  let '(yl, yh) := upward_to_interval_1 yu yn in
  let '(zl, zh) := interval_div_1 xl xh yl yh in
  upward_from_interval_1 zl zh.

Definition upward_sqrt_1 (xu xn : float) : float * float :=
  let '(xl, xh) := upward_to_interval_1 xu xn in
  let '(zl, zh) := interval_sqrt_1 xl xh in
  upward_from_interval_1 zl zh.

Definition upward_div_2 (xuh xul xnh xnl yuh yul ynh ynl : float) : float * float * float * float :=
  let '(xl0, xl1, xu0, xu1) := upward_to_interval_2 xuh xul xnh xnl in
  let '(yl0, yl1, yu0, yu1) := upward_to_interval_2 yuh yul ynh ynl in
  let '(zl0, zl1, zu0, zu1) := interval_div_2 xl0 xl1 xu0 xu1 yl0 yl1 yu0 yu1 in
  upward_from_interval_2 zl0 zl1 zu0 zu1.

Definition upward_sqrt_2 (xuh xul xnh xnl : float) : float * float * float * float :=
  let '(xl0, xl1, xu0, xu1) := upward_to_interval_2 xuh xul xnh xnl in
  let '(zl0, zl1, zu0, zu1) := interval_sqrt_2 xl0 xl1 xu0 xu1 in
  upward_from_interval_2 zl0 zl1 zu0 zu1.

(** * Balls *)

Theorem ball_div_1_contains :
  (2 <= prec)%Z -> (2 * prec < emax)%Z ->
  forall cx rx cy ry : float, ball_1 cx rx -> ball_1 cy ry ->
  let '(c, r) := ball_div_1 cx rx cy ry in
  ball_1 c r /\
  (ball_empty_1 cx rx \/ ball_empty_1 cy ry -> ball_empty_1 c r) /\
  (forall x y : R, in_ball_1 cx rx x -> in_ball_1 cy ry y -> y <> 0 -> in_ball_1 c r (x / y)).
Proof.
intros Hp Hw cx rx cy ry BX BY. unfold ball_div_1.
generalize (IeeeIntervalConvert.ball_to_interval_1_correct prec emax prec_gt_0_ prec_lt_emax_
              nan_plus nan_minus nan_opp nan_abs Hp cx rx BX).
destruct (ball_to_interval_1 cx rx) as [xl xu]. intros [IX [EX [CX _]]].
generalize (IeeeIntervalConvert.ball_to_interval_1_correct prec emax prec_gt_0_ prec_lt_emax_
              nan_plus nan_minus nan_opp nan_abs Hp cy ry BY).
destruct (ball_to_interval_1 cy ry) as [yl yu]. intros [IY [EY [CY _]]].
generalize (IeeeIntervalDiv1.interval_div_1_correct prec emax prec_gt_0_ prec_lt_emax_
              nan_opp nan_abs nan_fma nan_div Hp xl xu yl yu IX IY Hw).
destruct (interval_div_1 xl xu yl yu) as [zl zu]. intros [IZ [EZ [CZ _]]].
generalize (IeeeIntervalConvert.interval_to_ball_1_correct prec emax prec_gt_0_ prec_lt_emax_
              nan_plus nan_minus nan_opp nan_abs nan_fma nan_const Hp zl zu IZ).
generalize (@IeeeBallHull.to_ball_1_members prec emax prec_gt_0_ prec_lt_emax_
              nan_plus nan_minus nan_opp nan_abs nan_fma nan_const Hp zl zu IZ).
destruct (interval_to_ball_1 zl zu) as [c r]. intros M [B [EB _]].
split; [exact B|split].
- intros E. apply EB. apply EZ. intros z [x [y [Hx [[Hy _] _]]]].
  destruct E as [E|E].
  + apply EX in E. exact (IeeeInterval1.empty_no_member prec emax _ _ x E Hx).
  + apply EY in E. exact (IeeeInterval1.empty_no_member prec emax _ _ y E Hy).
- intros x y Hx Hy Hy0. apply M. apply CZ; [apply CX|apply CY|]; assumption.
Qed.

Theorem ball_sqrt_1_contains :
  (2 <= prec)%Z ->
  forall cx rx : float, ball_1 cx rx ->
  let '(c, r) := ball_sqrt_1 cx rx in
  ball_1 c r /\
  (ball_empty_1 cx rx -> ball_empty_1 c r) /\
  (forall x : R, in_ball_1 cx rx x -> 0 <= x -> in_ball_1 c r (sqrt x)).
Proof.
intros Hp cx rx BX. unfold ball_sqrt_1.
generalize (IeeeIntervalConvert.ball_to_interval_1_correct prec emax prec_gt_0_ prec_lt_emax_
              nan_plus nan_minus nan_opp nan_abs Hp cx rx BX).
destruct (ball_to_interval_1 cx rx) as [xl xu]. intros [IX [EX [CX _]]].
generalize (IeeeIntervalSqrt1.interval_sqrt_1_correct prec emax prec_gt_0_ prec_lt_emax_
              nan_opp nan_fma nan_sqrt Hp xl xu IX).
destruct (interval_sqrt_1 xl xu) as [zl zu]. intros [IZ [EZ [CZ _]]].
generalize (IeeeIntervalConvert.interval_to_ball_1_correct prec emax prec_gt_0_ prec_lt_emax_
              nan_plus nan_minus nan_opp nan_abs nan_fma nan_const Hp zl zu IZ).
generalize (@IeeeBallHull.to_ball_1_members prec emax prec_gt_0_ prec_lt_emax_
              nan_plus nan_minus nan_opp nan_abs nan_fma nan_const Hp zl zu IZ).
destruct (interval_to_ball_1 zl zu) as [c r]. intros M [B [EB _]].
split; [exact B|split].
- intros E. apply EB. apply EZ. intros z [x [[Hx _] _]].
  apply EX in E. exact (IeeeInterval1.empty_no_member prec emax _ _ x E Hx).
- intros x Hx Hx0. apply M. apply CZ; [apply CX|]; assumption.
Qed.

Theorem ball_div_2_contains :
  (7 <= prec)%Z ->
  forall cx0 cx1 rx cy0 cy1 ry : float, ball_2 cx0 cx1 rx -> ball_2 cy0 cy1 ry ->
  let '(c0, c1, r) := ball_div_2 cx0 cx1 rx cy0 cy1 ry in
  ball_2 c0 c1 r /\
  (ball_empty_2 cx0 cx1 rx \/ ball_empty_2 cy0 cy1 ry -> ball_empty_2 c0 c1 r) /\
  (forall x y : R, in_ball_2 cx0 cx1 rx x -> in_ball_2 cy0 cy1 ry y -> y <> 0 ->
   in_ball_2 c0 c1 r (x / y)).
Proof.
intros Hp cx0 cx1 rx cy0 cy1 ry BX BY. unfold ball_div_2.
assert (H3 : (3 <= prec)%Z) by lia.
generalize (IeeeBallConvert2.ball_to_interval_2_correct prec emax prec_gt_0_ prec_lt_emax_
              nan_plus nan_minus nan_opp nan_abs nan_fma H3 cx0 cx1 rx BX).
destruct (ball_to_interval_2 cx0 cx1 rx) as [[[xl0 xl1] xu0] xu1]. intros [IX [EX [CX _]]].
generalize (IeeeBallConvert2.ball_to_interval_2_correct prec emax prec_gt_0_ prec_lt_emax_
              nan_plus nan_minus nan_opp nan_abs nan_fma H3 cy0 cy1 ry BY).
destruct (ball_to_interval_2 cy0 cy1 ry) as [[[yl0 yl1] yu0] yu1]. intros [IY [EY [CY _]]].
generalize (IeeeIntervalDiv2.interval_div_2_correct prec emax prec_gt_0_ prec_lt_emax_
              nan_plus nan_minus nan_opp nan_abs nan_fma nan_div Hp
              xl0 xl1 xu0 xu1 yl0 yl1 yu0 yu1 IX IY).
destruct (interval_div_2 xl0 xl1 xu0 xu1 yl0 yl1 yu0 yu1) as [[[zl0 zl1] zu0] zu1].
intros [IZ [EZ [CZ _]]].
generalize (IeeeIntervalConvert2.interval_to_ball_2_correct prec emax prec_gt_0_ prec_lt_emax_
              nan_plus nan_minus nan_opp nan_abs nan_fma nan_const H3 zl0 zl1 zu0 zu1 IZ).
generalize (@IeeeBallHull.to_ball_2_members prec emax prec_gt_0_ prec_lt_emax_
              nan_plus nan_minus nan_opp nan_abs nan_fma nan_const H3 zl0 zl1 zu0 zu1 IZ).
destruct (interval_to_ball_2 zl0 zl1 zu0 zu1) as [[c0 c1] r]. intros M [B [EB _]].
split; [exact B|split].
- intros E. apply EB. apply EZ. intros z [x [y [Hx [[Hy _] _]]]].
  destruct E as [E|E].
  + apply EX in E. exact (IeeeBallHull.empty_2_no_member prec emax _ _ _ _ x E Hx).
  + apply EY in E. exact (IeeeBallHull.empty_2_no_member prec emax _ _ _ _ y E Hy).
- intros x y Hx Hy Hy0. apply M. apply CZ; [apply CX|apply CY|]; assumption.
Qed.

Theorem ball_sqrt_2_contains :
  (7 <= prec)%Z ->
  forall cx0 cx1 rx : float, ball_2 cx0 cx1 rx ->
  let '(c0, c1, r) := ball_sqrt_2 cx0 cx1 rx in
  ball_2 c0 c1 r /\
  (ball_empty_2 cx0 cx1 rx -> ball_empty_2 c0 c1 r) /\
  (forall x : R, in_ball_2 cx0 cx1 rx x -> 0 <= x -> in_ball_2 c0 c1 r (sqrt x)).
Proof.
intros Hp cx0 cx1 rx BX. unfold ball_sqrt_2.
assert (H3 : (3 <= prec)%Z) by lia.
generalize (IeeeBallConvert2.ball_to_interval_2_correct prec emax prec_gt_0_ prec_lt_emax_
              nan_plus nan_minus nan_opp nan_abs nan_fma H3 cx0 cx1 rx BX).
destruct (ball_to_interval_2 cx0 cx1 rx) as [[[xl0 xl1] xu0] xu1]. intros [IX [EX [CX _]]].
generalize (IeeeIntervalSqrt2.interval_sqrt_2_correct prec emax prec_gt_0_ prec_lt_emax_
              nan_plus nan_minus nan_opp nan_abs nan_fma nan_div nan_sqrt Hp
              xl0 xl1 xu0 xu1 IX).
destruct (interval_sqrt_2 xl0 xl1 xu0 xu1) as [[[zl0 zl1] zu0] zu1]. intros [IZ [EZ [CZ _]]].
generalize (IeeeIntervalConvert2.interval_to_ball_2_correct prec emax prec_gt_0_ prec_lt_emax_
              nan_plus nan_minus nan_opp nan_abs nan_fma nan_const H3 zl0 zl1 zu0 zu1 IZ).
generalize (@IeeeBallHull.to_ball_2_members prec emax prec_gt_0_ prec_lt_emax_
              nan_plus nan_minus nan_opp nan_abs nan_fma nan_const H3 zl0 zl1 zu0 zu1 IZ).
destruct (interval_to_ball_2 zl0 zl1 zu0 zu1) as [[c0 c1] r]. intros M [B [EB _]].
split; [exact B|split].
- intros E. apply EB. apply EZ. intros z [x [[Hx _] _]].
  apply EX in E. exact (IeeeBallHull.empty_2_no_member prec emax _ _ _ _ x E Hx).
- intros x Hx Hx0. apply M. apply CZ; [apply CX|]; assumption.
Qed.

(** * Round-up intervals *)

Theorem upward_div_1_contains :
  (2 <= prec)%Z -> (2 * prec < emax)%Z ->
  forall xu xn yu yn : float, upward_1 xu xn -> upward_1 yu yn ->
  let '(zu, zn) := upward_div_1 xu xn yu yn in
  let D := range_2 (fun x y : R => x / y) (in_upward_1 xu xn)
             (fun y : R => in_upward_1 yu yn y /\ y <> 0) in
  upward_1 zu zn /\
  (upward_empty_1 zu zn <-> forall z : R, ~ D z) /\
  (forall z : R, D z -> in_upward_1 zu zn z).
Proof.
intros Hp Hw xu xn yu yn UX UY. unfold upward_div_1.
generalize (IeeeUpwardExact.upward_to_interval_1_correct prec emax prec_gt_0_ prec_lt_emax_
              nan_opp xu xn UX).
destruct (upward_to_interval_1 xu xn) as [xl xh]. intros [IX [_ [CX _]]].
generalize (IeeeUpwardExact.upward_to_interval_1_correct prec emax prec_gt_0_ prec_lt_emax_
              nan_opp yu yn UY).
destruct (upward_to_interval_1 yu yn) as [yl yh]. intros [IY [_ [CY _]]].
generalize (IeeeIntervalDiv1.interval_div_1_correct prec emax prec_gt_0_ prec_lt_emax_
              nan_opp nan_abs nan_fma nan_div Hp xl xh yl yh IX IY Hw).
destruct (interval_div_1 xl xh yl yh) as [zl zh]. intros [IZ [EZ [CZ _]]].
generalize (IeeeUpwardExact.upward_from_interval_1_correct prec emax prec_gt_0_ prec_lt_emax_
              nan_opp nan_const zl zh IZ).
destruct (upward_from_interval_1 zl zh) as [zu zn]. intros [U [EU [CU _]]].
split; [exact U|split].
- split.
  + intros E z [x [y [Hx [[Hy Hy0] Hz]]]]. apply (proj1 EZ (proj1 EU E) z).
    exists x, y. split; [apply CX; exact Hx|]. split; [split; [apply CY; exact Hy|exact Hy0]|exact Hz].
  + intros N. apply (proj2 EU), (proj2 EZ). intros z [x [y [Hx [[Hy Hy0] Hz]]]]. apply (N z).
    exists x, y. split; [apply CX; exact Hx|]. split; [split; [apply CY; exact Hy|exact Hy0]|exact Hz].
- intros z [x [y [Hx [[Hy Hy0] ->]]]]. apply CU. apply CZ; [apply CX|apply CY|]; assumption.
Qed.

Theorem upward_sqrt_1_contains :
  (2 <= prec)%Z ->
  forall xu xn : float, upward_1 xu xn ->
  let '(zu, zn) := upward_sqrt_1 xu xn in
  let D := range_1 (fun x : R => sqrt x) (fun x : R => in_upward_1 xu xn x /\ 0 <= x) in
  upward_1 zu zn /\
  (upward_empty_1 zu zn <-> forall z : R, ~ D z) /\
  (forall z : R, D z -> in_upward_1 zu zn z).
Proof.
intros Hp xu xn UX. unfold upward_sqrt_1.
generalize (IeeeUpwardExact.upward_to_interval_1_correct prec emax prec_gt_0_ prec_lt_emax_
              nan_opp xu xn UX).
destruct (upward_to_interval_1 xu xn) as [xl xh]. intros [IX [_ [CX _]]].
generalize (IeeeIntervalSqrt1.interval_sqrt_1_correct prec emax prec_gt_0_ prec_lt_emax_
              nan_opp nan_fma nan_sqrt Hp xl xh IX).
destruct (interval_sqrt_1 xl xh) as [zl zh]. intros [IZ [EZ [CZ _]]].
generalize (IeeeUpwardExact.upward_from_interval_1_correct prec emax prec_gt_0_ prec_lt_emax_
              nan_opp nan_const zl zh IZ).
destruct (upward_from_interval_1 zl zh) as [zu zn]. intros [U [EU [CU _]]].
split; [exact U|split].
- split.
  + intros E z [x [[Hx Hx0] Hz]]. apply (proj1 EZ (proj1 EU E) z).
    exists x. split; [split; [apply CX; exact Hx|exact Hx0]|exact Hz].
  + intros N. apply (proj2 EU), (proj2 EZ). intros z [x [[Hx Hx0] Hz]]. apply (N z).
    exists x. split; [split; [apply CX; exact Hx|exact Hx0]|exact Hz].
- intros z [x [[Hx Hx0] ->]]. apply CU. apply CZ; [apply CX|]; assumption.
Qed.

Theorem upward_div_2_contains :
  (7 <= prec)%Z ->
  forall xuh xul xnh xnl yuh yul ynh ynl : float,
  upward_2 xuh xul xnh xnl -> upward_2 yuh yul ynh ynl ->
  let '(zuh, zul, znh, znl) := upward_div_2 xuh xul xnh xnl yuh yul ynh ynl in
  let D := range_2 (fun x y : R => x / y) (in_upward_2 xuh xul xnh xnl)
             (fun y : R => in_upward_2 yuh yul ynh ynl y /\ y <> 0) in
  upward_2 zuh zul znh znl /\
  (upward_empty_2 zuh zul znh znl <-> forall z : R, ~ D z) /\
  (forall z : R, D z -> in_upward_2 zuh zul znh znl z).
Proof.
intros Hp xuh xul xnh xnl yuh yul ynh ynl UX UY. unfold upward_div_2.
generalize (IeeeUpward2Exact.upward_to_interval_2_correct prec emax prec_gt_0_ prec_lt_emax_
              nan_plus nan_minus nan_opp nan_abs xuh xul xnh xnl UX).
destruct (upward_to_interval_2 xuh xul xnh xnl) as [[[xl0 xl1] xu0] xu1]. intros [IX [_ [CX _]]].
generalize (IeeeUpward2Exact.upward_to_interval_2_correct prec emax prec_gt_0_ prec_lt_emax_
              nan_plus nan_minus nan_opp nan_abs yuh yul ynh ynl UY).
destruct (upward_to_interval_2 yuh yul ynh ynl) as [[[yl0 yl1] yu0] yu1]. intros [IY [_ [CY _]]].
generalize (IeeeIntervalDiv2.interval_div_2_correct prec emax prec_gt_0_ prec_lt_emax_
              nan_plus nan_minus nan_opp nan_abs nan_fma nan_div Hp
              xl0 xl1 xu0 xu1 yl0 yl1 yu0 yu1 IX IY).
destruct (interval_div_2 xl0 xl1 xu0 xu1 yl0 yl1 yu0 yu1) as [[[zl0 zl1] zu0] zu1].
intros [IZ [EZ [CZ _]]].
generalize (IeeeUpward2Exact.upward_from_interval_2_correct prec emax prec_gt_0_ prec_lt_emax_
              nan_plus nan_minus nan_opp nan_abs nan_const zl0 zl1 zu0 zu1 IZ).
destruct (upward_from_interval_2 zl0 zl1 zu0 zu1) as [[[zuh zul] znh] znl].
cbv zeta. intros [U [EU [CU _]]].
split; [exact U|split].
- split.
  + intros E z [x [y [Hx [[Hy Hy0] Hz]]]]. apply (proj1 EZ (proj1 EU E) z).
    exists x, y. split; [apply CX; exact Hx|]. split; [split; [apply CY; exact Hy|exact Hy0]|exact Hz].
  + intros N. apply (proj2 EU), (proj2 EZ). intros z [x [y [Hx [[Hy Hy0] Hz]]]]. apply (N z).
    exists x, y. split; [apply CX; exact Hx|]. split; [split; [apply CY; exact Hy|exact Hy0]|exact Hz].
- intros z [x [y [Hx [[Hy Hy0] ->]]]]. apply CU. apply CZ; [apply CX|apply CY|]; assumption.
Qed.

Theorem upward_sqrt_2_contains :
  (7 <= prec)%Z ->
  forall xuh xul xnh xnl : float, upward_2 xuh xul xnh xnl ->
  let '(zuh, zul, znh, znl) := upward_sqrt_2 xuh xul xnh xnl in
  let D := range_1 (fun x : R => sqrt x) (fun x : R => in_upward_2 xuh xul xnh xnl x /\ 0 <= x) in
  upward_2 zuh zul znh znl /\
  (upward_empty_2 zuh zul znh znl <-> forall z : R, ~ D z) /\
  (forall z : R, D z -> in_upward_2 zuh zul znh znl z).
Proof.
intros Hp xuh xul xnh xnl UX. unfold upward_sqrt_2.
generalize (IeeeUpward2Exact.upward_to_interval_2_correct prec emax prec_gt_0_ prec_lt_emax_
              nan_plus nan_minus nan_opp nan_abs xuh xul xnh xnl UX).
destruct (upward_to_interval_2 xuh xul xnh xnl) as [[[xl0 xl1] xu0] xu1]. intros [IX [_ [CX _]]].
generalize (IeeeIntervalSqrt2.interval_sqrt_2_correct prec emax prec_gt_0_ prec_lt_emax_
              nan_plus nan_minus nan_opp nan_abs nan_fma nan_div nan_sqrt Hp
              xl0 xl1 xu0 xu1 IX).
destruct (interval_sqrt_2 xl0 xl1 xu0 xu1) as [[[zl0 zl1] zu0] zu1]. intros [IZ [EZ [CZ _]]].
generalize (IeeeUpward2Exact.upward_from_interval_2_correct prec emax prec_gt_0_ prec_lt_emax_
              nan_plus nan_minus nan_opp nan_abs nan_const zl0 zl1 zu0 zu1 IZ).
destruct (upward_from_interval_2 zl0 zl1 zu0 zu1) as [[[zuh zul] znh] znl].
cbv zeta. intros [U [EU [CU _]]].
split; [exact U|split].
- split.
  + intros E z [x [[Hx Hx0] Hz]]. apply (proj1 EZ (proj1 EU E) z).
    exists x. split; [split; [apply CX; exact Hx|exact Hx0]|exact Hz].
  + intros N. apply (proj2 EU), (proj2 EZ). intros z [x [[Hx Hx0] Hz]]. apply (N z).
    exists x. split; [split; [apply CX; exact Hx|exact Hx0]|exact Hz].
- intros z [x [[Hx Hx0] ->]]. apply CU. apply CZ; [apply CX|]; assumption.
Qed.

End IeeeComposed.
