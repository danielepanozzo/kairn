(* The two-limb interval rounded upward, in the real model: the interval kernels of the sum
   family (docs/developer/design/upward-multi.md, "The kernels", "Statements" and "How they
   are to be proved"): the sum, the difference, the negation, the sum with a number, the width
   and the radius, each on the two lanes of its registers, with the upper bound, the
   normalization and the width bound I4' of the design page.

   The model is the one of Upward2RealSum.v and Upward2RealDefs.v (Format.v): numbers of the
   format F of precision prec, gradual underflow below eta = 2^emin, NO overflow, RU the
   rounding toward +infinity. So the special values (empty and unbounded operands, an
   infinite or NaN number t) and the selects that handle them (pinf, big) are outside the
   model; what is modelled is every kernel on bounded operands whose results do not overflow.

   Notation: u = 2^-prec and eta = 2^emin (Statements.v). A pair of registers x stands for
   the interval [-(nlo x), hi x], hi x = uh + ul and nlo x = nh + nl (Upward2RealDefs.v);
   canonical x says both lanes are upper-normalized pairs of numbers of F, mem x t that t is
   a member. The width bound has the constants of the sum: A = 64 u^2 and B = 16 eta.

   The kernels, as the design page derives them:
   - add_2: upward_add_2 on the two lanes, add_r of Upward2RealSum.v (its first 25 operations
     per lane: everything but the specials);
   - neg_2: upward_neg_2, the two pairs exchanged (two swaps, exact);
   - sub_2: upward_sub_2, the sum on y's pairs exchanged, add_2 x (neg_2 y);
   - add_num_2: upward_add_num_2 for a finite number t, add_num_r of the experimental header of
     0.5.0: add_num_lane of Upward2RealSum.v with t on lane 0 and -t on lane 1;
   - width_2: upward_width_2, lane 0 of the sum of x and -x: the head of the sum of the upper
     pair U = (uh, ul) and the negated lower pair N = (nh, nl);
   - radius_2: upward_radius_2, mul_ru(w, const up(1/2)) of the width w; const up(1/2) is
     the least number of F at or above 1/2, RU(1/2), which is 1/2 itself when 1/2 is in F.

   What is proved, for every precision and every emin (the width bounds from precision 6):
   1. add_2_correct, sub_2_correct, add_num_2_correct: the result is canonical and contains
      t + s, t - s, s + t for all members t, s of the operands (I1 and I3 of the design page
      in this model); add_2 and sub_2 for ALL real limbs, add_num_2 for all real limbs and
      every real t. neg_2_correct: the negation is exact, its bounds are the operand's
      exchanged.
   2. add_2_excess, add_num_2_excess: each lane of the result is above the lane of the exact
      bounds by at most A |v| + B, v that bound (from add_r_excess of Upward2RealSum.v; for
      the sum with a number, add_num_lane is add_r with the second operand (t, 0),
      add_num_lane_eq).
   3. add_2_width, sub_2_width, add_num_2_width: I4' of the design page: for nonempty
      canonical operands and every upper bound v of the exact range (in particular its least
      upper bound), hi z - v <= A |v| + B, and for every lower bound v,
      v - lo z <= A |v| + B (lo z = -(nlo z)).
   4. width_2_bounds: for a nonempty canonical x of width W = hi x - lo x,
      W <= w <= RU(W + A W + B), and RU(W) <= w (width_2_ge); radius_2_bounds: the radius r is
      RU(w RU(1/2)) >= W / 2, RU(w / 2) when 1/2 is a number of F, and at most
      RU(RU(W + A W + B) RU(1/2)).

   Two lemmas on real numbers carry an excess bound from a bound of the computed corner to
   every bound of the range: v + A |v| grows with v for 0 <= A <= 1 (excess_mono), so a lane
   within A |w| + B of w <= v is within A |v| + B of v (within_upper, within_lower). *)
From Stdlib Require Import Reals ZArith Lia Lra.
From Flocq Require Import Core.
From Kairn.Gen Require Import Statements.
From Kairn Require Import Format.
From Kairn Require Upward2RealSum.
From Kairn Require Import Upward2RealDefs Upward2RealOrder.
Open Scope R_scope.

(** * Carrying an excess bound to every bound of the range *)

(* v + A |v| grows with v when 0 <= A <= 1. *)
Lemma excess_mono :
  forall A w v, 0 <= A <= 1 -> w <= v -> w + A * Rabs w <= v + A * Rabs v.
Proof.
intros A w v [HA0 HA1] H.
destruct (Rle_or_lt 0 w) as [Hw|Hw].
- rewrite (Rabs_pos_eq w) by lra. rewrite (Rabs_pos_eq v) by lra.
  assert (K : 0 <= A * (v - w)) by (apply Rmult_le_pos; lra). lra.
- rewrite (Rabs_left w) by lra.
  destruct (Rle_or_lt 0 v) as [Hv|Hv].
  + rewrite (Rabs_pos_eq v) by lra.
    assert (K1 : 0 <= (1 - A) * - w) by (apply Rmult_le_pos; lra).
    assert (K2 : 0 <= A * v) by (apply Rmult_le_pos; lra). lra.
  + rewrite (Rabs_left v) by lra.
    assert (K : 0 <= (1 - A) * (v - w)) by (apply Rmult_le_pos; lra). lra.
Qed.

(* An upper bound z within A |w| + B of w <= v is within A |v| + B of v. *)
Lemma within_upper :
  forall A B w v z, 0 <= A <= 1 -> w <= v ->
  z - w <= A * Rabs w + B -> z - v <= A * Rabs v + B.
Proof. intros A B w v z HA H Hz. generalize (excess_mono A w v HA H). lra. Qed.

(* The same for a lower bound held negated: z stands for the lower bound -z, w for -w, and
   v <= -w. *)
Lemma within_lower :
  forall A B w v z, 0 <= A <= 1 -> v <= - w ->
  z - w <= A * Rabs w + B -> v - (- z) <= A * Rabs v + B.
Proof.
intros A B w v z HA H Hz. generalize (excess_mono A w (- v) HA ltac:(lra)).
rewrite Rabs_Ropp. lra.
Qed.

Section SumKernels.
Variable emin prec : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.

Notation fexp := (FLT_exp emin prec).
Notation format := (generic_format radix2 fexp).

(* The constant A of the sum's width bound is at most 1. *)
Lemma rel_sum_bounds : (6 <= prec)%Z -> 0 <= 64 * (u prec * u prec) <= 1.
Proof.
intros Hp.
assert (U0 : 0 <= u prec) by (unfold u; apply bpow_ge_0).
assert (U1 : u prec <= / 64).
{ unfold u. change (/ 64) with (bpow radix2 (-6)). apply bpow_le. lia. }
assert (K : u prec * u prec <= / 64 * / 64) by (apply Rmult_le_compat; lra).
assert (K0 : 0 <= u prec * u prec) by (apply Rmult_le_pos; lra).
lra.
Qed.

(** * The two vocabularies *)

(* Upward2RealSum.v says h = RU(h + l); Upward2RealDefs.v adds that both limbs are numbers of
   the format. *)
Lemma normalized_of_sum :
  forall h l, format h -> format l -> Upward2RealSum.upper_normalized emin prec h l ->
  upper_normalized emin prec h l.
Proof.
intros h l Fh Fl N. unfold Upward2RealSum.upper_normalized in N.
split; [exact Fh | split; [exact Fl |]]. unfold RU. symmetry. exact N.
Qed.

Lemma sum_of_normalized :
  forall h l, upper_normalized emin prec h l -> Upward2RealSum.upper_normalized emin prec h l.
Proof.
intros h l [_ [_ E]]. unfold Upward2RealSum.upper_normalized. unfold RU in E. symmetry. exact E.
Qed.

(** * One lane of the sum *)

Lemma add_r_lane :
  forall xh xl yh yl,
  upper_normalized emin prec (fst (Upward2RealSum.add_r emin prec xh xl yh yl))
                             (snd (Upward2RealSum.add_r emin prec xh xl yh yl)) /\
  (xh + xl) + (yh + yl) <=
    fst (Upward2RealSum.add_r emin prec xh xl yh yl)
    + snd (Upward2RealSum.add_r emin prec xh xl yh yl).
Proof.
intros xh xl yh yl.
destruct (Upward2RealSum.add_r_format emin prec xh xl yh yl) as [F1 F2].
split.
- apply normalized_of_sum; [exact F1 | exact F2 |].
  apply (Upward2RealSum.add_r_normalized emin prec).
- exact (Upward2RealSum.add_r_upper emin prec xh xl yh yl).
Qed.

Lemma add_r_lane_excess :
  (6 <= prec)%Z ->
  forall xh xl yh yl,
  upper_normalized emin prec xh xl -> upper_normalized emin prec yh yl ->
  fst (Upward2RealSum.add_r emin prec xh xl yh yl)
  + snd (Upward2RealSum.add_r emin prec xh xl yh yl)
    - ((xh + xl) + (yh + yl))
  <= 64 * (u prec * u prec) * Rabs ((xh + xl) + (yh + yl)) + 16 * eta emin.
Proof.
intros Hp xh xl yh yl Nx Ny.
pose proof Nx as [Fxh [Fxl _]]. pose proof Ny as [Fyh [Fyl _]].
exact (Upward2RealSum.add_r_excess emin prec Hp xh xl yh yl Fxh Fxl Fyh Fyl
         (sum_of_normalized _ _ Nx) (sum_of_normalized _ _ Ny)).
Qed.

(** * The sum *)

Definition add_2 (x y : Rg) : Rg :=
  let z0 := Upward2RealSum.add_r emin prec (lane0 (hreg x)) (lane0 (lreg x))
                                            (lane0 (hreg y)) (lane0 (lreg y)) in
  let z1 := Upward2RealSum.add_r emin prec (lane1 (hreg x)) (lane1 (lreg x))
                                            (lane1 (hreg y)) (lane1 (lreg y)) in
  mkR (mkV (fst z0) (fst z1)) (mkV (snd z0) (snd z1)).

(* I1 and I3: canonical, and every sum of members is a member, for all real limbs. *)
Theorem add_2_correct :
  forall x y : Rg,
  canonical emin prec (add_2 x y) /\
  forall t s, mem x t -> mem y s -> mem (add_2 x y) (t + s).
Proof.
intros [[xuh xnh] [xul xnl]] [[yuh ynh] [yul ynl]].
unfold add_2, canonical, mem, hi, nlo. cbn [lane0 lane1 hreg lreg].
destruct (add_r_lane xuh xul yuh yul) as [N0 U0].
destruct (add_r_lane xnh xnl ynh ynl) as [N1 U1].
split; [split; assumption |].
intros t s [T1 T2] [S1 S2]. split; lra.
Qed.

(* Each lane above the lane of the exact bounds by at most A |v| + B. *)
Theorem add_2_excess :
  (6 <= prec)%Z ->
  forall x y : Rg, canonical emin prec x -> canonical emin prec y ->
  hi (add_2 x y) - (hi x + hi y)
    <= 64 * (u prec * u prec) * Rabs (hi x + hi y) + 16 * eta emin /\
  nlo (add_2 x y) - (nlo x + nlo y)
    <= 64 * (u prec * u prec) * Rabs (nlo x + nlo y) + 16 * eta emin.
Proof.
intros Hp [[xuh xnh] [xul xnl]] [[yuh ynh] [yul ynl]] [Xu Xn] [Yu Yn].
cbn [lane0 lane1 hreg lreg] in Xu, Xn, Yu, Yn.
unfold add_2, hi, nlo. cbn [lane0 lane1 hreg lreg].
split; apply add_r_lane_excess; assumption.
Qed.

(* I4': for nonempty canonical operands, the bounds of the result are within A |v| + B of
   every bound v of the exact range on their side. *)
Theorem add_2_width :
  (6 <= prec)%Z ->
  forall x y : Rg, canonical emin prec x -> canonical emin prec y ->
  - nlo x <= hi x -> - nlo y <= hi y ->
  (forall v, (forall t s, mem x t -> mem y s -> t + s <= v) ->
   hi (add_2 x y) - v <= 64 * (u prec * u prec) * Rabs v + 16 * eta emin) /\
  (forall v, (forall t s, mem x t -> mem y s -> v <= t + s) ->
   v - (- nlo (add_2 x y)) <= 64 * (u prec * u prec) * Rabs v + 16 * eta emin).
Proof.
intros Hp x y Cx Cy Ex Ey.
destruct (add_2_excess Hp x y Cx Cy) as [E0 E1].
assert (HA := rel_sum_bounds Hp).
split; intros v Hv.
- apply (within_upper _ _ (hi x + hi y) v _ HA); [| exact E0].
  apply Hv; unfold mem; lra.
- apply (within_lower _ _ (nlo x + nlo y) v _ HA); [| exact E1].
  assert (K := Hv (- nlo x) (- nlo y) ltac:(unfold mem; lra) ltac:(unfold mem; lra)). lra.
Qed.

(** * The negation and the difference *)

Definition neg_2 (x : Rg) : Rg := mkR (swap (hreg x)) (swap (lreg x)).

(* Exact: the bounds of the operand exchanged. *)
Theorem neg_2_correct :
  forall x : Rg,
  hi (neg_2 x) = nlo x /\ nlo (neg_2 x) = hi x /\
  (canonical emin prec x -> canonical emin prec (neg_2 x)) /\
  (forall t, mem (neg_2 x) t <-> mem x (- t)).
Proof.
intros [[uh nh] [ul nl]]. unfold neg_2, swap, canonical, mem, hi, nlo.
cbn [lane0 lane1 hreg lreg].
split; [reflexivity | split; [reflexivity | split]].
- intros [A B]. split; assumption.
- intros t. split; intros [H1 H2]; split; lra.
Qed.

Definition sub_2 (x y : Rg) : Rg := add_2 x (neg_2 y).

Theorem sub_2_correct :
  forall x y : Rg,
  canonical emin prec (sub_2 x y) /\
  forall t s, mem x t -> mem y s -> mem (sub_2 x y) (t - s).
Proof.
intros x y. destruct (add_2_correct x (neg_2 y)) as [C H].
split; [exact C |]. intros t s Ht Hs. unfold sub_2, Rminus. apply H; [exact Ht |].
destruct (neg_2_correct y) as [_ [_ [_ K]]]. apply K. rewrite Ropp_involutive. exact Hs.
Qed.

Theorem sub_2_width :
  (6 <= prec)%Z ->
  forall x y : Rg, canonical emin prec x -> canonical emin prec y ->
  - nlo x <= hi x -> - nlo y <= hi y ->
  (forall v, (forall t s, mem x t -> mem y s -> t - s <= v) ->
   hi (sub_2 x y) - v <= 64 * (u prec * u prec) * Rabs v + 16 * eta emin) /\
  (forall v, (forall t s, mem x t -> mem y s -> v <= t - s) ->
   v - (- nlo (sub_2 x y)) <= 64 * (u prec * u prec) * Rabs v + 16 * eta emin).
Proof.
intros Hp x y Cx Cy Ex Ey.
destruct (neg_2_correct y) as [Hh [Hn [Cn Mn]]].
assert (Mneg : forall s, mem (neg_2 y) s -> mem y (- s)) by (intros s; apply (proj1 (Mn s))).
destruct (add_2_width Hp x (neg_2 y) Cx (Cn Cy) Ex ltac:(rewrite Hh, Hn; lra)) as [W0 W1].
unfold sub_2. split; intros v Hv.
- apply W0. intros t s Ht Hs. generalize (Hv t (- s) Ht (Mneg s Hs)). unfold Rminus.
  rewrite Ropp_involutive. intros K; exact K.
- apply W1. intros t s Ht Hs. generalize (Hv t (- s) Ht (Mneg s Hs)). unfold Rminus.
  rewrite Ropp_involutive. intros K; exact K.
Qed.

(** * The sum with a number *)

Definition add_num_2 (x : Rg) (t : R) : Rg :=
  let z0 := Upward2RealSum.add_num_lane emin prec (lane0 (hreg x)) (lane0 (lreg x)) t in
  let z1 := Upward2RealSum.add_num_lane emin prec (lane1 (hreg x)) (lane1 (lreg x)) (- t) in
  mkR (mkV (fst z0) (fst z1)) (mkV (snd z0) (snd z1)).

Lemma add_num_lane_format :
  forall h l t,
  format (fst (Upward2RealSum.add_num_lane emin prec h l t)) /\
  format (snd (Upward2RealSum.add_num_lane emin prec h l t)).
Proof.
intros h l t. unfold Upward2RealSum.add_num_lane.
destruct (Upward2RealSum.two_sum emin prec h t) as [s e].
apply (Upward2RealSum.two_sum_format emin prec).
Qed.

Lemma add_num_lane_facts :
  forall h l t,
  upper_normalized emin prec (fst (Upward2RealSum.add_num_lane emin prec h l t))
                             (snd (Upward2RealSum.add_num_lane emin prec h l t)) /\
  (h + l) + t <=
    fst (Upward2RealSum.add_num_lane emin prec h l t)
    + snd (Upward2RealSum.add_num_lane emin prec h l t).
Proof.
intros h l t. destruct (add_num_lane_format h l t) as [F1 F2]. split.
- apply normalized_of_sum; [exact F1 | exact F2 |].
  apply (Upward2RealSum.add_num_lane_normalized emin prec).
- exact (Upward2RealSum.add_num_lane_upper emin prec h l t).
Qed.

(* The second limbs' two-sum of add_r on a second operand (t, 0) is exact and returns (l, 0)
   for a second limb l <= 0 of the format. *)
Lemma two_sum_nonpos_l0 :
  forall l, format l -> l <= 0 -> Upward2RealSum.two_sum_nonpos emin prec l 0 = (l, 0).
Proof.
intros l Fl Hl.
unfold Upward2RealSum.two_sum_nonpos, Upward2RealSum.fast_two_sum, Upward2RealSum.add_up,
  Upward2RealSum.sub_up.
cbv zeta. rewrite (Rmin_left l 0 Hl), (Rmax_right l 0 Hl).
rewrite !Rplus_0_r, (Upward2RealSum.RU_id emin prec l Fl).
replace (l - l) with 0 by ring.
rewrite !(Upward2RealSum.RU_id emin prec 0 ltac:(apply generic_format_0)). reflexivity.
Qed.

(* An upper-normalized pair is a fixed point of two_sum. *)
Lemma two_sum_fix :
  forall v g, format g -> Upward2RealSum.upper_normalized emin prec v g ->
  Upward2RealSum.two_sum emin prec v g = (v, g).
Proof.
intros v g Fg N. unfold Upward2RealSum.upper_normalized in N.
unfold Upward2RealSum.two_sum, Upward2RealSum.add_up, Upward2RealSum.sub_up. cbv zeta.
rewrite <- N. f_equal.
replace (v - v) with 0 by ring.
rewrite (Upward2RealSum.RU_id emin prec 0 ltac:(apply generic_format_0)), Rplus_0_l,
  (Upward2RealSum.RU_id emin prec g Fg).
apply Rmin_left.
apply Rle_trans with (round radix2 fexp Zceil (g - v + v)).
- replace (g - v + v) with g by ring. rewrite (Upward2RealSum.RU_id emin prec g Fg). apply Rle_refl.
- apply (Upward2RealSum.RU_le emin prec). generalize (Upward2RealSum.RU_ge emin prec (g - v)). lra.
Qed.

(* The header's argument for the sum with a number, as an equality: add_num_lane is add_r
   with the second operand (t, 0), whose second limbs' sum is l itself and its error zero, so
   that the last two-sum of add_r returns its operands. *)
Theorem add_num_lane_eq :
  forall h l t, format l -> l <= 0 ->
  Upward2RealSum.add_num_lane emin prec h l t = Upward2RealSum.add_r emin prec h l t 0.
Proof.
intros h l t Fl Hl.
unfold Upward2RealSum.add_num_lane, Upward2RealSum.add_r.
rewrite (two_sum_nonpos_l0 l Fl Hl).
destruct (Upward2RealSum.two_sum emin prec h t) as [s e]. cbv beta iota zeta.
assert (Fc : format (Upward2RealSum.add_up emin prec e l))
  by (unfold Upward2RealSum.add_up; apply (Upward2RealSum.RU_fmt emin prec)).
generalize (Upward2RealSum.two_sum_format emin prec s (Upward2RealSum.add_up emin prec e l))
           (Upward2RealSum.two_sum_normalized emin prec s (Upward2RealSum.add_up emin prec e l) Fc).
destruct (Upward2RealSum.two_sum emin prec s (Upward2RealSum.add_up emin prec e l)) as [v g].
cbn [fst snd]. intros [_ Fg] N.
assert (Ew : Upward2RealSum.add_up emin prec 0 g = g).
{ unfold Upward2RealSum.add_up. rewrite Rplus_0_l.
  apply (Upward2RealSum.RU_id emin prec). exact Fg. }
rewrite Ew. symmetry. apply two_sum_fix; assumption.
Qed.

Theorem add_num_2_correct :
  forall (x : Rg) (t : R),
  canonical emin prec (add_num_2 x t) /\
  forall s, mem x s -> mem (add_num_2 x t) (s + t).
Proof.
intros [[xuh xnh] [xul xnl]] t.
unfold add_num_2, canonical, mem, hi, nlo. cbn [lane0 lane1 hreg lreg].
destruct (add_num_lane_facts xuh xul t) as [N0 U0].
destruct (add_num_lane_facts xnh xnl (- t)) as [N1 U1].
split; [split; assumption |].
intros s [S1 S2]. split; lra.
Qed.

Lemma number_normalized : forall t, format t -> upper_normalized emin prec t 0.
Proof.
intros t Ft. split; [exact Ft | split; [unfold fmt; apply generic_format_0 |]].
rewrite Rplus_0_r. apply (ru_id emin prec). exact Ft.
Qed.

Lemma add_num_lane_excess :
  (6 <= prec)%Z ->
  forall h l t, upper_normalized emin prec h l -> format t ->
  fst (Upward2RealSum.add_num_lane emin prec h l t)
  + snd (Upward2RealSum.add_num_lane emin prec h l t)
    - ((h + l) + t)
  <= 64 * (u prec * u prec) * Rabs ((h + l) + t) + 16 * eta emin.
Proof.
intros Hp h l t N Ft.
pose proof N as [_ [Fl _]].
rewrite (add_num_lane_eq h l t Fl (upper_normalized_l_nonpos emin prec h l N)).
generalize (add_r_lane_excess Hp h l t 0 N (number_normalized t Ft)).
rewrite Rplus_0_r. intros K; exact K.
Qed.

Theorem add_num_2_excess :
  (6 <= prec)%Z ->
  forall (x : Rg) (t : R), canonical emin prec x -> format t ->
  hi (add_num_2 x t) - (hi x + t)
    <= 64 * (u prec * u prec) * Rabs (hi x + t) + 16 * eta emin /\
  nlo (add_num_2 x t) - (nlo x + - t)
    <= 64 * (u prec * u prec) * Rabs (nlo x + - t) + 16 * eta emin.
Proof.
intros Hp [[xuh xnh] [xul xnl]] t [Xu Xn] Ft.
cbn [lane0 lane1 hreg lreg] in Xu, Xn.
unfold add_num_2, hi, nlo. cbn [lane0 lane1 hreg lreg].
split; apply add_num_lane_excess; try assumption.
now apply generic_format_opp.
Qed.

Theorem add_num_2_width :
  (6 <= prec)%Z ->
  forall (x : Rg) (t : R), canonical emin prec x -> - nlo x <= hi x -> format t ->
  (forall v, (forall s, mem x s -> s + t <= v) ->
   hi (add_num_2 x t) - v <= 64 * (u prec * u prec) * Rabs v + 16 * eta emin) /\
  (forall v, (forall s, mem x s -> v <= s + t) ->
   v - (- nlo (add_num_2 x t)) <= 64 * (u prec * u prec) * Rabs v + 16 * eta emin).
Proof.
intros Hp x t Cx Ex Ft.
destruct (add_num_2_excess Hp x t Cx Ft) as [E0 E1].
assert (HA := rel_sum_bounds Hp).
split; intros v Hv.
- apply (within_upper _ _ (hi x + t) v _ HA); [| exact E0].
  apply Hv; unfold mem; lra.
- apply (within_lower _ _ (nlo x + - t) v _ HA); [| exact E1].
  assert (K := Hv (- nlo x) ltac:(unfold mem; lra)). lra.
Qed.

(** * The width and the radius *)

Definition width_2 (x : Rg) : R := lane0 (hreg (sub_2 x x)).

Definition radius_2 (x : Rg) : R := mul_up emin prec (width_2 x) (RU emin prec (1 / 2)).

(* The width is the head of the sum of the upper pair and the negated lower pair. *)
Lemma width_2_eq :
  forall x : Rg,
  width_2 x = fst (Upward2RealSum.add_r emin prec (lane0 (hreg x)) (lane0 (lreg x))
                                                  (lane1 (hreg x)) (lane1 (lreg x))).
Proof. intros [[uh nh] [ul nl]]. reflexivity. Qed.

(* A number of the format, and at least RU(W), for all real limbs. *)
Theorem width_2_ge :
  forall x : Rg, format (width_2 x) /\ RU emin prec (hi x + nlo x) <= width_2 x.
Proof.
intros [[uh nh] [ul nl]]. rewrite width_2_eq. unfold hi, nlo.
cbn [lane0 lane1 hreg lreg].
destruct (add_r_lane uh ul nh nl) as [N U].
pose proof N as [F1 [F2 E]].
split; [exact F1 |].
rewrite <- E. apply (ru_le emin prec). exact U.
Qed.

(* The design's statement: W <= w <= RU(W + A W + B), from precision 6. *)
Theorem width_2_bounds :
  (6 <= prec)%Z ->
  forall x : Rg, canonical emin prec x -> - nlo x <= hi x ->
  let W := hi x + nlo x in
  W <= width_2 x <= RU emin prec (W + 64 * (u prec * u prec) * W + 16 * eta emin).
Proof.
intros Hp x Cx Ex. cbv zeta.
destruct (width_2_ge x) as [_ G].
assert (GW : hi x + nlo x <= RU emin prec (hi x + nlo x)) by apply (ru_ge emin prec).
split; [lra |].
destruct x as [[uh nh] [ul nl]]. destruct Cx as [Xu Xn].
cbn [lane0 lane1 hreg lreg] in Xu, Xn.
rewrite width_2_eq. unfold hi, nlo in *. cbn [lane0 lane1 hreg lreg] in *.
destruct (add_r_lane uh ul nh nl) as [N _].
pose proof N as [_ [_ E]].
generalize (add_r_lane_excess Hp uh ul nh nl Xu Xn). intros X.
rewrite (Rabs_pos_eq ((uh + ul) + (nh + nl))) in X by lra.
rewrite <- E. apply (ru_le emin prec). lra.
Qed.

(* The radius: r = RU(w RU(1/2)) >= W / 2, RU(w / 2) when 1/2 is a number of the format, and
   at most RU(RU(W + A W + B) RU(1/2)) from precision 6. *)
Theorem radius_2_bounds :
  forall x : Rg, canonical emin prec x -> - nlo x <= hi x ->
  let W := hi x + nlo x in
  format (radius_2 x) /\
  radius_2 x = RU emin prec (width_2 x * RU emin prec (1 / 2)) /\
  W / 2 <= radius_2 x /\
  (format (1 / 2) -> radius_2 x = RU emin prec (width_2 x / 2)) /\
  ((6 <= prec)%Z ->
   radius_2 x <= RU emin prec (RU emin prec (W + 64 * (u prec * u prec) * W + 16 * eta emin)
                               * RU emin prec (1 / 2))).
Proof.
intros x Cx Ex. cbv zeta.
destruct (width_2_ge x) as [_ G].
assert (GW : hi x + nlo x <= RU emin prec (hi x + nlo x)) by apply (ru_ge emin prec).
assert (W0 : 0 <= hi x + nlo x) by lra.
assert (C : 1 / 2 <= RU emin prec (1 / 2)) by apply (ru_ge emin prec).
assert (Cw : hi x + nlo x <= width_2 x) by lra.
split; [unfold radius_2, mul_up; apply (ru_format emin prec) |].
split; [reflexivity |].
split.
- unfold radius_2, mul_up.
  apply Rle_trans with (width_2 x * RU emin prec (1 / 2)); [| apply (ru_ge emin prec)].
  apply Rle_trans with (width_2 x * (1 / 2)); [lra |].
  apply Rmult_le_compat_l; lra.
- split.
  + intros F. unfold radius_2, mul_up. rewrite (ru_id emin prec (1 / 2) F).
    f_equal. field.
  + intros Hp. unfold radius_2, mul_up. apply (ru_le emin prec).
    apply Rmult_le_compat_r; [lra |].
    exact (proj2 (width_2_bounds Hp x Cx Ex)).
Qed.

End SumKernels.
