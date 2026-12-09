(* The two-limb interval rounded upward, in the real model: the interval kernels of the product
   family (docs/developer/design/upward-multi.md, "The product, two limbs", "Statements" and
   "How they are to be proved"): the product in the form of the listing (the case table and its
   selects), the square and the product by a number, with the upper bound, the normalization
   and the width bound I4' of the design page.

   The model is the one of Upward2RealDefs.v: numbers of the format F of precision prec, gradual
   underflow below eta = 2^emin, NO overflow, RU the rounding toward +infinity. The tests big(p)
   of the listings are never true in this model, so the slow path upward_mul_special_2 and the
   fix-ups to it are outside the model; what is modelled is each kernel's fast path.

   Notation: u = 2^-prec and eta = 2^emin (Statements.v). A pair of registers x stands for the
   interval [-(nlo x), hi x] (Upward2RealDefs.v); canonical x says both lanes are
   upper-normalized pairs of numbers of F. The width bound has the constants of the product:
   A = 40 u^2 and B = 8 eta, from precision 7 (pair_mul_excess of Upward2RealExcess.v).

   The sign tests. The listings test the heads with le0, and the design lets such a test answer
   either way on a zero head (sign_ok). Every kernel here takes its tests as booleans, with only
   what such a test guarantees (le0_spec b h: b = true gives h <= 0, b = false gives h >= 0), and
   le0 itself satisfies it (le0_spec_le0). The theorems therefore hold for le0 and for every test
   that may answer either way on a zero.

   The kernels:
   - mul_table_by: upward_mul_2's fast path as the listing writes it: the four masks
     bx = le0(xuh), ax = le0(xnh), dy = le0(yuh), cy = le0(ynh), the case table kCases at the
     index bx + 2 ax + 4 dy + 8 cy (mul_case: P and Q chosen among x, swap(x), bcast0(x),
     bcast1(x) and y's, then Q's lanes negated), and the select of the two candidates of
     mul_zero_zero, lexmax(pair_mul(bcast1(x), swap(y)), pair_mul(bcast0(x), y)), where
     zz = and(not ax, not bx, not cy, not dy) holds. mul_branch_by is the probe's branch form
     mul_branch with its tests as parameters; mul_table_by_eq says the two are equal for all
     sixteen answers of the tests, and mul_branch_eq that mul_branch is mul_branch_by with le0.
   - mul_num_by: upward_mul_num_2, mul_num_r of the experimental header of 0.5.0 for a finite t: the
     operand's pairs exchanged when the test negative holds (lt(t, 0) in the header), then per
     lane p = RU(Ph |t|), e = RU(Ph |t| - p), w = RU(e + RU(Pl |t|)) and fast_two_sum(p, w).
     mul_num_lane_eq: this is pair_mul by (|t|, 0), whose cross term
     fma_ru(Ph, 0, fma_ru(Pl, |t|, mul_ru(Pl, 0))) is RU(Pl |t|).
   - sqr_by: upward_sqr_2, the header's sqr_r: M = lexmax(xu, xn) on both lanes (the greater of
     the two bounds' pairs, of value max(hi, -lo)), m = xn when the test of a >= 0 holds, else xu
     when the test of b <= 0 holds, else (0, 0); then pair_mul of (M, m) by (M, -m) on the two
     lanes. It is written with the header's mask operations (vblend, mdup0, mdup1, mor, flip).

   What is proved, for every precision and every emin (the width bounds from precision 7):
   1. mul_table_by_correct, mul_num_by_correct, sqr_by_correct: the result is canonical and
      contains t s (s t, s s) for all members t of x and s of y (I1 and I3 of the design page in
      this model), for tests satisfying le0_spec; the product needs canonical operands (its tests
      read the signs of the bounds on the heads), the product by a number none (all real limbs,
      every real t), the square canonical operands and only the half "true gives <= 0" of its
      two tests.
   2. mul_table_by_width, mul_num_by_width, sqr_by_width: I4' of the design page: for nonempty
      canonical operands and every upper bound v of the exact range (in particular its least
      upper bound), hi z - v <= A |v| + B, and for every lower bound v, v - lo z <= A |v| + B,
      lo z = -(nlo z). For the product this holds whatever the tests answer (each lane is a
      product of bounds, or the greater of two); the square needs both halves of le0_spec; the
      product by a number needs t in F.
   3. mul_2, mul_num_2, sqr_2: the same with the header's tests (le0, and Rlt_bool t 0 for
      lt(t, 0)); mul_2_branch: mul_2 is the probe's mul_branch, so mul_branch_width adds I4' to
      the probe's mul_branch_correct.

   The real inequalities of the cases are the classical bounds of a product of intervals by the
   signs of their bounds (the probe's corner lemmas of Upward2RealMulBranch.v, here with weak
   hypotheses: a bound may be zero on either side of a test). *)
From Stdlib Require Import Reals ZArith Lia Lra Bool.
From Flocq Require Import Core.
From Kairn.Gen Require Import Statements.
From Kairn Require Import Format.
From Kairn Require Import Upward2RealDefs Upward2RealOrder Upward2RealPairMul.
From Kairn Require Import Upward2RealMulBranch Upward2RealExcess Upward2RealSumKernels.
Open Scope R_scope.

(** * The corner bounds with weak hypotheses *)

(* With a <= t <= b and c <= s <= d. Each bound is two steps, as in the probe's corners. *)
Lemma corners_2w :
  forall a b c d t s, a <= t <= b -> c <= s <= d ->
  0 <= a -> c <= 0 -> 0 <= d -> t * s <= b * d /\ b * c <= t * s.
Proof.
intros a b c d t s Ht Hs Ha Hc Hd.
assert (P1 : 0 <= t * (d - s)) by (apply Rmult_le_pos; lra).
assert (P2 : 0 <= (b - t) * d) by (apply Rmult_le_pos; lra).
assert (P3 : 0 <= t * (s - c)) by (apply Rmult_le_pos; lra).
assert (P4 : 0 <= (b - t) * - c) by (apply Rmult_le_pos; lra).
split; lra.
Qed.

Lemma corners_1w :
  forall a b c d t s, a <= t <= b -> c <= s <= d ->
  b <= 0 -> c <= 0 -> 0 <= d -> t * s <= a * c /\ a * d <= t * s.
Proof.
intros a b c d t s Ht Hs Hb Hc Hd.
assert (P1 : 0 <= - t * (s - c)) by (apply Rmult_le_pos; lra).
assert (P2 : 0 <= (t - a) * - c) by (apply Rmult_le_pos; lra).
assert (P3 : 0 <= - t * (d - s)) by (apply Rmult_le_pos; lra).
assert (P4 : 0 <= (t - a) * d) by (apply Rmult_le_pos; lra).
split; lra.
Qed.

Lemma corners_8w :
  forall a b c d t s, a <= t <= b -> c <= s <= d ->
  a <= 0 -> 0 <= b -> 0 <= c -> t * s <= b * d /\ a * d <= t * s.
Proof.
intros a b c d t s Ht Hs Ha Hb Hc.
assert (P1 : 0 <= (b - t) * s) by (apply Rmult_le_pos; lra).
assert (P2 : 0 <= b * (d - s)) by (apply Rmult_le_pos; lra).
assert (P3 : 0 <= (t - a) * s) by (apply Rmult_le_pos; lra).
assert (P4 : 0 <= - a * (d - s)) by (apply Rmult_le_pos; lra).
split; lra.
Qed.

Lemma corners_4w :
  forall a b c d t s, a <= t <= b -> c <= s <= d ->
  a <= 0 -> 0 <= b -> d <= 0 -> t * s <= a * c /\ b * c <= t * s.
Proof.
intros a b c d t s Ht Hs Ha Hb Hd.
assert (P1 : 0 <= (t - a) * - s) by (apply Rmult_le_pos; lra).
assert (P2 : 0 <= - a * (s - c)) by (apply Rmult_le_pos; lra).
assert (P3 : 0 <= (b - t) * - s) by (apply Rmult_le_pos; lra).
assert (P4 : 0 <= b * (s - c)) by (apply Rmult_le_pos; lra).
split; lra.
Qed.

Lemma corners_0w :
  forall a b c d t s, a <= t <= b -> c <= s <= d ->
  a <= 0 -> 0 <= b -> c <= 0 -> 0 <= d ->
  t * s <= Rmax (a * c) (b * d) /\ - (t * s) <= Rmax (- (a * d)) (- (b * c)).
Proof.
intros a b c d t s Ht Hs Ha Hb Hc Hd.
assert (Q1 : 0 <= b * d) by (apply Rmult_le_pos; lra).
assert (Q2 : 0 <= - a * d) by (apply Rmult_le_pos; lra).
split.
- destruct (Rle_or_lt 0 t) as [T|T]; destruct (Rle_or_lt 0 s) as [S|S].
  + apply Rle_trans with (2 := Rmax_r _ _).
    assert (P1 : 0 <= (b - t) * s) by (apply Rmult_le_pos; lra).
    assert (P2 : 0 <= b * (d - s)) by (apply Rmult_le_pos; lra). lra.
  + apply Rle_trans with (2 := Rmax_r _ _).
    assert (P1 : 0 <= t * - s) by (apply Rmult_le_pos; lra). lra.
  + apply Rle_trans with (2 := Rmax_r _ _).
    assert (P1 : 0 <= - t * s) by (apply Rmult_le_pos; lra). lra.
  + apply Rle_trans with (2 := Rmax_l _ _).
    assert (P1 : 0 <= (t - a) * - s) by (apply Rmult_le_pos; lra).
    assert (P2 : 0 <= - a * (s - c)) by (apply Rmult_le_pos; lra). lra.
- destruct (Rle_or_lt 0 t) as [T|T]; destruct (Rle_or_lt 0 s) as [S|S].
  + apply Rle_trans with (2 := Rmax_l _ _).
    assert (P1 : 0 <= t * s) by (apply Rmult_le_pos; lra). lra.
  + apply Rle_trans with (2 := Rmax_r _ _).
    assert (P1 : 0 <= (b - t) * - s) by (apply Rmult_le_pos; lra).
    assert (P2 : 0 <= b * (s - c)) by (apply Rmult_le_pos; lra). lra.
  + apply Rle_trans with (2 := Rmax_l _ _).
    assert (P1 : 0 <= (t - a) * s) by (apply Rmult_le_pos; lra).
    assert (P2 : 0 <= - a * (d - s)) by (apply Rmult_le_pos; lra). lra.
  + apply Rle_trans with (2 := Rmax_l _ _).
    assert (P1 : 0 <= - t * - s) by (apply Rmult_le_pos; lra). lra.
Qed.

(** * The header's mask operations on registers of two lanes *)

Definition vzero : V := mkV 0 0.
Definition vblend (m : M) (a b : V) : V :=
  mkV (blend (fst m) (lane0 a) (lane0 b)) (blend (snd m) (lane1 a) (lane1 b)).
Definition mdup0 (m : M) : M := (fst m, fst m).
Definition mdup1 (m : M) : M := (snd m, snd m).
Definition mor (m n : M) : M := (fst m || fst n, snd m || snd n)%bool.

(* What a sign test of a head guarantees: le0, or a test that may answer either way on zero. *)
Definition le0_spec (b : bool) (h : R) : Prop := (b = true -> h <= 0) /\ (b = false -> 0 <= h).

Lemma le0_spec_le0 : forall h, le0_spec (le0 h) h.
Proof.
intros h. unfold le0_spec, le0.
destruct (Rle_bool_spec h 0) as [H|H]; split; intros E; try discriminate; lra.
Qed.

Section MulKernels.
Variable emin prec : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.

Notation fexp := (FLT_exp emin prec).
Notation format := (generic_format radix2 fexp).
Local Notation reg uh nh ul nl := (mkR (mkV uh nh) (mkV ul nl)).

(** * Facts used throughout *)

Lemma rel_prod_bounds : (7 <= prec)%Z -> 0 <= 40 * (u prec * u prec) <= 1.
Proof.
intros Hp.
assert (U0 : 0 <= u prec) by (unfold u; apply bpow_ge_0).
assert (U1 : u prec <= / 128).
{ unfold u. change (/ 128) with (bpow radix2 (-7)). apply bpow_le. lia. }
assert (K : u prec * u prec <= / 128 * / 128) by (apply Rmult_le_compat; lra).
assert (K0 : 0 <= u prec * u prec) by (apply Rmult_le_pos; lra).
lra.
Qed.

Lemma un_up : forall h l, upper_normalized emin prec h l -> up_or_neg emin prec h l.
Proof. intros h l N. unfold up_or_neg. left. exact N. Qed.

Lemma un_neg : forall h l, upper_normalized emin prec h l -> up_or_neg emin prec (- h) (- l).
Proof. intros h l N. unfold up_or_neg. right. rewrite !Ropp_involutive. exact N. Qed.

Lemma zero_normalized : upper_normalized emin prec 0 0.
Proof. apply (number_normalized emin prec). apply generic_format_0. Qed.

(* The sign of a value from a test of its head. *)
Lemma value_sign :
  forall b h l, upper_normalized emin prec h l -> le0_spec b h ->
  (b = true -> h + l <= 0) /\ (b = false -> 0 <= h + l).
Proof.
intros b h l N [S1 S2].
destruct (upper_normalized_sign emin prec h l N) as [[A1 _] [[_ B2] _]].
split; intros E.
- apply A1. exact (S1 E).
- destruct (Rlt_or_le (h + l) 0) as [L|L]; [| exact L].
  generalize (B2 L) (S2 E). lra.
Qed.

(* One lane of pair_mul within A |v| + B of every v above the exact product, and of every v
   below the negated exact product, from pair_mul_excess. *)
Lemma lane_upper :
  (7 <= prec)%Z ->
  forall ph pl qh ql v,
  up_or_neg emin prec ph pl -> up_or_neg emin prec qh ql ->
  (ph + pl) * (qh + ql) <= v ->
  fst (snd (pair_mul emin prec ph pl qh ql)) + snd (snd (pair_mul emin prec ph pl qh ql)) - v
  <= 40 * (u prec * u prec) * Rabs v + 8 * eta emin.
Proof.
intros Hp ph pl qh ql v P Q H.
generalize (pair_mul_excess emin prec Hp ph pl qh ql P Q). cbv zeta. intros [_ E].
apply (within_upper _ _ ((ph + pl) * (qh + ql)) v _ (rel_prod_bounds Hp) H).
replace (40 * (u prec * u prec) * Rabs ((ph + pl) * (qh + ql)))
  with (40 * (u prec * (u prec * Rabs ((ph + pl) * (qh + ql))))) by ring.
exact E.
Qed.

Lemma lane_lower :
  (7 <= prec)%Z ->
  forall ph pl qh ql v,
  up_or_neg emin prec ph pl -> up_or_neg emin prec qh ql ->
  v <= - ((ph + pl) * (qh + ql)) ->
  v - (- (fst (snd (pair_mul emin prec ph pl qh ql)) + snd (snd (pair_mul emin prec ph pl qh ql))))
  <= 40 * (u prec * u prec) * Rabs v + 8 * eta emin.
Proof.
intros Hp ph pl qh ql v P Q H.
generalize (pair_mul_excess emin prec Hp ph pl qh ql P Q). cbv zeta. intros [_ E].
apply (within_lower _ _ ((ph + pl) * (qh + ql)) v _ (rel_prod_bounds Hp) H).
replace (40 * (u prec * u prec) * Rabs ((ph + pl) * (qh + ql)))
  with (40 * (u prec * (u prec * Rabs ((ph + pl) * (qh + ql))))) by ring.
exact E.
Qed.

(** * The product: the branch form with its tests as parameters *)

Definition mul_branch_by (bx ax dy cy : bool) (x y : Rg) : Rg :=
  if ax then
    (if cy then mul_case emin prec 10 x y
     else if dy then mul_case emin prec 6 x y
     else mul_case emin prec 2 x y)
  else if bx then
    (if cy then mul_case emin prec 9 x y
     else if dy then mul_case emin prec 5 x y
     else mul_case emin prec 1 x y)
  else if cy then mul_case emin prec 8 x y
  else if dy then mul_case emin prec 4 x y
  else mul_zero_zero emin prec x y.

Theorem mul_branch_eq :
  forall x y : Rg,
  mul_branch emin prec x y =
  mul_branch_by (le0 (lane0 (hreg x))) (le0 (lane1 (hreg x)))
                (le0 (lane0 (hreg y))) (le0 (lane1 (hreg y))) x y.
Proof. reflexivity. Qed.

(* The listing's form: the table at the index bx + 2 ax + 4 dy + 8 cy, and the select of the
   two candidates where zz holds. *)
Definition table_index (bx ax dy cy : bool) : nat :=
  ((if bx then 1 else 0) + (if ax then 2 else 0) + (if dy then 4 else 0)
   + (if cy then 8 else 0))%nat.

Definition mul_table_by (bx ax dy cy : bool) (x y : Rg) : Rg :=
  let zz := (negb ax && negb bx && negb cy && negb dy)%bool in
  if zz then mul_zero_zero emin prec x y
  else mul_case emin prec (table_index bx ax dy cy) x y.

(* The listing's selects are the probe's branches, for all sixteen answers of the tests: the
   table's rows 3, 7, 11 to 15 (a zero operand) are copies of rows 2, 6, 10, 8, 9, 10, 10. *)
Theorem mul_table_by_eq :
  forall (bx ax dy cy : bool) (x y : Rg),
  mul_table_by bx ax dy cy x y = mul_branch_by bx ax dy cy x y.
Proof. intros [|] [|] [|] [|] x y; reflexivity. Qed.

(* The cases with weak hypotheses, as the probe's case lemmas. *)
Ltac case_facts :=
  match goal with
  | |- context [mul_one emin prec (reg ?a ?b ?c ?d) (reg ?e ?f ?g ?h)] =>
      destruct (mul_one_correct emin prec a b c d e f g h) as [Cz [H0 H1]]
  end;
  split; [match goal with Hc : canonical _ _ _ |- _ => exact Hc end|];
  intros t s [T1 T2] [S1 S2]; unfold mem;
  unfold hi, nlo in T1, T2, S1, S2; cbn [lane0 lane1 hreg lreg] in T1, T2, S1, S2.

Lemma case_2w :
  forall xuh xnh xul xnl yuh ynh yul ynl,
  xnh + xnl <= 0 -> 0 <= ynh + ynl -> 0 <= yuh + yul ->
  case_ok emin prec (mul_case emin prec 2 (reg xuh xnh xul xnl) (reg yuh ynh yul ynl))
          (reg xuh xnh xul xnl) (reg yuh ynh yul ynl).
Proof.
intros xuh xnh xul xnl yuh ynh yul ynl Sx Sy1 Sy2. unfold case_ok.
change (mul_case emin prec 2 (reg xuh xnh xul xnl) (reg yuh ynh yul ynl))
  with (mul_one emin prec (reg xuh xuh xul xul) (reg yuh ynh yul ynl)).
case_facts.
destruct (corners_2w (- (xnh + xnl)) (xuh + xul) (- (ynh + ynl)) (yuh + yul) t s
            (conj T1 T2) (conj S1 S2) ltac:(lra) ltac:(lra) ltac:(lra)) as [R1 R2].
split; lra.
Qed.

Lemma case_1w :
  forall xuh xnh xul xnl yuh ynh yul ynl,
  xuh + xul <= 0 -> 0 <= ynh + ynl -> 0 <= yuh + yul ->
  case_ok emin prec (mul_case emin prec 1 (reg xuh xnh xul xnl) (reg yuh ynh yul ynl))
          (reg xuh xnh xul xnl) (reg yuh ynh yul ynl).
Proof.
intros xuh xnh xul xnl yuh ynh yul ynl Sx Sy1 Sy2. unfold case_ok.
change (mul_case emin prec 1 (reg xuh xnh xul xnl) (reg yuh ynh yul ynl))
  with (mul_one emin prec (reg xnh xnh xnl xnl) (reg ynh yuh ynl yul)).
case_facts.
destruct (corners_1w (- (xnh + xnl)) (xuh + xul) (- (ynh + ynl)) (yuh + yul) t s
            (conj T1 T2) (conj S1 S2) ltac:(lra) ltac:(lra) ltac:(lra)) as [R1 R2].
split; lra.
Qed.

Lemma case_8w :
  forall xuh xnh xul xnl yuh ynh yul ynl,
  0 <= xnh + xnl -> 0 <= xuh + xul -> ynh + ynl <= 0 ->
  case_ok emin prec (mul_case emin prec 8 (reg xuh xnh xul xnl) (reg yuh ynh yul ynl))
          (reg xuh xnh xul xnl) (reg yuh ynh yul ynl).
Proof.
intros xuh xnh xul xnl yuh ynh yul ynl Sx1 Sx2 Sy. unfold case_ok.
change (mul_case emin prec 8 (reg xuh xnh xul xnl) (reg yuh ynh yul ynl))
  with (mul_one emin prec (reg xuh xnh xul xnl) (reg yuh yuh yul yul)).
case_facts.
destruct (corners_8w (- (xnh + xnl)) (xuh + xul) (- (ynh + ynl)) (yuh + yul) t s
            (conj T1 T2) (conj S1 S2) ltac:(lra) ltac:(lra) ltac:(lra)) as [R1 R2].
split; lra.
Qed.

Lemma case_4w :
  forall xuh xnh xul xnl yuh ynh yul ynl,
  0 <= xnh + xnl -> 0 <= xuh + xul -> yuh + yul <= 0 ->
  case_ok emin prec (mul_case emin prec 4 (reg xuh xnh xul xnl) (reg yuh ynh yul ynl))
          (reg xuh xnh xul xnl) (reg yuh ynh yul ynl).
Proof.
intros xuh xnh xul xnl yuh ynh yul ynl Sx1 Sx2 Sy. unfold case_ok.
change (mul_case emin prec 4 (reg xuh xnh xul xnl) (reg yuh ynh yul ynl))
  with (mul_one emin prec (reg xnh xuh xnl xul) (reg ynh ynh ynl ynl)).
case_facts.
destruct (corners_4w (- (xnh + xnl)) (xuh + xul) (- (ynh + ynl)) (yuh + yul) t s
            (conj T1 T2) (conj S1 S2) ltac:(lra) ltac:(lra) ltac:(lra)) as [R1 R2].
split; lra.
Qed.

Lemma case_0w :
  forall xuh xnh xul xnl yuh ynh yul ynl,
  0 <= xnh + xnl -> 0 <= xuh + xul -> 0 <= ynh + ynl -> 0 <= yuh + yul ->
  case_ok emin prec (mul_zero_zero emin prec (reg xuh xnh xul xnl) (reg yuh ynh yul ynl))
          (reg xuh xnh xul xnl) (reg yuh ynh yul ynl).
Proof.
intros xuh xnh xul xnl yuh ynh yul ynl Sx1 Sx2 Sy1 Sy2. unfold case_ok.
destruct (zero_zero_values emin prec xuh xnh xul xnl yuh ynh yul ynl) as [C [H0 H1]].
split; [exact C|].
intros t s [T1 T2] [S1 S2]; unfold mem.
unfold hi, nlo in T1, T2, S1, S2. cbn [lane0 lane1 hreg lreg] in T1, T2, S1, S2.
destruct (corners_0w (- (xnh + xnl)) (xuh + xul) (- (ynh + ynl)) (yuh + yul) t s
            (conj T1 T2) (conj S1 S2) ltac:(lra) ltac:(lra) ltac:(lra) ltac:(lra)) as [R1 R2].
replace (- (xnh + xnl) * - (ynh + ynl)) with ((xnh + xnl) * (ynh + ynl)) in R1 by ring.
replace (- (- (xnh + xnl) * (yuh + yul))) with ((xnh + xnl) * (yuh + yul)) in R2 by ring.
replace (- ((xuh + xul) * - (ynh + ynl))) with ((xuh + xul) * (ynh + ynl)) in R2 by ring.
split; lra.
Qed.

(* Containment and the invariant, for canonical operands and tests that may answer either way
   on a zero head. *)
Theorem mul_branch_by_correct :
  forall (bx ax dy cy : bool) (x y : Rg),
  canonical emin prec x -> canonical emin prec y ->
  le0_spec bx (lane0 (hreg x)) -> le0_spec ax (lane1 (hreg x)) ->
  le0_spec dy (lane0 (hreg y)) -> le0_spec cy (lane1 (hreg y)) ->
  canonical emin prec (mul_branch_by bx ax dy cy x y) /\
  forall t s, mem x t -> mem y s -> mem (mul_branch_by bx ax dy cy x y) (t * s).
Proof.
intros bx ax dy cy [[xuh xnh] [xul xnl]] [[yuh ynh] [yul ynl]] [Xu Xn] [Yu Yn] Bx Ax Dy Cy.
cbn [lane0 lane1 hreg lreg] in Xu, Xn, Yu, Yn, Bx, Ax, Dy, Cy.
destruct (value_sign _ _ _ Xu Bx) as [BX1 BX0].
destruct (value_sign _ _ _ Xn Ax) as [AX1 AX0].
destruct (value_sign _ _ _ Yu Dy) as [DY1 DY0].
destruct (value_sign _ _ _ Yn Cy) as [CY1 CY0].
unfold mul_branch_by.
destruct ax.
- specialize (AX1 eq_refl). destruct cy.
  + exact (case_10 emin prec _ _ _ _ _ _ _ _ AX1 (CY1 eq_refl)).
  + specialize (CY0 eq_refl). destruct dy.
    * exact (case_6 emin prec _ _ _ _ _ _ _ _ AX1 (DY1 eq_refl)).
    * exact (case_2w _ _ _ _ _ _ _ _ AX1 CY0 (DY0 eq_refl)).
- specialize (AX0 eq_refl). destruct bx.
  + specialize (BX1 eq_refl). destruct cy.
    * exact (case_9 emin prec _ _ _ _ _ _ _ _ BX1 (CY1 eq_refl)).
    * specialize (CY0 eq_refl). destruct dy.
      -- exact (case_5 emin prec _ _ _ _ _ _ _ _ BX1 (DY1 eq_refl)).
      -- exact (case_1w _ _ _ _ _ _ _ _ BX1 CY0 (DY0 eq_refl)).
  + specialize (BX0 eq_refl). destruct cy.
    * exact (case_8w _ _ _ _ _ _ _ _ AX0 BX0 (CY1 eq_refl)).
    * specialize (CY0 eq_refl). destruct dy.
      -- exact (case_4w _ _ _ _ _ _ _ _ AX0 BX0 (DY1 eq_refl)).
      -- exact (case_0w _ _ _ _ _ _ _ _ AX0 BX0 CY0 (DY0 eq_refl)).
Qed.

Theorem mul_table_by_correct :
  forall (bx ax dy cy : bool) (x y : Rg),
  canonical emin prec x -> canonical emin prec y ->
  le0_spec bx (lane0 (hreg x)) -> le0_spec ax (lane1 (hreg x)) ->
  le0_spec dy (lane0 (hreg y)) -> le0_spec cy (lane1 (hreg y)) ->
  canonical emin prec (mul_table_by bx ax dy cy x y) /\
  forall t s, mem x t -> mem y s -> mem (mul_table_by bx ax dy cy x y) (t * s).
Proof.
intros bx ax dy cy x y Cx Cy Bx Ax Dy Cy'. rewrite mul_table_by_eq.
exact (mul_branch_by_correct bx ax dy cy x y Cx Cy Bx Ax Dy Cy').
Qed.

(** * The product: the width bound *)

(* I4' for a result z of the product of x and y. *)
Definition prod_width (x y z : Rg) : Prop :=
  (forall v, (forall t s, mem x t -> mem y s -> t * s <= v) ->
   hi z - v <= 40 * (u prec * u prec) * Rabs v + 8 * eta emin) /\
  (forall v, (forall t s, mem x t -> mem y s -> v <= t * s) ->
   v - (- nlo z) <= 40 * (u prec * u prec) * Rabs v + 8 * eta emin).

(* One candidate per lane: lane 0 the product of members t0 s0, lane 1 the negated product of
   members t1 s1. *)
Lemma mul_one_width :
  (7 <= prec)%Z ->
  forall (x y : Rg) ph0 ph1 pl0 pl1 qh0 qh1 ql0 ql1 t0 s0 t1 s1,
  up_or_neg emin prec ph0 pl0 -> up_or_neg emin prec qh0 ql0 ->
  up_or_neg emin prec ph1 pl1 -> up_or_neg emin prec qh1 ql1 ->
  mem x t0 -> mem y s0 -> mem x t1 -> mem y s1 ->
  (ph0 + pl0) * (qh0 + ql0) = t0 * s0 ->
  (ph1 + pl1) * (qh1 + ql1) = - (t1 * s1) ->
  prod_width x y (mul_one emin prec (reg ph0 ph1 pl0 pl1) (reg qh0 qh1 ql0 ql1)).
Proof.
intros Hp x y ph0 ph1 pl0 pl1 qh0 qh1 ql0 ql1 t0 s0 t1 s1 P0 Q0 P1 Q1 Mt0 Ms0 Mt1 Ms1 E0 E1.
unfold prod_width, mul_one, pair_mul_v, hi, nlo. cbn [lane0 lane1 hreg lreg fst snd].
split; intros v Hv.
- apply lane_upper; try assumption. rewrite E0. apply Hv; assumption.
- apply lane_lower; try assumption. rewrite E1, Ropp_involutive. apply Hv; assumption.
Qed.

Ltac width_side :=
  match goal with
  | |- up_or_neg _ _ (- _) (- _) => apply un_neg; assumption
  | |- up_or_neg _ _ _ _ => apply un_up; assumption
  | |- mem _ _ => unfold mem, hi, nlo; cbn [lane0 lane1 hreg lreg]; lra
  | |- _ = _ => ring
  end.

(* Each case of the table: the corners its lanes compute (a = lo x, b = hi x, c = lo y,
   d = hi y). The signs do not matter here: only that the corners are members. *)
Section Cases.
Hypothesis Hp : (7 <= prec)%Z.
Variables xuh xnh xul xnl yuh ynh yul ynl : R.
Hypothesis Xu : upper_normalized emin prec xuh xul.
Hypothesis Xn : upper_normalized emin prec xnh xnl.
Hypothesis Yu : upper_normalized emin prec yuh yul.
Hypothesis Yn : upper_normalized emin prec ynh ynl.
Hypothesis Ex : - (xnh + xnl) <= xuh + xul.
Hypothesis Ey : - (ynh + ynl) <= yuh + yul.

Local Notation x := (reg xuh xnh xul xnl).
Local Notation y := (reg yuh ynh yul ynl).
Local Notation a := (- (xnh + xnl)).
Local Notation b := (xuh + xul).
Local Notation c := (- (ynh + ynl)).
Local Notation d := (yuh + yul).

Lemma case_10_width : prod_width x y (mul_case emin prec 10 x y).
Proof.
change (mul_case emin prec 10 x y) with (mul_one emin prec x (reg yuh (- ynh) yul (- ynl))).
apply (mul_one_width Hp _ _ _ _ _ _ _ _ _ _ b d a c); width_side.
Qed.

Lemma case_6_width : prod_width x y (mul_case emin prec 6 x y).
Proof.
change (mul_case emin prec 6 x y)
  with (mul_one emin prec (reg xnh xuh xnl xul) (reg (- yuh) ynh (- yul) ynl)).
apply (mul_one_width Hp _ _ _ _ _ _ _ _ _ _ a d b c); width_side.
Qed.

Lemma case_2_width : prod_width x y (mul_case emin prec 2 x y).
Proof.
change (mul_case emin prec 2 x y) with (mul_one emin prec (reg xuh xuh xul xul) y).
apply (mul_one_width Hp _ _ _ _ _ _ _ _ _ _ b d b c); width_side.
Qed.

Lemma case_9_width : prod_width x y (mul_case emin prec 9 x y).
Proof.
change (mul_case emin prec 9 x y) with (mul_one emin prec x (reg (- ynh) yuh (- ynl) yul)).
apply (mul_one_width Hp _ _ _ _ _ _ _ _ _ _ b c a d); width_side.
Qed.

Lemma case_5_width : prod_width x y (mul_case emin prec 5 x y).
Proof.
change (mul_case emin prec 5 x y)
  with (mul_one emin prec (reg xnh xuh xnl xul) (reg ynh (- yuh) ynl (- yul))).
apply (mul_one_width Hp _ _ _ _ _ _ _ _ _ _ a c b d); width_side.
Qed.

Lemma case_1_width : prod_width x y (mul_case emin prec 1 x y).
Proof.
change (mul_case emin prec 1 x y)
  with (mul_one emin prec (reg xnh xnh xnl xnl) (reg ynh yuh ynl yul)).
apply (mul_one_width Hp _ _ _ _ _ _ _ _ _ _ a c a d); width_side.
Qed.

Lemma case_8_width : prod_width x y (mul_case emin prec 8 x y).
Proof.
change (mul_case emin prec 8 x y) with (mul_one emin prec x (reg yuh yuh yul yul)).
apply (mul_one_width Hp _ _ _ _ _ _ _ _ _ _ b d a d); width_side.
Qed.

Lemma case_4_width : prod_width x y (mul_case emin prec 4 x y).
Proof.
change (mul_case emin prec 4 x y)
  with (mul_one emin prec (reg xnh xuh xnl xul) (reg ynh ynh ynl ynl)).
apply (mul_one_width Hp _ _ _ _ _ _ _ _ _ _ a c b c); width_side.
Qed.

(* Two candidates per lane: each within the bound, and so the greater one. *)
Lemma case_0_width : prod_width x y (mul_zero_zero emin prec x y).
Proof.
rewrite (mul_zero_zero_eq emin prec).
destruct (pair_mul_correct emin prec xnh xnl ynh ynl) as [_ Na0].
destruct (pair_mul_correct emin prec xnh xnl yuh yul) as [_ Na1].
destruct (pair_mul_correct emin prec xuh xul yuh yul) as [_ Nb0].
destruct (pair_mul_correct emin prec xuh xul ynh ynl) as [_ Nb1].
destruct (lexmax_v_correct emin prec
            (mkV (fst (snd (pair_mul emin prec xnh xnl ynh ynl)))
                 (fst (snd (pair_mul emin prec xnh xnl yuh yul))))
            (mkV (snd (snd (pair_mul emin prec xnh xnl ynh ynl)))
                 (snd (snd (pair_mul emin prec xnh xnl yuh yul))))
            (mkV (fst (snd (pair_mul emin prec xuh xul yuh yul)))
                 (fst (snd (pair_mul emin prec xuh xul ynh ynl))))
            (mkV (snd (snd (pair_mul emin prec xuh xul yuh yul)))
                 (snd (snd (pair_mul emin prec xuh xul ynh ynl))))
            Na0 Nb0 Na1 Nb1) as [_ [V0 V1]].
unfold prod_width. rewrite V0, V1. cbn [lane0 lane1].
split; intros v Hv.
- assert (A0 : (xnh + xnl) * (ynh + ynl) <= v).
  { replace ((xnh + xnl) * (ynh + ynl)) with (a * c) by ring. apply Hv; width_side. }
  assert (B0 : (xuh + xul) * (yuh + yul) <= v) by (apply Hv; width_side).
  generalize (lane_upper Hp _ _ _ _ v (un_up _ _ Xn) (un_up _ _ Yn) A0)
             (lane_upper Hp _ _ _ _ v (un_up _ _ Xu) (un_up _ _ Yu) B0).
  unfold Rmax. destruct (Rle_dec _ _); intros K1 K2; assumption.
- assert (A1 : v <= - ((xnh + xnl) * (yuh + yul))).
  { replace (- ((xnh + xnl) * (yuh + yul))) with (a * d) by ring. apply Hv; width_side. }
  assert (B1 : v <= - ((xuh + xul) * (ynh + ynl))).
  { replace (- ((xuh + xul) * (ynh + ynl))) with (b * c) by ring. apply Hv; width_side. }
  generalize (lane_lower Hp _ _ _ _ v (un_up _ _ Xn) (un_up _ _ Yu) A1)
             (lane_lower Hp _ _ _ _ v (un_up _ _ Xu) (un_up _ _ Yn) B1).
  unfold Rmax. destruct (Rle_dec _ _); intros K1 K2; assumption.
Qed.

End Cases.

(* I4' whatever the tests answer. *)
Lemma mul_branch_by_width :
  (7 <= prec)%Z ->
  forall (bx ax dy cy : bool) (x y : Rg),
  canonical emin prec x -> canonical emin prec y -> - nlo x <= hi x -> - nlo y <= hi y ->
  prod_width x y (mul_branch_by bx ax dy cy x y).
Proof.
intros Hp bx ax dy cy [[xuh xnh] [xul xnl]] [[yuh ynh] [yul ynl]] [Xu Xn] [Yu Yn] Ex Ey.
cbn [lane0 lane1 hreg lreg] in Xu, Xn, Yu, Yn.
unfold hi, nlo in Ex, Ey. cbn [lane0 lane1 hreg lreg] in Ex, Ey.
unfold mul_branch_by.
destruct ax.
- destruct cy; [apply case_10_width | destruct dy; [apply case_6_width | apply case_2_width]];
    assumption.
- destruct bx.
  + destruct cy; [apply case_9_width | destruct dy; [apply case_5_width | apply case_1_width]];
      assumption.
  + destruct cy; [apply case_8_width | destruct dy; [apply case_4_width | apply case_0_width]];
      assumption.
Qed.

Theorem mul_table_by_width :
  (7 <= prec)%Z ->
  forall (bx ax dy cy : bool) (x y : Rg),
  canonical emin prec x -> canonical emin prec y -> - nlo x <= hi x -> - nlo y <= hi y ->
  (forall v, (forall t s, mem x t -> mem y s -> t * s <= v) ->
   hi (mul_table_by bx ax dy cy x y) - v <= 40 * (u prec * u prec) * Rabs v + 8 * eta emin) /\
  (forall v, (forall t s, mem x t -> mem y s -> v <= t * s) ->
   v - (- nlo (mul_table_by bx ax dy cy x y))
     <= 40 * (u prec * u prec) * Rabs v + 8 * eta emin).
Proof.
intros Hp bx ax dy cy x y Cx Cy Ex Ey. rewrite mul_table_by_eq.
exact (mul_branch_by_width Hp bx ax dy cy x y Cx Cy Ex Ey).
Qed.

(* The probe's mul_branch: I4' in addition to its mul_branch_correct. *)
Theorem mul_branch_width :
  (7 <= prec)%Z ->
  forall x y : Rg,
  canonical emin prec x -> canonical emin prec y -> - nlo x <= hi x -> - nlo y <= hi y ->
  (forall v, (forall t s, mem x t -> mem y s -> t * s <= v) ->
   hi (mul_branch emin prec x y) - v <= 40 * (u prec * u prec) * Rabs v + 8 * eta emin) /\
  (forall v, (forall t s, mem x t -> mem y s -> v <= t * s) ->
   v - (- nlo (mul_branch emin prec x y)) <= 40 * (u prec * u prec) * Rabs v + 8 * eta emin).
Proof.
intros Hp x y Cx Cy Ex Ey. rewrite mul_branch_eq.
exact (mul_branch_by_width Hp _ _ _ _ x y Cx Cy Ex Ey).
Qed.

(* The listing with the tests le0. *)
Definition mul_2 (x y : Rg) : Rg :=
  mul_table_by (le0 (lane0 (hreg x))) (le0 (lane1 (hreg x)))
               (le0 (lane0 (hreg y))) (le0 (lane1 (hreg y))) x y.

Theorem mul_2_branch : forall x y : Rg, mul_2 x y = mul_branch emin prec x y.
Proof. intros x y. unfold mul_2. rewrite mul_table_by_eq. symmetry. apply mul_branch_eq. Qed.

Theorem mul_2_correct :
  forall x y : Rg, canonical emin prec x -> canonical emin prec y ->
  canonical emin prec (mul_2 x y) /\
  forall t s, mem x t -> mem y s -> mem (mul_2 x y) (t * s).
Proof.
intros x y Cx Cy. unfold mul_2.
exact (mul_table_by_correct _ _ _ _ x y Cx Cy (le0_spec_le0 _) (le0_spec_le0 _)
         (le0_spec_le0 _) (le0_spec_le0 _)).
Qed.

Theorem mul_2_width :
  (7 <= prec)%Z ->
  forall x y : Rg,
  canonical emin prec x -> canonical emin prec y -> - nlo x <= hi x -> - nlo y <= hi y ->
  (forall v, (forall t s, mem x t -> mem y s -> t * s <= v) ->
   hi (mul_2 x y) - v <= 40 * (u prec * u prec) * Rabs v + 8 * eta emin) /\
  (forall v, (forall t s, mem x t -> mem y s -> v <= t * s) ->
   v - (- nlo (mul_2 x y)) <= 40 * (u prec * u prec) * Rabs v + 8 * eta emin).
Proof.
intros Hp x y Cx Cy Ex Ey. unfold mul_2.
exact (mul_table_by_width Hp _ _ _ _ x y Cx Cy Ex Ey).
Qed.

(** * The product by a number *)

Definition mul_num_lane (ph pl a : R) : R * R :=
  let p := mul_up emin prec ph a in
  let e := fma_up emin prec ph a (neg p) in
  let w := add_up emin prec e (mul_up emin prec pl a) in
  fast_two_sum emin prec p w.

Definition mul_num_by (negative : bool) (x : Rg) (t : R) : Rg :=
  let pr := if negative then mkR (swap (hreg x)) (swap (lreg x)) else x in
  let r0 := mul_num_lane (lane0 (hreg pr)) (lane0 (lreg pr)) (Rabs t) in
  let r1 := mul_num_lane (lane1 (hreg pr)) (lane1 (lreg pr)) (Rabs t) in
  mkR (mkV (fst r0) (fst r1)) (mkV (snd r0) (snd r1)).

Definition mul_num_2 (x : Rg) (t : R) : Rg := mul_num_by (Rlt_bool t 0) x t.

(* pair_mul's cross term with Ql = 0 is RU(Pl a). *)
Lemma cross_term_eq :
  forall ph pl a,
  fma_up emin prec ph 0 (fma_up emin prec pl a (mul_up emin prec pl 0)) = mul_up emin prec pl a.
Proof.
intros ph pl a. unfold fma_up, mul_up.
rewrite !Rmult_0_r, (ru_0 emin prec), Rplus_0_r, Rplus_0_l.
apply (ru_id emin prec). apply (ru_format emin prec).
Qed.

Theorem mul_num_lane_eq :
  forall ph pl a, mul_num_lane ph pl a = snd (pair_mul emin prec ph pl a 0).
Proof.
intros ph pl a. unfold mul_num_lane, pair_mul. cbv zeta. cbn [snd].
rewrite cross_term_eq. reflexivity.
Qed.

Lemma mul_num_by_eq :
  forall negative uh nh ul nl t,
  mul_num_by negative (reg uh nh ul nl) t =
  let P0 := if negative then (nh, nl) else (uh, ul) in
  let P1 := if negative then (uh, ul) else (nh, nl) in
  let r0 := pair_mul emin prec (fst P0) (snd P0) (Rabs t) 0 in
  let r1 := pair_mul emin prec (fst P1) (snd P1) (Rabs t) 0 in
  mkR (mkV (fst (snd r0)) (fst (snd r1))) (mkV (snd (snd r0)) (snd (snd r1))).
Proof.
intros [|] uh nh ul nl t; unfold mul_num_by; cbv zeta;
  cbn [lane0 lane1 hreg lreg swap fst snd]; rewrite !mul_num_lane_eq; reflexivity.
Qed.

(* Containment and the invariant for all real limbs and every real t, with a test that may
   answer either way on zero. *)
Theorem mul_num_by_correct :
  forall (negative : bool) (x : Rg) (t : R),
  (negative = true -> t <= 0) -> (negative = false -> 0 <= t) ->
  canonical emin prec (mul_num_by negative x t) /\
  forall s, mem x s -> mem (mul_num_by negative x t) (s * t).
Proof.
intros negative [[uh nh] [ul nl]] t HN HP.
rewrite mul_num_by_eq. cbv zeta.
split.
- unfold canonical. cbn [lane0 lane1 hreg lreg].
  split; exact (pair_mul_normalized emin prec _ _ _ _).
- intros s [S1 S2]. unfold mem, hi, nlo in *. cbn [lane0 lane1 hreg lreg] in *.
  destruct negative.
  + specialize (HN eq_refl). rewrite (Rabs_left1 t HN). cbn [fst snd].
    generalize (pair_mul_upper emin prec nh nl (- t) 0) (pair_mul_upper emin prec uh ul (- t) 0).
    cbv zeta. intros U0 U1.
    assert (P1 : 0 <= (s + (nh + nl)) * - t) by (apply Rmult_le_pos; lra).
    assert (P2 : 0 <= ((uh + ul) - s) * - t) by (apply Rmult_le_pos; lra).
    split; lra.
  + specialize (HP eq_refl). rewrite (Rabs_pos_eq t HP). cbn [fst snd].
    generalize (pair_mul_upper emin prec uh ul t 0) (pair_mul_upper emin prec nh nl t 0).
    cbv zeta. intros U0 U1.
    assert (P1 : 0 <= ((uh + ul) - s) * t) by (apply Rmult_le_pos; lra).
    assert (P2 : 0 <= (s + (nh + nl)) * t) by (apply Rmult_le_pos; lra).
    split; lra.
Qed.

Theorem mul_num_by_width :
  (7 <= prec)%Z ->
  forall (negative : bool) (x : Rg) (t : R),
  canonical emin prec x -> - nlo x <= hi x -> format t ->
  (negative = true -> t <= 0) -> (negative = false -> 0 <= t) ->
  (forall v, (forall s, mem x s -> s * t <= v) ->
   hi (mul_num_by negative x t) - v <= 40 * (u prec * u prec) * Rabs v + 8 * eta emin) /\
  (forall v, (forall s, mem x s -> v <= s * t) ->
   v - (- nlo (mul_num_by negative x t)) <= 40 * (u prec * u prec) * Rabs v + 8 * eta emin).
Proof.
intros Hp negative [[uh nh] [ul nl]] t [Xu Xn] Ex Ft HN HP.
cbn [lane0 lane1 hreg lreg] in Xu, Xn. unfold hi, nlo in Ex. cbn [lane0 lane1 hreg lreg] in Ex.
assert (Nt : up_or_neg emin prec (Rabs t) 0).
{ apply un_up. apply (number_normalized emin prec). apply generic_format_abs. exact Ft. }
rewrite mul_num_by_eq. cbv zeta. unfold hi, nlo. cbn [lane0 lane1 hreg lreg].
destruct negative.
- specialize (HN eq_refl). cbn [fst snd].
  split; intros v Hv.
  + apply lane_upper; [exact Hp | apply un_up; exact Xn | exact Nt |].
    rewrite (Rabs_left1 t HN), Rplus_0_r.
    replace ((nh + nl) * - t) with ((- (nh + nl)) * t) by ring. apply Hv. width_side.
  + apply lane_lower; [exact Hp | apply un_up; exact Xu | exact Nt |].
    rewrite (Rabs_left1 t HN), Rplus_0_r.
    replace (- ((uh + ul) * - t)) with ((uh + ul) * t) by ring. apply Hv. width_side.
- specialize (HP eq_refl). cbn [fst snd].
  split; intros v Hv.
  + apply lane_upper; [exact Hp | apply un_up; exact Xu | exact Nt |].
    rewrite (Rabs_pos_eq t HP), Rplus_0_r. apply Hv. width_side.
  + apply lane_lower; [exact Hp | apply un_up; exact Xn | exact Nt |].
    rewrite (Rabs_pos_eq t HP), Rplus_0_r.
    replace (- ((nh + nl) * t)) with ((- (nh + nl)) * t) by ring. apply Hv. width_side.
Qed.

Lemma lt0_spec : forall t, (Rlt_bool t 0 = true -> t <= 0) /\ (Rlt_bool t 0 = false -> 0 <= t).
Proof.
intros t. destruct (Rlt_bool_spec t 0) as [H|H]; split; intros E; try discriminate; lra.
Qed.

Theorem mul_num_2_correct :
  forall (x : Rg) (t : R),
  canonical emin prec (mul_num_2 x t) /\ forall s, mem x s -> mem (mul_num_2 x t) (s * t).
Proof.
intros x t. destruct (lt0_spec t) as [N P]. exact (mul_num_by_correct _ x t N P).
Qed.

Theorem mul_num_2_width :
  (7 <= prec)%Z ->
  forall (x : Rg) (t : R), canonical emin prec x -> - nlo x <= hi x -> format t ->
  (forall v, (forall s, mem x s -> s * t <= v) ->
   hi (mul_num_2 x t) - v <= 40 * (u prec * u prec) * Rabs v + 8 * eta emin) /\
  (forall v, (forall s, mem x s -> v <= s * t) ->
   v - (- nlo (mul_num_2 x t)) <= 40 * (u prec * u prec) * Rabs v + 8 * eta emin).
Proof.
intros Hp x t Cx Ex Ft. destruct (lt0_spec t) as [N P].
exact (mul_num_by_width Hp _ x t Cx Ex Ft N P).
Qed.

(** * The square *)

(* sqr_r with its tests xle = (le0(xuh), le0(xnh)) as a parameter: lane 0 tests b <= 0, lane 1
   tests a >= 0. *)
Definition sqr_by (xle : M) (x : Rg) : Rg :=
  let mm := lexmax_v (hreg x) (lreg x) (swap (hreg x)) (swap (lreg x)) in
  let ap := mdup1 xle in
  let bn := mdup0 xle in
  let sh := vblend ap (hreg x) (swap (hreg x)) in
  let sl := vblend ap (lreg x) (swap (lreg x)) in
  let keep := mor ap bn in
  let ph := vblend mlane1 (vblend keep sh vzero) (hreg mm) in
  let pl := vblend mlane1 (vblend keep sl vzero) (lreg mm) in
  let qh := flip mlane1 ph in
  let ql := flip mlane1 pl in
  snd (pair_mul_v emin prec ph pl qh ql).

Definition sqr_2 (x : Rg) : Rg := sqr_by (le0 (lane0 (hreg x)), le0 (lane1 (hreg x))) x.

(* The pair m of lane 1. *)
Definition sqr_low (ap bn : bool) (uh nh ul nl : R) : R * R :=
  if ap then (nh, nl) else if bn then (uh, ul) else (0, 0).

Lemma sqr_by_eq :
  forall bn ap uh nh ul nl,
  sqr_by (bn, ap) (reg uh nh ul nl) =
  let mM := lexmax uh ul nh nl in
  let m := sqr_low ap bn uh nh ul nl in
  let r0 := pair_mul emin prec (fst mM) (snd mM) (fst mM) (snd mM) in
  let r1 := pair_mul emin prec (fst m) (snd m) (- fst m) (- snd m) in
  mkR (mkV (fst (snd r0)) (fst (snd r1))) (mkV (snd (snd r0)) (snd (snd r1))).
Proof. intros [|] [|] uh nh ul nl; reflexivity. Qed.

Lemma sqr_low_normalized :
  forall ap bn uh nh ul nl,
  upper_normalized emin prec uh ul -> upper_normalized emin prec nh nl ->
  upper_normalized emin prec (fst (sqr_low ap bn uh nh ul nl)) (snd (sqr_low ap bn uh nh ul nl)).
Proof.
intros [|] [|] uh nh ul nl Xu Xn; cbn [sqr_low fst snd];
  first [exact Xu | exact Xn | exact zero_normalized].
Qed.

(* Containment and the invariant: only the half "true gives <= 0" of the tests is used. *)
Theorem sqr_by_correct :
  forall (bn ap : bool) (x : Rg),
  canonical emin prec x ->
  (bn = true -> lane0 (hreg x) <= 0) -> (ap = true -> lane1 (hreg x) <= 0) ->
  canonical emin prec (sqr_by (bn, ap) x) /\
  forall s, mem x s -> mem (sqr_by (bn, ap) x) (s * s).
Proof.
intros bn ap [[uh nh] [ul nl]] [Xu Xn] HB HA.
cbn [lane0 lane1 hreg lreg] in Xu, Xn, HB, HA.
destruct (upper_normalized_sign emin prec uh ul Xu) as [[SB _] _].
destruct (upper_normalized_sign emin prec nh nl Xn) as [[SA _] _].
destruct (lexmax_correct emin prec uh ul nh nl Xu Xn) as [_ [VM _]].
rewrite sqr_by_eq. cbv zeta.
split.
- unfold canonical. cbn [lane0 lane1 hreg lreg].
  split; exact (pair_mul_normalized emin prec _ _ _ _).
- intros s [S1 S2]. unfold mem, hi, nlo in *. cbn [lane0 lane1 hreg lreg] in *.
  generalize (pair_mul_upper emin prec (fst (lexmax uh ul nh nl)) (snd (lexmax uh ul nh nl))
                (fst (lexmax uh ul nh nl)) (snd (lexmax uh ul nh nl))).
  generalize (pair_mul_upper emin prec (fst (sqr_low ap bn uh nh ul nl))
                (snd (sqr_low ap bn uh nh ul nl))
                (- fst (sqr_low ap bn uh nh ul nl)) (- snd (sqr_low ap bn uh nh ul nl))).
  cbv zeta. rewrite VM. intros U1 U0.
  split.
  + (* -(nlo z) <= m m <= s s *)
    revert U1. unfold sqr_low. destruct ap; [| destruct bn]; cbn [fst snd]; intros U1.
    * specialize (SA (HA eq_refl)).
      assert (P : 0 <= (s + (nh + nl)) * (s - (nh + nl))) by (apply Rmult_le_pos; lra).
      lra.
    * specialize (SB (HB eq_refl)).
      assert (P : 0 <= ((uh + ul) - s) * (- s - (uh + ul))) by (apply Rmult_le_pos; lra).
      lra.
    * pose proof (Rle_0_sqr s) as P. unfold Rsqr in P. lra.
  + (* s s <= M M <= hi z, M = max(hi x, -lo x) *)
    revert U0. unfold Rmax. destruct (Rle_dec (uh + ul) (nh + nl)) as [L|L]; intros U0.
    * assert (P : 0 <= ((nh + nl) - s) * ((nh + nl) + s)) by (apply Rmult_le_pos; lra).
      lra.
    * assert (P : 0 <= ((uh + ul) - s) * ((uh + ul) + s)) by (apply Rmult_le_pos; lra).
      lra.
Qed.

Theorem sqr_by_width :
  (7 <= prec)%Z ->
  forall (bn ap : bool) (x : Rg),
  canonical emin prec x -> - nlo x <= hi x ->
  le0_spec bn (lane0 (hreg x)) -> le0_spec ap (lane1 (hreg x)) ->
  (forall v, (forall s, mem x s -> s * s <= v) ->
   hi (sqr_by (bn, ap) x) - v <= 40 * (u prec * u prec) * Rabs v + 8 * eta emin) /\
  (forall v, (forall s, mem x s -> v <= s * s) ->
   v - (- nlo (sqr_by (bn, ap) x)) <= 40 * (u prec * u prec) * Rabs v + 8 * eta emin).
Proof.
intros Hp bn ap [[uh nh] [ul nl]] [Xu Xn] Ex HB HA.
cbn [lane0 lane1 hreg lreg] in Xu, Xn, HB, HA.
unfold hi, nlo in Ex. cbn [lane0 lane1 hreg lreg] in Ex.
destruct (lexmax_correct emin prec uh ul nh nl Xu Xn) as [_ [VM NM]].
pose proof (sqr_low_normalized ap bn uh nh ul nl Xu Xn) as Nm.
destruct (value_sign _ _ _ Xu HB) as [_ B0].
destruct (value_sign _ _ _ Xn HA) as [_ A0].
rewrite sqr_by_eq. cbv zeta. unfold hi, nlo. cbn [lane0 lane1 hreg lreg].
split; intros v Hv.
- apply lane_upper; [exact Hp | apply un_up; exact NM | apply un_up; exact NM |].
  rewrite VM. unfold Rmax. destruct (Rle_dec (uh + ul) (nh + nl)) as [L|L].
  + replace ((nh + nl) * (nh + nl)) with ((- (nh + nl)) * (- (nh + nl))) by ring.
    apply Hv. width_side.
  + apply Hv. width_side.
- apply lane_lower; [exact Hp | apply un_up; exact Nm | apply un_neg; exact Nm |].
  replace (- ((fst (sqr_low ap bn uh nh ul nl) + snd (sqr_low ap bn uh nh ul nl)) *
              (- fst (sqr_low ap bn uh nh ul nl) + - snd (sqr_low ap bn uh nh ul nl))))
    with ((fst (sqr_low ap bn uh nh ul nl) + snd (sqr_low ap bn uh nh ul nl)) *
          (fst (sqr_low ap bn uh nh ul nl) + snd (sqr_low ap bn uh nh ul nl))) by ring.
  unfold sqr_low. destruct ap; [| destruct bn]; cbn [fst snd].
  + replace ((nh + nl) * (nh + nl)) with ((- (nh + nl)) * (- (nh + nl))) by ring.
    apply Hv. width_side.
  + apply Hv. width_side.
  + specialize (A0 eq_refl). specialize (B0 eq_refl).
    replace ((0 + 0) * (0 + 0)) with (0 * 0) by ring. apply Hv. width_side.
Qed.

Theorem sqr_2_correct :
  forall x : Rg, canonical emin prec x ->
  canonical emin prec (sqr_2 x) /\ forall s, mem x s -> mem (sqr_2 x) (s * s).
Proof.
intros x Cx. unfold sqr_2.
exact (sqr_by_correct _ _ x Cx (proj1 (le0_spec_le0 _)) (proj1 (le0_spec_le0 _))).
Qed.

Theorem sqr_2_width :
  (7 <= prec)%Z ->
  forall x : Rg, canonical emin prec x -> - nlo x <= hi x ->
  (forall v, (forall s, mem x s -> s * s <= v) ->
   hi (sqr_2 x) - v <= 40 * (u prec * u prec) * Rabs v + 8 * eta emin) /\
  (forall v, (forall s, mem x s -> v <= s * s) ->
   v - (- nlo (sqr_2 x)) <= 40 * (u prec * u prec) * Rabs v + 8 * eta emin).
Proof.
intros Hp x Cx Ex. unfold sqr_2.
exact (sqr_by_width Hp _ _ x Cx Ex (le0_spec_le0 _) (le0_spec_le0 _)).
Qed.

End MulKernels.
