(* div_2_2 and div_1_2: a 2-limb number, or a number, divided by a 2-limb number, with
   gradual underflow.

   Statement (div_2_2_spec): for x and y normalized, y nonzero, in any format with gradual
   underflow and precision at least 7, the result z is normalized and
       |z - x/y| <= (15 + 56 u) u^2 |x/y| + eta + 2 eta / |y0|.
   div_1_2_spec is the same for a number a of the format in place of x: the kernel guards a
   (Guard.v: the guard is the identity on a number of the format) and calls div_2_2 on
   (a, 0), which is normalized.

   Sources. The algorithm is JMP17's Algorithm 17 (DWDivDW2) with their Algorithm 9
   (DWTimesFP3, the kernel mul_2_1) at its line 2: M. Joldes, J.-M. Muller, V. Popescu,
   "Tight and rigorous error bounds for basic building blocks of double-word arithmetic",
   ACM TOMS 44(2), 2017. Their Theorem 7.1 bounds the relative error by 15 u^2 + 56 u^3 in
   the format without underflow, with Algorithm 7 at line 2, and they remark that Algorithm
   9 may be used there "without changing much the error bound". Their proof uses the
   relative error of line 2 through the bound 2 u^2 (their Equation (42)), which is the
   bound of Algorithm 9 (Mul21.mul_2_1_correct, proved with gradual underflow: |r - y th|
   <= 2 u^2 |y th| + eta). The proof below does not transcribe theirs: it redoes the
   analysis in the format with gradual underflow (the direct route), with the exact
   identity below in place of their chain of relative errors. No published analysis covers
   gradual underflow; the absolute terms are the project's. No file of the MR22
   development is used.

   The algorithm, with x = x0 + x1, y = y0 + y1 and RN the rounding to nearest:
       th = RN(x0 / y0)                the leading quotient
       (rh, rl) = mul_2_1(y, th)       r = rh + rl approximates y th
       ph = RN(x0 - rh), dl = RN(x1 - rl), d = RN(ph + dl)
                                       d approximates the remainder x - y th
       tl = RN(d / y0)                 the correction
       (z0, z1) = Fast2Sum(th, tl).

   The plan. Write E_r = r - y th and E_ph, E_dl, E_d, E_tl for the rounding errors of the
   four following operations. The rounding of a sum of two numbers of the format has a
   relative error u (it is exact below 2^(emin+prec)); the rounding of a quotient has a
   relative error u or, below 2^(emin+prec-1), an absolute error eta/2. An exact
   computation (lemma div22_decomp) gives
       th + tl - x/y = (x/y - th) (y1/y0) + (E_ph + E_dl + E_d - E_r)/y0 + E_tl:
   the error of th damped by y1/y0 (at most u), the errors made on the remainder divided by
   y0, and the rounding of tl. Then two regimes, on the size of q = x0/y0:

     |q| >= 2^(emin+prec-1)   th has a relative error u, as without underflow. The
                              subtraction x0 - rh is exact (Sterbenz's lemma when |x0| >=
                              8 eta; otherwise the difference is below 2^(emin+prec), where
                              a sum of two numbers of the format is one), so E_ph = 0, as at
                              JMP17's line 3 (lemma div22_A_ph). Every other error is
                              relative, except the eta of mul_2_1, which becomes eta/|y0|
                              once divided by y0, and the eta/2 of the rounding of tl.
                              Collected (lemma div22_A_bound): 13 u^2 |q| + 29 u^3 |q| +
                              eta/2 + (1 + 4u + u^2) eta/|y0|, which is at most 14 u^2 |q|
                              + eta/2 + 2 eta/|y0|; and 14 |q| <= 15 |x/y|.
     |q| < 2^(emin+prec-1)    th is off by at most eta/2, and u |q| <= eta/2, so each
                              relative error is at most a small multiple of u eta or of
                              u eta/|y0|. A cruder count (lemma div22_B_bound) gives at
                              most (1/2 + 13u) eta + (1 + 6u + 6u^2) eta/|y0|, below
                              eta + 2 eta/|y0|.
   The margin between 13 and the statement's 15 pays for the terms in u^3 (13 + 29u <= 14)
   and for the passage from |q| to |x/y| (14 |q| <= 15 |x/y|, as x0 and y0 are within a
   relative u of x and y).

   Fast2Sum is exact in both regimes, for two different reasons. In the first, |tl| <= |th|:
   the remainder d is at most |x0| (lemma div22_A_d), hence |d/y0| <= |x0/y0|, and
   rounding keeps the order (div22_A_tl). In the second, th and tl are both below
   2^(emin+prec), where Fast2Sum is exact whatever the order of its operands
   (div22_fast_two_sum_small: a + b is then at most eta away from RN(a + b), and the two
   later subtractions are exact).

   The constants of the absolute terms. The statement's eta and 2 eta/|y0| leave a margin
   of eta/2 and of about eta/|y0|. The term eta/|y0| is genuine: when the product y th is
   small, mul_2_1 computes it with an absolute error up to eta (its operations underflow),
   and the remainder x - y th, divided by y0, carries that error as eta/|y0|. *)
From Stdlib Require Import Reals ZArith Lia Lra Psatz.
From Flocq Require Import Core Plus_error Relative Sterbenz.
From Kairn.Gen Require Import Model Statements.
From Kairn Require Import Format EFT Normalized Guard Mul22 Mul21.
Open Scope R_scope.

(** * Helpers in the format with gradual underflow *)

Section Div.
Variable emin prec : Z.
Hypothesis Hp : (7 <= prec)%Z.

Local Instance div22_prec_gt_0 : Prec_gt_0 prec.
Proof. unfold Prec_gt_0. lia. Qed.

Notation rn := (round radix2 (FLT_exp emin prec) (Znearest tie_even)).
Notation format := (generic_format radix2 (FLT_exp emin prec)).
Notation uu := (u prec).
Notation et := (eta emin).
Notation NN := (pow2 (emin + prec)).

Let U0 : 0 < uu.
Proof. apply bpow_gt_0. Qed.
Let U128 : uu <= / 128.
Proof. unfold u. change (/ 128) with (pow2 (-7)). apply bpow_le. lia. Qed.
Let E0 : 0 < et.
Proof. apply bpow_gt_0. Qed.
Let NU : uu * NN = et.
Proof. unfold u, eta. rewrite <- bpow_plus. f_equal. ring. Qed.
Let NH : pow2 (emin + prec - 1) = / 2 * NN.
Proof.
replace (emin + prec - 1)%Z with (-1 + (emin + prec))%Z by ring.
now rewrite bpow_plus, pow2_m1.
Qed.
Let N128 : 128 * et <= NN.
Proof.
unfold eta. replace (emin + prec)%Z with (prec + emin)%Z by ring. rewrite bpow_plus.
apply Rmult_le_compat_r. apply bpow_ge_0.
change 128 with (pow2 7). apply bpow_le. lia.
Qed.
Let P1 : pow2 (emin + 1) = 2 * et.
Proof. unfold eta. rewrite bpow_plus, pow2_1. ring. Qed.
Let Frn : forall t, format (rn t).
Proof. intros t. apply generic_format_round; auto with typeclass_instances. Qed.

(* A rounding moves a number of magnitude at least 2^(emin+prec-1) by at most u times it. *)
Lemma div22_err_rel :
  forall w, pow2 (emin + prec - 1) <= Rabs w -> Rabs (rn w - w) <= uu * Rabs w.
Proof.
intros w H.
replace uu with (/ 2 * pow2 (- prec + 1)).
- exact (relative_error_N_FLT radix2 emin prec ltac:(lia) tie_even w H).
- unfold u. rewrite bpow_plus, pow2_1. field.
Qed.

(* Below that threshold, by at most eta/2. *)
Lemma div22_err_small :
  forall w, Rabs w <= pow2 (emin + prec - 1) -> Rabs (rn w - w) <= / 2 * et.
Proof.
intros w H. apply (round_error_le emin prec tie_even w (emin + prec - 1)); trivial.
- replace (emin + prec - 1 - prec)%Z with (-1 + emin)%Z by ring.
  rewrite bpow_plus, pow2_m1. change (pow2 emin) with et. lra.
- change (pow2 emin) with et. lra.
Qed.

(* In general, by at most u times it plus eta/2 (used for the quotient tl). *)
Lemma div22_err_any : forall w, Rabs (rn w - w) <= uu * Rabs w + / 2 * et.
Proof.
intros w. generalize (Rabs_pos w). intros A.
destruct (Rle_or_lt (pow2 (emin + prec - 1)) (Rabs w)) as [H|H].
- generalize (div22_err_rel w H). lra.
- generalize (div22_err_small w (Rlt_le _ _ H)). nra.
Qed.

(* The rounding of a sum of two numbers of the format has a relative error u: below
   2^(emin+prec) the sum is a number of the format. *)
Lemma div22_err_plus :
  forall a b, format a -> format b -> Rabs (rn (a + b) - (a + b)) <= uu * Rabs (a + b).
Proof.
intros a b Fa Fb.
destruct (Rle_or_lt (Rabs (a + b)) (pow2 (prec + emin))) as [H|H].
- rewrite (round_generic radix2 (FLT_exp emin prec) (Znearest tie_even) (a + b))
    by (apply FLT_format_plus_small; auto with typeclass_instances).
  unfold Rminus. rewrite Rplus_opp_r, Rabs_R0.
  apply Rmult_le_pos. lra. apply Rabs_pos.
- apply div22_err_rel. apply Rlt_le, Rle_lt_trans with (2 := H). apply bpow_le. lia.
Qed.

Lemma div22_err_minus :
  forall a b, format a -> format b -> Rabs (rn (a - b) - (a - b)) <= uu * Rabs (a - b).
Proof.
intros a b Fa Fb. replace (a - b) with (a + - b) by ring.
apply div22_err_plus; trivial. now apply generic_format_opp.
Qed.

(* Rounding to nearest even commutes with the absolute value, hence keeps the order of
   magnitudes. *)
Lemma div22_rn_abs : forall t, rn (Rabs t) = Rabs (rn t).
Proof. intros t. exact (round_NE_abs radix2 (FLT_exp emin prec) t). Qed.

Lemma div22_rn_abs_le : forall a b, Rabs a <= Rabs b -> Rabs (rn a) <= Rabs (rn b).
Proof.
intros a b H. rewrite <- 2!div22_rn_abs.
apply round_le; auto with typeclass_instances.
Qed.

(* A number of the format below 2^k, for emin <= k <= emin + prec, is at most 2^k - eta
   (the numbers of the format there are the multiples of eta). *)
Lemma div22_below_pow2 :
  forall w k, (emin <= k <= emin + prec)%Z -> format w ->
  Rabs w < pow2 k -> Rabs w <= pow2 k - et.
Proof.
intros w k Hk Fw Hw.
assert (Fk : format (pow2 k)). { apply generic_format_bpow. unfold FLT_exp. lia. }
generalize (pred_ge_gt radix2 (FLT_exp emin prec) (Rabs w) (pow2 k)
              (generic_format_abs _ _ _ Fw) Fk Hw).
rewrite pred_bpow. unfold FLT_exp. replace (Z.max (k - prec) emin) with emin by lia.
intros H. exact H.
Qed.

(* Fast2Sum is exact, whatever the order of its operands, when both are below
   2^(emin+prec): a + b is then at most eta away from s = RN(a + b), and the two later
   subtractions are exact. *)
Lemma div22_fast_two_sum_small :
  forall a b, format a -> format b -> Rabs a < NN -> Rabs b < NN ->
  normalized_2 emin prec (fst (fast_two_sum emin prec tie_even a b))
                         (snd (fast_two_sum emin prec tie_even a b)) /\
  fst (fast_two_sum emin prec tie_even a b) + snd (fast_two_sum emin prec tie_even a b)
  = a + b.
Proof.
intros a b Fa Fb Ha Hb.
unfold fast_two_sum. cbv zeta. cbn [fst snd].
assert (Es : Rabs (rn (a + b) - (a + b)) <= et).
{ apply (round_error_le emin prec tie_even (a + b) (emin + prec + 1)).
  - replace (emin + prec + 1)%Z with (1 + (emin + prec))%Z by ring.
    rewrite bpow_plus, pow2_1.
    apply Rle_trans with (1 := Rabs_triang a b). lra.
  - replace (emin + prec + 1 - prec)%Z with (1 + emin)%Z by ring.
    rewrite bpow_plus, pow2_1. change (pow2 emin) with et. lra.
  - change (pow2 emin) with et. lra. }
assert (Hb' : Rabs b <= NN - et) by (apply div22_below_pow2; trivial; lia).
assert (Fz : format (rn (a + b) - a)).
{ replace (rn (a + b) - a) with (rn (a + b) + - a) by ring.
  apply FLT_format_plus_small; auto with typeclass_instances.
  - now apply generic_format_opp.
  - replace (rn (a + b) + - a) with (b + (rn (a + b) - (a + b))) by ring.
    replace (prec + emin)%Z with (emin + prec)%Z by ring.
    apply Rle_trans with (1 := Rabs_triang _ _). lra. }
rewrite (round_generic radix2 (FLT_exp emin prec) (Znearest tie_even) _ Fz).
assert (Fe : format (b - (rn (a + b) - a))).
{ replace (b - (rn (a + b) - a)) with (b + - (rn (a + b) - a)) by ring.
  apply FLT_format_plus_small; auto with typeclass_instances.
  - now apply generic_format_opp.
  - replace (b + - (rn (a + b) - a)) with (- (rn (a + b) - (a + b))) by ring.
    rewrite Rabs_Ropp. apply Rle_trans with (1 := Es).
    replace (prec + emin)%Z with (emin + prec)%Z by ring. lra. }
rewrite (round_generic radix2 (FLT_exp emin prec) (Znearest tie_even) _ Fe).
split.
- split; [apply Frn | split; [exact Fe |]].
  unfold RN. f_equal. ring.
- ring.
Qed.

Lemma div22_abs_sub : forall a b A B, Rabs a <= A -> Rabs b <= B -> Rabs (a - b) <= A + B.
Proof.
intros a b A B Ha Hb. unfold Rminus. apply Rabs_plus_le; trivial. now rewrite Rabs_Ropp.
Qed.

Lemma div22_abs_sum4 :
  forall a b c e, Rabs (a + b + c - e) <= Rabs a + Rabs b + Rabs c + Rabs e.
Proof.
intros a b c e. apply div22_abs_sub; [|apply Rle_refl].
apply Rabs_plus_le; [|apply Rle_refl]. apply Rabs_plus_le; apply Rle_refl.
Qed.

(** * The kernel's values, for x0 nonzero *)

Section Core.
Variables x0 x1 y0 y1 rh rl : R.
Hypothesis Nx : normalized_2 emin prec x0 x1.
Hypothesis Ny : normalized_2 emin prec y0 y1.
Hypothesis Hy : y0 + y1 <> 0.
Hypothesis Nr : normalized_2 emin prec rh rl.
Hypothesis Er : Rabs (rh + rl - (y0 + y1) * rn (x0 / y0))
                <= 2 * uu ^ 2 * Rabs ((y0 + y1) * rn (x0 / y0)) + 1 * et.
Hypothesis Zx : x0 <> 0.

Let th := rn (x0 / y0).
Let ph := rn (x0 - rh).
Let dl := rn (x1 - rl).
Let d := rn (ph + dl).
Let tl := rn (d / y0).
Let q := x0 / y0.
Let v := (x0 + x1) / (y0 + y1).
Let a := Rabs y0.
Let X := Rabs x0.
Let b := a * et.

Let Fx0 : format x0. Proof. destruct Nx as [H _]. exact H. Qed.
Let Fx1 : format x1. Proof. destruct Nx as [_ [H _]]. exact H. Qed.
Let Frh : format rh. Proof. destruct Nr as [H _]. exact H. Qed.
Let Frl : format rl. Proof. destruct Nr as [_ [H _]]. exact H. Qed.

Let Hy0 : y0 <> 0.
Proof. intros Z. apply Hy. rewrite (normalized_2_zero emin prec y0 y1 Ny Z), Z. ring. Qed.
Let Apos : 0 < a.
Proof. unfold a. now apply Rabs_pos_lt. Qed.
Let X0 : 0 <= X.
Proof. apply Rabs_pos. Qed.
Let Xeta : et <= X.
Proof.
unfold X. destruct (Rle_or_lt et (Rabs x0)) as [H|H]; trivial.
exfalso. apply Zx. exact (format_lt_eta emin prec x0 Fx0 H).
Qed.
Let Tx1 : Rabs x1 <= uu * X.
Proof. exact (normalized_2_tail_rel emin prec x0 x1 Nx). Qed.
Let Ty1 : Rabs y1 <= uu * a.
Proof. exact (normalized_2_tail_rel emin prec y0 y1 Ny). Qed.
Let Trl : Rabs rl <= uu * Rabs (rh + rl).
Proof. exact (normalized_2_tail_rel_value emin prec rh rl Nr). Qed.
Let Xq : X = a * Rabs q.
Proof. unfold X, a, q. rewrite <- Rabs_mult. f_equal. field. exact Hy0. Qed.
Let Ad : forall t, a * Rabs (t / y0) = Rabs t.
Proof.
intros t. unfold a, Rdiv. rewrite Rabs_mult, Rabs_inv. field.
apply Rabs_no_R0. exact Hy0.
Qed.

(* Monomials in u: each power of u is at most 1/128 of the one below. *)
Let Pm : forall m, 0 <= m -> 0 <= uu * m.
Proof. intros m Hm. apply Rmult_le_pos; lra. Qed.
Let Dm : forall m, 0 <= m -> uu * m <= / 128 * m.
Proof. intros m Hm. apply Rmult_le_compat_r; lra. Qed.
Let MX1 : 0 <= uu * X. Proof. now apply Pm. Qed.
Let MX2 : 0 <= uu ^ 2 * X. Proof. replace (uu ^ 2 * X) with (uu * (uu * X)) by ring. now apply Pm. Qed.
Let MX3 : 0 <= uu ^ 3 * X. Proof. replace (uu ^ 3 * X) with (uu * (uu ^ 2 * X)) by ring. now apply Pm. Qed.
Let MX4 : 0 <= uu ^ 4 * X. Proof. replace (uu ^ 4 * X) with (uu * (uu ^ 3 * X)) by ring. now apply Pm. Qed.
Let DX1 : uu * X <= / 128 * X. Proof. now apply Dm. Qed.
Let DX2 : uu ^ 2 * X <= / 128 * (uu * X).
Proof. replace (uu ^ 2 * X) with (uu * (uu * X)) by ring. now apply Dm. Qed.
Let DX3 : uu ^ 3 * X <= / 128 * (uu ^ 2 * X).
Proof. replace (uu ^ 3 * X) with (uu * (uu ^ 2 * X)) by ring. now apply Dm. Qed.
Let DX4 : uu ^ 4 * X <= / 128 * (uu ^ 3 * X).
Proof. replace (uu ^ 4 * X) with (uu * (uu ^ 3 * X)) by ring. now apply Dm. Qed.
Let B0 : 0 < b. Proof. unfold b. apply Rmult_lt_0_compat; lra. Qed.
Let MB1 : 0 <= uu * b. Proof. apply Pm; lra. Qed.
Let MB2 : 0 <= uu ^ 2 * b. Proof. replace (uu ^ 2 * b) with (uu * (uu * b)) by ring. now apply Pm. Qed.
Let MB3 : 0 <= uu ^ 3 * b. Proof. replace (uu ^ 3 * b) with (uu * (uu ^ 2 * b)) by ring. now apply Pm. Qed.
Let DB1 : uu * b <= / 128 * b. Proof. apply Dm; lra. Qed.
Let DB2 : uu ^ 2 * b <= / 128 * (uu * b).
Proof. replace (uu ^ 2 * b) with (uu * (uu * b)) by ring. now apply Dm. Qed.
Let DB3 : uu ^ 3 * b <= / 128 * (uu ^ 2 * b).
Proof. replace (uu ^ 3 * b) with (uu * (uu ^ 2 * b)) by ring. now apply Dm. Qed.
Let ME1 : 0 <= uu * et. Proof. apply Pm; lra. Qed.
Let ME2 : 0 <= uu ^ 2 * et. Proof. replace (uu ^ 2 * et) with (uu * (uu * et)) by ring. now apply Pm. Qed.
Let ME3 : 0 <= uu ^ 3 * et. Proof. replace (uu ^ 3 * et) with (uu * (uu ^ 2 * et)) by ring. now apply Pm. Qed.
Let DE1 : uu * et <= / 128 * et. Proof. apply Dm; lra. Qed.
Let DE2 : uu ^ 2 * et <= / 128 * (uu * et).
Proof. replace (uu ^ 2 * et) with (uu * (uu * et)) by ring. now apply Dm. Qed.
Let DE3 : uu ^ 3 * et <= / 128 * (uu ^ 2 * et).
Proof. replace (uu ^ 3 * et) with (uu * (uu ^ 2 * et)) by ring. now apply Dm. Qed.
Let AE : 0 <= a * et. Proof. apply Rmult_le_pos; lra. Qed.

(* The rounding errors. *)
Let Err := rh + rl - (y0 + y1) * th.
Let Eph := ph - (x0 - rh).
Let Edl := dl - (x1 - rl).
Let Ed := d - (ph + dl).
Let Etl := tl - d / y0.

Let Ber : Rabs Err <= 2 * uu ^ 2 * Rabs ((y0 + y1) * th) + 1 * et.
Proof. exact Er. Qed.
Let Bph : Rabs Eph <= uu * Rabs (x0 - rh).
Proof. exact (div22_err_minus x0 rh Fx0 Frh). Qed.
Let Bdl : Rabs Edl <= uu * Rabs (x1 - rl).
Proof. exact (div22_err_minus x1 rl Fx1 Frl). Qed.
Let Bd : Rabs Ed <= uu * Rabs (ph + dl).
Proof. exact (div22_err_plus ph dl (Frn _) (Frn _)). Qed.
Let Btl : a * Rabs Etl <= uu * Rabs d + / 2 * b.
Proof.
apply Rle_trans with (a * (uu * Rabs (d / y0) + / 2 * et)).
- apply Rmult_le_compat_l. lra. exact (div22_err_any (d / y0)).
- rewrite Rmult_plus_distr_l.
  replace (a * (uu * Rabs (d / y0))) with (uu * (a * Rabs (d / y0))) by ring.
  rewrite Ad. unfold b. lra.
Qed.

(* The error of the result, exactly. *)
Lemma div22_decomp :
  th + tl - v = (v - th) * (y1 / y0) + (Eph + Edl + Ed - Err) / y0 + Etl.
Proof.
unfold Eph, Edl, Ed, Etl, Err, v. field. repeat split; assumption.
Qed.

Lemma div22_total :
  a * Rabs (th + tl - v)
  <= uu * (a * Rabs (v - th)) + (Rabs Eph + Rabs Edl + Rabs Ed + Rabs Err) + a * Rabs Etl.
Proof.
rewrite div22_decomp.
assert (H1 : a * Rabs ((v - th) * (y1 / y0)) <= uu * (a * Rabs (v - th))).
{ replace (a * Rabs ((v - th) * (y1 / y0))) with (Rabs (v - th) * (a * Rabs (y1 / y0)))
    by (rewrite Rabs_mult; ring).
  rewrite Ad.
  replace (uu * (a * Rabs (v - th))) with (Rabs (v - th) * (uu * a)) by ring.
  apply Rmult_le_compat_l; [apply Rabs_pos | exact Ty1]. }
assert (H2 : a * Rabs ((Eph + Edl + Ed - Err) / y0) <= Rabs Eph + Rabs Edl + Rabs Ed + Rabs Err).
{ rewrite Ad. apply div22_abs_sum4. }
apply Rle_trans with
  (a * (Rabs ((v - th) * (y1 / y0)) + Rabs ((Eph + Edl + Ed - Err) / y0) + Rabs Etl)).
- apply Rmult_le_compat_l. lra.
  apply Rle_trans with (1 := Rabs_triang _ _). apply Rplus_le_compat_r. apply Rabs_triang.
- rewrite 2!Rmult_plus_distr_l. lra.
Qed.

(* The leading quotient and the value. *)
Let VQ : (1 - uu) * (a * Rabs (v - q)) <= 2 * uu * X.
Proof.
assert (E : Rabs (v - q) * (Rabs (y0 + y1) * a) = Rabs (x1 * y0 - x0 * y1)).
{ unfold a. rewrite <- 2!Rabs_mult. f_equal. unfold v, q. field. repeat split; assumption. }
assert (Num : Rabs (x1 * y0 - x0 * y1) <= 2 * uu * X * a).
{ apply Rle_trans with (Rabs (x1 * y0) + Rabs (x0 * y1)).
  { apply div22_abs_sub; apply Rle_refl. }
  rewrite 2!Rabs_mult. fold a X.
  assert (Ha1 : Rabs x1 * a <= (uu * X) * a) by (apply Rmult_le_compat_r; [lra | exact Tx1]).
  assert (Ha2 : X * Rabs y1 <= X * (uu * a)) by (apply Rmult_le_compat_l; [exact X0 | exact Ty1]).
  lra. }
assert (Ya : (1 - uu) * a <= Rabs (y0 + y1)).
{ generalize (Rabs_triang_inv y0 (- y1)). rewrite Rabs_Ropp.
  replace (y0 - - y1) with (y0 + y1) by ring. fold a. lra. }
apply Rmult_le_reg_r with a. exact Apos.
apply Rle_trans with (Rabs (v - q) * (Rabs (y0 + y1) * a)).
- replace ((1 - uu) * (a * Rabs (v - q)) * a) with (((1 - uu) * a) * (Rabs (v - q) * a)) by ring.
  replace (Rabs (v - q) * (Rabs (y0 + y1) * a)) with (Rabs (y0 + y1) * (Rabs (v - q) * a)) by ring.
  apply Rmult_le_compat_r. apply Rmult_le_pos; [apply Rabs_pos | lra]. exact Ya.
- rewrite E. lra.
Qed.

Let XV : (1 - uu) * X <= (1 + uu) * a * Rabs v.
Proof.
assert (Hx : (1 - uu) * X <= Rabs (x0 + x1)).
{ generalize (Rabs_triang_inv x0 (- x1)). rewrite Rabs_Ropp.
  replace (x0 - - x1) with (x0 + x1) by ring. fold X. lra. }
assert (Hyy : Rabs (y0 + y1) <= (1 + uu) * a).
{ apply Rle_trans with (1 := Rabs_triang y0 y1). fold a. lra. }
assert (Ev : Rabs (x0 + x1) = Rabs v * Rabs (y0 + y1)).
{ unfold v. rewrite <- Rabs_mult. f_equal. field. exact Hy. }
rewrite Ev in Hx.
assert (Rabs v * Rabs (y0 + y1) <= Rabs v * ((1 + uu) * a))
  by (apply Rmult_le_compat_l; [apply Rabs_pos | exact Hyy]).
lra.
Qed.

Let Y1 : Rabs (y1 * th) <= uu * Rabs (y0 * th).
Proof.
rewrite 2!Rabs_mult. fold a.
replace (uu * (a * Rabs th)) with ((uu * a) * Rabs th) by ring.
apply Rmult_le_compat_r; [apply Rabs_pos | exact Ty1].
Qed.

(** ** First regime: th has a relative error u *)

Section RegimeA.
Hypothesis HA : pow2 (emin + prec - 1) <= Rabs q.

Let A0 : Rabs (th - q) <= uu * Rabs q.
Proof. exact (div22_err_rel q HA). Qed.

Let A1 : Rabs (y0 * th - x0) <= uu * X.
Proof.
replace (y0 * th - x0) with (y0 * (th - q)) by (unfold q; field; exact Hy0).
rewrite Rabs_mult. fold a. rewrite Xq.
replace (uu * (a * Rabs q)) with (a * (uu * Rabs q)) by ring.
apply Rmult_le_compat_l; [lra | exact A0].
Qed.

Let A2 : Rabs (y0 * th) <= (1 + uu) * X.
Proof.
replace (y0 * th) with (x0 + (y0 * th - x0)) by ring.
apply Rle_trans with (1 := Rabs_triang _ _). fold X. lra.
Qed.

Let A4 : Rabs ((y0 + y1) * th) <= X + 3 * (uu * X).
Proof.
rewrite Rmult_plus_distr_r. apply Rle_trans with (1 := Rabs_triang _ _).
assert (H : uu * Rabs (y0 * th) <= uu * ((1 + uu) * X)) by (apply Rmult_le_compat_l; lra).
lra.
Qed.

Let A5 : Rabs Err <= 2 * (uu ^ 2 * X) + 6 * (uu ^ 3 * X) + et.
Proof.
apply Rle_trans with (1 := Ber).
assert (H : 2 * uu ^ 2 * Rabs ((y0 + y1) * th) <= 2 * uu ^ 2 * (X + 3 * (uu * X))).
{ apply Rmult_le_compat_l. apply Rmult_le_pos; [lra | apply pow_le; lra]. exact A4. }
lra.
Qed.

Let A6 : Rabs (rh + rl) <= X + 3 * (uu * X) + 2 * (uu ^ 2 * X) + 6 * (uu ^ 3 * X) + et.
Proof.
replace (rh + rl) with ((y0 + y1) * th + Err) by (unfold Err; ring).
apply Rle_trans with (1 := Rabs_triang _ _). lra.
Qed.

Let A7 : Rabs rl <= uu * X + 3 * (uu ^ 2 * X) + 3 * (uu ^ 3 * X) + uu * et.
Proof.
apply Rle_trans with (1 := Trl).
assert (H : uu * Rabs (rh + rl)
            <= uu * (X + 3 * (uu * X) + 2 * (uu ^ 2 * X) + 6 * (uu ^ 3 * X) + et))
  by (apply Rmult_le_compat_l; lra).
lra.
Qed.

Let A8 : Rabs (x0 - (y0 + y1) * th) <= 2 * (uu * X) + uu ^ 2 * X.
Proof.
replace (x0 - (y0 + y1) * th) with ((x0 - y0 * th) - y1 * th) by ring.
assert (H1 : Rabs (x0 - y0 * th) <= uu * X) by (rewrite Rabs_minus_sym; exact A1).
assert (H2 : uu * Rabs (y0 * th) <= uu * ((1 + uu) * X)) by (apply Rmult_le_compat_l; lra).
apply Rle_trans with (uu * X + (uu * X + uu ^ 2 * X)).
- apply div22_abs_sub. exact H1. lra.
- lra.
Qed.

Let A9 : Rabs (x0 - rh) <= / 32 * X + 2 * et.
Proof.
replace (x0 - rh) with ((x0 - (y0 + y1) * th) - Err + rl) by (unfold Err; ring).
apply Rle_trans with ((2 * (uu * X) + uu ^ 2 * X)
                      + (2 * (uu ^ 2 * X) + 6 * (uu ^ 3 * X) + et)
                      + (uu * X + 3 * (uu ^ 2 * X) + 3 * (uu ^ 3 * X) + uu * et)).
- apply Rabs_plus_le; [apply div22_abs_sub|]; assumption.
- lra.
Qed.

(* The remainder x0 - rh is exact (line 3 of JMP17's Algorithm 17). *)
Lemma div22_A_ph : ph = x0 - rh.
Proof.
unfold ph. apply round_generic; auto with typeclass_instances.
replace (x0 - rh) with (x0 + - rh) by ring.
destruct (Rle_or_lt (8 * et) X) as [H|H].
- apply generic_format_plus_weak; auto with typeclass_instances.
  + now apply generic_format_opp.
  + rewrite Rabs_Ropp. replace (x0 + - rh) with (x0 - rh) by ring.
    assert (T : X <= Rabs rh + Rabs (x0 - rh)).
    { unfold X. replace x0 with (rh + (x0 - rh)) at 1 by ring. apply Rabs_triang. }
    apply Rmin_glb; fold X; lra.
- apply FLT_format_plus_small; auto with typeclass_instances.
  + now apply generic_format_opp.
  + replace (x0 + - rh) with (x0 - rh) by ring.
    replace (prec + emin)%Z with (emin + prec)%Z by ring. lra.
Qed.

Let A11 : Rabs Edl <= 2 * (uu ^ 2 * X) + 4 * (uu ^ 3 * X) + uu ^ 2 * et.
Proof.
apply Rle_trans with (1 := Bdl).
assert (H : Rabs (x1 - rl) <= 2 * (uu * X) + 3 * (uu ^ 2 * X) + 3 * (uu ^ 3 * X) + uu * et).
{ apply Rle_trans with (uu * X + (uu * X + 3 * (uu ^ 2 * X) + 3 * (uu ^ 3 * X) + uu * et)).
  now apply div22_abs_sub. lra. }
assert (H' : uu * Rabs (x1 - rl)
             <= uu * (2 * (uu * X) + 3 * (uu ^ 2 * X) + 3 * (uu ^ 3 * X) + uu * et))
  by (apply Rmult_le_compat_l; lra).
lra.
Qed.

Let A12 : Rabs (ph + dl) <= 3 * (uu * X) + 5 * (uu ^ 2 * X) + 10 * (uu ^ 3 * X) + et + uu ^ 2 * et.
Proof.
replace (ph + dl) with ((x0 + x1 - (y0 + y1) * th) - Err + Edl)
  by (unfold Err, Edl; rewrite div22_A_ph; ring).
assert (H : Rabs (x0 + x1 - (y0 + y1) * th) <= 3 * (uu * X) + uu ^ 2 * X).
{ replace (x0 + x1 - (y0 + y1) * th) with ((x0 - (y0 + y1) * th) + x1) by ring.
  apply Rle_trans with (2 * (uu * X) + uu ^ 2 * X + uu * X).
  now apply Rabs_plus_le. lra. }
apply Rle_trans with ((3 * (uu * X) + uu ^ 2 * X)
                      + (2 * (uu ^ 2 * X) + 6 * (uu ^ 3 * X) + et)
                      + (2 * (uu ^ 2 * X) + 4 * (uu ^ 3 * X) + uu ^ 2 * et)).
- apply Rabs_plus_le; [apply div22_abs_sub|]; assumption.
- lra.
Qed.

Let A13 : Rabs Ed <= 3 * (uu ^ 2 * X) + 6 * (uu ^ 3 * X) + 2 * (uu * et).
Proof.
apply Rle_trans with (1 := Bd).
assert (H : uu * Rabs (ph + dl)
            <= uu * (3 * (uu * X) + 5 * (uu ^ 2 * X) + 10 * (uu ^ 3 * X) + et + uu ^ 2 * et))
  by (apply Rmult_le_compat_l; lra).
lra.
Qed.

Let A14 : uu * Rabs d <= 3 * (uu ^ 2 * X) + 9 * (uu ^ 3 * X) + 2 * (uu * et).
Proof.
assert (H : Rabs d <= Rabs (ph + dl) + Rabs Ed).
{ replace d with ((ph + dl) + Ed) by (unfold Ed; ring). apply Rabs_triang. }
assert (H' : uu * Rabs d
             <= uu * ((3 * (uu * X) + 5 * (uu ^ 2 * X) + 10 * (uu ^ 3 * X) + et + uu ^ 2 * et)
                     + (3 * (uu ^ 2 * X) + 6 * (uu ^ 3 * X) + 2 * (uu * et))))
  by (apply Rmult_le_compat_l; lra).
lra.
Qed.

Let A15 : uu * (a * Rabs (v - th)) <= 3 * (uu ^ 2 * X) + 4 * (uu ^ 3 * X).
Proof.
assert (W0 : 0 <= a * Rabs (v - q)) by (apply Rmult_le_pos; [lra | apply Rabs_pos]).
assert (W1 : a * Rabs (v - q) <= 4 * (uu * X)).
{ assert (uu * (a * Rabs (v - q)) <= / 128 * (a * Rabs (v - q))) by (apply Dm; exact W0).
  lra. }
assert (W2 : a * Rabs (v - q) <= 2 * (uu * X) + 4 * (uu ^ 2 * X)).
{ assert (uu * (a * Rabs (v - q)) <= uu * (4 * (uu * X))) by (apply Rmult_le_compat_l; lra).
  lra. }
assert (T1 : a * Rabs (v - th) <= a * Rabs (v - q) + uu * X).
{ replace (v - th) with ((v - q) + - (th - q)) by ring.
  apply Rle_trans with (a * (Rabs (v - q) + Rabs (- (th - q)))).
  - apply Rmult_le_compat_l. lra. apply Rabs_triang.
  - rewrite Rabs_Ropp, Rmult_plus_distr_l, Xq.
    assert (a * Rabs (th - q) <= a * (uu * Rabs q)) by (apply Rmult_le_compat_l; lra).
    lra. }
assert (H : uu * (a * Rabs (v - th)) <= uu * (2 * (uu * X) + 4 * (uu ^ 2 * X) + uu * X))
  by (apply Rmult_le_compat_l; lra).
lra.
Qed.

Lemma div22_A_bound : a * Rabs (th + tl - v) <= 14 * (uu ^ 2 * X) + 2 * et + / 2 * b.
Proof.
apply Rle_trans with (1 := div22_total).
assert (Hph : Rabs Eph = 0).
{ unfold Eph. rewrite div22_A_ph. unfold Rminus. rewrite Rplus_opp_r. apply Rabs_R0. }
lra.
Qed.

(* The remainder d is at most |x0|, so the correction tl is at most th. *)
Lemma div22_A_d : Rabs d <= X.
Proof.
assert (H : Rabs (ph + dl) <= / 32 * X + / 64 * et + et) by lra.
destruct (Rle_or_lt (2 * et) X) as [H2|H2].
- unfold d. apply (round_abs_le emin prec tie_even).
  + apply generic_format_abs. exact Fx0.
  + lra.
- assert (Hx : X <= et).
  { generalize (div22_below_pow2 x0 (emin + 1) ltac:(lia) Fx0). rewrite P1. fold X. lra. }
  assert (Fs : format (ph + dl)).
  { apply FLT_format_plus_small; [auto with typeclass_instances | apply Frn | apply Frn |].
    replace (prec + emin)%Z with (emin + prec)%Z by ring. lra. }
  assert (Ed0 : d = ph + dl).
  { unfold d. apply round_generic; auto with typeclass_instances. }
  assert (Hd : Rabs d <= et).
  { generalize (div22_below_pow2 d (emin + 1) ltac:(lia) (Frn _)). rewrite P1.
    rewrite Ed0. lra. }
  lra.
Qed.

Lemma div22_A_tl : Rabs tl <= Rabs th.
Proof.
unfold tl, th. apply div22_rn_abs_le.
apply Rmult_le_reg_l with a. exact Apos.
rewrite 2!Ad. exact div22_A_d.
Qed.

End RegimeA.

(** ** Second regime: th is below the normal range *)

Section RegimeB.
Hypothesis HB : Rabs q < pow2 (emin + prec - 1).

Let Bth : Rabs (th - q) <= / 2 * et.
Proof. exact (div22_err_small q (Rlt_le _ _ HB)). Qed.

Let Bq : uu * Rabs q <= / 2 * et.
Proof.
rewrite NH in HB. rewrite <- NU.
replace (/ 2 * (uu * NN)) with (uu * (/ 2 * NN)) by ring.
apply Rmult_le_compat_l; lra.
Qed.

Let BX : uu * X <= / 2 * b.
Proof.
rewrite Xq. unfold b.
replace (uu * (a * Rabs q)) with (a * (uu * Rabs q)) by ring.
replace (/ 2 * (a * et)) with (a * (/ 2 * et)) by ring.
apply Rmult_le_compat_l; lra.
Qed.

Let B2 : Rabs (y0 * th - x0) <= / 2 * b.
Proof.
replace (y0 * th - x0) with (y0 * (th - q)) by (unfold q; field; exact Hy0).
rewrite Rabs_mult. fold a. unfold b.
replace (/ 2 * (a * et)) with (a * (/ 2 * et)) by ring.
apply Rmult_le_compat_l; lra.
Qed.

Let B3 : Rabs (y0 * th) <= X + / 2 * b.
Proof.
replace (y0 * th) with (x0 + (y0 * th - x0)) by ring.
apply Rle_trans with (1 := Rabs_triang _ _). fold X. lra.
Qed.

Let B4 : Rabs (y1 * th) <= / 2 * b + uu * b.
Proof.
assert (H : uu * Rabs (y0 * th) <= uu * (X + / 2 * b)) by (apply Rmult_le_compat_l; lra).
lra.
Qed.

Let B5 : Rabs ((y0 + y1) * th) <= X + b + uu * b.
Proof.
rewrite Rmult_plus_distr_r. apply Rle_trans with (1 := Rabs_triang _ _). lra.
Qed.

Let B6 : Rabs Err <= 2 * (uu * b) + et.
Proof.
apply Rle_trans with (1 := Ber).
assert (H : 2 * uu ^ 2 * Rabs ((y0 + y1) * th) <= 2 * uu ^ 2 * (X + b + uu * b)).
{ apply Rmult_le_compat_l. apply Rmult_le_pos; [lra | apply pow_le; lra]. exact B5. }
assert (H2 : 2 * uu ^ 2 * X <= uu * b).
{ assert (uu * (uu * X) <= uu * (/ 2 * b)) by (apply Rmult_le_compat_l; lra). lra. }
lra.
Qed.

Let B7 : Rabs rl <= / 2 * b + 2 * (uu * b) + uu * et.
Proof.
apply Rle_trans with (1 := Trl).
assert (H0 : Rabs (rh + rl) <= X + b + uu * b + (2 * (uu * b) + et)).
{ replace (rh + rl) with ((y0 + y1) * th + Err) by (unfold Err; ring).
  apply Rle_trans with (1 := Rabs_triang _ _). lra. }
assert (H : uu * Rabs (rh + rl) <= uu * (X + b + uu * b + (2 * (uu * b) + et)))
  by (apply Rmult_le_compat_l; lra).
lra.
Qed.

Let B8 : Rabs (x0 - (y0 + y1) * th) <= b + uu * b.
Proof.
replace (x0 - (y0 + y1) * th) with ((x0 - y0 * th) - y1 * th) by ring.
apply Rle_trans with (/ 2 * b + (/ 2 * b + uu * b)).
- apply div22_abs_sub. rewrite Rabs_minus_sym. exact B2. exact B4.
- lra.
Qed.

Let B9 : Rabs (x0 - rh) <= 3 / 2 * b + 5 * (uu * b) + 2 * et.
Proof.
replace (x0 - rh) with ((x0 - (y0 + y1) * th) - Err + rl) by (unfold Err; ring).
apply Rle_trans with ((b + uu * b) + (2 * (uu * b) + et) + (/ 2 * b + 2 * (uu * b) + uu * et)).
- apply Rabs_plus_le; [apply div22_abs_sub|]; assumption.
- lra.
Qed.

Let B10 : Rabs Eph <= 2 * (uu * b) + 2 * (uu * et).
Proof.
apply Rle_trans with (1 := Bph).
assert (H : uu * Rabs (x0 - rh) <= uu * (3 / 2 * b + 5 * (uu * b) + 2 * et))
  by (apply Rmult_le_compat_l; lra).
lra.
Qed.

Let B11 : Rabs (x1 - rl) <= b + 2 * (uu * b) + uu * et.
Proof.
apply Rle_trans with (uu * X + (/ 2 * b + 2 * (uu * b) + uu * et)).
- now apply div22_abs_sub.
- lra.
Qed.

Let B12 : Rabs Edl <= 2 * (uu * b) + uu * et.
Proof.
apply Rle_trans with (1 := Bdl).
assert (H : uu * Rabs (x1 - rl) <= uu * (b + 2 * (uu * b) + uu * et))
  by (apply Rmult_le_compat_l; lra).
lra.
Qed.

Let B14 : Rabs (ph + dl) <= 3 / 2 * b + 7 * (uu * b) + et + 4 * (uu * et).
Proof.
replace (ph + dl) with ((x0 + x1 - (y0 + y1) * th) - Err + Eph + Edl)
  by (unfold Err, Eph, Edl; ring).
assert (H : Rabs (x0 + x1 - (y0 + y1) * th) <= 3 / 2 * b + uu * b).
{ replace (x0 + x1 - (y0 + y1) * th) with ((x0 - (y0 + y1) * th) + x1) by ring.
  apply Rle_trans with (b + uu * b + uu * X).
  now apply Rabs_plus_le. lra. }
apply Rle_trans with ((3 / 2 * b + uu * b) + (2 * (uu * b) + et)
                      + (2 * (uu * b) + 2 * (uu * et)) + (2 * (uu * b) + uu * et)).
- apply Rabs_plus_le; [apply Rabs_plus_le; [apply div22_abs_sub|]|]; assumption.
- lra.
Qed.

Let B15 : Rabs Ed <= 2 * (uu * b) + 2 * (uu * et).
Proof.
apply Rle_trans with (1 := Bd).
assert (H : uu * Rabs (ph + dl) <= uu * (3 / 2 * b + 7 * (uu * b) + et + 4 * (uu * et)))
  by (apply Rmult_le_compat_l; lra).
lra.
Qed.

Let B16 : Rabs d <= 3 / 2 * b + 9 * (uu * b) + et + 6 * (uu * et).
Proof.
replace d with ((ph + dl) + Ed) by (unfold Ed; ring).
apply Rle_trans with (1 := Rabs_triang _ _). lra.
Qed.

Let B18 : uu * (a * Rabs (v - th)) <= 3 * (uu * b).
Proof.
assert (W0 : 0 <= a * Rabs (v - q)) by (apply Rmult_le_pos; [lra | apply Rabs_pos]).
assert (W1 : a * Rabs (v - q) <= 2 * b).
{ assert (uu * (a * Rabs (v - q)) <= / 128 * (a * Rabs (v - q))) by (apply Dm; exact W0).
  lra. }
assert (T1 : a * Rabs (v - th) <= a * Rabs (v - q) + / 2 * b).
{ replace (v - th) with ((v - q) + - (th - q)) by ring.
  apply Rle_trans with (a * (Rabs (v - q) + Rabs (- (th - q)))).
  - apply Rmult_le_compat_l. lra. apply Rabs_triang.
  - rewrite Rabs_Ropp, Rmult_plus_distr_l. unfold b.
    assert (a * Rabs (th - q) <= a * (/ 2 * et)) by (apply Rmult_le_compat_l; lra).
    lra. }
assert (H : uu * (a * Rabs (v - th)) <= uu * (5 / 2 * b)) by (apply Rmult_le_compat_l; lra).
lra.
Qed.

Lemma div22_B_bound : a * Rabs (th + tl - v) <= b + 2 * et.
Proof.
apply Rle_trans with (1 := div22_total).
assert (H : uu * Rabs d <= uu * (3 / 2 * b + 9 * (uu * b) + et + 6 * (uu * et)))
  by (apply Rmult_le_compat_l; lra).
lra.
Qed.

Lemma div22_B_th : Rabs th < NN.
Proof.
apply Rle_lt_trans with (pow2 (emin + prec - 1)).
- exact (RN_abs_le_bpow emin prec q _ (Rlt_le _ _ HB)).
- rewrite NH. generalize (bpow_gt_0 radix2 (emin + prec)). lra.
Qed.

Lemma div22_B_tl : Rabs tl < NN.
Proof.
assert (Hq : et < a * (/ 2 * NN)).
{ apply Rle_lt_trans with X. exact Xeta. rewrite Xq. rewrite NH in HB.
  apply Rmult_lt_compat_l; assumption. }
assert (Hb : 128 * b <= a * NN).
{ unfold b. replace (128 * (a * et)) with (a * (128 * et)) by ring.
  apply Rmult_le_compat_l; lra. }
assert (Ht : a * Rabs tl <= (1 + uu) * Rabs d + / 2 * b).
{ replace tl with (d / y0 + Etl) by (unfold Etl; ring).
  apply Rle_trans with (a * (Rabs (d / y0) + Rabs Etl)).
  - apply Rmult_le_compat_l. lra. apply Rabs_triang.
  - rewrite Rmult_plus_distr_l, Ad. lra. }
assert (H : uu * Rabs d <= / 128 * Rabs d) by (apply Dm; apply Rabs_pos).
apply Rmult_lt_reg_l with a. exact Apos.
lra.
Qed.

End RegimeB.

(* Both regimes together. *)
Lemma div22_core :
  normalized_2 emin prec (fst (fast_two_sum emin prec tie_even th tl))
                         (snd (fast_two_sum emin prec tie_even th tl)) /\
  Rabs (fst (fast_two_sum emin prec tie_even th tl)
        + snd (fast_two_sum emin prec tie_even th tl) - v)
  <= (15 + 56 * uu) * uu ^ 2 * Rabs v + 1 * et + 2 * et / Rabs y0.
Proof.
assert (Fth : fmt emin prec th) by apply Frn.
assert (Ftl : fmt emin prec tl) by apply Frn.
assert (V0 : 0 <= Rabs v) by apply Rabs_pos.
assert (Goal : forall B, a * Rabs (th + tl - v) <= B ->
          B <= (15 + 56 * uu) * uu ^ 2 * (a * Rabs v) + a * et + 2 * et ->
          Rabs (th + tl - v) <= (15 + 56 * uu) * uu ^ 2 * Rabs v + 1 * et + 2 * et / Rabs y0).
{ intros B H1 H2. apply Rmult_le_reg_l with a. exact Apos.
  replace (a * ((15 + 56 * uu) * uu ^ 2 * Rabs v + 1 * et + 2 * et / Rabs y0))
    with ((15 + 56 * uu) * uu ^ 2 * (a * Rabs v) + a * et + 2 * et)
    by (unfold a; field; apply Rabs_no_R0; exact Hy0).
  lra. }
destruct (Rle_or_lt (pow2 (emin + prec - 1)) (Rabs q)) as [HA|HB].
- destruct (fast_two_sum_norm emin prec ltac:(lia) th tl Fth Ftl (div22_A_tl HA)) as [Nz Sz].
  split. exact Nz. rewrite Sz.
  apply (Goal _ (div22_A_bound HA)).
  assert (AV : 0 <= a * Rabs v) by (apply Rmult_le_pos; lra).
  assert (H14 : 14 * X <= 15 * (a * Rabs v)).
  { assert (uu * (a * Rabs v) <= / 128 * (a * Rabs v)) by (now apply Dm).
    generalize XV. lra. }
  assert (H : uu ^ 2 * (14 * X) <= uu ^ 2 * (15 * (a * Rabs v))).
  { apply Rmult_le_compat_l. apply pow_le; lra. exact H14. }
  assert (H' : 0 <= uu ^ 3 * (a * Rabs v)) by (apply Rmult_le_pos; [apply pow_le; lra | exact AV]).
  unfold b. lra.
- destruct (div22_fast_two_sum_small th tl Fth Ftl (div22_B_th HB) (div22_B_tl HB)) as [Nz Sz].
  split. exact Nz. rewrite Sz.
  apply (Goal _ (div22_B_bound HB)).
  assert (H' : 0 <= (15 + 56 * uu) * uu ^ 2 * (a * Rabs v)).
  { apply Rmult_le_pos; [apply Rmult_le_pos; [lra | apply pow_le; lra] | apply Rmult_le_pos; lra]. }
  unfold b. lra.
Qed.

End Core.

End Div.

(** * The generated statements (proofs/gen/Statements.v) *)

Theorem div_2_2_correct : div_2_2_spec.
Proof.
intros emin prec Hp x0 x1 y0 y1 Nx Ny Hy.
assert (Hp0 : Prec_gt_0 prec) by (unfold Prec_gt_0; lia).
assert (R0 : round radix2 (FLT_exp emin prec) (Znearest tie_even) 0 = 0)
  by (apply round_0; auto with typeclass_instances).
destruct (Req_dec x0 0) as [Z0|Z0].
- (* x = 0: every value computed is zero *)
  assert (Z1 : x1 = 0) by exact (normalized_2_zero emin prec x0 x1 Nx Z0).
  assert (Hz : div_2_2 emin prec tie_even 0 0 y0 y1 = (0, 0)).
  { unfold div_2_2. cbv zeta. unfold Rdiv. rewrite Rmult_0_l, R0.
    rewrite mul_2_1_g, g_mul_2_1_zero_r by exact R0. cbv beta iota.
    unfold fast_two_sum. cbv zeta.
    repeat first [rewrite Rminus_0_r | rewrite Rplus_0_r | rewrite Rmult_0_l | rewrite R0].
    reflexivity. }
  rewrite Z0, Z1, Hz. cbv beta iota. split.
  + split; [apply generic_format_0 | split; [apply generic_format_0 |]].
    unfold RN. rewrite Rplus_0_r. now rewrite R0.
  + replace (0 + 0 - (0 + 0) / (y0 + y1)) with 0 by (field; exact Hy).
    rewrite Rabs_R0.
    assert (0 < u prec) by apply bpow_gt_0. assert (0 < eta emin) by apply bpow_gt_0.
    assert (0 <= Rabs ((0 + 0) / (y0 + y1))) by apply Rabs_pos.
    assert (0 <= 2 * eta emin / Rabs y0).
    { unfold Rdiv. apply Rmult_le_pos. lra. apply Rlt_le, Rinv_0_lt_compat.
      apply Rabs_pos_lt. intros Zy. apply Hy.
      rewrite (normalized_2_zero emin prec y0 y1 Ny Zy), Zy. ring. }
    assert (0 <= (15 + 56 * u prec) * u prec ^ 2 * Rabs ((0 + 0) / (y0 + y1))).
    { apply Rmult_le_pos; [|lra]. apply Rmult_le_pos; [lra | apply pow_le; lra]. }
    lra.
- unfold div_2_2. cbv zeta.
  assert (Fth : fmt emin prec (round radix2 (FLT_exp emin prec) (Znearest tie_even) (x0 / y0)))
    by (apply generic_format_round; auto with typeclass_instances).
  generalize (mul_2_1_correct emin prec ltac:(lia) y0 y1 _ Ny Fth).
  destruct (mul_2_1 emin prec tie_even y0 y1
              (round radix2 (FLT_exp emin prec) (Znearest tie_even) (x0 / y0))) as [rh rl].
  cbv beta iota. intros [Nr Er].
  generalize (div22_core emin prec Hp x0 x1 y0 y1 rh rl Nx Ny Hy Nr Er Z0). cbv zeta.
  match goal with |- context [fast_two_sum ?e ?p ?c ?s ?t] =>
    destruct (fast_two_sum e p c s t) as [z0 z1] end.
  cbn [fst snd]. intros H. exact H.
Qed.

Theorem div_1_2_correct : div_1_2_spec.
Proof.
intros emin prec Hp a y0 y1 Fa Ny Hy.
assert (Hp0 : Prec_gt_0 prec) by (unfold Prec_gt_0; lia).
unfold div_1_2. cbv zeta.
rewrite (guard_real_any emin prec tie_even a Fa).
assert (Na : normalized_2 emin prec a 0).
{ repeat split; trivial. apply generic_format_0.
  unfold RN. rewrite Rplus_0_r. symmetry. apply round_generic; auto with typeclass_instances. }
generalize (div_2_2_correct emin prec Hp a 0 y0 y1 Na Ny Hy).
destruct (div_2_2 emin prec tie_even a 0 y0 y1) as [z0 z1].
cbv beta iota. rewrite Rplus_0_r. intros H. exact H.
Qed.
