(* The integer roundings and the minimum and maximum of a canonical 2-limb value, in the IEEE
   model: floor_2, ceil_2, trunc_2, round_even_2, round_away_2, min_2_2 and max_2_2
   (proofs/gen/IeeeModel.v). The statements are in proofs/gen/IeeeStatements.v: for a canonical
   pair x, the result is a canonical pair whose value is floor(x), ceil(x), trunc(x), the integer
   nearest x (ties to even, or away from zero), or the smaller or larger of two such values
   (IEEE 754's minimum and maximum: a NaN for a NaN operand).

   What the two-limb roundings use of the one-limb ones. They call floor_1, ceil_1, trunc_1,
   round_even_1 and round_away_1, whose statements (floor_1_spec, ...) are proved in
   IeeeExactOne.v. This file takes those statements as hypotheses of its section and uses
   only two consequences of each, proved below from the statement alone (one_finite and
   one_inf): for a finite a the result is finite and its value is the integer IZR (f (val a)),
   with f = Zfloor, Zceil, Ztrunc, ZnearestE or ZnearestA (that integer is a number of the
   format below 2^emax, so the rounding in the statement keeps it); and an infinity comes out
   as it is. The theorems at the end discharge the hypotheses with
   IeeeExactOne.floor_1_correct, ceil_1_correct, trunc_1_correct, round_even_1_correct and
   round_away_1_correct.

   The argument (the listing of the exact operations; Fast2Sum is Dekker's, 1971). Write
   x = x0 + x1 with x0 = RN(x0 + x1), so |x1| <= ulp(x0)/2.

   - x0 is not an integer. Then |x0| < 2^(p-1) and x0 is a multiple of u0 = ulp(x0) <= 1/2;
     so are the integers and the half-integers, hence x0 is at least u0 away from every
     integer (from every half-integer too, unless it is one), while |x1| <= u0/2. So
     floor(x) = floor(x0), ceil(x) = ceil(x0), trunc(x) = trunc(x0), and the integer
     nearest x is that nearest x0 (nonint_floor, nonhalf_nearest). Where x0 is halfway
     between two integers (round_even_2, round_away_2), |x1| <= 1/4 and its sign decides:
     x0 + 1/2, x0 - 1/2 (both exact), or the rounding of x0 when x1 = 0 (nearest_lead).
     The kernel returns Fast2Sum(r, +0) = (r, 0) for that one-limb result r.

   - x0 is an integer. Then f(x) = x0 + f(x1) for floor and ceil (shift_floor,
     shift_ceil); for trunc, x has the sign of x0 and trunc is floor or ceil; for the
     nearest integer, x0 + nearest(x1) when x1 is not halfway between two integers
     (shift_nearest). When it is, |x1| >= 1/2 forces ulp(x0) >= 1, and x0 is even: either
     ulp(x0) >= 2, or ulp(x0) = 1, x1 = +-1/2 and x0 = RN(x0 + x1) is the even one of the
     two nearest numbers (Flocq's round_NE_pt; tie_lead_even), so ties to even agree on x1
     and on x (shift_nearest_even_tie); round_away_2 sends the tie of x1 toward the sign of
     x0, as the tie of x goes (nearest_away_tie_pos/neg, away_tail). In every case the
     one-limb result k lies between floor(x1) and ceil(x1), so |k| <= |x0|, which is what
     Fast2Sum requires (int_tail_le), and the sum x0 + k is the exact result. It does not
     overflow (int_range): if |x1| >= 2^(p-1), x1 is an integer, k = x1 and RN(x0 + k) = x0;
     otherwise |k| <= 2^(p-1) and |x0 + k| <= Omega + 2^(p-1), which is below the midpoint
     Omega + 2^(emax-p-1) between Omega and 2^emax when 2 p < emax: this is where the
     requirement "format wide" of floor_2, ceil_2, round_even_2 and round_away_2 is used.
     trunc_2 needs none: 0 <= x0 + k <= x0 + x1 for x0 >= 0 (symmetrically for x0 < 0), so
     RN(x0 + k) is at most |x0| in magnitude (trunc_range_pos/neg).

   - x0 is an infinity or a NaN: the kernel's test f (|x0| < inf for floor_2, ceil_2, trunc_2;
     d0 = x0 - round(x0) is not a NaN for round_even_2 and round_away_2) is false exactly then
     (nearest_test), and the pair comes out as it is.

   min_2_2 and max_2_2 select an operand by lt_2_2 (IeeeExt.lt_2_2_ext) and by a test that y0
   is a NaN; xminimum_sel and xmaximum_sel say that this is IEEE 754's minimum and maximum
   on the values. *)
From Stdlib Require Import Reals ZArith Bool Lia Lra.
From Flocq Require Import Core Binary.
From Kairn.Gen Require Import Model Statements IeeeStatements.
From Kairn Require Import Format Normalized IeeeBridge IeeeVocabulary IeeeOps IeeeEFT IeeeExt
  IeeeRange.
From Kairn Require IeeeOperations IeeeExactOne.
From Kairn.Gen Require IeeeModel.
Open Scope R_scope.

(** * Minimum and maximum on the values *)

Lemma xminimum_sel :
  forall (a b : xreal) (n : bool), (n = true <-> b = XNaN) ->
  (if xlt b a || n then b else a) = xminimum a b.
Proof.
intros a b n Hn. destruct b as [|sb|rb].
- assert (E : n = true) by now apply Hn. subst n. rewrite orb_true_r. destruct a; reflexivity.
- assert (E : n = false).
  { destruct n; [discriminate (proj1 Hn eq_refl)|reflexivity]. }
  subst n. rewrite orb_false_r. destruct a; reflexivity.
- assert (E : n = false).
  { destruct n; [discriminate (proj1 Hn eq_refl)|reflexivity]. }
  subst n. rewrite orb_false_r. destruct a; reflexivity.
Qed.

Lemma xmaximum_sel :
  forall (a b : xreal) (n : bool), (n = true <-> b = XNaN) ->
  (if xlt a b || n then b else a) = xmaximum a b.
Proof.
intros a b n Hn. destruct b as [|sb|rb].
- assert (E : n = true) by now apply Hn. subst n. rewrite orb_true_r. destruct a; reflexivity.
- assert (E : n = false).
  { destruct n; [discriminate (proj1 Hn eq_refl)|reflexivity]. }
  subst n. rewrite orb_false_r. destruct a; reflexivity.
- assert (E : n = false).
  { destruct n; [discriminate (proj1 Hn eq_refl)|reflexivity]. }
  subst n. rewrite orb_false_r. destruct a; reflexivity.
Qed.

(** * Integers and half-integers of the real line *)

Lemma int_any : forall (n : Z) (x : R), IZR n = x -> IZR (Zfloor x) = x.
Proof. intros n x <-. now rewrite Zfloor_IZR. Qed.

Lemma int_rnd : forall (g : R -> Z) {Hg : Valid_rnd g} (x : R), IZR (Zfloor x) = x -> IZR (g x) = x.
Proof. intros g Hg x H. rewrite <- H at 1. rewrite (Zrnd_IZR g (Zfloor x)). exact H. Qed.

Lemma floor_le_ceil : forall x, (Zfloor x <= Zceil x)%Z.
Proof. intros x. apply le_IZR. apply Rle_trans with x; [apply Zfloor_lb|apply Zceil_ub]. Qed.

Lemma valid_between :
  forall (g : R -> Z) {Hg : Valid_rnd g} (x : R), (Zfloor x <= g x <= Zceil x)%Z.
Proof.
intros g Hg x. generalize (floor_le_ceil x). destruct (Zrnd_DN_or_UP g x) as [E|E]; rewrite E; lia.
Qed.

Lemma nearest_between : forall (c : Z -> bool) (x : R), (Zfloor x <= Znearest c x <= Zceil x)%Z.
Proof. intros c x. split; [apply Znearest_ge_floor|apply Znearest_le_ceil]. Qed.

Lemma nonint_nonzero : forall x, IZR (Zfloor x) <> x -> x <> 0.
Proof. intros x H Z. apply H. rewrite Z. exact (int_any 0 0 eq_refl). Qed.

(* An integer plus anything: floor, ceil, and the nearest integer away from a tie. *)
Lemma shift_floor : forall a y, IZR (Zfloor a) = a -> Zfloor (a + y) = (Zfloor a + Zfloor y)%Z.
Proof.
intros a y Ha. apply Zfloor_imp. repeat rewrite plus_IZR. rewrite Ha.
generalize (Zfloor_lb y) (Zfloor_ub y). lra.
Qed.

Lemma shift_ceil : forall a y, IZR (Zfloor a) = a -> Zceil (a + y) = (Zfloor a + Zceil y)%Z.
Proof.
intros a y Ha. apply Zceil_imp.
replace (Zfloor a + Zceil y - 1)%Z with (Zfloor a + (Zceil y - 1))%Z by ring.
repeat rewrite plus_IZR. rewrite minus_IZR, Ha.
generalize (Zceil_ub y) (Zceil_lb y). lra.
Qed.

Lemma shift_nearest :
  forall (c c' : Z -> bool) a y, IZR (Zfloor a) = a -> y - IZR (Zfloor y) <> / 2 ->
  Znearest c (a + y) = (Zfloor a + Znearest c' y)%Z.
Proof.
intros c c' a y Ha Hy. apply Znearest_imp. rewrite plus_IZR, Ha.
replace (a + y - (a + IZR (Znearest c' y))) with (y - IZR (Znearest c' y)) by ring.
now apply Znearest_N_strict.
Qed.

(* A tie: ties to even agree on y and on a + y for an even integer a. *)
Lemma shift_nearest_even_tie :
  forall a y, IZR (Zfloor a) = a -> Z.even (Zfloor a) = true -> y - IZR (Zfloor y) = / 2 ->
  ZnearestE (a + y) = (Zfloor a + ZnearestE y)%Z.
Proof.
intros a y Ha Ev Hy.
assert (Fl := shift_floor a y Ha). assert (Ce := shift_ceil a y Ha).
unfold Znearest. rewrite Fl, Ce.
replace (a + y - IZR (Zfloor a + Zfloor y)) with (y - IZR (Zfloor y))
  by (rewrite plus_IZR, Ha; ring).
rewrite Hy, Rcompare_Eq by reflexivity. cbv beta.
rewrite Z.even_add, Ev. destruct (Z.even (Zfloor y)); reflexivity.
Qed.

(* A tie, away from zero: on the side of the sign of a + y. *)
Lemma nearest_away_tie_pos :
  forall a y, IZR (Zfloor a) = a -> y - IZR (Zfloor y) = / 2 -> 0 < a + y ->
  ZnearestA (a + y) = (Zfloor a + Zceil y)%Z.
Proof.
intros a y Ha Hy P.
assert (Fl := shift_floor a y Ha). assert (Ce := shift_ceil a y Ha).
unfold Znearest. rewrite Fl, Ce.
replace (a + y - IZR (Zfloor a + Zfloor y)) with (y - IZR (Zfloor y))
  by (rewrite plus_IZR, Ha; ring).
rewrite Hy, Rcompare_Eq by reflexivity.
rewrite Zle_bool_true. reflexivity.
assert (L : (-1 < Zfloor a + Zfloor y)%Z).
{ apply lt_IZR. rewrite plus_IZR, Ha. lra. }
lia.
Qed.

Lemma nearest_away_tie_neg :
  forall a y, IZR (Zfloor a) = a -> y - IZR (Zfloor y) = / 2 -> a + y < 0 ->
  ZnearestA (a + y) = (Zfloor a + Zfloor y)%Z.
Proof.
intros a y Ha Hy P.
assert (Fl := shift_floor a y Ha). assert (Ce := shift_ceil a y Ha).
unfold Znearest. rewrite Fl, Ce.
replace (a + y - IZR (Zfloor a + Zfloor y)) with (y - IZR (Zfloor y))
  by (rewrite plus_IZR, Ha; ring).
rewrite Hy, Rcompare_Eq by reflexivity.
rewrite Zle_bool_false. reflexivity.
apply lt_IZR. rewrite plus_IZR, Ha. lra.
Qed.

(* x is halfway between two integers exactly when it is 1/2 away from one of its two
   integer neighbours. *)
Lemma tie_of_dist :
  forall x n, (n = Zfloor x \/ n = Zceil x) -> Rabs (x - IZR n) = / 2 -> x - IZR (Zfloor x) = / 2.
Proof.
intros x n [E|E] H; generalize (Zfloor_lb x) (Zfloor_ub x); intros L U.
- rewrite E in H. rewrite Rabs_pos_eq in H by lra. exact H.
- destruct (Req_dec (IZR (Zfloor x)) x) as [I|I].
  + exfalso. rewrite E in H. rewrite <- I, Zceil_IZR in H.
    replace (IZR (Zfloor x) - IZR (Zfloor x)) with 0 in H by ring.
    rewrite Rabs_R0 in H. lra.
  + rewrite E, (Zceil_floor_neq x I), plus_IZR in H. rewrite Rabs_left1 in H by lra. lra.
Qed.

Lemma dist_of_tie :
  forall x n, x - IZR (Zfloor x) = / 2 -> (n = Zfloor x \/ n = Zceil x) -> Rabs (x - IZR n) = / 2.
Proof.
intros x n T [E|E].
- rewrite E, T. apply Rabs_pos_eq. lra.
- assert (I : IZR (Zfloor x) <> x) by lra.
  rewrite E, (Zceil_floor_neq x I), plus_IZR. rewrite Rabs_left1 by lra. lra.
Qed.

Lemma half_int :
  forall x (n : Z), Rabs (x - IZR n) = / 2 ->
  exists M : Z, x + / 2 = IZR M /\ x - / 2 = IZR (M - 1).
Proof.
intros x n H. destruct (Rle_or_lt 0 (x - IZR n)) as [P|P].
- rewrite Rabs_pos_eq in H by exact P. exists (n + 1)%Z.
  rewrite minus_IZR, plus_IZR. split; lra.
- rewrite Rabs_left in H by exact P. exists n. rewrite minus_IZR. split; lra.
Qed.

(** * The two-limb kernels *)

Section IeeeExactTwo.

(* What the proofs use of the one-limb kernels: their statements, proved in IeeeExactOne.v.
   Only the two consequences one_finite and one_inf below are used. *)
Hypothesis floor_1_h : floor_1_spec.
Hypothesis ceil_1_h : ceil_1_spec.
Hypothesis trunc_1_h : trunc_1_spec.
Hypothesis round_even_1_h : round_even_1_spec.
Hypothesis round_away_1_h : round_away_1_spec.

Variable prec emax : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.
Context {prec_lt_emax_ : BinarySingleNaN.Prec_lt_emax prec emax}.

Notation float := (binary_float prec emax).
Notation nan_of := {x : float | is_nan prec emax x = true}.
Variable nan_plus nan_minus : float -> float -> nan_of.
Variable nan_opp nan_abs : float -> nan_of.
Variable nan_fma : float -> float -> float -> nan_of.

Hypothesis Hp2 : (2 <= prec)%Z.

Notation emin := (3 - emax - prec)%Z.
Notation fexp := (FLT_exp emin prec).
Notation format := (generic_format radix2 fexp).
Notation rnd := (round radix2 fexp (Znearest tie_even)).
Notation fin x := (is_finite prec emax x = true).
Notation b2r := (B2R prec emax).
Notation xv := (@xval prec emax).
Notation xv2 := (@xval_2 prec emax).
Notation inrange := (inrange emax).
Notation Omega := (Omega prec emax).
Notation pzero := (IeeeOperations.pzero prec emax).
Notation pinf := (IeeeOperations.pinf prec emax).
Notation add := (IeeeOperations.add prec emax nan_plus).
Notation sub := (IeeeOperations.sub prec emax nan_minus).
Notation fabs := (IeeeOperations.abs prec emax nan_abs).
Notation flt := (IeeeOperations.lt prec emax).
Notation feq := (IeeeOperations.eq prec emax).
Notation half := (IeeeModel.up_ball_from_interval_2_0 prec emax).

Notation floor_1 := (IeeeModel.floor_1 prec emax nan_plus nan_minus nan_opp nan_abs).
Notation ceil_1 := (IeeeModel.ceil_1 prec emax nan_plus nan_minus nan_opp nan_abs).
Notation trunc_1 := (IeeeModel.trunc_1 prec emax nan_plus nan_minus nan_opp nan_abs).
Notation round_even_1 := (IeeeModel.round_even_1 prec emax nan_plus nan_minus nan_opp nan_abs).
Notation round_away_1 :=
  (IeeeModel.round_away_1 prec emax nan_plus nan_minus nan_opp nan_abs nan_fma).

Let Hprec : (0 < prec)%Z.
Proof. exact prec_gt_0_. Qed.
Let Hemax : (prec < emax)%Z.
Proof. exact prec_lt_emax_. Qed.

(** ** Integers of the format *)

(* An integer of magnitude at most 2^prec is a number of the format, and is below 2^emax. *)
Lemma int_format : forall n : Z, Rabs (IZR n) <= bpow radix2 prec -> format (IZR n).
Proof.
intros n H. replace (IZR n) with (IZR n * bpow radix2 0) by (simpl; ring).
apply (format_multiple emin prec n 0). lia.
replace (0 + prec)%Z with prec by ring. simpl. rewrite Rmult_1_r. exact H.
Qed.

Lemma Omega_ge : bpow radix2 prec <= Omega.
Proof.
unfold IeeeBridge.Omega.
assert (A : bpow radix2 (emax - prec) <= bpow radix2 (emax - 1)) by (apply bpow_le; lia).
assert (B : bpow radix2 prec <= bpow radix2 (emax - 1)) by (apply bpow_le; lia).
rewrite (top_half emax). lra.
Qed.

Lemma small_inrange : forall r, Rabs r <= bpow radix2 prec -> inrange r.
Proof. intros r H. apply (le_Omega_inrange prec emax). generalize Omega_ge. lra. Qed.

Lemma pow_prec_half : bpow radix2 prec = 2 * bpow radix2 (prec - 1) /\ 1 <= bpow radix2 (prec - 1).
Proof.
split.
- replace prec with ((prec - 1) + 1)%Z at 1 by ring. rewrite bpow_plus, pow2_1. ring.
- change 1 with (bpow radix2 0). apply bpow_le. lia.
Qed.

(* A number of the format whose canonical exponent is not negative is an integer. *)
Lemma format_int_cexp : forall x, format x -> (0 <= cexp radix2 fexp x)%Z -> IZR (Zfloor x) = x.
Proof.
intros x Fx He.
set (m := Ztrunc (scaled_mantissa radix2 fexp x)) in *.
set (e := cexp radix2 fexp x) in *.
assert (E : x = IZR (m * Zpower radix2 e)).
{ rewrite mult_IZR, IZR_Zpower by exact He. exact Fx. }
rewrite E at 1. rewrite Zfloor_IZR. exact (eq_sym E).
Qed.

(* In particular a number of the format of magnitude at least 2^(prec-1). *)
Lemma format_large_int :
  forall x, format x -> bpow radix2 (prec - 1) <= Rabs x -> IZR (Zfloor x) = x.
Proof.
intros x Fx Hx. apply format_int_cexp; trivial.
assert (M : (prec <= mag radix2 x)%Z) by (apply mag_ge_bpow; exact Hx).
unfold cexp, FLT_exp. lia.
Qed.

Lemma nonint_small : forall x, format x -> IZR (Zfloor x) <> x -> Rabs x < bpow radix2 (prec - 1).
Proof.
intros x Fx Hx. destruct (Rlt_or_le (Rabs x) (bpow radix2 (prec - 1))) as [H|H]; trivial.
exfalso. apply Hx. now apply format_large_int.
Qed.

Lemma nonint_cexp : forall x, format x -> IZR (Zfloor x) <> x -> (cexp radix2 fexp x <= -1)%Z.
Proof.
intros x Fx Hx. destruct (Z_lt_le_dec (cexp radix2 fexp x) 0) as [H|H]. lia.
exfalso. apply Hx. now apply format_int_cexp.
Qed.

(* A number x of the format with a negative canonical exponent e is a multiple of 2^e, and so
   is every multiple of 1/2: the distance from x to one is 0 or at least 2^e. *)
Lemma grid_half :
  forall x, format x -> (cexp radix2 fexp x <= -1)%Z ->
  forall k : Z, x - IZR k / 2 = 0 \/ bpow radix2 (cexp radix2 fexp x) <= Rabs (x - IZR k / 2).
Proof.
intros x Fx He k.
set (m := Ztrunc (scaled_mantissa radix2 fexp x)) in *.
set (e := cexp radix2 fexp x) in *.
assert (Ex : x = IZR m * bpow radix2 e) by exact Fx.
set (j := (m - k * Zpower radix2 (- e - 1))%Z).
assert (E : x - IZR k / 2 = IZR j * bpow radix2 e).
{ unfold j. rewrite minus_IZR, mult_IZR, IZR_Zpower by lia.
  rewrite Ex at 1. rewrite Rmult_minus_distr_r, Rmult_assoc, <- bpow_plus.
  replace (- e - 1 + e)%Z with (-1)%Z by ring. rewrite pow2_m1. field. }
destruct (Z.eq_dec j 0) as [J|J].
- left. rewrite E, J. apply Rmult_0_l.
- right. rewrite E, Rabs_mult, (Rabs_pos_eq (bpow radix2 e)) by apply bpow_ge_0.
  rewrite <- (Rmult_1_l (bpow radix2 e)) at 1. apply Rmult_le_compat_r. apply bpow_ge_0.
  rewrite <- abs_IZR. apply IZR_le. lia.
Qed.

(* The difference of a number of the format and an integer at most 1/2 away is exact. *)
Lemma near_diff_format :
  forall x (n : Z), format x -> Rabs (x - IZR n) <= / 2 -> format (x - IZR n).
Proof.
intros x n Fx H.
destruct (Z.eq_dec n 0) as [Zn|Zn].
{ rewrite Zn. replace (x - IZR 0) with x by (simpl; ring). exact Fx. }
assert (Hx : / 2 <= Rabs x).
{ assert (A : 1 <= Rabs (IZR n)) by (rewrite <- abs_IZR; apply IZR_le; lia).
  generalize (Rabs_triang_inv (IZR n) (IZR n - x)).
  replace (IZR n - (IZR n - x)) with x by ring. rewrite (Rabs_minus_sym (IZR n) x). lra. }
assert (Me : (0 <= mag radix2 x)%Z) by (apply mag_ge_bpow; exact Hx).
destruct (Z_lt_le_dec (cexp radix2 fexp x) 0) as [Ne|Ne].
- set (m := Ztrunc (scaled_mantissa radix2 fexp x)) in *.
  set (e := cexp radix2 fexp x) in *.
  assert (Ex : x = IZR m * bpow radix2 e) by exact Fx.
  assert (E : x - IZR n = IZR (m - n * Zpower radix2 (- e)) * bpow radix2 e).
  { rewrite minus_IZR, mult_IZR, IZR_Zpower by lia.
    rewrite Ex at 1. rewrite bpow_opp. field. apply Rgt_not_eq, bpow_gt_0. }
  rewrite E. apply (format_multiple emin prec).
  + unfold e, cexp, FLT_exp. lia.
  + rewrite <- E. apply Rle_trans with (1 := H).
    apply Rle_trans with 1. lra. change 1 with (bpow radix2 0). apply bpow_le.
    unfold e, cexp, FLT_exp. lia.
- assert (I := format_int_cexp x Fx Ne).
  replace (x - IZR n) with (IZR (Zfloor x - n)) by (rewrite minus_IZR, I; reflexivity).
  apply int_format. rewrite minus_IZR, I. apply Rle_trans with (1 := H).
  generalize (proj2 pow_prec_half) (proj1 pow_prec_half). lra.
Qed.

(* A one-limb rounding to an integer: of a large number, the number itself; of a small one,
   an integer of magnitude at most 2^(prec-1). *)
Lemma between_large :
  forall x k, format x -> bpow radix2 (prec - 1) <= Rabs x ->
  (Zfloor x <= k <= Zceil x)%Z -> IZR k = x.
Proof.
intros x k Fx Hx Hk. assert (I := format_large_int x Fx Hx).
assert (C : Zceil x = Zfloor x) by (rewrite <- I at 1; apply Zceil_IZR).
replace k with (Zfloor x) by lia. exact I.
Qed.

Lemma between_small :
  forall x k, Rabs x < bpow radix2 (prec - 1) ->
  (Zfloor x <= k <= Zceil x)%Z -> Rabs (IZR k) <= bpow radix2 (prec - 1).
Proof.
intros x k Hx Hk. rewrite <- IZR_Zpower by lia. apply Rabs_le.
apply Rabs_lt_inv in Hx. rewrite <- IZR_Zpower in Hx by lia.
rewrite <- opp_IZR. split; apply IZR_le.
- apply Z.le_trans with (Zfloor x); [|lia]. apply Zfloor_lub. rewrite opp_IZR. lra.
- apply Z.le_trans with (Zceil x); [lia|]. apply Zceil_glb. lra.
Qed.

Lemma int_value :
  forall (g : R -> Z) {Hg : Valid_rnd g} x, format x -> Rabs x <= Omega ->
  format (IZR (g x)) /\ inrange (IZR (g x)).
Proof.
intros g Hg x Fx Hx. assert (B := valid_between g x).
destruct (Rlt_or_le (Rabs x) (bpow radix2 (prec - 1))) as [L|L].
- assert (S := between_small x (g x) L B).
  assert (S' : Rabs (IZR (g x)) <= bpow radix2 prec).
  { apply Rle_trans with (1 := S). apply bpow_le. lia. }
  split. now apply int_format. now apply small_inrange.
- rewrite (between_large x (g x) Fx L B). split. exact Fx.
  apply (le_Omega_inrange prec emax). exact Hx.
Qed.

(** ** The one-limb kernels: what their statements give *)

Lemma xval_XFin : forall (t : float) r, xv t = XFin r -> fin t /\ b2r t = r.
Proof.
intros t r. unfold xval. destruct (is_finite prec emax t) eqn:F.
- intros E. injection E as E. split; [reflexivity|exact E].
- destruct (is_nan prec emax t); discriminate.
Qed.

Lemma xval_XInf : forall (t : float) s, xv t = XInf s -> t = B754_infinity prec emax s.
Proof.
intros [st|st|st pl Hpl|st m ex Hm] s; unfold xval; simpl; intros E; try discriminate E.
injection E as E. now subst.
Qed.

Section OneLimb.
Variable K : float -> float.
Variable g : R -> Z.
Context {valid_g : Valid_rnd g}.
Hypothesis HK :
  forall a : float, xv (K a) = xround emax (RN (ieee_emin prec emax) prec) (xint g (xv a)).

(* For a finite a, a finite result: the integer g(a), which the rounding keeps. *)
Lemma one_finite : forall a : float, fin a -> fin (K a) /\ b2r (K a) = IZR (g (b2r a)).
Proof.
intros a Fa. apply xval_XFin. rewrite HK, (xval_fin prec emax a Fa).
destruct (int_value g (b2r a) (b2r_format prec emax a) (b2r_le_Omega prec emax a)) as [F I].
cbn [xint xround]. unfold overflow_of.
change (RN (ieee_emin prec emax) prec (IZR (g (b2r a)))) with (rnd (IZR (g (b2r a)))).
rewrite round_generic by (auto with typeclass_instances).
rewrite Rlt_bool_true by exact I. reflexivity.
Qed.

(* An infinity comes out as it is. *)
Lemma one_inf : forall s : bool, K (B754_infinity prec emax s) = B754_infinity prec emax s.
Proof. intros s. apply xval_XInf. rewrite HK. reflexivity. Qed.

End OneLimb.

Lemma floor_1_kernel :
  forall a : float,
  xv (floor_1 a) = xround emax (RN (ieee_emin prec emax) prec) (xint Zfloor (xv a)).
Proof.
intros a.
exact (floor_1_h prec emax prec_gt_0_ prec_lt_emax_ nan_plus nan_minus nan_opp nan_abs Hp2 a).
Qed.

Lemma ceil_1_kernel :
  forall a : float, xv (ceil_1 a) = xround emax (RN (ieee_emin prec emax) prec) (xint Zceil (xv a)).
Proof.
intros a.
exact (ceil_1_h prec emax prec_gt_0_ prec_lt_emax_ nan_plus nan_minus nan_opp nan_abs Hp2 a).
Qed.

Lemma trunc_1_kernel :
  forall a : float,
  xv (trunc_1 a) = xround emax (RN (ieee_emin prec emax) prec) (xint Ztrunc (xv a)).
Proof.
intros a.
exact (trunc_1_h prec emax prec_gt_0_ prec_lt_emax_ nan_plus nan_minus nan_opp nan_abs Hp2 a).
Qed.

Lemma round_even_1_kernel :
  forall a : float,
  xv (round_even_1 a) = xround emax (RN (ieee_emin prec emax) prec) (xint ZnearestE (xv a)).
Proof.
intros a.
exact (round_even_1_h prec emax prec_gt_0_ prec_lt_emax_ nan_plus nan_minus nan_opp nan_abs Hp2 a).
Qed.

Lemma round_away_1_kernel :
  forall a : float,
  xv (round_away_1 a) = xround emax (RN (ieee_emin prec emax) prec) (xint ZnearestA (xv a)).
Proof.
intros a.
exact (round_away_1_h prec emax prec_gt_0_ prec_lt_emax_ nan_plus nan_minus nan_opp nan_abs nan_fma
         Hp2 a).
Qed.

(** ** Single operations *)

Lemma add_exact :
  forall (x y : float) r, fin x -> fin y -> b2r x + b2r y = r -> format r -> inrange r ->
  fin (add x y) /\ b2r (add x y) = r.
Proof.
intros x y r Fx Fy E Fr Ir.
destruct (add_spec prec emax nan_plus x y Fx Fy) as [[_ A] B].
rewrite E, (round_generic radix2 fexp (Znearest tie_even) r Fr) in A, B.
assert (F := A Ir). split; [exact F|exact (B F)].
Qed.

Lemma sub_exact :
  forall (x y : float) r, fin x -> fin y -> b2r x - b2r y = r -> format r -> inrange r ->
  fin (sub x y) /\ b2r (sub x y) = r.
Proof.
intros x y r Fx Fy E Fr Ir.
destruct (sub_spec prec emax nan_minus x y Fx Fy) as [[_ A] B].
rewrite E, (round_generic radix2 fexp (Znearest tie_even) r Fr) in A, B.
assert (F := A Ir). split; [exact F|exact (B F)].
Qed.

Lemma sub_nan_l :
  forall x y : float, is_nan prec emax x = true -> is_nan prec emax (sub x y) = true.
Proof. intros [s|s|s pl H|s m e H] y; try discriminate; intros _. destruct y; reflexivity. Qed.

Lemma sub_inf_same :
  forall s : bool,
  is_nan prec emax (sub (B754_infinity prec emax s) (B754_infinity prec emax s)) = true.
Proof. intros [|]; reflexivity. Qed.

(* The constant 1/2. *)
Lemma half_spec : fin half /\ b2r half = / 2.
Proof.
unfold IeeeModel.up_ball_from_interval_2_0.
assert (F : format (/ 2)).
{ rewrite <- pow2_m1. apply generic_format_bpow. unfold FLT_exp. lia. }
assert (E : round radix2 fexp Zceil (1 / 2) = / 2).
{ replace (1 / 2) with (/ 2) by field. apply round_generic; auto with typeclass_instances. }
rewrite E. apply (const_of_spec prec emax). exact F.
apply (le_1_inrange prec emax). lra.
Qed.

(* The difference of a limb and the integer nearest it, exact. *)
Lemma lead_diff :
  forall (c : Z -> bool) (x q : float), fin x -> fin q -> b2r q = IZR (Znearest c (b2r x)) ->
  fin (sub x q) /\ b2r (sub x q) = b2r x - IZR (Znearest c (b2r x)).
Proof.
intros c x q Fx Fq Vq. apply sub_exact; trivial.
- now rewrite Vq.
- apply near_diff_format. apply b2r_format. apply Znearest_half.
- apply small_inrange. apply Rle_trans with (/ 2). apply Znearest_half.
  generalize (proj2 pow_prec_half) (proj1 pow_prec_half). lra.
Qed.

(** ** Canonical pairs *)

Lemma canonical_fin :
  forall x0 x1 : float, canonical_2 x0 x1 -> fin x0 ->
  fin x1 /\ normalized_2 emin prec (b2r x0) (b2r x1).
Proof.
intros x0 x1 C F0.
destruct (canonical_cases prec emax x0 x1 C) as [[_ [F1 [N _]]]|[[s [s' [E _]]]|[N0 _]]].
- auto.
- subst x0. discriminate F0.
- rewrite (nan_not_finite prec emax x0 N0) in F0. discriminate F0.
Qed.

Lemma canonical_nan :
  forall y0 y1 : float, canonical_2 y0 y1 -> (is_nan prec emax y0 = true <-> xv2 y0 y1 = XNaN).
Proof.
intros y0 y1 C.
destruct (canonical_cases prec emax y0 y1 C)
  as [[F0 [_ [_ [_ [_ E]]]]]|[[s [s' [E0 [_ [_ [_ E]]]]]]|[N0 [_ [_ [_ E]]]]]]; rewrite E.
- rewrite (finite_not_nan prec emax y0 F0). split; intros H; discriminate H.
- subst y0. simpl. split; intros H; discriminate H.
- split; auto.
Qed.

(** ** Real-number facts about a normalized pair *)

Lemma tail_le :
  forall x0 x1, normalized_2 emin prec x0 x1 -> x0 <> 0 ->
  Rabs x1 <= / 2 * bpow radix2 (cexp radix2 fexp x0).
Proof.
intros x0 x1 Hn Z0. rewrite <- ulp_neq_0 by exact Z0.
exact (normalized_2_tail_ulp emin prec x0 x1 Hn).
Qed.

(* x0 not an integer: x has the floor and the ceiling of x0. *)
Lemma nonint_floor :
  forall x0 x1, normalized_2 emin prec x0 x1 -> IZR (Zfloor x0) <> x0 ->
  Zfloor (x0 + x1) = Zfloor x0 /\ Zceil (x0 + x1) = Zceil x0.
Proof.
intros x0 x1 Hn Hi.
assert (F0 : format x0) by apply Hn.
assert (He := nonint_cexp x0 F0 Hi).
assert (T := tail_le x0 x1 Hn (nonint_nonzero x0 Hi)).
set (e := cexp radix2 fexp x0) in *.
set (F := Zfloor x0) in *.
assert (P : 0 < bpow radix2 e) by apply bpow_gt_0.
generalize (Zfloor_lb x0) (Zfloor_ub x0). fold F. intros Lb Ub.
assert (L1 : bpow radix2 e <= x0 - IZR F).
{ destruct (grid_half x0 F0 He (2 * F)) as [G|G]; rewrite mult_IZR in G; fold e in G.
  - exfalso. apply Hi. lra.
  - replace (x0 - 2 * IZR F / 2) with (x0 - IZR F) in G by field.
    rewrite Rabs_pos_eq in G by lra. exact G. }
assert (L2 : bpow radix2 e <= IZR F + 1 - x0).
{ destruct (grid_half x0 F0 He (2 * F + 2)) as [G|G]; rewrite plus_IZR, mult_IZR in G; fold e in G.
  - exfalso. lra.
  - replace (x0 - (2 * IZR F + 2) / 2) with (x0 - (IZR F + 1)) in G by field.
    rewrite Rabs_left1 in G by lra. lra. }
apply Rabs_le_inv in T.
split.
- apply Zfloor_imp. rewrite plus_IZR. lra.
- rewrite (Zceil_floor_neq x0 Hi). fold F. apply Zceil_imp.
  replace (F + 1 - 1)%Z with F by ring. rewrite plus_IZR. lra.
Qed.

Lemma nonint_trunc :
  forall x0 x1, normalized_2 emin prec x0 x1 -> IZR (Zfloor x0) <> x0 ->
  Ztrunc (x0 + x1) = Ztrunc x0.
Proof.
intros x0 x1 Hn Hi. destruct (nonint_floor x0 x1 Hn Hi) as [Ef Ec].
assert (Z0 := nonint_nonzero x0 Hi).
destruct (Rlt_or_le 0 x0) as [P|P].
- generalize (normalized_2_pos emin prec x0 x1 Hn P). intros Q.
  rewrite (Ztrunc_floor x0) by lra. rewrite Ztrunc_floor by lra. exact Ef.
- assert (N : x0 < 0) by lra.
  generalize (normalized_2_neg emin prec x0 x1 Hn N). intros Q.
  rewrite (Ztrunc_ceil x0) by lra. rewrite Ztrunc_ceil by lra. exact Ec.
Qed.

(* x0 neither an integer nor halfway between two: x has the nearest integer of x0. *)
Lemma nonhalf_nearest :
  forall (c c' : Z -> bool) x0 x1, normalized_2 emin prec x0 x1 ->
  IZR (Zfloor x0) <> x0 -> Rabs (x0 - IZR (Znearest c' x0)) <> / 2 ->
  Znearest c (x0 + x1) = Znearest c' x0.
Proof.
intros c c' x0 x1 Hn Hi Hh.
assert (F0 : format x0) by apply Hn.
assert (He := nonint_cexp x0 F0 Hi).
assert (T := tail_le x0 x1 Hn (nonint_nonzero x0 Hi)).
set (e := cexp radix2 fexp x0) in *.
set (n := Znearest c' x0) in *.
assert (P : 0 < bpow radix2 e) by apply bpow_gt_0.
assert (H2 : Rabs (x0 - IZR n) <= / 2) by apply Znearest_half.
apply Rabs_le_inv in H2.
assert (L1 : x0 - IZR n <= / 2 - bpow radix2 e).
{ destruct (grid_half x0 F0 He (2 * n + 1)) as [G|G]; rewrite plus_IZR, mult_IZR in G; fold e in G.
  - exfalso. apply Hh. rewrite Rabs_pos_eq; lra.
  - rewrite Rabs_left1 in G by lra. lra. }
assert (L2 : - / 2 + bpow radix2 e <= x0 - IZR n).
{ destruct (grid_half x0 F0 He (2 * n - 1)) as [G|G]; rewrite minus_IZR, mult_IZR in G; fold e in G.
  - exfalso. apply Hh. rewrite Rabs_left1; lra.
  - rewrite Rabs_pos_eq in G by lra. lra. }
apply Znearest_imp. apply Rabs_le_inv in T. apply Rabs_lt. split; lra.
Qed.

(* x0 an integer and x1 halfway between two integers: x0 is even. *)
Lemma tie_lead_even :
  forall x0 x1, normalized_2 emin prec x0 x1 -> IZR (Zfloor x0) = x0 ->
  x1 - IZR (Zfloor x1) = / 2 -> Z.even (Zfloor x0) = true.
Proof.
intros x0 x1 Hn Hi Ht.
assert (F0 : format x0) by apply Hn.
assert (A1 : / 2 <= Rabs x1).
{ destruct (Z_lt_le_dec (Zfloor x1) 0) as [L|L].
  - assert (B : IZR (Zfloor x1) <= IZR (-1)) by (apply IZR_le; lia).
    rewrite Rabs_left1 by lra. lra.
  - assert (B : IZR 0 <= IZR (Zfloor x1)) by (apply IZR_le; lia).
    rewrite Rabs_pos_eq by lra. lra. }
assert (Nz1 : x1 <> 0) by (intros Z; rewrite Z, Rabs_R0 in A1; lra).
assert (Z0 : x0 <> 0).
{ intros Z. apply Nz1. exact (normalized_2_zero emin prec x0 x1 Hn Z). }
assert (T := tail_le x0 x1 Hn Z0).
set (e := cexp radix2 fexp x0) in *.
assert (Ee : (0 <= e)%Z).
{ destruct (Z_lt_le_dec e 0) as [L|L]; trivial. exfalso.
  assert (B : bpow radix2 e <= bpow radix2 (-1)) by (apply bpow_le; lia).
  rewrite pow2_m1 in B. lra. }
destruct (Z.eq_dec e 0) as [E0|E0].
- (* ulp(x0) = 1: x1 = +-1/2, and x0 = RN(x0 + x1) is the even one of x0 and x0 + 2 x1 *)
  rewrite E0 in T. change (bpow radix2 0) with 1 in T.
  assert (X1 : Rabs x1 = / 2) by lra.
  assert (H1p : (1 < prec)%Z) by lia.
  set (y := x0 + x1).
  assert (R : round radix2 fexp ZnearestE y = x0) by (symmetry; apply Hn).
  destruct (@round_NE_pt radix2 fexp _ (exists_NE_FLT radix2 emin prec (or_intror H1p)) y)
    as [[_ HN] [HP|HU]]; rewrite R in *.
  + destruct HP as [g [Eg [Cg Evg]]].
    assert (Fe : Fexp g = 0%Z).
    { unfold canonical in Cg. rewrite <- Eg in Cg. rewrite Cg. exact E0. }
    assert (Eg' : x0 = IZR (Fnum g)).
    { rewrite Eg at 1. unfold F2R. rewrite Fe. simpl. ring. }
    rewrite Eg', Zfloor_IZR. exact Evg.
  + exfalso.
    assert (M : (mag radix2 x0 <= prec)%Z).
    { assert (C0 : cexp radix2 fexp x0 = 0%Z) by exact E0. unfold cexp, FLT_exp in C0. lia. }
    assert (B0 : Rabs x0 < bpow radix2 prec).
    { apply Rlt_le_trans with (bpow radix2 (mag radix2 x0)). apply bpow_mag_gt. now apply bpow_le. }
    set (n := Zfloor x0) in *.
    assert (Bn : (Z.abs n < Zpower radix2 prec)%Z).
    { apply lt_IZR. rewrite abs_IZR, IZR_Zpower by lia. rewrite Hi. exact B0. }
    assert (Fk : exists k : Z, IZR k = x0 + 2 * x1 /\ (Z.abs k <= Zpower radix2 prec)%Z).
    { destruct (Rle_or_lt 0 x1) as [P|P].
      - rewrite Rabs_pos_eq in X1 by exact P. exists (n + 1)%Z. split.
        + rewrite plus_IZR, Hi, X1. field.
        + lia.
      - rewrite Rabs_left in X1 by exact P. exists (n - 1)%Z. split.
        + rewrite minus_IZR, Hi. lra.
        + lia. }
    destruct Fk as [k [Ek Bk]].
    assert (Ff : format (IZR k)).
    { apply int_format. rewrite <- abs_IZR, <- IZR_Zpower by lia. apply IZR_le. exact Bk. }
    assert (Nf : Rnd_N_pt format y (IZR k)).
    { split. exact Ff. intros g' Fg'. apply Rle_trans with (2 := HN g' Fg').
      rewrite Ek. unfold y. right.
      replace (x0 + 2 * x1 - (x0 + x1)) with x1 by ring.
      replace (x0 - (x0 + x1)) with (- x1) by ring. now rewrite Rabs_Ropp. }
    generalize (HU _ Nf). rewrite Ek. intros K. apply Nz1. lra.
- (* ulp(x0) >= 2: x0 is a multiple of 2 *)
  set (m := Ztrunc (scaled_mantissa radix2 fexp x0)).
  assert (E : x0 = IZR (m * Zpower radix2 e)).
  { rewrite mult_IZR, IZR_Zpower by lia. exact F0. }
  assert (Ev : Z.even (Zpower radix2 e) = true).
  { replace e with (1 + (e - 1))%Z by ring. rewrite Zpower_plus by lia.
    rewrite Z.even_mul. reflexivity. }
  rewrite E, Zfloor_IZR, Z.even_mul, Ev, orb_true_r. reflexivity.
Qed.

Lemma even_int_value :
  forall x0 x1, normalized_2 emin prec x0 x1 -> IZR (Zfloor x0) = x0 ->
  x0 + IZR (ZnearestE x1) = IZR (ZnearestE (x0 + x1)).
Proof.
intros x0 x1 Hn Hi.
destruct (Req_dec (x1 - IZR (Zfloor x1)) (/ 2)) as [T|T].
- rewrite (shift_nearest_even_tie x0 x1 Hi (tie_lead_even x0 x1 Hn Hi T) T), plus_IZR, Hi.
  reflexivity.
- rewrite (shift_nearest _ (fun x => negb (Z.even x)) x0 x1 Hi T), plus_IZR, Hi. reflexivity.
Qed.

(* x0 an integer, k between floor(x1) and ceil(x1): |k| <= |x0|. *)
Lemma int_tail_le :
  forall x0 x1 k, normalized_2 emin prec x0 x1 -> IZR (Zfloor x0) = x0 ->
  (Zfloor x1 <= k <= Zceil x1)%Z -> Rabs (IZR k) <= Rabs x0.
Proof.
intros x0 x1 k Hn Hi Hk.
assert (T := normalized_2_tail_rel emin prec x0 x1 Hn).
assert (U : u prec <= 1) by (unfold u; change 1 with (bpow radix2 0); apply bpow_le; lia).
assert (U0 : 0 <= u prec) by apply bpow_ge_0.
assert (T' : Rabs x1 <= Rabs x0).
{ apply Rle_trans with (1 := T). generalize (Rabs_pos x0). nra. }
apply Rabs_le_inv in T'.
assert (En : IZR (Z.abs (Zfloor x0)) = Rabs x0) by (rewrite abs_IZR, Hi; reflexivity).
rewrite <- En. apply Rabs_le. rewrite <- opp_IZR. split; apply IZR_le.
- apply Z.le_trans with (Zfloor x1); [|lia]. apply Zfloor_lub. rewrite opp_IZR, En. lra.
- apply Z.le_trans with (Zceil x1); [lia|]. apply Zceil_glb. rewrite En. lra.
Qed.

(* The sum x0 + k does not overflow, in a wide format. *)
Lemma int_range :
  (2 * prec < emax)%Z ->
  forall (x0 x1 : float) k, normalized_2 emin prec (b2r x0) (b2r x1) ->
  IZR (Zfloor (b2r x0)) = b2r x0 ->
  (Zfloor (b2r x1) <= k <= Zceil (b2r x1))%Z -> inrange (rnd (b2r x0 + IZR k)).
Proof.
intros Hw x0 x1 k Hn Hi Hk.
assert (F1 : format (b2r x1)) by apply Hn.
destruct (Rlt_or_le (Rabs (b2r x1)) (bpow radix2 (prec - 1))) as [L|L].
- apply (rnd_below_mid prec emax).
  assert (B := between_small (b2r x1) k L Hk).
  assert (O := b2r_le_Omega prec emax x0).
  assert (P : bpow radix2 (prec - 1) < / 2 * bpow radix2 (emax - prec)).
  { rewrite (half_U prec emax). apply bpow_lt. lia. }
  apply Rle_lt_trans with (Rabs (b2r x0) + Rabs (IZR k)). apply Rabs_triang. lra.
- rewrite (between_large (b2r x1) k F1 L Hk).
  assert (E : rnd (b2r x0 + b2r x1) = b2r x0) by (symmetry; apply Hn).
  rewrite E. apply b2r_inrange.
Qed.

Lemma normalized_nonneg :
  forall x0 x1, normalized_2 emin prec x0 x1 -> 0 <= x0 -> 0 <= x0 + x1.
Proof.
intros x0 x1 Hn P. destruct (Req_dec x0 0) as [Z|Z].
- rewrite (normalized_2_zero emin prec x0 x1 Hn Z), Z. lra.
- generalize (normalized_2_pos emin prec x0 x1 Hn ltac:(lra)). lra.
Qed.

(* The same for trunc, in every format: the result is between 0 and x. *)
Lemma trunc_range_pos :
  forall (x0 x1 : float), normalized_2 emin prec (b2r x0) (b2r x1) ->
  IZR (Zfloor (b2r x0)) = b2r x0 -> 0 <= b2r x0 ->
  inrange (rnd (b2r x0 + IZR (Zfloor (b2r x1)))).
Proof.
intros x0 x1 N Hi P.
assert (B := int_tail_le _ _ (Zfloor (b2r x1)) N Hi (conj (Z.le_refl _) (floor_le_ceil _))).
rewrite (Rabs_pos_eq (b2r x0)) in B by exact P.
apply Rabs_le_inv in B.
assert (L1 : rnd 0 <= rnd (b2r x0 + IZR (Zfloor (b2r x1)))).
{ apply round_le; auto with typeclass_instances. lra. }
rewrite round_0 in L1 by auto with typeclass_instances.
assert (L2 : rnd (b2r x0 + IZR (Zfloor (b2r x1))) <= rnd (b2r x0 + b2r x1)).
{ apply round_le; auto with typeclass_instances. generalize (Zfloor_lb (b2r x1)). lra. }
assert (E : rnd (b2r x0 + b2r x1) = b2r x0) by (symmetry; apply N).
rewrite E in L2.
apply (le_Omega_inrange prec emax). rewrite Rabs_pos_eq by exact L1.
apply Rle_trans with (1 := L2). generalize (b2r_le_Omega prec emax x0).
rewrite Rabs_pos_eq by exact P. lra.
Qed.

Lemma trunc_range_neg :
  forall (x0 x1 : float), normalized_2 emin prec (b2r x0) (b2r x1) ->
  IZR (Zfloor (b2r x0)) = b2r x0 -> b2r x0 < 0 ->
  inrange (rnd (b2r x0 + IZR (Zceil (b2r x1)))).
Proof.
intros x0 x1 N Hi P.
assert (B := int_tail_le _ _ (Zceil (b2r x1)) N Hi (conj (floor_le_ceil _) (Z.le_refl _))).
rewrite (Rabs_left (b2r x0)) in B by exact P.
apply Rabs_le_inv in B.
assert (L1 : rnd (b2r x0 + IZR (Zceil (b2r x1))) <= rnd 0).
{ apply round_le; auto with typeclass_instances. lra. }
rewrite round_0 in L1 by auto with typeclass_instances.
assert (L2 : rnd (b2r x0 + b2r x1) <= rnd (b2r x0 + IZR (Zceil (b2r x1)))).
{ apply round_le; auto with typeclass_instances. generalize (Zceil_ub (b2r x1)). lra. }
assert (E : rnd (b2r x0 + b2r x1) = b2r x0) by (symmetry; apply N).
rewrite E in L2.
apply (le_Omega_inrange prec emax). rewrite Rabs_left1 by exact L1.
generalize (b2r_le_Omega prec emax x0). rewrite Rabs_left by exact P. lra.
Qed.

(** ** The common end of the five roundings *)

(* The last steps of the five kernels: Fast2Sum(a, b), selected when the test t says that x0
   is finite, and (x0, x1) as it is otherwise. *)
Lemma finish :
  forall (g : R -> Z) (x0 x1 a b s e : float) (t : bool),
  canonical_2 x0 x1 ->
  t = is_finite prec emax x0 ->
  IeeeModel.fast_two_sum prec emax nan_plus nan_minus a b = (s, e) ->
  (fin x0 -> fin a /\ fin b /\ Rabs (b2r b) <= Rabs (b2r a) /\
             inrange (rnd (b2r a + b2r b)) /\ b2r a + b2r b = IZR (g (b2r x0 + b2r x1))) ->
  canonical_2 (if t then s else x0) (if t then e else x1) /\
  xv2 (if t then s else x0) (if t then e else x1) = xint g (xv2 x0 x1).
Proof.
intros g x0 x1 a b s e t C Ht Ef H.
destruct (canonical_cases prec emax x0 x1 C)
  as [[F0 [F1 [N [_ [_ E]]]]]|[[s0 [s1 [Ex0 [Ex1 [_ [_ E]]]]]]|[N0 [N1 [_ [_ E]]]]]].
- rewrite F0 in Ht. subst t.
  destruct (H F0) as [Fa [Fb [Hab [Hr Hv]]]].
  assert (Fs : fin s).
  { unfold IeeeModel.fast_two_sum in Ef. cbv zeta in Ef. injection Ef as Es _. rewrite <- Es.
    destruct (add_spec prec emax nan_plus a b Fa Fb) as [[_ A] _]. exact (A Hr). }
  generalize (fast_two_sum_ieee_correct prec emax prec_gt_0_ prec_lt_emax_ nan_plus nan_minus Hp2
                a b Fa Fb Hab).
  rewrite Ef. intros K. destruct (K Fs) as [Fe [_ [Vse Ns]]].
  split.
  + left. split; [exact Fs|split; [exact Fe|exact Ns]].
  + rewrite E. unfold xval_2. rewrite Fs. cbn [xint]. f_equal. rewrite Vse. exact Hv.
- rewrite Ex0 in Ht. simpl in Ht. subst t. cbv iota. split. exact C. rewrite E. reflexivity.
- rewrite (nan_not_finite prec emax x0 N0) in Ht. subst t. cbv iota.
  split. exact C. rewrite E. reflexivity.
Qed.

(* x0 an integer: a = x0 and b a limb of integer value k between floor(x1) and ceil(x1). *)
Lemma int_case :
  forall (g : R -> Z) (x0 x1 b : float) (k : Z),
  fin x0 -> fin b -> normalized_2 emin prec (b2r x0) (b2r x1) -> IZR (Zfloor (b2r x0)) = b2r x0 ->
  b2r b = IZR k -> (Zfloor (b2r x1) <= k <= Zceil (b2r x1))%Z ->
  inrange (rnd (b2r x0 + IZR k)) ->
  b2r x0 + IZR k = IZR (g (b2r x0 + b2r x1)) ->
  fin x0 /\ fin b /\ Rabs (b2r b) <= Rabs (b2r x0) /\ inrange (rnd (b2r x0 + b2r b)) /\
  b2r x0 + b2r b = IZR (g (b2r x0 + b2r x1)).
Proof.
intros g x0 x1 b k F0 Fb N I Vb Hk Hr Hv. rewrite Vb.
split; [exact F0|split; [exact Fb|split; [|split; [exact Hr|exact Hv]]]].
exact (int_tail_le _ _ k N I Hk).
Qed.

(* x0 not an integer: a is the one-limb result and b = +0. *)
Lemma nonint_case :
  forall (g : R -> Z) (x0 x1 a : float),
  fin a -> b2r a = IZR (g (b2r x0 + b2r x1)) ->
  fin a /\ fin pzero /\ Rabs (b2r pzero) <= Rabs (b2r a) /\ inrange (rnd (b2r a + b2r pzero)) /\
  b2r a + b2r pzero = IZR (g (b2r x0 + b2r x1)).
Proof.
intros g x0 x1 a Fa Va. change (b2r pzero) with 0.
assert (Fa' := b2r_format prec emax a).
rewrite Rplus_0_r, Rabs_R0. rewrite round_generic by (auto with typeclass_instances).
split; [exact Fa|split; [reflexivity|split; [apply Rabs_pos|split; [apply b2r_inrange|exact Va]]]].
Qed.

(* The test of round_even_2 and round_away_2: d0 = x0 - round(x0) is not a NaN exactly when
   x0 is finite. *)
Lemma nearest_test :
  forall (K : float -> float) (x0 x1 : float), canonical_2 x0 x1 ->
  (forall s, K (B754_infinity prec emax s) = B754_infinity prec emax s) ->
  (fin x0 -> fin (sub x0 (K x0))) ->
  feq (sub x0 (K x0)) (sub x0 (K x0)) = is_finite prec emax x0.
Proof.
intros K x0 x1 C Hinf Hfin. rewrite (eq_self prec emax).
destruct (canonical_cases prec emax x0 x1 C) as [[F0 _]|[[s0 [s1 [Ex0 _]]]|[N0 _]]].
- rewrite F0, (finite_not_nan prec emax _ (Hfin F0)). reflexivity.
- subst x0. rewrite Hinf, sub_inf_same. reflexivity.
- rewrite (nan_not_finite prec emax x0 N0), (sub_nan_l x0 _ N0). reflexivity.
Qed.

(* The leading result of round_even_2 and round_away_2 where x0 is not an integer. *)
Lemma nearest_lead :
  forall (c : Z -> bool) (x0 x1 q0 : float),
  fin x0 -> fin x1 -> normalized_2 emin prec (b2r x0) (b2r x1) ->
  fin q0 -> b2r q0 = IZR (Znearest c (b2r x0)) -> IZR (Zfloor (b2r x0)) <> b2r x0 ->
  let d0 := sub x0 q0 in
  let y0 := if feq (fabs d0) half
            then (if flt pzero x1 then add x0 half else if flt x1 pzero then sub x0 half else q0)
            else q0 in
  fin y0 /\ b2r y0 = IZR (Znearest c (b2r x0 + b2r x1)).
Proof.
intros c x0 x1 q0 F0 F1 N Fq Vq Hi. cbv zeta.
destruct (lead_diff c x0 q0 F0 Fq Vq) as [Fd Vd].
destruct half_spec as [Fh Vh].
assert (Fad : fin (fabs (sub x0 q0))) by (rewrite (abs_finite prec emax nan_abs); exact Fd).
rewrite (eq_finite prec emax _ half Fad Fh), (abs_val prec emax nan_abs), Vd, Vh.
destruct (Req_bool_spec (Rabs (b2r x0 - IZR (Znearest c (b2r x0)))) (/ 2)) as [H|H].
- (* x0 is halfway between two integers: the sign of x1 decides *)
  rewrite (lt_finite prec emax pzero x1 eq_refl F1), (lt_finite prec emax x1 pzero F1 eq_refl).
  change (b2r pzero) with 0.
  destruct (half_int _ _ H) as [M [EM1 EM2]].
  assert (F0' : format (b2r x0)) by apply N.
  assert (He := nonint_cexp _ F0' Hi).
  assert (T := tail_le _ _ N (nonint_nonzero _ Hi)).
  assert (Q : Rabs (b2r x1) <= / 4).
  { apply Rle_trans with (1 := T).
    assert (B : bpow radix2 (cexp radix2 fexp (b2r x0)) <= bpow radix2 (-1))
      by (apply bpow_le; lia).
    rewrite pow2_m1 in B. lra. }
  apply Rabs_le_inv in Q.
  assert (Sm := nonint_small _ F0' Hi).
  assert (PP := pow_prec_half).
  assert (Ax : Rabs (b2r x0 + / 2) <= bpow radix2 prec /\ Rabs (b2r x0 - / 2) <= bpow radix2 prec).
  { split; apply Rle_trans with (Rabs (b2r x0) + / 2).
    - apply Rle_trans with (Rabs (b2r x0) + Rabs (/ 2)). apply Rabs_triang.
      rewrite (Rabs_pos_eq (/ 2)) by lra. lra.
    - lra.
    - unfold Rminus. apply Rle_trans with (Rabs (b2r x0) + Rabs (- / 2)). apply Rabs_triang.
      rewrite Rabs_Ropp, (Rabs_pos_eq (/ 2)) by lra. lra.
    - lra. }
  destruct (Rlt_bool_spec 0 (b2r x1)) as [P1|P1].
  + (* x1 > 0: x0 + 1/2 *)
    assert (A : fin (add x0 half) /\ b2r (add x0 half) = b2r x0 + / 2).
    { apply add_exact; [exact F0|exact Fh| | |].
      - now rewrite Vh.
      - rewrite EM1. apply int_format. rewrite <- EM1. apply Ax.
      - apply small_inrange. apply Ax. }
    destruct A as [Fa Va].
    split. exact Fa. rewrite Va, EM1. f_equal. symmetry. apply Znearest_imp.
    rewrite <- EM1. apply Rabs_lt. split; lra.
  + destruct (Rlt_bool_spec (b2r x1) 0) as [N1|N1].
    * (* x1 < 0: x0 - 1/2 *)
      assert (A : fin (sub x0 half) /\ b2r (sub x0 half) = b2r x0 - / 2).
      { apply sub_exact; [exact F0|exact Fh| | |].
        - now rewrite Vh.
        - rewrite EM2. apply int_format. rewrite <- EM2. apply Ax.
        - apply small_inrange. apply Ax. }
      destruct A as [Fa Va].
      split. exact Fa. rewrite Va, EM2. f_equal. symmetry. apply Znearest_imp.
      rewrite <- EM2. apply Rabs_lt. split; lra.
    * (* x1 = 0 *)
      assert (Z1 : b2r x1 = 0) by lra.
      split. exact Fq. rewrite Vq, Z1, Rplus_0_r. reflexivity.
- (* otherwise the integer nearest x0 *)
  split. exact Fq. rewrite Vq. f_equal. symmetry. now apply nonhalf_nearest.
Qed.

(* The second limb of round_away_2 where x0 is an integer: the integer nearest x1, a tie going
   toward the sign of x0. *)
Lemma away_tail :
  forall (x0 x1 a1 : float),
  fin x0 -> fin x1 -> normalized_2 emin prec (b2r x0) (b2r x1) -> IZR (Zfloor (b2r x0)) = b2r x0 ->
  fin a1 -> b2r a1 = IZR (ZnearestA (b2r x1)) ->
  let d1 := sub x1 a1 in
  let b1 := add x1 d1 in
  let y1 := if flt pzero x0 then (if flt a1 b1 then b1 else a1)
            else (if flt a1 b1 then a1 else b1) in
  let r1 := if feq (fabs d1) half then y1 else a1 in
  exists k : Z, fin r1 /\ b2r r1 = IZR k /\ (Zfloor (b2r x1) <= k <= Zceil (b2r x1))%Z /\
    b2r x0 + IZR k = IZR (ZnearestA (b2r x0 + b2r x1)).
Proof.
intros x0 x1 a1 F0 F1 N Hi Fa Va. cbv zeta.
destruct (lead_diff _ x1 a1 F1 Fa Va) as [Fd Vd].
destruct half_spec as [Fh Vh].
assert (Fad : fin (fabs (sub x1 a1))) by (rewrite (abs_finite prec emax nan_abs); exact Fd).
rewrite (eq_finite prec emax _ half Fad Fh), (abs_val prec emax nan_abs), Vd, Vh.
set (fl := Zfloor (b2r x1)) in *. set (ce := Zceil (b2r x1)) in *.
set (na := ZnearestA (b2r x1)) in *.
assert (Bna : (fl <= na <= ce)%Z) by apply nearest_between.
assert (Dna : na = fl \/ na = ce) by apply Znearest_DN_or_UP.
destruct (Req_bool_spec (Rabs (b2r x1 - IZR na)) (/ 2)) as [T|T].
- (* x1 is halfway between two integers *)
  assert (Tie : b2r x1 - IZR fl = / 2) by exact (tie_of_dist _ _ Dna T).
  assert (Ni : IZR fl <> b2r x1) by lra.
  assert (Ce : ce = (fl + 1)%Z) by exact (Zceil_floor_neq _ Ni).
  assert (Sm := nonint_small _ (b2r_format prec emax x1) Ni).
  assert (PP := pow_prec_half).
  (* b1 = x1 + (x1 - a1), the other neighbour of x1 *)
  assert (Eb : b2r x1 + (b2r x1 - IZR na) = IZR (fl + ce - na)).
  { rewrite minus_IZR, Ce, 2!plus_IZR. lra. }
  assert (Bb : Rabs (IZR (fl + ce - na)) <= bpow radix2 prec).
  { rewrite <- Eb. apply Rle_trans with (Rabs (b2r x1) + Rabs (b2r x1 - IZR na)).
    apply Rabs_triang. rewrite T. lra. }
  assert (A : fin (add x1 (sub x1 a1)) /\ b2r (add x1 (sub x1 a1)) = IZR (fl + ce - na)).
  { apply add_exact; [exact F1|exact Fd| | |].
    - rewrite Vd. exact Eb.
    - now apply int_format.
    - now apply small_inrange. }
  destruct A as [Fb Vb].
  rewrite (lt_finite prec emax a1 _ Fa Fb), Va, Vb.
  rewrite (lt_finite prec emax pzero x0 eq_refl F0). change (b2r pzero) with 0.
  (* x0 is not zero, and x = x0 + x1 has its sign *)
  assert (Z0 : b2r x0 <> 0).
  { intros Z. generalize (normalized_2_zero emin prec _ _ N Z). intros Z1.
    unfold fl in Tie. rewrite Z1, Zfloor_IZR in Tie. lra. }
  destruct (Rlt_bool_spec 0 (b2r x0)) as [P|P].
  + assert (Pos := normalized_2_pos emin prec _ _ N P).
    assert (V : b2r x0 + IZR ce = IZR (ZnearestA (b2r x0 + b2r x1))).
    { rewrite (nearest_away_tie_pos _ _ Hi Tie Pos), plus_IZR, Hi. reflexivity. }
    destruct Dna as [E|E]; rewrite E.
    * rewrite Rlt_bool_true by (apply IZR_lt; lia).
      exists ce. split. exact Fb. split. rewrite Vb, E. f_equal. ring. split. lia. exact V.
    * rewrite Rlt_bool_false by (apply IZR_le; lia).
      exists ce. split. exact Fa. split. rewrite Va, E. reflexivity. split. lia. exact V.
  + assert (Neg := normalized_2_neg emin prec _ _ N ltac:(lra)).
    assert (V : b2r x0 + IZR fl = IZR (ZnearestA (b2r x0 + b2r x1))).
    { rewrite (nearest_away_tie_neg _ _ Hi Tie Neg), plus_IZR, Hi. reflexivity. }
    destruct Dna as [E|E]; rewrite E.
    * rewrite Rlt_bool_true by (apply IZR_lt; lia).
      exists fl. split. exact Fa. split. rewrite Va, E. reflexivity. split. lia. exact V.
    * rewrite Rlt_bool_false by (apply IZR_le; lia).
      exists fl. split. exact Fb. split. rewrite Vb, E. f_equal. lia. split. lia. exact V.
- (* otherwise the integer nearest x1 *)
  exists na. split. exact Fa. split. exact Va. split. exact Bna.
  assert (NT : b2r x1 - IZR fl <> / 2) by (intros Tie; apply T; exact (dist_of_tie _ _ Tie Dna)).
  rewrite (shift_nearest _ (Z.leb 0) _ _ Hi NT), plus_IZR, Hi. reflexivity.
Qed.

(** ** The seven kernels *)

Ltac split_f2s :=
  match goal with |- context [IeeeModel.fast_two_sum ?p ?q ?n1 ?n2 ?a ?b] =>
    let s := fresh "s" in let e := fresh "e" in let Ef := fresh "Ef" in
    destruct (IeeeModel.fast_two_sum p q n1 n2 a b) as [s e] eqn:Ef
  end;
  cbv beta iota.

Lemma floor_2_ok :
  (2 * prec < emax)%Z ->
  forall x0 x1 : float, canonical_2 x0 x1 ->
  let '(z0, z1) := IeeeModel.floor_2 prec emax nan_plus nan_minus nan_opp nan_abs x0 x1 in
  canonical_2 z0 z1 /\ xv2 z0 z1 = xint Zfloor (xv2 x0 x1).
Proof.
intros Hw x0 x1 C. unfold IeeeModel.floor_2. cbv zeta. split_f2s.
apply (finish _ x0 x1 _ _ s e _ C (lt_abs_pinf prec emax nan_abs x0) Ef).
intros F0. destruct (canonical_fin x0 x1 C F0) as [F1 N].
destruct (one_finite _ _ floor_1_kernel x0 F0) as [Fr0 Vr0].
destruct (one_finite _ _ floor_1_kernel x1 F1) as [Fr1 Vr1].
rewrite (eq_finite prec emax _ x0 Fr0 F0), Vr0.
destruct (Req_bool_spec (IZR (Zfloor (b2r x0))) (b2r x0)) as [Hi|Hi]; cbv iota.
- assert (Hk : (Zfloor (b2r x1) <= Zfloor (b2r x1) <= Zceil (b2r x1))%Z)
    by (split; [lia|apply floor_le_ceil]).
  apply (int_case _ x0 x1 _ _ F0 Fr1 N Hi Vr1 Hk (int_range Hw x0 x1 _ N Hi Hk)).
  rewrite (shift_floor _ _ Hi), plus_IZR, Hi. reflexivity.
- apply (nonint_case _ x0 x1 _ Fr0). rewrite Vr0. f_equal. symmetry.
  exact (proj1 (nonint_floor _ _ N Hi)).
Qed.

Lemma ceil_2_ok :
  (2 * prec < emax)%Z ->
  forall x0 x1 : float, canonical_2 x0 x1 ->
  let '(z0, z1) := IeeeModel.ceil_2 prec emax nan_plus nan_minus nan_opp nan_abs x0 x1 in
  canonical_2 z0 z1 /\ xv2 z0 z1 = xint Zceil (xv2 x0 x1).
Proof.
intros Hw x0 x1 C. unfold IeeeModel.ceil_2. cbv zeta. split_f2s.
apply (finish _ x0 x1 _ _ s e _ C (lt_abs_pinf prec emax nan_abs x0) Ef).
intros F0. destruct (canonical_fin x0 x1 C F0) as [F1 N].
destruct (one_finite _ _ ceil_1_kernel x0 F0) as [Fr0 Vr0].
destruct (one_finite _ _ ceil_1_kernel x1 F1) as [Fr1 Vr1].
rewrite (eq_finite prec emax _ x0 Fr0 F0), Vr0.
destruct (Req_bool_spec (IZR (Zceil (b2r x0))) (b2r x0)) as [Hi|Hi]; cbv iota.
- assert (Hi' : IZR (Zfloor (b2r x0)) = b2r x0) by exact (int_any _ _ Hi).
  assert (Hk : (Zfloor (b2r x1) <= Zceil (b2r x1) <= Zceil (b2r x1))%Z)
    by (split; [apply floor_le_ceil|lia]).
  apply (int_case _ x0 x1 _ _ F0 Fr1 N Hi' Vr1 Hk (int_range Hw x0 x1 _ N Hi' Hk)).
  rewrite (shift_ceil _ _ Hi'), plus_IZR, Hi'. reflexivity.
- assert (Hi' : IZR (Zfloor (b2r x0)) <> b2r x0).
  { intros H. apply Hi. exact (int_rnd Zceil _ H). }
  apply (nonint_case _ x0 x1 _ Fr0). rewrite Vr0. f_equal. symmetry.
  exact (proj2 (nonint_floor _ _ N Hi')).
Qed.

Lemma trunc_2_ok :
  forall x0 x1 : float, canonical_2 x0 x1 ->
  let '(z0, z1) := IeeeModel.trunc_2 prec emax nan_plus nan_minus nan_opp nan_abs x0 x1 in
  canonical_2 z0 z1 /\ xv2 z0 z1 = xint Ztrunc (xv2 x0 x1).
Proof.
intros x0 x1 C. unfold IeeeModel.trunc_2. cbv zeta. split_f2s.
apply (finish _ x0 x1 _ _ s e _ C (lt_abs_pinf prec emax nan_abs x0) Ef).
intros F0. destruct (canonical_fin x0 x1 C F0) as [F1 N].
destruct (one_finite _ _ trunc_1_kernel x0 F0) as [Fr0 Vr0].
rewrite (eq_finite prec emax _ x0 Fr0 F0), Vr0.
destruct (Req_bool_spec (IZR (Ztrunc (b2r x0))) (b2r x0)) as [Hi|Hi]; cbv iota.
- assert (Hi' : IZR (Zfloor (b2r x0)) = b2r x0) by exact (int_any _ _ Hi).
  rewrite (lt_finite prec emax x0 pzero F0 eq_refl). change (b2r pzero) with 0.
  destruct (Rlt_bool_spec (b2r x0) 0) as [L|L]; cbv iota.
  + (* x0 < 0: x0 + ceil(x1) *)
    destruct (one_finite _ _ ceil_1_kernel x1 F1) as [Fr1 Vr1].
    assert (Hk : (Zfloor (b2r x1) <= Zceil (b2r x1) <= Zceil (b2r x1))%Z)
      by (split; [apply floor_le_ceil|lia]).
    apply (int_case _ x0 x1 _ _ F0 Fr1 N Hi' Vr1 Hk (trunc_range_neg x0 x1 N Hi' L)).
    assert (Q := normalized_2_neg emin prec _ _ N L).
    rewrite Ztrunc_ceil by lra. rewrite (shift_ceil _ _ Hi'), plus_IZR, Hi'. reflexivity.
  + (* x0 >= 0: x0 + floor(x1) *)
    destruct (one_finite _ _ floor_1_kernel x1 F1) as [Fr1 Vr1].
    assert (Hk : (Zfloor (b2r x1) <= Zfloor (b2r x1) <= Zceil (b2r x1))%Z)
      by (split; [lia|apply floor_le_ceil]).
    apply (int_case _ x0 x1 _ _ F0 Fr1 N Hi' Vr1 Hk (trunc_range_pos x0 x1 N Hi' L)).
    assert (Q := normalized_nonneg _ _ N L).
    rewrite Ztrunc_floor by exact Q. rewrite (shift_floor _ _ Hi'), plus_IZR, Hi'. reflexivity.
- assert (Hi' : IZR (Zfloor (b2r x0)) <> b2r x0).
  { intros H. apply Hi. exact (int_rnd Ztrunc _ H). }
  apply (nonint_case _ x0 x1 _ Fr0). rewrite Vr0. f_equal. symmetry.
  exact (nonint_trunc _ _ N Hi').
Qed.

Lemma round_even_2_ok :
  (2 * prec < emax)%Z ->
  forall x0 x1 : float, canonical_2 x0 x1 ->
  let '(z0, z1) := IeeeModel.round_even_2 prec emax nan_plus nan_minus nan_opp nan_abs x0 x1 in
  canonical_2 z0 z1 /\ xv2 z0 z1 = xint ZnearestE (xv2 x0 x1).
Proof.
intros Hw x0 x1 C. unfold IeeeModel.round_even_2. cbv zeta. split_f2s.
assert (Ht : feq (sub x0 (round_even_1 x0)) (sub x0 (round_even_1 x0)) = is_finite prec emax x0).
{ apply (nearest_test round_even_1 x0 x1 C (one_inf _ _ round_even_1_kernel)).
  intros F0. destruct (one_finite _ _ round_even_1_kernel x0 F0) as [Fq Vq].
  exact (proj1 (lead_diff _ x0 _ F0 Fq Vq)). }
apply (finish _ x0 x1 _ _ s e _ C Ht Ef).
intros F0. destruct (canonical_fin x0 x1 C F0) as [F1 N].
destruct (one_finite _ _ round_even_1_kernel x0 F0) as [Fq0 Vq0].
destruct (lead_diff _ x0 _ F0 Fq0 Vq0) as [Fd0 Vd0].
rewrite (eq_finite prec emax _ pzero Fd0 eq_refl), Vd0. change (b2r pzero) with 0.
destruct (Req_bool_spec (b2r x0 - IZR (ZnearestE (b2r x0))) 0) as [Hi|Hi]; cbv iota.
- (* x0 is an integer *)
  assert (Hi' : IZR (Zfloor (b2r x0)) = b2r x0) by (apply (int_any (ZnearestE (b2r x0))); lra).
  destruct (one_finite _ _ round_even_1_kernel x1 F1) as [Fq1 Vq1].
  assert (Hk := nearest_between (fun x => negb (Z.even x)) (b2r x1)).
  apply (int_case _ x0 x1 _ _ F0 Fq1 N Hi' Vq1 Hk (int_range Hw x0 x1 _ N Hi' Hk)).
  exact (even_int_value _ _ N Hi').
- (* x0 is not an integer *)
  assert (Hi' : IZR (Zfloor (b2r x0)) <> b2r x0).
  { intros H. apply Hi. rewrite (int_rnd ZnearestE _ H). ring. }
  destruct (nearest_lead _ x0 x1 _ F0 F1 N Fq0 Vq0 Hi') as [Fy Vy].
  exact (nonint_case _ x0 x1 _ Fy Vy).
Qed.

Lemma round_away_2_ok :
  (2 * prec < emax)%Z ->
  forall x0 x1 : float, canonical_2 x0 x1 ->
  let '(z0, z1) :=
    IeeeModel.round_away_2 prec emax nan_plus nan_minus nan_opp nan_abs nan_fma x0 x1 in
  canonical_2 z0 z1 /\ xv2 z0 z1 = xint ZnearestA (xv2 x0 x1).
Proof.
intros Hw x0 x1 C. unfold IeeeModel.round_away_2. cbv zeta. split_f2s.
assert (Ht : feq (sub x0 (round_away_1 x0)) (sub x0 (round_away_1 x0)) = is_finite prec emax x0).
{ apply (nearest_test round_away_1 x0 x1 C (one_inf _ _ round_away_1_kernel)).
  intros F0. destruct (one_finite _ _ round_away_1_kernel x0 F0) as [Fq Vq].
  exact (proj1 (lead_diff _ x0 _ F0 Fq Vq)). }
apply (finish _ x0 x1 _ _ s e _ C Ht Ef).
intros F0. destruct (canonical_fin x0 x1 C F0) as [F1 N].
destruct (one_finite _ _ round_away_1_kernel x0 F0) as [Fq0 Vq0].
destruct (lead_diff _ x0 _ F0 Fq0 Vq0) as [Fd0 Vd0].
rewrite (eq_finite prec emax _ pzero Fd0 eq_refl), Vd0. change (b2r pzero) with 0.
destruct (Req_bool_spec (b2r x0 - IZR (ZnearestA (b2r x0))) 0) as [Hi|Hi]; cbv iota.
- (* x0 is an integer *)
  assert (Hi' : IZR (Zfloor (b2r x0)) = b2r x0) by (apply (int_any (ZnearestA (b2r x0))); lra).
  destruct (one_finite _ _ round_away_1_kernel x1 F1) as [Fa1 Va1].
  destruct (away_tail x0 x1 _ F0 F1 N Hi' Fa1 Va1) as [k [Fr [Vr [Hk Vk]]]].
  exact (int_case _ x0 x1 _ k F0 Fr N Hi' Vr Hk (int_range Hw x0 x1 k N Hi' Hk) Vk).
- (* x0 is not an integer *)
  assert (Hi' : IZR (Zfloor (b2r x0)) <> b2r x0).
  { intros H. apply Hi. rewrite (int_rnd ZnearestA _ H). ring. }
  destruct (nearest_lead _ x0 x1 _ F0 F1 N Fq0 Vq0 Hi') as [Fy Vy].
  exact (nonint_case _ x0 x1 _ Fy Vy).
Qed.

Lemma min_2_2_ok :
  (1 <= prec)%Z ->
  forall x0 x1 y0 y1 : float, canonical_2 x0 x1 -> canonical_2 y0 y1 ->
  let '(z0, z1) := IeeeModel.min_2_2 prec emax x0 x1 y0 y1 in
  canonical_2 z0 z1 /\ xv2 z0 z1 = xminimum (xv2 x0 x1) (xv2 y0 y1).
Proof.
intros Hp1 x0 x1 y0 y1 Cx Cy. unfold IeeeModel.min_2_2. cbv beta iota zeta.
rewrite (lt_2_2_ext prec emax Hp1 y0 y1 x0 x1 Cy Cx), (eq_self prec emax y0), negb_involutive.
rewrite <- (xminimum_sel _ _ _ (canonical_nan y0 y1 Cy)).
destruct (xlt (xv2 y0 y1) (xv2 x0 x1) || is_nan prec emax y0); split; auto.
Qed.

Lemma max_2_2_ok :
  (1 <= prec)%Z ->
  forall x0 x1 y0 y1 : float, canonical_2 x0 x1 -> canonical_2 y0 y1 ->
  let '(z0, z1) := IeeeModel.max_2_2 prec emax x0 x1 y0 y1 in
  canonical_2 z0 z1 /\ xv2 z0 z1 = xmaximum (xv2 x0 x1) (xv2 y0 y1).
Proof.
intros Hp1 x0 x1 y0 y1 Cx Cy. unfold IeeeModel.max_2_2. cbv beta iota zeta.
rewrite (lt_2_2_ext prec emax Hp1 x0 x1 y0 y1 Cx Cy), (eq_self prec emax y0), negb_involutive.
rewrite <- (xmaximum_sel _ _ _ (canonical_nan y0 y1 Cy)).
destruct (xlt (xv2 x0 x1) (xv2 y0 y1) || is_nan prec emax y0); split; auto.
Qed.

End IeeeExactTwo.

(** * The statements of proofs/gen/IeeeStatements.v *)

Theorem floor_2_correct : floor_2_spec.
Proof.
intros prec emax Hp He nan_plus nan_minus nan_opp nan_abs Hp2 x0 x1 C Hw.
exact (floor_2_ok IeeeExactOne.floor_1_correct prec emax nan_plus nan_minus nan_opp nan_abs Hp2
         Hw x0 x1 C).
Qed.

Theorem ceil_2_correct : ceil_2_spec.
Proof.
intros prec emax Hp He nan_plus nan_minus nan_opp nan_abs Hp2 x0 x1 C Hw.
exact (ceil_2_ok IeeeExactOne.ceil_1_correct prec emax nan_plus nan_minus nan_opp nan_abs Hp2
         Hw x0 x1 C).
Qed.

Theorem trunc_2_correct : trunc_2_spec.
Proof.
intros prec emax Hp He nan_plus nan_minus nan_opp nan_abs Hp2 x0 x1 C.
exact (trunc_2_ok IeeeExactOne.floor_1_correct IeeeExactOne.ceil_1_correct
         IeeeExactOne.trunc_1_correct prec emax nan_plus nan_minus nan_opp nan_abs Hp2 x0 x1 C).
Qed.

Theorem round_even_2_correct : round_even_2_spec.
Proof.
intros prec emax Hp He nan_plus nan_minus nan_opp nan_abs Hp2 x0 x1 C Hw.
exact (round_even_2_ok IeeeExactOne.round_even_1_correct prec emax nan_plus nan_minus nan_opp
         nan_abs Hp2 Hw x0 x1 C).
Qed.

Theorem round_away_2_correct : round_away_2_spec.
Proof.
intros prec emax Hp He nan_plus nan_minus nan_opp nan_abs nan_fma Hp2 x0 x1 C Hw.
exact (round_away_2_ok IeeeExactOne.round_away_1_correct prec emax nan_plus nan_minus nan_opp
         nan_abs nan_fma Hp2 Hw x0 x1 C).
Qed.

Theorem min_2_2_correct : min_2_2_spec.
Proof.
intros prec emax Hp He Hp1 x0 x1 y0 y1 Cx Cy. exact (min_2_2_ok prec emax Hp1 x0 x1 y0 y1 Cx Cy).
Qed.

Theorem max_2_2_correct : max_2_2_spec.
Proof.
intros prec emax Hp He Hp1 x0 x1 y0 y1 Cx Cy. exact (max_2_2_ok prec emax Hp1 x0 x1 y0 y1 Cx Cy).
Qed.
