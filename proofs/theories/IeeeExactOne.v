(* The exact operations of one limb, in the IEEE model, on all values: the integer roundings
   floor_1, ceil_1, trunc_1, round_even_1 (to nearest, ties to even) and round_away_1 (to
   nearest, ties away from zero), and IEEE 754's minimum and maximum min_1_1 and max_1_1. The
   kernels are the generated models of proofs/gen/IeeeModel.v; the theorems K_correct at the end
   of the file establish their generated statements (proofs/gen/IeeeStatements.v): the output
   stands for the value of the operation, rounded to nearest in the format with overflow, which
   here is no rounding at all (every result is a number of the format, or the operand when that
   is an infinity or a NaN). For every precision from 2 on (the roundings) and from 1 on (min and
   max).

   What is proved, for the five roundings K with f their rounding of Flocq (floor_1 Zfloor,
   ceil_1 Zceil, trunc_1 Ztrunc, round_even_1 ZnearestE, round_away_1 ZnearestA), from
   precision 2 on and for every operand a (K_xval): the output stands for xint f (xval a),
   that is f (val a) for a finite a, and a itself for an infinity or a NaN. Hence (K_finite,
   K_is_finite, K_is_nan, K_inf): for a finite a the output is finite and its value is
   IZR (f (val a)); it is finite exactly when a is, a NaN exactly when a is, and the infinity
   of sign s exactly when a is; and (K_not_finite, any precision) for an a that is not finite
   the output is guard a. These facts are what the integer roundings of two limbs use of
   these kernels. For min_1_1 and max_1_1 (min_1_1_xval, max_1_1_xval): the output stands for
   xminimum (xval a) (xval b), xmaximum (xval a) (xval b). The other lemmas of the file are
   local (Local): a file that imports this one sees only these, xint_facts, xround_xval and
   the theorems K_correct.

   The algorithm of the roundings (J.-M. Muller et al., Handbook of Floating-Point Arithmetic,
   2nd ed., 2018, section 5.4: the sum with a constant whose numbers are the integers). Write
   x = val a, P = 2^(p-1) and N the integer nearest x, ties to even.

   - |x| >= P, an infinity or a NaN (the mask sm is false): the output is guard a, which stands
     for what a stands for. A number of the format at least 2^(p-1) in magnitude is an integer
     (its exponent is at least 0: format_large_int), and every rounding to an integer returns
     an integer as it is (xint_large).

   - |x| < P (sm is true): k is P with the sign of x (+P for either zero), so that x + k lies
     between P and 2P in magnitude, where the numbers of the format are the integers and
     rounding to nearest is Znearest (rnd_int); and since k is an even integer (p >= 2),
     rounding x + k to nearest, ties to even, is N + k (Znearest_shift_even). The difference
     r = (N + k) - k = N is exact (an integer of magnitude at most P: near_r_spec). Since
     |x - N| <= 1/2 (Flocq's Znearest_half), N - 1 <= floor(x) <= N and so on: floor_1 steps
     down by 1 where x < N (floor_near), ceil_1 up by 1 where N < x (ceil_near), trunc_1 by 1
     toward zero where |x| < |N| (trunc_near); round_away_1 computes e = x - N, exact
     (Sterbenz's lemma, or e = x: near_diff_format), and on a tie, |e| = 1/2, takes the other
     neighbor N + 2e of x when it is the larger in magnitude (away_tie); off a tie x is nearer
     N than any other integer and ZnearestA x = N (Flocq's Znearest_imp). Each step computes an
     integer of magnitude at most P + 1 < 2^p, exactly.

   min_1_1 and max_1_1 compare, test b for a NaN and select an operand, then guard it: a
   comparison is the comparison of what the limbs stand for (lt_xval, eq_xval), and the guard
   keeps what its operand stands for (xval_guard). *)
From Stdlib Require Import Reals ZArith Bool Lia Lra.
From Flocq Require Import Core Binary Sterbenz.
From Kairn.Gen Require Import Model Statements IeeeStatements.
From Kairn Require Import Format IeeeBridge IeeeVocabulary IeeeOps IeeeExt IeeeEntry.
From Kairn Require IeeeOperations.
From Kairn.Gen Require IeeeModel.
Open Scope R_scope.

(** * Extended real numbers *)

(* The selections of min_1_1 and max_1_1 on the values: b when it is a NaN or when the
   comparison holds, a otherwise. These are IEEE 754's minimum and maximum (IEEE 754-2019,
   9.6): a NaN when an operand is one. *)
Local Lemma select_min :
  forall u v : xreal, (if orb (xlt v u) (negb (xeq v v)) then v else u) = xminimum u v.
Proof.
intros [|su|ru] [|[|]|rv]; unfold xminimum; cbn [xlt xeq Bool.eqb negb orb andb];
  try rewrite (Req_bool_true rv rv eq_refl); cbn [negb orb]; rewrite ?Bool.orb_false_r;
  reflexivity.
Qed.

Local Lemma select_max :
  forall u v : xreal, (if orb (xlt u v) (negb (xeq v v)) then v else u) = xmaximum u v.
Proof.
intros [|su|ru] [|[|]|rv]; unfold xmaximum; cbn [xlt xeq Bool.eqb negb orb andb];
  try rewrite (Req_bool_true rv rv eq_refl); cbn [negb orb]; rewrite ?Bool.orb_false_r;
  reflexivity.
Qed.

(** * Rounding to an integer *)

Local Lemma Zfloor_shift : forall (x : R) (n : Z), Zfloor (x + IZR n) = (Zfloor x + n)%Z.
Proof.
intros x n. apply Zfloor_imp. rewrite !plus_IZR.
generalize (Zfloor_lb x) (Zfloor_ub x). intros L U. split; lra.
Qed.

Local Lemma Zceil_shift : forall (x : R) (n : Z), Zceil (x + IZR n) = (Zceil x + n)%Z.
Proof.
intros x n. unfold Zceil.
replace (- (x + IZR n)) with (- x + IZR (- n)) by (rewrite opp_IZR; ring).
rewrite Zfloor_shift. ring.
Qed.

(* Rounding to nearest, ties to even, commutes with the addition of an even integer. *)
Local Lemma Znearest_shift_even :
  forall (x : R) (n : Z), Z.even n = true ->
  Znearest tie_even (x + IZR n) = (Znearest tie_even x + n)%Z.
Proof.
intros x n En. unfold Znearest.
rewrite Zfloor_shift, Zceil_shift.
replace (x + IZR n - IZR (Zfloor x + n)) with (x - IZR (Zfloor x)) by (rewrite plus_IZR; ring).
unfold tie_even. rewrite Z.even_add, En.
destruct (Rcompare (x - IZR (Zfloor x)) (/ 2)); try reflexivity.
destruct (Z.even (Zfloor x)); reflexivity.
Qed.

(* Within 1/2 of an integer N, x has its floor, its ceiling and its integer part next to N. *)
Local Lemma floor_near :
  forall (x : R) (N : Z), Rabs (x - IZR N) <= / 2 ->
  Zfloor x = if Rlt_bool x (IZR N) then (N - 1)%Z else N.
Proof.
intros x N H. apply Rabs_le_inv in H.
destruct (Rlt_bool_spec x (IZR N)) as [L|L]; apply Zfloor_imp.
- replace (N - 1 + 1)%Z with N by ring. rewrite minus_IZR. lra.
- rewrite plus_IZR. lra.
Qed.

Local Lemma ceil_near :
  forall (x : R) (N : Z), Rabs (x - IZR N) <= / 2 ->
  Zceil x = if Rlt_bool (IZR N) x then (N + 1)%Z else N.
Proof.
intros x N H. apply Rabs_le_inv in H.
destruct (Rlt_bool_spec (IZR N) x) as [L|L]; apply Zceil_imp.
- replace (N + 1 - 1)%Z with N by ring. rewrite plus_IZR. lra.
- rewrite minus_IZR. lra.
Qed.

Local Lemma trunc_near :
  forall (x : R) (N : Z), Rabs (x - IZR N) <= / 2 ->
  Ztrunc x =
  if Rlt_bool (Rabs x) (Rabs (IZR N)) then (N - (if Rlt_bool x 0 then (-1) else 1))%Z else N.
Proof.
intros x N H. apply Rabs_le_inv in H.
destruct (Rlt_bool_spec x 0) as [X|X].
- rewrite Ztrunc_ceil by lra.
  assert (NN : (N < 1)%Z) by (apply lt_IZR; lra).
  assert (NN' : IZR N <= 0) by (apply IZR_le; lia). clear NN. rename NN' into NN.
  rewrite (Rabs_left x X), (Rabs_left1 (IZR N) NN).
  destruct (Rlt_bool_spec (- x) (- IZR N)) as [L|L]; apply Zceil_imp.
  + replace (N - -1 - 1)%Z with N by ring. replace (N - -1)%Z with (N + 1)%Z by ring.
    rewrite plus_IZR. lra.
  + rewrite minus_IZR. lra.
- rewrite Ztrunc_floor by lra.
  assert (NN : (-1 < N)%Z) by (apply lt_IZR; lra).
  assert (NN' : 0 <= IZR N) by (apply IZR_le; lia). clear NN. rename NN' into NN.
  rewrite (Rabs_pos_eq x X), (Rabs_pos_eq (IZR N) NN).
  destruct (Rlt_bool_spec x (IZR N)) as [L|L]; apply Zfloor_imp.
  + replace (N - 1 + 1)%Z with N by ring. rewrite minus_IZR. lra.
  + rewrite plus_IZR. lra.
Qed.

(* On a tie, x = N + j/2 with j = 1 or -1, rounding to nearest, ties away from zero, returns
   whichever of the two neighbors N and N + j is the larger in magnitude. *)
Local Lemma away_tie :
  forall (x : R) (N j : Z), (j = 1 \/ j = -1)%Z -> x - IZR N = IZR j / 2 ->
  ZnearestA x = if Rlt_bool (Rabs (IZR N)) (Rabs (IZR (N + j))) then (N + j)%Z else N.
Proof.
intros x N j [J|J] E; subst j; rewrite <- !abs_IZR.
- assert (Fl : Zfloor x = N) by (apply Zfloor_imp; rewrite plus_IZR; lra).
  assert (Ce : Zceil x = (N + 1)%Z).
  { apply Zceil_imp. replace (N + 1 - 1)%Z with N by ring. rewrite plus_IZR. lra. }
  unfold Znearest. rewrite Fl, Ce. rewrite Rcompare_Eq by lra.
  destruct (Rlt_bool_spec (IZR (Z.abs N)) (IZR (Z.abs (N + 1)))) as [L|L].
  + apply lt_IZR in L. rewrite Zle_bool_true by lia. reflexivity.
  + apply le_IZR in L. rewrite Zle_bool_false by lia. reflexivity.
- assert (Fl : Zfloor x = (N + -1)%Z).
  { apply Zfloor_imp. replace (N + -1 + 1)%Z with N by ring. rewrite plus_IZR. lra. }
  assert (Ce : Zceil x = N) by (apply Zceil_imp; rewrite minus_IZR; lra).
  unfold Znearest. rewrite Fl, Ce.
  rewrite Rcompare_Eq by (rewrite plus_IZR; lra).
  destruct (Rlt_bool_spec (IZR (Z.abs N)) (IZR (Z.abs (N + -1)))) as [L|L].
  + apply lt_IZR in L. rewrite Zle_bool_false by lia. reflexivity.
  + apply le_IZR in L. rewrite Zle_bool_true by lia. reflexivity.
Qed.

(** * The format *)

Section IeeeExactOne.
Variable prec emax : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.
Context {prec_lt_emax_ : BinarySingleNaN.Prec_lt_emax prec emax}.

Notation float := (binary_float prec emax).
Notation nan_of := {x : float | is_nan prec emax x = true}.
Variable nan_plus : float -> float -> nan_of.
Variable nan_minus : float -> float -> nan_of.
Variable nan_opp : float -> nan_of.
Variable nan_abs : float -> nan_of.
Variable nan_fma : float -> float -> float -> nan_of.

Notation emin := (3 - emax - prec)%Z.
Notation fexp := (FLT_exp emin prec).
Notation format := (generic_format radix2 fexp).
Notation rnd := (round radix2 fexp (Znearest tie_even)).
Notation fin x := (is_finite prec emax x = true).
Notation b2r := (B2R prec emax).
Notation xv := (@xval prec emax).
Notation add := (IeeeOperations.add prec emax nan_plus).
Notation sub := (IeeeOperations.sub prec emax nan_minus).
Notation neg := (IeeeOperations.neg prec emax nan_opp).
Notation fabs := (IeeeOperations.abs prec emax nan_abs).
Notation fma := (IeeeOperations.fma prec emax nan_fma).
Notation prod := (IeeeOperations.prod prec emax nan_fma).
Notation guard := (IeeeOperations.guard prec emax nan_plus).
Notation flt := (IeeeOperations.lt prec emax).
Notation feq := (IeeeOperations.eq prec emax).
Notation pzero := (IeeeOperations.pzero prec emax).
(* The constants of the listings: 2^(p-1), 1, 1/2 and 2. *)
Notation C := (IeeeModel.up_ceil_1_0 prec emax).
Notation one := (IeeeModel.up_bound_dot_1_6 prec emax).
Notation half := (IeeeModel.up_ball_from_interval_2_0 prec emax).
Notation two := (IeeeModel.up_bound_dot_1_2 prec emax).
Notation P := (bpow radix2 (prec - 1)).
Notation PZ := (2 ^ (prec - 1))%Z.

Let Hprec : (0 < prec)%Z.
Proof. exact prec_gt_0_. Qed.
Let Hemax : (prec < emax)%Z.
Proof. exact prec_lt_emax_. Qed.

Local Lemma emin_le_0 : (emin <= 0)%Z.
Proof. lia. Qed.

Local Lemma PZ_val : IZR PZ = P.
Proof.
rewrite <- (IZR_Zpower radix2) by lia. reflexivity.
Qed.

Local Lemma pow_prec : (2 ^ prec = 2 * PZ)%Z.
Proof.
rewrite <- Z.pow_succ_r by lia. f_equal. lia.
Qed.

Local Lemma PZ_pos : (1 <= PZ)%Z.
Proof.
generalize (Z.pow_pos_nonneg 2 (prec - 1) ltac:(lia) ltac:(lia)). lia.
Qed.

Local Lemma PZ_ge_2 : (2 <= prec)%Z -> (2 <= PZ)%Z.
Proof.
intros Hp. assert (H := Z.pow_le_mono_r 2 1 (prec - 1) ltac:(lia) ltac:(lia)).
change (2 ^ 1)%Z with 2%Z in H. exact H.
Qed.

Local Lemma PZ_even : (2 <= prec)%Z -> Z.even PZ = true.
Proof.
intros Hp. replace (prec - 1)%Z with (Z.succ (prec - 2)) by lia.
rewrite Z.pow_succ_r by lia. rewrite Z.even_mul. reflexivity.
Qed.

Local Lemma bpow_prec : bpow radix2 prec = 2 * P.
Proof.
rewrite <- PZ_val, <- (IZR_Zpower radix2) by lia.
change (Zpower radix2 prec) with (2 ^ prec)%Z. rewrite pow_prec, mult_IZR. reflexivity.
Qed.

(* An integer below 2^p in magnitude is a number of the format, below 2^emax. *)
Local Lemma format_int : forall n : Z, (Z.abs n < 2 ^ prec)%Z -> format (IZR n).
Proof.
intros n H. apply generic_format_FLT.
apply (FLT_spec _ _ _ _ (Float radix2 n 0)).
- unfold F2R. cbn [Fnum Fexp]. change (bpow radix2 0) with 1. ring.
- cbn [Fnum]. change (Zpower radix2 prec) with (2 ^ prec)%Z. exact H.
- cbn [Fexp]. exact emin_le_0.
Qed.

Local Lemma int_inrange : forall n : Z, (Z.abs n <= 2 ^ prec)%Z -> Rabs (IZR n) < bpow radix2 emax.
Proof.
intros n H. rewrite <- abs_IZR. apply Rle_lt_trans with (bpow radix2 prec).
- rewrite <- (IZR_Zpower radix2) by lia. change (Zpower radix2 prec) with (2 ^ prec)%Z.
  apply IZR_le. exact H.
- apply bpow_lt. exact Hemax.
Qed.

Local Lemma format_bpow : forall e : Z, (emin <= e)%Z -> format (bpow radix2 e).
Proof. intros e He. apply generic_format_bpow. unfold FLT_exp. lia. Qed.

(* A number of the format at least 2^(p-1) in magnitude is an integer: its exponent is at
   least 0. *)
Local Lemma format_large_int : forall x : R, format x -> P <= Rabs x -> exists n : Z, x = IZR n.
Proof.
intros x Fx Hx.
assert (Hc : (0 <= cexp radix2 fexp x)%Z).
{ unfold cexp, FLT_exp.
  assert (M : (prec <= mag radix2 x)%Z) by (apply mag_ge_bpow; exact Hx). lia. }
exists (Ztrunc (scaled_mantissa radix2 fexp x) * Zpower radix2 (cexp radix2 fexp x))%Z.
rewrite mult_IZR, (IZR_Zpower radix2) by exact Hc.
exact Fx.
Qed.

(* On [P, 2P) in magnitude the numbers of the format are the integers: rounding to nearest
   is Znearest. *)
Local Lemma rnd_int : forall y : R, P <= Rabs y < 2 * P -> rnd y = IZR (Znearest tie_even y).
Proof.
intros y Hy.
assert (E : cexp radix2 fexp y = 0%Z).
{ unfold cexp. rewrite (mag_unique radix2 y prec).
  - unfold FLT_exp. generalize emin_le_0. lia.
  - rewrite bpow_prec. exact Hy. }
unfold round, F2R, scaled_mantissa. rewrite E. cbn [Fnum Fexp bpow Z.opp].
rewrite !Rmult_1_r. reflexivity.
Qed.

(* Within 1/2 of x below P in magnitude, the integer nearest x is at most P in magnitude. *)
Local Lemma near_bound : forall x : R, Rabs x < P -> (Z.abs (Znearest tie_even x) <= PZ)%Z.
Proof.
intros x Hx. generalize (Znearest_half tie_even x). intros H.
apply Rabs_le_inv in H. apply Rabs_lt_inv in Hx. rewrite <- PZ_val in Hx.
assert (U : (Znearest tie_even x < PZ + 1)%Z) by (apply lt_IZR; rewrite plus_IZR; lra).
assert (L : (- PZ - 1 < Znearest tie_even x)%Z)
  by (apply lt_IZR; rewrite minus_IZR, opp_IZR; lra).
lia.
Qed.

(** * Integer results *)

(* A sum or a difference of numbers of integer values whose exact result is an integer below
   2^p in magnitude is exact and finite. *)
Local Lemma add_int :
  forall (x y : float) (i j : Z), fin x -> fin y -> b2r x = IZR i -> b2r y = IZR j ->
  (Z.abs (i + j) < 2 ^ prec)%Z -> fin (add x y) /\ b2r (add x y) = IZR (i + j).
Proof.
intros x y i j Fx Fy Vx Vy H.
destruct (add_spec prec emax nan_plus x y Fx Fy) as [F V].
assert (R : rnd (b2r x + b2r y) = IZR (i + j)).
{ rewrite Vx, Vy, <- plus_IZR. apply round_generic; auto with typeclass_instances.
  apply format_int. exact H. }
assert (Fs : fin (add x y)).
{ apply F. rewrite R. unfold IeeeBridge.inrange. apply int_inrange. lia. }
split; [exact Fs|]. rewrite (V Fs). exact R.
Qed.

Local Lemma sub_int :
  forall (x y : float) (i j : Z), fin x -> fin y -> b2r x = IZR i -> b2r y = IZR j ->
  (Z.abs (i - j) < 2 ^ prec)%Z -> fin (sub x y) /\ b2r (sub x y) = IZR (i - j).
Proof.
intros x y i j Fx Fy Vx Vy H.
destruct (sub_spec prec emax nan_minus x y Fx Fy) as [F V].
assert (R : rnd (b2r x - b2r y) = IZR (i - j)).
{ rewrite Vx, Vy, <- minus_IZR. apply round_generic; auto with typeclass_instances.
  apply format_int. exact H. }
assert (Fs : fin (sub x y)).
{ apply F. rewrite R. unfold IeeeBridge.inrange. apply int_inrange. lia. }
split; [exact Fs|]. rewrite (V Fs). exact R.
Qed.

(** * The constants *)

Local Lemma C_spec : fin C /\ b2r C = P.
Proof.
unfold IeeeModel.up_ceil_1_0.
assert (E : 1 / (2 * bpow radix2 (- prec)) = P).
{ rewrite bpow_opp, bpow_prec. unfold Rdiv. rewrite Rinv_mult, Rinv_inv. field. }
assert (F : format P) by (apply format_bpow; lia).
rewrite E, (round_generic radix2 fexp Zceil P F).
apply (const_of_spec prec emax); [exact F|].
rewrite Rabs_pos_eq by (apply bpow_ge_0). apply bpow_lt. lia.
Qed.

Local Lemma one_spec : fin one /\ b2r one = 1.
Proof.
unfold IeeeModel.up_bound_dot_1_6, Model.up_bound_dot_1_6.
rewrite (round_generic radix2 fexp Zceil 1 (format_1 prec emax)).
apply (const_of_spec prec emax); [exact (format_1 prec emax)|].
apply (le_1_inrange prec emax). lra.
Qed.

Local Lemma half_spec : (2 <= prec)%Z -> fin half /\ b2r half = / 2.
Proof.
intros Hp. unfold IeeeModel.up_ball_from_interval_2_0.
assert (E : bpow radix2 (-1) = / 2) by reflexivity.
assert (F : format (/ 2)) by (rewrite <- E; apply format_bpow; lia).
replace (1 / 2) with (/ 2) by field.
rewrite (round_generic radix2 fexp Zceil (/ 2) F).
apply (const_of_spec prec emax); [exact F|].
apply (le_1_inrange prec emax). lra.
Qed.

Local Lemma two_spec : fin two /\ b2r two = 2.
Proof.
unfold IeeeModel.up_bound_dot_1_2, Model.up_bound_dot_1_2.
assert (F : format 2) by (change 2 with (bpow radix2 1); apply format_bpow; lia).
rewrite (round_generic radix2 fexp Zceil 2 F).
apply (const_of_spec prec emax); [exact F|].
rewrite Rabs_pos_eq by lra. change 2 with (bpow radix2 1). apply bpow_lt. lia.
Qed.

(** * The common part of the five roundings *)

(* k, 2^(p-1) with the sign of the guarded operand, and r, the sum with k rounded to nearest
   less k. *)
Local Definition near_k (a : float) : float := if flt (guard a) pzero then neg C else C.
Local Definition near_r (a : float) : float := sub (add (guard a) (near_k a)) (near_k a).

Local Lemma guard_spec : forall a : float, fin a -> fin (guard a) /\ b2r (guard a) = b2r a.
Proof.
intros a Fa. split.
- rewrite (guard_finite prec emax nan_plus). exact Fa.
- apply (guard_val prec emax nan_plus).
Qed.

Local Lemma sign_guard : forall a : float, fin a -> flt (guard a) pzero = Rlt_bool (b2r a) 0.
Proof.
intros a Fa. destruct (guard_spec a Fa) as [Fg Vg].
rewrite (lt_finite prec emax (guard a) pzero Fg eq_refl), Vg. reflexivity.
Qed.

(* The mask sm: |a| < 2^(p-1), false for an infinity and a NaN. *)
Local Lemma sm_true :
  forall a : float, fin a -> Rabs (b2r a) < P -> flt (fabs (guard a)) C = true.
Proof.
intros a Fa Ha. destruct C_spec as [FC VC]. destruct (guard_spec a Fa) as [Fg Vg].
assert (Fm : fin (fabs (guard a))) by (rewrite (abs_finite prec emax nan_abs); exact Fg).
rewrite (lt_finite prec emax _ _ Fm FC), (abs_val prec emax nan_abs), Vg, VC.
apply Rlt_bool_true. exact Ha.
Qed.

Local Lemma sm_false :
  forall a : float, (fin a -> P <= Rabs (b2r a)) -> flt (fabs (guard a)) C = false.
Proof.
intros a L. destruct C_spec as [FC VC].
destruct (finite_dec prec emax a) as [Fa|Fa].
- destruct (guard_spec a Fa) as [Fg Vg].
  assert (Fm : fin (fabs (guard a))) by (rewrite (abs_finite prec emax nan_abs); exact Fg).
  rewrite (lt_finite prec emax _ _ Fm FC), (abs_val prec emax nan_abs), Vg, VC.
  apply Rlt_bool_false. exact (L Fa).
- rewrite (lt_xval prec emax), (xval_fin prec emax C FC).
  destruct (not_finite_cases prec emax a Fa) as [N|[s E]].
  + rewrite (xval_nan prec emax (fabs (guard a))); [reflexivity|].
    assert (Ng : is_nan prec emax (guard a) = true)
      by (rewrite (guard_nan prec emax nan_plus); exact N).
    revert Ng. generalize (guard a). intros [s|s|s pl H|s m e H] Ng; try discriminate Ng.
    unfold IeeeOperations.abs, Babs. apply is_nan_build_nan.
  + subst a. reflexivity.
Qed.

Local Lemma small_or_large :
  forall a : float, (fin a /\ Rabs (b2r a) < P) \/ (fin a -> P <= Rabs (b2r a)).
Proof.
intros a. destruct (finite_dec prec emax a) as [Fa|Fa].
- destruct (Rlt_or_le (Rabs (b2r a)) P) as [H|H]; [left; now split|right; intros _; exact H].
- right. intros F. rewrite F in Fa. discriminate Fa.
Qed.

(* For |a| < 2^(p-1): r is the integer nearest a, ties to even. *)
Local Lemma near_r_spec :
  (2 <= prec)%Z ->
  forall a : float, fin a -> Rabs (b2r a) < P ->
  fin (near_r a) /\ b2r (near_r a) = IZR (Znearest tie_even (b2r a)).
Proof.
intros Hp a Fa Ha. destruct (guard_spec a Fa) as [Fg Vg]. destruct C_spec as [FC VC].
set (x := b2r a) in *. set (N := Znearest tie_even x).
set (KZ := if Rlt_bool x 0 then (- PZ)%Z else PZ).
assert (Fk : fin (near_k a) /\ b2r (near_k a) = IZR KZ).
{ unfold near_k, KZ. rewrite (sign_guard a Fa). change (b2r a) with x.
  destruct (Rlt_bool x 0).
  - split.
    + rewrite (IeeeExt.neg_finite prec emax nan_opp). exact FC.
    + rewrite (IeeeExt.neg_value prec emax nan_opp), VC, opp_IZR, PZ_val. reflexivity.
  - split; [exact FC|]. rewrite VC, PZ_val. reflexivity. }
destruct Fk as [Fk Vk].
assert (EK : Z.even KZ = true).
{ unfold KZ. destruct (Rlt_bool x 0); [rewrite Z.even_opp|]; exact (PZ_even Hp). }
assert (BN : (Z.abs N <= PZ)%Z) by exact (near_bound x Ha).
generalize PZ_pos pow_prec. intros P1 P2.
(* the sum *)
assert (S : rnd (b2r (guard a) + b2r (near_k a)) = IZR (N + KZ)).
{ rewrite Vg, Vk. rewrite rnd_int.
  - f_equal. unfold N. apply Znearest_shift_even. exact EK.
  - rewrite <- PZ_val. apply Rabs_lt_inv in Ha. rewrite <- PZ_val in Ha.
    unfold KZ. destruct (Rlt_bool_spec x 0) as [X|X].
    + rewrite opp_IZR. rewrite Rabs_left by lra. lra.
    + rewrite Rabs_pos_eq by lra. lra. }
destruct (add_spec prec emax nan_plus (guard a) (near_k a) Fg Fk) as [FS VS].
assert (Fs : fin (add (guard a) (near_k a))).
{ apply FS. rewrite S. unfold IeeeBridge.inrange. apply int_inrange.
  unfold KZ. destruct (Rlt_bool x 0); lia. }
assert (Vs : b2r (add (guard a) (near_k a)) = IZR (N + KZ)) by (rewrite (VS Fs); exact S).
(* the difference *)
assert (Bd : (Z.abs (N + KZ - KZ) < 2 ^ prec)%Z)
  by (replace (N + KZ - KZ)%Z with N by ring; lia).
destruct (sub_int _ _ (N + KZ) KZ Fs Fk Vs Vk Bd) as [Fr Vr].
unfold near_r. split; [exact Fr|]. rewrite Vr. f_equal. ring.
Qed.

(* The other value of the listing of round_away_1, a - r: exact. *)
Local Lemma near_diff_format :
  (2 <= prec)%Z ->
  forall x : R, format x -> Rabs x < P -> format (x - IZR (Znearest tie_even x)).
Proof.
intros Hp x Fx Hx. set (N := Znearest tie_even x).
assert (H : Rabs (x - IZR N) <= / 2) by apply Znearest_half.
apply Rabs_le_inv in H.
assert (FN : format (IZR N)).
{ apply format_int. generalize (near_bound x Hx) PZ_pos pow_prec. fold N. lia. }
destruct (Z.lt_trichotomy N 0) as [Lt|[Eq|Gt]].
- assert (L : IZR N <= -1) by (apply IZR_le; lia).
  replace (x - IZR N) with (- ((- x) - (- IZR N))) by ring. apply generic_format_opp.
  apply sterbenz; auto with typeclass_instances; try (apply generic_format_opp; assumption);
    lra.
- rewrite Eq, Rminus_0_r. exact Fx.
- assert (L : 1 <= IZR N) by (apply IZR_le; lia).
  apply sterbenz; auto with typeclass_instances; try assumption; lra.
Qed.

(** * The five roundings *)

Notation floor_1 := (IeeeModel.floor_1 prec emax nan_plus nan_minus nan_opp nan_abs).
Notation ceil_1 := (IeeeModel.ceil_1 prec emax nan_plus nan_minus nan_opp nan_abs).
Notation trunc_1 := (IeeeModel.trunc_1 prec emax nan_plus nan_minus nan_opp nan_abs).
Notation round_even_1 := (IeeeModel.round_even_1 prec emax nan_plus nan_minus nan_opp nan_abs).
Notation round_away_1 :=
  (IeeeModel.round_away_1 prec emax nan_plus nan_minus nan_opp nan_abs nan_fma).

(* An operand at least 2^(p-1) in magnitude, an infinity or a NaN is its own rounding. *)
Local Lemma xint_large :
  forall f : R -> Z, (forall n : Z, f (IZR n) = n) ->
  forall a : float, (fin a -> P <= Rabs (b2r a)) -> xv (guard a) = xint f (xv a).
Proof.
intros f Hf a L. rewrite (xval_guard prec emax nan_plus).
destruct (finite_dec prec emax a) as [Fa|Fa].
- rewrite (xval_fin prec emax a Fa). cbn [xint].
  destruct (format_large_int (b2r a) (b2r_format prec emax a) (L Fa)) as [n E].
  rewrite E, Hf. reflexivity.
- destruct (not_finite_cases prec emax a Fa) as [N|[s E]].
  + rewrite (xval_nan prec emax a N). reflexivity.
  + subst a. reflexivity.
Qed.

Local Lemma Znearest_IZR : forall (choice : Z -> bool) (n : Z), Znearest choice (IZR n) = n.
Proof.
intros choice n. apply Znearest_imp. replace (IZR n - IZR n) with 0 by ring.
rewrite Rabs_R0. lra.
Qed.

(* The listings, with the common part written as near_r. *)
Local Lemma floor_1_eq :
  forall a : float,
  floor_1 a =
  if flt (fabs (guard a)) C
  then sub (near_r a) (if flt (guard a) (near_r a) then one else pzero)
  else guard a.
Proof. reflexivity. Qed.

Local Lemma ceil_1_eq :
  forall a : float,
  ceil_1 a =
  if flt (fabs (guard a)) C
  then add (near_r a) (if flt (near_r a) (guard a) then one else pzero)
  else guard a.
Proof. reflexivity. Qed.

Local Lemma trunc_1_eq :
  forall a : float,
  trunc_1 a =
  if flt (fabs (guard a)) C
  then sub (near_r a)
         (if flt (fabs (guard a)) (fabs (near_r a))
          then (if flt (guard a) pzero then neg one else one) else pzero)
  else guard a.
Proof. reflexivity. Qed.

Local Lemma round_even_1_eq :
  forall a : float, round_even_1 a = if flt (fabs (guard a)) C then near_r a else guard a.
Proof. reflexivity. Qed.

Local Lemma round_away_1_eq :
  forall a : float,
  round_away_1 a =
  if flt (fabs (guard a)) C
  then add (near_r a)
         (if andb (feq (fabs (sub (guard a) (near_r a))) half)
                  (flt (fabs (near_r a))
                       (fabs (add (near_r a) (prod (sub (guard a) (near_r a)) two))))
          then prod (sub (guard a) (near_r a)) two else pzero)
  else guard a.
Proof. reflexivity. Qed.

(* The small operands: x = val a below 2^(p-1) in magnitude, N the integer nearest x, ties to
   even, |x - N| <= 1/2, and r of value N. *)
Ltac small Hp a Fa Ha :=
  rewrite (sm_true a Fa Ha); cbv iota;
  destruct (near_r_spec Hp a Fa Ha) as [Fr Vr];
  destruct (guard_spec a Fa) as [Fg Vg];
  generalize (Znearest_half tie_even (b2r a)); intros HN;
  generalize (near_bound (b2r a) Ha) PZ_pos (PZ_ge_2 Hp) pow_prec; intros BN P1 P2 P3;
  rewrite (xval_fin prec emax a Fa); cbn [xint].

Theorem floor_1_xval :
  (2 <= prec)%Z -> forall a : float, xv (floor_1 a) = xint Zfloor (xv a).
Proof.
intros Hp a. rewrite floor_1_eq.
destruct (small_or_large a) as [[Fa Ha]|L].
- small Hp a Fa Ha. destruct one_spec as [F1 V1].
  rewrite (lt_finite prec emax _ _ Fg Fr), Vg, Vr, (floor_near _ _ HN).
  destruct (Rlt_bool (b2r a) (IZR (Znearest tie_even (b2r a)))); cbv iota.
  + destruct (sub_int _ _ _ 1 Fr F1 Vr V1 ltac:(lia)) as [Fv Vv].
    rewrite (xval_fin prec emax _ Fv), Vv. reflexivity.
  + destruct (sub_int _ pzero _ 0 Fr eq_refl Vr eq_refl ltac:(lia)) as [Fv Vv].
    rewrite (xval_fin prec emax _ Fv), Vv, Z.sub_0_r. reflexivity.
- rewrite (sm_false a L). cbv iota. apply xint_large; [exact Zfloor_IZR|exact L].
Qed.

Theorem ceil_1_xval :
  (2 <= prec)%Z -> forall a : float, xv (ceil_1 a) = xint Zceil (xv a).
Proof.
intros Hp a. rewrite ceil_1_eq.
destruct (small_or_large a) as [[Fa Ha]|L].
- small Hp a Fa Ha. destruct one_spec as [F1 V1].
  rewrite (lt_finite prec emax _ _ Fr Fg), Vg, Vr, (ceil_near _ _ HN).
  destruct (Rlt_bool (IZR (Znearest tie_even (b2r a))) (b2r a)); cbv iota.
  + destruct (add_int _ _ _ 1 Fr F1 Vr V1 ltac:(lia)) as [Fv Vv].
    rewrite (xval_fin prec emax _ Fv), Vv. reflexivity.
  + destruct (add_int _ pzero _ 0 Fr eq_refl Vr eq_refl ltac:(lia)) as [Fv Vv].
    rewrite (xval_fin prec emax _ Fv), Vv, Z.add_0_r. reflexivity.
- rewrite (sm_false a L). cbv iota. apply xint_large; [exact Zceil_IZR|exact L].
Qed.

Theorem trunc_1_xval :
  (2 <= prec)%Z -> forall a : float, xv (trunc_1 a) = xint Ztrunc (xv a).
Proof.
intros Hp a. rewrite trunc_1_eq.
destruct (small_or_large a) as [[Fa Ha]|L].
- small Hp a Fa Ha. destruct one_spec as [F1 V1].
  assert (Fm : fin (fabs (guard a))) by (rewrite (abs_finite prec emax nan_abs); exact Fg).
  assert (Fa' : fin (fabs (near_r a))) by (rewrite (abs_finite prec emax nan_abs); exact Fr).
  assert (Fm1 : fin (neg one)) by (rewrite (IeeeExt.neg_finite prec emax nan_opp); exact F1).
  assert (Vm1 : b2r (neg one) = IZR (-1)) by (rewrite (IeeeExt.neg_value prec emax nan_opp), V1;
    reflexivity).
  rewrite (lt_finite prec emax _ _ Fm Fa'), !(abs_val prec emax nan_abs), Vg, Vr.
  rewrite (sign_guard a Fa), (trunc_near _ _ HN).
  destruct (Rlt_bool (Rabs (b2r a)) (Rabs (IZR (Znearest tie_even (b2r a))))); cbv iota.
  + destruct (Rlt_bool (b2r a) 0); cbv iota.
    * destruct (sub_int _ _ _ (-1) Fr Fm1 Vr Vm1 ltac:(lia)) as [Fv Vv].
      rewrite (xval_fin prec emax _ Fv), Vv. reflexivity.
    * destruct (sub_int _ _ _ 1 Fr F1 Vr V1 ltac:(lia)) as [Fv Vv].
      rewrite (xval_fin prec emax _ Fv), Vv. reflexivity.
  + destruct (sub_int _ pzero _ 0 Fr eq_refl Vr eq_refl ltac:(lia)) as [Fv Vv].
    rewrite (xval_fin prec emax _ Fv), Vv, Z.sub_0_r. reflexivity.
- rewrite (sm_false a L). cbv iota. apply xint_large; [exact Ztrunc_IZR|exact L].
Qed.

Theorem round_even_1_xval :
  (2 <= prec)%Z -> forall a : float, xv (round_even_1 a) = xint ZnearestE (xv a).
Proof.
intros Hp a. rewrite round_even_1_eq.
destruct (small_or_large a) as [[Fa Ha]|L].
- small Hp a Fa Ha. rewrite (xval_fin prec emax _ Fr), Vr. reflexivity.
- rewrite (sm_false a L). cbv iota. apply xint_large; [apply Znearest_IZR|exact L].
Qed.

Theorem round_away_1_xval :
  (2 <= prec)%Z -> forall a : float, xv (round_away_1 a) = xint ZnearestA (xv a).
Proof.
intros Hp a. rewrite round_away_1_eq.
destruct (small_or_large a) as [[Fa Ha]|L].
- small Hp a Fa Ha. destruct (half_spec Hp) as [Fh Vh]. destruct two_spec as [F2 V2].
  set (x := b2r a) in *. set (N := Znearest tie_even x) in *.
  (* e = a - r, exact *)
  destruct (sub_spec prec emax nan_minus _ _ Fg Fr) as [FE VE].
  assert (Re : rnd (b2r (guard a) - b2r (near_r a)) = x - IZR N).
  { rewrite Vg, Vr. apply round_generic; auto with typeclass_instances.
    apply near_diff_format; [exact Hp|apply (b2r_format prec emax)|exact Ha]. }
  assert (Fe : fin (sub (guard a) (near_r a))).
  { apply FE. rewrite Re. unfold IeeeBridge.inrange.
    apply Rle_lt_trans with (/ 2); [exact HN|].
    apply Rlt_le_trans with 1; [lra|]. change 1 with (bpow radix2 0). apply bpow_le. lia. }
  assert (Ve : b2r (sub (guard a) (near_r a)) = x - IZR N) by (rewrite (VE Fe); exact Re).
  assert (Fae : fin (fabs (sub (guard a) (near_r a))))
    by (rewrite (abs_finite prec emax nan_abs); exact Fe).
  rewrite (eq_finite prec emax _ _ Fae Fh), (abs_val prec emax nan_abs), Ve, Vh.
  destruct (Req_bool_spec (Rabs (x - IZR N)) (/ 2)) as [T|T]; cbn [andb].
  + (* a tie: e = j/2 with j = 1 or -1, 2e = j and w = N + j *)
    assert (J : exists j : Z, (j = 1 \/ j = -1)%Z /\ x - IZR N = IZR j / 2).
    { destruct (Rle_or_lt 0 (x - IZR N)) as [S|S].
      - exists 1%Z. split; [now left|]. rewrite Rabs_pos_eq in T by exact S. lra.
      - exists (-1)%Z. split; [now right|]. rewrite Rabs_left in T by exact S. lra. }
    destruct J as [j [Hj Ej]].
    unfold IeeeOperations.prod.
    destruct (fma_spec prec emax nan_fma _ _ pzero Fe F2 eq_refl) as [FF VF].
    assert (Rp : rnd (b2r (sub (guard a) (near_r a)) * b2r two + b2r pzero) = IZR j).
    { rewrite Ve, V2, Ej. change (b2r pzero) with 0.
      replace (IZR j / 2 * 2 + 0) with (IZR j) by field.
      apply round_generic; auto with typeclass_instances. apply format_int. lia. }
    assert (Fp : fin (fma (sub (guard a) (near_r a)) two pzero)).
    { apply FF. rewrite Rp. unfold IeeeBridge.inrange. apply int_inrange. lia. }
    assert (Vp : b2r (fma (sub (guard a) (near_r a)) two pzero) = IZR j)
      by (rewrite (VF Fp); exact Rp).
    destruct (add_int _ _ _ _ Fr Fp Vr Vp ltac:(lia)) as [Fw Vw].
    assert (Faw : fin (fabs (add (near_r a) (fma (sub (guard a) (near_r a)) two pzero))))
      by (rewrite (abs_finite prec emax nan_abs); exact Fw).
    assert (Far : fin (fabs (near_r a))) by (rewrite (abs_finite prec emax nan_abs); exact Fr).
    rewrite (lt_finite prec emax _ _ Far Faw), !(abs_val prec emax nan_abs), Vr, Vw.
    rewrite (away_tie x N j Hj Ej).
    destruct (Rlt_bool (Rabs (IZR N)) (Rabs (IZR (N + j)))); cbv iota.
    * rewrite (xval_fin prec emax _ Fw), Vw. reflexivity.
    * destruct (add_int _ pzero _ 0 Fr eq_refl Vr eq_refl ltac:(lia)) as [Fv Vv].
      rewrite (xval_fin prec emax _ Fv), Vv, Z.add_0_r. reflexivity.
  + (* not a tie: x is nearer N than any other integer *)
    cbv iota.
    destruct (add_int _ pzero _ 0 Fr eq_refl Vr eq_refl ltac:(lia)) as [Fv Vv].
    rewrite (xval_fin prec emax _ Fv), Vv, Z.add_0_r.
    rewrite (Znearest_imp _ x N); [reflexivity|].
    destruct (Rle_lt_or_eq_dec _ _ HN) as [K|K]; [exact K|elim (T K)].
- rewrite (sm_false a L). cbv iota. apply xint_large; [apply Znearest_IZR|exact L].
Qed.


(** * What the integer roundings of two limbs use *)

Local Lemma xval_xfin_inv : forall (t : float) (r : R), xv t = XFin r -> fin t /\ b2r t = r.
Proof.
intros t r E. unfold xval in E. destruct (is_finite prec emax t) eqn:F.
- injection E as E. split; [reflexivity|exact E].
- destruct (is_nan prec emax t); discriminate E.
Qed.

Local Lemma xval_xnan_inv :
  forall t : float, xv t = XNaN -> is_nan prec emax t = true /\ is_finite prec emax t = false.
Proof.
intros t E. unfold xval in E. destruct (is_finite prec emax t) eqn:F; [discriminate E|].
destruct (is_nan prec emax t) eqn:N; [split; reflexivity|discriminate E].
Qed.

Local Lemma xval_xinf_inv :
  forall (t : float) (s : bool), xv t = XInf s -> t = B754_infinity prec emax s.
Proof.
intros [s'|s'|s' pl H|s' m e H] s E; unfold xval in E; cbn in E; try discriminate E.
injection E as E. subst s'. reflexivity.
Qed.

Local Lemma fin_not_nan : forall t : float, fin t -> is_nan prec emax t = false.
Proof. intros [s|s|s pl H|s m e H] F; try discriminate F; reflexivity. Qed.

(* A limb t that stands for an integer rounding of what a stands for: for a finite a, t is
   finite and its value is the rounding of that of a; t is finite, a NaN or an infinity of
   sign s exactly when a is. *)
Lemma xint_facts :
  forall (f : R -> Z) (a t : float), xv t = xint f (xv a) ->
  (fin a -> fin t /\ b2r t = IZR (f (b2r a))) /\
  is_finite prec emax t = is_finite prec emax a /\
  is_nan prec emax t = is_nan prec emax a /\
  (forall s : bool, t = B754_infinity prec emax s <-> a = B754_infinity prec emax s).
Proof.
intros f a t E. destruct (finite_dec prec emax a) as [Fa|Fa].
- rewrite (xval_fin prec emax a Fa) in E. cbn [xint] in E.
  destruct (xval_xfin_inv t _ E) as [Ft Vt].
  split; [intros _; split; [exact Ft|exact Vt]|].
  split; [rewrite Ft, Fa; reflexivity|].
  split; [rewrite (fin_not_nan t Ft), (fin_not_nan a Fa); reflexivity|].
  intros s; split; intros H; [rewrite H in Ft|rewrite H in Fa]; discriminate.
- destruct (not_finite_cases prec emax a Fa) as [Na|[s Ea]].
  + rewrite (xval_nan prec emax a Na) in E. cbn [xint] in E.
    destruct (xval_xnan_inv t E) as [Nt Ft].
    split; [intros F; rewrite F in Fa; discriminate Fa|].
    split; [rewrite Ft, Fa; reflexivity|].
    split; [rewrite Nt, Na; reflexivity|].
    intros s; split; intros H; [rewrite H in Nt|rewrite H in Na]; discriminate.
  + subst a. rewrite (xval_inf prec emax s) in E. cbn [xint] in E.
    rewrite (xval_xinf_inv t s E).
    split; [intros F; discriminate F|].
    split; [reflexivity|]. split; [reflexivity|]. intros s'. apply iff_refl.
Qed.

(* An operand that is not finite is returned guarded, as it is. *)
Local Lemma not_finite_large :
  forall a : float, is_finite prec emax a = false -> fin a -> P <= Rabs (b2r a).
Proof. intros a Fa F. rewrite F in Fa. discriminate Fa. Qed.

Lemma floor_1_finite :
  (2 <= prec)%Z -> forall a : float, fin a ->
  fin (floor_1 a) /\ b2r (floor_1 a) = IZR (Zfloor (b2r a)).
Proof. intros Hp a. exact (proj1 (xint_facts _ a _ (floor_1_xval Hp a))). Qed.

Lemma floor_1_is_finite :
  (2 <= prec)%Z -> forall a : float, is_finite prec emax (floor_1 a) = is_finite prec emax a.
Proof. intros Hp a. exact (proj1 (proj2 (xint_facts _ a _ (floor_1_xval Hp a)))). Qed.

Lemma floor_1_is_nan :
  (2 <= prec)%Z -> forall a : float, is_nan prec emax (floor_1 a) = is_nan prec emax a.
Proof. intros Hp a. exact (proj1 (proj2 (proj2 (xint_facts _ a _ (floor_1_xval Hp a))))). Qed.

Lemma floor_1_inf :
  (2 <= prec)%Z -> forall (a : float) (s : bool),
  floor_1 a = B754_infinity prec emax s <-> a = B754_infinity prec emax s.
Proof. intros Hp a. exact (proj2 (proj2 (proj2 (xint_facts _ a _ (floor_1_xval Hp a))))). Qed.

Lemma floor_1_not_finite :
  forall a : float, is_finite prec emax a = false -> floor_1 a = guard a.
Proof.
intros a Fa. rewrite floor_1_eq, (sm_false a (not_finite_large a Fa)). reflexivity.
Qed.

Lemma ceil_1_finite :
  (2 <= prec)%Z -> forall a : float, fin a ->
  fin (ceil_1 a) /\ b2r (ceil_1 a) = IZR (Zceil (b2r a)).
Proof. intros Hp a. exact (proj1 (xint_facts _ a _ (ceil_1_xval Hp a))). Qed.

Lemma ceil_1_is_finite :
  (2 <= prec)%Z -> forall a : float, is_finite prec emax (ceil_1 a) = is_finite prec emax a.
Proof. intros Hp a. exact (proj1 (proj2 (xint_facts _ a _ (ceil_1_xval Hp a)))). Qed.

Lemma ceil_1_is_nan :
  (2 <= prec)%Z -> forall a : float, is_nan prec emax (ceil_1 a) = is_nan prec emax a.
Proof. intros Hp a. exact (proj1 (proj2 (proj2 (xint_facts _ a _ (ceil_1_xval Hp a))))). Qed.

Lemma ceil_1_inf :
  (2 <= prec)%Z -> forall (a : float) (s : bool),
  ceil_1 a = B754_infinity prec emax s <-> a = B754_infinity prec emax s.
Proof. intros Hp a. exact (proj2 (proj2 (proj2 (xint_facts _ a _ (ceil_1_xval Hp a))))). Qed.

Lemma ceil_1_not_finite :
  forall a : float, is_finite prec emax a = false -> ceil_1 a = guard a.
Proof.
intros a Fa. rewrite ceil_1_eq, (sm_false a (not_finite_large a Fa)). reflexivity.
Qed.

Lemma trunc_1_finite :
  (2 <= prec)%Z -> forall a : float, fin a ->
  fin (trunc_1 a) /\ b2r (trunc_1 a) = IZR (Ztrunc (b2r a)).
Proof. intros Hp a. exact (proj1 (xint_facts _ a _ (trunc_1_xval Hp a))). Qed.

Lemma trunc_1_is_finite :
  (2 <= prec)%Z -> forall a : float, is_finite prec emax (trunc_1 a) = is_finite prec emax a.
Proof. intros Hp a. exact (proj1 (proj2 (xint_facts _ a _ (trunc_1_xval Hp a)))). Qed.

Lemma trunc_1_is_nan :
  (2 <= prec)%Z -> forall a : float, is_nan prec emax (trunc_1 a) = is_nan prec emax a.
Proof. intros Hp a. exact (proj1 (proj2 (proj2 (xint_facts _ a _ (trunc_1_xval Hp a))))). Qed.

Lemma trunc_1_inf :
  (2 <= prec)%Z -> forall (a : float) (s : bool),
  trunc_1 a = B754_infinity prec emax s <-> a = B754_infinity prec emax s.
Proof. intros Hp a. exact (proj2 (proj2 (proj2 (xint_facts _ a _ (trunc_1_xval Hp a))))). Qed.

Lemma trunc_1_not_finite :
  forall a : float, is_finite prec emax a = false -> trunc_1 a = guard a.
Proof.
intros a Fa. rewrite trunc_1_eq, (sm_false a (not_finite_large a Fa)). reflexivity.
Qed.

Lemma round_even_1_finite :
  (2 <= prec)%Z -> forall a : float, fin a ->
  fin (round_even_1 a) /\ b2r (round_even_1 a) = IZR (ZnearestE (b2r a)).
Proof. intros Hp a. exact (proj1 (xint_facts _ a _ (round_even_1_xval Hp a))). Qed.

Lemma round_even_1_is_finite :
  (2 <= prec)%Z -> forall a : float, is_finite prec emax (round_even_1 a) = is_finite prec emax a.
Proof. intros Hp a. exact (proj1 (proj2 (xint_facts _ a _ (round_even_1_xval Hp a)))). Qed.

Lemma round_even_1_is_nan :
  (2 <= prec)%Z -> forall a : float, is_nan prec emax (round_even_1 a) = is_nan prec emax a.
Proof. intros Hp a. exact (proj1 (proj2 (proj2 (xint_facts _ a _ (round_even_1_xval Hp a))))). Qed.

Lemma round_even_1_inf :
  (2 <= prec)%Z -> forall (a : float) (s : bool),
  round_even_1 a = B754_infinity prec emax s <-> a = B754_infinity prec emax s.
Proof. intros Hp a. exact (proj2 (proj2 (proj2 (xint_facts _ a _ (round_even_1_xval Hp a))))). Qed.

Lemma round_even_1_not_finite :
  forall a : float, is_finite prec emax a = false -> round_even_1 a = guard a.
Proof.
intros a Fa. rewrite round_even_1_eq, (sm_false a (not_finite_large a Fa)). reflexivity.
Qed.

Lemma round_away_1_finite :
  (2 <= prec)%Z -> forall a : float, fin a ->
  fin (round_away_1 a) /\ b2r (round_away_1 a) = IZR (ZnearestA (b2r a)).
Proof. intros Hp a. exact (proj1 (xint_facts _ a _ (round_away_1_xval Hp a))). Qed.

Lemma round_away_1_is_finite :
  (2 <= prec)%Z -> forall a : float, is_finite prec emax (round_away_1 a) = is_finite prec emax a.
Proof. intros Hp a. exact (proj1 (proj2 (xint_facts _ a _ (round_away_1_xval Hp a)))). Qed.

Lemma round_away_1_is_nan :
  (2 <= prec)%Z -> forall a : float, is_nan prec emax (round_away_1 a) = is_nan prec emax a.
Proof. intros Hp a. exact (proj1 (proj2 (proj2 (xint_facts _ a _ (round_away_1_xval Hp a))))). Qed.

Lemma round_away_1_inf :
  (2 <= prec)%Z -> forall (a : float) (s : bool),
  round_away_1 a = B754_infinity prec emax s <-> a = B754_infinity prec emax s.
Proof. intros Hp a. exact (proj2 (proj2 (proj2 (xint_facts _ a _ (round_away_1_xval Hp a))))). Qed.

Lemma round_away_1_not_finite :
  forall a : float, is_finite prec emax a = false -> round_away_1 a = guard a.
Proof.
intros a Fa. rewrite round_away_1_eq, (sm_false a (not_finite_large a Fa)). reflexivity.
Qed.

(** * Minimum and maximum *)

Local Lemma xv_if :
  forall (c : bool) (x y : float), xv (if c then x else y) = if c then xv x else xv y.
Proof. intros [|] x y; reflexivity. Qed.

Theorem min_1_1_xval :
  forall a b : float,
  xv (IeeeModel.min_1_1 prec emax nan_plus a b) = xminimum (xv a) (xv b).
Proof.
intros a b. unfold IeeeModel.min_1_1. cbv beta zeta.
rewrite (xval_guard prec emax nan_plus), xv_if, (lt_xval prec emax b a), (eq_xval prec emax b b).
apply select_min.
Qed.

Theorem max_1_1_xval :
  forall a b : float,
  xv (IeeeModel.max_1_1 prec emax nan_plus a b) = xmaximum (xv a) (xv b).
Proof.
intros a b. unfold IeeeModel.max_1_1. cbv beta zeta.
rewrite (xval_guard prec emax nan_plus), xv_if, (lt_xval prec emax a b), (eq_xval prec emax b b).
apply select_max.
Qed.

(** * Rounding with overflow *)

(* What a limb stands for is its own rounding to nearest with overflow: a number of the
   format below 2^emax in magnitude, an infinity or a NaN. *)
Lemma xround_xval :
  forall t : float, xround emax (RN (ieee_emin prec emax) prec) (xv t) = xv t.
Proof.
intros t. destruct (finite_dec prec emax t) as [Ft|Ft].
- rewrite (xval_fin prec emax t Ft). cbn [xround]. unfold RN, ieee_emin.
  rewrite (round_generic radix2 fexp (Znearest tie_even) _ (b2r_format prec emax t)).
  apply overflow_of_inrange. apply (b2r_inrange prec emax).
- destruct (not_finite_cases prec emax t Ft) as [N|[s E]].
  + rewrite (xval_nan prec emax t N). reflexivity.
  + subst t. reflexivity.
Qed.

End IeeeExactOne.

(** * The generated statements *)

Theorem floor_1_correct : floor_1_spec.
Proof.
intros prec emax Hp0 He nan_plus nan_minus nan_opp nan_abs Hp a. cbv zeta.
rewrite <- (floor_1_xval prec emax nan_plus nan_minus nan_opp nan_abs Hp a).
symmetry. apply xround_xval.
Qed.

Theorem ceil_1_correct : ceil_1_spec.
Proof.
intros prec emax Hp0 He nan_plus nan_minus nan_opp nan_abs Hp a. cbv zeta.
rewrite <- (ceil_1_xval prec emax nan_plus nan_minus nan_opp nan_abs Hp a).
symmetry. apply xround_xval.
Qed.

Theorem trunc_1_correct : trunc_1_spec.
Proof.
intros prec emax Hp0 He nan_plus nan_minus nan_opp nan_abs Hp a. cbv zeta.
rewrite <- (trunc_1_xval prec emax nan_plus nan_minus nan_opp nan_abs Hp a).
symmetry. apply xround_xval.
Qed.

Theorem round_even_1_correct : round_even_1_spec.
Proof.
intros prec emax Hp0 He nan_plus nan_minus nan_opp nan_abs Hp a. cbv zeta.
rewrite <- (round_even_1_xval prec emax nan_plus nan_minus nan_opp nan_abs Hp a).
symmetry. apply xround_xval.
Qed.

Theorem round_away_1_correct : round_away_1_spec.
Proof.
intros prec emax Hp0 He nan_plus nan_minus nan_opp nan_abs nan_fma Hp a. cbv zeta.
rewrite <- (round_away_1_xval prec emax nan_plus nan_minus nan_opp nan_abs nan_fma Hp a).
symmetry. apply xround_xval.
Qed.

Theorem min_1_1_correct : min_1_1_spec.
Proof.
intros prec emax Hp0 He nan_plus Hp a b. cbv zeta.
rewrite <- (min_1_1_xval prec emax nan_plus a b).
symmetry. apply xround_xval.
Qed.

Theorem max_1_1_correct : max_1_1_spec.
Proof.
intros prec emax Hp0 He nan_plus Hp a b. cbv zeta.
rewrite <- (max_1_1_xval prec emax nan_plus a b).
symmetry. apply xround_xval.
Qed.
