(* The quotient and the square root of the IEEE model on all values, and the fix-ups of the
   full quotients and of the full square root: what the proofs of IeeeDiv21.v, IeeeDiv22.v,
   IeeeSqrt2.v and IeeeDivSqrt.v use.

   IeeeOperations.div is Flocq's Bdiv and IeeeOperations.sqrt is Flocq's Bsqrt, both rounded to
   nearest, ties to even. From Flocq's theorems Bdiv_correct and Bsqrt_correct (Binary.v) and
   from the definitions of the two operations on the special values:

   - div x y, for finite x and y with y not zero: finite exactly when the rounded real
     quotient is below 2^emax in magnitude, and then equal to it (div_spec); otherwise the
     infinity of the sign of the quotient (div_overflow);
   - a finite div x y means a finite x, and a y that is not a zero when it is finite
     (div_finite_l, div_nonzero): a nonzero number over a zero is an infinity and 0 / 0 is a
     NaN. A finite x over an infinite y is a zero (div_inf_den): this is the one case where
     an operand that is not finite gives a finite result, which is why a quotient does not
     fit the bridge of IeeeBridge.v, where a non-finite operand always gives a non-finite
     result;
   - when x or y is not finite, or y is a zero, div x y is not finite or is a zero
     (div_special);
   - sqrt x, for a finite positive x, is finite and is the rounded real square root
     (sqrt_spec); a finite sqrt x means a finite x that is not negative (sqrt_finite_inv);
     for any other x, sqrt x is not finite or is a zero (sqrt_special: +-0 for +-0,
     +infinity for +infinity, a NaN otherwise);
   - the test eq t 0 of the fix-up of a quotient is true exactly for the two zeros
     (eq_pzero_zero, zero_eq_pzero), and times_inf t, for the quotient t of finite operands
     whose rounding is not zero, is the infinity of the sign of the exact quotient
     (lead_div);
   - prod and fms on finite operands (prod_spec, fms_spec), a product by a zero
     (prod_zero), and the constant 2 of the square root (const_two);
   - Fast2Sum on any two finite numbers (f2s_step): its sum is finite exactly when the
     rounded real sum is in range, and then, when the real model returns a normalized pair,
     the second value is finite too (IeeeBridge.f2s_tail_range);
   - bounds on one rounding (rnd_err_le, rnd_abs_lin: at most u |v| + eta/2 away from v),
     the constants of the range (H = 2^(emax-1), U = 2^(emax-prec), Omega = 2H - U), and
     the sign of a normalized pair (normalized_sign) and of a quotient (sign_div).

   Then the two fix-ups (fixup_div, fixup_sqrt, the listings of docs/developer/design/
   divsqrt.md, "IEEE-like results") and, for each, one lemma that derives the statements of a
   full kernel from a few facts about its core (full_template_div, full_template_sqrt), as
   IeeeFull.full_template does for the other full kernels. The facts are:

     cone         a finite z0 means that the operands are ok: finite leading limbs and a
                  nonzero divisor (for the square root: a finite positive radicand);
     correctness  with ok operands, a finite z0 gives the claims of the core (for the square
                  root: z0 is finite, and the claims hold);
     threshold    with ok operands and the "finite when" condition, z0 is finite;
     overflow     with ok operands and a z0 that is not finite, t is not a zero and
                  times_inf t is the infinity of the sign of the exact result;
     non-finite   when the operands are not ok, t is not finite or is a zero. *)
From Stdlib Require Import Reals ZArith List Arith Bool Lia Lra Psatz.
From Flocq Require Import Core Binary.
From Kairn.Gen Require Import Model Statements.
From Kairn Require Import Format Normalized Div21 IeeeBridge IeeeVocabulary IeeeOps IeeeFull IeeeMul22.
From Kairn Require IeeeOperations.
From Kairn.Gen Require IeeeModel.
Open Scope R_scope.

Section IeeeDivSqrtOps.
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
Variable nan_mult : float -> float -> nan_of.
Variable nan_div : float -> float -> nan_of.
Variable nan_sqrt : float -> nan_of.

Notation emin := (3 - emax - prec)%Z.
Notation fexp := (FLT_exp emin prec).
Notation format := (generic_format radix2 fexp).
Notation rnd := (round radix2 fexp (Znearest tie_even)).
Notation fin x := (is_finite prec emax x = true).
Notation b2r := (B2R prec emax).
Notation add := (IeeeOperations.add prec emax nan_plus).
Notation sub := (IeeeOperations.sub prec emax nan_minus).
Notation neg := (IeeeOperations.neg prec emax nan_opp).
Notation fabs := (IeeeOperations.abs prec emax nan_abs).
Notation fma := (IeeeOperations.fma prec emax nan_fma).
Notation fms := (IeeeOperations.fms prec emax nan_opp nan_fma).
Notation prod := (IeeeOperations.prod prec emax nan_fma).
Notation fdiv := (IeeeOperations.div prec emax nan_div).
Notation fsqrt := (IeeeOperations.sqrt prec emax nan_sqrt).
Notation times_inf := (IeeeOperations.times_inf prec emax nan_mult).
Notation flt := (IeeeOperations.lt prec emax).
Notation feq := (IeeeOperations.eq prec emax).
Notation pzero := (IeeeOperations.pzero prec emax).
Notation pinf := (IeeeOperations.pinf prec emax).
Notation inrange := (inrange emax).
Notation Omega := (Omega prec emax).
Notation H := (bpow radix2 (emax - 1)).
Notation U := (bpow radix2 (emax - prec)).

Let Hprec : (0 < prec)%Z.
Proof. exact prec_gt_0_. Qed.
Let Hemax : (prec < emax)%Z.
Proof. exact prec_lt_emax_. Qed.

(* The value of a finite number that is not a zero is not zero. *)
Lemma finite_nonzero_val :
  forall (s : bool) (m : positive) (e : Z) H, b2r (B754_finite prec emax s m e H) <> 0.
Proof.
intros [|] m e H.
- generalize (finite_sign_neg prec emax m e H). lra.
- generalize (finite_sign_pos prec emax m e H). lra.
Qed.

(** * The quotient *)

Lemma div_finite_l : forall x y : float, fin (fdiv x y) -> fin x.
Proof.
intros x y. unfold IeeeOperations.div, Bdiv. rewrite is_finite_BSN2B.
destruct x as [sx|sx|sx px Hx|sx mx ex Hx]; try (intros _; reflexivity);
  destruct y as [sy|sy|sy py Hy|sy my ey Hy]; simpl; try discriminate.
Qed.

Lemma div_nonzero : forall x y : float, fin (fdiv x y) -> fin y -> b2r y <> 0.
Proof.
intros x y. unfold IeeeOperations.div, Bdiv. rewrite is_finite_BSN2B.
destruct y as [sy|sy|sy py Hy|sy my ey Hy]; intros H Fy; try discriminate Fy.
- destruct x as [sx|sx|sx px Hx|sx mx ex Hx]; simpl in H; discriminate H.
- apply finite_nonzero_val.
Qed.

(* When the dividend is not finite, or the divisor is a NaN or a zero, the quotient is not
   finite. *)
Lemma div_not_finite :
  forall x y : float,
  is_finite prec emax x = false \/ is_nan prec emax y = true \/ (fin y /\ b2r y = 0) ->
  is_finite prec emax (fdiv x y) = false.
Proof.
intros x y H. unfold IeeeOperations.div, Bdiv. rewrite is_finite_BSN2B.
destruct y as [sy|sy|sy py Hy|sy my ey Hy].
- destruct x as [sx|sx|sx px Hx|sx mx ex Hx]; reflexivity.
- destruct H as [H|[H|[H _]]]; try discriminate H.
  destruct x as [sx|sx|sx px Hx|sx mx ex Hx]; try discriminate H; reflexivity.
- destruct x as [sx|sx|sx px Hx|sx mx ex Hx]; reflexivity.
- destruct H as [H|[H|[_ H]]]; [|discriminate H|now elim (finite_nonzero_val sy my ey Hy)].
  destruct x as [sx|sx|sx px Hx|sx mx ex Hx]; try discriminate H; reflexivity.
Qed.

(* A finite number over an infinity is a zero. *)
Lemma div_inf_den :
  forall (x : float) (s : bool), fin x -> zero (fdiv x (B754_infinity prec emax s)).
Proof.
intros [sx|sx|sx px Hx|sx mx ex Hx] s F; try discriminate F; eexists; reflexivity.
Qed.

Lemma div_special :
  forall x y : float, ~ (fin x /\ fin y /\ b2r y <> 0) ->
  is_finite prec emax (fdiv x y) = false \/ zero (fdiv x y).
Proof.
intros x y K. destruct (finite_dec prec emax x) as [Fx|Fx].
- destruct y as [sy|sy|sy py Hy|sy my ey Hy].
  + left. apply div_not_finite. right. right. split; reflexivity.
  + right. now apply div_inf_den.
  + left. apply div_not_finite. right. left. reflexivity.
  + elim K. split; [exact Fx|split; [reflexivity|apply finite_nonzero_val]].
- left. apply div_not_finite. now left.
Qed.

Lemma div_spec :
  forall x y : float, fin x -> fin y -> b2r y <> 0 ->
  (fin (fdiv x y) <-> inrange (rnd (b2r x / b2r y))) /\
  (fin (fdiv x y) -> b2r (fdiv x y) = rnd (b2r x / b2r y)).
Proof.
intros x y Fx Fy Zy.
generalize (Bdiv_correct prec emax prec_gt_0_ prec_lt_emax_ nan_div BinarySingleNaN.mode_NE x y Zy).
change (Bdiv prec emax prec_gt_0_ prec_lt_emax_ nan_div BinarySingleNaN.mode_NE x y) with (fdiv x y).
change (round radix2 (SpecFloat.fexp prec emax)
          (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (b2r x / b2r y))
  with (rnd (b2r x / b2r y)).
unfold IeeeBridge.inrange.
destruct (Rlt_bool_spec (Rabs (rnd (b2r x / b2r y))) (bpow radix2 emax)) as [H|H].
- intros [E [F _]]. rewrite F, Fx. split; [split|]; auto.
- intros E. apply overflow_not_finite in E. rewrite E.
  split; [split|]; try discriminate. intros H'. lra.
Qed.

Lemma div_overflow :
  forall x y : float, fin x -> fin y -> b2r y <> 0 -> is_finite prec emax (fdiv x y) = false ->
  fdiv x y = B754_infinity prec emax (xorb (Bsign prec emax x) (Bsign prec emax y)).
Proof.
intros x y Fx Fy Zy N.
generalize (Bdiv_correct prec emax prec_gt_0_ prec_lt_emax_ nan_div BinarySingleNaN.mode_NE x y Zy).
change (Bdiv prec emax prec_gt_0_ prec_lt_emax_ nan_div BinarySingleNaN.mode_NE x y) with (fdiv x y).
change (round radix2 (SpecFloat.fexp prec emax)
          (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (b2r x / b2r y))
  with (rnd (b2r x / b2r y)).
destruct (Rlt_bool_spec (Rabs (rnd (b2r x / b2r y))) (bpow radix2 emax)) as [H|H].
- intros [_ [F _]]. rewrite F in N. congruence.
- intros E. rewrite overflow_NE in E. now apply B2FF_inf_inv.
Qed.

(* The sign of a quotient of two nonzero numbers. *)
Lemma sign_div :
  forall X Y : R, X <> 0 -> Y <> 0 ->
  xorb (Rlt_bool X 0) (Rlt_bool Y 0) = Rlt_bool (X / Y) 0.
Proof.
intros X Y ZX ZY. unfold Rdiv.
destruct (Rlt_or_le X 0) as [LX|LX]; destruct (Rlt_or_le Y 0) as [LY|LY].
- assert (/ Y < 0) by (apply Rinv_lt_0_compat; lra).
  rewrite (Rlt_bool_true X), (Rlt_bool_true Y), (Rlt_bool_false (X * / Y)) by nra. reflexivity.
- assert (0 < / Y) by (apply Rinv_0_lt_compat; lra).
  rewrite (Rlt_bool_true X), (Rlt_bool_false Y), (Rlt_bool_true (X * / Y)) by nra. reflexivity.
- assert (/ Y < 0) by (apply Rinv_lt_0_compat; lra).
  assert (0 < X) by lra.
  rewrite (Rlt_bool_false X), (Rlt_bool_true Y), (Rlt_bool_true (X * / Y)) by nra. reflexivity.
- assert (0 < / Y) by (apply Rinv_0_lt_compat; lra).
  assert (0 < X) by lra.
  rewrite (Rlt_bool_false X), (Rlt_bool_false Y), (Rlt_bool_false (X * / Y)) by nra. reflexivity.
Qed.

(* The sign bit of a finite number that is not zero is the sign of its value. *)
Lemma sign_val : forall x : float, fin x -> b2r x <> 0 -> Bsign prec emax x = Rlt_bool (b2r x) 0.
Proof.
intros x Fx Zx. destruct (Rlt_or_le (b2r x) 0) as [L|L].
- rewrite (neg_sign prec emax x L). symmetry. now apply Rlt_bool_true.
- rewrite (pos_sign prec emax x) by lra. symmetry. now apply Rlt_bool_false.
Qed.

(* eq t 0 is true exactly for the two zeros. *)
Lemma eq_pzero_zero : forall t : float, feq t pzero = true -> zero t.
Proof.
intros t E. destruct t as [s|s|s p H|s m e H].
- now exists s.
- destruct s; discriminate E.
- discriminate E.
- exfalso. rewrite (eq_finite prec emax (B754_finite prec emax s m e H) pzero eq_refl eq_refl) in E.
  destruct (Req_bool_spec (b2r (B754_finite prec emax s m e H)) (b2r pzero)) as [K|K];
    [|discriminate E].
  apply (finite_nonzero_val s m e H). exact K.
Qed.

Lemma zero_eq_pzero : forall t : float, zero t -> feq t pzero = true.
Proof. intros t [s ->]. destruct s; reflexivity. Qed.

Lemma eq_pzero_inf : forall s : bool, feq (B754_infinity prec emax s) pzero = false.
Proof. intros [|]; reflexivity. Qed.

(* The quotient of the leading limbs, made canonical by the fix-up: when its rounded real
   result is not zero, t is not a zero, and times_inf t is the infinity of the sign of the
   exact quotient, whether the division overflowed or not. *)
Lemma lead_div :
  forall x y : float, fin x -> fin y -> b2r y <> 0 -> rnd (b2r x / b2r y) <> 0 ->
  feq (fdiv x y) pzero = false /\
  times_inf (fdiv x y) = B754_infinity prec emax (Rlt_bool (b2r x / b2r y) 0).
Proof.
intros x y Fx Fy Zy Z.
destruct (div_spec x y Fx Fy Zy) as [_ S2].
destruct (finite_dec prec emax (fdiv x y)) as [F|F].
- split.
  + rewrite (eq_finite prec emax (fdiv x y) pzero F eq_refl), (S2 F).
    destruct (Req_bool_spec (rnd (b2r x / b2r y)) (b2r pzero)) as [K|K]; trivial.
    now elim Z.
  + rewrite (times_inf_sign prec emax nan_mult (fdiv x y) F) by (rewrite (S2 F); exact Z).
    rewrite (S2 F). f_equal. exact (rnd_sign prec emax _ Z).
- assert (ZX : b2r x <> 0).
  { intros K. apply Z. rewrite K. unfold Rdiv. rewrite Rmult_0_l. apply round_0.
    auto with typeclass_instances. }
  rewrite (div_overflow x y Fx Fy Zy F), times_inf_inf. split.
  + apply eq_pzero_inf.
  + f_equal. rewrite (sign_val x Fx ZX), (sign_val y Fy Zy). now apply sign_div.
Qed.

(** * The square root *)

Lemma sqrt_correct :
  forall x : float,
  b2r (fsqrt x) = rnd (sqrt (b2r x)) /\
  is_finite prec emax (fsqrt x) =
    match x with B754_zero _ => true | B754_finite false _ _ _ => true | _ => false end.
Proof.
intros x.
destruct (Bsqrt_correct prec emax prec_gt_0_ prec_lt_emax_ nan_sqrt BinarySingleNaN.mode_NE x)
  as [E [F _]].
split; [exact E|exact F].
Qed.

Lemma sqrt_spec :
  forall x : float, fin x -> 0 < b2r x -> fin (fsqrt x) /\ b2r (fsqrt x) = rnd (sqrt (b2r x)).
Proof.
intros x Fx Px. destruct (sqrt_correct x) as [E F]. split; [|exact E].
rewrite F. destruct x as [s|s|s p H|[|] m e H]; try discriminate Fx; trivial.
generalize (finite_sign_neg prec emax m e H). lra.
Qed.

Lemma sqrt_finite_inv : forall x : float, fin (fsqrt x) -> fin x /\ 0 <= b2r x.
Proof.
intros x Fs. destruct (sqrt_correct x) as [_ F]. rewrite F in Fs.
destruct x as [s|s|s p H|[|] m e H]; try discriminate Fs.
- split; [reflexivity|simpl; lra].
- split; [reflexivity|]. generalize (finite_sign_pos prec emax m e H). lra.
Qed.

Lemma sqrt_special :
  forall x : float, ~ (fin x /\ 0 < b2r x) ->
  is_finite prec emax (fsqrt x) = false \/ zero (fsqrt x).
Proof.
intros x K. destruct (sqrt_correct x) as [_ F].
destruct x as [s|s|s p H|[|] m e H].
- right. exists s. reflexivity.
- left. rewrite F. reflexivity.
- left. rewrite F. reflexivity.
- left. rewrite F. reflexivity.
- elim K. split; [reflexivity|]. apply finite_sign_pos.
Qed.

(** * Products and constants *)

Lemma prod_spec :
  forall x y : float, fin x -> fin y ->
  (fin (prod x y) <-> inrange (rnd (b2r x * b2r y + 0))) /\
  (fin (prod x y) -> b2r (prod x y) = rnd (b2r x * b2r y + 0)).
Proof.
intros x y Fx Fy. unfold IeeeOperations.prod.
change (rnd (b2r x * b2r y + 0)) with (rnd (b2r x * b2r y + b2r pzero)).
apply (fma_spec prec emax nan_fma); trivial.
Qed.

Lemma fms_spec :
  forall x y z : float, fin x -> fin y -> fin z ->
  (fin (fms x y z) <-> inrange (rnd (b2r x * b2r y + - b2r z))) /\
  (fin (fms x y z) -> b2r (fms x y z) = rnd (b2r x * b2r y + - b2r z)).
Proof.
intros x y z Fx Fy Fz. unfold IeeeOperations.fms.
replace (- b2r z) with (b2r (neg z)) by (unfold IeeeOperations.neg; apply B2R_Bopp).
apply (fma_spec prec emax nan_fma); trivial.
rewrite (neg_finite prec emax nan_opp). exact Fz.
Qed.

Lemma fms_finite_inv : forall x y z : float, fin (fms x y z) -> fin x /\ fin y /\ fin z.
Proof.
intros x y z H. unfold IeeeOperations.fms in H. apply (fma_finite_inv prec emax nan_fma) in H.
rewrite (neg_finite prec emax nan_opp) in H. exact H.
Qed.

Lemma prod_finite_inv : forall x y : float, fin (prod x y) -> fin x /\ fin y.
Proof.
intros x y H. unfold IeeeOperations.prod in H. apply (fma_finite_inv prec emax nan_fma) in H.
tauto.
Qed.

(* The product of a zero by a finite number is a finite number of value zero. *)
Lemma prod_zero :
  forall x y : float, fin x -> fin y -> b2r x = 0 -> fin (prod x y) /\ b2r (prod x y) = 0.
Proof.
intros x y Fx Fy Z. destruct (prod_spec x y Fx Fy) as [S1 S2].
assert (R : rnd (b2r x * b2r y + 0) = 0).
{ rewrite Z, Rmult_0_l, Rplus_0_r. apply round_0. auto with typeclass_instances. }
assert (F : fin (prod x y)).
{ apply S1. rewrite R. unfold IeeeBridge.inrange. rewrite Rabs_R0. apply bpow_gt_0. }
split; [exact F|]. rewrite (S2 F). exact R.
Qed.

(* The constant 2 of the square root: a finite number of value 2, which is also the value
   of the constant of the real model. *)
Lemma const_two :
  fin (IeeeModel.up_bound_dot_1_2 prec emax) /\
  b2r (IeeeModel.up_bound_dot_1_2 prec emax) = up_bound_dot_1_2 emin prec /\
  up_bound_dot_1_2 emin prec = 2.
Proof.
assert (F2 : format 2).
{ change 2 with (bpow radix2 1). apply generic_format_bpow. unfold FLT_exp. lia. }
assert (E2 : up_bound_dot_1_2 emin prec = 2).
{ unfold up_bound_dot_1_2. apply round_generic; auto with typeclass_instances. }
assert (LT : 2 < bpow radix2 emax).
{ change 2 with (bpow radix2 1). apply bpow_lt. lia. }
unfold IeeeModel.up_bound_dot_1_2.
destruct (const_of_RU prec emax 2 2 ltac:(lra) (Rle_refl _) F2 LT) as [F [E _]].
fold (up_bound_dot_1_2 emin prec) in F, E |- *.
split; [exact F|split; [exact E|exact E2]].
Qed.

(** * Rounding, and the constants of the range *)

Lemma rnd_err_le : forall v, Rabs (rnd v - v) <= u prec * Rabs v + / 2 * eta emin.
Proof. intros v. exact (rn_err emin prec v). Qed.

(* A bound on a number gives a bound on its rounding. *)
Lemma rnd_abs_lin :
  forall v B, Rabs v <= B -> Rabs (rnd v) <= B + u prec * B + / 2 * eta emin.
Proof.
intros v B HB. generalize (rnd_err_le v). intros E.
assert (u0 : 0 <= u prec) by apply bpow_ge_0.
assert (T : Rabs (rnd v) <= Rabs v + Rabs (rnd v - v)).
{ replace (rnd v) with (v + (rnd v - v)) at 1 by ring. apply Rabs_triang. }
assert (K : u prec * Rabs v <= u prec * B) by (apply Rmult_le_compat_l; lra).
lra.
Qed.

(* A number of the format that is not zero is at least eta in magnitude. *)
Lemma eta_le_abs : forall A, format A -> A <> 0 -> eta emin <= Rabs A.
Proof.
intros A F Z. destruct (Rle_or_lt (eta emin) (Rabs A)) as [K|K]; trivial.
elim Z. exact (format_lt_eta emin prec A F K).
Qed.

Lemma u_le_16 : (4 <= prec)%Z -> u prec <= / 16.
Proof.
intros Hp. unfold u. change (/ 16) with (bpow radix2 (-4)). apply bpow_le. lia.
Qed.

Lemma eta_le_64 : (4 <= prec)%Z -> eta emin <= / 64.
Proof.
intros Hp. unfold eta. change (/ 64) with (bpow radix2 (-6)). apply bpow_le. lia.
Qed.

Lemma U_eq : U = 2 * u prec * H.
Proof.
unfold u. replace (emax - prec)%Z with (1 + (- prec + (emax - 1)))%Z by ring.
rewrite 2!bpow_plus, pow2_1. ring.
Qed.

Lemma U_ge_2 : 2 <= U.
Proof. change 2 with (bpow radix2 1). apply bpow_le. lia. Qed.

Lemma H_ge_8U : (4 <= prec)%Z -> 8 * U <= H.
Proof.
intros Hp. change 8 with (bpow radix2 3). rewrite <- bpow_plus. apply bpow_le. lia.
Qed.

Lemma Omega_2H : Omega = 2 * H - U.
Proof. unfold IeeeBridge.Omega. rewrite (top_half emax). ring. Qed.

(* The product of eta by a number of the range is at most 2^(3 - prec). *)
Lemma eta_Omega : (4 <= prec)%Z -> forall m, Rabs m <= Omega -> Rabs m * eta emin <= / 2.
Proof.
intros Hp m Hm.
assert (E : 2 * H * eta emin = bpow radix2 (3 - prec)).
{ unfold eta. rewrite <- (top_half emax), <- bpow_plus. f_equal. lia. }
assert (K : bpow radix2 (3 - prec) <= / 2).
{ change (/ 2) with (bpow radix2 (-1)). apply bpow_le. lia. }
assert (e0 : 0 < eta emin) by apply bpow_gt_0.
generalize (bpow_gt_0 radix2 (emax - prec)). intros U0.
rewrite Omega_2H in Hm.
assert (Rabs m * eta emin <= 2 * H * eta emin) by (apply Rmult_le_compat_r; lra).
lra.
Qed.

(* The leading limb of a normalized pair whose sum is at most 3/2 H is in range. *)
Lemma lead_inrange :
  (4 <= prec)%Z ->
  forall Z0 Z1, normalized_2 emin prec Z0 Z1 -> Rabs (Z0 + Z1) <= 3 / 2 * H -> inrange Z0.
Proof.
intros Hp Z0 Z1 N HZ. unfold IeeeBridge.inrange. rewrite (top_half emax).
generalize (normalized_2_head_le prec emax Z0 Z1 N) (u_le_16 Hp) (bpow_gt_0 radix2 (emax - 1)).
intros K u16 H0.
assert (u0 : 0 <= u prec) by apply bpow_ge_0.
assert (P : u prec * Rabs Z0 <= / 16 * Rabs Z0) by (apply Rmult_le_compat_r; [apply Rabs_pos|lra]).
lra.
Qed.

(* The sign of a normalized pair is that of its leading limb. *)
Lemma normalized_sign :
  forall X0 X1, normalized_2 emin prec X0 X1 -> X0 <> 0 ->
  X0 + X1 <> 0 /\ Rlt_bool (X0 + X1) 0 = Rlt_bool X0 0.
Proof.
intros X0 X1 N Z. destruct (Rlt_or_le X0 0) as [L|L].
- generalize (normalized_2_neg emin prec X0 X1 N L). intros K.
  rewrite (Rlt_bool_true X0), (Rlt_bool_true (X0 + X1)) by lra. split; [lra|reflexivity].
- generalize (normalized_2_pos emin prec X0 X1 N ltac:(lra)). intros K.
  rewrite (Rlt_bool_false X0), (Rlt_bool_false (X0 + X1)) by lra. split; [lra|reflexivity].
Qed.

(** * Fast2Sum in the IEEE model, after any two finite operands *)

(* Fast2Sum on two finite numbers: its sum is finite when its rounded real sum is in
   range, and then, when the real model returns a normalized pair, its second value is
   finite too and the two are those of the real model (IeeeBridge.f2s_tail_range). *)
Lemma f2s_step :
  forall a b : float,
  let '(s, e) := IeeeModel.fast_two_sum prec emax nan_plus nan_minus a b in
  (fin s -> fin a /\ fin b) /\
  (fin a -> fin b ->
   (fin s <-> inrange (rnd (b2r a + b2r b))) /\
   (fin s ->
    normalized_2 emin prec (fst (fast_two_sum emin prec tie_even (b2r a) (b2r b)))
                           (snd (fast_two_sum emin prec tie_even (b2r a) (b2r b))) ->
    fin e /\ (b2r s, b2r e) = fast_two_sum emin prec tie_even (b2r a) (b2r b))).
Proof.
intros a b. unfold IeeeModel.fast_two_sum. cbv zeta.
split.
- intros F. exact (add_finite_inv prec emax nan_plus a b F).
- intros Fa Fb. destruct (add_spec prec emax nan_plus a b Fa Fb) as [I1 V1].
  split; [exact I1|].
  intros Fs Nn. assert (Es := V1 Fs).
  unfold fast_two_sum in Nn |- *. cbv zeta in Nn |- *. cbn [fst snd] in Nn.
  assert (Hb : Rabs (b2r b) <= bpow radix2 emax - bpow radix2 (emax - prec)).
  { apply abs_B2R_le_emax_minus_prec. exact prec_gt_0_. }
  assert (Is : inrange (rnd (b2r a + b2r b))) by (rewrite <- Es; apply b2r_inrange).
  destruct (f2s_tail_range prec emax (b2r a) (b2r b) Hb Is Nn) as [Iz It].
  destruct (sub_spec prec emax nan_minus (add a b) a Fs Fa) as [I2 V2].
  rewrite Es in I2, V2.
  assert (Fz : fin (sub (add a b) a)) by now apply I2.
  destruct (sub_spec prec emax nan_minus b (sub (add a b) a) Fb Fz) as [I3 V3].
  rewrite (V2 Fz) in I3, V3.
  assert (Fe : fin (sub b (sub (add a b) a))) by now apply I3.
  split; [exact Fe|]. rewrite Es, (V3 Fe). reflexivity.
Qed.

(** * The fix-up of a quotient *)

Definition fixup_div (z0 z1 t : float) : float * float :=
  let az := fabs z0 in
  let f := flt az pinf in
  let r0 := times_inf t in
  let tz := feq t pzero in
  let s0 := if tz then t else r0 in
  let n := feq s0 s0 in
  let s1 := if n then pzero else s0 in
  let w0 := if f then z0 else s0 in
  let w1 := if f then z1 else s1 in
  (w0, w1).

Lemma fixup_div_fin : forall z0 z1 t : float, fin z0 -> fixup_div z0 z1 t = (z0, z1).
Proof.
intros z0 z1 t F. unfold fixup_div. cbv zeta. rewrite lt_abs_pinf, F. reflexivity.
Qed.

Lemma fixup_div_zero :
  forall z0 z1 t : float, is_finite prec emax z0 = false -> zero t ->
  fixup_div z0 z1 t = (t, pzero).
Proof.
intros z0 z1 t F Z. unfold fixup_div. cbv zeta.
rewrite lt_abs_pinf, F, (zero_eq_pzero t Z), eq_self.
destruct Z as [s ->]. reflexivity.
Qed.

Lemma fixup_div_other :
  forall z0 z1 t : float, is_finite prec emax z0 = false -> feq t pzero = false ->
  fixup_div z0 z1 t =
  (times_inf t, if feq (times_inf t) (times_inf t) then pzero else times_inf t).
Proof.
intros z0 z1 t F Z. unfold fixup_div. cbv zeta. rewrite lt_abs_pinf, F, Z. reflexivity.
Qed.

Lemma canonical_2_zero : forall t : float, zero t -> canonical_2 t pzero.
Proof.
intros t [s ->]. left. split; [reflexivity|split; [reflexivity|]].
simpl. split; [apply generic_format_0|split; [apply generic_format_0|]].
unfold RN. rewrite Rplus_0_r. symmetry. apply round_0. auto with typeclass_instances.
Qed.

(* The five statements of a full quotient, from five facts about its core. *)
Lemma full_template_div :
  forall (z0 z1 t : float) (opok cond : Prop) (P : float -> float -> Prop) (s : bool),
  (fin z0 -> opok) ->
  (opok -> fin z0 -> fin z1 /\ normalized_2 emin prec (b2r z0) (b2r z1) /\ P z0 z1) ->
  (opok -> cond -> fin z0) ->
  (opok -> is_finite prec emax z0 = false ->
   feq t pzero = false /\ times_inf t = B754_infinity prec emax s) ->
  (~ opok -> is_finite prec emax t = false \/ zero t) ->
  let '(w0, w1) := fixup_div z0 z1 t in
  canonical_2 w0 w1 /\
  (opok -> fin w0 -> fin w1 /\ normalized_2 emin prec (b2r w0) (b2r w1) /\ P w0 w1) /\
  (opok -> cond -> fin w0) /\
  (opok -> ~ fin w0 -> w0 = B754_infinity prec emax s /\ w1 = pzero) /\
  (~ opok -> canonical_of_zero t w0 w1).
Proof.
intros z0 z1 t opok cond P s Hcone Hcorr Hthr Hlead Hnf.
destruct (finite_dec prec emax z0) as [Fz|Fz].
- rewrite (fixup_div_fin z0 z1 t Fz).
  assert (O : opok) by now apply Hcone.
  destruct (Hcorr O Fz) as [F1 [N B]].
  split; [|split; [|split; [|split]]].
  + left. split; [exact Fz|split; [exact F1|exact N]].
  + intros _ _. split; [exact F1|split; [exact N|exact B]].
  + intros _ _. exact Fz.
  + intros _ K. now elim K.
  + intros K. now elim K.
- assert (NC : opok -> cond -> False).
  { intros O C. generalize (Hthr O C). congruence. }
  destruct (feq t pzero) eqn:Tz.
  + (* a zero t stays *)
    assert (Zt : zero t) by now apply eq_pzero_zero.
    rewrite (fixup_div_zero z0 z1 t Fz Zt).
    split; [|split; [|split; [|split]]].
    * now apply canonical_2_zero.
    * intros O _. destruct (Hlead O Fz) as [K _]. discriminate K.
    * intros O C. now elim (NC O C).
    * intros O _. destruct (Hlead O Fz) as [K _]. discriminate K.
    * intros _. right. split; [exact Zt|split; reflexivity].
  + rewrite (fixup_div_other z0 z1 t Fz Tz).
    destruct (times_inf_cases prec emax nan_mult t) as [N|[s' E]].
    * rewrite eq_self, N. cbn [negb].
      split; [|split; [|split; [|split]]].
      -- right. right. split; exact N.
      -- intros _ F. apply nan_not_finite in N. congruence.
      -- intros O C. now elim (NC O C).
      -- intros O _. destruct (Hlead O Fz) as [_ K]. rewrite K in N. discriminate N.
      -- intros K. destruct (Hnf K) as [Nt|Zt].
         ++ destruct (not_finite_cases prec emax t Nt) as [Nt'|[s'' Et]].
            ** left. left. split; [exact Nt'|split; exact N].
            ** exfalso. rewrite Et, times_inf_inf in N. discriminate N.
         ++ rewrite (zero_eq_pzero t Zt) in Tz. discriminate Tz.
    * rewrite E, eq_self. cbn [negb is_nan].
      split; [|split; [|split; [|split]]].
      -- right. left. split. now exists s'. now exists false.
      -- intros _ F. discriminate F.
      -- intros O C. now elim (NC O C).
      -- intros O _. destruct (Hlead O Fz) as [_ K]. rewrite K in E. inversion E.
         split; reflexivity.
      -- intros K. destruct (Hnf K) as [Nt|Zt].
         ++ destruct (not_finite_cases prec emax t Nt) as [Nt'|[s'' Et]].
            ** exfalso. apply (times_inf_nan prec emax nan_mult) in Nt'. rewrite E in Nt'.
               discriminate Nt'.
            ** rewrite Et in E |- *. rewrite times_inf_inf in E. inversion E. subst.
               left. right. exists s'. split; [reflexivity|split; reflexivity].
         ++ rewrite (zero_eq_pzero t Zt) in Tz. discriminate Tz.
Qed.

(** * The fix-up of a square root *)

Definition fixup_sqrt (z0 z1 t : float) : float * float :=
  let az := fabs z0 in
  let f := flt az pinf in
  let n := feq t t in
  let r1 := if n then pzero else t in
  let w0 := if f then z0 else t in
  let w1 := if f then z1 else r1 in
  (w0, w1).

(* The three statements of the full square root, from three facts about its core. *)
Lemma full_template_sqrt :
  forall (z0 z1 t : float) (opok : Prop) (P : float -> float -> Prop),
  (fin z0 -> opok) ->
  (opok -> fin z0 /\ fin z1 /\ normalized_2 emin prec (b2r z0) (b2r z1) /\ P z0 z1) ->
  (~ opok -> is_finite prec emax t = false \/ zero t) ->
  let '(w0, w1) := fixup_sqrt z0 z1 t in
  canonical_2 w0 w1 /\
  (opok -> fin w0 /\ fin w1 /\ normalized_2 emin prec (b2r w0) (b2r w1) /\ P w0 w1) /\
  (~ opok -> canonical_of_zero t w0 w1).
Proof.
intros z0 z1 t opok P Hcone Hcorr Hnf.
destruct (finite_dec prec emax z0) as [Fz|Fz].
- assert (O : opok) by now apply Hcone.
  destruct (Hcorr O) as [_ [F1 [N B]]].
  unfold fixup_sqrt. cbv zeta. rewrite lt_abs_pinf, Fz.
  split; [|split].
  + left. split; [exact Fz|split; [exact F1|exact N]].
  + intros _. split; [exact Fz|split; [exact F1|split; [exact N|exact B]]].
  + intros K. now elim K.
- assert (NO : ~ opok).
  { intros O. destruct (Hcorr O) as [F _]. congruence. }
  unfold fixup_sqrt. cbv zeta. rewrite lt_abs_pinf, Fz, eq_self.
  destruct (Hnf NO) as [Nt|Zt].
  + destruct (not_finite_cases prec emax t Nt) as [N|[s' E]].
    * rewrite N. cbn [negb].
      split; [|split].
      -- right. right. split; exact N.
      -- intros O. now elim NO.
      -- intros _. left. left. split; [exact N|split; exact N].
    * rewrite E. cbn [negb is_nan].
      split; [|split].
      -- right. left. split. now exists s'. now exists false.
      -- intros O. now elim NO.
      -- intros _. left. right. exists s'. split; [reflexivity|split; reflexivity].
  + destruct Zt as [s' Et]. rewrite Et. cbn [negb is_nan].
    split; [|split].
    * apply canonical_2_zero. now exists s'.
    * intros O. now elim NO.
    * intros _. right. split; [now exists s'|split; reflexivity].
Qed.

End IeeeDivSqrtOps.
