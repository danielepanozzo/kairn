(* sqr_2 and sqr_2_full in the IEEE model (proofs/gen/IeeeModel.v).

   The kernel multiplies by the constant 2 (d = prod(x1, const up(2)), the exact doubling of
   rule R1), and the programs of proofs/theories/Program.v have no constants, so the generator
   writes no program for it. This file writes one, sqr_2_prog, with the constant as a third
   input: on [x0; x1; 2] its run is the kernel, in the IEEE model (sqr_2_runB) and in the real
   model (sqr_2_runR), both checked by computation. In every IEEE format of precision 2 or
   more the constant is the number 2 (two_val), finite.

   1. Bridge (sqr_2_bridge, sqr_2_values). If output limb 0 is finite then all seven values
      of the kernel are finite and equal, as real numbers, to those of the real model. Five
      are in the cone of z0, which is checked by computation; the tail of the final
      fast_two_sum is finite because the result of the real model is normalized
      (IeeeBridge.bridge_f2s, with Sqr22.sqr_2_correct).

   2. Correctness (sqr_2_values_correct). Hence, if z0 is finite: z1 is finite, z is
      normalized, and |z - x^2| <= 3u^2 x^2 + eta, with eta = 2^emin the smallest positive
      number of the IEEE format.

   3. No spurious overflow (sqr_2_values_finite). If x^2 <= 2^(emax - 1), half of 2^emax,
      then every value is finite. As for mul_2_2 (IeeeMul22.v), with H = 2^(emax - 1) and
      U = 2^(emax - prec) = 2u H: x0^2 <= x^2 / (1 - u)^2 <= H + 3U/2, so |ch| <= H + 2U;
      |cl1| <= U, |d| = |2 x1| <= U, |x0 d| <= 2u x0^2 <= 1.2 U, so |cl2| <= 4U;
      |ch + cl2| <= H + 6U <= Omega, and the tail is at most U.

   4. The full kernel (sqr_2_full_facts, sqr_2_full_correct): the five facts of
      IeeeFull.full_template, as for mul_2_2_full, with the one operand x in the place of
      both: a finite z0 means a finite x0 (the cone); at overflow the leading product x0 x0
      does not round to zero (sqr_2_range_zero: if it does, every value is zero or d, in
      range), so times_inf(prod(x0, x0)) is +infinity, the sign of x^2. *)
From Stdlib Require Import Reals ZArith List Arith Bool Lia Lra Psatz.
From Flocq Require Import Core Binary.
From Kairn.Gen Require Import Model Statements IeeeStatements.
From Kairn Require Import Format Normalized EFT Sqr22 Program IeeeBridge IeeeEFT IeeeVocabulary
  IeeeOps IeeeRange IeeeMul22 IeeeFull.
From Kairn Require IeeeOperations.
From Kairn.Gen Require IeeeModel.
Import ListNotations.
Open Scope R_scope.

(* The program of sqr_2, with the constant 2 as input 2. *)
Definition sqr_2_prog : list instr :=
  [ Iprod 0 0     (*  3 ch *)
  ; Ifms 0 0 3    (*  4 cl1 *)
  ; Iprod 1 2     (*  5 d *)
  ; Ifma 0 5 4    (*  6 cl2 *)
  ; Iadd 3 6      (*  7 z0 *)
  ; Isub 7 3      (*  8 zz *)
  ; Isub 6 8      (*  9 z1 *)
  ].

(* The program is the kernel of the real model. *)
Lemma sqr_2_runR :
  forall emin prec choice x0 x1,
  sqr_2 emin prec choice x0 x1 =
  (nth 7 (runR emin prec choice sqr_2_prog [x0; x1; Model.up_bound_dot_1_2 emin prec]) 0,
   nth 9 (runR emin prec choice sqr_2_prog [x0; x1; Model.up_bound_dot_1_2 emin prec]) 0).
Proof.
intros. cbv [sqr_2 two_prod fast_two_sum runR run stepR nth app sqr_2_prog].
reflexivity.
Qed.

Section IeeeSqr22.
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

Notation emin := (3 - emax - prec)%Z.
Notation fexp := (FLT_exp emin prec).
Notation format := (generic_format radix2 fexp).
Notation rnd := (round radix2 fexp (Znearest tie_even)).
Notation fin x := (is_finite prec emax x = true).
Notation b2r := (B2R prec emax).
Notation inrange := (inrange emax).
Notation Omega := (Omega prec emax).
Notation stB := (stepB prec emax nan_plus nan_minus nan_opp nan_fma).
Notation runB := (run stB).
Notation runR := (runR emin prec tie_even).
Notation d0 := (d0 prec emax).
Notation finite_all := (Forall (fun x : float => fin x)).
Notation H := (bpow radix2 (emax - 1)).
Notation U := (bpow radix2 (emax - prec)).
Notation two := (IeeeModel.up_bound_dot_1_2 prec emax).
Notation prod := (IeeeOperations.prod prec emax nan_fma).

Let Hprec : (0 < prec)%Z.
Proof. exact prec_gt_0_. Qed.
Let Hemax : (prec < emax)%Z.
Proof. exact prec_lt_emax_. Qed.

(* Every IEEE format of precision 2 or more contains 1/2: emin = 3 - emax - prec <= -1. *)
Lemma eta_half : (2 <= prec)%Z -> eta emin <= / 2.
Proof. intros Hp. unfold eta. rewrite <- pow2_m1. apply bpow_le. lia. Qed.

(* The constant: finite, and the number 2. *)
Lemma two_val : (2 <= prec)%Z -> fin two /\ b2r two = Model.up_bound_dot_1_2 emin prec.
Proof.
intros Hp. unfold IeeeModel.up_bound_dot_1_2. rewrite (up_two emin prec (eta_half Hp)).
apply (const_of_spec prec emax).
- change 2 with (bpow radix2 1). apply generic_format_bpow. unfold FLT_exp. lia.
- rewrite Rabs_pos_eq by lra. change 2 with (bpow radix2 1). apply bpow_lt. lia.
Qed.

Lemma two_is_2 : (2 <= prec)%Z -> b2r two = 2.
Proof. intros Hp. rewrite (proj2 (two_val Hp)). exact (up_two emin prec (eta_half Hp)). Qed.

(* The program is the kernel of the IEEE model. *)
Lemma sqr_2_runB :
  forall x0 x1 : float,
  IeeeModel.sqr_2 prec emax nan_plus nan_minus nan_opp nan_fma x0 x1 =
  (nth 7 (runB sqr_2_prog [x0; x1; two]) d0, nth 9 (runB sqr_2_prog [x0; x1; two]) d0).
Proof.
intros. cbv [IeeeModel.sqr_2 IeeeModel.two_prod IeeeModel.fast_two_sum run stepB nth app
             sqr_2_prog].
reflexivity.
Qed.

(** * Bridge *)

Theorem sqr_2_bridge :
  (4 <= prec)%Z ->
  forall x0 x1 : float, fin x0 -> fin x1 ->
  normalized_2 emin prec (b2r x0) (b2r x1) ->
  fin (nth 7 (runB sqr_2_prog [x0; x1; two]) d0) ->
  finite_all (runB sqr_2_prog [x0; x1; two]) /\
  map b2r (runB sqr_2_prog [x0; x1; two]) = runR sqr_2_prog [b2r x0; b2r x1; b2r two].
Proof.
intros Hp4 x0 x1 F0 F1 Nx Hz.
destruct (two_val ltac:(lia)) as [F2 V2].
apply (bridge_f2s_prog prec emax nan_plus nan_minus nan_opp nan_fma
         sqr_2_prog (firstn 4 sqr_2_prog) 3%nat 6%nat [x0; x1; two] 7%nat); trivial.
- repeat constructor; assumption.
- change (map b2r [x0; x1; two]) with [b2r x0; b2r x1; b2r two]. rewrite V2.
  generalize (sqr_2_correct emin prec Hp4 (b2r x0) (b2r x1) Nx (eta_half ltac:(lia))).
  rewrite sqr_2_runR. intros [N _]. exact N.
Qed.

Theorem sqr_2_values :
  (4 <= prec)%Z ->
  forall x0 x1 : float, fin x0 -> fin x1 ->
  normalized_2 emin prec (b2r x0) (b2r x1) ->
  let '(z0, z1) := IeeeModel.sqr_2 prec emax nan_plus nan_minus nan_opp nan_fma x0 x1 in
  fin z0 ->
  fin z1 /\ (b2r z0, b2r z1) = sqr_2 emin prec tie_even (b2r x0) (b2r x1).
Proof.
intros Hp4 x0 x1 F0 F1 Nx. rewrite sqr_2_runB. intros Hz.
destruct (sqr_2_bridge Hp4 x0 x1 F0 F1 Nx Hz) as [F M]. split.
- now apply nth_fin.
- destruct (two_val ltac:(lia)) as [_ V2]. rewrite V2 in M.
  rewrite sqr_2_runR. f_equal; now apply sim_nth.
Qed.

(** * Correctness *)

Theorem sqr_2_values_correct :
  (4 <= prec)%Z ->
  forall x0 x1 : float, fin x0 -> fin x1 ->
  normalized_2 emin prec (b2r x0) (b2r x1) ->
  let '(z0, z1) := IeeeModel.sqr_2 prec emax nan_plus nan_minus nan_opp nan_fma x0 x1 in
  fin z0 ->
  fin z1 /\
  normalized_2 emin prec (b2r z0) (b2r z1) /\
  Rabs ((b2r z0 + b2r z1) - ((b2r x0 + b2r x1) * (b2r x0 + b2r x1)))
  <= 3 * u prec ^ 2 * Rabs ((b2r x0 + b2r x1) * (b2r x0 + b2r x1)) + 1 * eta emin.
Proof.
intros Hp4 x0 x1 F0 F1 Nx.
generalize (sqr_2_values Hp4 x0 x1 F0 F1 Nx)
           (sqr_2_correct emin prec Hp4 (b2r x0) (b2r x1) Nx (eta_half ltac:(lia))).
destruct (IeeeModel.sqr_2 prec emax nan_plus nan_minus nan_opp nan_fma x0 x1) as [z0 z1].
intros B C Fz. destruct (B Fz) as [Fz1 E]. rewrite <- E in C. split. exact Fz1. exact C.
Qed.

(** * No spurious overflow *)

(* Every value of the real model is in range when x^2 is at most 2^(emax - 1). *)
Lemma sqr_2_range :
  (4 <= prec)%Z ->
  forall x0 x1 : float,
  normalized_2 emin prec (b2r x0) (b2r x1) ->
  Rabs ((b2r x0 + b2r x1) * (b2r x0 + b2r x1)) <= bpow radix2 (emax - 1) ->
  Forall inrange (runR sqr_2_prog [b2r x0; b2r x1; b2r two]).
Proof.
intros Hp4 x0 x1 Nx Hxx.
assert (V2 : b2r two = 2) by (apply two_is_2; lia).
(* powers of two *)
assert (U0 : 0 < U) by apply bpow_gt_0.
assert (H0 : 0 < H) by apply bpow_gt_0.
assert (T1 : bpow radix2 emax = 2 * H) by apply top_half.
assert (u0 : 0 < u prec) by apply bpow_gt_0.
assert (u16 : u prec <= / 16).
{ unfold u. change (/ 16) with (bpow radix2 (-4)). apply bpow_le. lia. }
assert (T2 : U = 2 * u prec * H).
{ unfold u. replace (emax - prec)%Z with (1 + (- prec + (emax - 1)))%Z by ring.
  rewrite 2!bpow_plus, pow2_1. ring. }
assert (HU8 : 8 * U <= H) by (rewrite T2; nra).
assert (T4 : 4 * U = bpow radix2 (emax - prec + 2)).
{ rewrite bpow_plus, pow2_2. ring. }
assert (EO : Omega = 2 * H - U).
{ unfold IeeeBridge.Omega. now rewrite T1. }
(* the operand *)
generalize (normalized_2_tail_rel emin prec (b2r x0) (b2r x1) Nx)
           (normalized_2_head_le prec emax (b2r x0) (b2r x1) Nx)
           (tail_le_half_U prec emax x0 x1 Nx) (b2r_format prec emax x1).
set (X0 := b2r x0) in *. set (X1 := b2r x1) in *.
intros HX1 HX HX1U FX1.
generalize (Rabs_pos X0) (Rabs_pos X1). intros A0 A1.
(* the leading product is at most H + 3U/2 *)
set (P := Rabs X0 * Rabs X0).
assert (P0 : 0 <= P) by (unfold P; nra).
assert (HP1 : (1 - u prec) ^ 2 * P <= H).
{ apply Rle_trans with (2 := Hxx). rewrite Rabs_mult. unfold P.
  replace ((1 - u prec) ^ 2 * (Rabs X0 * Rabs X0))
    with (((1 - u prec) * Rabs X0) * ((1 - u prec) * Rabs X0)) by ring.
  apply Rmult_le_compat; trivial; nra. }
assert (K : 1 <= (1 - u prec) ^ 2 * (1 + 3 * u prec)) by nra.
assert (HP : P <= H + 3 / 2 * U).
{ apply Rle_trans with (P * ((1 - u prec) ^ 2 * (1 + 3 * u prec))). nra.
  replace (P * ((1 - u prec) ^ 2 * (1 + 3 * u prec)))
    with ((1 - u prec) ^ 2 * P * (1 + 3 * u prec)) by ring.
  replace (H + 3 / 2 * U) with (H * (1 + 3 * u prec)) by (rewrite T2; field).
  apply Rmult_le_compat_r; lra. }
assert (HuP : u prec * P <= 6 / 10 * U).
{ rewrite T2 in HP |- *. nra. }
assert (HX0X0 : Rabs (X0 * X0) = P) by apply Rabs_mult.
(* the cross term x0 (2 x1) *)
assert (HX0X1 : Rabs X0 * Rabs X1 <= u prec * P).
{ unfold P. replace (u prec * (Rabs X0 * Rabs X0)) with (Rabs X0 * (u prec * Rabs X0)) by ring.
  apply Rmult_le_compat_l; assumption. }
assert (HX0d : Rabs (X0 * (X1 * 2)) <= 12 / 10 * U).
{ rewrite 2!Rabs_mult, (Rabs_pos_eq 2) by lra. lra. }
(* the values, by their names in the kernel *)
cbv [IeeeBridge.runR run stepR nth app sqr_2_prog].
set (ch := rnd (X0 * X0 + 0)). set (cl1 := rnd (X0 * X0 + - ch)).
set (d := rnd (X1 * b2r two + 0)). set (cl2 := rnd (X0 * d + cl1)).
set (z0 := rnd (ch + cl2)). set (zz := rnd (z0 - ch)). set (z1 := rnd (cl2 - zz)).
(* two_prod(x0, x0) *)
assert (Ich : inrange ch).
{ apply (rnd_le_Omega prec emax). rewrite Rplus_0_r, HX0X0, EO. lra. }
assert (Hch : Rabs ch <= H + 2 * U).
{ generalize (round_error_top prec emax (X0 * X0 + 0) Ich). fold ch. intros E.
  replace ch with ((ch - (X0 * X0 + 0)) + X0 * X0) by ring.
  apply Rle_trans with (1 := Rabs_triang _ _). rewrite HX0X0. lra. }
assert (Hcl1 : Rabs cl1 <= U) by exact (two_prod_error_le prec emax X0 X0 Ich).
assert (Icl1 : inrange cl1).
{ apply (le_bpow_inrange emax) with (emax - prec)%Z. lia. exact Hcl1. }
(* the doubling, exact *)
assert (Ed : d = X1 * 2).
{ unfold d. rewrite V2, Rplus_0_r. apply round_generic; auto with typeclass_instances.
  now apply (fmt_double emin prec). }
assert (Id : inrange d).
{ apply (le_bpow_inrange emax) with (emax - prec)%Z. lia.
  rewrite Ed, Rabs_mult, (Rabs_pos_eq 2) by lra. lra. }
(* fma(x0, d, cl1) *)
assert (Hcl2 : Rabs cl2 <= 4 * U).
{ rewrite T4. apply (RN_abs_le_bpow emin prec). rewrite <- T4, Ed.
  apply Rle_trans with (1 := Rabs_triang _ _). lra. }
assert (Icl2 : inrange cl2).
{ apply (le_bpow_inrange emax) with (emax - prec + 2)%Z. lia. now rewrite <- T4. }
(* fast_two_sum(ch, cl2) *)
assert (Iz0 : inrange z0).
{ apply (rnd_le_Omega prec emax). rewrite EO.
  apply Rle_trans with (1 := Rabs_triang _ _). lra. }
assert (FS : inrange zz /\ Rabs z1 <= U).
{ apply (fast_two_sum_call_range prec emax ch cl2); trivial.
  - apply generic_format_round; auto with typeclass_instances.
  - rewrite EO. lra. }
destruct FS as [Izz Hz1].
assert (Iz1 : inrange z1).
{ apply (le_bpow_inrange emax) with (emax - prec)%Z. lia. exact Hz1. }
repeat constructor; trivial; apply b2r_inrange.
Qed.

Theorem sqr_2_values_finite :
  (4 <= prec)%Z ->
  forall x0 x1 : float, fin x0 -> fin x1 ->
  normalized_2 emin prec (b2r x0) (b2r x1) ->
  Rabs ((b2r x0 + b2r x1) * (b2r x0 + b2r x1)) <= bpow radix2 (emax - 1) ->
  finite_all (runB sqr_2_prog [x0; x1; two]) /\
  let '(z0, z1) := IeeeModel.sqr_2 prec emax nan_plus nan_minus nan_opp nan_fma x0 x1 in
  fin z0 /\ fin z1.
Proof.
intros Hp4 x0 x1 F0 F1 Nx Hxx.
destruct (two_val ltac:(lia)) as [F2 _].
assert (Fe : finite_all [x0; x1; two]) by (repeat constructor; assumption).
assert (F : finite_all (runB sqr_2_prog [x0; x1; two])).
{ apply (run_sim prec emax nan_plus nan_minus nan_opp nan_fma sqr_2_prog _ Fe).
  now apply sqr_2_range. }
split. exact F. rewrite sqr_2_runB. split; now apply nth_fin.
Qed.

(* When the leading product rounds to zero, every value of the real model is in range: all
   are zero but d = 2 x1. *)
Lemma sqr_2_range_zero :
  (4 <= prec)%Z ->
  forall x0 x1 : float,
  normalized_2 emin prec (b2r x0) (b2r x1) ->
  rnd (b2r x0 * b2r x0 + 0) = 0 ->
  Forall inrange (runR sqr_2_prog [b2r x0; b2r x1; b2r two]).
Proof.
intros Hp4 x0 x1 Nx Hch.
assert (V2 : b2r two = 2) by (apply two_is_2; lia).
assert (U0 : 0 < U) by apply bpow_gt_0.
assert (u0 : 0 < u prec) by apply bpow_gt_0.
assert (u16 : u prec <= / 16).
{ unfold u. change (/ 16) with (bpow radix2 (-4)). apply bpow_le. lia. }
assert (I0 : inrange 0).
{ unfold IeeeBridge.inrange. rewrite Rabs_R0. apply bpow_gt_0. }
assert (Hp : Rabs (b2r x0 * b2r x0) <= bpow radix2 (emin - 1)).
{ apply (rnd_zero_inv prec emax). now rewrite Rplus_0_r in Hch. }
generalize (normalized_2_tail_rel emin prec (b2r x0) (b2r x1) Nx)
           (tail_le_half_U prec emax x0 x1 Nx) (b2r_format prec emax x1).
set (X0 := b2r x0) in *. set (X1 := b2r x1) in *.
intros HX1 HX1U FX1.
generalize (Rabs_pos X0) (Rabs_pos X1) (bpow_gt_0 radix2 (emin - 1)). intros A0 A1 B0.
assert (R0 : rnd 0 = 0) by (apply round_0; auto with typeclass_instances).
cbv [IeeeBridge.runR run stepR nth app sqr_2_prog].
set (ch := rnd (X0 * X0 + 0)) in *. set (cl1 := rnd (X0 * X0 + - ch)).
set (d := rnd (X1 * b2r two + 0)). set (cl2 := rnd (X0 * d + cl1)).
set (z0 := rnd (ch + cl2)). set (zz := rnd (z0 - ch)). set (z1 := rnd (cl2 - zz)).
assert (Ecl1 : cl1 = 0).
{ unfold cl1. rewrite Hch, Ropp_0. exact Hch. }
assert (Ed : d = X1 * 2).
{ unfold d. rewrite V2, Rplus_0_r. apply round_generic; auto with typeclass_instances.
  now apply (fmt_double emin prec). }
assert (Id : inrange d).
{ apply (le_bpow_inrange emax) with (emax - prec)%Z. lia.
  rewrite Ed, Rabs_mult, (Rabs_pos_eq 2) by lra. lra. }
(* |x0 (2 x1)| <= 2u x0^2 <= 2u 2^(emin - 1) *)
assert (Ecl2 : cl2 = 0).
{ unfold cl2. rewrite Ecl1, Rplus_0_r, Ed. apply (RN_small_zero emin prec).
  rewrite Rabs_mult in Hp. rewrite 2!Rabs_mult, (Rabs_pos_eq 2) by lra.
  assert (K : Rabs X0 * Rabs X1 <= u prec * (Rabs X0 * Rabs X0)).
  { replace (u prec * (Rabs X0 * Rabs X0)) with (Rabs X0 * (u prec * Rabs X0)) by ring.
    apply Rmult_le_compat_l; assumption. }
  assert (K2 : u prec * (Rabs X0 * Rabs X0) <= u prec * bpow radix2 (emin - 1)).
  { apply Rmult_le_compat_l; lra. }
  nra. }
assert (Ez0 : z0 = 0).
{ unfold z0. rewrite Hch, Ecl2, Rplus_0_r. exact R0. }
assert (Ezz : zz = 0).
{ unfold zz. rewrite Ez0, Hch, Rminus_0_r. exact R0. }
assert (Ez1 : z1 = 0).
{ unfold z1. rewrite Ecl2, Ezz, Rminus_0_r. exact R0. }
rewrite Ez1, Ezz, Ez0, Ecl2, Ecl1, Hch.
repeat constructor; trivial; apply b2r_inrange.
Qed.

(** * The full kernel *)

Lemma sqr_2_full_eq :
  forall x0 x1 : float,
  IeeeModel.sqr_2_full prec emax nan_plus nan_minus nan_opp nan_abs nan_fma nan_mult x0 x1
  = fixup prec emax nan_abs nan_mult
      (fst (IeeeModel.sqr_2 prec emax nan_plus nan_minus nan_opp nan_fma x0 x1))
      (snd (IeeeModel.sqr_2 prec emax nan_plus nan_minus nan_opp nan_fma x0 x1))
      (prod x0 x0).
Proof.
intros. unfold IeeeModel.sqr_2_full.
destruct (IeeeModel.sqr_2 prec emax nan_plus nan_minus nan_opp nan_fma x0 x1) as [z0 z1].
reflexivity.
Qed.

Lemma sqr_2_full_facts :
  (4 <= prec)%Z ->
  forall x0 x1 : float, canonical_2 x0 x1 ->
  let '(w0, w1) :=
    IeeeModel.sqr_2_full prec emax nan_plus nan_minus nan_opp nan_abs nan_fma nan_mult x0 x1 in
  canonical_2 w0 w1 /\
  (fin w0 -> fin x0 /\ fin w1 /\ normalized_2 emin prec (b2r w0) (b2r w1) /\
   Rabs ((b2r w0 + b2r w1) - ((b2r x0 + b2r x1) * (b2r x0 + b2r x1)))
   <= 3 * u prec ^ 2 * Rabs ((b2r x0 + b2r x1) * (b2r x0 + b2r x1)) + 1 * eta emin) /\
  (fin x0 ->
   Rabs ((b2r x0 + b2r x1) * (b2r x0 + b2r x1)) <= bpow radix2 (emax - 1) -> fin w0) /\
  (fin x0 -> ~ fin w0 ->
   w0 = B754_infinity prec emax (Rlt_bool ((b2r x0 + b2r x1) * (b2r x0 + b2r x1)) 0) /\
   w1 = IeeeOperations.pzero prec emax) /\
  (~ fin x0 -> canonical_of (prod x0 x0) w0 w1).
Proof.
intros Hp4 x0 x1 Cx. rewrite sqr_2_full_eq.
destruct (two_val ltac:(lia)) as [F2 _].
set (e := [x0; x1; two]).
assert (Ez : fst (IeeeModel.sqr_2 prec emax nan_plus nan_minus nan_opp nan_fma x0 x1)
             = nth 7 (runB sqr_2_prog e) d0).
{ unfold e. now rewrite sqr_2_runB. }
apply (full_template prec emax nan_abs nan_mult _ _ _ (fin x0)
         (Rabs ((b2r x0 + b2r x1) * (b2r x0 + b2r x1)) <= bpow radix2 (emax - 1))
         (fun w0 w1 => Rabs ((b2r w0 + b2r w1) - ((b2r x0 + b2r x1) * (b2r x0 + b2r x1)))
            <= 3 * u prec ^ 2 * Rabs ((b2r x0 + b2r x1) * (b2r x0 + b2r x1)) + 1 * eta emin)).
- (* cone: x0 reaches z0 *)
  rewrite Ez. intros Fz.
  exact (cone_input prec emax nan_plus nan_minus nan_opp nan_fma sqr_2_prog e 7 0
           eq_refl eq_refl (Nat.lt_0_succ 2) Fz).
- (* correctness *)
  intros F0. destruct (canonical_2_finite prec emax x0 x1 Cx F0) as [F1 Nx].
  generalize (sqr_2_values_correct Hp4 x0 x1 F0 F1 Nx).
  destruct (IeeeModel.sqr_2 prec emax nan_plus nan_minus nan_opp nan_fma x0 x1) as [z0 z1].
  cbn [fst snd]. tauto.
- (* threshold *)
  intros F0 Hxx. destruct (canonical_2_finite prec emax x0 x1 Cx F0) as [F1 Nx].
  generalize (sqr_2_values_finite Hp4 x0 x1 F0 F1 Nx Hxx).
  destruct (IeeeModel.sqr_2 prec emax nan_plus nan_minus nan_opp nan_fma x0 x1) as [z0 z1].
  cbn [fst snd]. tauto.
- (* overflow: the leading product does not round to zero, and has the sign of x^2 *)
  intros F0 Fz. destruct (canonical_2_finite prec emax x0 x1 Cx F0) as [F1 Nx].
  rewrite Ez in Fz.
  assert (Fe : finite_all e) by (repeat constructor; assumption).
  generalize (overflow_out_of_range prec emax nan_plus nan_minus nan_opp nan_fma
                sqr_2_prog e 7 Fe Fz). intros Out.
  assert (Z : rnd (b2r x0 * b2r x0 + 0) <> 0).
  { intros K. apply Out. exact (sqr_2_range_zero Hp4 x0 x1 Nx K). }
  assert (Zp : b2r x0 * b2r x0 <> 0).
  { intros K. apply Z. rewrite K, Rplus_0_r. apply round_0; auto with typeclass_instances. }
  rewrite <- (prod_sign prec emax _ _ _ _ Nx Nx Zp).
  now apply (lead_prod prec emax nan_fma nan_mult).
- (* a non-finite operand *)
  intros K. apply (prod_not_finite prec emax nan_fma). left.
  destruct (is_finite prec emax x0); [now elim K|reflexivity].
Qed.

End IeeeSqr22.

(** * The statement of proofs/gen/IeeeStatements.v *)

Theorem sqr_2_full_correct : sqr_2_full_spec.
Proof.
intros prec emax Hp He nan_plus nan_minus nan_opp nan_abs nan_fma nan_mult Hp4 x0 x1 Cx t.
subst t.
generalize (sqr_2_full_facts prec emax nan_plus nan_minus nan_opp nan_abs nan_fma nan_mult
              Hp4 x0 x1 Cx).
destruct (IeeeModel.sqr_2_full prec emax nan_plus nan_minus nan_opp nan_abs nan_fma nan_mult x0 x1)
  as [w0 w1].
generalize (fun F => proj1 (canonical_2_finite prec emax x0 x1 Cx F)).
intros Gx. full_glue.
Qed.
