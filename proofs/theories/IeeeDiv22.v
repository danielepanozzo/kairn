(* div_2_2 and div_1_2 in the IEEE model: a 2-limb number divided by a 2-limb number (JMP17
   Algorithm 17, DWDivDW2, with Algorithm 9, DWTimesFP3, at its line 2), with infinities and
   NaNs.

   The kernel (proofs/gen/IeeeModel.v), each operation an operation of Flocq's
   binary_float rounded to nearest even:
       th = div x0 y0                        the leading quotient
       (rh, rl) = mul_2_1 y0 y1 th           the product y th, a 2-limb number
       ph = sub x0 rh, dl = sub x1 rl        the remainder x - y th, in two pieces
       d  = add ph dl
       tl = div d y0                         the correction of the quotient
       (z0, z1) = Fast2Sum(th, tl).
   div_1_2 is div_2_2 on (guard a, +0).

   What is proved.
   - div_2_2_ieee_correct (div_2_2_ieee_spec of proofs/gen/IeeeStatements.v): for finite
     x0, x1, y0, y1 with x and y normalized and y <> 0, a finite z0 means a finite z1, and
     the pair has the claims of the real model: it is normalized and
         |z - x/y| <= (15 + 56 u) u^2 |x/y| + eta + 2 eta/|y0|;
   - div_2_2_ieee_finite (div_2_2_ieee_finite_spec): z0 and z1 are finite when
     |x| <= 2^(emax-1) and |x/y| <= 2^(emax-1);
   - the same two for div_1_2 (with a in place of x);
   - div_2_2_core: these facts and two more that the full kernels of IeeeDivSqrt.v use, as
     IeeeDiv21.div_2_1_core does for div_2_1.

   Sources. JMP17: M. Joldes, J.-M. Muller, V. Popescu, "Tight and rigorous error bounds for
   basic building blocks of double-word arithmetic", ACM TOMS 44(2), 2017, Algorithms 9 and
   17 and Theorem 7.1. The claims of the real model are those of Div22.v (div_2_2_correct,
   div_1_2_correct) and of Mul21.v (mul_2_1_correct). The IEEE operations: Flocq's Binary.v
   through IeeeBridge.v and IeeeDivSqrtOps.v; mul_2_1 in the IEEE model through IeeeMore.v
   and IeeeFull.v.

   The plan, in plain words. It is that of IeeeDiv21.v: the kernel is followed operation by
   operation, each value being finite exactly when the value of the real model is in range,
   and then equal to it. mul_2_1 is a block: when its leading result is finite, both are
   finite and are those of the real model (IeeeMore.mul_2_1_values).

   1. Correctness: a finite z0 means a finite th and tl, hence a finite d, ph, dl, rh, rl,
      x0, x1, y0; the real model's claims then give a normalized pair, and z1 is finite.

   2. Threshold (div_2_2_range): with |x| <= H = 2^(emax-1) and |x/y| <= H, the leading
      quotient |x0/y0| is at most 17/16 H (y0 and y are within a factor 1 + u of each other,
      as are x0 and x); the product y th is at most 3/2 H, which is the threshold up to
      which mul_2_1 stays in range (mul_2_1_range_wide, the argument of
      IeeeRange.mul_2_1_range with a wider threshold); the remainders are at most a few
      M = u|x0| + |y0| eta + eta, so d/y0 is at most 15 (u |x0/y0| + eta + 1), far below
      Omega. The sum th + tl is that of the real model, within (15 + 56u) u^2 |x/y| + eta +
      2 eta/|y0| of x/y, so its leading limb is in range.

   3. Overflow: if RN(x0/y0) = 0, then y th = 0, mul_2_1 returns (0, 0)
      (IeeeRange.mul_2_1_range_zero), ph = x0, dl = x1, d = RN(x0 + x1) = x0 and
      tl = RN(x0/y0) = 0: everything is in range and z0 is finite.

   The precision is that of the claims: at least 7 bits. *)
From Stdlib Require Import Reals ZArith List Arith Bool Lia Lra Psatz.
From Flocq Require Import Core Binary.
From Kairn.Gen Require Import Model Statements IeeeStatements.
From Kairn Require Import Format Normalized EFT Mul21 Div22 Program IeeeBridge IeeeEFT IeeeMore.
From Kairn Require Import IeeeVocabulary IeeeOps IeeeFull IeeeMul22 IeeeRange IeeeDivSqrtOps IeeeDiv21.
From Kairn Require IeeeOperations.
From Kairn.Gen Require IeeeModel.
Import ListNotations.
Open Scope R_scope.

Section IeeeDiv22.
Variable prec emax : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.
Context {prec_lt_emax_ : BinarySingleNaN.Prec_lt_emax prec emax}.

Notation float := (binary_float prec emax).
Notation nan_of := {x : float | is_nan prec emax x = true}.
Variable nan_plus : float -> float -> nan_of.
Variable nan_minus : float -> float -> nan_of.
Variable nan_opp : float -> nan_of.
Variable nan_fma : float -> float -> float -> nan_of.
Variable nan_div : float -> float -> nan_of.

Notation emin := (3 - emax - prec)%Z.
Notation fexp := (FLT_exp emin prec).
Notation format := (generic_format radix2 fexp).
Notation rnd := (round radix2 fexp (Znearest tie_even)).
Notation fin x := (is_finite prec emax x = true).
Notation b2r := (B2R prec emax).
Notation add := (IeeeOperations.add prec emax nan_plus).
Notation sub := (IeeeOperations.sub prec emax nan_minus).
Notation fdiv := (IeeeOperations.div prec emax nan_div).
Notation inrange := (inrange emax).
Notation Omega := (Omega prec emax).
Notation H := (bpow radix2 (emax - 1)).
Notation U := (bpow radix2 (emax - prec)).
Notation runB := (run (stepB prec emax nan_plus nan_minus nan_opp nan_fma)).
Notation runR := (runR emin prec tie_even).
Notation d0 := (d0 prec emax).
Notation finite_all := (Forall (fun x : float => fin x)).
Notation mul21 := (IeeeModel.mul_2_1 prec emax nan_plus nan_minus nan_opp nan_fma).
Notation div22 := (IeeeModel.div_2_2 prec emax nan_plus nan_minus nan_opp nan_fma nan_div).
Notation f2s := (IeeeModel.fast_two_sum prec emax nan_plus nan_minus).

Let Hprec : (0 < prec)%Z.
Proof. exact prec_gt_0_. Qed.
Let Hemax : (prec < emax)%Z.
Proof. exact prec_lt_emax_. Qed.

(** * mul_2_1 up to a product of 3/2 H *)

(* IeeeRange.mul_2_1_range with the threshold 3/2 H in place of H: the same argument, with
   the leading product at most 8/5 H and the tail product at most 4/5 U. *)
Lemma mul_2_1_range_wide :
  (4 <= prec)%Z ->
  forall x0 x1 a : float,
  normalized_2 emin prec (b2r x0) (b2r x1) ->
  Rabs ((b2r x0 + b2r x1) * b2r a) <= 3 / 2 * H ->
  Forall inrange (runR IeeeModel.mul_2_1_prog [b2r x0; b2r x1; b2r a]).
Proof.
intros Hp x0 x1 a Nx Hxa.
assert (Hp2 : (2 <= prec)%Z) by lia.
generalize (u_le_16 prec Hp) (H_ge_8U prec emax Hp) (U_ge_2 prec emax) (Omega_2H prec emax)
  (U_eq prec emax).
intros u16 H8 U2 EO EU.
assert (U0 : 0 < U) by apply bpow_gt_0.
assert (u0 : 0 < u prec) by apply bpow_gt_0.
assert (uH : u prec * H = / 2 * U) by (rewrite EU; field).
set (X0 := b2r x0) in *. set (X1 := b2r x1) in *. set (A := b2r a) in *.
generalize (normalized_2_head_le prec emax X0 X1 Nx) (normalized_2_tail_rel emin prec X0 X1 Nx).
intros HX HX1.
set (P := Rabs X0 * Rabs A).
assert (P0 : 0 <= P) by (unfold P; apply Rmult_le_pos; apply Rabs_pos).
assert (HP1 : (1 - u prec) * P <= 3 / 2 * H).
{ apply Rle_trans with (2 := Hxa). rewrite Rabs_mult. unfold P. rewrite <- Rmult_assoc.
  apply Rmult_le_compat_r; [apply Rabs_pos|exact HX]. }
assert (uP : u prec * P <= / 16 * P) by (apply Rmult_le_compat_r; lra).
assert (HP : P <= 8 / 5 * H) by lra.
assert (HP2 : Rabs (X1 * A) <= u prec * P).
{ rewrite Rabs_mult. unfold P. rewrite <- Rmult_assoc.
  apply Rmult_le_compat_r; [apply Rabs_pos|exact HX1]. }
assert (uP2 : u prec * P <= 4 / 5 * U).
{ apply Rle_trans with (u prec * (8 / 5 * H)). apply Rmult_le_compat_l; lra. lra. }
assert (FX0 : format X0) by apply (b2r_format prec emax).
assert (FA : format A) by apply (b2r_format prec emax).
cbv [IeeeBridge.runR run stepR nth app IeeeModel.mul_2_1_prog].
set (ch := rnd (X0 * A + 0)). set (cl1 := rnd (X0 * A + - ch)).
set (cl3 := rnd (X1 * A + cl1)).
set (z0 := rnd (ch + cl3)). set (zz := rnd (z0 - ch)). set (z1 := rnd (cl3 - zz)).
assert (Ich : inrange ch).
{ apply (rnd_le_Omega prec emax). rewrite Rplus_0_r, EO, Rabs_mult. fold P. lra. }
assert (Hcl1 : Rabs cl1 <= U) by exact (two_prod_error_le prec emax X0 A Ich).
assert (Icl1 : inrange cl1).
{ apply (le_bpow_inrange emax) with (emax - prec)%Z. lia. exact Hcl1. }
assert (Hs3 : Rabs (X1 * A + cl1) <= 2 * U).
{ apply Rle_trans with (1 := Rabs_triang _ _). lra. }
assert (Hcl3 : Rabs cl3 <= 2 * U).
{ rewrite (two_U prec emax). apply (RN_abs_le_bpow emin prec). now rewrite <- (two_U prec emax). }
assert (Icl3 : inrange cl3).
{ apply (le_bpow_inrange emax) with (emax - prec + 1)%Z. lia. now rewrite <- (two_U prec emax). }
assert (Ecl3 : Rabs (cl3 - (X1 * A + cl1)) <= / 4 * U).
{ rewrite (two_U prec emax) in Hs3.
  apply Rle_trans with (1 := round_error_bpow emin prec tie_even _ _ Hs3).
  replace (/ 4 * U) with (/ 2 * (/ 2 * U)) by field. rewrite (half_U prec emax).
  apply Rmult_le_compat_l. lra. apply bpow_le. lia. }
assert (Eprod : Rabs (ch + cl1 - X0 * A) <= / 4 * U).
{ generalize (two_prod_correct emin prec Hp2 X0 A FX0 FA).
  unfold two_prod. cbv zeta. fold ch. fold cl1. intros [_ [_ [_ [E _]]]].
  apply Rle_trans with (1 := E).
  replace (/ 4 * U) with (1 / 2 * (/ 2 * U)) by field. rewrite (half_U prec emax).
  apply Rmult_le_compat_l. lra. unfold eta. apply bpow_le. lia. }
assert (Fcl3 : format cl3) by (apply generic_format_round; auto with typeclass_instances).
assert (Iz0 : inrange z0).
{ apply (rnd_le_Omega prec emax). rewrite EO.
  replace (ch + cl3) with ((X0 + X1) * A + (ch + cl1 - X0 * A) + (cl3 - (X1 * A + cl1))) by ring.
  apply Rle_trans with (1 := Rabs_triang _ _).
  generalize (Rabs_triang ((X0 + X1) * A) (ch + cl1 - X0 * A)). lra. }
assert (FS : inrange zz /\ Rabs z1 <= U).
{ apply (fast_two_sum_call_range prec emax ch cl3); trivial. rewrite EO. lra. }
destruct FS as [Izz Hz1].
assert (Iz1 : inrange z1).
{ apply (le_bpow_inrange emax) with (emax - prec)%Z. lia. exact Hz1. }
repeat constructor; trivial; apply (b2r_inrange prec emax).
Qed.

(* mul_2_1 in the IEEE model as one step of div_2_2. *)
Lemma mul_2_1_step :
  (4 <= prec)%Z ->
  forall y0 y1 t : float,
  let '(rh, rl) := mul21 y0 y1 t in
  (fin rh -> fin y0 /\ fin t) /\
  (fin y0 -> fin y1 -> fin t -> normalized_2 emin prec (b2r y0) (b2r y1) ->
   (fin rh -> fin rl /\ (b2r rh, b2r rl) = mul_2_1 emin prec tie_even (b2r y0) (b2r y1) (b2r t)) /\
   (Rabs ((b2r y0 + b2r y1) * b2r t) <= 3 / 2 * H -> fin rh) /\
   (rnd (b2r y0 * b2r t + 0) = 0 -> fin rh)).
Proof.
intros Hp y0 y1 t.
assert (Hp2 : (2 <= prec)%Z) by lia.
generalize (mul_2_1_core prec emax nan_plus nan_minus nan_opp nan_fma Hp2 y0 y1 t)
           (mul_2_1_values prec emax nan_plus nan_minus nan_opp nan_fma Hp2 y0 y1 t)
           (mul_2_1_runB prec emax nan_plus nan_minus nan_opp nan_fma y0 y1 t).
destruct (mul21 y0 y1 t) as [rh rl]. intros [C _] V E.
split; [exact C|].
intros F0 F1 Ft N.
assert (Fe : finite_all [y0; y1; t]) by (repeat constructor; assumption).
assert (Erh : rh = nth 6 (runB IeeeModel.mul_2_1_prog [y0; y1; t]) d0) by (injection E; auto).
split; [|split].
- exact (V F0 F1 Ft N).
- intros K. rewrite Erh. apply (nth_fin prec emax).
  apply (run_sim prec emax nan_plus nan_minus nan_opp nan_fma IeeeModel.mul_2_1_prog _ Fe).
  exact (mul_2_1_range_wide Hp y0 y1 t N K).
- intros K. rewrite Erh. apply (nth_fin prec emax).
  apply (run_sim prec emax nan_plus nan_minus nan_opp nan_fma IeeeModel.mul_2_1_prog _ Fe).
  exact (mul_2_1_range_zero prec emax y0 y1 t N K).
Qed.

(** * The real model *)

Lemma div_2_2_eq :
  forall x0 x1 y0 y1 : float,
  div22 x0 x1 y0 y1 =
  f2s (fdiv x0 y0)
      (fdiv (add (sub x0 (fst (mul21 y0 y1 (fdiv x0 y0))))
                 (sub x1 (snd (mul21 y0 y1 (fdiv x0 y0))))) y0).
Proof.
intros. unfold IeeeModel.div_2_2. cbv zeta.
destruct (mul21 y0 y1 (fdiv x0 y0)). reflexivity.
Qed.

Lemma div_2_2_model :
  forall X0 X1 Y0 Y1 : R,
  let Th := rnd (X0 / Y0) in
  let Rh := fst (mul_2_1 emin prec tie_even Y0 Y1 Th) in
  let Rl := snd (mul_2_1 emin prec tie_even Y0 Y1 Th) in
  let Ph := rnd (X0 - Rh) in let Dl := rnd (X1 - Rl) in let D := rnd (Ph + Dl) in
  let Tl := rnd (D / Y0) in
  div_2_2 emin prec tie_even X0 X1 Y0 Y1 = fast_two_sum emin prec tie_even Th Tl.
Proof.
intros X0 X1 Y0 Y1. cbv zeta. unfold div_2_2. cbv zeta.
destruct (mul_2_1 emin prec tie_even Y0 Y1 (rnd (X0 / Y0))). reflexivity.
Qed.

Lemma mul_2_1_zero_r : forall Y0 Y1 : R, mul_2_1 emin prec tie_even Y0 Y1 0 = (0, 0).
Proof.
intros Y0 Y1.
assert (R0 : rnd 0 = 0) by (apply round_0; auto with typeclass_instances).
unfold mul_2_1, two_prod, fast_two_sum. cbv beta iota zeta.
repeat first [rewrite Rmult_0_r | rewrite Rplus_0_r | rewrite Ropp_0 | rewrite Rminus_0_r
             | rewrite R0].
reflexivity.
Qed.

(* Every value of the real model is in range when |x| <= H and |x/y| <= H. *)
Lemma div_2_2_range :
  (7 <= prec)%Z ->
  forall X0 X1 Y0 Y1 Rh Rl : R,
  normalized_2 emin prec X0 X1 -> normalized_2 emin prec Y0 Y1 -> format Y0 -> Y0 <> 0 ->
  Rabs Y0 <= Omega ->
  Rabs (X0 + X1) <= H -> Rabs ((X0 + X1) / (Y0 + Y1)) <= H ->
  let Th := rnd (X0 / Y0) in
  (normalized_2 emin prec Rh Rl ->
   Rabs ((Rh + Rl) - (Y0 + Y1) * Th) <= 2 * u prec ^ 2 * Rabs ((Y0 + Y1) * Th) + 1 * eta emin ->
   let Ph := rnd (X0 - Rh) in let Dl := rnd (X1 - Rl) in let D := rnd (Ph + Dl) in
   let Tl := rnd (D / Y0) in
   inrange Ph /\ inrange Dl /\ inrange D /\ inrange Tl) /\
  inrange Th /\ Rabs ((Y0 + Y1) * Th) <= 3 / 2 * H.
Proof.
intros Hp X0 X1 Y0 Y1 Rh Rl Nx Ny FY ZY YO HX HQ Th.
assert (Hp4 : (4 <= prec)%Z) by lia.
generalize (u_le_16 prec Hp4) (eta_le_64 prec emax Hp4) (H_ge_8U prec emax Hp4)
  (U_ge_2 prec emax) (Omega_2H prec emax) (U_eq prec emax).
intros u16 e64 H8 U2 EO EU.
assert (u128 : u prec <= / 128).
{ unfold u. change (/ 128) with (bpow radix2 (-7)). apply bpow_le. lia. }
assert (H64 : 64 * U <= H).
{ change 64 with (bpow radix2 6). rewrite <- bpow_plus. apply bpow_le. lia. }
assert (u0 : 0 < u prec) by apply bpow_gt_0.
assert (e0 : 0 < eta emin) by apply bpow_gt_0.
assert (uH : u prec * H = / 2 * U) by (rewrite EU; field).
set (m := Rabs Y0).
assert (m0 : 0 < m) by (apply Rabs_pos_lt; exact ZY).
assert (me : eta emin <= m) by (apply (eta_le_abs prec emax); assumption).
assert (mO : m * eta emin <= / 2) by (apply (eta_Omega prec emax Hp4); assumption).
set (al := Rabs X0).
assert (al0 : 0 <= al) by apply Rabs_pos.
assert (alH : al <= H) by exact (lead_le_bpow prec emax X0 X1 (emax - 1) Nx HX).
assert (X1u : Rabs X1 <= u prec * al) by exact (normalized_2_tail_rel emin prec X0 X1 Nx).
assert (hd : (1 - u prec) * al <= Rabs (X0 + X1)) by exact (normalized_2_head_le prec emax X0 X1 Nx).
assert (Y1u : Rabs Y1 <= u prec * m) by exact (normalized_2_tail_rel emin prec Y0 Y1 Ny).
assert (YZ : Y0 + Y1 <> 0) by (intros K; apply ZY; exact (proj1 (normalized_2_value_zero emin prec Y0 Y1 Ny) K)).
assert (Ym : Rabs (Y0 + Y1) <= m + u prec * m).
{ apply Rle_trans with (1 := Rabs_triang _ _). fold m. lra. }
(* the exact quotient of the leading limbs *)
set (P := X0 / Y0) in *.
assert (EP : X0 = P * Y0) by (unfold P; field; exact ZY).
assert (Pm : al = Rabs P * m) by (unfold al, m; rewrite <- Rabs_mult, <- EP; reflexivity).
assert (Qm : Rabs ((X0 + X1) / (Y0 + Y1)) * Rabs (Y0 + Y1) = Rabs (X0 + X1)).
{ rewrite <- Rabs_mult. f_equal. field. exact YZ. }
assert (PH : Rabs P <= 17 / 16 * H).
{ assert (K : (1 - u prec) * Rabs P * m <= H * (m + u prec * m)).
  { rewrite Rmult_assoc, <- Pm. apply Rle_trans with (1 := hd). rewrite <- Qm.
    apply Rmult_le_compat; [apply Rabs_pos|apply Rabs_pos|exact HQ|exact Ym]. }
  assert (K2 : (1 - u prec) * Rabs P <= H * (1 + u prec)).
  { apply Rmult_le_reg_r with m. lra. lra. }
  assert (K3 : u prec * Rabs P <= / 128 * Rabs P) by (apply Rmult_le_compat_r; [apply Rabs_pos|lra]).
  assert (K4 : u prec * H <= / 128 * H) by (apply Rmult_le_compat_r; [apply bpow_ge_0|lra]).
  lra. }
assert (ITh : inrange Th).
{ unfold Th. apply (rnd_le_Omega prec emax). rewrite EO. lra. }
assert (ETh : Rabs (Th - P) <= u prec * Rabs P + / 2 * eta emin) by exact (rnd_err_le prec emax P).
set (M := u prec * al + m * eta emin + eta emin).
assert (EM : M = u prec * al + m * eta emin + eta emin) by reflexivity.
assert (ua0 : 0 <= u prec * al) by (apply Rmult_le_pos; lra).
assert (me0 : 0 <= m * eta emin) by (apply Rmult_le_pos; lra).
assert (M0 : eta emin <= M) by lra.
assert (uM : u prec * M <= / 128 * M) by (apply Rmult_le_compat_r; lra).
assert (uaH : u prec * al <= u prec * H) by (apply Rmult_le_compat_l; lra).
assert (MU : M <= / 2 * U + 1) by lra.
(* the remainder of th with y0, and the product y th *)
assert (R0 : Rabs (Y0 * Th - X0) <= u prec * al + / 2 * (m * eta emin)).
{ replace (Y0 * Th - X0) with ((Th - P) * Y0) by (rewrite EP; ring).
  rewrite Rabs_mult. fold m.
  apply Rle_trans with ((u prec * Rabs P + / 2 * eta emin) * m).
  - apply Rmult_le_compat_r; lra.
  - rewrite Pm. apply Req_le. ring. }
set (T := m * Rabs Th).
assert (T0 : 0 <= T) by (unfold T; apply Rmult_le_pos; [lra|apply Rabs_pos]).
assert (TB : T <= al + M).
{ unfold T. replace (m * Rabs Th) with (Rabs (Y0 * Th)) by (unfold m; apply Rabs_mult).
  replace (Y0 * Th) with (X0 + (Y0 * Th - X0)) by ring.
  apply Rle_trans with (1 := Rabs_triang _ _). fold al. lra. }
assert (Y1T : Rabs (Y1 * Th) <= u prec * T).
{ rewrite Rabs_mult. unfold T. rewrite <- Rmult_assoc.
  apply Rmult_le_compat_r; [apply Rabs_pos|exact Y1u]. }
assert (uT : u prec * T <= / 128 * T) by (apply Rmult_le_compat_r; lra).
assert (uT2 : u prec * T <= u prec * (al + M)) by (apply Rmult_le_compat_l; lra).
assert (YT : Rabs ((Y0 + Y1) * Th) <= T + u prec * T).
{ rewrite Rmult_plus_distr_r. apply Rle_trans with (1 := Rabs_triang _ _).
  assert (E : Rabs (Y0 * Th) = T) by (unfold T, m; apply Rabs_mult). lra. }
split; [|split; [exact ITh|lra]].
intros NR BR Ph Dl D Tl.
(* the product y th and its rounding by mul_2_1 *)
set (V := (Y0 + Y1) * Th) in *.
assert (uV : u prec * Rabs V <= 2 * M).
{ assert (K : u prec * Rabs V <= u prec * (T + u prec * T)) by (apply Rmult_le_compat_l; lra).
  assert (K2 : u prec * (u prec * T) <= / 128 * (u prec * T))
    by (apply Rmult_le_compat_r; [apply Rmult_le_pos; lra|lra]).
  lra. }
assert (uu : u prec ^ 2 <= / 128 * u prec) by (simpl; rewrite Rmult_1_r; apply Rmult_le_compat_r; lra).
assert (u2V : u prec ^ 2 * Rabs V <= / 128 * (u prec * Rabs V)).
{ rewrite <- Rmult_assoc. apply Rmult_le_compat_r. apply Rabs_pos. exact uu. }
assert (ERV : Rabs (Rh + Rl - V) <= 2 * M) by lra.
assert (RRV : Rabs (Rh + Rl) <= Rabs V + 2 * M).
{ replace (Rh + Rl) with (V + (Rh + Rl - V)) by ring.
  apply Rle_trans with (1 := Rabs_triang _ _). lra. }
assert (BRl : Rabs Rl <= 3 * M).
{ apply Rle_trans with (1 := normalized_2_tail_rel_value emin prec Rh Rl NR).
  assert (K : u prec * Rabs (Rh + Rl) <= u prec * (Rabs V + 2 * M)) by (apply Rmult_le_compat_l; lra).
  lra. }
assert (XR : Rabs (X0 - Rh) <= 8 * M).
{ replace (X0 - Rh) with (- (Y0 * Th - X0) + - (Y1 * Th) + - (Rh + Rl - V) + Rl)
    by (unfold V; ring).
  assert (K1 := Rabs_triang (- (Y0 * Th - X0) + - (Y1 * Th) + - (Rh + Rl - V)) Rl).
  assert (K2 := Rabs_triang (- (Y0 * Th - X0) + - (Y1 * Th)) (- (Rh + Rl - V))).
  assert (K3 := Rabs_triang (- (Y0 * Th - X0)) (- (Y1 * Th))).
  rewrite Rabs_Ropp in K2. rewrite 2!Rabs_Ropp in K3. lra. }
assert (BPh : Rabs Ph <= 9 * M).
{ unfold Ph. apply Rle_trans with (1 := rnd_abs_lin prec emax _ _ XR). lra. }
assert (IPh : inrange Ph) by (apply (le_Omega_inrange prec emax); rewrite EO; lra).
assert (XRl : Rabs (X1 - Rl) <= 4 * M).
{ unfold Rminus. apply Rle_trans with (1 := Rabs_triang _ _). rewrite Rabs_Ropp. lra. }
assert (BDl : Rabs Dl <= 5 * M).
{ unfold Dl. apply Rle_trans with (1 := rnd_abs_lin prec emax _ _ XRl). lra. }
assert (IDl : inrange Dl) by (apply (le_Omega_inrange prec emax); rewrite EO; lra).
assert (PD : Rabs (Ph + Dl) <= 14 * M) by (apply Rle_trans with (1 := Rabs_triang _ _); lra).
assert (BD : Rabs D <= 15 * M).
{ unfold D. apply Rle_trans with (1 := rnd_abs_lin prec emax _ _ PD). lra. }
assert (ID : inrange D) by (apply (le_Omega_inrange prec emax); rewrite EO; lra).
assert (DYm : Rabs (D / Y0) * m = Rabs D).
{ unfold m. rewrite <- Rabs_mult. f_equal. field. exact ZY. }
assert (K : Rabs D <= 15 * (u prec * Rabs P + eta emin + 1) * m).
{ apply Rle_trans with (1 := BD). rewrite EM, Pm. lra. }
assert (BQ : Rabs (D / Y0) <= 15 * (u prec * Rabs P + eta emin + 1)).
{ apply Rmult_le_reg_r with m. lra. lra. }
assert (uP : u prec * Rabs P <= u prec * (17 / 16 * H)) by (apply Rmult_le_compat_l; lra).
assert (ITl : inrange Tl).
{ unfold Tl. apply (rnd_le_Omega prec emax). rewrite EO. lra. }
repeat split; assumption.
Qed.

(** * The kernel, followed operation by operation *)

Lemma div_2_2_core :
  (7 <= prec)%Z ->
  forall x0 x1 y0 y1 : float,
  let '(z0, z1) := div22 x0 x1 y0 y1 in
  (fin z0 -> fin x0 /\ fin y0 /\ b2r y0 <> 0) /\
  (fin x0 -> fin x1 -> fin y0 -> fin y1 -> b2r y0 <> 0 ->
   normalized_2 emin prec (b2r x0) (b2r x1) -> normalized_2 emin prec (b2r y0) (b2r y1) ->
   (fin z0 ->
    fin z1 /\ normalized_2 emin prec (b2r z0) (b2r z1) /\
    Rabs ((b2r z0 + b2r z1) - ((b2r x0 + b2r x1) / (b2r y0 + b2r y1)))
    <= (15 + (56 * u prec)) * u prec ^ 2 * Rabs ((b2r x0 + b2r x1) / (b2r y0 + b2r y1))
       + 1 * eta emin + 2 * eta emin / Rabs (b2r y0)) /\
   (Rabs (b2r x0 + b2r x1) <= H -> Rabs ((b2r x0 + b2r x1) / (b2r y0 + b2r y1)) <= H ->
    fin z0) /\
   (is_finite prec emax z0 = false -> rnd (b2r x0 / b2r y0) <> 0)).
Proof.
intros Hp x0 x1 y0 y1.
assert (Hp4 : (4 <= prec)%Z) by lia.
assert (Hp2 : (2 <= prec)%Z) by lia.
rewrite div_2_2_eq.
set (th := fdiv x0 y0).
generalize (mul_2_1_step Hp4 y0 y1 th).
destruct (mul21 y0 y1 th) as [rh rl]. cbn [fst snd]. intros [MC MV].
set (ph := sub x0 rh). set (dl := sub x1 rl). set (d := add ph dl). set (tl := fdiv d y0).
generalize (f2s_step prec emax nan_plus nan_minus th tl).
destruct (f2s th tl) as [z0 z1]. intros [C2 V2].
split.
{ (* the cone of z0 *)
  intros Fz. destruct (C2 Fz) as [Fth Ftl].
  assert (Fd : fin d) by exact (div_finite_l prec emax nan_div d y0 Ftl).
  destruct (add_finite_inv prec emax nan_plus ph dl Fd) as [Fph _].
  destruct (sub_finite_inv prec emax nan_minus x0 rh Fph) as [F0 Frh].
  destruct (MC Frh) as [G0 _].
  split; [exact F0|split; [exact G0|exact (div_nonzero prec emax nan_div x0 y0 Fth G0)]]. }
intros F0 F1 G0 G1 Zy Nx Ny.
set (X0 := b2r x0) in *. set (X1 := b2r x1) in *. set (Y0 := b2r y0) in *.
set (Y1 := b2r y1) in *.
assert (FY : format Y0) by apply (b2r_format prec emax).
assert (YZ : Y0 + Y1 <> 0).
{ intros K. apply Zy. exact (proj1 (normalized_2_value_zero emin prec Y0 Y1 Ny) K). }
set (Th := rnd (X0 / Y0)).
assert (FTh : fmt emin prec Th) by (apply generic_format_round; auto with typeclass_instances).
set (Rh := fst (mul_2_1 emin prec tie_even Y0 Y1 Th)).
set (Rl := snd (mul_2_1 emin prec tie_even Y0 Y1 Th)).
set (Ph := rnd (X0 - Rh)). set (Dl := rnd (X1 - Rl)). set (D := rnd (Ph + Dl)).
set (Tl := rnd (D / Y0)).
assert (MR : normalized_2 emin prec Rh Rl /\
             Rabs ((Rh + Rl) - (Y0 + Y1) * Th)
             <= 2 * u prec ^ 2 * Rabs ((Y0 + Y1) * Th) + 1 * eta emin).
{ generalize (mul_2_1_correct emin prec Hp2 Y0 Y1 Th Ny FTh). unfold Rh, Rl.
  destruct (mul_2_1 emin prec tie_even Y0 Y1 Th) as [r0 r1]. auto. }
(* each operation: finite exactly when the value of the real model is in range *)
assert (Sth : (fin th <-> inrange Th) /\ (fin th -> b2r th = Th))
  by exact (div_spec prec emax nan_div x0 y0 F0 G0 Zy).
assert (Sr : fin th -> fin rh -> fin rl /\ b2r rh = Rh /\ b2r rl = Rl).
{ intros Fth Frh. destruct (proj1 (MV G0 G1 Fth Ny) Frh) as [Frl E].
  rewrite (proj2 Sth Fth) in E. unfold Rh, Rl. rewrite <- E. auto. }
assert (Sph : fin th -> fin rh -> (fin ph <-> inrange Ph) /\ (fin ph -> b2r ph = Ph)).
{ intros Fth Frh. destruct (Sr Fth Frh) as [_ [E _]]. unfold Ph. rewrite <- E.
  exact (sub_spec prec emax nan_minus x0 rh F0 Frh). }
assert (Sdl : fin th -> fin rh -> (fin dl <-> inrange Dl) /\ (fin dl -> b2r dl = Dl)).
{ intros Fth Frh. destruct (Sr Fth Frh) as [Frl [_ E]]. unfold Dl. rewrite <- E.
  exact (sub_spec prec emax nan_minus x1 rl F1 Frl). }
assert (Sd : fin th -> fin rh -> fin ph -> fin dl ->
             (fin d <-> inrange D) /\ (fin d -> b2r d = D)).
{ intros Fth Frh Fph Fdl. unfold D.
  rewrite <- (proj2 (Sph Fth Frh) Fph), <- (proj2 (Sdl Fth Frh) Fdl).
  exact (add_spec prec emax nan_plus ph dl Fph Fdl). }
assert (Stl : fin th -> fin rh -> fin ph -> fin dl -> fin d ->
              (fin tl <-> inrange Tl) /\ (fin tl -> b2r tl = Tl)).
{ intros Fth Frh Fph Fdl Fd. unfold Tl. rewrite <- (proj2 (Sd Fth Frh Fph Fdl) Fd).
  exact (div_spec prec emax nan_div d y0 Fd G0 Zy). }
(* a finite tl: every value before it is finite and is that of the real model *)
assert (Back : fin tl -> fin th /\ b2r th = Th /\ b2r tl = Tl).
{ intros Ftl.
  assert (Fd : fin d) by exact (div_finite_l prec emax nan_div d y0 Ftl).
  destruct (add_finite_inv prec emax nan_plus ph dl Fd) as [Fph Fdl].
  destruct (sub_finite_inv prec emax nan_minus x0 rh Fph) as [_ Frh].
  destruct (MC Frh) as [_ Fth].
  split; [exact Fth|split; [exact (proj2 Sth Fth)|]].
  exact (proj2 (Stl Fth Frh Fph Fdl Fd) Ftl). }
(* a finite th and rh, and values of the real model in range: tl is finite *)
assert (Fwd : fin th -> fin rh -> inrange Ph -> inrange Dl -> inrange D -> inrange Tl -> fin tl).
{ intros Fth Frh I1 I2 I3 I4.
  assert (Fph : fin ph) by (apply (proj1 (Sph Fth Frh)); exact I1).
  assert (Fdl : fin dl) by (apply (proj1 (Sdl Fth Frh)); exact I2).
  assert (Fd : fin d) by (apply (proj1 (Sd Fth Frh Fph Fdl)); exact I3).
  apply (proj1 (Stl Fth Frh Fph Fdl Fd)); exact I4. }
(* the real model *)
assert (EMod : div_2_2 emin prec tie_even X0 X1 Y0 Y1 = fast_two_sum emin prec tie_even Th Tl)
  by exact (div_2_2_model X0 X1 Y0 Y1).
generalize (div_2_2_correct emin prec Hp X0 X1 Y0 Y1 Nx Ny YZ). rewrite EMod.
destruct (fast_two_sum emin prec tie_even Th Tl) as [Z0 Z1] eqn:EZ. intros [NZ BZ].
assert (E0 : rnd (Th + Tl) = Z0).
{ change Z0 with (fst (Z0, Z1)). rewrite <- EZ. reflexivity. }
assert (R0 : rnd 0 = 0) by (apply round_0; auto with typeclass_instances).
assert (I0 : inrange 0) by (unfold IeeeBridge.inrange; rewrite Rabs_R0; apply bpow_gt_0).
split; [|split].
- (* correctness *)
  intros Fz. destruct (C2 Fz) as [Fth Ftl]. destruct (Back Ftl) as [_ [Eth Etl]].
  destruct (V2 Fth Ftl) as [_ V]. rewrite Eth, Etl, EZ in V. cbn [fst snd] in V.
  destruct (V Fz NZ) as [Fz1 E]. injection E as E1 E2. rewrite E1, E2.
  split; [exact Fz1|split; assumption].
- (* threshold *)
  intros HX HQ.
  destruct (div_2_2_range Hp X0 X1 Y0 Y1 Rh Rl Nx Ny FY Zy (b2r_le_Omega prec emax y0) HX HQ)
    as [KR [ITh YT]].
  destruct MR as [NR BR].
  destruct (KR NR BR) as [I1 [I2 [I3 I4]]].
  assert (Fth : fin th) by (apply (proj1 Sth); exact ITh).
  assert (Frh : fin rh).
  { apply (proj1 (proj2 (MV G0 G1 Fth Ny))). rewrite (proj2 Sth Fth). exact YT. }
  assert (Ftl : fin tl) by exact (Fwd Fth Frh I1 I2 I3 I4).
  destruct (Back Ftl) as [_ [Eth Etl]].
  apply (proj2 (proj1 (V2 Fth Ftl))). rewrite Eth, Etl, E0.
  apply (quot_lead_inrange prec emax Hp4 Z0 Z1 ((X0 + X1) / (Y0 + Y1)) (Rabs Y0)
           (15 + 56 * u prec) NZ HQ).
  + apply (eta_le_abs prec emax); assumption.
  + assert (u0 : 0 < u prec) by apply bpow_gt_0. generalize (u_le_16 prec Hp4). lra.
  + exact BZ.
- (* overflow: the leading quotient does not round to zero *)
  intros Nz K.
  assert (Fth : fin th) by (apply (proj1 Sth); rewrite K; exact I0).
  assert (Eth : b2r th = 0) by (rewrite (proj2 Sth Fth); exact K).
  assert (Frh : fin rh).
  { apply (proj2 (proj2 (MV G0 G1 Fth Ny))). rewrite Eth, Rmult_0_r, Rplus_0_r. exact R0. }
  assert (ERR : mul_2_1 emin prec tie_even Y0 Y1 Th = (0, 0)) by (rewrite K; apply mul_2_1_zero_r).
  assert (ERh : Rh = 0) by (unfold Rh; rewrite ERR; reflexivity).
  assert (ERl : Rl = 0) by (unfold Rl; rewrite ERR; reflexivity).
  assert (RX : forall v, format v -> rnd v = v).
  { intros v Fv. apply round_generic; auto with typeclass_instances. }
  assert (EPh : Ph = X0).
  { unfold Ph. rewrite ERh, Rminus_0_r. apply RX. apply (b2r_format prec emax). }
  assert (EDl : Dl = X1).
  { unfold Dl. rewrite ERl, Rminus_0_r. apply RX. apply (b2r_format prec emax). }
  assert (ED : D = X0).
  { unfold D. rewrite EPh, EDl. destruct Nx as [_ [_ Hn]]. symmetry. exact Hn. }
  assert (ETl : Tl = 0) by (unfold Tl; rewrite ED; exact K).
  assert (Ftl : fin tl).
  { apply (Fwd Fth Frh); [rewrite EPh|rewrite EDl|rewrite ED|rewrite ETl];
      first [exact I0|apply (b2r_inrange prec emax)]. }
  destruct (Back Ftl) as [_ [_ Etl]].
  assert (Fz : fin z0).
  { apply (proj2 (proj1 (V2 Fth Ftl))). rewrite Eth, Etl, ETl, Rplus_0_r, R0. exact I0. }
  congruence.
Qed.

End IeeeDiv22.

(** * The generated statements (proofs/gen/IeeeStatements.v) *)

Theorem div_2_2_ieee_correct : div_2_2_ieee_spec.
Proof.
intros prec emax Hp He nan_plus nan_minus nan_opp nan_fma nan_div Hp7 x0 x1 y0 y1 F0 F1 G0 G1
  Nx Ny Zy.
assert (Zy0 : B2R prec emax y0 <> 0).
{ intros K. apply Zy. unfold val. rewrite K.
  rewrite (normalized_2_zero (3 - emax - prec) prec (B2R prec emax y0) (B2R prec emax y1) Ny K).
  ring. }
generalize (div_2_2_core prec emax nan_plus nan_minus nan_opp nan_fma nan_div Hp7 x0 x1 y0 y1).
destruct (IeeeModel.div_2_2 prec emax nan_plus nan_minus nan_opp nan_fma nan_div x0 x1 y0 y1)
  as [z0 z1].
intros [_ K]. exact (proj1 (K F0 F1 G0 G1 Zy0 Nx Ny)).
Qed.

Theorem div_2_2_ieee_finite : div_2_2_ieee_finite_spec.
Proof.
intros prec emax Hp He nan_plus nan_minus nan_opp nan_fma nan_div Hp7 x0 x1 y0 y1 F0 F1 G0 G1
  Nx Ny Zy HX HQ.
assert (Zy0 : B2R prec emax y0 <> 0).
{ intros K. apply Zy. unfold val. rewrite K.
  rewrite (normalized_2_zero (3 - emax - prec) prec (B2R prec emax y0) (B2R prec emax y1) Ny K).
  ring. }
generalize (div_2_2_core prec emax nan_plus nan_minus nan_opp nan_fma nan_div Hp7 x0 x1 y0 y1).
destruct (IeeeModel.div_2_2 prec emax nan_plus nan_minus nan_opp nan_fma nan_div x0 x1 y0 y1)
  as [z0 z1].
intros [_ K]. destruct (K F0 F1 G0 G1 Zy0 Nx Ny) as [C [T _]].
assert (Fz : is_finite prec emax z0 = true) by exact (T HX HQ).
split; [exact Fz|exact (proj1 (C Fz))].
Qed.

(* div_1_2 is div_2_2 on (guard a, +0). *)
Lemma div_1_2_eq :
  forall prec emax {Hp : Prec_gt_0 prec} {He : BinarySingleNaN.Prec_lt_emax prec emax}
         nan_plus nan_minus nan_opp nan_fma nan_div a y0 y1,
  IeeeModel.div_1_2 prec emax nan_plus nan_minus nan_opp nan_fma nan_div a y0 y1 =
  IeeeModel.div_2_2 prec emax nan_plus nan_minus nan_opp nan_fma nan_div
    (IeeeOperations.guard prec emax nan_plus a) (IeeeOperations.pzero prec emax) y0 y1.
Proof.
intros. unfold IeeeModel.div_1_2. cbv zeta.
destruct (IeeeModel.div_2_2 prec emax nan_plus nan_minus nan_opp nan_fma nan_div
            (IeeeOperations.guard prec emax nan_plus a) (IeeeOperations.pzero prec emax) y0 y1).
reflexivity.
Qed.

(* (a, 0) is a normalized pair. *)
Lemma normalized_2_single :
  forall emin prec {Hp : Prec_gt_0 prec} a, generic_format radix2 (FLT_exp emin prec) a ->
  normalized_2 emin prec a 0.
Proof.
intros emin prec Hp a Fa. repeat split; trivial. apply generic_format_0.
unfold RN. rewrite Rplus_0_r. symmetry. apply round_generic; auto with typeclass_instances.
Qed.

(* div_1_2 from div_2_2_core: the facts of the core for (guard a, +0). *)
Lemma div_1_2_core :
  forall prec emax {Hp : Prec_gt_0 prec} {He : BinarySingleNaN.Prec_lt_emax prec emax}
         nan_plus nan_minus nan_opp nan_fma nan_div,
  (7 <= prec)%Z ->
  forall a y0 y1 : binary_float prec emax,
  let '(z0, z1) := IeeeModel.div_1_2 prec emax nan_plus nan_minus nan_opp nan_fma nan_div a y0 y1 in
  (is_finite prec emax z0 = true ->
   is_finite prec emax a = true /\ is_finite prec emax y0 = true /\ B2R prec emax y0 <> 0) /\
  (is_finite prec emax a = true -> is_finite prec emax y0 = true ->
   is_finite prec emax y1 = true -> B2R prec emax y0 <> 0 ->
   normalized_2 (3 - emax - prec) prec (B2R prec emax y0) (B2R prec emax y1) ->
   (is_finite prec emax z0 = true ->
    is_finite prec emax z1 = true /\
    normalized_2 (3 - emax - prec) prec (B2R prec emax z0) (B2R prec emax z1) /\
    Rabs ((B2R prec emax z0 + B2R prec emax z1) - (B2R prec emax a / (B2R prec emax y0 + B2R prec emax y1)))
    <= (15 + (56 * u prec)) * u prec ^ 2 * Rabs (B2R prec emax a / (B2R prec emax y0 + B2R prec emax y1))
       + 1 * eta (3 - emax - prec) + 2 * eta (3 - emax - prec) / Rabs (B2R prec emax y0)) /\
   (Rabs (B2R prec emax a) <= bpow radix2 (emax - 1) ->
    Rabs (B2R prec emax a / (B2R prec emax y0 + B2R prec emax y1)) <= bpow radix2 (emax - 1) ->
    is_finite prec emax z0 = true) /\
   (is_finite prec emax z0 = false ->
    round radix2 (FLT_exp (3 - emax - prec) prec) (Znearest tie_even)
      (B2R prec emax a / B2R prec emax y0) <> 0)).
Proof.
intros prec emax Hp He nan_plus nan_minus nan_opp nan_fma nan_div Hp7 a y0 y1.
rewrite div_1_2_eq.
generalize (div_2_2_core prec emax nan_plus nan_minus nan_opp nan_fma nan_div Hp7
              (IeeeOperations.guard prec emax nan_plus a) (IeeeOperations.pzero prec emax) y0 y1).
rewrite (guard_val prec emax nan_plus a), (guard_finite prec emax nan_plus a).
replace (B2R prec emax (IeeeOperations.pzero prec emax)) with 0 by reflexivity.
rewrite Rplus_0_r.
destruct (IeeeModel.div_2_2 prec emax nan_plus nan_minus nan_opp nan_fma nan_div
            (IeeeOperations.guard prec emax nan_plus a) (IeeeOperations.pzero prec emax) y0 y1)
  as [z0 z1].
intros [C K]. split.
- intros Fz. destruct (C Fz) as [Fa R]. split; [exact Fa|exact R].
- intros Fa G0 G1 Zy Ny.
  exact (K Fa eq_refl G0 G1 Zy (normalized_2_single _ _ _ (generic_format_B2R prec emax a)) Ny).
Qed.

Theorem div_1_2_ieee_correct : div_1_2_ieee_spec.
Proof.
intros prec emax Hp He nan_plus nan_minus nan_opp nan_fma nan_div Hp7 a y0 y1 Fa G0 G1 Ny Zy.
assert (Zy0 : B2R prec emax y0 <> 0).
{ intros K. apply Zy. unfold val. rewrite K.
  rewrite (normalized_2_zero (3 - emax - prec) prec (B2R prec emax y0) (B2R prec emax y1) Ny K).
  ring. }
generalize (div_1_2_core prec emax nan_plus nan_minus nan_opp nan_fma nan_div Hp7 a y0 y1).
destruct (IeeeModel.div_1_2 prec emax nan_plus nan_minus nan_opp nan_fma nan_div a y0 y1)
  as [z0 z1].
intros [_ K]. exact (proj1 (K Fa G0 G1 Zy0 Ny)).
Qed.

Theorem div_1_2_ieee_finite : div_1_2_ieee_finite_spec.
Proof.
intros prec emax Hp He nan_plus nan_minus nan_opp nan_fma nan_div Hp7 a y0 y1 Fa G0 G1 Ny Zy
  HX HQ.
assert (Zy0 : B2R prec emax y0 <> 0).
{ intros K. apply Zy. unfold val. rewrite K.
  rewrite (normalized_2_zero (3 - emax - prec) prec (B2R prec emax y0) (B2R prec emax y1) Ny K).
  ring. }
generalize (div_1_2_core prec emax nan_plus nan_minus nan_opp nan_fma nan_div Hp7 a y0 y1).
destruct (IeeeModel.div_1_2 prec emax nan_plus nan_minus nan_opp nan_fma nan_div a y0 y1)
  as [z0 z1].
intros [_ K]. destruct (K Fa G0 G1 Zy0 Ny) as [C [T _]].
assert (Fz : is_finite prec emax z0 = true) by exact (T HX HQ).
split; [exact Fz|exact (proj1 (C Fz))].
Qed.
