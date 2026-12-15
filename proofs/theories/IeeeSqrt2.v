(* sqrt_2 in the IEEE model: the square root of a 2-limb number (LLMPR23 Algorithm 8,
   SQRTDWtoDW), with infinities and NaNs.

   The kernel (proofs/gen/IeeeModel.v), each operation an operation of Flocq's
   binary_float rounded to nearest even:
       sh = sqrt x0                          the leading square root
       e  = fms sh sh x0                     sh^2 - x0, with an FMA
       r  = sub x1 e                         the remainder x - sh^2
       h2 = prod sh 2                        2 sh (the constant 2 is up_bound_dot_1_2)
       sl = div r h2                         the correction
       (z0, z1) = Fast2Sum(sh, sl).

   What is proved.
   - sqrt_2_ieee_correct (sqrt_2_ieee_spec of proofs/gen/IeeeStatements.v): for finite x0,
     x1 with x normalized and x > 0, a finite z0 means a finite z1, and the pair has the
     claims of the real model: it is normalized and
         |z - sqrt x| <= 25/8 u^2 sqrt x + eta/2 + eta/(2 sqrt x0);
   - sqrt_2_ieee_finite (sqrt_2_ieee_finite_spec): z0 and z1 are finite, with no threshold:
     the square root never overflows;
   - sqrt_2_core: these facts, and that a finite z0 means a finite x0 > 0, which the full
     kernel of IeeeDivSqrt.v uses.

   Sources. LLMPR23: V. Lefèvre, N. Louvet, J.-M. Muller, J. Picot, L. Rideau, "Accurate
   calculation of Euclidean norms using double-word arithmetic", ACM TOMS 49(1), 2023,
   Algorithm 8 and Theorem 3.6 (only the published statement; this file does not use its
   Coq annex). The claims of the real model are those of Sqrt2.v (sqrt_2_correct), which
   also proves the facts used here on sh, the remainder, h2 and sl. The IEEE operations:
   Flocq's Binary.v (Bsqrt_correct, Bdiv_correct, Bfma_correct, Bminus_correct,
   Bplus_correct) through IeeeBridge.v and IeeeDivSqrtOps.v.

   The plan, in plain words. As for the quotients (IeeeDiv21.v), the kernel is followed
   operation by operation, each value being finite exactly when the value of the real
   model is in range, and then equal to it. Here every value is in range as soon as x0 is
   a finite positive number:
   - sh = RN(sqrt x0) is finite (Flocq: the square root of a finite positive number is
     finite), and S <= sh <= 2S with S the power of two below sqrt x0 (Sqrt2.v);
   - |sh^2 - x0| <= 4u S^2 <= 4u x0 (Sqrt2.v), and |x1| <= u x0: e and r are at most a
     fraction of x0, which is in range;
   - h2 = RN(2 sh) = 2 sh (Sqrt2.v) and 2 sh <= 4 sqrt x0 < 2^emax, since
     16 x0 < 16 * 2^emax <= 2^(2 emax);
   - |sl| <= |sh| (Sqrt2.v), so |sh + sl| <= 2 sh, a number of the format in range.
   Then the real model's claims give a normalized pair and z1 is finite.

   A finite z0 means a finite x0 >= 0 (the square root of a negative number or of a NaN is
   a NaN, that of +infinity is +infinity). And x0 is not a zero: then sh and h2 = sh * 2
   are zeros, sl = r / 0 is not finite, and neither is z0.

   The precision is that of the claims: at least 5 bits. The claims also assume
   emin <= 2 - 2 prec, which holds in the IEEE model, where emin = 3 - emax - prec and
   emax > prec (sqrt_2_emin). *)
From Stdlib Require Import Reals ZArith List Arith Bool Lia Lra Psatz.
From Flocq Require Import Core Binary.
From Kairn.Gen Require Import Model Statements IeeeStatements.
From Kairn Require Import Format Normalized Sqrt2 IeeeBridge IeeeVocabulary IeeeOps IeeeFull.
From Kairn Require Import IeeeMul22 IeeeDivSqrtOps.
From Kairn Require IeeeOperations.
From Kairn.Gen Require IeeeModel.
Open Scope R_scope.

(* The hypothesis on emin of the claims of sqrt_2 holds in the IEEE model. *)
Lemma sqrt_2_emin :
  forall prec emax, BinarySingleNaN.Prec_lt_emax prec emax -> (ieee_emin prec emax <= 2 - 2 * prec)%Z.
Proof. intros prec emax He. unfold ieee_emin. unfold BinarySingleNaN.Prec_lt_emax in He. lia. Qed.

Section IeeeSqrt2.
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
Variable nan_sqrt : float -> nan_of.

Notation emin := (3 - emax - prec)%Z.
Notation fexp := (FLT_exp emin prec).
Notation format := (generic_format radix2 fexp).
Notation rnd := (round radix2 fexp (Znearest tie_even)).
Notation fin x := (is_finite prec emax x = true).
Notation b2r := (B2R prec emax).
Notation sub := (IeeeOperations.sub prec emax nan_minus).
Notation fms := (IeeeOperations.fms prec emax nan_opp nan_fma).
Notation prod := (IeeeOperations.prod prec emax nan_fma).
Notation fdiv := (IeeeOperations.div prec emax nan_div).
Notation fsqrt := (IeeeOperations.sqrt prec emax nan_sqrt).
Notation two := (IeeeModel.up_bound_dot_1_2 prec emax).
Notation inrange := (inrange emax).
Notation Omega := (Omega prec emax).
Notation sqrt2 := (IeeeModel.sqrt_2 prec emax nan_plus nan_minus nan_opp nan_fma nan_div nan_sqrt).
Notation f2s := (IeeeModel.fast_two_sum prec emax nan_plus nan_minus).

Let Hprec : (0 < prec)%Z.
Proof. exact prec_gt_0_. Qed.
Let Hemax : (prec < emax)%Z.
Proof. exact prec_lt_emax_. Qed.

Lemma sqrt_2_eq :
  forall x0 x1 : float,
  sqrt2 x0 x1 =
  f2s (fsqrt x0) (fdiv (sub x1 (fms (fsqrt x0) (fsqrt x0) x0)) (prod (fsqrt x0) two)).
Proof. intros. reflexivity. Qed.

Lemma sqrt_2_model :
  forall X0 X1 : R,
  let Sh := rnd (sqrt X0) in let E := rnd (Sh * Sh + - X0) in let R := rnd (X1 - E) in
  let H2 := rnd (Sh * up_bound_dot_1_2 emin prec + 0) in let Sl := rnd (R / H2) in
  sqrt_2 emin prec tie_even X0 X1 = fast_two_sum emin prec tie_even Sh Sl.
Proof. intros. reflexivity. Qed.

(* 4 sqrt x0 is below 2^emax for every x0 of the range. *)
Lemma four_sqrt_lt : (4 <= prec)%Z -> forall X0, 0 <= X0 -> X0 < bpow radix2 emax ->
  4 * sqrt X0 < bpow radix2 emax.
Proof.
intros Hp X0 P0 HX.
assert (B16 : 16 <= bpow radix2 emax).
{ change 16 with (bpow radix2 4). apply bpow_le. lia. }
assert (S0 : 0 <= sqrt X0) by apply sqrt_pos.
assert (SS : sqrt X0 * sqrt X0 = X0) by (apply sqrt_sqrt; exact P0).
destruct (Rlt_or_le (4 * sqrt X0) (bpow radix2 emax)) as [K|K]; trivial.
exfalso.
assert (K2 : bpow radix2 emax * bpow radix2 emax <= (4 * sqrt X0) * (4 * sqrt X0)).
{ apply Rmult_le_compat; lra. }
assert (K3 : 16 * X0 < 16 * bpow radix2 emax) by lra.
assert (K4 : 16 * bpow radix2 emax <= bpow radix2 emax * bpow radix2 emax)
  by (apply Rmult_le_compat_r; lra).
nra.
Qed.

(** * The kernel, followed operation by operation *)

Lemma sqrt_2_core :
  (5 <= prec)%Z ->
  forall x0 x1 : float,
  let '(z0, z1) := sqrt2 x0 x1 in
  (fin z0 -> fin x0 /\ 0 < b2r x0) /\
  (fin x0 -> fin x1 -> 0 < b2r x0 -> normalized_2 emin prec (b2r x0) (b2r x1) ->
   fin z0 /\ fin z1 /\ normalized_2 emin prec (b2r z0) (b2r z1) /\
   Rabs ((b2r z0 + b2r z1) - (sqrt (b2r x0 + b2r x1)))
   <= (25 / 8) * u prec ^ 2 * Rabs (sqrt (b2r x0 + b2r x1)) + (1 / 2) * eta emin
      + (1 / 2) * eta emin / sqrt (b2r x0)).
Proof.
intros Hp x0 x1.
assert (Hp4 : (4 <= prec)%Z) by lia.
assert (He : (emin <= 2 - 2 * prec)%Z) by lia.
destruct (const_two prec emax) as [Fc [Vc Ec]].
rewrite sqrt_2_eq.
set (sh := fsqrt x0). set (e := fms sh sh x0). set (r := sub x1 e). set (h2 := prod sh two).
set (sl := fdiv r h2).
generalize (f2s_step prec emax nan_plus nan_minus sh sl).
destruct (f2s sh sl) as [z0 z1]. intros [C2 V2].
split.
{ (* the cone of z0 *)
  intros Fz. destruct (C2 Fz) as [Fsh Fsl].
  assert (Fr : fin r) by exact (div_finite_l prec emax nan_div r h2 Fsl).
  destruct (sub_finite_inv prec emax nan_minus x1 e Fr) as [_ Fe].
  destruct (fms_finite_inv prec emax nan_opp nan_fma sh sh x0 Fe) as [_ [_ F0]].
  destruct (sqrt_finite_inv prec emax nan_sqrt x0 Fsh) as [_ P0].
  split; [exact F0|].
  destruct (Rle_lt_or_eq_dec 0 (b2r x0) P0) as [P|Z]; trivial.
  exfalso.
  assert (Zsh : b2r sh = 0).
  { unfold sh. rewrite (proj1 (sqrt_correct prec emax nan_sqrt x0)), <- Z, sqrt_0.
    apply round_0; auto with typeclass_instances. }
  destruct (prod_zero prec emax nan_fma sh two Fsh Fc Zsh) as [Fh Zh].
  generalize (div_not_finite prec emax nan_div r h2 (or_intror (or_intror (conj Fh Zh)))).
  fold sl. congruence. }
intros F0 F1 P0 Nx.
set (X0 := b2r x0) in *. set (X1 := b2r x1) in *.
assert (Hx : 0 < X0 + X1) by exact (normalized_2_pos emin prec X0 X1 Nx P0).
generalize (sqrt_2_sh_range emin prec Hp He X0 X1 Nx Hx). cbv zeta.
set (S := bpow radix2 (mag radix2 (sqrt X0) - 1)). set (Sh := rnd (sqrt X0)).
intros [_ [[SSh ShS] _]].
generalize (sqrt_2_remainder_small emin prec Hp He X0 X1 Nx Hx). cbv zeta. fold S Sh.
intros Rem.
generalize (sqrt_2_h2 emin prec Hp He X0). cbv zeta. fold Sh. intros Eh2.
generalize (sqrt_2_sl_le_sh emin prec Hp He X0 X1 Nx Hx). cbv zeta. fold Sh. intros Bsl.
set (E := rnd (Sh * Sh + - X0)). set (R := rnd (X1 - E)).
set (H2 := rnd (Sh * up_bound_dot_1_2 emin prec + 0)). set (Sl := rnd (R / H2)).
fold E R in Bsl. rewrite <- Eh2 in Bsl. fold H2 Sl in Bsl.
(* the constants *)
generalize (u_le_16 prec Hp4) (eta_le_64 prec emax Hp4) (Omega_2H prec emax).
intros u16 e64 EO.
assert (u0 : 0 < u prec) by apply bpow_gt_0.
assert (e0 : 0 < eta emin) by apply bpow_gt_0.
assert (S0 : 0 < S) by apply bpow_gt_0.
assert (sq0 : 0 <= sqrt X0) by apply sqrt_pos.
assert (SX : S <= sqrt X0).
{ unfold S. generalize (bpow_mag_le radix2 (sqrt X0)). rewrite Rabs_pos_eq by lra. intros K.
  apply K. apply Rgt_not_eq. apply sqrt_lt_R0. exact P0. }
assert (SSX : S * S <= X0).
{ rewrite <- (sqrt_sqrt X0) by lra. apply Rmult_le_compat; lra. }
assert (XO : X0 <= Omega) by (generalize (b2r_le_Omega prec emax x0); fold X0; rewrite Rabs_pos_eq; lra).
assert (XI : X0 < bpow radix2 emax).
{ generalize (b2r_inrange prec emax x0). fold X0. unfold IeeeBridge.inrange.
  rewrite Rabs_pos_eq; lra. }
(* sh *)
destruct (sqrt_spec prec emax nan_sqrt x0 F0 P0) as [Fsh Vsh]. fold sh X0 Sh in Vsh.
(* e *)
assert (BE0 : Rabs (Sh * Sh + - X0) <= / 4 * X0).
{ apply Rle_trans with (1 := Rem).
  assert (K : u prec * (S * S) <= / 16 * X0).
  { apply Rmult_le_compat; [lra|apply Rmult_le_pos; lra|lra|exact SSX]. }
  lra. }
assert (IE : inrange E).
{ unfold E. apply (rnd_le_Omega prec emax). lra. }
destruct (fms_spec prec emax nan_opp nan_fma sh sh x0 Fsh Fsh F0) as [Ie Ve].
fold e in Ie, Ve. rewrite Vsh in Ie, Ve. fold X0 E in Ie, Ve.
assert (Fe : fin e) by (apply Ie; exact IE).
(* r *)
assert (BE : Rabs E <= / 4 * X0 + u prec * (/ 4 * X0) + / 2 * eta emin)
  by exact (rnd_abs_lin prec emax _ _ BE0).
assert (BX1 : Rabs X1 <= u prec * X0).
{ generalize (normalized_2_tail_rel emin prec X0 X1 Nx). rewrite (Rabs_pos_eq X0) by lra. auto. }
assert (uX : u prec * X0 <= / 16 * X0) by (apply Rmult_le_compat_r; lra).
assert (OM : 1 <= Omega).
{ rewrite EO. generalize (H_ge_8U prec emax Hp4) (U_ge_2 prec emax). lra. }
assert (IR : inrange R).
{ unfold R. apply (rnd_le_Omega prec emax). unfold Rminus.
  apply Rle_trans with (1 := Rabs_triang _ _). rewrite Rabs_Ropp. lra. }
destruct (sub_spec prec emax nan_minus x1 e F1 Fe) as [Ir Vr].
fold r X1 in Ir, Vr. rewrite (Ve Fe) in Ir, Vr. fold R in Ir, Vr.
assert (Fr : fin r) by (apply Ir; exact IR).
(* h2 *)
assert (Q : 4 * sqrt X0 < bpow radix2 emax) by (apply four_sqrt_lt; [exact Hp4|lra|exact XI]).
assert (IH2 : inrange H2).
{ unfold IeeeBridge.inrange. unfold H2. rewrite Eh2, Rabs_pos_eq by lra. lra. }
destruct (prod_spec prec emax nan_fma sh two Fsh Fc) as [Ih Vh].
fold h2 in Ih, Vh. rewrite Vsh, Vc in Ih, Vh. fold H2 in Ih, Vh.
assert (Fh : fin h2) by (apply Ih; exact IH2).
assert (Zh : b2r h2 <> 0) by (rewrite (Vh Fh); unfold H2; rewrite Eh2; lra).
(* sl *)
assert (ShO : Rabs Sh <= Omega) by (rewrite <- Vsh; apply (b2r_le_Omega prec emax)).
assert (ISl : inrange Sl) by (apply (le_Omega_inrange prec emax); lra).
destruct (div_spec prec emax nan_div r h2 Fr Fh Zh) as [Is Vs].
fold sl in Is, Vs. rewrite (Vr Fr), (Vh Fh) in Is, Vs. fold Sl in Is, Vs.
assert (Fsl : fin sl) by (apply Is; exact ISl).
(* z0 and z1 *)
assert (FH2 : format H2) by (apply generic_format_round; auto with typeclass_instances).
assert (H2O : Rabs H2 <= Omega) by (apply (inrange_le_Omega prec emax); assumption).
assert (Iz : inrange (rnd (Sh + Sl))).
{ apply (rnd_le_Omega prec emax). apply Rle_trans with (1 := Rabs_triang _ _).
  unfold H2 in H2O. rewrite Eh2, Rabs_mult, (Rabs_pos_eq 2) in H2O by lra. lra. }
destruct (V2 Fsh Fsl) as [I2 V]. rewrite Vsh, (Vs Fsl) in I2, V.
assert (Fz : fin z0) by (apply I2; exact Iz).
generalize (sqrt_2_correct emin prec Hp X0 X1 Nx Hx He).
rewrite (sqrt_2_model X0 X1). fold Sh E R H2 Sl.
destruct (fast_two_sum emin prec tie_even Sh Sl) as [Z0 Z1] eqn:EZ. intros [NZ BZ].
cbn [fst snd] in V.
destruct (V Fz NZ) as [Fz1 EV]. injection EV as E1 E2. rewrite E1, E2.
split; [exact Fz|split; [exact Fz1|split; assumption]].
Qed.

End IeeeSqrt2.

(** * The generated statements (proofs/gen/IeeeStatements.v) *)

(* A normalized pair with a positive value has a positive first limb. *)
Lemma normalized_2_lead_pos :
  forall emin prec {Hp : Prec_gt_0 prec} x0 x1, normalized_2 emin prec x0 x1 -> 0 < x0 + x1 ->
  0 < x0.
Proof.
intros emin prec Hp x0 x1 N P.
destruct (Rtotal_order x0 0) as [K|[K|K]]; trivial.
- generalize (normalized_2_neg emin prec x0 x1 N K). lra.
- generalize (normalized_2_zero emin prec x0 x1 N K). lra.
Qed.

Theorem sqrt_2_ieee_correct : sqrt_2_ieee_spec.
Proof.
intros prec emax Hp He nan_plus nan_minus nan_opp nan_fma nan_div nan_sqrt Hp5 x0 x1 F0 F1 Nx Px
  Hemin.
generalize (sqrt_2_core prec emax nan_plus nan_minus nan_opp nan_fma nan_div nan_sqrt Hp5 x0 x1).
destruct (IeeeModel.sqrt_2 prec emax nan_plus nan_minus nan_opp nan_fma nan_div nan_sqrt x0 x1)
  as [z0 z1].
intros [_ K] _. destruct (K F0 F1 (normalized_2_lead_pos _ _ _ _ Nx Px) Nx) as [_ R]. exact R.
Qed.

Theorem sqrt_2_ieee_finite : sqrt_2_ieee_finite_spec.
Proof.
intros prec emax Hp He nan_plus nan_minus nan_opp nan_fma nan_div nan_sqrt Hp5 x0 x1 F0 F1 Nx Px
  Hemin.
generalize (sqrt_2_core prec emax nan_plus nan_minus nan_opp nan_fma nan_div nan_sqrt Hp5 x0 x1).
destruct (IeeeModel.sqrt_2 prec emax nan_plus nan_minus nan_opp nan_fma nan_div nan_sqrt x0 x1)
  as [z0 z1].
intros [_ K]. destruct (K F0 F1 (normalized_2_lead_pos _ _ _ _ Nx Px) Nx) as [Fz [Fz1 _]].
split; assumption.
Qed.
