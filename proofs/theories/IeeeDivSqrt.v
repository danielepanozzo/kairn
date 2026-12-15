(* The full quotients and the full square root in the IEEE model: div_2_2_full,
   div_2_1_full, div_2_1_full_entry, div_1_2_full and sqrt_2_full, each a core kernel
   followed by the fix-up of IEEE-like results (docs/developer/design/divsqrt.md, "IEEE-like
   results").

   The fix-up of a quotient, with t = x0 / y0 the IEEE quotient of the leading limbs
   (IeeeDivSqrtOps.fixup_div):
       f  = |z0| < +inf                    is the core's leading result finite?
       r0 = t * inf, tz = (t == 0)
       s0 = tz ? t : r0                    a zero t stays; otherwise the infinity of t's
                                           sign, or a NaN
       s1 = (s0 == s0) ? +0 : s0           +0 after an infinity or a zero, NaN after a NaN
       (w0, w1) = f ? (z0, z1) : (s0, s1).
   The fix-up of the square root, with t = sqrt(x0) (IeeeDivSqrtOps.fixup_sqrt):
       f = |z0| < +inf, r1 = (t == t) ? +0 : t, (w0, w1) = f ? (z0, z1) : (t, r1).

   What is proved: the statements K_full_spec of proofs/gen/IeeeStatements.v, as theorems
   K_full_correct. For a quotient x / y (y = a for div_2_1, x = a for div_1_2), on
   canonical 2-limb operands, with "ok" meaning that x0 and y0 are finite and y0 <> 0:
     F1  the result (w0, w1) is canonical;
     F2  ok and a finite w0: the result is finite, normalized, and within the bound of the
         core's claims (proofs/gen/IeeeStatements.v) of the exact quotient;
     F3  ok, |x| <= 2^(emax-1) and |x/y| <= 2^(emax-1): w0 is finite;
     F4  ok and w0 not finite: (w0, w1) is (infinity of the sign of x/y, +0);
     F5  not ok: (w0, w1) is the canonical form of t, or (t, +0) when t is a zero.
   For the square root, with "ok" meaning that x0 is finite and positive:
     F1  the result is canonical;
     F2  ok: the result is finite, normalized, and within 25/8 u^2 sqrt x + eta/2 +
         eta/(2 sqrt x0) of sqrt x (no threshold: the square root never overflows);
     F5  not ok: (w0, w1) is the canonical form of t = sqrt x0, or (t, +0) when x0 is a
         zero.

   Where the facts come from.
   - IeeeDiv21.div_2_1_core, IeeeDiv22.div_2_2_core and div_1_2_core, IeeeSqrt2.sqrt_2_core:
     the core kernels in the IEEE model, followed operation by operation. They give F2 and
     F3 directly, and for F4 that a core whose z0 is not finite has a leading quotient
     RN(x0/y0) that is not zero.
   - IeeeDivSqrtOps.lead_div (from Flocq's Bdiv_correct): when RN(x0/y0) is not zero, t is
     not a zero and t * inf is the infinity of the sign of x0/y0, whether t overflowed or
     not; that sign is the sign of x/y because x and y are normalized (normalized_sign).
   - IeeeDivSqrtOps.div_special and sqrt_special (from the definitions of Flocq's Bdiv and
     Bsqrt on the special values): when the operands are not ok, t is not finite or is a
     zero. A zero t comes from a finite x0 over an infinite y0, or from x0 = +-0 for the
     square root; it is then the result, followed by +0.
   - IeeeDivSqrtOps.full_template_div and full_template_sqrt: the statements from these
     facts, by cases on the tests of the fix-up.

   The route. The program representation of IeeeBridge.v (Program.v) has no quotient and no
   square root. Extending it would touch the bridge, the cone and every program of the
   other kernels; and a quotient does not fit it anyway, since a finite number over an
   infinity is a finite zero, while the bridge rests on "a non-finite operand gives a
   non-finite result". So each core is simulated directly, operation by operation, in
   IeeeDiv21.v, IeeeDiv22.v and IeeeSqrt2.v, with the operations' specifications of
   IeeeBridge.v and IeeeDivSqrtOps.v; mul_2_1 inside div_2_2 reuses the program of
   IeeeMore.v. *)
From Stdlib Require Import Reals ZArith List Arith Bool Lia Lra Psatz.
From Flocq Require Import Core Binary.
From Kairn.Gen Require Import Model Statements IeeeStatements.
From Kairn Require Import Format Normalized IeeeBridge IeeeVocabulary IeeeOps IeeeFull.
From Kairn Require Import IeeeDivSqrtOps IeeeDiv21 IeeeDiv22 IeeeSqrt2.
From Kairn Require IeeeOperations.
From Kairn.Gen Require IeeeModel.
Open Scope R_scope.

Section IeeeDivSqrt.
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
Notation rnd := (round radix2 (FLT_exp emin prec) (Znearest tie_even)).
Notation fin x := (is_finite prec emax x = true).
Notation b2r := (B2R prec emax).
Notation fdiv := (IeeeOperations.div prec emax nan_div).
Notation fsqrt := (IeeeOperations.sqrt prec emax nan_sqrt).
Notation guard := (IeeeOperations.guard prec emax nan_plus).
Notation pzero := (IeeeOperations.pzero prec emax).
Notation H := (bpow radix2 (emax - 1)).
Notation fixup_div := (fixup_div prec emax nan_abs nan_mult).
Notation fixup_sqrt := (fixup_sqrt prec emax nan_abs).
Notation div21 := (IeeeModel.div_2_1 prec emax nan_plus nan_minus nan_opp nan_fma nan_div).
Notation div21e := (IeeeModel.div_2_1_entry prec emax nan_plus nan_minus nan_opp nan_fma nan_div).
Notation div22 := (IeeeModel.div_2_2 prec emax nan_plus nan_minus nan_opp nan_fma nan_div).
Notation div12 := (IeeeModel.div_1_2 prec emax nan_plus nan_minus nan_opp nan_fma nan_div).
Notation sqrt2 := (IeeeModel.sqrt_2 prec emax nan_plus nan_minus nan_opp nan_fma nan_div nan_sqrt).

Let Hprec : (0 < prec)%Z.
Proof. exact prec_gt_0_. Qed.
Let Hemax : (prec < emax)%Z.
Proof. exact prec_lt_emax_. Qed.

(** * Signs *)

(* The sign of x0/y0 is that of x/y, for normalized x and y and x0, y0 not zero. *)
Lemma quot_sign :
  forall X0 X1 Y0 Y1, normalized_2 emin prec X0 X1 -> normalized_2 emin prec Y0 Y1 ->
  X0 <> 0 -> Y0 <> 0 -> Rlt_bool (X0 / Y0) 0 = Rlt_bool ((X0 + X1) / (Y0 + Y1)) 0.
Proof.
intros X0 X1 Y0 Y1 Nx Ny ZX ZY.
destruct (normalized_sign prec emax X0 X1 Nx ZX) as [ZX' SX].
destruct (normalized_sign prec emax Y0 Y1 Ny ZY) as [ZY' SY].
rewrite <- (sign_div X0 Y0 ZX ZY), <- (sign_div (X0 + X1) (Y0 + Y1) ZX' ZY'), SX, SY.
reflexivity.
Qed.

Lemma quot_sign_1 :
  forall X0 X1 A, normalized_2 emin prec X0 X1 -> X0 <> 0 -> A <> 0 ->
  Rlt_bool (X0 / A) 0 = Rlt_bool ((X0 + X1) / A) 0.
Proof.
intros X0 X1 A Nx ZX ZA.
destruct (normalized_sign prec emax X0 X1 Nx ZX) as [ZX' SX].
rewrite <- (sign_div X0 A ZX ZA), <- (sign_div (X0 + X1) A ZX' ZA), SX. reflexivity.
Qed.

(** * The five statements of a quotient, from the facts of its core *)

Lemma full_div_facts :
  forall (z0 z1 x0 y0 : float) (cond : Prop) (P : float -> float -> Prop) (s : bool),
  (fin z0 -> fin x0 /\ fin y0 /\ b2r y0 <> 0) ->
  (fin x0 -> fin y0 -> b2r y0 <> 0 ->
   (fin z0 -> fin z1 /\ normalized_2 emin prec (b2r z0) (b2r z1) /\ P z0 z1) /\
   (cond -> fin z0) /\
   (is_finite prec emax z0 = false -> rnd (b2r x0 / b2r y0) <> 0) /\
   (b2r x0 <> 0 -> Rlt_bool (b2r x0 / b2r y0) 0 = s)) ->
  let '(w0, w1) := fixup_div z0 z1 (fdiv x0 y0) in
  canonical_2 w0 w1 /\
  (fin x0 /\ fin y0 /\ b2r y0 <> 0 -> fin w0 ->
   fin w1 /\ normalized_2 emin prec (b2r w0) (b2r w1) /\ P w0 w1) /\
  (fin x0 /\ fin y0 /\ b2r y0 <> 0 -> cond -> fin w0) /\
  (fin x0 /\ fin y0 /\ b2r y0 <> 0 -> ~ fin w0 -> w0 = B754_infinity prec emax s /\ w1 = pzero) /\
  (~ (fin x0 /\ fin y0 /\ b2r y0 <> 0) -> canonical_of_zero (fdiv x0 y0) w0 w1).
Proof.
intros z0 z1 x0 y0 cond P s Cone K.
apply (full_template_div prec emax nan_abs nan_mult z0 z1 (fdiv x0 y0) _ cond P s).
- exact Cone.
- intros [F0 [G0 Z]]. exact (proj1 (K F0 G0 Z)).
- intros [F0 [G0 Z]]. exact (proj1 (proj2 (K F0 G0 Z))).
- intros [F0 [G0 Z]] Nz. destruct (K F0 G0 Z) as [_ [_ [Ov Sg]]].
  assert (R := Ov Nz).
  assert (X0 : b2r x0 <> 0).
  { intros E. apply R. rewrite E. unfold Rdiv. rewrite Rmult_0_l.
    apply round_0; auto with typeclass_instances. }
  destruct (lead_div prec emax nan_mult nan_div x0 y0 F0 G0 Z R) as [T1 T2].
  rewrite <- (Sg X0). split; assumption.
- intros K'. exact (div_special prec emax nan_div x0 y0 K').
Qed.

(** * div_2_1_full and div_2_1_full_entry *)

Lemma div_2_1_full_eq :
  forall x0 x1 a : float,
  IeeeModel.div_2_1_full prec emax nan_plus nan_minus nan_opp nan_abs nan_fma nan_mult nan_div
    x0 x1 a
  = fixup_div (fst (div21 x0 x1 a)) (snd (div21 x0 x1 a)) (fdiv x0 a).
Proof. intros. unfold IeeeModel.div_2_1_full. destruct (div21 x0 x1 a). reflexivity. Qed.

Lemma div_2_1_full_facts :
  (4 <= prec)%Z ->
  forall x0 x1 a : float, canonical_2 x0 x1 ->
  let '(w0, w1) :=
    IeeeModel.div_2_1_full prec emax nan_plus nan_minus nan_opp nan_abs nan_fma nan_mult nan_div
      x0 x1 a in
  canonical_2 w0 w1 /\
  (fin x0 /\ fin a /\ b2r a <> 0 -> fin w0 ->
   fin w1 /\ normalized_2 emin prec (b2r w0) (b2r w1) /\
   Rabs ((b2r w0 + b2r w1) - ((b2r x0 + b2r x1) / b2r a))
   <= 3 * u prec ^ 2 * Rabs ((b2r x0 + b2r x1) / b2r a) + 1 * eta emin
      + 2 * eta emin / Rabs (b2r a)) /\
  (fin x0 /\ fin a /\ b2r a <> 0 ->
   Rabs (b2r x0 + b2r x1) <= H /\ Rabs ((b2r x0 + b2r x1) / b2r a) <= H -> fin w0) /\
  (fin x0 /\ fin a /\ b2r a <> 0 -> ~ fin w0 ->
   w0 = B754_infinity prec emax (Rlt_bool ((b2r x0 + b2r x1) / b2r a) 0) /\ w1 = pzero) /\
  (~ (fin x0 /\ fin a /\ b2r a <> 0) -> canonical_of_zero (fdiv x0 a) w0 w1).
Proof.
intros Hp x0 x1 a Cx. rewrite div_2_1_full_eq.
generalize (div_2_1_core prec emax nan_plus nan_minus nan_opp nan_fma nan_div Hp x0 x1 a).
destruct (div21 x0 x1 a) as [z0 z1]. cbn [fst snd]. intros [Cone K].
apply full_div_facts; [exact Cone|].
intros F0 Fa Za. destruct (canonical_2_finite prec emax x0 x1 Cx F0) as [F1 Nx].
destruct (K F0 F1 Fa Za Nx) as [C [T O]].
split; [exact C|split; [intros [HX HQ]; exact (T HX HQ)|split; [exact O|]]].
intros ZX. exact (quot_sign_1 _ _ _ Nx ZX Za).
Qed.

Lemma div_2_1_full_entry_eq :
  forall x0 x1 a : float,
  IeeeModel.div_2_1_full_entry prec emax nan_plus nan_minus nan_opp nan_abs nan_fma nan_mult
    nan_div x0 x1 a
  = fixup_div (fst (div21 x0 x1 (guard a))) (snd (div21 x0 x1 (guard a))) (fdiv x0 a).
Proof.
intros. unfold IeeeModel.div_2_1_full_entry.
rewrite (div_2_1_entry_eq prec emax nan_plus nan_minus nan_opp nan_fma nan_div x0 x1 a).
destruct (div21 x0 x1 (guard a)). reflexivity.
Qed.

Lemma div_2_1_full_entry_facts :
  (4 <= prec)%Z ->
  forall x0 x1 a : float, canonical_2 x0 x1 ->
  let '(w0, w1) :=
    IeeeModel.div_2_1_full_entry prec emax nan_plus nan_minus nan_opp nan_abs nan_fma nan_mult
      nan_div x0 x1 a in
  canonical_2 w0 w1 /\
  (fin x0 /\ fin a /\ b2r a <> 0 -> fin w0 ->
   fin w1 /\ normalized_2 emin prec (b2r w0) (b2r w1) /\
   Rabs ((b2r w0 + b2r w1) - ((b2r x0 + b2r x1) / b2r a))
   <= 3 * u prec ^ 2 * Rabs ((b2r x0 + b2r x1) / b2r a) + 1 * eta emin
      + 2 * eta emin / Rabs (b2r a)) /\
  (fin x0 /\ fin a /\ b2r a <> 0 ->
   Rabs (b2r x0 + b2r x1) <= H /\ Rabs ((b2r x0 + b2r x1) / b2r a) <= H -> fin w0) /\
  (fin x0 /\ fin a /\ b2r a <> 0 -> ~ fin w0 ->
   w0 = B754_infinity prec emax (Rlt_bool ((b2r x0 + b2r x1) / b2r a) 0) /\ w1 = pzero) /\
  (~ (fin x0 /\ fin a /\ b2r a <> 0) -> canonical_of_zero (fdiv x0 a) w0 w1).
Proof.
intros Hp x0 x1 a Cx. rewrite div_2_1_full_entry_eq.
generalize (div_2_1_core prec emax nan_plus nan_minus nan_opp nan_fma nan_div Hp x0 x1 (guard a)).
rewrite (guard_val prec emax nan_plus a), (guard_finite prec emax nan_plus a).
destruct (div21 x0 x1 (guard a)) as [z0 z1]. cbn [fst snd]. intros [Cone K].
apply full_div_facts; [exact Cone|].
intros F0 Fa Za. destruct (canonical_2_finite prec emax x0 x1 Cx F0) as [F1 Nx].
destruct (K F0 F1 Fa Za Nx) as [C [T O]].
split; [exact C|split; [intros [HX HQ]; exact (T HX HQ)|split; [exact O|]]].
intros ZX. exact (quot_sign_1 _ _ _ Nx ZX Za).
Qed.

(** * div_2_2_full *)

Lemma div_2_2_full_eq :
  forall x0 x1 y0 y1 : float,
  IeeeModel.div_2_2_full prec emax nan_plus nan_minus nan_opp nan_abs nan_fma nan_mult nan_div
    x0 x1 y0 y1
  = fixup_div (fst (div22 x0 x1 y0 y1)) (snd (div22 x0 x1 y0 y1)) (fdiv x0 y0).
Proof. intros. unfold IeeeModel.div_2_2_full. destruct (div22 x0 x1 y0 y1). reflexivity. Qed.

Lemma div_2_2_full_facts :
  (7 <= prec)%Z ->
  forall x0 x1 y0 y1 : float, canonical_2 x0 x1 -> canonical_2 y0 y1 ->
  let '(w0, w1) :=
    IeeeModel.div_2_2_full prec emax nan_plus nan_minus nan_opp nan_abs nan_fma nan_mult nan_div
      x0 x1 y0 y1 in
  canonical_2 w0 w1 /\
  (fin x0 /\ fin y0 /\ b2r y0 <> 0 -> fin w0 ->
   fin w1 /\ normalized_2 emin prec (b2r w0) (b2r w1) /\
   Rabs ((b2r w0 + b2r w1) - ((b2r x0 + b2r x1) / (b2r y0 + b2r y1)))
   <= (15 + (56 * u prec)) * u prec ^ 2 * Rabs ((b2r x0 + b2r x1) / (b2r y0 + b2r y1))
      + 1 * eta emin + 2 * eta emin / Rabs (b2r y0)) /\
  (fin x0 /\ fin y0 /\ b2r y0 <> 0 ->
   Rabs (b2r x0 + b2r x1) <= H /\ Rabs ((b2r x0 + b2r x1) / (b2r y0 + b2r y1)) <= H ->
   fin w0) /\
  (fin x0 /\ fin y0 /\ b2r y0 <> 0 -> ~ fin w0 ->
   w0 = B754_infinity prec emax (Rlt_bool ((b2r x0 + b2r x1) / (b2r y0 + b2r y1)) 0) /\
   w1 = pzero) /\
  (~ (fin x0 /\ fin y0 /\ b2r y0 <> 0) -> canonical_of_zero (fdiv x0 y0) w0 w1).
Proof.
intros Hp x0 x1 y0 y1 Cx Cy. rewrite div_2_2_full_eq.
generalize (div_2_2_core prec emax nan_plus nan_minus nan_opp nan_fma nan_div Hp x0 x1 y0 y1).
destruct (div22 x0 x1 y0 y1) as [z0 z1]. cbn [fst snd]. intros [Cone K].
apply full_div_facts; [exact Cone|].
intros F0 G0 Zy. destruct (canonical_2_finite prec emax x0 x1 Cx F0) as [F1 Nx].
destruct (canonical_2_finite prec emax y0 y1 Cy G0) as [G1 Ny].
destruct (K F0 F1 G0 G1 Zy Nx Ny) as [C [T O]].
split; [exact C|split; [intros [HX HQ]; exact (T HX HQ)|split; [exact O|]]].
intros ZX. exact (quot_sign _ _ _ _ Nx Ny ZX Zy).
Qed.

(** * div_1_2_full *)

Lemma div_1_2_full_eq :
  forall a y0 y1 : float,
  IeeeModel.div_1_2_full prec emax nan_plus nan_minus nan_opp nan_abs nan_fma nan_mult nan_div
    a y0 y1
  = fixup_div (fst (div12 a y0 y1)) (snd (div12 a y0 y1)) (fdiv a y0).
Proof. intros. unfold IeeeModel.div_1_2_full. destruct (div12 a y0 y1). reflexivity. Qed.

Lemma div_1_2_full_facts :
  (7 <= prec)%Z ->
  forall a y0 y1 : float, canonical_2 y0 y1 ->
  let '(w0, w1) :=
    IeeeModel.div_1_2_full prec emax nan_plus nan_minus nan_opp nan_abs nan_fma nan_mult nan_div
      a y0 y1 in
  canonical_2 w0 w1 /\
  (fin a /\ fin y0 /\ b2r y0 <> 0 -> fin w0 ->
   fin w1 /\ normalized_2 emin prec (b2r w0) (b2r w1) /\
   Rabs ((b2r w0 + b2r w1) - (b2r a / (b2r y0 + b2r y1)))
   <= (15 + (56 * u prec)) * u prec ^ 2 * Rabs (b2r a / (b2r y0 + b2r y1))
      + 1 * eta emin + 2 * eta emin / Rabs (b2r y0)) /\
  (fin a /\ fin y0 /\ b2r y0 <> 0 ->
   Rabs (b2r a) <= H /\ Rabs (b2r a / (b2r y0 + b2r y1)) <= H -> fin w0) /\
  (fin a /\ fin y0 /\ b2r y0 <> 0 -> ~ fin w0 ->
   w0 = B754_infinity prec emax (Rlt_bool (b2r a / (b2r y0 + b2r y1)) 0) /\ w1 = pzero) /\
  (~ (fin a /\ fin y0 /\ b2r y0 <> 0) -> canonical_of_zero (fdiv a y0) w0 w1).
Proof.
intros Hp a y0 y1 Cy. rewrite div_1_2_full_eq.
generalize (div_1_2_core prec emax nan_plus nan_minus nan_opp nan_fma nan_div Hp a y0 y1).
destruct (div12 a y0 y1) as [z0 z1]. cbn [fst snd]. intros [Cone K].
apply full_div_facts; [exact Cone|].
intros Fa G0 Zy. destruct (canonical_2_finite prec emax y0 y1 Cy G0) as [G1 Ny].
destruct (K Fa G0 G1 Zy Ny) as [C [T O]].
split; [exact C|split; [intros [HX HQ]; exact (T HX HQ)|split; [exact O|]]].
intros ZA.
assert (Na : normalized_2 emin prec (b2r a) 0)
  by exact (normalized_2_single _ _ _ (generic_format_B2R prec emax a)).
generalize (quot_sign _ _ _ _ Na Ny ZA Zy). rewrite Rplus_0_r. auto.
Qed.

(** * sqrt_2_full *)

Lemma sqrt_2_full_eq :
  forall x0 x1 : float,
  IeeeModel.sqrt_2_full prec emax nan_plus nan_minus nan_opp nan_abs nan_fma nan_div nan_sqrt x0 x1
  = fixup_sqrt (fst (sqrt2 x0 x1)) (snd (sqrt2 x0 x1)) (fsqrt x0).
Proof. intros. unfold IeeeModel.sqrt_2_full. destruct (sqrt2 x0 x1). reflexivity. Qed.

Lemma sqrt_2_full_facts :
  (5 <= prec)%Z ->
  forall x0 x1 : float, canonical_2 x0 x1 ->
  let '(w0, w1) :=
    IeeeModel.sqrt_2_full prec emax nan_plus nan_minus nan_opp nan_abs nan_fma nan_div nan_sqrt
      x0 x1 in
  canonical_2 w0 w1 /\
  (fin x0 /\ 0 < b2r x0 ->
   fin w0 /\ fin w1 /\ normalized_2 emin prec (b2r w0) (b2r w1) /\
   Rabs ((b2r w0 + b2r w1) - (sqrt (b2r x0 + b2r x1)))
   <= (25 / 8) * u prec ^ 2 * Rabs (sqrt (b2r x0 + b2r x1)) + (1 / 2) * eta emin
      + (1 / 2) * eta emin / sqrt (b2r x0)) /\
  (~ (fin x0 /\ 0 < b2r x0) -> canonical_of_zero (fsqrt x0) w0 w1).
Proof.
intros Hp x0 x1 Cx. rewrite sqrt_2_full_eq.
generalize (sqrt_2_core prec emax nan_plus nan_minus nan_opp nan_fma nan_div nan_sqrt Hp x0 x1).
destruct (sqrt2 x0 x1) as [z0 z1]. cbn [fst snd]. intros [Cone K].
apply (full_template_sqrt prec emax nan_abs z0 z1 (fsqrt x0) (fin x0 /\ 0 < b2r x0)).
- exact Cone.
- intros [F0 P0]. destruct (canonical_2_finite prec emax x0 x1 Cx F0) as [F1 Nx].
  exact (K F0 F1 P0 Nx).
- intros K'. exact (sqrt_special prec emax nan_sqrt x0 K').
Qed.

End IeeeDivSqrt.

(** * The generated statements (proofs/gen/IeeeStatements.v) *)

Theorem div_2_1_full_correct : div_2_1_full_spec.
Proof.
intros prec emax Hp He nan_plus nan_minus nan_opp nan_abs nan_fma nan_mult nan_div Hp4 x0 x1 a
  Cx t. subst t.
generalize (div_2_1_full_facts prec emax nan_plus nan_minus nan_opp nan_abs nan_fma nan_mult
              nan_div Hp4 x0 x1 a Cx).
destruct (IeeeModel.div_2_1_full prec emax nan_plus nan_minus nan_opp nan_abs nan_fma nan_mult
            nan_div x0 x1 a) as [w0 w1].
generalize (fun F => proj1 (canonical_2_finite prec emax x0 x1 Cx F)).
intros Gx. full_glue.
Qed.

Theorem div_2_1_full_entry_correct : div_2_1_full_entry_spec.
Proof.
intros prec emax Hp He nan_plus nan_minus nan_opp nan_abs nan_fma nan_mult nan_div Hp4 x0 x1 a
  Cx t. subst t.
generalize (div_2_1_full_entry_facts prec emax nan_plus nan_minus nan_opp nan_abs nan_fma
              nan_mult nan_div Hp4 x0 x1 a Cx).
destruct (IeeeModel.div_2_1_full_entry prec emax nan_plus nan_minus nan_opp nan_abs nan_fma
            nan_mult nan_div x0 x1 a) as [w0 w1].
generalize (fun F => proj1 (canonical_2_finite prec emax x0 x1 Cx F)).
intros Gx. full_glue.
Qed.

Theorem div_2_2_full_correct : div_2_2_full_spec.
Proof.
intros prec emax Hp He nan_plus nan_minus nan_opp nan_abs nan_fma nan_mult nan_div Hp7 x0 x1 y0
  y1 Cx Cy t. subst t.
generalize (div_2_2_full_facts prec emax nan_plus nan_minus nan_opp nan_abs nan_fma nan_mult
              nan_div Hp7 x0 x1 y0 y1 Cx Cy).
destruct (IeeeModel.div_2_2_full prec emax nan_plus nan_minus nan_opp nan_abs nan_fma nan_mult
            nan_div x0 x1 y0 y1) as [w0 w1].
generalize (fun F => proj1 (canonical_2_finite prec emax x0 x1 Cx F)).
generalize (fun F => proj1 (canonical_2_finite prec emax y0 y1 Cy F)).
intros Gy Gx. full_glue.
Qed.

Theorem div_1_2_full_correct : div_1_2_full_spec.
Proof.
intros prec emax Hp He nan_plus nan_minus nan_opp nan_abs nan_fma nan_mult nan_div Hp7 a y0 y1
  Cy t. subst t.
generalize (div_1_2_full_facts prec emax nan_plus nan_minus nan_opp nan_abs nan_fma nan_mult
              nan_div Hp7 a y0 y1 Cy).
destruct (IeeeModel.div_1_2_full prec emax nan_plus nan_minus nan_opp nan_abs nan_fma nan_mult
            nan_div a y0 y1) as [w0 w1].
generalize (fun F => proj1 (canonical_2_finite prec emax y0 y1 Cy F)).
intros Gy. full_glue.
Qed.

Theorem sqrt_2_full_correct : sqrt_2_full_spec.
Proof.
intros prec emax Hp He nan_plus nan_minus nan_opp nan_abs nan_fma nan_div nan_sqrt Hp5 x0 x1 Cx
  Hemin t. subst t.
generalize (sqrt_2_full_facts prec emax nan_plus nan_minus nan_opp nan_abs nan_fma nan_div
              nan_sqrt Hp5 x0 x1 Cx).
destruct (IeeeModel.sqrt_2_full prec emax nan_plus nan_minus nan_opp nan_abs nan_fma nan_div
            nan_sqrt x0 x1) as [w0 w1].
generalize (fun F => proj1 (canonical_2_finite prec emax x0 x1 Cx F)).
intros Gx. unfold finite, val, ieee_emin, infinity, pos_zero, IeeeOperations.pzero in *.
intros [F1 [F2 F5]]. tauto.
Qed.
