(* One lane of the four-limb products of the round-up interval in the IEEE model, on finite
   operands: upward_mul_4 (and so upward_sqr_4, which runs the same network) from the leading
   product to the clamp (gen/kernels/upward_mul_4.kernel; docs/developer/design/upward-k.md,
   "The IEEE layer at four limbs" and "The minimum precision of the products").

   A lane multiplies P = (p0, p1, p2, p3) by Q = (q0, q1, q2, q3), each the limbs of a bound of an
   operand, Q negated where the lane's product is at most 0. Two kinds of lanes occur
   (IeeeUpward4MulSteps.plus_kind, minus_kind): heads at least 0 and later limbs at most 0, the
   limbs of upper expansions (plus); P at most 0 and Q at least 0 limb by limb (minus: every
   product is at most 0).

   The argument (the monotone route of the sums, IeeeUpward4SumLane.v): every block moves the
   total up and keeps its later values at most 0, so the candidate the guard keeps is above
   P Q, and normalized where its head is above -Omega. What the products add is finiteness: an
   operation rounded upward is finite when its exact value is at most Omega. In a minus lane
   every value is at most 0. In a plus lane the leading product passes the test
   lt(abs(p), const max), so p <= Omega - U (below_Om), and the products of two later limbs are
   small (plus_products, from precision 4): the second-level product p1 q1 and the chain of the
   lower levels stay below 0.55 U, every other value of the levels is at most them or at most 0,
   and the head line RU(p + v) is at most Omega (products_plus, levels4, renorm4).
   - products_plus, products_minus: the products, their errors and the chain (prod_out);
   - levels4: the two levels and the rest; renorm4: the renormalization into the first
     candidate (IeeeUpward4SumLane.cand);
   - mul4_lane_full: the lane, with the guard (IeeeUpward4SumLane.cand_test, pass4, fallback4)
     and the clamp (IeeeUpward4SumSteps.specials_k): a bound above P Q. *)
From Stdlib Require Import Reals ZArith List Bool Lia Lra Psatz.
From Flocq Require Import Core Binary.
From Kairn Require Import IeeeVocabulary IeeeExt IeeeDirected IeeeInterval1.
From Kairn Require Import IeeeUpwardVocabulary IeeeUpwardVocabulary2 IeeeUpwardVocabularyK.
From Kairn Require Import IeeeUpwardMax IeeeUpwardOps.
From Kairn Require IeeeOperations IeeeUpwardOperations IeeeUpwardOps2 Upward2RealSum.
From Kairn Require IeeeUpward4SumSteps IeeeUpward4SumLane IeeeUpward4MulSteps.
Import ListNotations.
Open Scope R_scope.

Section MulLane.
Variable prec emax : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.
Context {prec_lt_emax_ : BinarySingleNaN.Prec_lt_emax prec emax}.

Notation float := (binary_float prec emax).
Notation nan_of := {x : float | is_nan prec emax x = true}.
Variable nan_plus nan_minus nan_mult : float -> float -> nan_of.
Variable nan_fma : float -> float -> float -> nan_of.
Variable nan_opp nan_abs : float -> nan_of.
Variable min_nl max_nl : float -> float -> float.
Hypothesis min_ok : IeeeUpwardOperations.min_nl_ok prec emax min_nl.
Hypothesis max_ok : IeeeUpwardOperations.max_nl_ok prec emax max_nl.
Local Set Default Proof Using "All".

Notation emin := (3 - emax - prec)%Z.
Notation fexp := (FLT_exp emin prec).
Notation format := (generic_format radix2 fexp).
Notation RUf := (round radix2 fexp Zceil).
Notation Om := (omega prec emax).
Notation add_ru := (IeeeUpwardOperations.add_ru prec emax nan_plus).
Notation sub_ru := (IeeeUpwardOperations.sub_ru prec emax nan_minus).
Notation mul_ru := (IeeeUpwardOperations.mul_ru prec emax nan_mult).
Notation fma_ru := (IeeeUpwardOperations.fma_ru prec emax nan_fma).
Notation fms_ru := (IeeeUpwardOperations.fms_ru prec emax nan_opp nan_fma).
Notation fneg := (IeeeOperations.neg prec emax nan_opp).
Notation fabs := (IeeeOperations.abs prec emax nan_abs).
Notation fle := (IeeeOperations.le prec emax).
Notation flt := (IeeeOperations.lt prec emax).
Notation feq := (IeeeOperations.eq prec emax).
Notation pzero := (IeeeOperations.pzero prec emax).
Notation cmax := (IeeeUpwardOperations.cmax prec emax).
Notation U := (bpow radix2 (emax - prec)).
Notation eta := (bpow radix2 emin).

Local Notation plus_kind := (IeeeUpward4MulSteps.plus_kind prec).
Local Notation minus_kind := IeeeUpward4MulSteps.minus_kind.
Local Notation cand := (IeeeUpward4SumLane.cand prec emax).
Local Notation uadd := (IeeeUpward4SumSteps.uadd prec emax nan_plus nan_minus nan_abs min_nl max_nl min_ok max_ok).
Local Notation ts_block := (IeeeUpward4SumSteps.ts_block prec emax nan_plus nan_minus nan_abs min_nl max_nl min_ok max_ok).
Local Notation fts_w := (IeeeUpward4SumSteps.fts_w prec emax nan_plus nan_minus nan_abs min_nl max_nl min_ok max_ok).
Local Notation addn_block := (IeeeUpward4SumSteps.addn_block prec emax nan_plus nan_minus nan_abs min_nl max_nl min_ok max_ok).
Local Notation val_fmt := (IeeeUpward4SumSteps.val_fmt prec emax nan_plus nan_minus nan_abs min_nl max_nl min_ok max_ok).
Local Notation val_Om := (IeeeUpward4SumSteps.val_Om prec emax nan_plus nan_minus nan_abs min_nl max_nl min_ok max_ok).
Local Notation Om_pos := (IeeeUpward4SumSteps.Om_pos prec emax nan_plus nan_minus nan_abs min_nl max_nl min_ok max_ok).
Local Notation specials_k := (IeeeUpward4SumSteps.specials_k prec emax nan_plus nan_minus nan_abs min_nl max_nl min_ok max_ok).
Local Notation cand_test := (IeeeUpward4SumLane.cand_test prec emax nan_plus nan_minus nan_abs min_nl max_nl min_ok max_ok).
Local Notation cand_trans := (IeeeUpward4SumLane.cand_trans prec emax nan_plus nan_minus nan_abs min_nl max_nl min_ok max_ok).
Local Notation pass4 := (IeeeUpward4SumLane.pass4 prec emax nan_plus nan_minus nan_abs min_nl max_nl min_ok max_ok).
Local Notation fallback4 := (IeeeUpward4SumLane.fallback4 prec emax nan_plus nan_minus nan_abs min_nl max_nl min_ok max_ok).
Local Notation sel6 := (IeeeUpward4SumLane.sel6 prec emax nan_plus nan_minus nan_abs min_nl max_nl min_ok max_ok).
Local Notation utest := (IeeeUpward4MulSteps.utest prec emax nan_plus nan_minus nan_mult nan_fma nan_opp nan_abs min_nl max_nl min_ok max_ok).
Local Notation umul := (IeeeUpward4MulSteps.umul prec emax nan_plus nan_minus nan_mult nan_fma nan_opp nan_abs min_nl max_nl min_ok max_ok).
Local Notation uprod := (IeeeUpward4MulSteps.uprod prec emax nan_plus nan_minus nan_mult nan_fma nan_opp nan_abs min_nl max_nl min_ok max_ok).
Local Notation uprod_nonpos := (IeeeUpward4MulSteps.uprod_nonpos prec emax nan_plus nan_minus nan_mult nan_fma nan_opp nan_abs min_nl max_nl min_ok max_ok).
Local Notation umul_le := (IeeeUpward4MulSteps.umul_le prec emax nan_plus nan_minus nan_mult nan_fma nan_opp nan_abs min_nl max_nl min_ok max_ok).
Local Notation ufma_le := (IeeeUpward4MulSteps.ufma_le prec emax nan_plus nan_minus nan_mult nan_fma nan_opp nan_abs min_nl max_nl min_ok max_ok).
Local Notation ufma_nonpos := (IeeeUpward4MulSteps.ufma_nonpos prec emax nan_plus nan_minus nan_mult nan_fma nan_opp nan_abs min_nl max_nl min_ok max_ok).
Local Notation tsa_block := (IeeeUpward4MulSteps.tsa_block prec emax nan_plus nan_minus nan_mult nan_fma nan_opp nan_abs min_nl max_nl min_ok max_ok).
Local Notation fhead_block := (IeeeUpward4MulSteps.fhead_block prec emax nan_plus nan_minus nan_mult nan_fma nan_opp nan_abs min_nl max_nl min_ok max_ok).

(** * The products *)

(* What the products and the chain give the levels: finite, the errors and the products of a
   head by a later limb at most 0, and their total at least X (the exact product P Q). *)
Definition prod_out (X : R) (pp1 pp2 pp3 pp4 pp5 pp6 pp7 pp8 pp9 pp10 pp11 pp12 pc10 : float) : Prop :=
  finite pp1 /\ finite pp2 /\ finite pp3 /\ finite pp4 /\ finite pp5 /\ finite pp6 /\
  finite pp7 /\ finite pp8 /\ finite pp9 /\ finite pp10 /\ finite pp11 /\ finite pp12 /\
  finite pc10 /\
  val pp2 <= 0 /\ val pp3 <= 0 /\ val pp4 <= 0 /\ val pp5 <= 0 /\ val pp6 <= 0 /\ val pp7 <= 0 /\
  val pp8 <= 0 /\ val pp10 <= 0 /\ val pp11 <= 0 /\ val pp12 <= 0 /\
  X <= val pp1 + val pp2 + val pp3 + val pp4 + val pp5 + val pp6 + val pp7 + val pp8 + val pp9 +
       val pp10 + val pp11 + val pp12 + val pc10.

Lemma products_plus : (4 <= prec)%Z ->
  forall (p0 p1 p2 p3 q0 q1 q2 q3 : float)
         (pp1 pp2 pp3 pp4 pp5 pp6 pp7 pp8 pp9 pp10 pp11 pp12 : float)
         (pc1 pc2 pc3 pc4 pc5 pc6 pc7 pc8 pc9 pc10 : float),
  pp1 = mul_ru p0 q0 -> pp2 = fms_ru p0 q0 pp1 -> pp3 = mul_ru p0 q1 -> pp4 = fms_ru p0 q1 pp3 ->
  pp5 = mul_ru p1 q0 -> pp6 = fms_ru p1 q0 pp5 -> pp7 = mul_ru p0 q2 -> pp8 = fms_ru p0 q2 pp7 ->
  pp9 = mul_ru p1 q1 -> pp10 = fms_ru p1 q1 pp9 -> pp11 = mul_ru p2 q0 -> pp12 = fms_ru p2 q0 pp11 ->
  pc1 = mul_ru p3 q3 -> pc2 = fma_ru p3 q2 pc1 -> pc3 = fma_ru p2 q3 pc2 -> pc4 = fma_ru p3 q1 pc3 ->
  pc5 = fma_ru p2 q2 pc4 -> pc6 = fma_ru p1 q3 pc5 -> pc7 = fma_ru p3 q0 pc6 ->
  pc8 = fma_ru p2 q1 pc7 -> pc9 = fma_ru p1 q2 pc8 -> pc10 = fma_ru p0 q3 pc9 ->
  finite p0 -> finite p1 -> finite p2 -> finite p3 ->
  finite q0 -> finite q1 -> finite q2 -> finite q3 ->
  plus_kind (val p0) (val p1) (val p2) (val p3) (val q0) (val q1) (val q2) (val q3) ->
  flt (fabs pp1) cmax = true ->
  prod_out ((val p0 + val p1 + val p2 + val p3) * (val q0 + val q1 + val q2 + val q3))
    pp1 pp2 pp3 pp4 pp5 pp6 pp7 pp8 pp9 pp10 pp11 pp12 pc10 /\
  val pp9 + val pc10 <= U /\ val pp1 + U <= Om.
Proof.
intros H4 p0 p1 p2 p3 q0 q1 q2 q3 pp1 pp2 pp3 pp4 pp5 pp6 pp7 pp8 pp9 pp10 pp11 pp12
  pc1 pc2 pc3 pc4 pc5 pc6 pc7 pc8 pc9 pc10 Epp1 Epp2 Epp3 Epp4 Epp5 Epp6 Epp7 Epp8 Epp9 Epp10
  Epp11 Epp12 Epc1 Epc2 Epc3 Epc4 Epc5 Epc6 Epc7 Epc8 Epc9 Epc10 Fp0 Fp1 Fp2 Fp3 Fq0 Fq1 Fq2 Fq3
  Kd Tst.
assert (Op := Om_pos). assert (Up := IeeeUpward4MulSteps.U_pos' prec emax).
assert (Es := IeeeUpward4MulSteps.eta_small prec emax H4).
assert (UO := IeeeUpward4MulSteps.U_le_Om prec emax ltac:(lia)).
assert (UT := IeeeUpward4MulSteps.Om_U' prec emax).
destruct (utest pp1 p0 q0 Epp1 Tst Fp0 Fq0) as [_ [Lt Hpq]].
assert (Kd' := Kd). destruct Kd' as [P0 [N1 [N2 [N3 [Q0 [M1 [M2 [M3 _]]]]]]]].
destruct (IeeeUpward4MulSteps.plus_products prec emax H4 _ _ _ _ _ _ _ _ Kd ltac:(lra))
  as [B11 [B12 [B21 [B22 [B13 [B31 [B23 [B32 B33]]]]]]]].
assert (S00 : 0 <= val p0 * val q0) by nra.
assert (S01 : val p0 * val q1 <= 0) by nra. assert (S10 : val p1 * val q0 <= 0) by nra.
assert (S02 : val p0 * val q2 <= 0) by nra. assert (S20 : val p2 * val q0 <= 0) by nra.
assert (S03 : val p0 * val q3 <= 0) by nra. assert (S30 : val p3 * val q0 <= 0) by nra.
destruct (uprod pp1 pp2 p0 q0 Epp1 Epp2 Fp0 Fq0 Hpq) as [Fpp1 [Fpp2 [Npp2 [L1 _]]]].
destruct (uprod_nonpos pp3 pp4 p0 q1 Epp3 Epp4 Fp0 Fq1 S01) as [Fpp3 [Fpp4 [Npp3 [Npp4 L3]]]].
destruct (uprod_nonpos pp5 pp6 p1 q0 Epp5 Epp6 Fp1 Fq0 S10) as [Fpp5 [Fpp6 [Npp5 [Npp6 L5]]]].
destruct (uprod_nonpos pp7 pp8 p0 q2 Epp7 Epp8 Fp0 Fq2 S02) as [Fpp7 [Fpp8 [Npp7 [Npp8 L7]]]].
destruct (uprod pp9 pp10 p1 q1 Epp9 Epp10 Fp1 Fq1 ltac:(lra)) as [Fpp9 [Fpp10 [Npp10 [L9 _]]]].
destruct (umul_le H4 pp9 p1 q1 Epp9 Fp1 Fq1 (U / 4) B11 ltac:(lra) ltac:(lra)) as [_ [_ V9]].
destruct (uprod_nonpos pp11 pp12 p2 q0 Epp11 Epp12 Fp2 Fq0 S20) as [Fpp11 [Fpp12 [Npp11 [Npp12 L11]]]].
(* the chain: pc_k <= alpha_k U *)
destruct (umul_le H4 pc1 p3 q3 Epc1 Fp3 Fq3 (U / 16384) B33 ltac:(lra) ltac:(lra))
  as [Fc1 [C1 V1]].
destruct (ufma_le H4 pc2 p3 q2 pc1 Epc2 Fp3 Fq2 Fc1 (U / 2048 + 9 / 1024 * U)
            ltac:(lra) ltac:(lra) ltac:(lra)) as [Fc2 [C2 V2]].
destruct (ufma_le H4 pc3 p2 q3 pc2 Epc3 Fp2 Fq3 Fc2 (U / 2048 + 19 / 1024 * U)
            ltac:(lra) ltac:(lra) ltac:(lra)) as [Fc3 [C3 V3]].
destruct (ufma_le H4 pc4 p3 q1 pc3 Epc4 Fp3 Fq1 Fc3 (U / 256 + 30 / 1024 * U)
            ltac:(lra) ltac:(lra) ltac:(lra)) as [Fc4 [C4 V4]].
destruct (ufma_le H4 pc5 p2 q2 pc4 Epc5 Fp2 Fq2 Fc4 (U / 256 + 47 / 1024 * U)
            ltac:(lra) ltac:(lra) ltac:(lra)) as [Fc5 [C5 V5]].
destruct (ufma_le H4 pc6 p1 q3 pc5 Epc6 Fp1 Fq3 Fc5 (U / 256 + 66 / 1024 * U)
            ltac:(lra) ltac:(lra) ltac:(lra)) as [Fc6 [C6 V6]].
destruct (ufma_le H4 pc7 p3 q0 pc6 Epc7 Fp3 Fq0 Fc6 (87 / 1024 * U)
            ltac:(lra) ltac:(lra) ltac:(lra)) as [Fc7 [C7 V7]].
destruct (ufma_le H4 pc8 p2 q1 pc7 Epc8 Fp2 Fq1 Fc7 (U / 32 + 106 / 1024 * U)
            ltac:(lra) ltac:(lra) ltac:(lra)) as [Fc8 [C8 V8]].
destruct (ufma_le H4 pc9 p1 q2 pc8 Epc9 Fp1 Fq2 Fc8 (U / 32 + 164 / 1024 * U)
            ltac:(lra) ltac:(lra) ltac:(lra)) as [Fc9 [C9 V9c]].
destruct (ufma_le H4 pc10 p0 q3 pc9 Epc10 Fp0 Fq3 Fc9 (229 / 1024 * U)
            ltac:(lra) ltac:(lra) ltac:(lra)) as [Fc10 [C10 V10]].
split; [|split].
- unfold prod_out. repeat (split; [assumption|]). lra.
- lra.
- assert (Lt' := Rabs_def2 _ _ Lt).
  apply (IeeeUpward4MulSteps.below_Om prec emax); [lia | apply val_fmt | lra | lra].
Qed.

Lemma products_minus :
  forall (p0 p1 p2 p3 q0 q1 q2 q3 : float)
         (pp1 pp2 pp3 pp4 pp5 pp6 pp7 pp8 pp9 pp10 pp11 pp12 : float)
         (pc1 pc2 pc3 pc4 pc5 pc6 pc7 pc8 pc9 pc10 : float),
  pp1 = mul_ru p0 q0 -> pp2 = fms_ru p0 q0 pp1 -> pp3 = mul_ru p0 q1 -> pp4 = fms_ru p0 q1 pp3 ->
  pp5 = mul_ru p1 q0 -> pp6 = fms_ru p1 q0 pp5 -> pp7 = mul_ru p0 q2 -> pp8 = fms_ru p0 q2 pp7 ->
  pp9 = mul_ru p1 q1 -> pp10 = fms_ru p1 q1 pp9 -> pp11 = mul_ru p2 q0 -> pp12 = fms_ru p2 q0 pp11 ->
  pc1 = mul_ru p3 q3 -> pc2 = fma_ru p3 q2 pc1 -> pc3 = fma_ru p2 q3 pc2 -> pc4 = fma_ru p3 q1 pc3 ->
  pc5 = fma_ru p2 q2 pc4 -> pc6 = fma_ru p1 q3 pc5 -> pc7 = fma_ru p3 q0 pc6 ->
  pc8 = fma_ru p2 q1 pc7 -> pc9 = fma_ru p1 q2 pc8 -> pc10 = fma_ru p0 q3 pc9 ->
  finite p0 -> finite p1 -> finite p2 -> finite p3 ->
  finite q0 -> finite q1 -> finite q2 -> finite q3 ->
  minus_kind (val p0) (val p1) (val p2) (val p3) (val q0) (val q1) (val q2) (val q3) ->
  prod_out ((val p0 + val p1 + val p2 + val p3) * (val q0 + val q1 + val q2 + val q3))
    pp1 pp2 pp3 pp4 pp5 pp6 pp7 pp8 pp9 pp10 pp11 pp12 pc10 /\
  val pp1 <= 0 /\ val pp9 <= 0 /\ val pc10 <= 0.
Proof.
intros p0 p1 p2 p3 q0 q1 q2 q3 pp1 pp2 pp3 pp4 pp5 pp6 pp7 pp8 pp9 pp10 pp11 pp12
  pc1 pc2 pc3 pc4 pc5 pc6 pc7 pc8 pc9 pc10 Epp1 Epp2 Epp3 Epp4 Epp5 Epp6 Epp7 Epp8 Epp9 Epp10
  Epp11 Epp12 Epc1 Epc2 Epc3 Epc4 Epc5 Epc6 Epc7 Epc8 Epc9 Epc10 Fp0 Fp1 Fp2 Fp3 Fq0 Fq1 Fq2 Fq3
  [P0 [P1 [P2 [P3 [Q0 [Q1 [Q2 Q3]]]]]]].
assert (Op := Om_pos).
assert (K : forall a b : float, val a <= 0 -> 0 <= val b -> val a * val b <= 0) by (intros; nra).
destruct (uprod_nonpos pp1 pp2 p0 q0 Epp1 Epp2 Fp0 Fq0 (K _ _ P0 Q0)) as [Fpp1 [Fpp2 [Npp1 [Npp2 L1]]]].
destruct (uprod_nonpos pp3 pp4 p0 q1 Epp3 Epp4 Fp0 Fq1 (K _ _ P0 Q1)) as [Fpp3 [Fpp4 [Npp3 [Npp4 L3]]]].
destruct (uprod_nonpos pp5 pp6 p1 q0 Epp5 Epp6 Fp1 Fq0 (K _ _ P1 Q0)) as [Fpp5 [Fpp6 [Npp5 [Npp6 L5]]]].
destruct (uprod_nonpos pp7 pp8 p0 q2 Epp7 Epp8 Fp0 Fq2 (K _ _ P0 Q2)) as [Fpp7 [Fpp8 [Npp7 [Npp8 L7]]]].
destruct (uprod_nonpos pp9 pp10 p1 q1 Epp9 Epp10 Fp1 Fq1 (K _ _ P1 Q1)) as [Fpp9 [Fpp10 [Npp9 [Npp10 L9]]]].
destruct (uprod_nonpos pp11 pp12 p2 q0 Epp11 Epp12 Fp2 Fq0 (K _ _ P2 Q0)) as [Fpp11 [Fpp12 [Npp11 [Npp12 L11]]]].
assert (K33 := K _ _ P3 Q3).
destruct (umul pc1 p3 q3 Epc1 Fp3 Fq3 ltac:(lra)) as [Fc1 [C1 G1]].
assert (Nc1 : val pc1 <= 0) by (apply G1; [apply generic_format_0 | lra | lra]).
assert (K32 := K _ _ P3 Q2). assert (K23 := K _ _ P2 Q3). assert (K31 := K _ _ P3 Q1).
assert (K22 := K _ _ P2 Q2). assert (K13 := K _ _ P1 Q3). assert (K30 := K _ _ P3 Q0).
assert (K21 := K _ _ P2 Q1). assert (K12 := K _ _ P1 Q2). assert (K03 := K _ _ P0 Q3).
destruct (ufma_nonpos pc2 p3 q2 pc1 Epc2 Fp3 Fq2 Fc1 ltac:(lra)) as [Fc2 [Nc2 C2]].
destruct (ufma_nonpos pc3 p2 q3 pc2 Epc3 Fp2 Fq3 Fc2 ltac:(lra)) as [Fc3 [Nc3 C3]].
destruct (ufma_nonpos pc4 p3 q1 pc3 Epc4 Fp3 Fq1 Fc3 ltac:(lra)) as [Fc4 [Nc4 C4]].
destruct (ufma_nonpos pc5 p2 q2 pc4 Epc5 Fp2 Fq2 Fc4 ltac:(lra)) as [Fc5 [Nc5 C5]].
destruct (ufma_nonpos pc6 p1 q3 pc5 Epc6 Fp1 Fq3 Fc5 ltac:(lra)) as [Fc6 [Nc6 C6]].
destruct (ufma_nonpos pc7 p3 q0 pc6 Epc7 Fp3 Fq0 Fc6 ltac:(lra)) as [Fc7 [Nc7 C7]].
destruct (ufma_nonpos pc8 p2 q1 pc7 Epc8 Fp2 Fq1 Fc7 ltac:(lra)) as [Fc8 [Nc8 C8]].
destruct (ufma_nonpos pc9 p1 q2 pc8 Epc9 Fp1 Fq2 Fc8 ltac:(lra)) as [Fc9 [Nc9 C9]].
destruct (ufma_nonpos pc10 p0 q3 pc9 Epc10 Fp0 Fq3 Fc9 ltac:(lra)) as [Fc10 [Nc10 C10]].
split; [|split; [exact Npp1|split; [exact Npp9|exact Nc10]]].
unfold prod_out. repeat (split; [assumption|]). lra.
Qed.

(** * The levels *)

(* A sum with a number at most 0: at most the other operand. *)
Lemma uadd_np : forall z a b : float, z = add_ru a b -> finite a -> finite b -> val b <= 0 ->
  finite z /\ val a + val b <= val z /\ val z <= val a.
Proof.
intros z a b Ez Fa Fb Nb. assert (Ka := val_Om a).
destruct (uadd z a b Ez Fa Fb ltac:(lra)) as [Fz [Lz [Gz _]]].
split; [exact Fz|]. split; [exact Lz|]. apply Gz; [apply val_fmt | lra | lra].
Qed.

Lemma levels4 :
  forall (pp2 pp3 pp4 pp5 pp6 pp7 pp8 pp9 pp10 pp11 pp12 pc10 : float)
         (pl1 pl2 pl3 pl4 pl5 pl6 pl7 pl8 pl9 pl10 pl11 pl12 pl13 pl14 pl15 pl16 pl17 : float)
         (pl18 pl19 pl20 pl21 pl22 pl23 pl24 pl25 pl26 pl27 pl28 pl29 pl30 pl31 pl32 pl33 : float)
         (pl34 pl35 pl36 pl37 pl38 pl39 pl40 pl41 pl42 pl43 pl44 pl45 pl46 pl47 pl48 pl49 : float)
         (pl50 pl51 : float),
  pl1 = min_nl pp3 pp5 -> pl2 = max_nl pp3 pp5 -> pl3 = add_ru pl1 pl2 -> pl4 = sub_ru pl1 pl3 ->
  pl5 = add_ru pl4 pl2 ->
  pl6 = min_nl pl3 pp2 -> pl7 = max_nl pl3 pp2 -> pl8 = add_ru pl6 pl7 -> pl9 = sub_ru pl6 pl8 ->
  pl10 = add_ru pl9 pl7 ->
  pl11 = min_nl pp7 pp11 -> pl12 = max_nl pp7 pp11 -> pl13 = add_ru pl11 pl12 ->
  pl14 = sub_ru pl11 pl13 -> pl15 = add_ru pl14 pl12 ->
  pl16 = add_ru pl13 pp9 -> pl17 = sub_ru pl13 pl16 -> pl18 = add_ru pl17 pp9 ->
  pl19 = sub_ru pp9 pl16 -> pl20 = add_ru pl19 pl13 -> pl21 = min_nl pl18 pl20 ->
  pl22 = min_nl pp4 pp6 -> pl23 = max_nl pp4 pp6 -> pl24 = add_ru pl22 pl23 ->
  pl25 = sub_ru pl22 pl24 -> pl26 = add_ru pl25 pl23 ->
  pl27 = min_nl pl24 pl5 -> pl28 = max_nl pl24 pl5 -> pl29 = add_ru pl27 pl28 ->
  pl30 = sub_ru pl27 pl29 -> pl31 = add_ru pl30 pl28 ->
  pl32 = min_nl pl29 pl10 -> pl33 = max_nl pl29 pl10 -> pl34 = add_ru pl32 pl33 ->
  pl35 = sub_ru pl32 pl34 -> pl36 = add_ru pl35 pl33 ->
  pl37 = add_ru pl16 pl34 -> pl38 = sub_ru pl16 pl37 -> pl39 = add_ru pl38 pl34 ->
  pl40 = sub_ru pl34 pl37 -> pl41 = add_ru pl40 pl16 -> pl42 = min_nl pl39 pl41 ->
  pl43 = add_ru pc10 pp8 -> pl44 = add_ru pl43 pp10 -> pl45 = add_ru pl44 pp12 ->
  pl46 = add_ru pl45 pl15 -> pl47 = add_ru pl46 pl21 -> pl48 = add_ru pl47 pl26 ->
  pl49 = add_ru pl48 pl31 -> pl50 = add_ru pl49 pl36 -> pl51 = add_ru pl50 pl42 ->
  finite pp2 -> finite pp3 -> finite pp4 -> finite pp5 -> finite pp6 -> finite pp7 ->
  finite pp8 -> finite pp9 -> finite pp10 -> finite pp11 -> finite pp12 -> finite pc10 ->
  val pp2 <= 0 -> val pp3 <= 0 -> val pp4 <= 0 -> val pp5 <= 0 -> val pp6 <= 0 -> val pp7 <= 0 ->
  val pp8 <= 0 -> val pp10 <= 0 -> val pp11 <= 0 -> val pp12 <= 0 ->
  finite pl8 /\ finite pl37 /\ finite pl51 /\ val pl8 <= 0 /\
  val pp2 + val pp3 + val pp4 + val pp5 + val pp6 + val pp7 + val pp8 + val pp9 + val pp10 +
  val pp11 + val pp12 + val pc10 <= val pl8 + val pl37 + val pl51 /\
  val pl37 <= val pp9 /\ val pl51 <= val pc10.
Proof.
intros pp2 pp3 pp4 pp5 pp6 pp7 pp8 pp9 pp10 pp11 pp12 pc10 pl1 pl2 pl3 pl4 pl5 pl6 pl7 pl8 pl9
  pl10 pl11 pl12 pl13 pl14 pl15 pl16 pl17 pl18 pl19 pl20 pl21 pl22 pl23 pl24 pl25 pl26 pl27 pl28
  pl29 pl30 pl31 pl32 pl33 pl34 pl35 pl36 pl37 pl38 pl39 pl40 pl41 pl42 pl43 pl44 pl45 pl46 pl47
  pl48 pl49 pl50 pl51 Epl1 Epl2 Epl3 Epl4 Epl5 Epl6 Epl7 Epl8 Epl9 Epl10 Epl11 Epl12 Epl13 Epl14
  Epl15 Epl16 Epl17 Epl18 Epl19 Epl20 Epl21 Epl22 Epl23 Epl24 Epl25 Epl26 Epl27 Epl28 Epl29 Epl30
  Epl31 Epl32 Epl33 Epl34 Epl35 Epl36 Epl37 Epl38 Epl39 Epl40 Epl41 Epl42 Epl43 Epl44 Epl45 Epl46
  Epl47 Epl48 Epl49 Epl50 Epl51 Fpp2 Fpp3 Fpp4 Fpp5 Fpp6 Fpp7 Fpp8 Fpp9 Fpp10 Fpp11 Fpp12 Fpc10
  Npp2 Npp3 Npp4 Npp5 Npp6 Npp7 Npp8 Npp10 Npp11 Npp12.
assert (Op := Om_pos).
destruct (fts_w pp3 pp5 pl1 pl2 pl3 pl4 pl5 Epl1 Epl2 Epl3 Epl4 Epl5 Fpp3 Fpp5 Npp3 Npp5)
  as [Fl3 [Fl5 [Nl3 [Nl5 [T3 _]]]]].
destruct (fts_w pl3 pp2 pl6 pl7 pl8 pl9 pl10 Epl6 Epl7 Epl8 Epl9 Epl10 Fl3 Fpp2 Nl3 Npp2)
  as [Fl8 [Fl10 [Nl8 [Nl10 [T8 _]]]]].
destruct (fts_w pp7 pp11 pl11 pl12 pl13 pl14 pl15 Epl11 Epl12 Epl13 Epl14 Epl15 Fpp7 Fpp11 Npp7 Npp11)
  as [Fl13 [Fl15 [Nl13 [Nl15 [T13 _]]]]].
destruct (ts_block pl13 pp9 pl16 pl17 pl18 pl19 pl20 pl21 Epl16 Epl17 Epl18 Epl19 Epl20 Epl21 Fl13 Fpp9
            ltac:(generalize (val_Om pp9); lra))
  as [[Fl16 [_ [_ [_ [_ Fl21]]]]] [L16 [G16 [Nl21 [T16 _]]]]].
assert (M16 : val pl16 <= val pp9) by (apply G16; [apply val_fmt | apply val_Om | lra]).
destruct (fts_w pp4 pp6 pl22 pl23 pl24 pl25 pl26 Epl22 Epl23 Epl24 Epl25 Epl26 Fpp4 Fpp6 Npp4 Npp6)
  as [Fl24 [Fl26 [Nl24 [Nl26 [T24 _]]]]].
destruct (fts_w pl24 pl5 pl27 pl28 pl29 pl30 pl31 Epl27 Epl28 Epl29 Epl30 Epl31 Fl24 Fl5 Nl24 Nl5)
  as [Fl29 [Fl31 [Nl29 [Nl31 [T29 _]]]]].
destruct (fts_w pl29 pl10 pl32 pl33 pl34 pl35 pl36 Epl32 Epl33 Epl34 Epl35 Epl36 Fl29 Fl10 Nl29 Nl10)
  as [Fl34 [Fl36 [Nl34 [Nl36 [T34 _]]]]].
destruct (ts_block pl16 pl34 pl37 pl38 pl39 pl40 pl41 pl42 Epl37 Epl38 Epl39 Epl40 Epl41 Epl42 Fl16 Fl34
            ltac:(generalize (val_Om pl16); lra))
  as [[Fl37 [_ [_ [_ [_ Fl42]]]]] [L37 [G37 [Nl42 [T37 _]]]]].
assert (M37 : val pl37 <= val pl16) by (apply G37; [apply val_fmt | apply val_Om | lra]).
destruct (uadd_np pl43 pc10 pp8 Epl43 Fpc10 Fpp8 Npp8) as [Fl43 [L43 M43]].
destruct (uadd_np pl44 pl43 pp10 Epl44 Fl43 Fpp10 Npp10) as [Fl44 [L44 M44]].
destruct (uadd_np pl45 pl44 pp12 Epl45 Fl44 Fpp12 Npp12) as [Fl45 [L45 M45]].
destruct (uadd_np pl46 pl45 pl15 Epl46 Fl45 Fl15 Nl15) as [Fl46 [L46 M46]].
destruct (uadd_np pl47 pl46 pl21 Epl47 Fl46 Fl21 Nl21) as [Fl47 [L47 M47]].
destruct (uadd_np pl48 pl47 pl26 Epl48 Fl47 Fl26 Nl26) as [Fl48 [L48 M48]].
destruct (uadd_np pl49 pl48 pl31 Epl49 Fl48 Fl31 Nl31) as [Fl49 [L49 M49]].
destruct (uadd_np pl50 pl49 pl36 Epl50 Fl49 Fl36 Nl36) as [Fl50 [L50 M50]].
destruct (uadd_np pl51 pl50 pl42 Epl51 Fl50 Fl42 Nl42) as [Fl51 [L51 M51]].
split; [exact Fl8|]. split; [exact Fl37|]. split; [exact Fl51|]. split; [exact Nl8|].
split; [lra|]. split; lra.
Qed.

(** * The renormalization *)

Lemma renorm4 :
  forall (g : R) (pp1 pl8 pl37 pl51 : float)
         (pr1 pr2 pr3 pr4 pr5 pr6 pr10 pr11 pr12 pr13 pr14 pr15 pr16 pr17 pr18 pr19 : float)
         (pr20 pr21 pr22 pr23 pr24 pr25 pr26 pr27 pr28 pr29 pr30 pr31 pr32 pr33 pr34 : float)
         (pr35 pr36 pr37 pr38 pr39 pr40 : float) (pr9 : bool),
  pr1 = add_ru pl37 pl51 -> pr2 = sub_ru pl37 pr1 -> pr3 = add_ru pr2 pl51 ->
  pr4 = sub_ru pl51 pr1 -> pr5 = add_ru pr4 pl37 -> pr6 = min_nl pr3 pr5 ->
  pr10 = (if pr9 then pl8 else pr1) -> pr11 = (if pr9 then pr1 else pl8) ->
  pr12 = add_ru pr10 pr11 -> pr13 = sub_ru pr10 pr12 -> pr14 = add_ru pr13 pr11 ->
  pr15 = sub_ru pr13 pr14 -> pr16 = add_ru pr15 pr11 ->
  pr17 = add_ru pp1 pr12 -> pr18 = sub_ru pp1 pr17 -> pr19 = add_ru pr18 pr12 ->
  pr20 = min_nl pr16 pr6 -> pr21 = max_nl pr16 pr6 -> pr22 = add_ru pr20 pr21 ->
  pr23 = sub_ru pr20 pr22 -> pr24 = add_ru pr23 pr21 ->
  pr25 = min_nl pr14 pr22 -> pr26 = max_nl pr14 pr22 -> pr27 = add_ru pr25 pr26 ->
  pr28 = sub_ru pr25 pr27 -> pr29 = add_ru pr28 pr26 ->
  pr30 = min_nl pr19 pr27 -> pr31 = max_nl pr19 pr27 -> pr32 = add_ru pr30 pr31 ->
  pr33 = sub_ru pr30 pr32 -> pr34 = add_ru pr33 pr31 ->
  pr35 = add_ru pr24 pr29 ->
  pr36 = min_nl pr34 pr35 -> pr37 = max_nl pr34 pr35 -> pr38 = add_ru pr36 pr37 ->
  pr39 = sub_ru pr36 pr38 -> pr40 = add_ru pr39 pr37 ->
  finite pp1 -> finite pl8 -> finite pl37 -> finite pl51 -> val pl8 <= 0 ->
  format g -> 0 <= g -> g <= Om -> val pl37 + val pl51 <= g -> val pp1 + g <= Om ->
  cand (val pr17) (val pp1 + val pl8 + val pl37 + val pl51) pr17 pr32 pr38 pr40.
Proof.
intros g pp1 pl8 pl37 pl51 pr1 pr2 pr3 pr4 pr5 pr6 pr10 pr11 pr12 pr13 pr14 pr15 pr16 pr17 pr18
  pr19 pr20 pr21 pr22 pr23 pr24 pr25 pr26 pr27 pr28 pr29 pr30 pr31 pr32 pr33 pr34 pr35 pr36 pr37
  pr38 pr39 pr40 pr9 Epr1 Epr2 Epr3 Epr4 Epr5 Epr6 Epr10 Epr11 Epr12 Epr13 Epr14 Epr15 Epr16 Epr17
  Epr18 Epr19 Epr20 Epr21 Epr22 Epr23 Epr24 Epr25 Epr26 Epr27 Epr28 Epr29 Epr30 Epr31 Epr32 Epr33
  Epr34 Epr35 Epr36 Epr37 Epr38 Epr39 Epr40 Fpp1 Fl8 Fl37 Fl51 Nl8 Fg Pg Gg Hg Hg1.
assert (Op := Om_pos).
destruct (ts_block pl37 pl51 pr1 pr2 pr3 pr4 pr5 pr6 Epr1 Epr2 Epr3 Epr4 Epr5 Epr6 Fl37 Fl51
            ltac:(lra))
  as [[Fr1 [_ [_ [_ [_ Fr6]]]]] [L1 [G1 [Nr6 [T1 _]]]]].
assert (M1 : val pr1 <= g) by (apply G1; [exact Fg | lra | lra]).
destruct (tsa_block pl8 pr1 pr9 pr10 pr11 pr12 pr13 pr14 pr15 pr16 Epr10 Epr11 Epr12 Epr13 Epr14
            Epr15 Epr16 Fl8 Fr1 ltac:(generalize (val_Om pr1); lra))
  as [Fr12 [Fr14 [Fr16 [Nr14 [Nr16 [T12 G12]]]]]].
assert (M12 : val pr12 <= val pr1) by (apply G12; [apply val_fmt | apply val_Om | lra]).
destruct (fhead_block pp1 pr12 pr17 pr18 pr19 Epr17 Epr18 Epr19 Fpp1 Fr12 ltac:(lra))
  as [Fr17 [Fr19 [Nr19 T17]]].
destruct (fts_w pr16 pr6 pr20 pr21 pr22 pr23 pr24 Epr20 Epr21 Epr22 Epr23 Epr24 Fr16 Fr6 Nr16 Nr6)
  as [Fr22 [Fr24 [Nr22 [Nr24 [T22 _]]]]].
destruct (fts_w pr14 pr22 pr25 pr26 pr27 pr28 pr29 Epr25 Epr26 Epr27 Epr28 Epr29 Fr14 Fr22 Nr14 Nr22)
  as [Fr27 [Fr29 [Nr27 [Nr29 [T27 _]]]]].
destruct (fts_w pr19 pr27 pr30 pr31 pr32 pr33 pr34 Epr30 Epr31 Epr32 Epr33 Epr34 Fr19 Fr27 Nr19 Nr27)
  as [Fr32 [Fr34 [Nr32 [Nr34 [T32 _]]]]].
destruct (addn_block pr35 pr24 pr29 Epr35 Fr24 Fr29 Nr24 Nr29) as [Fr35 [Nr35 [T35 _]]].
destruct (fts_w pr34 pr35 pr36 pr37 pr38 pr39 pr40 Epr36 Epr37 Epr38 Epr39 Epr40 Fr34 Fr35 Nr34 Nr35)
  as [Fr38 [Fr40 [Nr38 [Nr40 [T38 C38]]]]].
unfold IeeeUpward4SumLane.cand.
split; [exact Fr17|]. split; [exact Fr32|]. split; [exact Fr38|]. split; [exact Fr40|].
split; [exact Nr32|]. split; [exact Nr38|]. split; [exact Nr40|]. split; [lra|].
split; [lra|exact C38].
Qed.

(* A candidate above S is above every smaller number. *)
Lemma cand_lower : forall (h0 S S' : R) (c0 c1 c2 c3 : float),
  S' <= S -> cand h0 S c0 c1 c2 c3 -> cand h0 S' c0 c1 c2 c3.
Proof.
intros h0 S S' c0 c1 c2 c3 L [F0 [F1 [F2 [F3 [N1 [N2 [N3 [M [T C]]]]]]]]].
repeat (split; [assumption|]). split; [lra|exact C].
Qed.

(** * One lane *)

Lemma mul4_lane_full : (4 <= prec)%Z ->
  forall (p0 p1 p2 p3 q0 q1 q2 q3 : float) (gt6 : bool)
         (pp1 : float) (pp2 : float) (pp3 : float) (pp4 : float) (pp5 : float) (pp6 : float)
         (pp7 : float) (pp8 : float) (pp9 : float) (pp10 : float) (pp11 : float) (pp12 : float)
         (pc1 : float) (pc2 : float) (pc3 : float) (pc4 : float) (pc5 : float) (pc6 : float)
         (pc7 : float) (pc8 : float) (pc9 : float) (pc10 : float) (pl1 : float) (pl2 : float)
         (pl3 : float) (pl4 : float) (pl5 : float) (pl6 : float) (pl7 : float) (pl8 : float)
         (pl9 : float) (pl10 : float) (pl11 : float) (pl12 : float) (pl13 : float) (pl14 : float)
         (pl15 : float) (pl16 : float) (pl17 : float) (pl18 : float) (pl19 : float) (pl20 : float)
         (pl21 : float) (pl22 : float) (pl23 : float) (pl24 : float) (pl25 : float) (pl26 : float)
         (pl27 : float) (pl28 : float) (pl29 : float) (pl30 : float) (pl31 : float) (pl32 : float)
         (pl33 : float) (pl34 : float) (pl35 : float) (pl36 : float) (pl37 : float) (pl38 : float)
         (pl39 : float) (pl40 : float) (pl41 : float) (pl42 : float) (pl43 : float) (pl44 : float)
         (pl45 : float) (pl46 : float) (pl47 : float) (pl48 : float) (pl49 : float) (pl50 : float)
         (pl51 : float) (pr1 : float) (pr2 : float) (pr3 : float) (pr4 : float) (pr5 : float)
         (pr6 : float) (pr7 : float) (pr8 : float) (pr9 : bool) (pr10 : float) (pr11 : float)
         (pr12 : float) (pr13 : float) (pr14 : float) (pr15 : float) (pr16 : float) (pr17 : float)
         (pr18 : float) (pr19 : float) (pr20 : float) (pr21 : float) (pr22 : float) (pr23 : float)
         (pr24 : float) (pr25 : float) (pr26 : float) (pr27 : float) (pr28 : float) (pr29 : float)
         (pr30 : float) (pr31 : float) (pr32 : float) (pr33 : float) (pr34 : float) (pr35 : float)
         (pr36 : float) (pr37 : float) (pr38 : float) (pr39 : float) (pr40 : float) (g1 : float)
         (g2 : bool) (gt1 : float) (gt2 : bool) (gt3 : float) (gt4 : bool) (gt5 : bool)
         (gp1 : float) (gp2 : float) (gp3 : float) (gp4 : float) (gp5 : float) (gp6 : float)
         (gp7 : float) (gp8 : float) (gp9 : float) (gp10 : float) (gp11 : float) (gp12 : float)
         (gp13 : float) (gp14 : float) (gp15 : float) (gp16 : float) (gp17 : float) (gp18 : float)
         (gp19 : float) (gp20 : float) (gp21 : float) (gp22 : float) (gp23 : float) (gp24 : float)
         (gp25 : float) (gp26 : float) (gp27 : float) (gp28 : float) (gp29 : float) (gp30 : float)
         (gp31 : float) (gp32 : float) (gp33 : bool) (gp34 : float) (gp35 : bool) (gp36 : bool)
         (gp37 : float) (gp38 : float) (gp39 : float) (gp40 : float) (gp41 : float) (gp42 : float)
         (gp43 : float) (gp44 : float) (gp45 : float) (gp46 : float) (gp47 : float) (gp48 : float)
         (gp49 : float) (gp50 : float) (gp51 : float) (gp52 : float) (gp53 : float) (gp54 : float)
         (gp55 : float) (gp56 : float) (gp57 : float) (gp58 : float) (gp59 : float) (gp60 : float)
         (gp61 : float) (gp62 : float) (gp63 : float) (gp64 : float) (gp65 : float) (gp66 : float)
         (gp67 : float) (gp68 : float) (gp69 : bool) (gp70 : float) (gp71 : bool) (gp72 : bool)
         (gp73 : float) (gp74 : float) (gp75 : float) (gp76 : float) (gp77 : float) (gp78 : float)
         (gp79 : float) (gp80 : float) (gs1 : float) (gs2 : float) (gs3 : float) (gs4 : float)
         (gs5 : float) (gs6 : float) (gs7 : float) (gs8 : float) (gs9 : float) (gs10 : float)
         (gs11 : float) (gs12 : float) (gs13 : float) (gs14 : float) (gs15 : float) (gs16 : float)
         (cl1 : float) (cl2 : bool) (cl3 : bool) (cl4 : float) (cl5 : float) (cl6 : float)
         (Epp1 : pp1 = mul_ru p0 q0)
         (Epp2 : pp2 = fms_ru p0 q0 pp1)
         (Epp3 : pp3 = mul_ru p0 q1)
         (Epp4 : pp4 = fms_ru p0 q1 pp3)
         (Epp5 : pp5 = mul_ru p1 q0)
         (Epp6 : pp6 = fms_ru p1 q0 pp5)
         (Epp7 : pp7 = mul_ru p0 q2)
         (Epp8 : pp8 = fms_ru p0 q2 pp7)
         (Epp9 : pp9 = mul_ru p1 q1)
         (Epp10 : pp10 = fms_ru p1 q1 pp9)
         (Epp11 : pp11 = mul_ru p2 q0)
         (Epp12 : pp12 = fms_ru p2 q0 pp11)
         (Epc1 : pc1 = mul_ru p3 q3)
         (Epc2 : pc2 = fma_ru p3 q2 pc1)
         (Epc3 : pc3 = fma_ru p2 q3 pc2)
         (Epc4 : pc4 = fma_ru p3 q1 pc3)
         (Epc5 : pc5 = fma_ru p2 q2 pc4)
         (Epc6 : pc6 = fma_ru p1 q3 pc5)
         (Epc7 : pc7 = fma_ru p3 q0 pc6)
         (Epc8 : pc8 = fma_ru p2 q1 pc7)
         (Epc9 : pc9 = fma_ru p1 q2 pc8)
         (Epc10 : pc10 = fma_ru p0 q3 pc9)
         (Epl1 : pl1 = min_nl pp3 pp5)
         (Epl2 : pl2 = max_nl pp3 pp5)
         (Epl3 : pl3 = add_ru pl1 pl2)
         (Epl4 : pl4 = sub_ru pl1 pl3)
         (Epl5 : pl5 = add_ru pl4 pl2)
         (Epl6 : pl6 = min_nl pl3 pp2)
         (Epl7 : pl7 = max_nl pl3 pp2)
         (Epl8 : pl8 = add_ru pl6 pl7)
         (Epl9 : pl9 = sub_ru pl6 pl8)
         (Epl10 : pl10 = add_ru pl9 pl7)
         (Epl11 : pl11 = min_nl pp7 pp11)
         (Epl12 : pl12 = max_nl pp7 pp11)
         (Epl13 : pl13 = add_ru pl11 pl12)
         (Epl14 : pl14 = sub_ru pl11 pl13)
         (Epl15 : pl15 = add_ru pl14 pl12)
         (Epl16 : pl16 = add_ru pl13 pp9)
         (Epl17 : pl17 = sub_ru pl13 pl16)
         (Epl18 : pl18 = add_ru pl17 pp9)
         (Epl19 : pl19 = sub_ru pp9 pl16)
         (Epl20 : pl20 = add_ru pl19 pl13)
         (Epl21 : pl21 = min_nl pl18 pl20)
         (Epl22 : pl22 = min_nl pp4 pp6)
         (Epl23 : pl23 = max_nl pp4 pp6)
         (Epl24 : pl24 = add_ru pl22 pl23)
         (Epl25 : pl25 = sub_ru pl22 pl24)
         (Epl26 : pl26 = add_ru pl25 pl23)
         (Epl27 : pl27 = min_nl pl24 pl5)
         (Epl28 : pl28 = max_nl pl24 pl5)
         (Epl29 : pl29 = add_ru pl27 pl28)
         (Epl30 : pl30 = sub_ru pl27 pl29)
         (Epl31 : pl31 = add_ru pl30 pl28)
         (Epl32 : pl32 = min_nl pl29 pl10)
         (Epl33 : pl33 = max_nl pl29 pl10)
         (Epl34 : pl34 = add_ru pl32 pl33)
         (Epl35 : pl35 = sub_ru pl32 pl34)
         (Epl36 : pl36 = add_ru pl35 pl33)
         (Epl37 : pl37 = add_ru pl16 pl34)
         (Epl38 : pl38 = sub_ru pl16 pl37)
         (Epl39 : pl39 = add_ru pl38 pl34)
         (Epl40 : pl40 = sub_ru pl34 pl37)
         (Epl41 : pl41 = add_ru pl40 pl16)
         (Epl42 : pl42 = min_nl pl39 pl41)
         (Epl43 : pl43 = add_ru pc10 pp8)
         (Epl44 : pl44 = add_ru pl43 pp10)
         (Epl45 : pl45 = add_ru pl44 pp12)
         (Epl46 : pl46 = add_ru pl45 pl15)
         (Epl47 : pl47 = add_ru pl46 pl21)
         (Epl48 : pl48 = add_ru pl47 pl26)
         (Epl49 : pl49 = add_ru pl48 pl31)
         (Epl50 : pl50 = add_ru pl49 pl36)
         (Epl51 : pl51 = add_ru pl50 pl42)
         (Epr1 : pr1 = add_ru pl37 pl51)
         (Epr2 : pr2 = sub_ru pl37 pr1)
         (Epr3 : pr3 = add_ru pr2 pl51)
         (Epr4 : pr4 = sub_ru pl51 pr1)
         (Epr5 : pr5 = add_ru pr4 pl37)
         (Epr6 : pr6 = min_nl pr3 pr5)
         (Epr7 : pr7 = fabs pr1)
         (Epr8 : pr8 = fabs pl8)
         (Epr9 : pr9 = fle pr7 pr8)
         (Epr10 : pr10 = (if pr9 then pl8 else pr1))
         (Epr11 : pr11 = (if pr9 then pr1 else pl8))
         (Epr12 : pr12 = add_ru pr10 pr11)
         (Epr13 : pr13 = sub_ru pr10 pr12)
         (Epr14 : pr14 = add_ru pr13 pr11)
         (Epr15 : pr15 = sub_ru pr13 pr14)
         (Epr16 : pr16 = add_ru pr15 pr11)
         (Epr17 : pr17 = add_ru pp1 pr12)
         (Epr18 : pr18 = sub_ru pp1 pr17)
         (Epr19 : pr19 = add_ru pr18 pr12)
         (Epr20 : pr20 = min_nl pr16 pr6)
         (Epr21 : pr21 = max_nl pr16 pr6)
         (Epr22 : pr22 = add_ru pr20 pr21)
         (Epr23 : pr23 = sub_ru pr20 pr22)
         (Epr24 : pr24 = add_ru pr23 pr21)
         (Epr25 : pr25 = min_nl pr14 pr22)
         (Epr26 : pr26 = max_nl pr14 pr22)
         (Epr27 : pr27 = add_ru pr25 pr26)
         (Epr28 : pr28 = sub_ru pr25 pr27)
         (Epr29 : pr29 = add_ru pr28 pr26)
         (Epr30 : pr30 = min_nl pr19 pr27)
         (Epr31 : pr31 = max_nl pr19 pr27)
         (Epr32 : pr32 = add_ru pr30 pr31)
         (Epr33 : pr33 = sub_ru pr30 pr32)
         (Epr34 : pr34 = add_ru pr33 pr31)
         (Epr35 : pr35 = add_ru pr24 pr29)
         (Epr36 : pr36 = min_nl pr34 pr35)
         (Epr37 : pr37 = max_nl pr34 pr35)
         (Epr38 : pr38 = add_ru pr36 pr37)
         (Epr39 : pr39 = sub_ru pr36 pr38)
         (Epr40 : pr40 = add_ru pr39 pr37)
         (Eg1 : g1 = fabs pp1)
         (Eg2 : g2 = flt g1 cmax)
         (Egt1 : gt1 = add_ru pr17 pr32)
         (Egt2 : gt2 = feq gt1 pr17)
         (Egt3 : gt3 = add_ru pr32 pr38)
         (Egt4 : gt4 = feq gt3 pr32)
         (Egt5 : gt5 = andb gt2 gt4)
         (Egp1 : gp1 = min_nl pr38 pr40)
         (Egp2 : gp2 = max_nl pr38 pr40)
         (Egp3 : gp3 = add_ru gp1 gp2)
         (Egp4 : gp4 = sub_ru gp1 gp3)
         (Egp5 : gp5 = add_ru gp4 gp2)
         (Egp6 : gp6 = min_nl pr32 gp3)
         (Egp7 : gp7 = max_nl pr32 gp3)
         (Egp8 : gp8 = add_ru gp6 gp7)
         (Egp9 : gp9 = sub_ru gp6 gp8)
         (Egp10 : gp10 = add_ru gp9 gp7)
         (Egp11 : gp11 = add_ru pr17 gp8)
         (Egp12 : gp12 = sub_ru pr17 gp11)
         (Egp13 : gp13 = add_ru gp12 gp8)
         (Egp14 : gp14 = sub_ru gp8 gp11)
         (Egp15 : gp15 = add_ru gp14 pr17)
         (Egp16 : gp16 = min_nl gp13 gp15)
         (Egp17 : gp17 = min_nl gp10 gp5)
         (Egp18 : gp18 = max_nl gp10 gp5)
         (Egp19 : gp19 = add_ru gp17 gp18)
         (Egp20 : gp20 = sub_ru gp17 gp19)
         (Egp21 : gp21 = add_ru gp20 gp18)
         (Egp22 : gp22 = min_nl gp16 gp19)
         (Egp23 : gp23 = max_nl gp16 gp19)
         (Egp24 : gp24 = add_ru gp22 gp23)
         (Egp25 : gp25 = sub_ru gp22 gp24)
         (Egp26 : gp26 = add_ru gp25 gp23)
         (Egp27 : gp27 = min_nl gp26 gp21)
         (Egp28 : gp28 = max_nl gp26 gp21)
         (Egp29 : gp29 = add_ru gp27 gp28)
         (Egp30 : gp30 = sub_ru gp27 gp29)
         (Egp31 : gp31 = add_ru gp30 gp28)
         (Egp32 : gp32 = add_ru gp11 gp24)
         (Egp33 : gp33 = feq gp32 gp11)
         (Egp34 : gp34 = add_ru gp24 gp29)
         (Egp35 : gp35 = feq gp34 gp24)
         (Egp36 : gp36 = andb gp33 gp35)
         (Egp37 : gp37 = min_nl gp29 gp31)
         (Egp38 : gp38 = max_nl gp29 gp31)
         (Egp39 : gp39 = add_ru gp37 gp38)
         (Egp40 : gp40 = sub_ru gp37 gp39)
         (Egp41 : gp41 = add_ru gp40 gp38)
         (Egp42 : gp42 = min_nl gp24 gp39)
         (Egp43 : gp43 = max_nl gp24 gp39)
         (Egp44 : gp44 = add_ru gp42 gp43)
         (Egp45 : gp45 = sub_ru gp42 gp44)
         (Egp46 : gp46 = add_ru gp45 gp43)
         (Egp47 : gp47 = add_ru gp11 gp44)
         (Egp48 : gp48 = sub_ru gp11 gp47)
         (Egp49 : gp49 = add_ru gp48 gp44)
         (Egp50 : gp50 = sub_ru gp44 gp47)
         (Egp51 : gp51 = add_ru gp50 gp11)
         (Egp52 : gp52 = min_nl gp49 gp51)
         (Egp53 : gp53 = min_nl gp46 gp41)
         (Egp54 : gp54 = max_nl gp46 gp41)
         (Egp55 : gp55 = add_ru gp53 gp54)
         (Egp56 : gp56 = sub_ru gp53 gp55)
         (Egp57 : gp57 = add_ru gp56 gp54)
         (Egp58 : gp58 = min_nl gp52 gp55)
         (Egp59 : gp59 = max_nl gp52 gp55)
         (Egp60 : gp60 = add_ru gp58 gp59)
         (Egp61 : gp61 = sub_ru gp58 gp60)
         (Egp62 : gp62 = add_ru gp61 gp59)
         (Egp63 : gp63 = min_nl gp62 gp57)
         (Egp64 : gp64 = max_nl gp62 gp57)
         (Egp65 : gp65 = add_ru gp63 gp64)
         (Egp66 : gp66 = sub_ru gp63 gp65)
         (Egp67 : gp67 = add_ru gp66 gp64)
         (Egp68 : gp68 = add_ru gp47 gp60)
         (Egp69 : gp69 = feq gp68 gp47)
         (Egp70 : gp70 = add_ru gp60 gp65)
         (Egp71 : gp71 = feq gp70 gp60)
         (Egp72 : gp72 = andb gp69 gp71)
         (Egp73 : gp73 = add_ru gp67 gp65)
         (Egp74 : gp74 = add_ru gp73 gp60)
         (Egp75 : gp75 = add_ru gp47 gp74)
         (Egp76 : gp76 = sub_ru gp47 gp75)
         (Egp77 : gp77 = add_ru gp76 gp74)
         (Egp78 : gp78 = sub_ru gp74 gp75)
         (Egp79 : gp79 = add_ru gp78 gp47)
         (Egp80 : gp80 = min_nl gp77 gp79)
         (Egs1 : gs1 = (if gp72 then gp47 else gp75))
         (Egs2 : gs2 = (if gp72 then gp60 else gp80))
         (Egs3 : gs3 = (if gp72 then gp65 else pzero))
         (Egs4 : gs4 = (if gp72 then gp67 else pzero))
         (Egs5 : gs5 = (if gp36 then gp11 else gs1))
         (Egs6 : gs6 = (if gp36 then gp24 else gs2))
         (Egs7 : gs7 = (if gp36 then gp29 else gs3))
         (Egs8 : gs8 = (if gp36 then gp31 else gs4))
         (Egs9 : gs9 = (if gt5 then pr17 else gs5))
         (Egs10 : gs10 = (if gt5 then pr32 else gs6))
         (Egs11 : gs11 = (if gt5 then pr38 else gs7))
         (Egs12 : gs12 = (if gt5 then pr40 else gs8))
         (Egs13 : gs13 = (if gt6 then pr17 else gs9))
         (Egs14 : gs14 = (if gt6 then pr32 else gs10))
         (Egs15 : gs15 = (if gt6 then pr38 else gs11))
         (Egs16 : gs16 = (if gt6 then pr40 else gs12))
         (Ecl1 : cl1 = fabs gs13)
         (Ecl2 : cl2 = flt cl1 cmax)
         (Ecl3 : cl3 = negb cl2)
         (Ecl4 : cl4 = (if cl3 then pzero else gs14))
         (Ecl5 : cl5 = (if cl3 then pzero else gs15))
         (Ecl6 : cl6 = (if cl3 then pzero else gs16))
         (H6 : gt6 = true -> gt5 = true)
         (Fp0 : finite p0) (Fp1 : finite p1) (Fp2 : finite p2) (Fp3 : finite p3)
         (Fq0 : finite q0) (Fq1 : finite q1) (Fq2 : finite q2) (Fq3 : finite q3)
         (Kd : plus_kind (val p0) (val p1) (val p2) (val p3) (val q0) (val q1) (val q2) (val q3) \/
               minus_kind (val p0) (val p1) (val p2) (val p3) (val q0) (val q1) (val q2) (val q3))
         (Hg2 : flt (fabs (mul_ru p0 q0)) cmax = true),
  finite gs13 /\ upward_bound_k [gs13; cl4; cl5; cl6] /\
  xle (XFin ((val p0 + val p1 + val p2 + val p3) * (val q0 + val q1 + val q2 + val q3)))
      (xval_k [gs13; cl4; cl5; cl6]) = true.
Proof.
intros H4. intros.
assert (Op := Om_pos).
assert (Tst : flt (fabs pp1) cmax = true) by (rewrite Epp1; exact Hg2).
set (X := (val p0 + val p1 + val p2 + val p3) * (val q0 + val q1 + val q2 + val q3)).
(* the products *)
assert (A : prod_out X pp1 pp2 pp3 pp4 pp5 pp6 pp7 pp8 pp9 pp10 pp11 pp12 pc10 /\
            exists g, format g /\ 0 <= g /\ g <= Om /\ val pp9 + val pc10 <= g /\ val pp1 + g <= Om).
{ destruct Kd as [Kd|Kd].
  - destruct (products_plus H4 p0 p1 p2 p3 q0 q1 q2 q3 pp1 pp2 pp3 pp4 pp5 pp6 pp7 pp8 pp9 pp10
      pp11 pp12 pc1 pc2 pc3 pc4 pc5 pc6 pc7 pc8 pc9 pc10 Epp1 Epp2 Epp3 Epp4 Epp5 Epp6 Epp7 Epp8
      Epp9 Epp10 Epp11 Epp12 Epc1 Epc2 Epc3 Epc4 Epc5 Epc6 Epc7 Epc8 Epc9 Epc10
      Fp0 Fp1 Fp2 Fp3 Fq0 Fq1 Fq2 Fq3 Kd Tst) as [O [B1 B2]].
    split; [exact O|]. exists U.
    assert (UO := IeeeUpward4MulSteps.U_le_Om prec emax ltac:(lia)).
    assert (Up := IeeeUpward4MulSteps.U_pos' prec emax).
    split.
    + apply generic_format_bpow. unfold FLT_exp.
      assert (He : (prec < emax)%Z) by exact prec_lt_emax_. lia.
    + split; [lra|]. split; [lra|]. split; [exact B1|exact B2].
  - destruct (products_minus p0 p1 p2 p3 q0 q1 q2 q3 pp1 pp2 pp3 pp4 pp5 pp6 pp7 pp8 pp9 pp10
      pp11 pp12 pc1 pc2 pc3 pc4 pc5 pc6 pc7 pc8 pc9 pc10 Epp1 Epp2 Epp3 Epp4 Epp5 Epp6 Epp7 Epp8
      Epp9 Epp10 Epp11 Epp12 Epc1 Epc2 Epc3 Epc4 Epc5 Epc6 Epc7 Epc8 Epc9 Epc10
      Fp0 Fp1 Fp2 Fp3 Fq0 Fq1 Fq2 Fq3 Kd) as [O [N1 [N9 N10]]].
    split; [exact O|]. exists 0.
    split; [apply generic_format_0|]. split; [lra|]. split; [lra|]. split; lra. }
destruct A as [[Fpp1 [Fpp2 [Fpp3 [Fpp4 [Fpp5 [Fpp6 [Fpp7 [Fpp8 [Fpp9 [Fpp10 [Fpp11 [Fpp12 [Fpc10
  [Npp2 [Npp3 [Npp4 [Npp5 [Npp6 [Npp7 [Npp8 [Npp10 [Npp11 [Npp12 Tpp]]]]]]]]]]]]]]]]]]]]]]]
  [g [Fg [Pg [Gg [Hg Hg1]]]]]].
(* the levels *)
destruct (levels4 pp2 pp3 pp4 pp5 pp6 pp7 pp8 pp9 pp10 pp11 pp12 pc10
  pl1 pl2 pl3 pl4 pl5 pl6 pl7 pl8 pl9 pl10 pl11 pl12 pl13 pl14 pl15 pl16 pl17 pl18 pl19 pl20 pl21
  pl22 pl23 pl24 pl25 pl26 pl27 pl28 pl29 pl30 pl31 pl32 pl33 pl34 pl35 pl36 pl37 pl38 pl39 pl40
  pl41 pl42 pl43 pl44 pl45 pl46 pl47 pl48 pl49 pl50 pl51
  Epl1 Epl2 Epl3 Epl4 Epl5 Epl6 Epl7 Epl8 Epl9 Epl10 Epl11 Epl12 Epl13 Epl14 Epl15 Epl16 Epl17
  Epl18 Epl19 Epl20 Epl21 Epl22 Epl23 Epl24 Epl25 Epl26 Epl27 Epl28 Epl29 Epl30 Epl31 Epl32 Epl33
  Epl34 Epl35 Epl36 Epl37 Epl38 Epl39 Epl40 Epl41 Epl42 Epl43 Epl44 Epl45 Epl46 Epl47 Epl48 Epl49
  Epl50 Epl51 Fpp2 Fpp3 Fpp4 Fpp5 Fpp6 Fpp7 Fpp8 Fpp9 Fpp10 Fpp11 Fpp12 Fpc10
  Npp2 Npp3 Npp4 Npp5 Npp6 Npp7 Npp8 Npp10 Npp11 Npp12)
  as [Fl8 [Fl37 [Fl51 [Nl8 [Tl [M37 M51]]]]]].
(* the renormalization: the first candidate *)
assert (R0 := renorm4 g pp1 pl8 pl37 pl51
  pr1 pr2 pr3 pr4 pr5 pr6 pr10 pr11 pr12 pr13 pr14 pr15 pr16 pr17 pr18 pr19 pr20 pr21 pr22 pr23
  pr24 pr25 pr26 pr27 pr28 pr29 pr30 pr31 pr32 pr33 pr34 pr35 pr36 pr37 pr38 pr39 pr40 pr9
  Epr1 Epr2 Epr3 Epr4 Epr5 Epr6 Epr10 Epr11 Epr12 Epr13 Epr14 Epr15 Epr16 Epr17 Epr18 Epr19 Epr20
  Epr21 Epr22 Epr23 Epr24 Epr25 Epr26 Epr27 Epr28 Epr29 Epr30 Epr31 Epr32 Epr33 Epr34 Epr35 Epr36
  Epr37 Epr38 Epr39 Epr40 Fpp1 Fl8 Fl37 Fl51 Nl8 Fg Pg Gg ltac:(lra) Hg1).
assert (R1 := cand_lower _ (val pp1 + val pl8 + val pl37 + val pl51) X _ _ _ _ ltac:(lra) R0).
(* the guard *)
assert (T1 := cand_test _ _ pr17 pr32 pr38 pr40 gt1 gt3 gt2 gt4 gt5 R1 Egt1 Egt2 Egt3 Egt4 Egt5).
assert (P1 := pass4 _ _ pr17 pr32 pr38 pr40
  gp1 gp2 gp3 gp4 gp5 gp6 gp7 gp8 gp9 gp10 gp11 gp12 gp13 gp14 gp15 gp16 gp17 gp18 gp19 gp20 gp21
  gp22 gp23 gp24 gp25 gp26 gp27 gp28 gp29 gp30 gp31
  Egp1 Egp2 Egp3 Egp4 Egp5 Egp6 Egp7 Egp8 Egp9 Egp10 Egp11 Egp12 Egp13 Egp14 Egp15 Egp16 Egp17
  Egp18 Egp19 Egp20 Egp21 Egp22 Egp23 Egp24 Egp25 Egp26 Egp27 Egp28 Egp29 Egp30 Egp31 R1).
assert (T2 := cand_test _ _ gp11 gp24 gp29 gp31 gp32 gp34 gp33 gp35 gp36 P1
                Egp32 Egp33 Egp34 Egp35 Egp36).
assert (P2 := pass4 _ _ gp11 gp24 gp29 gp31
  gp37 gp38 gp39 gp40 gp41 gp42 gp43 gp44 gp45 gp46 gp47 gp48 gp49 gp50 gp51 gp52 gp53 gp54 gp55
  gp56 gp57 gp58 gp59 gp60 gp61 gp62 gp63 gp64 gp65 gp66 gp67
  Egp37 Egp38 Egp39 Egp40 Egp41 Egp42 Egp43 Egp44 Egp45 Egp46 Egp47 Egp48 Egp49 Egp50 Egp51 Egp52
  Egp53 Egp54 Egp55 Egp56 Egp57 Egp58 Egp59 Egp60 Egp61 Egp62 Egp63 Egp64 Egp65 Egp66 Egp67 P1).
assert (T3 := cand_test _ _ gp47 gp60 gp65 gp67 gp68 gp70 gp69 gp71 gp72 P2
                Egp68 Egp69 Egp70 Egp71 Egp72).
destruct (fallback4 _ _ gp47 gp60 gp65 gp67 gp73 gp74 gp75 gp76 gp77 gp78 gp79 gp80
  Egp73 Egp74 Egp75 Egp76 Egp77 Egp78 Egp79 Egp80 P2) as [P3 C3].
assert (Q1 := cand_trans _ _ _ _ _ _ _ _ _ _ R1 P1).
assert (Q2 := cand_trans _ _ _ _ _ _ _ _ _ _ Q1 P2).
assert (Q3 := cand_trans _ _ _ _ _ _ _ _ _ _ Q2 P3).
assert (G : cand (val pr17) X gs9 gs10 gs11 gs12 /\
            (- Om < val gs9 -> RUf (val gs9 + val gs10) = val gs9 /\
                               RUf (val gs10 + val gs11) = val gs10 /\ - Om < val gs11)).
{ rewrite Egs9, Egs10, Egs11, Egs12, Egs5, Egs6, Egs7, Egs8, Egs1, Egs2, Egs3, Egs4.
  clear - T1 T2 T3 R1 Q1 Q2 Q3 C3 Op.
  destruct gt5; [|destruct gp36; [|destruct gp72]]; cbv iota.
  - split; [exact R1|]. intros H. exact (T1 eq_refl H).
  - split; [exact Q1|]. intros H. exact (T2 eq_refl H).
  - split; [exact Q2|]. intros H. exact (T3 eq_refl H).
  - split; [exact Q3|]. intros H. destruct (C3 H) as [A B]. split; [exact A|]. split; [exact B|].
    change (val pzero) with 0. lra. }
(* the select on both lanes' tests, and the clamp *)
assert (Z13 := sel6 gs9 pr17 gs5 gs13 gt5 gt6 H6 Egs9 Egs13).
assert (Z14 := sel6 gs10 pr32 gs6 gs14 gt5 gt6 H6 Egs10 Egs14).
assert (Z15 := sel6 gs11 pr38 gs7 gs15 gt5 gt6 H6 Egs11 Egs15).
assert (Z16 := sel6 gs12 pr40 gs8 gs16 gt5 gt6 H6 Egs12 Egs16).
destruct G as [[F9 [F10 [F11 [F12 [N10 [N11 [N12 [_ [Tg Cg]]]]]]]]] Ng].
assert (K : cl3 = negb (Rlt_bool (Rabs (val gs9)) Om)).
{ rewrite Ecl3. f_equal. rewrite Ecl2, Ecl1, Z13. destruct (flt (fabs gs9) cmax) eqn:K.
  - apply (IeeeUpwardOps2.lt_abs_cmax prec emax nan_abs) in K. destruct K as [_ K].
    rewrite (Rlt_bool_true _ _ K). reflexivity.
  - destruct (Rlt_bool_spec (Rabs (val gs9)) Om) as [Q|Q]; [|reflexivity].
    rewrite (proj2 (IeeeUpwardOps2.lt_abs_cmax prec emax nan_abs gs9) (conj F9 Q)) in K.
    discriminate K. }
assert (E : [gs13; cl4; cl5; cl6] = gs9 :: map (fun a => if cl3 then pzero else a) [gs10; gs11; gs12]).
{ rewrite Z13, Ecl4, Ecl5, Ecl6, Z14, Z15, Z16. reflexivity. }
rewrite E. split; [rewrite Z13; exact F9|].
apply specials_k.
- exact F9.
- repeat (constructor; [assumption|]). constructor.
- repeat (constructor; [assumption|]). constructor.
- unfold val_k. cbn [fold_right]. lra.
- intros H. destruct (Ng H) as [P [P' Q]].
  split; [exact P|]. split; [exact P'|]. split; [exact (Cg Q)|exact I].
- exact K.
Qed.

End MulLane.
