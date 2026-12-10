(* One lane of the product of a four-limb state of the round-up interval and a number,
   upward_mul_num_4, in the IEEE model, on finite operands: from the leading product to the clamp
   (gen/kernels/upward_mul_num_4.kernel; docs/developer/design/upward-k.md, "The products: the
   sums' direct argument").

   A lane multiplies P = (p0, p1, p2, p3), the limbs of a bound of x, by t >= 0 (|t| in the
   listing): the network of the four-limb product with Q = (t, 0, 0, 0), the operations on a zero
   left out. The limbs after the head of a bound are at most 0, so every product but the leading one
   is at most 0, and so is every error: the only value above 0 is the leading product, which passes
   the test lt(abs(p), const max) and so is finite. The argument is the monotone route of the four-
   limb product (IeeeUpward4MulLane.v) with nothing to bound but the leading product: the levels and
   the renormalization move the total up and keep their values at most 0 (renorm4 with g = 0), the
   candidate the guard keeps is above P t, and the clamp gives an upper expansion. No precision
   bound is used: the lane holds at every precision.
   - products_num: the products and their errors;
   - levels_num: the two levels and the rest;
   - num4_lane_full: the lane, with the renormalization (IeeeUpward4MulLane.renorm4), the guard
     (IeeeUpward4SumLane.cand_test, pass4, fallback4) and the clamp
     (IeeeUpward4SumSteps.specials_k): a bound above P t. *)
From Stdlib Require Import Reals ZArith List Bool Lia Lra Psatz.
From Flocq Require Import Core Binary.
From Kairn Require Import IeeeVocabulary IeeeExt IeeeDirected IeeeInterval1.
From Kairn Require Import IeeeUpwardVocabulary IeeeUpwardVocabulary2 IeeeUpwardVocabularyK.
From Kairn Require Import IeeeUpwardMax IeeeUpwardOps.
From Kairn Require IeeeOperations IeeeUpwardOperations IeeeUpwardOps2.
From Kairn Require IeeeUpward4SumSteps IeeeUpward4SumLane IeeeUpward4MulSteps IeeeUpward4MulLane.
Import ListNotations.
Open Scope R_scope.

Section MulNumLane.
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

Local Notation cand := (IeeeUpward4SumLane.cand prec emax).
Local Notation ts_block := (IeeeUpward4SumSteps.ts_block prec emax nan_plus nan_minus nan_abs min_nl max_nl min_ok max_ok).
Local Notation fts_w := (IeeeUpward4SumSteps.fts_w prec emax nan_plus nan_minus nan_abs min_nl max_nl min_ok max_ok).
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
Local Notation uadd_np := (IeeeUpward4MulLane.uadd_np prec emax nan_plus nan_minus nan_mult nan_fma nan_opp nan_abs min_nl max_nl min_ok max_ok).
Local Notation renorm4 := (IeeeUpward4MulLane.renorm4 prec emax nan_plus nan_minus nan_mult nan_fma nan_opp nan_abs min_nl max_nl min_ok max_ok).
Local Notation cand_lower := (IeeeUpward4MulLane.cand_lower prec emax nan_plus nan_minus nan_mult nan_fma nan_opp nan_abs min_nl max_nl min_ok max_ok).

(** * The products *)

(* The products of P by t >= 0, P's later limbs at most 0: finite, every value but the leading
   product at most 0, and their total at least P t. *)
Lemma products_num :
  forall (p0 p1 p2 p3 t pp1 pp2 pp3 pp4 pp5 pp6 pc1 : float),
  pp1 = mul_ru p0 t -> pp2 = fms_ru p0 t pp1 -> pp3 = mul_ru p1 t -> pp4 = fms_ru p1 t pp3 ->
  pp5 = mul_ru p2 t -> pp6 = fms_ru p2 t pp5 -> pc1 = mul_ru p3 t ->
  finite p0 -> finite p1 -> finite p2 -> finite p3 -> finite t ->
  0 <= val t -> val p1 <= 0 -> val p2 <= 0 -> val p3 <= 0 ->
  flt (fabs pp1) cmax = true ->
  finite pp1 /\ finite pp2 /\ finite pp3 /\ finite pp4 /\ finite pp5 /\ finite pp6 /\ finite pc1 /\
  val pp2 <= 0 /\ val pp3 <= 0 /\ val pp4 <= 0 /\ val pp5 <= 0 /\ val pp6 <= 0 /\ val pc1 <= 0 /\
  (val p0 + val p1 + val p2 + val p3) * val t <=
    val pp1 + val pp2 + val pp3 + val pp4 + val pp5 + val pp6 + val pc1.
Proof.
intros p0 p1 p2 p3 t pp1 pp2 pp3 pp4 pp5 pp6 pc1 Epp1 Epp2 Epp3 Epp4 Epp5 Epp6 Epc1
  Fp0 Fp1 Fp2 Fp3 Ft Pt N1 N2 N3 Tst.
assert (Op := Om_pos).
assert (S1 : val p1 * val t <= 0) by nra.
assert (S2 : val p2 * val t <= 0) by nra.
assert (S3 : val p3 * val t <= 0) by nra.
destruct (utest pp1 p0 t Epp1 Tst Fp0 Ft) as [_ [_ Hpt]].
destruct (uprod pp1 pp2 p0 t Epp1 Epp2 Fp0 Ft Hpt) as [Fpp1 [Fpp2 [Npp2 [L1 _]]]].
destruct (uprod_nonpos pp3 pp4 p1 t Epp3 Epp4 Fp1 Ft S1) as [Fpp3 [Fpp4 [Npp3 [Npp4 L3]]]].
destruct (uprod_nonpos pp5 pp6 p2 t Epp5 Epp6 Fp2 Ft S2) as [Fpp5 [Fpp6 [Npp5 [Npp6 L5]]]].
destruct (umul pc1 p3 t Epc1 Fp3 Ft ltac:(lra)) as [Fc1 [C1 G1]].
assert (Nc1 : val pc1 <= 0) by (apply G1; [apply generic_format_0 | lra | lra]).
assert (E : (val p0 + val p1 + val p2 + val p3) * val t =
            val p0 * val t + val p1 * val t + val p2 * val t + val p3 * val t) by ring.
repeat (split; [assumption|]). lra.
Qed.

(** * The levels *)

Lemma levels_num :
  forall (pp2 pp3 pp4 pp5 pp6 pc1 : float)
         (pl1 pl2 pl3 pl4 pl5 pl6 pl7 pl8 pl9 pl10 pl11 pl12 pl13 pl14 pl15 pl16 pl17 pl18 pl19 : float),
  pl1 = min_nl pp3 pp2 -> pl2 = max_nl pp3 pp2 -> pl3 = add_ru pl1 pl2 -> pl4 = sub_ru pl1 pl3 ->
  pl5 = add_ru pl4 pl2 ->
  pl6 = min_nl pp4 pl5 -> pl7 = max_nl pp4 pl5 -> pl8 = add_ru pl6 pl7 -> pl9 = sub_ru pl6 pl8 ->
  pl10 = add_ru pl9 pl7 ->
  pl11 = add_ru pp5 pl8 -> pl12 = sub_ru pp5 pl11 -> pl13 = add_ru pl12 pl8 ->
  pl14 = sub_ru pl8 pl11 -> pl15 = add_ru pl14 pp5 -> pl16 = min_nl pl13 pl15 ->
  pl17 = add_ru pc1 pp6 -> pl18 = add_ru pl17 pl10 -> pl19 = add_ru pl18 pl16 ->
  finite pp2 -> finite pp3 -> finite pp4 -> finite pp5 -> finite pp6 -> finite pc1 ->
  val pp2 <= 0 -> val pp3 <= 0 -> val pp4 <= 0 -> val pp5 <= 0 -> val pp6 <= 0 -> val pc1 <= 0 ->
  finite pl3 /\ finite pl11 /\ finite pl19 /\ val pl3 <= 0 /\ val pl11 <= 0 /\ val pl19 <= 0 /\
  val pp2 + val pp3 + val pp4 + val pp5 + val pp6 + val pc1 <= val pl3 + val pl11 + val pl19.
Proof.
intros pp2 pp3 pp4 pp5 pp6 pc1 pl1 pl2 pl3 pl4 pl5 pl6 pl7 pl8 pl9 pl10 pl11 pl12 pl13 pl14 pl15
  pl16 pl17 pl18 pl19 Epl1 Epl2 Epl3 Epl4 Epl5 Epl6 Epl7 Epl8 Epl9 Epl10 Epl11 Epl12 Epl13 Epl14
  Epl15 Epl16 Epl17 Epl18 Epl19 Fpp2 Fpp3 Fpp4 Fpp5 Fpp6 Fpc1 Npp2 Npp3 Npp4 Npp5 Npp6 Npc1.
assert (Op := Om_pos).
destruct (fts_w pp3 pp2 pl1 pl2 pl3 pl4 pl5 Epl1 Epl2 Epl3 Epl4 Epl5 Fpp3 Fpp2 Npp3 Npp2)
  as [Fl3 [Fl5 [Nl3 [Nl5 [T3 _]]]]].
destruct (fts_w pp4 pl5 pl6 pl7 pl8 pl9 pl10 Epl6 Epl7 Epl8 Epl9 Epl10 Fpp4 Fl5 Npp4 Nl5)
  as [Fl8 [Fl10 [Nl8 [Nl10 [T8 _]]]]].
destruct (ts_block pp5 pl8 pl11 pl12 pl13 pl14 pl15 pl16 Epl11 Epl12 Epl13 Epl14 Epl15 Epl16
            Fpp5 Fl8 ltac:(lra))
  as [[Fl11 [_ [_ [_ [_ Fl16]]]]] [L11 [G11 [Nl16 [T11 _]]]]].
assert (M11 : val pl11 <= 0) by (apply G11; [apply generic_format_0 | lra | lra]).
destruct (uadd_np pl17 pc1 pp6 Epl17 Fpc1 Fpp6 Npp6) as [Fl17 [L17 M17]].
destruct (uadd_np pl18 pl17 pl10 Epl18 Fl17 Fl10 Nl10) as [Fl18 [L18 M18]].
destruct (uadd_np pl19 pl18 pl16 Epl19 Fl18 Fl16 Nl16) as [Fl19 [L19 M19]].
split; [exact Fl3|]. split; [exact Fl11|]. split; [exact Fl19|].
split; [exact Nl3|]. split; [exact M11|]. split; lra.
Qed.

(** * One lane *)

Lemma num4_lane_full :
  forall (p0 p1 p2 p3 t : float) (gt6 : bool)
         (pp1 : float) (pp2 : float) (pp3 : float) (pp4 : float) (pp5 : float) (pp6 : float)
         (pc1 : float) (pl1 : float) (pl2 : float) (pl3 : float) (pl4 : float) (pl5 : float)
         (pl6 : float) (pl7 : float) (pl8 : float) (pl9 : float) (pl10 : float) (pl11 : float)
         (pl12 : float) (pl13 : float) (pl14 : float) (pl15 : float) (pl16 : float) (pl17 : float)
         (pl18 : float) (pl19 : float) (pr1 : float) (pr2 : float) (pr3 : float) (pr4 : float)
         (pr5 : float) (pr6 : float) (pr7 : float) (pr8 : float) (pr9 : bool) (pr10 : float)
         (pr11 : float) (pr12 : float) (pr13 : float) (pr14 : float) (pr15 : float) (pr16 : float)
         (pr17 : float) (pr18 : float) (pr19 : float) (pr20 : float) (pr21 : float) (pr22 : float)
         (pr23 : float) (pr24 : float) (pr25 : float) (pr26 : float) (pr27 : float) (pr28 : float)
         (pr29 : float) (pr30 : float) (pr31 : float) (pr32 : float) (pr33 : float) (pr34 : float)
         (pr35 : float) (pr36 : float) (pr37 : float) (pr38 : float) (pr39 : float) (pr40 : float)
         (g1 : float) (g2 : bool) (gt1 : float) (gt2 : bool) (gt3 : float) (gt4 : bool)
         (gt5 : bool) (gp1 : float) (gp2 : float) (gp3 : float) (gp4 : float) (gp5 : float)
         (gp6 : float) (gp7 : float) (gp8 : float) (gp9 : float) (gp10 : float) (gp11 : float)
         (gp12 : float) (gp13 : float) (gp14 : float) (gp15 : float) (gp16 : float) (gp17 : float)
         (gp18 : float) (gp19 : float) (gp20 : float) (gp21 : float) (gp22 : float) (gp23 : float)
         (gp24 : float) (gp25 : float) (gp26 : float) (gp27 : float) (gp28 : float) (gp29 : float)
         (gp30 : float) (gp31 : float) (gp32 : float) (gp33 : bool) (gp34 : float) (gp35 : bool)
         (gp36 : bool) (gp37 : float) (gp38 : float) (gp39 : float) (gp40 : float) (gp41 : float)
         (gp42 : float) (gp43 : float) (gp44 : float) (gp45 : float) (gp46 : float) (gp47 : float)
         (gp48 : float) (gp49 : float) (gp50 : float) (gp51 : float) (gp52 : float) (gp53 : float)
         (gp54 : float) (gp55 : float) (gp56 : float) (gp57 : float) (gp58 : float) (gp59 : float)
         (gp60 : float) (gp61 : float) (gp62 : float) (gp63 : float) (gp64 : float) (gp65 : float)
         (gp66 : float) (gp67 : float) (gp68 : float) (gp69 : bool) (gp70 : float) (gp71 : bool)
         (gp72 : bool) (gp73 : float) (gp74 : float) (gp75 : float) (gp76 : float) (gp77 : float)
         (gp78 : float) (gp79 : float) (gp80 : float) (gs1 : float) (gs2 : float) (gs3 : float)
         (gs4 : float) (gs5 : float) (gs6 : float) (gs7 : float) (gs8 : float) (gs9 : float)
         (gs10 : float) (gs11 : float) (gs12 : float) (gs13 : float) (gs14 : float) (gs15 : float)
         (gs16 : float) (cl1 : float) (cl2 : bool) (cl3 : bool) (cl4 : float) (cl5 : float)
         (cl6 : float)
         (Epp1 : pp1 = mul_ru p0 t)
         (Epp2 : pp2 = fms_ru p0 t pp1)
         (Epp3 : pp3 = mul_ru p1 t)
         (Epp4 : pp4 = fms_ru p1 t pp3)
         (Epp5 : pp5 = mul_ru p2 t)
         (Epp6 : pp6 = fms_ru p2 t pp5)
         (Epc1 : pc1 = mul_ru p3 t)
         (Epl1 : pl1 = min_nl pp3 pp2)
         (Epl2 : pl2 = max_nl pp3 pp2)
         (Epl3 : pl3 = add_ru pl1 pl2)
         (Epl4 : pl4 = sub_ru pl1 pl3)
         (Epl5 : pl5 = add_ru pl4 pl2)
         (Epl6 : pl6 = min_nl pp4 pl5)
         (Epl7 : pl7 = max_nl pp4 pl5)
         (Epl8 : pl8 = add_ru pl6 pl7)
         (Epl9 : pl9 = sub_ru pl6 pl8)
         (Epl10 : pl10 = add_ru pl9 pl7)
         (Epl11 : pl11 = add_ru pp5 pl8)
         (Epl12 : pl12 = sub_ru pp5 pl11)
         (Epl13 : pl13 = add_ru pl12 pl8)
         (Epl14 : pl14 = sub_ru pl8 pl11)
         (Epl15 : pl15 = add_ru pl14 pp5)
         (Epl16 : pl16 = min_nl pl13 pl15)
         (Epl17 : pl17 = add_ru pc1 pp6)
         (Epl18 : pl18 = add_ru pl17 pl10)
         (Epl19 : pl19 = add_ru pl18 pl16)
         (Epr1 : pr1 = add_ru pl11 pl19)
         (Epr2 : pr2 = sub_ru pl11 pr1)
         (Epr3 : pr3 = add_ru pr2 pl19)
         (Epr4 : pr4 = sub_ru pl19 pr1)
         (Epr5 : pr5 = add_ru pr4 pl11)
         (Epr6 : pr6 = min_nl pr3 pr5)
         (Epr7 : pr7 = fabs pr1)
         (Epr8 : pr8 = fabs pl3)
         (Epr9 : pr9 = fle pr7 pr8)
         (Epr10 : pr10 = (if pr9 then pl3 else pr1))
         (Epr11 : pr11 = (if pr9 then pr1 else pl3))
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
         (Fp0 : finite p0) (Fp1 : finite p1) (Fp2 : finite p2) (Fp3 : finite p3) (Ft : finite t)
         (Pt : 0 <= val t) (N1 : val p1 <= 0) (N2 : val p2 <= 0) (N3 : val p3 <= 0)
         (Hg2 : flt (fabs (mul_ru p0 t)) cmax = true),
  finite gs13 /\ upward_bound_k [gs13; cl4; cl5; cl6] /\
  xle (XFin ((val p0 + val p1 + val p2 + val p3) * val t)) (xval_k [gs13; cl4; cl5; cl6]) = true.
Proof.
intros.
assert (Op := Om_pos).
assert (Tst : flt (fabs pp1) cmax = true) by (rewrite Epp1; exact Hg2).
set (X := (val p0 + val p1 + val p2 + val p3) * val t).
(* the products *)
destruct (products_num p0 p1 p2 p3 t pp1 pp2 pp3 pp4 pp5 pp6 pc1 Epp1 Epp2 Epp3 Epp4 Epp5 Epp6 Epc1
            Fp0 Fp1 Fp2 Fp3 Ft Pt N1 N2 N3 Tst)
  as [Fpp1 [Fpp2 [Fpp3 [Fpp4 [Fpp5 [Fpp6 [Fpc1 [Npp2 [Npp3 [Npp4 [Npp5 [Npp6 [Npc1 Tpp]]]]]]]]]]]]].
(* the levels *)
destruct (levels_num pp2 pp3 pp4 pp5 pp6 pc1
  pl1 pl2 pl3 pl4 pl5 pl6 pl7 pl8 pl9 pl10 pl11 pl12 pl13 pl14 pl15 pl16 pl17 pl18 pl19
  Epl1 Epl2 Epl3 Epl4 Epl5 Epl6 Epl7 Epl8 Epl9 Epl10 Epl11 Epl12 Epl13 Epl14 Epl15 Epl16 Epl17
  Epl18 Epl19 Fpp2 Fpp3 Fpp4 Fpp5 Fpp6 Fpc1 Npp2 Npp3 Npp4 Npp5 Npp6 Npc1)
  as [Fl3 [Fl11 [Fl19 [Nl3 [Nl11 [Nl19 Tl]]]]]].
(* the renormalization: the first candidate, every value after the head at most 0 *)
assert (Ka := val_Om pp1).
assert (R0 := renorm4 0 pp1 pl3 pl11 pl19
  pr1 pr2 pr3 pr4 pr5 pr6 pr10 pr11 pr12 pr13 pr14 pr15 pr16 pr17 pr18 pr19 pr20 pr21 pr22 pr23
  pr24 pr25 pr26 pr27 pr28 pr29 pr30 pr31 pr32 pr33 pr34 pr35 pr36 pr37 pr38 pr39 pr40 pr9
  Epr1 Epr2 Epr3 Epr4 Epr5 Epr6 Epr10 Epr11 Epr12 Epr13 Epr14 Epr15 Epr16 Epr17 Epr18 Epr19 Epr20
  Epr21 Epr22 Epr23 Epr24 Epr25 Epr26 Epr27 Epr28 Epr29 Epr30 Epr31 Epr32 Epr33 Epr34 Epr35 Epr36
  Epr37 Epr38 Epr39 Epr40 Fpp1 Fl3 Fl11 Fl19 Nl3 (generic_format_0 radix2 fexp) (Rle_refl 0)
  ltac:(lra) ltac:(lra) ltac:(lra)).
assert (R1 := cand_lower _ (val pp1 + val pl3 + val pl11 + val pl19) X _ _ _ _
                ltac:(unfold X; lra) R0).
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
End MulNumLane.
