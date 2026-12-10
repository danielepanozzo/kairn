(* The link between one lane of the generated four-limb product (proofs/gen/Upward4Model.v,
   upward_mul_4; gen/kernels/upward_mul_4.kernel, the candidate f, lane u) and the guarded generic
   product of the real model (UpwardKReal.gmul at k = 4 with two passes)
   (docs/developer/design/upward-k.md, "Linking each size to the generic definitions").

   mul4_lane: the lane written in the real model statement by statement (each value a name, each
   statement an equation: mul_ru is mul_up, fms_ru fms_up, fma_ru fma_up, add_ru add_up, sub_ru
   sub_up, min_nl and max_nl Rmin and Rmax, abs Rabs, the tests Rle_bool and Req_bool, the selects
   if) computes the guarded generic product: its four limbs after the guard's selects are
   gmul 2 P Q. The proof follows the network block by block with the one-step equations of
   UpwardKRealUnfold.v: the leading product, the levels 1 and 2 (the products first, the errors
   apart, then the two), the chain of the levels 3 and below, the last term, the product's
   renormalization (the first pass with two_sum3_any and fast_two_sum at the top, then
   two_sum_nonpos), then the guard (the test, two passes, the fallback), as the sum's lane
   (IeeeUpward4Glue.add4_lane). Nothing in it computes on the real numbers: every step is a rewrite
   with a named equation. Every lane of the four-limb products (the candidates f, k and h, lanes u
   and n, and those of upward_sqr_4) has these statements on other names.

   The stage-1 theorems of the products do not go through this link (they follow the IEEE
   operations upward, IeeeUpward4MulLane.v); it is the link that stage 2 rests on, kept as an audited
   theorem (chosen by the steps). *)
From Stdlib Require Import Reals ZArith Lia Lra List Bool.
From Flocq Require Import Core.
From Kairn Require Import Format.
From Kairn Require Upward2RealSum.
From Kairn Require Import UpwardKReal UpwardKRealUnfold.
Import ListNotations.
Open Scope R_scope.

Section Lane.
Variable emin prec : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.

Notation add_up := (Upward2RealSum.add_up emin prec).
Notation sub_up := (Upward2RealSum.sub_up emin prec).
Notation mul_up := (UpwardKReal.mul_up emin prec).
Notation fma_up := (UpwardKReal.fma_up emin prec).
Notation fms_up := (UpwardKReal.fms_up emin prec).
Notation two_sum := (Upward2RealSum.two_sum emin prec).
Notation two_sum_nonpos := (Upward2RealSum.two_sum_nonpos emin prec).
Notation renorm := (UpwardKReal.renorm emin prec).
Notation test := (UpwardKReal.test emin prec).
Notation fallback_two := (UpwardKReal.fallback_two emin prec).
Notation gmul := (UpwardKReal.gmul emin prec).
Notation mterm := (UpwardKReal.mterm emin prec).
Notation level := (UpwardKReal.level emin prec).
Notation levels := (UpwardKReal.levels emin prec).
Notation chain := (UpwardKReal.chain emin prec).
Notation lerrs := (UpwardKReal.lerrs emin prec).
Notation rusum_left := (UpwardKReal.rusum_left emin prec).
Notation vsum_m := (UpwardKReal.vsum_m emin prec).
Notation renorm_mul := (UpwardKReal.renorm_mul emin prec).
Notation mul_k := (UpwardKReal.mul_k emin prec).

Local Ltac ts := eapply u_two_sum; eassumption.
Local Ltac tsn := eapply u_two_sum_nonpos; eassumption.
Local Ltac vsum1 := eapply u_vsum_cons2; [apply u_vsum_one|tsn].

(* One lane of upward_mul_4 in the real model: the guarded generic product. *)
Lemma mul4_lane :
  forall (p0 p1 p2 p3 q0 q1 q2 q3 : R)
         (pp1 pp2 pp3 pp4 pp5 pp6 pp7 pp8 pp9 pp10 pp11 pp12 : R)
         (pc1 pc2 pc3 pc4 pc5 pc6 pc7 pc8 pc9 pc10 pl1 pl2 : R)
         (pl3 pl4 pl5 pl6 pl7 pl8 pl9 pl10 pl11 pl12 pl13 pl14 : R)
         (pl15 pl16 pl17 pl18 pl19 pl20 pl21 pl22 pl23 pl24 pl25 pl26 : R)
         (pl27 pl28 pl29 pl30 pl31 pl32 pl33 pl34 pl35 pl36 pl37 pl38 : R)
         (pl39 pl40 pl41 pl42 pl43 pl44 pl45 pl46 pl47 pl48 pl49 pl50 : R)
         (pl51 pr1 pr2 pr3 pr4 pr5 pr6 pr7 pr8 pr10 pr11 pr12 : R)
         (pr13 pr14 pr15 pr16 pr17 pr18 pr19 pr20 pr21 pr22 pr23 pr24 : R)
         (pr25 pr26 pr27 pr28 pr29 pr30 pr31 pr32 pr33 pr34 pr35 pr36 : R)
         (pr37 pr38 pr39 pr40 gt1 gt3 gp1 gp2 gp3 gp4 gp5 gp6 : R)
         (gp7 gp8 gp9 gp10 gp11 gp12 gp13 gp14 gp15 gp16 gp17 gp18 : R)
         (gp19 gp20 gp21 gp22 gp23 gp24 gp25 gp26 gp27 gp28 gp29 gp30 : R)
         (gp31 gp32 gp34 gp37 gp38 gp39 gp40 gp41 gp42 gp43 gp44 gp45 : R)
         (gp46 gp47 gp48 gp49 gp50 gp51 gp52 gp53 gp54 gp55 gp56 gp57 : R)
         (gp58 gp59 gp60 gp61 gp62 gp63 gp64 gp65 gp66 gp67 gp68 gp70 : R)
         (gp73 gp74 gp75 gp76 gp77 gp78 gp79 gp80 gs1 gs2 gs3 gs4 : R)
         (gs5 gs6 gs7 gs8 gs9 gs10 gs11 gs12 : R)
         (pr9 gt2 gt4 gt5 gp33 gp35 gp36 gp69 gp71 gp72 : bool)
         (Epp1 : pp1 = mul_up p0 q0)
         (Epp2 : pp2 = fms_up p0 q0 pp1)
         (Epp3 : pp3 = mul_up p0 q1)
         (Epp4 : pp4 = fms_up p0 q1 pp3)
         (Epp5 : pp5 = mul_up p1 q0)
         (Epp6 : pp6 = fms_up p1 q0 pp5)
         (Epp7 : pp7 = mul_up p0 q2)
         (Epp8 : pp8 = fms_up p0 q2 pp7)
         (Epp9 : pp9 = mul_up p1 q1)
         (Epp10 : pp10 = fms_up p1 q1 pp9)
         (Epp11 : pp11 = mul_up p2 q0)
         (Epp12 : pp12 = fms_up p2 q0 pp11)
         (Epc1 : pc1 = mul_up p3 q3)
         (Epc2 : pc2 = fma_up p3 q2 pc1)
         (Epc3 : pc3 = fma_up p2 q3 pc2)
         (Epc4 : pc4 = fma_up p3 q1 pc3)
         (Epc5 : pc5 = fma_up p2 q2 pc4)
         (Epc6 : pc6 = fma_up p1 q3 pc5)
         (Epc7 : pc7 = fma_up p3 q0 pc6)
         (Epc8 : pc8 = fma_up p2 q1 pc7)
         (Epc9 : pc9 = fma_up p1 q2 pc8)
         (Epc10 : pc10 = fma_up p0 q3 pc9)
         (Epl1 : pl1 = Rmin pp3 pp5)
         (Epl2 : pl2 = Rmax pp3 pp5)
         (Epl3 : pl3 = add_up pl1 pl2)
         (Epl4 : pl4 = sub_up pl1 pl3)
         (Epl5 : pl5 = add_up pl4 pl2)
         (Epl6 : pl6 = Rmin pl3 pp2)
         (Epl7 : pl7 = Rmax pl3 pp2)
         (Epl8 : pl8 = add_up pl6 pl7)
         (Epl9 : pl9 = sub_up pl6 pl8)
         (Epl10 : pl10 = add_up pl9 pl7)
         (Epl11 : pl11 = Rmin pp7 pp11)
         (Epl12 : pl12 = Rmax pp7 pp11)
         (Epl13 : pl13 = add_up pl11 pl12)
         (Epl14 : pl14 = sub_up pl11 pl13)
         (Epl15 : pl15 = add_up pl14 pl12)
         (Epl16 : pl16 = add_up pl13 pp9)
         (Epl17 : pl17 = sub_up pl13 pl16)
         (Epl18 : pl18 = add_up pl17 pp9)
         (Epl19 : pl19 = sub_up pp9 pl16)
         (Epl20 : pl20 = add_up pl19 pl13)
         (Epl21 : pl21 = Rmin pl18 pl20)
         (Epl22 : pl22 = Rmin pp4 pp6)
         (Epl23 : pl23 = Rmax pp4 pp6)
         (Epl24 : pl24 = add_up pl22 pl23)
         (Epl25 : pl25 = sub_up pl22 pl24)
         (Epl26 : pl26 = add_up pl25 pl23)
         (Epl27 : pl27 = Rmin pl24 pl5)
         (Epl28 : pl28 = Rmax pl24 pl5)
         (Epl29 : pl29 = add_up pl27 pl28)
         (Epl30 : pl30 = sub_up pl27 pl29)
         (Epl31 : pl31 = add_up pl30 pl28)
         (Epl32 : pl32 = Rmin pl29 pl10)
         (Epl33 : pl33 = Rmax pl29 pl10)
         (Epl34 : pl34 = add_up pl32 pl33)
         (Epl35 : pl35 = sub_up pl32 pl34)
         (Epl36 : pl36 = add_up pl35 pl33)
         (Epl37 : pl37 = add_up pl16 pl34)
         (Epl38 : pl38 = sub_up pl16 pl37)
         (Epl39 : pl39 = add_up pl38 pl34)
         (Epl40 : pl40 = sub_up pl34 pl37)
         (Epl41 : pl41 = add_up pl40 pl16)
         (Epl42 : pl42 = Rmin pl39 pl41)
         (Epl43 : pl43 = add_up pc10 pp8)
         (Epl44 : pl44 = add_up pl43 pp10)
         (Epl45 : pl45 = add_up pl44 pp12)
         (Epl46 : pl46 = add_up pl45 pl15)
         (Epl47 : pl47 = add_up pl46 pl21)
         (Epl48 : pl48 = add_up pl47 pl26)
         (Epl49 : pl49 = add_up pl48 pl31)
         (Epl50 : pl50 = add_up pl49 pl36)
         (Epl51 : pl51 = add_up pl50 pl42)
         (Epr1 : pr1 = add_up pl37 pl51)
         (Epr2 : pr2 = sub_up pl37 pr1)
         (Epr3 : pr3 = add_up pr2 pl51)
         (Epr4 : pr4 = sub_up pl51 pr1)
         (Epr5 : pr5 = add_up pr4 pl37)
         (Epr6 : pr6 = Rmin pr3 pr5)
         (Epr7 : pr7 = Rabs pr1)
         (Epr8 : pr8 = Rabs pl8)
         (Epr9 : pr9 = Rle_bool pr7 pr8)
         (Epr10 : pr10 = if pr9 then pl8 else pr1)
         (Epr11 : pr11 = if pr9 then pr1 else pl8)
         (Epr12 : pr12 = add_up pr10 pr11)
         (Epr13 : pr13 = sub_up pr10 pr12)
         (Epr14 : pr14 = add_up pr13 pr11)
         (Epr15 : pr15 = sub_up pr13 pr14)
         (Epr16 : pr16 = add_up pr15 pr11)
         (Epr17 : pr17 = add_up pp1 pr12)
         (Epr18 : pr18 = sub_up pp1 pr17)
         (Epr19 : pr19 = add_up pr18 pr12)
         (Epr20 : pr20 = Rmin pr16 pr6)
         (Epr21 : pr21 = Rmax pr16 pr6)
         (Epr22 : pr22 = add_up pr20 pr21)
         (Epr23 : pr23 = sub_up pr20 pr22)
         (Epr24 : pr24 = add_up pr23 pr21)
         (Epr25 : pr25 = Rmin pr14 pr22)
         (Epr26 : pr26 = Rmax pr14 pr22)
         (Epr27 : pr27 = add_up pr25 pr26)
         (Epr28 : pr28 = sub_up pr25 pr27)
         (Epr29 : pr29 = add_up pr28 pr26)
         (Epr30 : pr30 = Rmin pr19 pr27)
         (Epr31 : pr31 = Rmax pr19 pr27)
         (Epr32 : pr32 = add_up pr30 pr31)
         (Epr33 : pr33 = sub_up pr30 pr32)
         (Epr34 : pr34 = add_up pr33 pr31)
         (Epr35 : pr35 = add_up pr24 pr29)
         (Epr36 : pr36 = Rmin pr34 pr35)
         (Epr37 : pr37 = Rmax pr34 pr35)
         (Epr38 : pr38 = add_up pr36 pr37)
         (Epr39 : pr39 = sub_up pr36 pr38)
         (Epr40 : pr40 = add_up pr39 pr37)
         (Egt1 : gt1 = add_up pr17 pr32)
         (Egt2 : gt2 = Req_bool gt1 pr17)
         (Egt3 : gt3 = add_up pr32 pr38)
         (Egt4 : gt4 = Req_bool gt3 pr32)
         (Egt5 : gt5 = andb gt2 gt4)
         (Egp1 : gp1 = Rmin pr38 pr40)
         (Egp2 : gp2 = Rmax pr38 pr40)
         (Egp3 : gp3 = add_up gp1 gp2)
         (Egp4 : gp4 = sub_up gp1 gp3)
         (Egp5 : gp5 = add_up gp4 gp2)
         (Egp6 : gp6 = Rmin pr32 gp3)
         (Egp7 : gp7 = Rmax pr32 gp3)
         (Egp8 : gp8 = add_up gp6 gp7)
         (Egp9 : gp9 = sub_up gp6 gp8)
         (Egp10 : gp10 = add_up gp9 gp7)
         (Egp11 : gp11 = add_up pr17 gp8)
         (Egp12 : gp12 = sub_up pr17 gp11)
         (Egp13 : gp13 = add_up gp12 gp8)
         (Egp14 : gp14 = sub_up gp8 gp11)
         (Egp15 : gp15 = add_up gp14 pr17)
         (Egp16 : gp16 = Rmin gp13 gp15)
         (Egp17 : gp17 = Rmin gp10 gp5)
         (Egp18 : gp18 = Rmax gp10 gp5)
         (Egp19 : gp19 = add_up gp17 gp18)
         (Egp20 : gp20 = sub_up gp17 gp19)
         (Egp21 : gp21 = add_up gp20 gp18)
         (Egp22 : gp22 = Rmin gp16 gp19)
         (Egp23 : gp23 = Rmax gp16 gp19)
         (Egp24 : gp24 = add_up gp22 gp23)
         (Egp25 : gp25 = sub_up gp22 gp24)
         (Egp26 : gp26 = add_up gp25 gp23)
         (Egp27 : gp27 = Rmin gp26 gp21)
         (Egp28 : gp28 = Rmax gp26 gp21)
         (Egp29 : gp29 = add_up gp27 gp28)
         (Egp30 : gp30 = sub_up gp27 gp29)
         (Egp31 : gp31 = add_up gp30 gp28)
         (Egp32 : gp32 = add_up gp11 gp24)
         (Egp33 : gp33 = Req_bool gp32 gp11)
         (Egp34 : gp34 = add_up gp24 gp29)
         (Egp35 : gp35 = Req_bool gp34 gp24)
         (Egp36 : gp36 = andb gp33 gp35)
         (Egp37 : gp37 = Rmin gp29 gp31)
         (Egp38 : gp38 = Rmax gp29 gp31)
         (Egp39 : gp39 = add_up gp37 gp38)
         (Egp40 : gp40 = sub_up gp37 gp39)
         (Egp41 : gp41 = add_up gp40 gp38)
         (Egp42 : gp42 = Rmin gp24 gp39)
         (Egp43 : gp43 = Rmax gp24 gp39)
         (Egp44 : gp44 = add_up gp42 gp43)
         (Egp45 : gp45 = sub_up gp42 gp44)
         (Egp46 : gp46 = add_up gp45 gp43)
         (Egp47 : gp47 = add_up gp11 gp44)
         (Egp48 : gp48 = sub_up gp11 gp47)
         (Egp49 : gp49 = add_up gp48 gp44)
         (Egp50 : gp50 = sub_up gp44 gp47)
         (Egp51 : gp51 = add_up gp50 gp11)
         (Egp52 : gp52 = Rmin gp49 gp51)
         (Egp53 : gp53 = Rmin gp46 gp41)
         (Egp54 : gp54 = Rmax gp46 gp41)
         (Egp55 : gp55 = add_up gp53 gp54)
         (Egp56 : gp56 = sub_up gp53 gp55)
         (Egp57 : gp57 = add_up gp56 gp54)
         (Egp58 : gp58 = Rmin gp52 gp55)
         (Egp59 : gp59 = Rmax gp52 gp55)
         (Egp60 : gp60 = add_up gp58 gp59)
         (Egp61 : gp61 = sub_up gp58 gp60)
         (Egp62 : gp62 = add_up gp61 gp59)
         (Egp63 : gp63 = Rmin gp62 gp57)
         (Egp64 : gp64 = Rmax gp62 gp57)
         (Egp65 : gp65 = add_up gp63 gp64)
         (Egp66 : gp66 = sub_up gp63 gp65)
         (Egp67 : gp67 = add_up gp66 gp64)
         (Egp68 : gp68 = add_up gp47 gp60)
         (Egp69 : gp69 = Req_bool gp68 gp47)
         (Egp70 : gp70 = add_up gp60 gp65)
         (Egp71 : gp71 = Req_bool gp70 gp60)
         (Egp72 : gp72 = andb gp69 gp71)
         (Egp73 : gp73 = add_up gp67 gp65)
         (Egp74 : gp74 = add_up gp73 gp60)
         (Egp75 : gp75 = add_up gp47 gp74)
         (Egp76 : gp76 = sub_up gp47 gp75)
         (Egp77 : gp77 = add_up gp76 gp74)
         (Egp78 : gp78 = sub_up gp74 gp75)
         (Egp79 : gp79 = add_up gp78 gp47)
         (Egp80 : gp80 = Rmin gp77 gp79)
         (Egs1 : gs1 = if gp72 then gp47 else gp75)
         (Egs2 : gs2 = if gp72 then gp60 else gp80)
         (Egs3 : gs3 = if gp72 then gp65 else 0)
         (Egs4 : gs4 = if gp72 then gp67 else 0)
         (Egs5 : gs5 = if gp36 then gp11 else gs1)
         (Egs6 : gs6 = if gp36 then gp24 else gs2)
         (Egs7 : gs7 = if gp36 then gp29 else gs3)
         (Egs8 : gs8 = if gp36 then gp31 else gs4)
         (Egs9 : gs9 = if gt5 then pr17 else gs5)
         (Egs10 : gs10 = if gt5 then pr32 else gs6)
         (Egs11 : gs11 = if gt5 then pr38 else gs7)
         (Egs12 : gs12 = if gt5 then pr40 else gs8),
  [gs9; gs10; gs11; gs12] = gmul 2 [p0; p1; p2; p3] [q0; q1; q2; q3].
Proof.
intros.
set (P := [p0; p1; p2; p3]). set (Q := [q0; q1; q2; q3]).
(* level 1: the products by a head, then with the error of the leading product *)
assert (L1 : level P Q 4 1 [] = (pl8, [pl5; pl10])).
{ apply (u_level _ _ P Q 4 1 [] true pl3 pl5 [] pl3 [] [pp2] pp2 [] pl8 [pl10]); [reflexivity| | | | | |].
  - assert (M1 : mterm P Q 0 1 = pp3) by (rewrite Epp3; reflexivity).
    assert (M2 : mterm P Q 1 0 = pp5) by (rewrite Epp5; reflexivity).
    rewrite M1, M2. tsn.
  - reflexivity.
  - reflexivity.
  - rewrite Epp2, Epp1. reflexivity.
  - reflexivity.
  - apply u_level_comb_nil. tsn. }
(* level 2: the products by a head, the product of two tails by two_sum, the errors of level 1
   and its carries apart, then the two by two_sum *)
assert (L2 : level P Q 4 2 [pl5; pl10] = (pl37, [pl15; pl21; pl26; pl31; pl36; pl42])).
{ apply (u_level _ _ P Q 4 2 [pl5; pl10] false pl13 pl15 [pp9] pl16 [pl21] [pp4; pp6; pl5; pl10]
                 pl34 [pl26; pl31; pl36] pl37 [pl42]); [reflexivity| | | | | |].
  - assert (M1 : mterm P Q 0 2 = pp7) by (rewrite Epp7; reflexivity).
    assert (M2 : mterm P Q 2 0 = pp11) by (rewrite Epp11; reflexivity).
    rewrite M1, M2. tsn.
  - rewrite Epp9. reflexivity.
  - rewrite u_ts_by_false. eapply u_ts_from_cons; [ts|apply u_ts_from_nil].
  - rewrite Epp4, Epp6, Epp3, Epp5. reflexivity.
  - cbn [hd tl]. do 3 (eapply u_tsn_from_cons; [tsn|]). apply u_tsn_from_nil.
  - apply u_level_comb_2. ts. }
assert (LV : levels P Q 4 1 2 [] = ([pl8; pl37], [pl15; pl21; pl26; pl31; pl36; pl42])).
{ eapply u_levels_S; [exact L1|]. eapply u_levels_S; [exact L2|]. apply u_levels_O. }
(* the chain of the levels 3 and below *)
assert (CH : chain P Q 4 = pc10).
{ rewrite Epc10, Epc9, Epc8, Epc7, Epc6, Epc5, Epc4, Epc3, Epc2, Epc1. reflexivity. }
(* the last term: the chain, the errors of level 2 and the carries, summed rounding up *)
assert (TL : pl51 = rusum_left (chain P Q 4 :: lerrs P Q 3 ++ [pl15; pl21; pl26; pl31; pl36; pl42])).
{ assert (LE : lerrs P Q 3 = [pp8; pp10; pp12]) by (rewrite Epp8, Epp10, Epp12, Epp7, Epp9, Epp11; reflexivity).
  rewrite CH, LE. cbn [app]. rewrite u_rusum_left_cons.
  do 9 (erewrite u_rusum_from_cons by eassumption). reflexivity. }
assert (MK : mul_k P Q = renorm_mul (pp1 :: [pl8; pl37] ++ [pl51]) 4).
{ apply (u_mul_k _ _ P Q 2 pp1 [pl8; pl37] [pl15; pl21; pl26; pl31; pl36; pl42] pl51);
    [reflexivity| rewrite Epp1; reflexivity | exact LV | exact TL]. }
(* the renormalization: two_sum, then two_sum3_any with level 1, fast_two_sum at the top; then a
   pass of two_sum_nonpos and the last pair *)
assert (T3 : two_sum3_any emin prec pl8 pr1 = (pr12, pr14, pr16)).
{ rewrite (u_two_sum3_any _ _ pl8 pr1 pr9 pr10 pr11); [| rewrite Epr9, Epr7, Epr8; reflexivity | exact Epr10 | exact Epr11].
  apply (u_two_sum3 _ _ pr10 pr11 pr12 pr13 pr14 pr16 Epr12 Epr13).
  eapply u_fast_two_sum; eassumption. }
assert (VS : vsum_m 1 [pl8; pl37; pl51] = (pr12, [pr14; pr16; pr6])).
{ apply (u_vsum_m_two_sum3 _ _ 0 pl8 pl37 [pl51] pr1 [pr6] pr12 pr14 pr16); [|exact T3].
  apply (u_vsum_m_two_sum _ _ pl37 pl51 [] pl51 [] pr1 pr6); [apply u_vsum_m_one|ts]. }
assert (RM : renorm_mul [pp1; pl8; pl37; pl51] 4 = [pr17; pr32; pr38; pr40]).
{ rewrite (u_renorm_mul_pass _ _ pp1 pl8 [pl37; pl51] 1 pr12 [pr14; pr16; pr6] pr17 pr19 VS);
    [|eapply u_fast_two_sum; eassumption].
  erewrite u_renorm_pass; [|eapply u_vsum_cons2; [vsum1|tsn]|tsn].
  erewrite u_renorm_two; [|eapply u_rusum_bottom_cons2; [apply u_rusum_bottom_one|eassumption]|tsn].
  reflexivity. }
(* the guard: the test, two passes, the fallback (as the sum's lane) *)
assert (T0 : test [pr17; pr32; pr38; pr40] = gt5).
{ rewrite Egt5, (u_test_cons3 _ _ pr17 pr32 pr38 [pr40] gt2 gt4); [reflexivity| |].
  - rewrite Egt2, Egt1. reflexivity.
  - rewrite Egt4, Egt3. cbn [UpwardKReal.test]. rewrite andb_true_r. reflexivity. }
assert (P1 : renorm two_sum [pr17; pr32; pr38; pr40] 4 = [gp11; gp24; gp29; gp31]).
{ erewrite u_renorm_pass; [|eapply u_vsum_cons2; [vsum1|tsn]|ts].
  erewrite u_renorm_pass; [|vsum1|tsn].
  erewrite u_renorm_two; [|apply u_rusum_bottom_one|tsn].
  reflexivity. }
assert (T1 : test [gp11; gp24; gp29; gp31] = gp36).
{ rewrite Egp36, (u_test_cons3 _ _ gp11 gp24 gp29 [gp31] gp33 gp35); [reflexivity| |].
  - rewrite Egp33, Egp32. reflexivity.
  - rewrite Egp35, Egp34. cbn [UpwardKReal.test]. rewrite andb_true_r. reflexivity. }
assert (P2 : renorm two_sum [gp11; gp24; gp29; gp31] 4 = [gp47; gp60; gp65; gp67]).
{ erewrite u_renorm_pass; [|eapply u_vsum_cons2; [vsum1|tsn]|ts].
  erewrite u_renorm_pass; [|vsum1|tsn].
  erewrite u_renorm_two; [|apply u_rusum_bottom_one|tsn].
  reflexivity. }
assert (T2 : test [gp47; gp60; gp65; gp67] = gp72).
{ rewrite Egp72, (u_test_cons3 _ _ gp47 gp60 gp65 [gp67] gp69 gp71); [reflexivity| |].
  - rewrite Egp69, Egp68. reflexivity.
  - rewrite Egp71, Egp70. cbn [UpwardKReal.test]. rewrite andb_true_r. reflexivity. }
assert (FB : fallback_two [gp47; gp60; gp65; gp67] = [gp75; gp80; 0; 0]).
{ erewrite u_fallback_two;
    [|eapply u_rusum_bottom_cons2;
        [eapply u_rusum_bottom_cons2; [apply u_rusum_bottom_one|eassumption]|eassumption]
     |ts].
  reflexivity. }
rewrite u_gmul. fold P Q. rewrite MK. cbn [app]. rewrite RM.
rewrite u_safe_n_S, T0. change (length [pr17; pr32; pr38; pr40]) with 4%nat. rewrite P1.
rewrite u_safe_n_S, T1. change (length [gp11; gp24; gp29; gp31]) with 4%nat. rewrite P2.
rewrite u_safe_n_O, T2, FB.
rewrite Egs9, Egs10, Egs11, Egs12, Egs5, Egs6, Egs7, Egs8, Egs1, Egs2, Egs3, Egs4.
destruct gt5, gp36, gp72; reflexivity.
Qed.

End Lane.
