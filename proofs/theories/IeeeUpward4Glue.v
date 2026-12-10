(* The glue between the generated four-limb sum (proofs/gen/Upward4Model.v, upward_add_4) and the
   generic sum of the real model (UpwardKReal.gadd at k = 4, m = 3)
   (docs/developer/design/upward-k.md, "Linking each size to the generic definitions").

   - add4_lane: one lane of the listing (gen/kernels/upward_add_4.kernel, lane u; lane n is the
     same statements on the negated lower bounds), written in the real model statement by
     statement (each value a name, each statement an equation: add_ru is add_up, sub_ru sub_up,
     min_nl and max_nl Rmin and Rmax, abs Rabs, the tests Rle_bool and Req_bool, the selects
     if), computes the guarded generic sum: its four limbs after the guard's selects are
     gadd 3 x y. The proof follows the network block by block with the one-step equations of
     UpwardKRealUnfold.v: the heads (two_sum and the cascade), the pairs of the later limbs, the
     three levels gathered and the fourth summed, the head with level 1, the renormalization
     (two passes and the last pair), then the guard: the test, two more passes, the fallback.
     Nothing in it computes on the real numbers: every step is a rewrite with a named equation.
     The cross-lane statements (gt6 and the selects on it) and the specials come after, in the
     IEEE part.
   - add_num4_lane: the same for upward_add_num_4, the sum with a number t: its lane computes
     gadd 3 x (t, 0, 0, 0). The listing leaves out the operations on a zero, which the generic
     sum keeps; on limbs of the format they change nothing (tsn_0, and RU(0 + a) = a).
   - sub4_lane, width4_lane, radius4_lane: the kernels that run the listing of the sum
     (the difference on the lanes of y exchanged, the width and the radius on (x, (xn, xu))):
     a lane of the difference is gadd 3 of its operands, the width the head of gadd 3 of xu and
     xn, the radius that head times up(1/2), rounded up.
   - g_add, g_sub, g_min, g_max, g_abs, g_le, g_lt, g_eq, g_sel, g_sel0: one statement of a
     walked listing (UletWalk.v), v = op a b, on finite operands, read in the real model: v is
     finite and its value is the real model's operation on the operands' values (the operations
     that round: when the rounded value is below 2^emax in magnitude, IeeeBridgeUp.bu_add_ru_in
     and bu_sub_ru_in); a test is the comparison of the values. g_bridge applies the right one to
     an equation by the names of the facts (F<a> : finite a for each operand a, in the context), and
     g_bridge_all to every equation of the context, in order.

   The IEEE statements of the sums do not rest on this file: they are proved on all values in
   the IEEE model directly (IeeeUpward4SumSteps.v, IeeeUpward4SumLane.v, IeeeUpward4Sum.v). The
   lanes here, with the steps g_*, are the link of the listings to the generic definitions on
   runs in range, for what is proved on those definitions (stage 2 of the design page). *)
From Stdlib Require Import Reals ZArith Lia Lra List Bool.
From Flocq Require Import Core Binary.
From Kairn Require Import Format IeeeVocabulary IeeeExt IeeeUpwardVocabulary IeeeUpwardMax.
From Kairn Require Import IeeeUpwardOps IeeeUpwardOps2 IeeeBridgeUp.
From Kairn Require IeeeOperations IeeeUpwardOperations Upward2RealSum.
From Kairn Require Import UpwardKReal UpwardKRealUnfold.
Import ListNotations.
Open Scope R_scope.

Section Lane.
Variable emin prec : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.

Notation add_up := (Upward2RealSum.add_up emin prec).
Notation sub_up := (Upward2RealSum.sub_up emin prec).
Notation two_sum := (Upward2RealSum.two_sum emin prec).
Notation two_sum_nonpos := (Upward2RealSum.two_sum_nonpos emin prec).
Notation heads := (heads emin prec).
Notation gather := (gather emin prec).
Notation renorm := (renorm emin prec).
Notation add_k := (add_k emin prec).
Notation test := (test emin prec).
Notation fallback_two := (fallback_two emin prec).
Notation gadd := (gadd emin prec).

(* A two-sum of the listing, from the equations of its statements. *)
Local Ltac ts := eapply u_two_sum; eassumption.
Local Ltac tsn := eapply u_two_sum_nonpos; eassumption.
Local Ltac vsum1 := eapply u_vsum_cons2; [apply u_vsum_one|tsn].

(* One lane of upward_add_4 in the real model: the guarded generic sum. *)
Lemma add4_lane :
  forall (x0 x1 x2 x3 y0 y1 y2 y3 : R)
         (hd1 hd2 hd3 hd4 hd5 hd6 hd7 hd8 hd10 hd11 hd12 hd13 : R)
         (hd14 hd15 hd16 lm1 lm2 lm3 lm4 lm5 lm6 lm7 lm8 lm9 : R)
         (lm10 lm11 lm12 lm13 lm14 lm15 lv1 lv2 lv3 lv4 lv5 lv6 : R)
         (lv7 lv8 lv9 lv10 lv11 lv12 lv13 lv14 lv15 lv16 lv17 lv18 : R)
         (lv19 lv20 lv21 lv22 lv23 lv24 lv25 lv26 lv27 lv28 lv29 lv30 : R)
         (lv31 lv32 lv33 lv34 lv35 lv36 lv37 lv38 lv39 lv40 lv41 lv42 : R)
         (lv43 lv44 lv45 lv46 lv47 lv48 lv49 lv50 hs1 hs2 hs3 hs4 : R)
         (hs5 hs6 rn1 rn2 rn3 rn4 rn5 rn6 rn7 rn8 rn9 rn10 : R)
         (rn11 rn12 rn13 rn14 rn15 rn16 rn17 rn18 rn19 rn20 rn21 rn22 : R)
         (rn23 rn24 rn25 rn26 rn27 rn28 rn29 rn30 rn31 rn32 rn33 rn34 : R)
         (rn35 rn36 rn37 rn38 rn39 rn40 rn41 rn42 gt1 gt3 gp1 gp2 : R)
         (gp3 gp4 gp5 gp6 gp7 gp8 gp9 gp10 gp11 gp12 gp13 gp14 : R)
         (gp15 gp16 gp17 gp18 gp19 gp20 gp21 gp22 gp23 gp24 gp25 gp26 : R)
         (gp27 gp28 gp29 gp30 gp31 gp32 gp34 gp37 gp38 gp39 gp40 gp41 : R)
         (gp42 gp43 gp44 gp45 gp46 gp47 gp48 gp49 gp50 gp51 gp52 gp53 : R)
         (gp54 gp55 gp56 gp57 gp58 gp59 gp60 gp61 gp62 gp63 gp64 gp65 : R)
         (gp66 gp67 gp68 gp70 gp73 gp74 gp75 gp76 gp77 gp78 gp79 gp80 : R)
         (gs1 gs2 gs3 gs4 gs5 gs6 gs7 gs8 gs9 gs10 gs11 gs12 : R)
         (hd9 gt2 gt4 gt5 gp33 gp35 gp36 gp69 gp71 gp72 : bool)
         (Ehd1 : hd1 = add_up x0 y0)
         (Ehd2 : hd2 = sub_up x0 hd1)
         (Ehd3 : hd3 = add_up hd2 y0)
         (Ehd4 : hd4 = sub_up y0 hd1)
         (Ehd5 : hd5 = add_up hd4 x0)
         (Ehd6 : hd6 = Rmin hd3 hd5)
         (Ehd7 : hd7 = Rabs y0)
         (Ehd8 : hd8 = Rabs x0)
         (Ehd9 : hd9 = Rle_bool hd7 hd8)
         (Ehd10 : hd10 = if hd9 then x0 else y0)
         (Ehd11 : hd11 = if hd9 then y0 else x0)
         (Ehd12 : hd12 = sub_up hd10 hd1)
         (Ehd13 : hd13 = sub_up hd12 hd6)
         (Ehd14 : hd14 = add_up hd11 hd13)
         (Ehd15 : hd15 = sub_up hd13 hd14)
         (Ehd16 : hd16 = add_up hd11 hd15)
         (Elm1 : lm1 = Rmin x1 y1)
         (Elm2 : lm2 = Rmax x1 y1)
         (Elm3 : lm3 = add_up lm1 lm2)
         (Elm4 : lm4 = sub_up lm1 lm3)
         (Elm5 : lm5 = add_up lm4 lm2)
         (Elm6 : lm6 = Rmin x2 y2)
         (Elm7 : lm7 = Rmax x2 y2)
         (Elm8 : lm8 = add_up lm6 lm7)
         (Elm9 : lm9 = sub_up lm6 lm8)
         (Elm10 : lm10 = add_up lm9 lm7)
         (Elm11 : lm11 = Rmin x3 y3)
         (Elm12 : lm12 = Rmax x3 y3)
         (Elm13 : lm13 = add_up lm11 lm12)
         (Elm14 : lm14 = sub_up lm11 lm13)
         (Elm15 : lm15 = add_up lm14 lm12)
         (Elv1 : lv1 = Rmin hd6 lm3)
         (Elv2 : lv2 = Rmax hd6 lm3)
         (Elv3 : lv3 = add_up lv1 lv2)
         (Elv4 : lv4 = sub_up lv1 lv3)
         (Elv5 : lv5 = add_up lv4 lv2)
         (Elv6 : lv6 = Rmin hd14 lm8)
         (Elv7 : lv7 = Rmax hd14 lm8)
         (Elv8 : lv8 = add_up lv6 lv7)
         (Elv9 : lv9 = sub_up lv6 lv8)
         (Elv10 : lv10 = add_up lv9 lv7)
         (Elv11 : lv11 = Rmin lv8 lm5)
         (Elv12 : lv12 = Rmax lv8 lm5)
         (Elv13 : lv13 = add_up lv11 lv12)
         (Elv14 : lv14 = sub_up lv11 lv13)
         (Elv15 : lv15 = add_up lv14 lv12)
         (Elv16 : lv16 = Rmin lv13 lv5)
         (Elv17 : lv17 = Rmax lv13 lv5)
         (Elv18 : lv18 = add_up lv16 lv17)
         (Elv19 : lv19 = sub_up lv16 lv18)
         (Elv20 : lv20 = add_up lv19 lv17)
         (Elv21 : lv21 = Rmin hd16 lm13)
         (Elv22 : lv22 = Rmax hd16 lm13)
         (Elv23 : lv23 = add_up lv21 lv22)
         (Elv24 : lv24 = sub_up lv21 lv23)
         (Elv25 : lv25 = add_up lv24 lv22)
         (Elv26 : lv26 = Rmin lv23 lm10)
         (Elv27 : lv27 = Rmax lv23 lm10)
         (Elv28 : lv28 = add_up lv26 lv27)
         (Elv29 : lv29 = sub_up lv26 lv28)
         (Elv30 : lv30 = add_up lv29 lv27)
         (Elv31 : lv31 = Rmin lv28 lv10)
         (Elv32 : lv32 = Rmax lv28 lv10)
         (Elv33 : lv33 = add_up lv31 lv32)
         (Elv34 : lv34 = sub_up lv31 lv33)
         (Elv35 : lv35 = add_up lv34 lv32)
         (Elv36 : lv36 = Rmin lv33 lv15)
         (Elv37 : lv37 = Rmax lv33 lv15)
         (Elv38 : lv38 = add_up lv36 lv37)
         (Elv39 : lv39 = sub_up lv36 lv38)
         (Elv40 : lv40 = add_up lv39 lv37)
         (Elv41 : lv41 = Rmin lv38 lv20)
         (Elv42 : lv42 = Rmax lv38 lv20)
         (Elv43 : lv43 = add_up lv41 lv42)
         (Elv44 : lv44 = sub_up lv41 lv43)
         (Elv45 : lv45 = add_up lv44 lv42)
         (Elv46 : lv46 = add_up lm15 lv25)
         (Elv47 : lv47 = add_up lv46 lv30)
         (Elv48 : lv48 = add_up lv47 lv35)
         (Elv49 : lv49 = add_up lv48 lv40)
         (Elv50 : lv50 = add_up lv49 lv45)
         (Ehs1 : hs1 = add_up hd1 lv3)
         (Ehs2 : hs2 = sub_up hd1 hs1)
         (Ehs3 : hs3 = add_up hs2 lv3)
         (Ehs4 : hs4 = sub_up lv3 hs1)
         (Ehs5 : hs5 = add_up hs4 hd1)
         (Ehs6 : hs6 = Rmin hs3 hs5)
         (Ern1 : rn1 = Rmin lv43 lv50)
         (Ern2 : rn2 = Rmax lv43 lv50)
         (Ern3 : rn3 = add_up rn1 rn2)
         (Ern4 : rn4 = sub_up rn1 rn3)
         (Ern5 : rn5 = add_up rn4 rn2)
         (Ern6 : rn6 = Rmin lv18 rn3)
         (Ern7 : rn7 = Rmax lv18 rn3)
         (Ern8 : rn8 = add_up rn6 rn7)
         (Ern9 : rn9 = sub_up rn6 rn8)
         (Ern10 : rn10 = add_up rn9 rn7)
         (Ern11 : rn11 = Rmin hs6 rn8)
         (Ern12 : rn12 = Rmax hs6 rn8)
         (Ern13 : rn13 = add_up rn11 rn12)
         (Ern14 : rn14 = sub_up rn11 rn13)
         (Ern15 : rn15 = add_up rn14 rn12)
         (Ern16 : rn16 = add_up hs1 rn13)
         (Ern17 : rn17 = sub_up hs1 rn16)
         (Ern18 : rn18 = add_up rn17 rn13)
         (Ern19 : rn19 = sub_up rn13 rn16)
         (Ern20 : rn20 = add_up rn19 hs1)
         (Ern21 : rn21 = Rmin rn18 rn20)
         (Ern22 : rn22 = Rmin rn10 rn5)
         (Ern23 : rn23 = Rmax rn10 rn5)
         (Ern24 : rn24 = add_up rn22 rn23)
         (Ern25 : rn25 = sub_up rn22 rn24)
         (Ern26 : rn26 = add_up rn25 rn23)
         (Ern27 : rn27 = Rmin rn15 rn24)
         (Ern28 : rn28 = Rmax rn15 rn24)
         (Ern29 : rn29 = add_up rn27 rn28)
         (Ern30 : rn30 = sub_up rn27 rn29)
         (Ern31 : rn31 = add_up rn30 rn28)
         (Ern32 : rn32 = Rmin rn21 rn29)
         (Ern33 : rn33 = Rmax rn21 rn29)
         (Ern34 : rn34 = add_up rn32 rn33)
         (Ern35 : rn35 = sub_up rn32 rn34)
         (Ern36 : rn36 = add_up rn35 rn33)
         (Ern37 : rn37 = add_up rn26 rn31)
         (Ern38 : rn38 = Rmin rn36 rn37)
         (Ern39 : rn39 = Rmax rn36 rn37)
         (Ern40 : rn40 = add_up rn38 rn39)
         (Ern41 : rn41 = sub_up rn38 rn40)
         (Ern42 : rn42 = add_up rn41 rn39)
         (Egt1 : gt1 = add_up rn16 rn34)
         (Egt2 : gt2 = Req_bool gt1 rn16)
         (Egt3 : gt3 = add_up rn34 rn40)
         (Egt4 : gt4 = Req_bool gt3 rn34)
         (Egt5 : gt5 = andb gt2 gt4)
         (Egp1 : gp1 = Rmin rn40 rn42)
         (Egp2 : gp2 = Rmax rn40 rn42)
         (Egp3 : gp3 = add_up gp1 gp2)
         (Egp4 : gp4 = sub_up gp1 gp3)
         (Egp5 : gp5 = add_up gp4 gp2)
         (Egp6 : gp6 = Rmin rn34 gp3)
         (Egp7 : gp7 = Rmax rn34 gp3)
         (Egp8 : gp8 = add_up gp6 gp7)
         (Egp9 : gp9 = sub_up gp6 gp8)
         (Egp10 : gp10 = add_up gp9 gp7)
         (Egp11 : gp11 = add_up rn16 gp8)
         (Egp12 : gp12 = sub_up rn16 gp11)
         (Egp13 : gp13 = add_up gp12 gp8)
         (Egp14 : gp14 = sub_up gp8 gp11)
         (Egp15 : gp15 = add_up gp14 rn16)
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
         (Egs9 : gs9 = if gt5 then rn16 else gs5)
         (Egs10 : gs10 = if gt5 then rn34 else gs6)
         (Egs11 : gs11 = if gt5 then rn40 else gs7)
         (Egs12 : gs12 = if gt5 then rn42 else gs8),
  [gs9; gs10; gs11; gs12] = gadd 3 [x0; x1; x2; x3] [y0; y1; y2; y3].
Proof.
intros.
(* the heads: two_sum, then the cascade with the operand of the greater magnitude *)
assert (TS0 : two_sum x0 y0 = (hd1, hd6)) by (ts).
assert (G9 : hd9 = Rle_bool (Rabs y0) (Rabs x0)) by (rewrite Ehd9, Ehd7, Ehd8; reflexivity).
assert (HE : heads x0 y0 3 = (hd1, [hd6; hd14; hd16])).
{ rewrite (u_heads _ _ x0 y0 1 hd1 hd6 hd9 hd10 hd11 hd12 TS0 G9 Ehd10 Ehd11 Ehd12).
  rewrite (u_casc_S _ _ _ _ _ _ _ _ Ehd13 Ehd14), (u_casc_S _ _ _ _ _ _ _ _ Ehd15 Ehd16).
  reflexivity. }
(* the later limbs, two_sum_nonpos limb by limb *)
assert (ZP : zipw two_sum_nonpos [x1; x2; x3] [y1; y2; y3] =
             [(lm3, lm5); (lm8, lm10); (lm13, lm15)]).
{ assert (P1 : two_sum_nonpos x1 y1 = (lm3, lm5)) by (tsn).
  assert (P2 : two_sum_nonpos x2 y2 = (lm8, lm10)) by (tsn).
  assert (P3 : two_sum_nonpos x3 y3 = (lm13, lm15)) by (tsn).
  rewrite !u_zipw_cons, u_zipw_nil, P1, P2, P3. reflexivity. }
(* the levels *)
assert (GA : gather 3 [hd6; hd14; hd16] [(lm3, lm5); (lm8, lm10); (lm13, lm15)] [] [] =
             [lv3; lv18; lv43; lv50]).
{ erewrite u_gather_S.
  2:{ eapply u_tsn_from_cons; [tsn|]. apply u_tsn_from_nil. }
  erewrite u_gather_S.
  2:{ do 3 (eapply u_tsn_from_cons; [tsn|]). apply u_tsn_from_nil. }
  erewrite u_gather_S.
  2:{ do 5 (eapply u_tsn_from_cons; [tsn|]). apply u_tsn_from_nil. }
  rewrite u_gather_nil. cbn [app]. rewrite u_rusum_left_cons.
  do 5 (erewrite u_rusum_from_cons by eassumption). reflexivity. }
(* the head with level 1 *)
assert (TS1 : two_sum hd1 lv3 = (hs1, hs6)) by (ts).
assert (AK : add_k 3 [x0; x1; x2; x3] [y0; y1; y2; y3] =
             renorm two_sum [hs1; hs6; lv18; lv43; lv50] 4).
{ apply (u_add_k _ _ 3 x0 x1 [x2; x3] y0 [y1; y2; y3] hd1 [hd6; hd14; hd16] lv3 [lv18; lv43; lv50]);
    [exact HE| |exact TS1].
  rewrite ZP. exact GA. }
(* the renormalization *)
assert (RN : renorm two_sum [hs1; hs6; lv18; lv43; lv50] 4 = [rn16; rn34; rn40; rn42]).
{ erewrite u_renorm_pass; [|eapply u_vsum_cons2; [eapply u_vsum_cons2; [vsum1|tsn]|tsn]|ts].
  erewrite u_renorm_pass; [|eapply u_vsum_cons2; [vsum1|tsn]|tsn].
  erewrite u_renorm_two; [|eapply u_rusum_bottom_cons2; [apply u_rusum_bottom_one|eassumption]|tsn].
  reflexivity. }
(* the guard: the test, two passes, the fallback *)
assert (T0 : test [rn16; rn34; rn40; rn42] = gt5).
{ rewrite Egt5, (u_test_cons3 _ _ rn16 rn34 rn40 [rn42] gt2 gt4); [reflexivity| |].
  - rewrite Egt2, Egt1. reflexivity.
  - rewrite Egt4, Egt3. cbn [UpwardKReal.test]. rewrite andb_true_r. reflexivity. }
assert (P1 : renorm two_sum [rn16; rn34; rn40; rn42] 4 = [gp11; gp24; gp29; gp31]).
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
rewrite u_gadd, AK, RN. change (length [rn16; rn34; rn40; rn42] - 2)%nat with 2%nat.
rewrite u_safe_n_S, T0. change (length [rn16; rn34; rn40; rn42]) with 4%nat. rewrite P1.
rewrite u_safe_n_S, T1. change (length [gp11; gp24; gp29; gp31]) with 4%nat. rewrite P2.
rewrite u_safe_n_O, T2, FB.
rewrite Egs9, Egs10, Egs11, Egs12, Egs5, Egs6, Egs7, Egs8, Egs1, Egs2, Egs3, Egs4.
destruct gt5, gp36, gp72; reflexivity.
Qed.

(* The sum with a number: upward_add_num_4 traces add_k with y = (t, 0, 0, 0) and leaves out the
   operations on a zero; the generic sum keeps them. On numbers of the format they change
   nothing: two_sum_nonpos(a, 0) = (a, 0), RU(0 + a) = RU(a + 0) = a. *)
Local Notation format := (generic_format radix2 (FLT_exp emin prec)).

Lemma fmt_up : forall a b : R, format (add_up a b).
Proof. intros a b. apply generic_format_round; auto with typeclass_instances. Qed.

Lemma tsn_0 : forall a : R, format a -> two_sum_nonpos a 0 = (a, 0).
Proof.
intros a F. unfold Upward2RealSum.two_sum_nonpos, Rmin, Rmax.
destruct (Rle_dec a 0); [exact (u_fast_two_sum_0_r emin prec a F)|exact (u_fast_two_sum_0_l emin prec a F)].
Qed.

(* One lane of upward_add_num_4 in the real model: the guarded generic sum of x and (t, 0, 0, 0),
   for limbs x1, x2, x3 of the format (the later limbs of a state are). *)
Lemma add_num4_lane :
  forall (x0 x1 x2 x3 tt1 : R)
         (hd1 hd2 hd3 hd4 hd5 hd6 hd7 hd8 hd10 hd11 hd12 hd13 : R)
         (hd14 hd15 hd16 lv1 lv2 lv3 lv4 lv5 lv6 lv7 lv8 lv9 : R)
         (lv10 lv11 lv12 lv13 lv14 lv15 lv16 lv17 lv18 lv19 lv20 lv21 : R)
         (lv22 lv23 lv24 lv25 lv26 lv27 lv28 lv29 lv30 lv31 lv32 hs1 : R)
         (hs2 hs3 hs4 hs5 hs6 rn1 rn2 rn3 rn4 rn5 rn6 rn7 : R)
         (rn8 rn9 rn10 rn11 rn12 rn13 rn14 rn15 rn16 rn17 rn18 rn19 : R)
         (rn20 rn21 rn22 rn23 rn24 rn25 rn26 rn27 rn28 rn29 rn30 rn31 : R)
         (rn32 rn33 rn34 rn35 rn36 rn37 rn38 rn39 rn40 rn41 rn42 gt1 : R)
         (gt3 gp1 gp2 gp3 gp4 gp5 gp6 gp7 gp8 gp9 gp10 gp11 : R)
         (gp12 gp13 gp14 gp15 gp16 gp17 gp18 gp19 gp20 gp21 gp22 gp23 : R)
         (gp24 gp25 gp26 gp27 gp28 gp29 gp30 gp31 gp32 gp34 gp37 gp38 : R)
         (gp39 gp40 gp41 gp42 gp43 gp44 gp45 gp46 gp47 gp48 gp49 gp50 : R)
         (gp51 gp52 gp53 gp54 gp55 gp56 gp57 gp58 gp59 gp60 gp61 gp62 : R)
         (gp63 gp64 gp65 gp66 gp67 gp68 gp70 gp73 gp74 gp75 gp76 gp77 : R)
         (gp78 gp79 gp80 gs1 gs2 gs3 gs4 gs5 gs6 gs7 gs8 gs9 : R)
         (gs10 gs11 gs12 : R)
         (hd9 gt2 gt4 gt5 gp33 gp35 gp36 gp69 gp71 gp72 : bool)
         (F1 : format x1) (F2 : format x2) (F3 : format x3)
         (Ehd1 : hd1 = add_up x0 tt1)
         (Ehd2 : hd2 = sub_up x0 hd1)
         (Ehd3 : hd3 = add_up hd2 tt1)
         (Ehd4 : hd4 = sub_up tt1 hd1)
         (Ehd5 : hd5 = add_up hd4 x0)
         (Ehd6 : hd6 = Rmin hd3 hd5)
         (Ehd7 : hd7 = Rabs tt1)
         (Ehd8 : hd8 = Rabs x0)
         (Ehd9 : hd9 = Rle_bool hd7 hd8)
         (Ehd10 : hd10 = if hd9 then x0 else tt1)
         (Ehd11 : hd11 = if hd9 then tt1 else x0)
         (Ehd12 : hd12 = sub_up hd10 hd1)
         (Ehd13 : hd13 = sub_up hd12 hd6)
         (Ehd14 : hd14 = add_up hd11 hd13)
         (Ehd15 : hd15 = sub_up hd13 hd14)
         (Ehd16 : hd16 = add_up hd11 hd15)
         (Elv1 : lv1 = Rmin hd6 x1)
         (Elv2 : lv2 = Rmax hd6 x1)
         (Elv3 : lv3 = add_up lv1 lv2)
         (Elv4 : lv4 = sub_up lv1 lv3)
         (Elv5 : lv5 = add_up lv4 lv2)
         (Elv6 : lv6 = Rmin hd14 x2)
         (Elv7 : lv7 = Rmax hd14 x2)
         (Elv8 : lv8 = add_up lv6 lv7)
         (Elv9 : lv9 = sub_up lv6 lv8)
         (Elv10 : lv10 = add_up lv9 lv7)
         (Elv11 : lv11 = Rmin lv8 lv5)
         (Elv12 : lv12 = Rmax lv8 lv5)
         (Elv13 : lv13 = add_up lv11 lv12)
         (Elv14 : lv14 = sub_up lv11 lv13)
         (Elv15 : lv15 = add_up lv14 lv12)
         (Elv16 : lv16 = Rmin hd16 x3)
         (Elv17 : lv17 = Rmax hd16 x3)
         (Elv18 : lv18 = add_up lv16 lv17)
         (Elv19 : lv19 = sub_up lv16 lv18)
         (Elv20 : lv20 = add_up lv19 lv17)
         (Elv21 : lv21 = Rmin lv18 lv10)
         (Elv22 : lv22 = Rmax lv18 lv10)
         (Elv23 : lv23 = add_up lv21 lv22)
         (Elv24 : lv24 = sub_up lv21 lv23)
         (Elv25 : lv25 = add_up lv24 lv22)
         (Elv26 : lv26 = Rmin lv23 lv15)
         (Elv27 : lv27 = Rmax lv23 lv15)
         (Elv28 : lv28 = add_up lv26 lv27)
         (Elv29 : lv29 = sub_up lv26 lv28)
         (Elv30 : lv30 = add_up lv29 lv27)
         (Elv31 : lv31 = add_up lv20 lv25)
         (Elv32 : lv32 = add_up lv31 lv30)
         (Ehs1 : hs1 = add_up hd1 lv3)
         (Ehs2 : hs2 = sub_up hd1 hs1)
         (Ehs3 : hs3 = add_up hs2 lv3)
         (Ehs4 : hs4 = sub_up lv3 hs1)
         (Ehs5 : hs5 = add_up hs4 hd1)
         (Ehs6 : hs6 = Rmin hs3 hs5)
         (Ern1 : rn1 = Rmin lv28 lv32)
         (Ern2 : rn2 = Rmax lv28 lv32)
         (Ern3 : rn3 = add_up rn1 rn2)
         (Ern4 : rn4 = sub_up rn1 rn3)
         (Ern5 : rn5 = add_up rn4 rn2)
         (Ern6 : rn6 = Rmin lv13 rn3)
         (Ern7 : rn7 = Rmax lv13 rn3)
         (Ern8 : rn8 = add_up rn6 rn7)
         (Ern9 : rn9 = sub_up rn6 rn8)
         (Ern10 : rn10 = add_up rn9 rn7)
         (Ern11 : rn11 = Rmin hs6 rn8)
         (Ern12 : rn12 = Rmax hs6 rn8)
         (Ern13 : rn13 = add_up rn11 rn12)
         (Ern14 : rn14 = sub_up rn11 rn13)
         (Ern15 : rn15 = add_up rn14 rn12)
         (Ern16 : rn16 = add_up hs1 rn13)
         (Ern17 : rn17 = sub_up hs1 rn16)
         (Ern18 : rn18 = add_up rn17 rn13)
         (Ern19 : rn19 = sub_up rn13 rn16)
         (Ern20 : rn20 = add_up rn19 hs1)
         (Ern21 : rn21 = Rmin rn18 rn20)
         (Ern22 : rn22 = Rmin rn10 rn5)
         (Ern23 : rn23 = Rmax rn10 rn5)
         (Ern24 : rn24 = add_up rn22 rn23)
         (Ern25 : rn25 = sub_up rn22 rn24)
         (Ern26 : rn26 = add_up rn25 rn23)
         (Ern27 : rn27 = Rmin rn15 rn24)
         (Ern28 : rn28 = Rmax rn15 rn24)
         (Ern29 : rn29 = add_up rn27 rn28)
         (Ern30 : rn30 = sub_up rn27 rn29)
         (Ern31 : rn31 = add_up rn30 rn28)
         (Ern32 : rn32 = Rmin rn21 rn29)
         (Ern33 : rn33 = Rmax rn21 rn29)
         (Ern34 : rn34 = add_up rn32 rn33)
         (Ern35 : rn35 = sub_up rn32 rn34)
         (Ern36 : rn36 = add_up rn35 rn33)
         (Ern37 : rn37 = add_up rn26 rn31)
         (Ern38 : rn38 = Rmin rn36 rn37)
         (Ern39 : rn39 = Rmax rn36 rn37)
         (Ern40 : rn40 = add_up rn38 rn39)
         (Ern41 : rn41 = sub_up rn38 rn40)
         (Ern42 : rn42 = add_up rn41 rn39)
         (Egt1 : gt1 = add_up rn16 rn34)
         (Egt2 : gt2 = Req_bool gt1 rn16)
         (Egt3 : gt3 = add_up rn34 rn40)
         (Egt4 : gt4 = Req_bool gt3 rn34)
         (Egt5 : gt5 = andb gt2 gt4)
         (Egp1 : gp1 = Rmin rn40 rn42)
         (Egp2 : gp2 = Rmax rn40 rn42)
         (Egp3 : gp3 = add_up gp1 gp2)
         (Egp4 : gp4 = sub_up gp1 gp3)
         (Egp5 : gp5 = add_up gp4 gp2)
         (Egp6 : gp6 = Rmin rn34 gp3)
         (Egp7 : gp7 = Rmax rn34 gp3)
         (Egp8 : gp8 = add_up gp6 gp7)
         (Egp9 : gp9 = sub_up gp6 gp8)
         (Egp10 : gp10 = add_up gp9 gp7)
         (Egp11 : gp11 = add_up rn16 gp8)
         (Egp12 : gp12 = sub_up rn16 gp11)
         (Egp13 : gp13 = add_up gp12 gp8)
         (Egp14 : gp14 = sub_up gp8 gp11)
         (Egp15 : gp15 = add_up gp14 rn16)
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
         (Egs9 : gs9 = if gt5 then rn16 else gs5)
         (Egs10 : gs10 = if gt5 then rn34 else gs6)
         (Egs11 : gs11 = if gt5 then rn40 else gs7)
         (Egs12 : gs12 = if gt5 then rn42 else gs8),
  [gs9; gs10; gs11; gs12] = gadd 3 [x0; x1; x2; x3] [tt1; 0; 0; 0].
Proof.
intros.
(* the heads: as for the sum, with t in place of y0 *)
assert (TS0 : two_sum x0 tt1 = (hd1, hd6)) by (ts).
assert (G9 : hd9 = Rle_bool (Rabs tt1) (Rabs x0)) by (rewrite Ehd9, Ehd7, Ehd8; reflexivity).
assert (HE : heads x0 tt1 3 = (hd1, [hd6; hd14; hd16])).
{ rewrite (u_heads _ _ x0 tt1 1 hd1 hd6 hd9 hd10 hd11 hd12 TS0 G9 Ehd10 Ehd11 Ehd12).
  rewrite (u_casc_S _ _ _ _ _ _ _ _ Ehd13 Ehd14), (u_casc_S _ _ _ _ _ _ _ _ Ehd15 Ehd16).
  reflexivity. }
(* the later limbs: a limb and a zero, exact *)
assert (ZP : zipw two_sum_nonpos [x1; x2; x3] [0; 0; 0] = [(x1, 0); (x2, 0); (x3, 0)]).
{ rewrite !u_zipw_cons, u_zipw_nil, (tsn_0 x1 F1), (tsn_0 x2 F2), (tsn_0 x3 F3). reflexivity. }
(* the levels: the zeros the generic sum carries, left out of the listing, change nothing *)
assert (GA : gather 3 [hd6; hd14; hd16] [(x1, 0); (x2, 0); (x3, 0)] [] [] = [lv3; lv13; lv28; lv32]).
{ erewrite u_gather_S.
  2:{ eapply u_tsn_from_cons; [tsn|]. apply u_tsn_from_nil. }
  erewrite u_gather_S.
  2:{ eapply u_tsn_from_cons; [tsn|].
      eapply u_tsn_from_cons; [apply tsn_0; rewrite Elv8; apply fmt_up|].
      eapply u_tsn_from_cons; [tsn|]. apply u_tsn_from_nil. }
  erewrite u_gather_S.
  2:{ eapply u_tsn_from_cons; [tsn|].
      eapply u_tsn_from_cons; [apply tsn_0; rewrite Elv18; apply fmt_up|].
      eapply u_tsn_from_cons; [tsn|].
      eapply u_tsn_from_cons; [apply tsn_0; rewrite Elv23; apply fmt_up|].
      eapply u_tsn_from_cons; [tsn|]. apply u_tsn_from_nil. }
  rewrite u_gather_nil. cbn [app]. rewrite u_rusum_left_cons.
  assert (F20 : format lv20) by (rewrite Elv20; apply fmt_up).
  assert (F31 : format lv31) by (rewrite Elv31; apply fmt_up).
  rewrite (u_rusum_from_cons emin prec 0 lv20 _ lv20) by (symmetry; exact (u_add_up_0_l _ _ lv20 F20)).
  rewrite (u_rusum_from_cons emin prec lv20 0 _ lv20) by (symmetry; exact (u_add_up_0_r _ _ lv20 F20)).
  rewrite (u_rusum_from_cons emin prec lv20 lv25 _ lv31 Elv31).
  rewrite (u_rusum_from_cons emin prec lv31 0 _ lv31) by (symmetry; exact (u_add_up_0_r _ _ lv31 F31)).
  rewrite (u_rusum_from_cons emin prec lv31 lv30 _ lv32 Elv32), u_rusum_from_nil.
  reflexivity. }
(* the head with level 1 *)
assert (TS1 : two_sum hd1 lv3 = (hs1, hs6)) by (ts).
assert (AK : add_k 3 [x0; x1; x2; x3] [tt1; 0; 0; 0] =
             renorm two_sum [hs1; hs6; lv13; lv28; lv32] 4).
{ apply (u_add_k _ _ 3 x0 x1 [x2; x3] tt1 [0; 0; 0] hd1 [hd6; hd14; hd16] lv3 [lv13; lv28; lv32]);
    [exact HE| |exact TS1].
  rewrite ZP. exact GA. }
(* the renormalization and the guard: as for the sum *)
assert (RN : renorm two_sum [hs1; hs6; lv13; lv28; lv32] 4 = [rn16; rn34; rn40; rn42]).
{ erewrite u_renorm_pass; [|eapply u_vsum_cons2; [eapply u_vsum_cons2; [vsum1|tsn]|tsn]|ts].
  erewrite u_renorm_pass; [|eapply u_vsum_cons2; [vsum1|tsn]|tsn].
  erewrite u_renorm_two; [|eapply u_rusum_bottom_cons2; [apply u_rusum_bottom_one|eassumption]|tsn].
  reflexivity. }
assert (T0 : test [rn16; rn34; rn40; rn42] = gt5).
{ rewrite Egt5, (u_test_cons3 _ _ rn16 rn34 rn40 [rn42] gt2 gt4); [reflexivity| |].
  - rewrite Egt2, Egt1. reflexivity.
  - rewrite Egt4, Egt3. cbn [UpwardKReal.test]. rewrite andb_true_r. reflexivity. }
assert (P1 : renorm two_sum [rn16; rn34; rn40; rn42] 4 = [gp11; gp24; gp29; gp31]).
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
rewrite u_gadd, AK, RN. change (length [rn16; rn34; rn40; rn42] - 2)%nat with 2%nat.
rewrite u_safe_n_S, T0. change (length [rn16; rn34; rn40; rn42]) with 4%nat. rewrite P1.
rewrite u_safe_n_S, T1. change (length [gp11; gp24; gp29; gp31]) with 4%nat. rewrite P2.
rewrite u_safe_n_O, T2, FB.
rewrite Egs9, Egs10, Egs11, Egs12, Egs5, Egs6, Egs7, Egs8, Egs1, Egs2, Egs3, Egs4.
destruct gt5, gp36, gp72; reflexivity.
Qed.

End Lane.

(** * The kernels that run the listing of the sum *)

(* upward_sub_4 runs the listing of upward_add_4 on the lanes of y exchanged (lane u on (xu, yn),
   lane n on (xn, yu): IeeeUpward4Sum.upward_sub_4_add), and upward_width_4 and upward_radius_4
   run it on (x, (xn, xu)) and keep the head of lane u. Read in the real model: a lane of the
   difference is gadd 3 of its operands (sub4_lane), the width the head of gadd 3 of xu and xn
   (width4_lane), the radius that head times up(1/2), rounded up (radius4_lane). The section's
   hypotheses are the statements of the listing, those of add4_lane, with y the second operand
   of the lane (yn or yu for the difference, xn for the width and the radius). *)
Section SumKernels.
Variable emin prec : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.

Notation add_up := (Upward2RealSum.add_up emin prec).
Notation sub_up := (Upward2RealSum.sub_up emin prec).
Notation gadd := (gadd emin prec).
Notation mul_up := (UpwardKReal.mul_up emin prec).

Variables x0 x1 x2 x3 y0 y1 y2 y3 : R.
Variables hd1 hd2 hd3 hd4 hd5 hd6 hd7 hd8 hd10 hd11 hd12 hd13 hd14 hd15 : R.
Variables hd16 lm1 lm2 lm3 lm4 lm5 lm6 lm7 lm8 lm9 lm10 lm11 lm12 lm13 : R.
Variables lm14 lm15 lv1 lv2 lv3 lv4 lv5 lv6 lv7 lv8 lv9 lv10 lv11 lv12 : R.
Variables lv13 lv14 lv15 lv16 lv17 lv18 lv19 lv20 lv21 lv22 lv23 lv24 lv25 lv26 : R.
Variables lv27 lv28 lv29 lv30 lv31 lv32 lv33 lv34 lv35 lv36 lv37 lv38 lv39 lv40 : R.
Variables lv41 lv42 lv43 lv44 lv45 lv46 lv47 lv48 lv49 lv50 hs1 hs2 hs3 hs4 : R.
Variables hs5 hs6 rn1 rn2 rn3 rn4 rn5 rn6 rn7 rn8 rn9 rn10 rn11 rn12 : R.
Variables rn13 rn14 rn15 rn16 rn17 rn18 rn19 rn20 rn21 rn22 rn23 rn24 rn25 rn26 : R.
Variables rn27 rn28 rn29 rn30 rn31 rn32 rn33 rn34 rn35 rn36 rn37 rn38 rn39 rn40 : R.
Variables rn41 rn42 gt1 gt3 gp1 gp2 gp3 gp4 gp5 gp6 gp7 gp8 gp9 gp10 : R.
Variables gp11 gp12 gp13 gp14 gp15 gp16 gp17 gp18 gp19 gp20 gp21 gp22 gp23 gp24 : R.
Variables gp25 gp26 gp27 gp28 gp29 gp30 gp31 gp32 gp34 gp37 gp38 gp39 gp40 gp41 : R.
Variables gp42 gp43 gp44 gp45 gp46 gp47 gp48 gp49 gp50 gp51 gp52 gp53 gp54 gp55 : R.
Variables gp56 gp57 gp58 gp59 gp60 gp61 gp62 gp63 gp64 gp65 gp66 gp67 gp68 gp70 : R.
Variables gp73 gp74 gp75 gp76 gp77 gp78 gp79 gp80 gs1 gs2 gs3 gs4 gs5 gs6 : R.
Variables gs7 gs8 gs9 gs10 gs11 gs12 : R.
Variables hd9 gt2 gt4 gt5 gp33 gp35 gp36 gp69 gp71 gp72 : bool.
Hypothesis Ehd1 : hd1 = add_up x0 y0.
Hypothesis Ehd2 : hd2 = sub_up x0 hd1.
Hypothesis Ehd3 : hd3 = add_up hd2 y0.
Hypothesis Ehd4 : hd4 = sub_up y0 hd1.
Hypothesis Ehd5 : hd5 = add_up hd4 x0.
Hypothesis Ehd6 : hd6 = Rmin hd3 hd5.
Hypothesis Ehd7 : hd7 = Rabs y0.
Hypothesis Ehd8 : hd8 = Rabs x0.
Hypothesis Ehd9 : hd9 = Rle_bool hd7 hd8.
Hypothesis Ehd10 : hd10 = if hd9 then x0 else y0.
Hypothesis Ehd11 : hd11 = if hd9 then y0 else x0.
Hypothesis Ehd12 : hd12 = sub_up hd10 hd1.
Hypothesis Ehd13 : hd13 = sub_up hd12 hd6.
Hypothesis Ehd14 : hd14 = add_up hd11 hd13.
Hypothesis Ehd15 : hd15 = sub_up hd13 hd14.
Hypothesis Ehd16 : hd16 = add_up hd11 hd15.
Hypothesis Elm1 : lm1 = Rmin x1 y1.
Hypothesis Elm2 : lm2 = Rmax x1 y1.
Hypothesis Elm3 : lm3 = add_up lm1 lm2.
Hypothesis Elm4 : lm4 = sub_up lm1 lm3.
Hypothesis Elm5 : lm5 = add_up lm4 lm2.
Hypothesis Elm6 : lm6 = Rmin x2 y2.
Hypothesis Elm7 : lm7 = Rmax x2 y2.
Hypothesis Elm8 : lm8 = add_up lm6 lm7.
Hypothesis Elm9 : lm9 = sub_up lm6 lm8.
Hypothesis Elm10 : lm10 = add_up lm9 lm7.
Hypothesis Elm11 : lm11 = Rmin x3 y3.
Hypothesis Elm12 : lm12 = Rmax x3 y3.
Hypothesis Elm13 : lm13 = add_up lm11 lm12.
Hypothesis Elm14 : lm14 = sub_up lm11 lm13.
Hypothesis Elm15 : lm15 = add_up lm14 lm12.
Hypothesis Elv1 : lv1 = Rmin hd6 lm3.
Hypothesis Elv2 : lv2 = Rmax hd6 lm3.
Hypothesis Elv3 : lv3 = add_up lv1 lv2.
Hypothesis Elv4 : lv4 = sub_up lv1 lv3.
Hypothesis Elv5 : lv5 = add_up lv4 lv2.
Hypothesis Elv6 : lv6 = Rmin hd14 lm8.
Hypothesis Elv7 : lv7 = Rmax hd14 lm8.
Hypothesis Elv8 : lv8 = add_up lv6 lv7.
Hypothesis Elv9 : lv9 = sub_up lv6 lv8.
Hypothesis Elv10 : lv10 = add_up lv9 lv7.
Hypothesis Elv11 : lv11 = Rmin lv8 lm5.
Hypothesis Elv12 : lv12 = Rmax lv8 lm5.
Hypothesis Elv13 : lv13 = add_up lv11 lv12.
Hypothesis Elv14 : lv14 = sub_up lv11 lv13.
Hypothesis Elv15 : lv15 = add_up lv14 lv12.
Hypothesis Elv16 : lv16 = Rmin lv13 lv5.
Hypothesis Elv17 : lv17 = Rmax lv13 lv5.
Hypothesis Elv18 : lv18 = add_up lv16 lv17.
Hypothesis Elv19 : lv19 = sub_up lv16 lv18.
Hypothesis Elv20 : lv20 = add_up lv19 lv17.
Hypothesis Elv21 : lv21 = Rmin hd16 lm13.
Hypothesis Elv22 : lv22 = Rmax hd16 lm13.
Hypothesis Elv23 : lv23 = add_up lv21 lv22.
Hypothesis Elv24 : lv24 = sub_up lv21 lv23.
Hypothesis Elv25 : lv25 = add_up lv24 lv22.
Hypothesis Elv26 : lv26 = Rmin lv23 lm10.
Hypothesis Elv27 : lv27 = Rmax lv23 lm10.
Hypothesis Elv28 : lv28 = add_up lv26 lv27.
Hypothesis Elv29 : lv29 = sub_up lv26 lv28.
Hypothesis Elv30 : lv30 = add_up lv29 lv27.
Hypothesis Elv31 : lv31 = Rmin lv28 lv10.
Hypothesis Elv32 : lv32 = Rmax lv28 lv10.
Hypothesis Elv33 : lv33 = add_up lv31 lv32.
Hypothesis Elv34 : lv34 = sub_up lv31 lv33.
Hypothesis Elv35 : lv35 = add_up lv34 lv32.
Hypothesis Elv36 : lv36 = Rmin lv33 lv15.
Hypothesis Elv37 : lv37 = Rmax lv33 lv15.
Hypothesis Elv38 : lv38 = add_up lv36 lv37.
Hypothesis Elv39 : lv39 = sub_up lv36 lv38.
Hypothesis Elv40 : lv40 = add_up lv39 lv37.
Hypothesis Elv41 : lv41 = Rmin lv38 lv20.
Hypothesis Elv42 : lv42 = Rmax lv38 lv20.
Hypothesis Elv43 : lv43 = add_up lv41 lv42.
Hypothesis Elv44 : lv44 = sub_up lv41 lv43.
Hypothesis Elv45 : lv45 = add_up lv44 lv42.
Hypothesis Elv46 : lv46 = add_up lm15 lv25.
Hypothesis Elv47 : lv47 = add_up lv46 lv30.
Hypothesis Elv48 : lv48 = add_up lv47 lv35.
Hypothesis Elv49 : lv49 = add_up lv48 lv40.
Hypothesis Elv50 : lv50 = add_up lv49 lv45.
Hypothesis Ehs1 : hs1 = add_up hd1 lv3.
Hypothesis Ehs2 : hs2 = sub_up hd1 hs1.
Hypothesis Ehs3 : hs3 = add_up hs2 lv3.
Hypothesis Ehs4 : hs4 = sub_up lv3 hs1.
Hypothesis Ehs5 : hs5 = add_up hs4 hd1.
Hypothesis Ehs6 : hs6 = Rmin hs3 hs5.
Hypothesis Ern1 : rn1 = Rmin lv43 lv50.
Hypothesis Ern2 : rn2 = Rmax lv43 lv50.
Hypothesis Ern3 : rn3 = add_up rn1 rn2.
Hypothesis Ern4 : rn4 = sub_up rn1 rn3.
Hypothesis Ern5 : rn5 = add_up rn4 rn2.
Hypothesis Ern6 : rn6 = Rmin lv18 rn3.
Hypothesis Ern7 : rn7 = Rmax lv18 rn3.
Hypothesis Ern8 : rn8 = add_up rn6 rn7.
Hypothesis Ern9 : rn9 = sub_up rn6 rn8.
Hypothesis Ern10 : rn10 = add_up rn9 rn7.
Hypothesis Ern11 : rn11 = Rmin hs6 rn8.
Hypothesis Ern12 : rn12 = Rmax hs6 rn8.
Hypothesis Ern13 : rn13 = add_up rn11 rn12.
Hypothesis Ern14 : rn14 = sub_up rn11 rn13.
Hypothesis Ern15 : rn15 = add_up rn14 rn12.
Hypothesis Ern16 : rn16 = add_up hs1 rn13.
Hypothesis Ern17 : rn17 = sub_up hs1 rn16.
Hypothesis Ern18 : rn18 = add_up rn17 rn13.
Hypothesis Ern19 : rn19 = sub_up rn13 rn16.
Hypothesis Ern20 : rn20 = add_up rn19 hs1.
Hypothesis Ern21 : rn21 = Rmin rn18 rn20.
Hypothesis Ern22 : rn22 = Rmin rn10 rn5.
Hypothesis Ern23 : rn23 = Rmax rn10 rn5.
Hypothesis Ern24 : rn24 = add_up rn22 rn23.
Hypothesis Ern25 : rn25 = sub_up rn22 rn24.
Hypothesis Ern26 : rn26 = add_up rn25 rn23.
Hypothesis Ern27 : rn27 = Rmin rn15 rn24.
Hypothesis Ern28 : rn28 = Rmax rn15 rn24.
Hypothesis Ern29 : rn29 = add_up rn27 rn28.
Hypothesis Ern30 : rn30 = sub_up rn27 rn29.
Hypothesis Ern31 : rn31 = add_up rn30 rn28.
Hypothesis Ern32 : rn32 = Rmin rn21 rn29.
Hypothesis Ern33 : rn33 = Rmax rn21 rn29.
Hypothesis Ern34 : rn34 = add_up rn32 rn33.
Hypothesis Ern35 : rn35 = sub_up rn32 rn34.
Hypothesis Ern36 : rn36 = add_up rn35 rn33.
Hypothesis Ern37 : rn37 = add_up rn26 rn31.
Hypothesis Ern38 : rn38 = Rmin rn36 rn37.
Hypothesis Ern39 : rn39 = Rmax rn36 rn37.
Hypothesis Ern40 : rn40 = add_up rn38 rn39.
Hypothesis Ern41 : rn41 = sub_up rn38 rn40.
Hypothesis Ern42 : rn42 = add_up rn41 rn39.
Hypothesis Egt1 : gt1 = add_up rn16 rn34.
Hypothesis Egt2 : gt2 = Req_bool gt1 rn16.
Hypothesis Egt3 : gt3 = add_up rn34 rn40.
Hypothesis Egt4 : gt4 = Req_bool gt3 rn34.
Hypothesis Egt5 : gt5 = andb gt2 gt4.
Hypothesis Egp1 : gp1 = Rmin rn40 rn42.
Hypothesis Egp2 : gp2 = Rmax rn40 rn42.
Hypothesis Egp3 : gp3 = add_up gp1 gp2.
Hypothesis Egp4 : gp4 = sub_up gp1 gp3.
Hypothesis Egp5 : gp5 = add_up gp4 gp2.
Hypothesis Egp6 : gp6 = Rmin rn34 gp3.
Hypothesis Egp7 : gp7 = Rmax rn34 gp3.
Hypothesis Egp8 : gp8 = add_up gp6 gp7.
Hypothesis Egp9 : gp9 = sub_up gp6 gp8.
Hypothesis Egp10 : gp10 = add_up gp9 gp7.
Hypothesis Egp11 : gp11 = add_up rn16 gp8.
Hypothesis Egp12 : gp12 = sub_up rn16 gp11.
Hypothesis Egp13 : gp13 = add_up gp12 gp8.
Hypothesis Egp14 : gp14 = sub_up gp8 gp11.
Hypothesis Egp15 : gp15 = add_up gp14 rn16.
Hypothesis Egp16 : gp16 = Rmin gp13 gp15.
Hypothesis Egp17 : gp17 = Rmin gp10 gp5.
Hypothesis Egp18 : gp18 = Rmax gp10 gp5.
Hypothesis Egp19 : gp19 = add_up gp17 gp18.
Hypothesis Egp20 : gp20 = sub_up gp17 gp19.
Hypothesis Egp21 : gp21 = add_up gp20 gp18.
Hypothesis Egp22 : gp22 = Rmin gp16 gp19.
Hypothesis Egp23 : gp23 = Rmax gp16 gp19.
Hypothesis Egp24 : gp24 = add_up gp22 gp23.
Hypothesis Egp25 : gp25 = sub_up gp22 gp24.
Hypothesis Egp26 : gp26 = add_up gp25 gp23.
Hypothesis Egp27 : gp27 = Rmin gp26 gp21.
Hypothesis Egp28 : gp28 = Rmax gp26 gp21.
Hypothesis Egp29 : gp29 = add_up gp27 gp28.
Hypothesis Egp30 : gp30 = sub_up gp27 gp29.
Hypothesis Egp31 : gp31 = add_up gp30 gp28.
Hypothesis Egp32 : gp32 = add_up gp11 gp24.
Hypothesis Egp33 : gp33 = Req_bool gp32 gp11.
Hypothesis Egp34 : gp34 = add_up gp24 gp29.
Hypothesis Egp35 : gp35 = Req_bool gp34 gp24.
Hypothesis Egp36 : gp36 = andb gp33 gp35.
Hypothesis Egp37 : gp37 = Rmin gp29 gp31.
Hypothesis Egp38 : gp38 = Rmax gp29 gp31.
Hypothesis Egp39 : gp39 = add_up gp37 gp38.
Hypothesis Egp40 : gp40 = sub_up gp37 gp39.
Hypothesis Egp41 : gp41 = add_up gp40 gp38.
Hypothesis Egp42 : gp42 = Rmin gp24 gp39.
Hypothesis Egp43 : gp43 = Rmax gp24 gp39.
Hypothesis Egp44 : gp44 = add_up gp42 gp43.
Hypothesis Egp45 : gp45 = sub_up gp42 gp44.
Hypothesis Egp46 : gp46 = add_up gp45 gp43.
Hypothesis Egp47 : gp47 = add_up gp11 gp44.
Hypothesis Egp48 : gp48 = sub_up gp11 gp47.
Hypothesis Egp49 : gp49 = add_up gp48 gp44.
Hypothesis Egp50 : gp50 = sub_up gp44 gp47.
Hypothesis Egp51 : gp51 = add_up gp50 gp11.
Hypothesis Egp52 : gp52 = Rmin gp49 gp51.
Hypothesis Egp53 : gp53 = Rmin gp46 gp41.
Hypothesis Egp54 : gp54 = Rmax gp46 gp41.
Hypothesis Egp55 : gp55 = add_up gp53 gp54.
Hypothesis Egp56 : gp56 = sub_up gp53 gp55.
Hypothesis Egp57 : gp57 = add_up gp56 gp54.
Hypothesis Egp58 : gp58 = Rmin gp52 gp55.
Hypothesis Egp59 : gp59 = Rmax gp52 gp55.
Hypothesis Egp60 : gp60 = add_up gp58 gp59.
Hypothesis Egp61 : gp61 = sub_up gp58 gp60.
Hypothesis Egp62 : gp62 = add_up gp61 gp59.
Hypothesis Egp63 : gp63 = Rmin gp62 gp57.
Hypothesis Egp64 : gp64 = Rmax gp62 gp57.
Hypothesis Egp65 : gp65 = add_up gp63 gp64.
Hypothesis Egp66 : gp66 = sub_up gp63 gp65.
Hypothesis Egp67 : gp67 = add_up gp66 gp64.
Hypothesis Egp68 : gp68 = add_up gp47 gp60.
Hypothesis Egp69 : gp69 = Req_bool gp68 gp47.
Hypothesis Egp70 : gp70 = add_up gp60 gp65.
Hypothesis Egp71 : gp71 = Req_bool gp70 gp60.
Hypothesis Egp72 : gp72 = andb gp69 gp71.
Hypothesis Egp73 : gp73 = add_up gp67 gp65.
Hypothesis Egp74 : gp74 = add_up gp73 gp60.
Hypothesis Egp75 : gp75 = add_up gp47 gp74.
Hypothesis Egp76 : gp76 = sub_up gp47 gp75.
Hypothesis Egp77 : gp77 = add_up gp76 gp74.
Hypothesis Egp78 : gp78 = sub_up gp74 gp75.
Hypothesis Egp79 : gp79 = add_up gp78 gp47.
Hypothesis Egp80 : gp80 = Rmin gp77 gp79.
Hypothesis Egs1 : gs1 = if gp72 then gp47 else gp75.
Hypothesis Egs2 : gs2 = if gp72 then gp60 else gp80.
Hypothesis Egs3 : gs3 = if gp72 then gp65 else 0.
Hypothesis Egs4 : gs4 = if gp72 then gp67 else 0.
Hypothesis Egs5 : gs5 = if gp36 then gp11 else gs1.
Hypothesis Egs6 : gs6 = if gp36 then gp24 else gs2.
Hypothesis Egs7 : gs7 = if gp36 then gp29 else gs3.
Hypothesis Egs8 : gs8 = if gp36 then gp31 else gs4.
Hypothesis Egs9 : gs9 = if gt5 then rn16 else gs5.
Hypothesis Egs10 : gs10 = if gt5 then rn34 else gs6.
Hypothesis Egs11 : gs11 = if gt5 then rn40 else gs7.
Hypothesis Egs12 : gs12 = if gt5 then rn42 else gs8.

Lemma sub4_lane : [gs9; gs10; gs11; gs12] = gadd 3 [x0; x1; x2; x3] [y0; y1; y2; y3].
Proof.
exact
  (add4_lane emin prec x0 x1 x2 x3 y0 y1 y2 y3 hd1 hd2 hd3 hd4 hd5 hd6 hd7 hd8 hd10 hd11 hd12 hd13
  hd14 hd15 hd16 lm1 lm2 lm3 lm4 lm5 lm6 lm7 lm8 lm9 lm10 lm11 lm12 lm13 lm14 lm15 lv1 lv2 lv3 lv4
  lv5 lv6 lv7 lv8 lv9 lv10 lv11 lv12 lv13 lv14 lv15 lv16 lv17 lv18 lv19 lv20 lv21 lv22 lv23 lv24
  lv25 lv26 lv27 lv28 lv29 lv30 lv31 lv32 lv33 lv34 lv35 lv36 lv37 lv38 lv39 lv40 lv41 lv42 lv43
  lv44 lv45 lv46 lv47 lv48 lv49 lv50 hs1 hs2 hs3 hs4 hs5 hs6 rn1 rn2 rn3 rn4 rn5 rn6 rn7 rn8 rn9
  rn10 rn11 rn12 rn13 rn14 rn15 rn16 rn17 rn18 rn19 rn20 rn21 rn22 rn23 rn24 rn25 rn26 rn27 rn28
  rn29 rn30 rn31 rn32 rn33 rn34 rn35 rn36 rn37 rn38 rn39 rn40 rn41 rn42 gt1 gt3 gp1 gp2 gp3 gp4 gp5
  gp6 gp7 gp8 gp9 gp10 gp11 gp12 gp13 gp14 gp15 gp16 gp17 gp18 gp19 gp20 gp21 gp22 gp23 gp24 gp25
  gp26 gp27 gp28 gp29 gp30 gp31 gp32 gp34 gp37 gp38 gp39 gp40 gp41 gp42 gp43 gp44 gp45 gp46 gp47
  gp48 gp49 gp50 gp51 gp52 gp53 gp54 gp55 gp56 gp57 gp58 gp59 gp60 gp61 gp62 gp63 gp64 gp65 gp66
  gp67 gp68 gp70 gp73 gp74 gp75 gp76 gp77 gp78 gp79 gp80 gs1 gs2 gs3 gs4 gs5 gs6 gs7 gs8 gs9 gs10
  gs11 gs12 hd9 gt2 gt4 gt5 gp33 gp35 gp36 gp69 gp71 gp72 Ehd1 Ehd2 Ehd3 Ehd4 Ehd5 Ehd6 Ehd7 Ehd8
  Ehd9 Ehd10 Ehd11 Ehd12 Ehd13 Ehd14 Ehd15 Ehd16 Elm1 Elm2 Elm3 Elm4 Elm5 Elm6 Elm7 Elm8 Elm9 Elm10
  Elm11 Elm12 Elm13 Elm14 Elm15 Elv1 Elv2 Elv3 Elv4 Elv5 Elv6 Elv7 Elv8 Elv9 Elv10 Elv11 Elv12
  Elv13 Elv14 Elv15 Elv16 Elv17 Elv18 Elv19 Elv20 Elv21 Elv22 Elv23 Elv24 Elv25 Elv26 Elv27 Elv28
  Elv29 Elv30 Elv31 Elv32 Elv33 Elv34 Elv35 Elv36 Elv37 Elv38 Elv39 Elv40 Elv41 Elv42 Elv43 Elv44
  Elv45 Elv46 Elv47 Elv48 Elv49 Elv50 Ehs1 Ehs2 Ehs3 Ehs4 Ehs5 Ehs6 Ern1 Ern2 Ern3 Ern4 Ern5 Ern6
  Ern7 Ern8 Ern9 Ern10 Ern11 Ern12 Ern13 Ern14 Ern15 Ern16 Ern17 Ern18 Ern19 Ern20 Ern21 Ern22
  Ern23 Ern24 Ern25 Ern26 Ern27 Ern28 Ern29 Ern30 Ern31 Ern32 Ern33 Ern34 Ern35 Ern36 Ern37 Ern38
  Ern39 Ern40 Ern41 Ern42 Egt1 Egt2 Egt3 Egt4 Egt5 Egp1 Egp2 Egp3 Egp4 Egp5 Egp6 Egp7 Egp8 Egp9
  Egp10 Egp11 Egp12 Egp13 Egp14 Egp15 Egp16 Egp17 Egp18 Egp19 Egp20 Egp21 Egp22 Egp23 Egp24 Egp25
  Egp26 Egp27 Egp28 Egp29 Egp30 Egp31 Egp32 Egp33 Egp34 Egp35 Egp36 Egp37 Egp38 Egp39 Egp40 Egp41
  Egp42 Egp43 Egp44 Egp45 Egp46 Egp47 Egp48 Egp49 Egp50 Egp51 Egp52 Egp53 Egp54 Egp55 Egp56 Egp57
  Egp58 Egp59 Egp60 Egp61 Egp62 Egp63 Egp64 Egp65 Egp66 Egp67 Egp68 Egp69 Egp70 Egp71 Egp72 Egp73
  Egp74 Egp75 Egp76 Egp77 Egp78 Egp79 Egp80 Egs1 Egs2 Egs3 Egs4 Egs5 Egs6 Egs7 Egs8 Egs9 Egs10
  Egs11 Egs12).
Qed.

Lemma width4_lane : gs9 = nth 0 (gadd 3 [x0; x1; x2; x3] [y0; y1; y2; y3]) 0.
Proof. rewrite <- sub4_lane. reflexivity. Qed.

Lemma radius4_lane :
  forall h r : R, r = mul_up gs9 h ->
  r = mul_up (nth 0 (gadd 3 [x0; x1; x2; x3] [y0; y1; y2; y3]) 0) h.
Proof. intros h r E. rewrite <- width4_lane. exact E. Qed.

End SumKernels.

(** * One operation of a listing: the IEEE value and the real model's *)

Section Ops.
Context {prec emax : Z}.
Context {prec_gt_0_ : Prec_gt_0 prec}.
Context {prec_lt_emax_ : BinarySingleNaN.Prec_lt_emax prec emax}.

Notation float := (binary_float prec emax).
Notation nan_of := {x : float | is_nan prec emax x = true}.
Notation emin := (3 - emax - prec)%Z.
Notation add_up := (Upward2RealSum.add_up emin prec).
Notation sub_up := (Upward2RealSum.sub_up emin prec).
Notation xv := (@xval prec emax).

Lemma g_fin_xval : forall a : float, finite a -> xv a = XFin (val a).
Proof. exact (upward_xval_finite prec emax). Qed.

Lemma g_add {nan_plus : float -> float -> nan_of} :
  forall v a b : float, v = IeeeUpwardOperations.add_ru prec emax nan_plus a b ->
  finite a -> finite b -> Rabs (add_up (val a) (val b)) < bpow radix2 emax ->
  finite v /\ val v = add_up (val a) (val b).
Proof.
intros v a b -> Fa Fb I. apply (upward_xval_real prec emax).
exact (bu_add_ru_in prec emax nan_plus a b Fa Fb I).
Qed.

Lemma g_sub {nan_minus : float -> float -> nan_of} :
  forall v a b : float, v = IeeeUpwardOperations.sub_ru prec emax nan_minus a b ->
  finite a -> finite b -> Rabs (sub_up (val a) (val b)) < bpow radix2 emax ->
  finite v /\ val v = sub_up (val a) (val b).
Proof.
intros v a b -> Fa Fb I. apply (upward_xval_real prec emax).
exact (bu_sub_ru_in prec emax nan_minus a b Fa Fb I).
Qed.

Lemma g_min (m : float -> float -> float) (m_ok : IeeeUpwardOperations.min_nl_ok prec emax m) :
  forall v a b : float, v = m a b -> finite a -> finite b ->
  finite v /\ val v = Rmin (val a) (val b).
Proof.
intros v a b -> Fa Fb. apply (upward_xval_real prec emax).
rewrite (min_nl_xval prec emax m m_ok a b (fun N => upward_nan_finite prec emax a N Fa)
           (fun N => upward_nan_finite prec emax b N Fb)).
rewrite (g_fin_xval a Fa), (g_fin_xval b Fb). apply bu_xmin_fin.
Qed.

Lemma g_max (m : float -> float -> float) (m_ok : IeeeUpwardOperations.max_nl_ok prec emax m) :
  forall v a b : float, v = m a b -> finite a -> finite b ->
  finite v /\ val v = Rmax (val a) (val b).
Proof.
intros v a b -> Fa Fb. apply (upward_xval_real prec emax).
rewrite (max_nl_xval prec emax m m_ok a b (fun N => upward_nan_finite prec emax a N Fa)
           (fun N => upward_nan_finite prec emax b N Fb)).
rewrite (g_fin_xval a Fa), (g_fin_xval b Fb). apply bu_xmax_fin.
Qed.

Lemma g_abs {nan_abs : float -> nan_of} :
  forall v a : float, v = IeeeOperations.abs prec emax nan_abs a -> finite a ->
  finite v /\ val v = Rabs (val a).
Proof.
intros v a -> Fa. apply (upward_xval_real prec emax).
rewrite (xval_abs prec emax nan_abs a), (g_fin_xval a Fa). reflexivity.
Qed.

Lemma g_le : forall (v : bool) (a b : float), v = IeeeOperations.le prec emax a b ->
  finite a -> finite b -> v = Rle_bool (val a) (val b).
Proof.
intros v a b -> Fa Fb. rewrite (le_xval prec emax), (g_fin_xval a Fa), (g_fin_xval b Fb).
reflexivity.
Qed.

Lemma g_lt : forall (v : bool) (a b : float), v = IeeeOperations.lt prec emax a b ->
  finite a -> finite b -> v = Rlt_bool (val a) (val b).
Proof.
intros v a b -> Fa Fb. rewrite (lt_xval prec emax), (g_fin_xval a Fa), (g_fin_xval b Fb).
reflexivity.
Qed.

Lemma g_eq : forall (v : bool) (a b : float), v = IeeeOperations.eq prec emax a b ->
  finite a -> finite b -> v = Req_bool (val a) (val b).
Proof.
intros v a b -> Fa Fb. rewrite (eq_xval prec emax), (g_fin_xval a Fa), (g_fin_xval b Fb).
reflexivity.
Qed.

Lemma g_sel : forall (v : float) (m : bool) (a b : float), v = (if m then a else b) ->
  finite a -> finite b -> finite v /\ val v = (if m then val a else val b).
Proof. intros v [|] a b -> Fa Fb; split; assumption || reflexivity. Qed.

Lemma g_sel0 : forall (v : float) (m : bool) (a : float),
  v = (if m then a else IeeeOperations.pzero prec emax) ->
  finite a -> finite v /\ val v = (if m then val a else 0).
Proof. intros v [|] a -> Fa; split; try assumption; reflexivity. Qed.

Lemma g_sel0l : forall (v : float) (m : bool) (b : float),
  v = (if m then IeeeOperations.pzero prec emax else b) ->
  finite b -> finite v /\ val v = (if m then 0 else val b).
Proof. intros v [|] b -> Fb; split; try assumption; reflexivity. Qed.

(* The specials' test on a finite head: it is not +infinity. *)
Lemma g_eq_pinf : forall a : float, finite a ->
  IeeeOperations.eq prec emax a (IeeeOperations.pinf prec emax) = false.
Proof. intros a Fa. rewrite (eq_xval prec emax), (g_fin_xval a Fa). reflexivity. Qed.

End Ops.

(* The range of an operation that rounds, for g_bridge_all: this hook, none by default (a proof
   redefines it with Ltac g_range_hook ::= ...). *)
Ltac g_range_hook := fail.

(* The steps of g_bridge_all, one per kind of statement: E the statement's equation, Fa and Fb
   the operands' finiteness, F, V and B the names of the facts added. *)
Ltac g_add_t E Fa Fb F V := destruct (g_add _ _ _ E Fa Fb ltac:(g_range_hook)) as [F V].
Ltac g_sub_t E Fa Fb F V := destruct (g_sub _ _ _ E Fa Fb ltac:(g_range_hook)) as [F V].
Ltac g_min_t H E Fa Fb F V := destruct (g_min _ H _ _ _ E Fa Fb) as [F V].
Ltac g_max_t H E Fa Fb F V := destruct (g_max _ H _ _ _ E Fa Fb) as [F V].
Ltac g_abs_t E Fa F V := destruct (g_abs _ _ E Fa) as [F V].
Ltac g_sel_t E Fa Fb F V := destruct (g_sel _ _ _ _ E Fa Fb) as [F V].
Ltac g_sel0_t E Fa F V := destruct (g_sel0 _ _ _ E Fa) as [F V].
Ltac g_sel0l_t E Fb F V := destruct (g_sel0l _ _ _ E Fb) as [F V].
Ltac g_le_t E Fa Fb B := pose proof (g_le _ _ _ E Fa Fb) as B.
Ltac g_lt_t E Fa Fb B := pose proof (g_lt _ _ _ E Fa Fb) as B.
Ltac g_eq_t E Fa Fb B := pose proof (g_eq _ _ _ E Fa Fb) as B.
Ltac g_eq_pinf_t E Fa B := pose proof (eq_trans E (g_eq_pinf _ Fa)) as B.

From Ltac2 Require Import Ltac2.

(* The finiteness of an operand: the fact F<a> of a named value, by computation for a constant. *)
Ltac2 g_fin (c : constr) : constr :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.Var id =>
      Control.hyp (Option.get (Ident.of_string (String.app "F" (Ident.to_string id))))
  | _ => '(@eq_refl bool true : finite $c)
  end.

Ltac2 g_name (pre : string) (c : constr) : Ltac1.t :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.Var id =>
      Ltac1.of_ident (Option.get (Ident.of_string (String.app pre (Ident.to_string id))))
  | _ => Control.zero Not_found
  end.

Ltac2 g_run (t : Ltac1.t) (args : Ltac1.t list) : unit := Ltac1.apply t args Ltac1.run.

(* One equation of a walked listing, E : v = op ..., read through the lemma of its operation when
   its operands are finite: adds F<v> : finite v and V<v> : val v = ... for a number, B<v> : v = ...
   for a test. Hmin and Hmax are the facts min_nl_ok and max_nl_ok of the listing's minimum and
   maximum. Fails on a statement it does not read. *)
Ltac2 g_bridge (hmin : constr) (hmax : constr) (e : ident) : unit :=
  let h := Control.hyp e in
  let i := Ltac1.of_constr h in
  let c x := Ltac1.of_constr (g_fin x) in
  let fmin := lazy_match! Constr.type hmin with IeeeUpwardOperations.min_nl_ok _ _ ?f => f end in
  let fmax := lazy_match! Constr.type hmax with IeeeUpwardOperations.max_nl_ok _ _ ?f => f end in
  lazy_match! Constr.type h with
  | ?v = IeeeUpwardOperations.add_ru _ _ _ ?a ?b =>
      g_run ltac1val:(g_add_t) [i; c a; c b; g_name "F" v; g_name "V" v]
  | ?v = IeeeUpwardOperations.sub_ru _ _ _ ?a ?b =>
      g_run ltac1val:(g_sub_t) [i; c a; c b; g_name "F" v; g_name "V" v]
  | ?v = IeeeOperations.abs _ _ _ ?a =>
      g_run ltac1val:(g_abs_t) [i; c a; g_name "F" v; g_name "V" v]
  | ?v = IeeeOperations.le _ _ ?a ?b =>
      g_run ltac1val:(g_le_t) [i; c a; c b; g_name "B" v]
  | ?v = IeeeOperations.lt _ _ ?a ?b =>
      g_run ltac1val:(g_lt_t) [i; c a; c b; g_name "B" v]
  | ?v = IeeeOperations.eq _ _ ?a (IeeeOperations.pinf _ _) =>
      g_run ltac1val:(g_eq_pinf_t) [i; c a; g_name "B" v]
  | ?v = IeeeOperations.eq _ _ ?a ?b =>
      g_run ltac1val:(g_eq_t) [i; c a; c b; g_name "B" v]
  | ?v = (if _ then ?a else IeeeOperations.pzero _ _) =>
      g_run ltac1val:(g_sel0_t) [i; c a; g_name "F" v; g_name "V" v]
  | ?v = (if _ then IeeeOperations.pzero _ _ else ?b) =>
      g_run ltac1val:(g_sel0l_t) [i; c b; g_name "F" v; g_name "V" v]
  | ?v = (if _ then ?a else ?b) =>
      g_run ltac1val:(g_sel_t) [i; c a; c b; g_name "F" v; g_name "V" v]
  | ?v = ?f ?a ?b =>
      if Constr.equal f fmin then
        g_run ltac1val:(g_min_t) [Ltac1.of_constr hmin; i; c a; c b; g_name "F" v; g_name "V" v]
      else if Constr.equal f fmax then
        g_run ltac1val:(g_max_t) [Ltac1.of_constr hmax; i; c a; c b; g_name "F" v; g_name "V" v]
      else Control.zero Not_found
  end.

(* Every equation of the context, oldest first; a statement that is not read (an operand not
   finite, an operation of no lemma here) is left as it is. *)
Ltac2 g_bridge_all (hmin : constr) (hmax : constr) : unit :=
  List.iter (fun (e, _, _) => Control.plus (fun () => g_bridge hmin hmax e) (fun _ => ()))
    (Control.hyps ()).

Ltac g_bridge_all Hmin Hmax :=
  let f := ltac2:(hmin hmax |-
    g_bridge_all (Option.get (Ltac1.to_constr hmin)) (Option.get (Ltac1.to_constr hmax))) in
  f Hmin Hmax.

Set Default Proof Mode "Classic".
