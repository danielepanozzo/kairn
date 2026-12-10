(* The lanes of the generated four-limb sums in the IEEE model, on all values
   (docs/developer/design/upward-k.md, "The IEEE layer at four limbs").

   Each generated function is walked (UletWalk.v: its statements become named values with their
   equations), and the lane lemmas of IeeeUpward4SumLane.v are applied to the walked names, once
   per lane: upward_add_4_lanes, upward_sub_4_lanes (the listing of the sum on the lanes of y
   exchanged) and upward_add_num_4_lanes. The statements' theorems are in IeeeUpward4Sum.v. *)
From Stdlib Require Import Reals ZArith List Bool.
From Flocq Require Import Core Binary.
From Kairn Require Import IeeeVocabulary IeeeIntervalVocabulary IeeeUpwardVocabulary IeeeUpwardVocabularyK.
From Kairn Require Import Ulet UletWalk IeeeUpward4SumLane.
From Kairn Require IeeeOperations IeeeUpwardOperations.
From Kairn.Gen Require Upward4Model.
Import ListNotations.
Open Scope R_scope.

(** * The lanes of the generated functions *)

Section Lanes.
Variable prec emax : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.
Context {prec_lt_emax_ : BinarySingleNaN.Prec_lt_emax prec emax}.

Notation float := (binary_float prec emax).
Notation nan_of := {x : float | is_nan prec emax x = true}.
Variable nan_plus nan_minus : float -> float -> nan_of.
Variable nan_abs : float -> nan_of.
Variable min_nl max_nl : float -> float -> float.
Hypothesis min_ok : IeeeUpwardOperations.min_nl_ok prec emax min_nl.
Hypothesis max_ok : IeeeUpwardOperations.max_nl_ok prec emax max_nl.
Local Set Default Proof Using "All".

(* What add4_lane_ieee says of one lane: operands (x, y), result z. *)
Definition lane_add (x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3 : float) : Prop :=
  (nan x0 \/ nan y0 -> nan z0 /\ zero z1 /\ zero z2 /\ zero z3) /\
  (upward_bound_k [x0; x1; x2; x3] -> upward_bound_k [y0; y1; y2; y3] ->
   upward_bound_k [z0; z1; z2; z3] /\
   xle (xadd (xval_k [x0; x1; x2; x3]) (xval_k [y0; y1; y2; y3])) (xval_k [z0; z1; z2; z3]) = true).

Lemma upward_add_4_lanes :
  forall (xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 yu0 yu1 yu2 yu3 yn0 yn1 yn2 yn3 : float) r,
  Upward4Model.upward_add_4 prec emax nan_plus nan_minus nan_abs min_nl max_nl
    xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 yu0 yu1 yu2 yu3 yn0 yn1 yn2 yn3 = r ->
  let '(zu0, zu1, zu2, zu3, zn0, zn1, zn2, zn3) := r in
  lane_add xu0 xu1 xu2 xu3 yu0 yu1 yu2 yu3 zu0 zu1 zu2 zu3 /\
  lane_add xn0 xn1 xn2 xn3 yn0 yn1 yn2 yn3 zn0 zn1 zn2 zn3.
Proof.
intros xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 yu0 yu1 yu2 yu3 yn0 yn1 yn2 yn3 r.
cbv beta delta [Upward4Model.upward_add_4].
walk_ulet.
intros <-. cbv beta iota.
split.
(* add lane u *)
exact (add4_lane_ieee prec emax nan_plus nan_minus nan_abs min_nl max_nl min_ok max_ok xu0 xu1
xu2 xu3 yu0 yu1 yu2 yu3 hd1u hd2u hd3u hd4u hd5u hd6u hd7u hd8u hd10u hd11u hd12u hd13u hd14u
hd15u hd16u lm1u lm2u lm3u lm4u lm5u lm6u lm7u lm8u lm9u lm10u lm11u lm12u lm13u lm14u lm15u
lv1u lv2u lv3u lv4u lv5u lv6u lv7u lv8u lv9u lv10u lv11u lv12u lv13u lv14u lv15u lv16u lv17u
lv18u lv19u lv20u lv21u lv22u lv23u lv24u lv25u lv26u lv27u lv28u lv29u lv30u lv31u lv32u lv33u
lv34u lv35u lv36u lv37u lv38u lv39u lv40u lv41u lv42u lv43u lv44u lv45u lv46u lv47u lv48u lv49u
lv50u hs1u hs2u hs3u hs4u hs5u hs6u rn1u rn2u rn3u rn4u rn5u rn6u rn7u rn8u rn9u rn10u rn11u
rn12u rn13u rn14u rn15u rn16u rn17u rn18u rn19u rn20u rn21u rn22u rn23u rn24u rn25u rn26u rn27u
rn28u rn29u rn30u rn31u rn32u rn33u rn34u rn35u rn36u rn37u rn38u rn39u rn40u rn41u rn42u gt1u
gt3u gp1u gp2u gp3u gp4u gp5u gp6u gp7u gp8u gp9u gp10u gp11u gp12u gp13u gp14u gp15u gp16u
gp17u gp18u gp19u gp20u gp21u gp22u gp23u gp24u gp25u gp26u gp27u gp28u gp29u gp30u gp31u gp32u
gp34u gp37u gp38u gp39u gp40u gp41u gp42u gp43u gp44u gp45u gp46u gp47u gp48u gp49u gp50u gp51u
gp52u gp53u gp54u gp55u gp56u gp57u gp58u gp59u gp60u gp61u gp62u gp63u gp64u gp65u gp66u gp67u
gp68u gp70u gp73u gp74u gp75u gp76u gp77u gp78u gp79u gp80u gs1u gs2u gs3u gs4u gs5u gs6u gs7u
gs8u gs9u gs10u gs11u gs12u hd9u gt2u gt4u gt5u gp33u gp35u gp36u gp69u gp71u gp72u gs13u gs14u
gs15u gs16u zu0 cl1u zu1 zu2 zu3 gt6 sp1u cl2u cl3u Ehd1u Ehd2u Ehd3u Ehd4u Ehd5u Ehd6u Ehd7u
Ehd8u Ehd9u Ehd10u Ehd11u Ehd12u Ehd13u Ehd14u Ehd15u Ehd16u Elm1u Elm2u Elm3u Elm4u Elm5u Elm6u
Elm7u Elm8u Elm9u Elm10u Elm11u Elm12u Elm13u Elm14u Elm15u Elv1u Elv2u Elv3u Elv4u Elv5u Elv6u
Elv7u Elv8u Elv9u Elv10u Elv11u Elv12u Elv13u Elv14u Elv15u Elv16u Elv17u Elv18u Elv19u Elv20u
Elv21u Elv22u Elv23u Elv24u Elv25u Elv26u Elv27u Elv28u Elv29u Elv30u Elv31u Elv32u Elv33u
Elv34u Elv35u Elv36u Elv37u Elv38u Elv39u Elv40u Elv41u Elv42u Elv43u Elv44u Elv45u Elv46u
Elv47u Elv48u Elv49u Elv50u Ehs1u Ehs2u Ehs3u Ehs4u Ehs5u Ehs6u Ern1u Ern2u Ern3u Ern4u Ern5u
Ern6u Ern7u Ern8u Ern9u Ern10u Ern11u Ern12u Ern13u Ern14u Ern15u Ern16u Ern17u Ern18u Ern19u
Ern20u Ern21u Ern22u Ern23u Ern24u Ern25u Ern26u Ern27u Ern28u Ern29u Ern30u Ern31u Ern32u
Ern33u Ern34u Ern35u Ern36u Ern37u Ern38u Ern39u Ern40u Ern41u Ern42u Egt1u Egt2u Egt3u Egt4u
Egt5u Egp1u Egp2u Egp3u Egp4u Egp5u Egp6u Egp7u Egp8u Egp9u Egp10u Egp11u Egp12u Egp13u Egp14u
Egp15u Egp16u Egp17u Egp18u Egp19u Egp20u Egp21u Egp22u Egp23u Egp24u Egp25u Egp26u Egp27u
Egp28u Egp29u Egp30u Egp31u Egp32u Egp33u Egp34u Egp35u Egp36u Egp37u Egp38u Egp39u Egp40u
Egp41u Egp42u Egp43u Egp44u Egp45u Egp46u Egp47u Egp48u Egp49u Egp50u Egp51u Egp52u Egp53u
Egp54u Egp55u Egp56u Egp57u Egp58u Egp59u Egp60u Egp61u Egp62u Egp63u Egp64u Egp65u Egp66u
Egp67u Egp68u Egp69u Egp70u Egp71u Egp72u Egp73u Egp74u Egp75u Egp76u Egp77u Egp78u Egp79u
Egp80u Egs1u Egs2u Egs3u Egs4u Egs5u Egs6u Egs7u Egs8u Egs9u Egs10u Egs11u Egs12u (fun H =>
proj1 (andb_prop _ _ (eq_trans (eq_sym Egt6) H))) Egs13u Egs14u Egs15u Egs16u Esp1u Ezu0 Ecl1u
Ecl2u Ecl3u Ezu1 Ezu2 Ezu3).
(* add lane n *)
exact (add4_lane_ieee prec emax nan_plus nan_minus nan_abs min_nl max_nl min_ok max_ok xn0 xn1
xn2 xn3 yn0 yn1 yn2 yn3 hd1n hd2n hd3n hd4n hd5n hd6n hd7n hd8n hd10n hd11n hd12n hd13n hd14n
hd15n hd16n lm1n lm2n lm3n lm4n lm5n lm6n lm7n lm8n lm9n lm10n lm11n lm12n lm13n lm14n lm15n
lv1n lv2n lv3n lv4n lv5n lv6n lv7n lv8n lv9n lv10n lv11n lv12n lv13n lv14n lv15n lv16n lv17n
lv18n lv19n lv20n lv21n lv22n lv23n lv24n lv25n lv26n lv27n lv28n lv29n lv30n lv31n lv32n lv33n
lv34n lv35n lv36n lv37n lv38n lv39n lv40n lv41n lv42n lv43n lv44n lv45n lv46n lv47n lv48n lv49n
lv50n hs1n hs2n hs3n hs4n hs5n hs6n rn1n rn2n rn3n rn4n rn5n rn6n rn7n rn8n rn9n rn10n rn11n
rn12n rn13n rn14n rn15n rn16n rn17n rn18n rn19n rn20n rn21n rn22n rn23n rn24n rn25n rn26n rn27n
rn28n rn29n rn30n rn31n rn32n rn33n rn34n rn35n rn36n rn37n rn38n rn39n rn40n rn41n rn42n gt1n
gt3n gp1n gp2n gp3n gp4n gp5n gp6n gp7n gp8n gp9n gp10n gp11n gp12n gp13n gp14n gp15n gp16n
gp17n gp18n gp19n gp20n gp21n gp22n gp23n gp24n gp25n gp26n gp27n gp28n gp29n gp30n gp31n gp32n
gp34n gp37n gp38n gp39n gp40n gp41n gp42n gp43n gp44n gp45n gp46n gp47n gp48n gp49n gp50n gp51n
gp52n gp53n gp54n gp55n gp56n gp57n gp58n gp59n gp60n gp61n gp62n gp63n gp64n gp65n gp66n gp67n
gp68n gp70n gp73n gp74n gp75n gp76n gp77n gp78n gp79n gp80n gs1n gs2n gs3n gs4n gs5n gs6n gs7n
gs8n gs9n gs10n gs11n gs12n hd9n gt2n gt4n gt5n gp33n gp35n gp36n gp69n gp71n gp72n gs13n gs14n
gs15n gs16n zn0 cl1n zn1 zn2 zn3 gt6 sp1n cl2n cl3n Ehd1n Ehd2n Ehd3n Ehd4n Ehd5n Ehd6n Ehd7n
Ehd8n Ehd9n Ehd10n Ehd11n Ehd12n Ehd13n Ehd14n Ehd15n Ehd16n Elm1n Elm2n Elm3n Elm4n Elm5n Elm6n
Elm7n Elm8n Elm9n Elm10n Elm11n Elm12n Elm13n Elm14n Elm15n Elv1n Elv2n Elv3n Elv4n Elv5n Elv6n
Elv7n Elv8n Elv9n Elv10n Elv11n Elv12n Elv13n Elv14n Elv15n Elv16n Elv17n Elv18n Elv19n Elv20n
Elv21n Elv22n Elv23n Elv24n Elv25n Elv26n Elv27n Elv28n Elv29n Elv30n Elv31n Elv32n Elv33n
Elv34n Elv35n Elv36n Elv37n Elv38n Elv39n Elv40n Elv41n Elv42n Elv43n Elv44n Elv45n Elv46n
Elv47n Elv48n Elv49n Elv50n Ehs1n Ehs2n Ehs3n Ehs4n Ehs5n Ehs6n Ern1n Ern2n Ern3n Ern4n Ern5n
Ern6n Ern7n Ern8n Ern9n Ern10n Ern11n Ern12n Ern13n Ern14n Ern15n Ern16n Ern17n Ern18n Ern19n
Ern20n Ern21n Ern22n Ern23n Ern24n Ern25n Ern26n Ern27n Ern28n Ern29n Ern30n Ern31n Ern32n
Ern33n Ern34n Ern35n Ern36n Ern37n Ern38n Ern39n Ern40n Ern41n Ern42n Egt1n Egt2n Egt3n Egt4n
Egt5n Egp1n Egp2n Egp3n Egp4n Egp5n Egp6n Egp7n Egp8n Egp9n Egp10n Egp11n Egp12n Egp13n Egp14n
Egp15n Egp16n Egp17n Egp18n Egp19n Egp20n Egp21n Egp22n Egp23n Egp24n Egp25n Egp26n Egp27n
Egp28n Egp29n Egp30n Egp31n Egp32n Egp33n Egp34n Egp35n Egp36n Egp37n Egp38n Egp39n Egp40n
Egp41n Egp42n Egp43n Egp44n Egp45n Egp46n Egp47n Egp48n Egp49n Egp50n Egp51n Egp52n Egp53n
Egp54n Egp55n Egp56n Egp57n Egp58n Egp59n Egp60n Egp61n Egp62n Egp63n Egp64n Egp65n Egp66n
Egp67n Egp68n Egp69n Egp70n Egp71n Egp72n Egp73n Egp74n Egp75n Egp76n Egp77n Egp78n Egp79n
Egp80n Egs1n Egs2n Egs3n Egs4n Egs5n Egs6n Egs7n Egs8n Egs9n Egs10n Egs11n Egs12n (fun H =>
proj2 (andb_prop _ _ (eq_trans (eq_sym Egt6) H))) Egs13n Egs14n Egs15n Egs16n Esp1n Ezn0 Ecl1n
Ecl2n Ecl3n Ezn1 Ezn2 Ezn3).
Qed.

(* The difference: the listing of the sum on the lanes of y exchanged (gen/kairn_gen/upward_k.py
   prints both from one network), lane u on (xu, yn) and lane n on (xn, yu). It is walked on its
   own: deciding upward_sub_4 = upward_add_4 by conversion unfolds the chains' ulet and does
   not finish. *)
Lemma upward_sub_4_lanes :
  forall (xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 yu0 yu1 yu2 yu3 yn0 yn1 yn2 yn3 : float) r,
  Upward4Model.upward_sub_4 prec emax nan_plus nan_minus nan_abs min_nl max_nl
    xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 yu0 yu1 yu2 yu3 yn0 yn1 yn2 yn3 = r ->
  let '(zu0, zu1, zu2, zu3, zn0, zn1, zn2, zn3) := r in
  lane_add xu0 xu1 xu2 xu3 yn0 yn1 yn2 yn3 zu0 zu1 zu2 zu3 /\
  lane_add xn0 xn1 xn2 xn3 yu0 yu1 yu2 yu3 zn0 zn1 zn2 zn3.
Proof.
intros xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 yu0 yu1 yu2 yu3 yn0 yn1 yn2 yn3 r.
cbv beta delta [Upward4Model.upward_sub_4].
walk_ulet.
intros <-. cbv beta iota.
split.
(* sub lane u *)
exact (add4_lane_ieee prec emax nan_plus nan_minus nan_abs min_nl max_nl min_ok max_ok xu0 xu1
xu2 xu3 yn0 yn1 yn2 yn3 hd1u hd2u hd3u hd4u hd5u hd6u hd7u hd8u hd10u hd11u hd12u hd13u hd14u
hd15u hd16u lm1u lm2u lm3u lm4u lm5u lm6u lm7u lm8u lm9u lm10u lm11u lm12u lm13u lm14u lm15u
lv1u lv2u lv3u lv4u lv5u lv6u lv7u lv8u lv9u lv10u lv11u lv12u lv13u lv14u lv15u lv16u lv17u
lv18u lv19u lv20u lv21u lv22u lv23u lv24u lv25u lv26u lv27u lv28u lv29u lv30u lv31u lv32u lv33u
lv34u lv35u lv36u lv37u lv38u lv39u lv40u lv41u lv42u lv43u lv44u lv45u lv46u lv47u lv48u lv49u
lv50u hs1u hs2u hs3u hs4u hs5u hs6u rn1u rn2u rn3u rn4u rn5u rn6u rn7u rn8u rn9u rn10u rn11u
rn12u rn13u rn14u rn15u rn16u rn17u rn18u rn19u rn20u rn21u rn22u rn23u rn24u rn25u rn26u rn27u
rn28u rn29u rn30u rn31u rn32u rn33u rn34u rn35u rn36u rn37u rn38u rn39u rn40u rn41u rn42u gt1u
gt3u gp1u gp2u gp3u gp4u gp5u gp6u gp7u gp8u gp9u gp10u gp11u gp12u gp13u gp14u gp15u gp16u
gp17u gp18u gp19u gp20u gp21u gp22u gp23u gp24u gp25u gp26u gp27u gp28u gp29u gp30u gp31u gp32u
gp34u gp37u gp38u gp39u gp40u gp41u gp42u gp43u gp44u gp45u gp46u gp47u gp48u gp49u gp50u gp51u
gp52u gp53u gp54u gp55u gp56u gp57u gp58u gp59u gp60u gp61u gp62u gp63u gp64u gp65u gp66u gp67u
gp68u gp70u gp73u gp74u gp75u gp76u gp77u gp78u gp79u gp80u gs1u gs2u gs3u gs4u gs5u gs6u gs7u
gs8u gs9u gs10u gs11u gs12u hd9u gt2u gt4u gt5u gp33u gp35u gp36u gp69u gp71u gp72u gs13u gs14u
gs15u gs16u zu0 cl1u zu1 zu2 zu3 gt6 sp1u cl2u cl3u Ehd1u Ehd2u Ehd3u Ehd4u Ehd5u Ehd6u Ehd7u
Ehd8u Ehd9u Ehd10u Ehd11u Ehd12u Ehd13u Ehd14u Ehd15u Ehd16u Elm1u Elm2u Elm3u Elm4u Elm5u Elm6u
Elm7u Elm8u Elm9u Elm10u Elm11u Elm12u Elm13u Elm14u Elm15u Elv1u Elv2u Elv3u Elv4u Elv5u Elv6u
Elv7u Elv8u Elv9u Elv10u Elv11u Elv12u Elv13u Elv14u Elv15u Elv16u Elv17u Elv18u Elv19u Elv20u
Elv21u Elv22u Elv23u Elv24u Elv25u Elv26u Elv27u Elv28u Elv29u Elv30u Elv31u Elv32u Elv33u
Elv34u Elv35u Elv36u Elv37u Elv38u Elv39u Elv40u Elv41u Elv42u Elv43u Elv44u Elv45u Elv46u
Elv47u Elv48u Elv49u Elv50u Ehs1u Ehs2u Ehs3u Ehs4u Ehs5u Ehs6u Ern1u Ern2u Ern3u Ern4u Ern5u
Ern6u Ern7u Ern8u Ern9u Ern10u Ern11u Ern12u Ern13u Ern14u Ern15u Ern16u Ern17u Ern18u Ern19u
Ern20u Ern21u Ern22u Ern23u Ern24u Ern25u Ern26u Ern27u Ern28u Ern29u Ern30u Ern31u Ern32u
Ern33u Ern34u Ern35u Ern36u Ern37u Ern38u Ern39u Ern40u Ern41u Ern42u Egt1u Egt2u Egt3u Egt4u
Egt5u Egp1u Egp2u Egp3u Egp4u Egp5u Egp6u Egp7u Egp8u Egp9u Egp10u Egp11u Egp12u Egp13u Egp14u
Egp15u Egp16u Egp17u Egp18u Egp19u Egp20u Egp21u Egp22u Egp23u Egp24u Egp25u Egp26u Egp27u
Egp28u Egp29u Egp30u Egp31u Egp32u Egp33u Egp34u Egp35u Egp36u Egp37u Egp38u Egp39u Egp40u
Egp41u Egp42u Egp43u Egp44u Egp45u Egp46u Egp47u Egp48u Egp49u Egp50u Egp51u Egp52u Egp53u
Egp54u Egp55u Egp56u Egp57u Egp58u Egp59u Egp60u Egp61u Egp62u Egp63u Egp64u Egp65u Egp66u
Egp67u Egp68u Egp69u Egp70u Egp71u Egp72u Egp73u Egp74u Egp75u Egp76u Egp77u Egp78u Egp79u
Egp80u Egs1u Egs2u Egs3u Egs4u Egs5u Egs6u Egs7u Egs8u Egs9u Egs10u Egs11u Egs12u (fun H =>
proj1 (andb_prop _ _ (eq_trans (eq_sym Egt6) H))) Egs13u Egs14u Egs15u Egs16u Esp1u Ezu0 Ecl1u
Ecl2u Ecl3u Ezu1 Ezu2 Ezu3).
(* sub lane n *)
exact (add4_lane_ieee prec emax nan_plus nan_minus nan_abs min_nl max_nl min_ok max_ok xn0 xn1
xn2 xn3 yu0 yu1 yu2 yu3 hd1n hd2n hd3n hd4n hd5n hd6n hd7n hd8n hd10n hd11n hd12n hd13n hd14n
hd15n hd16n lm1n lm2n lm3n lm4n lm5n lm6n lm7n lm8n lm9n lm10n lm11n lm12n lm13n lm14n lm15n
lv1n lv2n lv3n lv4n lv5n lv6n lv7n lv8n lv9n lv10n lv11n lv12n lv13n lv14n lv15n lv16n lv17n
lv18n lv19n lv20n lv21n lv22n lv23n lv24n lv25n lv26n lv27n lv28n lv29n lv30n lv31n lv32n lv33n
lv34n lv35n lv36n lv37n lv38n lv39n lv40n lv41n lv42n lv43n lv44n lv45n lv46n lv47n lv48n lv49n
lv50n hs1n hs2n hs3n hs4n hs5n hs6n rn1n rn2n rn3n rn4n rn5n rn6n rn7n rn8n rn9n rn10n rn11n
rn12n rn13n rn14n rn15n rn16n rn17n rn18n rn19n rn20n rn21n rn22n rn23n rn24n rn25n rn26n rn27n
rn28n rn29n rn30n rn31n rn32n rn33n rn34n rn35n rn36n rn37n rn38n rn39n rn40n rn41n rn42n gt1n
gt3n gp1n gp2n gp3n gp4n gp5n gp6n gp7n gp8n gp9n gp10n gp11n gp12n gp13n gp14n gp15n gp16n
gp17n gp18n gp19n gp20n gp21n gp22n gp23n gp24n gp25n gp26n gp27n gp28n gp29n gp30n gp31n gp32n
gp34n gp37n gp38n gp39n gp40n gp41n gp42n gp43n gp44n gp45n gp46n gp47n gp48n gp49n gp50n gp51n
gp52n gp53n gp54n gp55n gp56n gp57n gp58n gp59n gp60n gp61n gp62n gp63n gp64n gp65n gp66n gp67n
gp68n gp70n gp73n gp74n gp75n gp76n gp77n gp78n gp79n gp80n gs1n gs2n gs3n gs4n gs5n gs6n gs7n
gs8n gs9n gs10n gs11n gs12n hd9n gt2n gt4n gt5n gp33n gp35n gp36n gp69n gp71n gp72n gs13n gs14n
gs15n gs16n zn0 cl1n zn1 zn2 zn3 gt6 sp1n cl2n cl3n Ehd1n Ehd2n Ehd3n Ehd4n Ehd5n Ehd6n Ehd7n
Ehd8n Ehd9n Ehd10n Ehd11n Ehd12n Ehd13n Ehd14n Ehd15n Ehd16n Elm1n Elm2n Elm3n Elm4n Elm5n Elm6n
Elm7n Elm8n Elm9n Elm10n Elm11n Elm12n Elm13n Elm14n Elm15n Elv1n Elv2n Elv3n Elv4n Elv5n Elv6n
Elv7n Elv8n Elv9n Elv10n Elv11n Elv12n Elv13n Elv14n Elv15n Elv16n Elv17n Elv18n Elv19n Elv20n
Elv21n Elv22n Elv23n Elv24n Elv25n Elv26n Elv27n Elv28n Elv29n Elv30n Elv31n Elv32n Elv33n
Elv34n Elv35n Elv36n Elv37n Elv38n Elv39n Elv40n Elv41n Elv42n Elv43n Elv44n Elv45n Elv46n
Elv47n Elv48n Elv49n Elv50n Ehs1n Ehs2n Ehs3n Ehs4n Ehs5n Ehs6n Ern1n Ern2n Ern3n Ern4n Ern5n
Ern6n Ern7n Ern8n Ern9n Ern10n Ern11n Ern12n Ern13n Ern14n Ern15n Ern16n Ern17n Ern18n Ern19n
Ern20n Ern21n Ern22n Ern23n Ern24n Ern25n Ern26n Ern27n Ern28n Ern29n Ern30n Ern31n Ern32n
Ern33n Ern34n Ern35n Ern36n Ern37n Ern38n Ern39n Ern40n Ern41n Ern42n Egt1n Egt2n Egt3n Egt4n
Egt5n Egp1n Egp2n Egp3n Egp4n Egp5n Egp6n Egp7n Egp8n Egp9n Egp10n Egp11n Egp12n Egp13n Egp14n
Egp15n Egp16n Egp17n Egp18n Egp19n Egp20n Egp21n Egp22n Egp23n Egp24n Egp25n Egp26n Egp27n
Egp28n Egp29n Egp30n Egp31n Egp32n Egp33n Egp34n Egp35n Egp36n Egp37n Egp38n Egp39n Egp40n
Egp41n Egp42n Egp43n Egp44n Egp45n Egp46n Egp47n Egp48n Egp49n Egp50n Egp51n Egp52n Egp53n
Egp54n Egp55n Egp56n Egp57n Egp58n Egp59n Egp60n Egp61n Egp62n Egp63n Egp64n Egp65n Egp66n
Egp67n Egp68n Egp69n Egp70n Egp71n Egp72n Egp73n Egp74n Egp75n Egp76n Egp77n Egp78n Egp79n
Egp80n Egs1n Egs2n Egs3n Egs4n Egs5n Egs6n Egs7n Egs8n Egs9n Egs10n Egs11n Egs12n (fun H =>
proj2 (andb_prop _ _ (eq_trans (eq_sym Egt6) H))) Egs13n Egs14n Egs15n Egs16n Esp1n Ezn0 Ecl1n
Ecl2n Ecl3n Ezn1 Ezn2 Ezn3).
Qed.

End Lanes.

Section LanesNum.
Variable prec emax : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.
Context {prec_lt_emax_ : BinarySingleNaN.Prec_lt_emax prec emax}.

Notation float := (binary_float prec emax).
Notation nan_of := {x : float | is_nan prec emax x = true}.
Variable nan_plus nan_minus : float -> float -> nan_of.
Variable nan_opp nan_abs : float -> nan_of.
Variable min_nl max_nl : float -> float -> float.
Hypothesis min_ok : IeeeUpwardOperations.min_nl_ok prec emax min_nl.
Hypothesis max_ok : IeeeUpwardOperations.max_nl_ok prec emax max_nl.
Local Set Default Proof Using "All".

Notation pinf := (IeeeOperations.pinf prec emax).

(* What add_num4_lane_ieee says of one lane: operand x, number tt, the select nf on a number
   that is not finite, result z. *)
Definition lane_num (x0 x1 x2 x3 tt z0 z1 z2 z3 : float) (nf : bool) : Prop :=
  (nan x0 -> nan z0 /\ zero z1 /\ zero z2 /\ zero z3) /\
  (nf = true -> upward_bound_k [x0; x1; x2; x3] -> z0 = pinf /\ zero z1 /\ zero z2 /\ zero z3) /\
  (nf = false -> finite tt -> upward_bound_k [x0; x1; x2; x3] ->
   upward_bound_k [z0; z1; z2; z3] /\
   xle (xadd (xval_k [x0; x1; x2; x3]) (xval tt)) (xval_k [z0; z1; z2; z3]) = true).

Lemma upward_add_num_4_lanes :
  forall (xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 t : float) r,
  Upward4Model.upward_add_num_4 prec emax nan_plus nan_minus nan_opp nan_abs min_nl max_nl
    xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 t = r ->
  let nf := negb (IeeeOperations.lt prec emax (IeeeOperations.abs prec emax nan_abs t) pinf) in
  let '(zu0, zu1, zu2, zu3, zn0, zn1, zn2, zn3) := r in
  lane_num xu0 xu1 xu2 xu3 t zu0 zu1 zu2 zu3 nf /\
  lane_num xn0 xn1 xn2 xn3 (IeeeOperations.neg prec emax nan_opp t) zn0 zn1 zn2 zn3 nf.
Proof.
intros xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 t r.
cbv beta delta [Upward4Model.upward_add_num_4].
walk_ulet.
intros <-. cbv beta iota zeta.
rewrite <- Enf1, <- Enf2, <- Enf3, <- Ett1n, <- Ett1u.
split.
(* add_num lane u *)
exact (add_num4_lane_ieee prec emax nan_plus nan_minus nan_abs min_nl max_nl min_ok max_ok xu0
xu1 xu2 xu3 tt1u hd1u hd2u hd3u hd4u hd5u hd6u hd7u hd8u hd10u hd11u hd12u hd13u hd14u hd15u
hd16u lv1u lv2u lv3u lv4u lv5u lv6u lv7u lv8u lv9u lv10u lv11u lv12u lv13u lv14u lv15u lv16u
lv17u lv18u lv19u lv20u lv21u lv22u lv23u lv24u lv25u lv26u lv27u lv28u lv29u lv30u lv31u lv32u
hs1u hs2u hs3u hs4u hs5u hs6u rn1u rn2u rn3u rn4u rn5u rn6u rn7u rn8u rn9u rn10u rn11u rn12u
rn13u rn14u rn15u rn16u rn17u rn18u rn19u rn20u rn21u rn22u rn23u rn24u rn25u rn26u rn27u rn28u
rn29u rn30u rn31u rn32u rn33u rn34u rn35u rn36u rn37u rn38u rn39u rn40u rn41u rn42u gt1u gt3u
gp1u gp2u gp3u gp4u gp5u gp6u gp7u gp8u gp9u gp10u gp11u gp12u gp13u gp14u gp15u gp16u gp17u
gp18u gp19u gp20u gp21u gp22u gp23u gp24u gp25u gp26u gp27u gp28u gp29u gp30u gp31u gp32u gp34u
gp37u gp38u gp39u gp40u gp41u gp42u gp43u gp44u gp45u gp46u gp47u gp48u gp49u gp50u gp51u gp52u
gp53u gp54u gp55u gp56u gp57u gp58u gp59u gp60u gp61u gp62u gp63u gp64u gp65u gp66u gp67u gp68u
gp70u gp73u gp74u gp75u gp76u gp77u gp78u gp79u gp80u gs1u gs2u gs3u gs4u gs5u gs6u gs7u gs8u
gs9u gs10u gs11u gs12u hd9u gt2u gt4u gt5u gp33u gp35u gp36u gp69u gp71u gp72u gs13u gs14u gs15u
gs16u sp2u cl1u cl4u cl5u cl6u nf4u zu0 zu1 zu2 zu3 gt6 sp1u cl2u cl3u nf3 Ehd1u Ehd2u Ehd3u
Ehd4u Ehd5u Ehd6u Ehd7u Ehd8u Ehd9u Ehd10u Ehd11u Ehd12u Ehd13u Ehd14u Ehd15u Ehd16u Elv1u Elv2u
Elv3u Elv4u Elv5u Elv6u Elv7u Elv8u Elv9u Elv10u Elv11u Elv12u Elv13u Elv14u Elv15u Elv16u
Elv17u Elv18u Elv19u Elv20u Elv21u Elv22u Elv23u Elv24u Elv25u Elv26u Elv27u Elv28u Elv29u
Elv30u Elv31u Elv32u Ehs1u Ehs2u Ehs3u Ehs4u Ehs5u Ehs6u Ern1u Ern2u Ern3u Ern4u Ern5u Ern6u
Ern7u Ern8u Ern9u Ern10u Ern11u Ern12u Ern13u Ern14u Ern15u Ern16u Ern17u Ern18u Ern19u Ern20u
Ern21u Ern22u Ern23u Ern24u Ern25u Ern26u Ern27u Ern28u Ern29u Ern30u Ern31u Ern32u Ern33u
Ern34u Ern35u Ern36u Ern37u Ern38u Ern39u Ern40u Ern41u Ern42u Egt1u Egt2u Egt3u Egt4u Egt5u
Egp1u Egp2u Egp3u Egp4u Egp5u Egp6u Egp7u Egp8u Egp9u Egp10u Egp11u Egp12u Egp13u Egp14u Egp15u
Egp16u Egp17u Egp18u Egp19u Egp20u Egp21u Egp22u Egp23u Egp24u Egp25u Egp26u Egp27u Egp28u
Egp29u Egp30u Egp31u Egp32u Egp33u Egp34u Egp35u Egp36u Egp37u Egp38u Egp39u Egp40u Egp41u
Egp42u Egp43u Egp44u Egp45u Egp46u Egp47u Egp48u Egp49u Egp50u Egp51u Egp52u Egp53u Egp54u
Egp55u Egp56u Egp57u Egp58u Egp59u Egp60u Egp61u Egp62u Egp63u Egp64u Egp65u Egp66u Egp67u
Egp68u Egp69u Egp70u Egp71u Egp72u Egp73u Egp74u Egp75u Egp76u Egp77u Egp78u Egp79u Egp80u Egs1u
Egs2u Egs3u Egs4u Egs5u Egs6u Egs7u Egs8u Egs9u Egs10u Egs11u Egs12u (fun H => proj1 (andb_prop
_ _ (eq_trans (eq_sym Egt6) H))) Egs13u Egs14u Egs15u Egs16u Esp1u Esp2u Ecl1u Ecl2u Ecl3u Ecl4u
Ecl5u Ecl6u Enf4u Ezu0 Ezu1 Ezu2 Ezu3).
(* add_num lane n *)
exact (add_num4_lane_ieee prec emax nan_plus nan_minus nan_abs min_nl max_nl min_ok max_ok xn0
xn1 xn2 xn3 tt1n hd1n hd2n hd3n hd4n hd5n hd6n hd7n hd8n hd10n hd11n hd12n hd13n hd14n hd15n
hd16n lv1n lv2n lv3n lv4n lv5n lv6n lv7n lv8n lv9n lv10n lv11n lv12n lv13n lv14n lv15n lv16n
lv17n lv18n lv19n lv20n lv21n lv22n lv23n lv24n lv25n lv26n lv27n lv28n lv29n lv30n lv31n lv32n
hs1n hs2n hs3n hs4n hs5n hs6n rn1n rn2n rn3n rn4n rn5n rn6n rn7n rn8n rn9n rn10n rn11n rn12n
rn13n rn14n rn15n rn16n rn17n rn18n rn19n rn20n rn21n rn22n rn23n rn24n rn25n rn26n rn27n rn28n
rn29n rn30n rn31n rn32n rn33n rn34n rn35n rn36n rn37n rn38n rn39n rn40n rn41n rn42n gt1n gt3n
gp1n gp2n gp3n gp4n gp5n gp6n gp7n gp8n gp9n gp10n gp11n gp12n gp13n gp14n gp15n gp16n gp17n
gp18n gp19n gp20n gp21n gp22n gp23n gp24n gp25n gp26n gp27n gp28n gp29n gp30n gp31n gp32n gp34n
gp37n gp38n gp39n gp40n gp41n gp42n gp43n gp44n gp45n gp46n gp47n gp48n gp49n gp50n gp51n gp52n
gp53n gp54n gp55n gp56n gp57n gp58n gp59n gp60n gp61n gp62n gp63n gp64n gp65n gp66n gp67n gp68n
gp70n gp73n gp74n gp75n gp76n gp77n gp78n gp79n gp80n gs1n gs2n gs3n gs4n gs5n gs6n gs7n gs8n
gs9n gs10n gs11n gs12n hd9n gt2n gt4n gt5n gp33n gp35n gp36n gp69n gp71n gp72n gs13n gs14n gs15n
gs16n sp2n cl1n cl4n cl5n cl6n nf4n zn0 zn1 zn2 zn3 gt6 sp1n cl2n cl3n nf3 Ehd1n Ehd2n Ehd3n
Ehd4n Ehd5n Ehd6n Ehd7n Ehd8n Ehd9n Ehd10n Ehd11n Ehd12n Ehd13n Ehd14n Ehd15n Ehd16n Elv1n Elv2n
Elv3n Elv4n Elv5n Elv6n Elv7n Elv8n Elv9n Elv10n Elv11n Elv12n Elv13n Elv14n Elv15n Elv16n
Elv17n Elv18n Elv19n Elv20n Elv21n Elv22n Elv23n Elv24n Elv25n Elv26n Elv27n Elv28n Elv29n
Elv30n Elv31n Elv32n Ehs1n Ehs2n Ehs3n Ehs4n Ehs5n Ehs6n Ern1n Ern2n Ern3n Ern4n Ern5n Ern6n
Ern7n Ern8n Ern9n Ern10n Ern11n Ern12n Ern13n Ern14n Ern15n Ern16n Ern17n Ern18n Ern19n Ern20n
Ern21n Ern22n Ern23n Ern24n Ern25n Ern26n Ern27n Ern28n Ern29n Ern30n Ern31n Ern32n Ern33n
Ern34n Ern35n Ern36n Ern37n Ern38n Ern39n Ern40n Ern41n Ern42n Egt1n Egt2n Egt3n Egt4n Egt5n
Egp1n Egp2n Egp3n Egp4n Egp5n Egp6n Egp7n Egp8n Egp9n Egp10n Egp11n Egp12n Egp13n Egp14n Egp15n
Egp16n Egp17n Egp18n Egp19n Egp20n Egp21n Egp22n Egp23n Egp24n Egp25n Egp26n Egp27n Egp28n
Egp29n Egp30n Egp31n Egp32n Egp33n Egp34n Egp35n Egp36n Egp37n Egp38n Egp39n Egp40n Egp41n
Egp42n Egp43n Egp44n Egp45n Egp46n Egp47n Egp48n Egp49n Egp50n Egp51n Egp52n Egp53n Egp54n
Egp55n Egp56n Egp57n Egp58n Egp59n Egp60n Egp61n Egp62n Egp63n Egp64n Egp65n Egp66n Egp67n
Egp68n Egp69n Egp70n Egp71n Egp72n Egp73n Egp74n Egp75n Egp76n Egp77n Egp78n Egp79n Egp80n Egs1n
Egs2n Egs3n Egs4n Egs5n Egs6n Egs7n Egs8n Egs9n Egs10n Egs11n Egs12n (fun H => proj2 (andb_prop
_ _ (eq_trans (eq_sym Egt6) H))) Egs13n Egs14n Egs15n Egs16n Esp1n Esp2n Ecl1n Ecl2n Ecl3n Ecl4n
Ecl5n Ecl6n Enf4n Ezn0 Ezn1 Ezn2 Ezn3).
Qed.

End LanesNum.
