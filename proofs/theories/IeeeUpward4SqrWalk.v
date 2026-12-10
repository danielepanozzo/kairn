(* The walk of the generated four-limb square upward_sqr_4 in the IEEE model
   (docs/developer/design/upward-k.md, "The products: the sums' direct argument").

   The generated function is walked (UletWalk.v), up to the call of the slow path, whose eight
   results are taken apart, then to the end. The lane lemma of IeeeUpward4MulLane.v is applied to
   the walked names of the two lanes: lane 0 multiplies M by M, M the lexicographic maximum of the
   two bounds (the lexmax lemma of IeeeUpward4MulSteps.v), lane 1 multiplies m by -m, m the lower
   bound negated where it is at most 0, the upper bound where it is at most 0, else 0 (sel_m). The
   masks of the lanes, lt(inf, 0) and lt(0, inf), are computed. Then every name but the selects, the
   tests and the outputs is cleared, and what is left is sqr4_parts: the result is the two lanes
   where the test ok passes, else the slow path's. The statement's theorem is in IeeeUpward4Sqr.v. *)
From Stdlib Require Import Reals ZArith List Bool.
From Flocq Require Import Core Binary.
From Kairn Require Import IeeeVocabulary IeeeIntervalVocabulary IeeeUpwardVocabulary IeeeUpwardVocabularyK.
From Kairn Require Import Ulet UletWalk.
From Kairn Require IeeeOperations IeeeUpwardOperations IeeeUpward4MulSteps IeeeUpward4MulLane.
From Kairn Require IeeeUpward4MulWalk.
From Kairn.Gen Require Upward4Model.
Import ListNotations.
Open Scope R_scope.

Section Walk.
Variable prec emax : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.
Context {prec_lt_emax_ : BinarySingleNaN.Prec_lt_emax prec emax}.

Notation float := (binary_float prec emax).
Notation nan_of := {x : float | is_nan prec emax x = true}.
Variable nan_plus nan_minus nan_mult : float -> float -> nan_of.
Variable nan_fma : float -> float -> float -> nan_of.
Variable nan_opp nan_abs : float -> nan_of.
Variable nan_const : nan_of.
Variable min_nl max_nl : float -> float -> float.
Hypothesis min_ok : IeeeUpwardOperations.min_nl_ok prec emax min_nl.
Hypothesis max_ok : IeeeUpwardOperations.max_nl_ok prec emax max_nl.
Variable le0 : float -> bool.
Local Set Default Proof Using "All".

Notation pzero := (IeeeOperations.pzero prec emax).
Notation fneg := (IeeeOperations.neg prec emax nan_opp).
Notation flt := (IeeeOperations.lt prec emax).
Notation feq := (IeeeOperations.eq prec emax).
Notation small := (IeeeUpward4MulWalk.small prec emax nan_mult nan_abs).
Notation lane_good := (IeeeUpward4MulWalk.lane_good prec emax nan_mult nan_abs).
Notation lexmax_good := (IeeeUpward4MulWalk.lexmax_good prec emax).

(* A limb of m, on the sign tests bz = le0(xu0) and az = le0(xn0): the lower bound negated where
   it tests <= 0, else the upper bound where it tests <= 0, else 0. *)
Definition sel_m (az bz : bool) (u n : float) : float :=
  if orb az bz then (if az then n else u) else pzero.

(* The result of upward_sqr_4 in pieces. *)
Definition sqr4_parts (bz az : bool) (xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 : float)
  (zu0 zu1 zu2 zu3 zn0 zn1 zn2 zn3 : float) : Prop :=
  let k0 := sel_m az bz xu0 xn0 in let k1 := sel_m az bz xu1 xn1 in
  let k2 := sel_m az bz xu2 xn2 in let k3 := sel_m az bz xu3 xn3 in
  exists (ok lx lx11 : bool)
         (mu0 mu1 mu2 mu3 fu0 fu1 fu2 fu3 fn0 fn1 fn2 fn3 : float)
         (su0 su1 su2 su3 sn0 sn1 sn2 sn3 : float),
  ok = negb (orb (negb (small mu0 mu0)) (negb (small k0 (fneg k0)))) /\
  lx = orb (flt xn0 xu0) (andb (feq xu0 xn0) lx11) /\
  mu0 = (if lx then xu0 else xn0) /\ mu1 = (if lx then xu1 else xn1) /\
  mu2 = (if lx then xu2 else xn2) /\ mu3 = (if lx then xu3 else xn3) /\
  (su0, su1, su2, su3, sn0, sn1, sn2, sn3) =
    Upward4Model.upward_mul_special_4 prec emax nan_mult nan_opp nan_const max_nl
      xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 /\
  lane_good mu0 mu1 mu2 mu3 mu0 mu1 mu2 mu3 fu0 fu1 fu2 fu3 /\
  lane_good k0 k1 k2 k3 (fneg k0) (fneg k1) (fneg k2) (fneg k3) fn0 fn1 fn2 fn3 /\
  lexmax_good xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 mu0 mu1 mu2 mu3 /\
  zu0 = (if ok then fu0 else su0) /\ zn0 = (if ok then fn0 else sn0) /\
  zu1 = (if ok then fu1 else su1) /\ zn1 = (if ok then fn1 else sn1) /\
  zu2 = (if ok then fu2 else su2) /\ zn2 = (if ok then fn2 else sn2) /\
  zu3 = (if ok then fu3 else su3) /\ zn3 = (if ok then fn3 else sn3).

Lemma upward_sqr_4_parts : (4 <= prec)%Z ->
  forall (xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 : float) r,
  Upward4Model.upward_sqr_4 prec emax nan_plus nan_minus nan_mult nan_fma nan_opp nan_abs nan_const
    min_nl max_nl le0 xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 = r ->
  let '(zu0, zu1, zu2, zu3, zn0, zn1, zn2, zn3) := r in
  sqr4_parts (le0 xu0) (le0 xn0) xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 zu0 zu1 zu2 zu3 zn0 zn1 zn2 zn3.
Proof.
intros H4 xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 r.
cbv beta delta [Upward4Model.upward_sqr_4].
walk_ulet.
(* the slow path: its eight results *)
match goal with
| |- match ?p with _ => _ end = _ -> _ =>
    destruct p as [[[[[[[su0 su1] su2] su3] sn0] sn1] sn2] sn3]
end.
match goal with H : (_, _, _, _, _, _, _, _) = _ |- _ => rename H into Esp end.
cbv beta iota.
walk_ulet.
intros <-. cbv beta iota.
(* the two lanes: (M, M) and (m, -m) *)
pose proof (IeeeUpward4MulLane.mul4_lane_full prec emax nan_plus nan_minus nan_mult nan_fma
  nan_opp nan_abs min_nl max_nl min_ok max_ok H4
  ph1u ph2u ph3u ph4u qh1u qh2u qh3u qh4u fgt6 fpp1u fpp2u fpp3u fpp4u fpp5u fpp6u fpp7u fpp8u fpp9u
  fpp10u fpp11u fpp12u fpc1u fpc2u fpc3u fpc4u fpc5u fpc6u fpc7u fpc8u fpc9u fpc10u fpl1u fpl2u fpl3u
  fpl4u fpl5u fpl6u fpl7u fpl8u fpl9u fpl10u fpl11u fpl12u fpl13u fpl14u fpl15u fpl16u fpl17u fpl18u
  fpl19u fpl20u fpl21u fpl22u fpl23u fpl24u fpl25u fpl26u fpl27u fpl28u fpl29u fpl30u fpl31u fpl32u
  fpl33u fpl34u fpl35u fpl36u fpl37u fpl38u fpl39u fpl40u fpl41u fpl42u fpl43u fpl44u fpl45u fpl46u
  fpl47u fpl48u fpl49u fpl50u fpl51u fpr1u fpr2u fpr3u fpr4u fpr5u fpr6u fpr7u fpr8u fpr9u fpr10u
  fpr11u fpr12u fpr13u fpr14u fpr15u fpr16u fpr17u fpr18u fpr19u fpr20u fpr21u fpr22u fpr23u fpr24u
  fpr25u fpr26u fpr27u fpr28u fpr29u fpr30u fpr31u fpr32u fpr33u fpr34u fpr35u fpr36u fpr37u fpr38u
  fpr39u fpr40u fg1u fg2u fgt1u fgt2u fgt3u fgt4u fgt5u fgp1u fgp2u fgp3u fgp4u fgp5u fgp6u fgp7u
  fgp8u fgp9u fgp10u fgp11u fgp12u fgp13u fgp14u fgp15u fgp16u fgp17u fgp18u fgp19u fgp20u fgp21u
  fgp22u fgp23u fgp24u fgp25u fgp26u fgp27u fgp28u fgp29u fgp30u fgp31u fgp32u fgp33u fgp34u fgp35u
  fgp36u fgp37u fgp38u fgp39u fgp40u fgp41u fgp42u fgp43u fgp44u fgp45u fgp46u fgp47u fgp48u fgp49u
  fgp50u fgp51u fgp52u fgp53u fgp54u fgp55u fgp56u fgp57u fgp58u fgp59u fgp60u fgp61u fgp62u fgp63u
  fgp64u fgp65u fgp66u fgp67u fgp68u fgp69u fgp70u fgp71u fgp72u fgp73u fgp74u fgp75u fgp76u fgp77u
  fgp78u fgp79u fgp80u fgs1u fgs2u fgs3u fgs4u fgs5u fgs6u fgs7u fgs8u fgs9u fgs10u fgs11u fgs12u
  fgs13u fgs14u fgs15u fgs16u fcl1u fcl2u fcl3u fcl4u fcl5u fcl6u Efpp1u Efpp2u Efpp3u Efpp4u Efpp5u
  Efpp6u Efpp7u Efpp8u Efpp9u Efpp10u Efpp11u Efpp12u Efpc1u Efpc2u Efpc3u Efpc4u Efpc5u Efpc6u Efpc7u
  Efpc8u Efpc9u Efpc10u Efpl1u Efpl2u Efpl3u Efpl4u Efpl5u Efpl6u Efpl7u Efpl8u Efpl9u Efpl10u Efpl11u
  Efpl12u Efpl13u Efpl14u Efpl15u Efpl16u Efpl17u Efpl18u Efpl19u Efpl20u Efpl21u Efpl22u Efpl23u
  Efpl24u Efpl25u Efpl26u Efpl27u Efpl28u Efpl29u Efpl30u Efpl31u Efpl32u Efpl33u Efpl34u Efpl35u
  Efpl36u Efpl37u Efpl38u Efpl39u Efpl40u Efpl41u Efpl42u Efpl43u Efpl44u Efpl45u Efpl46u Efpl47u
  Efpl48u Efpl49u Efpl50u Efpl51u Efpr1u Efpr2u Efpr3u Efpr4u Efpr5u Efpr6u Efpr7u Efpr8u Efpr9u
  Efpr10u Efpr11u Efpr12u Efpr13u Efpr14u Efpr15u Efpr16u Efpr17u Efpr18u Efpr19u Efpr20u Efpr21u
  Efpr22u Efpr23u Efpr24u Efpr25u Efpr26u Efpr27u Efpr28u Efpr29u Efpr30u Efpr31u Efpr32u Efpr33u
  Efpr34u Efpr35u Efpr36u Efpr37u Efpr38u Efpr39u Efpr40u Efg1u Efg2u Efgt1u Efgt2u Efgt3u Efgt4u
  Efgt5u Efgp1u Efgp2u Efgp3u Efgp4u Efgp5u Efgp6u Efgp7u Efgp8u Efgp9u Efgp10u Efgp11u Efgp12u
  Efgp13u Efgp14u Efgp15u Efgp16u Efgp17u Efgp18u Efgp19u Efgp20u Efgp21u Efgp22u Efgp23u Efgp24u
  Efgp25u Efgp26u Efgp27u Efgp28u Efgp29u Efgp30u Efgp31u Efgp32u Efgp33u Efgp34u Efgp35u Efgp36u
  Efgp37u Efgp38u Efgp39u Efgp40u Efgp41u Efgp42u Efgp43u Efgp44u Efgp45u Efgp46u Efgp47u Efgp48u
  Efgp49u Efgp50u Efgp51u Efgp52u Efgp53u Efgp54u Efgp55u Efgp56u Efgp57u Efgp58u Efgp59u Efgp60u
  Efgp61u Efgp62u Efgp63u Efgp64u Efgp65u Efgp66u Efgp67u Efgp68u Efgp69u Efgp70u Efgp71u Efgp72u
  Efgp73u Efgp74u Efgp75u Efgp76u Efgp77u Efgp78u Efgp79u Efgp80u Efgs1u Efgs2u Efgs3u Efgs4u Efgs5u
  Efgs6u Efgs7u Efgs8u Efgs9u Efgs10u Efgs11u Efgs12u Efgs13u Efgs14u Efgs15u Efgs16u Efcl1u Efcl2u
  Efcl3u Efcl4u Efcl5u Efcl6u
  (fun H => proj1 (andb_prop _ _ (eq_trans (eq_sym Efgt6) H)))) as Lfu.
pose proof (IeeeUpward4MulLane.mul4_lane_full prec emax nan_plus nan_minus nan_mult nan_fma
  nan_opp nan_abs min_nl max_nl min_ok max_ok H4
  ph1n ph2n ph3n ph4n qh1n qh2n qh3n qh4n fgt6 fpp1n fpp2n fpp3n fpp4n fpp5n fpp6n fpp7n fpp8n fpp9n
  fpp10n fpp11n fpp12n fpc1n fpc2n fpc3n fpc4n fpc5n fpc6n fpc7n fpc8n fpc9n fpc10n fpl1n fpl2n fpl3n
  fpl4n fpl5n fpl6n fpl7n fpl8n fpl9n fpl10n fpl11n fpl12n fpl13n fpl14n fpl15n fpl16n fpl17n fpl18n
  fpl19n fpl20n fpl21n fpl22n fpl23n fpl24n fpl25n fpl26n fpl27n fpl28n fpl29n fpl30n fpl31n fpl32n
  fpl33n fpl34n fpl35n fpl36n fpl37n fpl38n fpl39n fpl40n fpl41n fpl42n fpl43n fpl44n fpl45n fpl46n
  fpl47n fpl48n fpl49n fpl50n fpl51n fpr1n fpr2n fpr3n fpr4n fpr5n fpr6n fpr7n fpr8n fpr9n fpr10n
  fpr11n fpr12n fpr13n fpr14n fpr15n fpr16n fpr17n fpr18n fpr19n fpr20n fpr21n fpr22n fpr23n fpr24n
  fpr25n fpr26n fpr27n fpr28n fpr29n fpr30n fpr31n fpr32n fpr33n fpr34n fpr35n fpr36n fpr37n fpr38n
  fpr39n fpr40n fg1n fg2n fgt1n fgt2n fgt3n fgt4n fgt5n fgp1n fgp2n fgp3n fgp4n fgp5n fgp6n fgp7n
  fgp8n fgp9n fgp10n fgp11n fgp12n fgp13n fgp14n fgp15n fgp16n fgp17n fgp18n fgp19n fgp20n fgp21n
  fgp22n fgp23n fgp24n fgp25n fgp26n fgp27n fgp28n fgp29n fgp30n fgp31n fgp32n fgp33n fgp34n fgp35n
  fgp36n fgp37n fgp38n fgp39n fgp40n fgp41n fgp42n fgp43n fgp44n fgp45n fgp46n fgp47n fgp48n fgp49n
  fgp50n fgp51n fgp52n fgp53n fgp54n fgp55n fgp56n fgp57n fgp58n fgp59n fgp60n fgp61n fgp62n fgp63n
  fgp64n fgp65n fgp66n fgp67n fgp68n fgp69n fgp70n fgp71n fgp72n fgp73n fgp74n fgp75n fgp76n fgp77n
  fgp78n fgp79n fgp80n fgs1n fgs2n fgs3n fgs4n fgs5n fgs6n fgs7n fgs8n fgs9n fgs10n fgs11n fgs12n
  fgs13n fgs14n fgs15n fgs16n fcl1n fcl2n fcl3n fcl4n fcl5n fcl6n Efpp1n Efpp2n Efpp3n Efpp4n Efpp5n
  Efpp6n Efpp7n Efpp8n Efpp9n Efpp10n Efpp11n Efpp12n Efpc1n Efpc2n Efpc3n Efpc4n Efpc5n Efpc6n Efpc7n
  Efpc8n Efpc9n Efpc10n Efpl1n Efpl2n Efpl3n Efpl4n Efpl5n Efpl6n Efpl7n Efpl8n Efpl9n Efpl10n Efpl11n
  Efpl12n Efpl13n Efpl14n Efpl15n Efpl16n Efpl17n Efpl18n Efpl19n Efpl20n Efpl21n Efpl22n Efpl23n
  Efpl24n Efpl25n Efpl26n Efpl27n Efpl28n Efpl29n Efpl30n Efpl31n Efpl32n Efpl33n Efpl34n Efpl35n
  Efpl36n Efpl37n Efpl38n Efpl39n Efpl40n Efpl41n Efpl42n Efpl43n Efpl44n Efpl45n Efpl46n Efpl47n
  Efpl48n Efpl49n Efpl50n Efpl51n Efpr1n Efpr2n Efpr3n Efpr4n Efpr5n Efpr6n Efpr7n Efpr8n Efpr9n
  Efpr10n Efpr11n Efpr12n Efpr13n Efpr14n Efpr15n Efpr16n Efpr17n Efpr18n Efpr19n Efpr20n Efpr21n
  Efpr22n Efpr23n Efpr24n Efpr25n Efpr26n Efpr27n Efpr28n Efpr29n Efpr30n Efpr31n Efpr32n Efpr33n
  Efpr34n Efpr35n Efpr36n Efpr37n Efpr38n Efpr39n Efpr40n Efg1n Efg2n Efgt1n Efgt2n Efgt3n Efgt4n
  Efgt5n Efgp1n Efgp2n Efgp3n Efgp4n Efgp5n Efgp6n Efgp7n Efgp8n Efgp9n Efgp10n Efgp11n Efgp12n
  Efgp13n Efgp14n Efgp15n Efgp16n Efgp17n Efgp18n Efgp19n Efgp20n Efgp21n Efgp22n Efgp23n Efgp24n
  Efgp25n Efgp26n Efgp27n Efgp28n Efgp29n Efgp30n Efgp31n Efgp32n Efgp33n Efgp34n Efgp35n Efgp36n
  Efgp37n Efgp38n Efgp39n Efgp40n Efgp41n Efgp42n Efgp43n Efgp44n Efgp45n Efgp46n Efgp47n Efgp48n
  Efgp49n Efgp50n Efgp51n Efgp52n Efgp53n Efgp54n Efgp55n Efgp56n Efgp57n Efgp58n Efgp59n Efgp60n
  Efgp61n Efgp62n Efgp63n Efgp64n Efgp65n Efgp66n Efgp67n Efgp68n Efgp69n Efgp70n Efgp71n Efgp72n
  Efgp73n Efgp74n Efgp75n Efgp76n Efgp77n Efgp78n Efgp79n Efgp80n Efgs1n Efgs2n Efgs3n Efgs4n Efgs5n
  Efgs6n Efgs7n Efgs8n Efgs9n Efgs10n Efgs11n Efgs12n Efgs13n Efgs14n Efgs15n Efgs16n Efcl1n Efcl2n
  Efcl3n Efcl4n Efcl5n Efcl6n
  (fun H => proj2 (andb_prop _ _ (eq_trans (eq_sym Efgt6) H)))) as Lfn.
(* M, the lexmax of the two bounds *)
pose proof (IeeeUpward4MulSteps.lexmax4 prec emax nan_plus nan_minus nan_mult nan_fma nan_opp
  nan_abs min_nl max_nl min_ok max_ok
  xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 lx1u lx2u lx3u lx4u lx5u lx6u lx7u lx8u lx9u lx10u lx11u lx12u
  lx13u lx14u lx15u lx16u lx17u Elx1u Elx2u Elx3u Elx4u Elx5u Elx6u Elx7u Elx8u Elx9u Elx10u Elx11u
  Elx12u Elx13u Elx14u Elx15u Elx16u Elx17u) as LXu.
(* the masks of the lanes *)
assert (Na : lna = false) by (rewrite Elna; reflexivity).
assert (Nb : lnb = true) by (rewrite Elnb; reflexivity).
(* what the conclusion reads: the selects, the tests and the outputs *)
clear -
  Lfu Lfn LXu Esp Na Nb Elx13u Elx14u Elx15u Elx16u Elx17u Eph1u Eph1n Eph2u Eph2n Eph3u Eph3n Eph4u
  Eph4n Eqh1u Eqh1n Eqh2u Eqh2n Eqh3u Eqh3n Eqh4u Eqh4n Ekh1n Ekh2n Ekh3n Ekh4n Esh1n Esh2n Esh3n
  Esh4n Ekeep Ebz Eaz Eok Efbig Efg3u Efg3n Efg2u Efg2n Efg1u Efg1n Efpp1u Efpp1n Elx1u Elx5u Elx12u
  Ezu0 Ezn0 Ezu1 Ezn1 Ezu2 Ezn2 Ezu3 Ezn3.
subst lna lnb.
subst
  ph1u ph1n ph2u ph2n ph3u ph3n ph4u ph4n qh1u qh1n qh2u qh2n qh3u qh3n qh4u qh4n kh1n kh2n kh3n
  kh4n sh1n sh2n sh3n sh4n keep bz az ok fbig fg3u fg3n fg2u fg2n fg1u fg1n fpp1u fpp1n lx1u lx5u
  lx12u zu0 zn0 zu1 zn1 zu2 zn2 zu3 zn3.
unfold sqr4_parts. cbv zeta.
eexists.
exists
  lx13u, lx11u, lx14u, lx15u, lx16u, lx17u, fgs13u, fcl4u, fcl5u, fcl6u, fgs13n, fcl4n, fcl5n,
  fcl6n, su0, su1, su2, su3, sn0, sn1, sn2, sn3.
split; [reflexivity|].
split; [exact Elx13u|].
split; [exact Elx14u|]. split; [exact Elx15u|]. split; [exact Elx16u|]. split; [exact Elx17u|].
split; [exact Esp|].
split; [exact Lfu|].
split; [exact Lfn|].
split; [exact LXu|].
repeat (split; [reflexivity|]). reflexivity.
Qed.

End Walk.
