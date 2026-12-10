(* The walk of the generated four-limb product upward_mul_4 in the IEEE model
   (docs/developer/design/upward-k.md, "The IEEE layer at four limbs").

   The generated function is walked (UletWalk.v: its statements become named values with their
   equations), up to the call of the slow path, whose eight results are taken apart, then to the
   end. The lane lemma of IeeeUpward4MulLane.v is applied to the walked names once per lane: the
   two lanes of the candidate f (the row of the case table the sign tests select), and those of
   the candidates k and h (the row where both operands contain 0 in their interior); the lexmax
   lemma of IeeeUpward4MulSteps.v to the two sides of k and h. Then every name but the selects,
   the tests and the outputs is cleared, and what is left is mul4_parts: the result is the lanes
   of f where the test ok passes, the lexmax of k and h where the test okz passes, else the slow
   path's. The statement's theorem is in IeeeUpward4Mul.v. *)
From Stdlib Require Import Reals ZArith List Bool.
From Flocq Require Import Core Binary.
From Kairn Require Import IeeeVocabulary IeeeIntervalVocabulary IeeeUpwardVocabulary IeeeUpwardVocabularyK.
From Kairn Require Import Ulet UletWalk.
From Kairn Require IeeeOperations IeeeUpwardOperations IeeeUpward4MulSteps IeeeUpward4MulLane.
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

Notation mul_ru := (IeeeUpwardOperations.mul_ru prec emax nan_mult).
Notation fneg := (IeeeOperations.neg prec emax nan_opp).
Notation fabs := (IeeeOperations.abs prec emax nan_abs).
Notation flt := (IeeeOperations.lt prec emax).
Notation cmax := (IeeeUpwardOperations.cmax prec emax).

(* The value of four limbs, and the test of a leading product. *)
Definition tot (a0 a1 a2 a3 : float) : R := val a0 + val a1 + val a2 + val a3.
Definition small (p q : float) : bool := flt (fabs (mul_ru p q)) cmax.

(* What one lane gives (IeeeUpward4MulLane.mul4_lane_full): on finite operands P, Q of one of the
   two kinds whose leading product passes the test, a bound above P Q. *)
Definition lane_good (p0 p1 p2 p3 q0 q1 q2 q3 z0 z1 z2 z3 : float) : Prop :=
  finite p0 -> finite p1 -> finite p2 -> finite p3 ->
  finite q0 -> finite q1 -> finite q2 -> finite q3 ->
  IeeeUpward4MulSteps.plus_kind prec (val p0) (val p1) (val p2) (val p3)
    (val q0) (val q1) (val q2) (val q3) \/
  IeeeUpward4MulSteps.minus_kind (val p0) (val p1) (val p2) (val p3)
    (val q0) (val q1) (val q2) (val q3) ->
  small p0 q0 = true ->
  finite z0 /\ upward_bound_k [z0; z1; z2; z3] /\
  xle (XFin (tot p0 p1 p2 p3 * tot q0 q1 q2 q3)) (xval_k [z0; z1; z2; z3]) = true.

(* What the lexmax of two candidates k and h gives (IeeeUpward4MulSteps.lexmax4). *)
Definition lexmax_good (k0 k1 k2 k3 h0 h1 h2 h3 m0 m1 m2 m3 : float) : Prop :=
  upper_exp [k0; k1; k2; k3] -> upper_exp [h0; h1; h2; h3] ->
  ([m0; m1; m2; m3] = [k0; k1; k2; k3] \/ [m0; m1; m2; m3] = [h0; h1; h2; h3]) /\
  val_k [k0; k1; k2; k3] <= val_k [m0; m1; m2; m3] /\
  val_k [h0; h1; h2; h3] <= val_k [m0; m1; m2; m3].

(* The selects of the listing, on the sign tests bx = le0(xu0), ax = le0(xn0), dy = le0(yu0),
   cy = le0(yn0): the operands of the two lanes of f (a limb of x, then a limb of y, negated
   where the row says). *)
Definition sel_pu (ax cy dy : bool) (u n : float) : float :=
  if cy then u else if andb dy (negb cy) then n else if ax then u else n.
Definition sel_pn (ax cy dy : bool) (u n : float) : float :=
  if cy then n else if andb dy (negb cy) then u else if ax then u else n.
Definition sel_cu (bx ax cy : bool) (u n : float) : float :=
  if ax then u else if andb bx (negb ax) then n else if cy then u else n.
Definition sel_cn (bx ax cy : bool) (u n : float) : float :=
  if ax then n else if andb bx (negb ax) then u else if cy then u else n.
Definition sel_sa (bx ax dy cy : bool) : bool :=
  orb (andb ax cy) (andb (andb bx (negb ax)) (andb dy (negb cy))).
Definition sel_sb (bx ax dy cy : bool) : bool :=
  orb (andb ax (andb dy (negb cy))) (andb (andb bx (negb ax)) cy).
Definition sel_qu (sa sb : bool) (c : float) : float := if sa then c else if sb then fneg c else c.
Definition sel_qn (sa sb : bool) (c : float) : float := if sa then fneg c else if sb then c else c.
Definition sel_zz (bx ax dy cy : bool) : bool :=
  andb (andb (negb ax) (negb bx)) (andb (negb cy) (negb dy)).

(* The result of upward_mul_4 in pieces. *)
Definition mul4_parts (bx ax dy cy : bool)
  (xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 yu0 yu1 yu2 yu3 yn0 yn1 yn2 yn3 : float)
  (zu0 zu1 zu2 zu3 zn0 zn1 zn2 zn3 : float) : Prop :=
  let sa := sel_sa bx ax dy cy in
  let sb := sel_sb bx ax dy cy in
  let zz := sel_zz bx ax dy cy in
  let pu0 := sel_pu ax cy dy xu0 xn0 in let pu1 := sel_pu ax cy dy xu1 xn1 in
  let pu2 := sel_pu ax cy dy xu2 xn2 in let pu3 := sel_pu ax cy dy xu3 xn3 in
  let pn0 := sel_pn ax cy dy xu0 xn0 in let pn1 := sel_pn ax cy dy xu1 xn1 in
  let pn2 := sel_pn ax cy dy xu2 xn2 in let pn3 := sel_pn ax cy dy xu3 xn3 in
  let qu0 := sel_qu sa sb (sel_cu bx ax cy yu0 yn0) in
  let qu1 := sel_qu sa sb (sel_cu bx ax cy yu1 yn1) in
  let qu2 := sel_qu sa sb (sel_cu bx ax cy yu2 yn2) in
  let qu3 := sel_qu sa sb (sel_cu bx ax cy yu3 yn3) in
  let qn0 := sel_qn sa sb (sel_cn bx ax cy yu0 yn0) in
  let qn1 := sel_qn sa sb (sel_cn bx ax cy yu1 yn1) in
  let qn2 := sel_qn sa sb (sel_cn bx ax cy yu2 yn2) in
  let qn3 := sel_qn sa sb (sel_cn bx ax cy yu3 yn3) in
  exists (ok okz : bool)
         (fu0 fu1 fu2 fu3 fn0 fn1 fn2 fn3 ku0 ku1 ku2 ku3 kn0 kn1 kn2 kn3 : float)
         (hu0 hu1 hu2 hu3 hn0 hn1 hn2 hn3 mu0 mu1 mu2 mu3 mn0 mn1 mn2 mn3 : float)
         (su0 su1 su2 su3 sn0 sn1 sn2 sn3 : float),
  ok = andb (negb zz) (negb (orb (negb (small pu0 qu0)) (negb (small pn0 qn0)))) /\
  okz = andb zz (negb (orb (orb (negb (small xn0 yn0)) (negb (small xn0 yu0)))
                           (orb (negb (small xu0 yu0)) (negb (small xu0 yn0))))) /\
  (su0, su1, su2, su3, sn0, sn1, sn2, sn3) =
    Upward4Model.upward_mul_special_4 prec emax nan_mult nan_opp nan_const max_nl
      xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 yu0 yu1 yu2 yu3 yn0 yn1 yn2 yn3 /\
  lane_good pu0 pu1 pu2 pu3 qu0 qu1 qu2 qu3 fu0 fu1 fu2 fu3 /\
  lane_good pn0 pn1 pn2 pn3 qn0 qn1 qn2 qn3 fn0 fn1 fn2 fn3 /\
  lane_good xn0 xn1 xn2 xn3 yn0 yn1 yn2 yn3 ku0 ku1 ku2 ku3 /\
  lane_good xn0 xn1 xn2 xn3 yu0 yu1 yu2 yu3 kn0 kn1 kn2 kn3 /\
  lane_good xu0 xu1 xu2 xu3 yu0 yu1 yu2 yu3 hu0 hu1 hu2 hu3 /\
  lane_good xu0 xu1 xu2 xu3 yn0 yn1 yn2 yn3 hn0 hn1 hn2 hn3 /\
  lexmax_good ku0 ku1 ku2 ku3 hu0 hu1 hu2 hu3 mu0 mu1 mu2 mu3 /\
  lexmax_good kn0 kn1 kn2 kn3 hn0 hn1 hn2 hn3 mn0 mn1 mn2 mn3 /\
  zu0 = (if ok then fu0 else if okz then mu0 else su0) /\
  zn0 = (if ok then fn0 else if okz then mn0 else sn0) /\
  zu1 = (if ok then fu1 else if okz then mu1 else su1) /\
  zn1 = (if ok then fn1 else if okz then mn1 else sn1) /\
  zu2 = (if ok then fu2 else if okz then mu2 else su2) /\
  zn2 = (if ok then fn2 else if okz then mn2 else sn2) /\
  zu3 = (if ok then fu3 else if okz then mu3 else su3) /\
  zn3 = (if ok then fn3 else if okz then mn3 else sn3).

Lemma upward_mul_4_parts : (4 <= prec)%Z ->
  forall (xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 yu0 yu1 yu2 yu3 yn0 yn1 yn2 yn3 : float) r,
  Upward4Model.upward_mul_4 prec emax nan_plus nan_minus nan_mult nan_fma nan_opp nan_abs nan_const
    min_nl max_nl le0 xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 yu0 yu1 yu2 yu3 yn0 yn1 yn2 yn3 = r ->
  let '(zu0, zu1, zu2, zu3, zn0, zn1, zn2, zn3) := r in
  mul4_parts (le0 xu0) (le0 xn0) (le0 yu0) (le0 yn0)
    xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 yu0 yu1 yu2 yu3 yn0 yn1 yn2 yn3
    zu0 zu1 zu2 zu3 zn0 zn1 zn2 zn3.
Proof.
intros H4 xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 yu0 yu1 yu2 yu3 yn0 yn1 yn2 yn3 r.
cbv beta delta [Upward4Model.upward_mul_4].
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
(* the six lanes: candidate f (the row of the table), k and h (both operands across 0) *)
pose proof (IeeeUpward4MulLane.mul4_lane_full prec emax nan_plus nan_minus nan_mult nan_fma
  nan_opp nan_abs min_nl max_nl min_ok max_ok H4
  pq1u pq2u pq3u pq4u qq1u qq2u qq3u qq4u fgt6 fpp1u fpp2u fpp3u fpp4u fpp5u fpp6u fpp7u fpp8u fpp9u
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
  pq1n pq2n pq3n pq4n qq1n qq2n qq3n qq4n fgt6 fpp1n fpp2n fpp3n fpp4n fpp5n fpp6n fpp7n fpp8n fpp9n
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
pose proof (IeeeUpward4MulLane.mul4_lane_full prec emax nan_plus nan_minus nan_mult nan_fma
  nan_opp nan_abs min_nl max_nl min_ok max_ok H4
  xn0 xn1 xn2 xn3 yn0 yn1 yn2 yn3 kgt6 kpp1u kpp2u kpp3u kpp4u kpp5u kpp6u kpp7u kpp8u kpp9u kpp10u
  kpp11u kpp12u kpc1u kpc2u kpc3u kpc4u kpc5u kpc6u kpc7u kpc8u kpc9u kpc10u kpl1u kpl2u kpl3u kpl4u
  kpl5u kpl6u kpl7u kpl8u kpl9u kpl10u kpl11u kpl12u kpl13u kpl14u kpl15u kpl16u kpl17u kpl18u kpl19u
  kpl20u kpl21u kpl22u kpl23u kpl24u kpl25u kpl26u kpl27u kpl28u kpl29u kpl30u kpl31u kpl32u kpl33u
  kpl34u kpl35u kpl36u kpl37u kpl38u kpl39u kpl40u kpl41u kpl42u kpl43u kpl44u kpl45u kpl46u kpl47u
  kpl48u kpl49u kpl50u kpl51u kpr1u kpr2u kpr3u kpr4u kpr5u kpr6u kpr7u kpr8u kpr9u kpr10u kpr11u
  kpr12u kpr13u kpr14u kpr15u kpr16u kpr17u kpr18u kpr19u kpr20u kpr21u kpr22u kpr23u kpr24u kpr25u
  kpr26u kpr27u kpr28u kpr29u kpr30u kpr31u kpr32u kpr33u kpr34u kpr35u kpr36u kpr37u kpr38u kpr39u
  kpr40u kg1u kg2u kgt1u kgt2u kgt3u kgt4u kgt5u kgp1u kgp2u kgp3u kgp4u kgp5u kgp6u kgp7u kgp8u kgp9u
  kgp10u kgp11u kgp12u kgp13u kgp14u kgp15u kgp16u kgp17u kgp18u kgp19u kgp20u kgp21u kgp22u kgp23u
  kgp24u kgp25u kgp26u kgp27u kgp28u kgp29u kgp30u kgp31u kgp32u kgp33u kgp34u kgp35u kgp36u kgp37u
  kgp38u kgp39u kgp40u kgp41u kgp42u kgp43u kgp44u kgp45u kgp46u kgp47u kgp48u kgp49u kgp50u kgp51u
  kgp52u kgp53u kgp54u kgp55u kgp56u kgp57u kgp58u kgp59u kgp60u kgp61u kgp62u kgp63u kgp64u kgp65u
  kgp66u kgp67u kgp68u kgp69u kgp70u kgp71u kgp72u kgp73u kgp74u kgp75u kgp76u kgp77u kgp78u kgp79u
  kgp80u kgs1u kgs2u kgs3u kgs4u kgs5u kgs6u kgs7u kgs8u kgs9u kgs10u kgs11u kgs12u kgs13u kgs14u
  kgs15u kgs16u kcl1u kcl2u kcl3u kcl4u kcl5u kcl6u Ekpp1u Ekpp2u Ekpp3u Ekpp4u Ekpp5u Ekpp6u Ekpp7u
  Ekpp8u Ekpp9u Ekpp10u Ekpp11u Ekpp12u Ekpc1u Ekpc2u Ekpc3u Ekpc4u Ekpc5u Ekpc6u Ekpc7u Ekpc8u Ekpc9u
  Ekpc10u Ekpl1u Ekpl2u Ekpl3u Ekpl4u Ekpl5u Ekpl6u Ekpl7u Ekpl8u Ekpl9u Ekpl10u Ekpl11u Ekpl12u
  Ekpl13u Ekpl14u Ekpl15u Ekpl16u Ekpl17u Ekpl18u Ekpl19u Ekpl20u Ekpl21u Ekpl22u Ekpl23u Ekpl24u
  Ekpl25u Ekpl26u Ekpl27u Ekpl28u Ekpl29u Ekpl30u Ekpl31u Ekpl32u Ekpl33u Ekpl34u Ekpl35u Ekpl36u
  Ekpl37u Ekpl38u Ekpl39u Ekpl40u Ekpl41u Ekpl42u Ekpl43u Ekpl44u Ekpl45u Ekpl46u Ekpl47u Ekpl48u
  Ekpl49u Ekpl50u Ekpl51u Ekpr1u Ekpr2u Ekpr3u Ekpr4u Ekpr5u Ekpr6u Ekpr7u Ekpr8u Ekpr9u Ekpr10u
  Ekpr11u Ekpr12u Ekpr13u Ekpr14u Ekpr15u Ekpr16u Ekpr17u Ekpr18u Ekpr19u Ekpr20u Ekpr21u Ekpr22u
  Ekpr23u Ekpr24u Ekpr25u Ekpr26u Ekpr27u Ekpr28u Ekpr29u Ekpr30u Ekpr31u Ekpr32u Ekpr33u Ekpr34u
  Ekpr35u Ekpr36u Ekpr37u Ekpr38u Ekpr39u Ekpr40u Ekg1u Ekg2u Ekgt1u Ekgt2u Ekgt3u Ekgt4u Ekgt5u
  Ekgp1u Ekgp2u Ekgp3u Ekgp4u Ekgp5u Ekgp6u Ekgp7u Ekgp8u Ekgp9u Ekgp10u Ekgp11u Ekgp12u Ekgp13u
  Ekgp14u Ekgp15u Ekgp16u Ekgp17u Ekgp18u Ekgp19u Ekgp20u Ekgp21u Ekgp22u Ekgp23u Ekgp24u Ekgp25u
  Ekgp26u Ekgp27u Ekgp28u Ekgp29u Ekgp30u Ekgp31u Ekgp32u Ekgp33u Ekgp34u Ekgp35u Ekgp36u Ekgp37u
  Ekgp38u Ekgp39u Ekgp40u Ekgp41u Ekgp42u Ekgp43u Ekgp44u Ekgp45u Ekgp46u Ekgp47u Ekgp48u Ekgp49u
  Ekgp50u Ekgp51u Ekgp52u Ekgp53u Ekgp54u Ekgp55u Ekgp56u Ekgp57u Ekgp58u Ekgp59u Ekgp60u Ekgp61u
  Ekgp62u Ekgp63u Ekgp64u Ekgp65u Ekgp66u Ekgp67u Ekgp68u Ekgp69u Ekgp70u Ekgp71u Ekgp72u Ekgp73u
  Ekgp74u Ekgp75u Ekgp76u Ekgp77u Ekgp78u Ekgp79u Ekgp80u Ekgs1u Ekgs2u Ekgs3u Ekgs4u Ekgs5u Ekgs6u
  Ekgs7u Ekgs8u Ekgs9u Ekgs10u Ekgs11u Ekgs12u Ekgs13u Ekgs14u Ekgs15u Ekgs16u Ekcl1u Ekcl2u Ekcl3u
  Ekcl4u Ekcl5u Ekcl6u
  (fun H => proj1 (andb_prop _ _ (eq_trans (eq_sym Ekgt6) H)))) as Lku.
pose proof (IeeeUpward4MulLane.mul4_lane_full prec emax nan_plus nan_minus nan_mult nan_fma
  nan_opp nan_abs min_nl max_nl min_ok max_ok H4
  xn0 xn1 xn2 xn3 yu0 yu1 yu2 yu3 kgt6 kpp1n kpp2n kpp3n kpp4n kpp5n kpp6n kpp7n kpp8n kpp9n kpp10n
  kpp11n kpp12n kpc1n kpc2n kpc3n kpc4n kpc5n kpc6n kpc7n kpc8n kpc9n kpc10n kpl1n kpl2n kpl3n kpl4n
  kpl5n kpl6n kpl7n kpl8n kpl9n kpl10n kpl11n kpl12n kpl13n kpl14n kpl15n kpl16n kpl17n kpl18n kpl19n
  kpl20n kpl21n kpl22n kpl23n kpl24n kpl25n kpl26n kpl27n kpl28n kpl29n kpl30n kpl31n kpl32n kpl33n
  kpl34n kpl35n kpl36n kpl37n kpl38n kpl39n kpl40n kpl41n kpl42n kpl43n kpl44n kpl45n kpl46n kpl47n
  kpl48n kpl49n kpl50n kpl51n kpr1n kpr2n kpr3n kpr4n kpr5n kpr6n kpr7n kpr8n kpr9n kpr10n kpr11n
  kpr12n kpr13n kpr14n kpr15n kpr16n kpr17n kpr18n kpr19n kpr20n kpr21n kpr22n kpr23n kpr24n kpr25n
  kpr26n kpr27n kpr28n kpr29n kpr30n kpr31n kpr32n kpr33n kpr34n kpr35n kpr36n kpr37n kpr38n kpr39n
  kpr40n kg1n kg2n kgt1n kgt2n kgt3n kgt4n kgt5n kgp1n kgp2n kgp3n kgp4n kgp5n kgp6n kgp7n kgp8n kgp9n
  kgp10n kgp11n kgp12n kgp13n kgp14n kgp15n kgp16n kgp17n kgp18n kgp19n kgp20n kgp21n kgp22n kgp23n
  kgp24n kgp25n kgp26n kgp27n kgp28n kgp29n kgp30n kgp31n kgp32n kgp33n kgp34n kgp35n kgp36n kgp37n
  kgp38n kgp39n kgp40n kgp41n kgp42n kgp43n kgp44n kgp45n kgp46n kgp47n kgp48n kgp49n kgp50n kgp51n
  kgp52n kgp53n kgp54n kgp55n kgp56n kgp57n kgp58n kgp59n kgp60n kgp61n kgp62n kgp63n kgp64n kgp65n
  kgp66n kgp67n kgp68n kgp69n kgp70n kgp71n kgp72n kgp73n kgp74n kgp75n kgp76n kgp77n kgp78n kgp79n
  kgp80n kgs1n kgs2n kgs3n kgs4n kgs5n kgs6n kgs7n kgs8n kgs9n kgs10n kgs11n kgs12n kgs13n kgs14n
  kgs15n kgs16n kcl1n kcl2n kcl3n kcl4n kcl5n kcl6n Ekpp1n Ekpp2n Ekpp3n Ekpp4n Ekpp5n Ekpp6n Ekpp7n
  Ekpp8n Ekpp9n Ekpp10n Ekpp11n Ekpp12n Ekpc1n Ekpc2n Ekpc3n Ekpc4n Ekpc5n Ekpc6n Ekpc7n Ekpc8n Ekpc9n
  Ekpc10n Ekpl1n Ekpl2n Ekpl3n Ekpl4n Ekpl5n Ekpl6n Ekpl7n Ekpl8n Ekpl9n Ekpl10n Ekpl11n Ekpl12n
  Ekpl13n Ekpl14n Ekpl15n Ekpl16n Ekpl17n Ekpl18n Ekpl19n Ekpl20n Ekpl21n Ekpl22n Ekpl23n Ekpl24n
  Ekpl25n Ekpl26n Ekpl27n Ekpl28n Ekpl29n Ekpl30n Ekpl31n Ekpl32n Ekpl33n Ekpl34n Ekpl35n Ekpl36n
  Ekpl37n Ekpl38n Ekpl39n Ekpl40n Ekpl41n Ekpl42n Ekpl43n Ekpl44n Ekpl45n Ekpl46n Ekpl47n Ekpl48n
  Ekpl49n Ekpl50n Ekpl51n Ekpr1n Ekpr2n Ekpr3n Ekpr4n Ekpr5n Ekpr6n Ekpr7n Ekpr8n Ekpr9n Ekpr10n
  Ekpr11n Ekpr12n Ekpr13n Ekpr14n Ekpr15n Ekpr16n Ekpr17n Ekpr18n Ekpr19n Ekpr20n Ekpr21n Ekpr22n
  Ekpr23n Ekpr24n Ekpr25n Ekpr26n Ekpr27n Ekpr28n Ekpr29n Ekpr30n Ekpr31n Ekpr32n Ekpr33n Ekpr34n
  Ekpr35n Ekpr36n Ekpr37n Ekpr38n Ekpr39n Ekpr40n Ekg1n Ekg2n Ekgt1n Ekgt2n Ekgt3n Ekgt4n Ekgt5n
  Ekgp1n Ekgp2n Ekgp3n Ekgp4n Ekgp5n Ekgp6n Ekgp7n Ekgp8n Ekgp9n Ekgp10n Ekgp11n Ekgp12n Ekgp13n
  Ekgp14n Ekgp15n Ekgp16n Ekgp17n Ekgp18n Ekgp19n Ekgp20n Ekgp21n Ekgp22n Ekgp23n Ekgp24n Ekgp25n
  Ekgp26n Ekgp27n Ekgp28n Ekgp29n Ekgp30n Ekgp31n Ekgp32n Ekgp33n Ekgp34n Ekgp35n Ekgp36n Ekgp37n
  Ekgp38n Ekgp39n Ekgp40n Ekgp41n Ekgp42n Ekgp43n Ekgp44n Ekgp45n Ekgp46n Ekgp47n Ekgp48n Ekgp49n
  Ekgp50n Ekgp51n Ekgp52n Ekgp53n Ekgp54n Ekgp55n Ekgp56n Ekgp57n Ekgp58n Ekgp59n Ekgp60n Ekgp61n
  Ekgp62n Ekgp63n Ekgp64n Ekgp65n Ekgp66n Ekgp67n Ekgp68n Ekgp69n Ekgp70n Ekgp71n Ekgp72n Ekgp73n
  Ekgp74n Ekgp75n Ekgp76n Ekgp77n Ekgp78n Ekgp79n Ekgp80n Ekgs1n Ekgs2n Ekgs3n Ekgs4n Ekgs5n Ekgs6n
  Ekgs7n Ekgs8n Ekgs9n Ekgs10n Ekgs11n Ekgs12n Ekgs13n Ekgs14n Ekgs15n Ekgs16n Ekcl1n Ekcl2n Ekcl3n
  Ekcl4n Ekcl5n Ekcl6n
  (fun H => proj2 (andb_prop _ _ (eq_trans (eq_sym Ekgt6) H)))) as Lkn.
pose proof (IeeeUpward4MulLane.mul4_lane_full prec emax nan_plus nan_minus nan_mult nan_fma
  nan_opp nan_abs min_nl max_nl min_ok max_ok H4
  xu0 xu1 xu2 xu3 yu0 yu1 yu2 yu3 hgt6 hpp1u hpp2u hpp3u hpp4u hpp5u hpp6u hpp7u hpp8u hpp9u hpp10u
  hpp11u hpp12u hpc1u hpc2u hpc3u hpc4u hpc5u hpc6u hpc7u hpc8u hpc9u hpc10u hpl1u hpl2u hpl3u hpl4u
  hpl5u hpl6u hpl7u hpl8u hpl9u hpl10u hpl11u hpl12u hpl13u hpl14u hpl15u hpl16u hpl17u hpl18u hpl19u
  hpl20u hpl21u hpl22u hpl23u hpl24u hpl25u hpl26u hpl27u hpl28u hpl29u hpl30u hpl31u hpl32u hpl33u
  hpl34u hpl35u hpl36u hpl37u hpl38u hpl39u hpl40u hpl41u hpl42u hpl43u hpl44u hpl45u hpl46u hpl47u
  hpl48u hpl49u hpl50u hpl51u hpr1u hpr2u hpr3u hpr4u hpr5u hpr6u hpr7u hpr8u hpr9u hpr10u hpr11u
  hpr12u hpr13u hpr14u hpr15u hpr16u hpr17u hpr18u hpr19u hpr20u hpr21u hpr22u hpr23u hpr24u hpr25u
  hpr26u hpr27u hpr28u hpr29u hpr30u hpr31u hpr32u hpr33u hpr34u hpr35u hpr36u hpr37u hpr38u hpr39u
  hpr40u hg1u hg2u hgt1u hgt2u hgt3u hgt4u hgt5u hgp1u hgp2u hgp3u hgp4u hgp5u hgp6u hgp7u hgp8u hgp9u
  hgp10u hgp11u hgp12u hgp13u hgp14u hgp15u hgp16u hgp17u hgp18u hgp19u hgp20u hgp21u hgp22u hgp23u
  hgp24u hgp25u hgp26u hgp27u hgp28u hgp29u hgp30u hgp31u hgp32u hgp33u hgp34u hgp35u hgp36u hgp37u
  hgp38u hgp39u hgp40u hgp41u hgp42u hgp43u hgp44u hgp45u hgp46u hgp47u hgp48u hgp49u hgp50u hgp51u
  hgp52u hgp53u hgp54u hgp55u hgp56u hgp57u hgp58u hgp59u hgp60u hgp61u hgp62u hgp63u hgp64u hgp65u
  hgp66u hgp67u hgp68u hgp69u hgp70u hgp71u hgp72u hgp73u hgp74u hgp75u hgp76u hgp77u hgp78u hgp79u
  hgp80u hgs1u hgs2u hgs3u hgs4u hgs5u hgs6u hgs7u hgs8u hgs9u hgs10u hgs11u hgs12u hgs13u hgs14u
  hgs15u hgs16u hcl1u hcl2u hcl3u hcl4u hcl5u hcl6u Ehpp1u Ehpp2u Ehpp3u Ehpp4u Ehpp5u Ehpp6u Ehpp7u
  Ehpp8u Ehpp9u Ehpp10u Ehpp11u Ehpp12u Ehpc1u Ehpc2u Ehpc3u Ehpc4u Ehpc5u Ehpc6u Ehpc7u Ehpc8u Ehpc9u
  Ehpc10u Ehpl1u Ehpl2u Ehpl3u Ehpl4u Ehpl5u Ehpl6u Ehpl7u Ehpl8u Ehpl9u Ehpl10u Ehpl11u Ehpl12u
  Ehpl13u Ehpl14u Ehpl15u Ehpl16u Ehpl17u Ehpl18u Ehpl19u Ehpl20u Ehpl21u Ehpl22u Ehpl23u Ehpl24u
  Ehpl25u Ehpl26u Ehpl27u Ehpl28u Ehpl29u Ehpl30u Ehpl31u Ehpl32u Ehpl33u Ehpl34u Ehpl35u Ehpl36u
  Ehpl37u Ehpl38u Ehpl39u Ehpl40u Ehpl41u Ehpl42u Ehpl43u Ehpl44u Ehpl45u Ehpl46u Ehpl47u Ehpl48u
  Ehpl49u Ehpl50u Ehpl51u Ehpr1u Ehpr2u Ehpr3u Ehpr4u Ehpr5u Ehpr6u Ehpr7u Ehpr8u Ehpr9u Ehpr10u
  Ehpr11u Ehpr12u Ehpr13u Ehpr14u Ehpr15u Ehpr16u Ehpr17u Ehpr18u Ehpr19u Ehpr20u Ehpr21u Ehpr22u
  Ehpr23u Ehpr24u Ehpr25u Ehpr26u Ehpr27u Ehpr28u Ehpr29u Ehpr30u Ehpr31u Ehpr32u Ehpr33u Ehpr34u
  Ehpr35u Ehpr36u Ehpr37u Ehpr38u Ehpr39u Ehpr40u Ehg1u Ehg2u Ehgt1u Ehgt2u Ehgt3u Ehgt4u Ehgt5u
  Ehgp1u Ehgp2u Ehgp3u Ehgp4u Ehgp5u Ehgp6u Ehgp7u Ehgp8u Ehgp9u Ehgp10u Ehgp11u Ehgp12u Ehgp13u
  Ehgp14u Ehgp15u Ehgp16u Ehgp17u Ehgp18u Ehgp19u Ehgp20u Ehgp21u Ehgp22u Ehgp23u Ehgp24u Ehgp25u
  Ehgp26u Ehgp27u Ehgp28u Ehgp29u Ehgp30u Ehgp31u Ehgp32u Ehgp33u Ehgp34u Ehgp35u Ehgp36u Ehgp37u
  Ehgp38u Ehgp39u Ehgp40u Ehgp41u Ehgp42u Ehgp43u Ehgp44u Ehgp45u Ehgp46u Ehgp47u Ehgp48u Ehgp49u
  Ehgp50u Ehgp51u Ehgp52u Ehgp53u Ehgp54u Ehgp55u Ehgp56u Ehgp57u Ehgp58u Ehgp59u Ehgp60u Ehgp61u
  Ehgp62u Ehgp63u Ehgp64u Ehgp65u Ehgp66u Ehgp67u Ehgp68u Ehgp69u Ehgp70u Ehgp71u Ehgp72u Ehgp73u
  Ehgp74u Ehgp75u Ehgp76u Ehgp77u Ehgp78u Ehgp79u Ehgp80u Ehgs1u Ehgs2u Ehgs3u Ehgs4u Ehgs5u Ehgs6u
  Ehgs7u Ehgs8u Ehgs9u Ehgs10u Ehgs11u Ehgs12u Ehgs13u Ehgs14u Ehgs15u Ehgs16u Ehcl1u Ehcl2u Ehcl3u
  Ehcl4u Ehcl5u Ehcl6u
  (fun H => proj1 (andb_prop _ _ (eq_trans (eq_sym Ehgt6) H)))) as Lhu.
pose proof (IeeeUpward4MulLane.mul4_lane_full prec emax nan_plus nan_minus nan_mult nan_fma
  nan_opp nan_abs min_nl max_nl min_ok max_ok H4
  xu0 xu1 xu2 xu3 yn0 yn1 yn2 yn3 hgt6 hpp1n hpp2n hpp3n hpp4n hpp5n hpp6n hpp7n hpp8n hpp9n hpp10n
  hpp11n hpp12n hpc1n hpc2n hpc3n hpc4n hpc5n hpc6n hpc7n hpc8n hpc9n hpc10n hpl1n hpl2n hpl3n hpl4n
  hpl5n hpl6n hpl7n hpl8n hpl9n hpl10n hpl11n hpl12n hpl13n hpl14n hpl15n hpl16n hpl17n hpl18n hpl19n
  hpl20n hpl21n hpl22n hpl23n hpl24n hpl25n hpl26n hpl27n hpl28n hpl29n hpl30n hpl31n hpl32n hpl33n
  hpl34n hpl35n hpl36n hpl37n hpl38n hpl39n hpl40n hpl41n hpl42n hpl43n hpl44n hpl45n hpl46n hpl47n
  hpl48n hpl49n hpl50n hpl51n hpr1n hpr2n hpr3n hpr4n hpr5n hpr6n hpr7n hpr8n hpr9n hpr10n hpr11n
  hpr12n hpr13n hpr14n hpr15n hpr16n hpr17n hpr18n hpr19n hpr20n hpr21n hpr22n hpr23n hpr24n hpr25n
  hpr26n hpr27n hpr28n hpr29n hpr30n hpr31n hpr32n hpr33n hpr34n hpr35n hpr36n hpr37n hpr38n hpr39n
  hpr40n hg1n hg2n hgt1n hgt2n hgt3n hgt4n hgt5n hgp1n hgp2n hgp3n hgp4n hgp5n hgp6n hgp7n hgp8n hgp9n
  hgp10n hgp11n hgp12n hgp13n hgp14n hgp15n hgp16n hgp17n hgp18n hgp19n hgp20n hgp21n hgp22n hgp23n
  hgp24n hgp25n hgp26n hgp27n hgp28n hgp29n hgp30n hgp31n hgp32n hgp33n hgp34n hgp35n hgp36n hgp37n
  hgp38n hgp39n hgp40n hgp41n hgp42n hgp43n hgp44n hgp45n hgp46n hgp47n hgp48n hgp49n hgp50n hgp51n
  hgp52n hgp53n hgp54n hgp55n hgp56n hgp57n hgp58n hgp59n hgp60n hgp61n hgp62n hgp63n hgp64n hgp65n
  hgp66n hgp67n hgp68n hgp69n hgp70n hgp71n hgp72n hgp73n hgp74n hgp75n hgp76n hgp77n hgp78n hgp79n
  hgp80n hgs1n hgs2n hgs3n hgs4n hgs5n hgs6n hgs7n hgs8n hgs9n hgs10n hgs11n hgs12n hgs13n hgs14n
  hgs15n hgs16n hcl1n hcl2n hcl3n hcl4n hcl5n hcl6n Ehpp1n Ehpp2n Ehpp3n Ehpp4n Ehpp5n Ehpp6n Ehpp7n
  Ehpp8n Ehpp9n Ehpp10n Ehpp11n Ehpp12n Ehpc1n Ehpc2n Ehpc3n Ehpc4n Ehpc5n Ehpc6n Ehpc7n Ehpc8n Ehpc9n
  Ehpc10n Ehpl1n Ehpl2n Ehpl3n Ehpl4n Ehpl5n Ehpl6n Ehpl7n Ehpl8n Ehpl9n Ehpl10n Ehpl11n Ehpl12n
  Ehpl13n Ehpl14n Ehpl15n Ehpl16n Ehpl17n Ehpl18n Ehpl19n Ehpl20n Ehpl21n Ehpl22n Ehpl23n Ehpl24n
  Ehpl25n Ehpl26n Ehpl27n Ehpl28n Ehpl29n Ehpl30n Ehpl31n Ehpl32n Ehpl33n Ehpl34n Ehpl35n Ehpl36n
  Ehpl37n Ehpl38n Ehpl39n Ehpl40n Ehpl41n Ehpl42n Ehpl43n Ehpl44n Ehpl45n Ehpl46n Ehpl47n Ehpl48n
  Ehpl49n Ehpl50n Ehpl51n Ehpr1n Ehpr2n Ehpr3n Ehpr4n Ehpr5n Ehpr6n Ehpr7n Ehpr8n Ehpr9n Ehpr10n
  Ehpr11n Ehpr12n Ehpr13n Ehpr14n Ehpr15n Ehpr16n Ehpr17n Ehpr18n Ehpr19n Ehpr20n Ehpr21n Ehpr22n
  Ehpr23n Ehpr24n Ehpr25n Ehpr26n Ehpr27n Ehpr28n Ehpr29n Ehpr30n Ehpr31n Ehpr32n Ehpr33n Ehpr34n
  Ehpr35n Ehpr36n Ehpr37n Ehpr38n Ehpr39n Ehpr40n Ehg1n Ehg2n Ehgt1n Ehgt2n Ehgt3n Ehgt4n Ehgt5n
  Ehgp1n Ehgp2n Ehgp3n Ehgp4n Ehgp5n Ehgp6n Ehgp7n Ehgp8n Ehgp9n Ehgp10n Ehgp11n Ehgp12n Ehgp13n
  Ehgp14n Ehgp15n Ehgp16n Ehgp17n Ehgp18n Ehgp19n Ehgp20n Ehgp21n Ehgp22n Ehgp23n Ehgp24n Ehgp25n
  Ehgp26n Ehgp27n Ehgp28n Ehgp29n Ehgp30n Ehgp31n Ehgp32n Ehgp33n Ehgp34n Ehgp35n Ehgp36n Ehgp37n
  Ehgp38n Ehgp39n Ehgp40n Ehgp41n Ehgp42n Ehgp43n Ehgp44n Ehgp45n Ehgp46n Ehgp47n Ehgp48n Ehgp49n
  Ehgp50n Ehgp51n Ehgp52n Ehgp53n Ehgp54n Ehgp55n Ehgp56n Ehgp57n Ehgp58n Ehgp59n Ehgp60n Ehgp61n
  Ehgp62n Ehgp63n Ehgp64n Ehgp65n Ehgp66n Ehgp67n Ehgp68n Ehgp69n Ehgp70n Ehgp71n Ehgp72n Ehgp73n
  Ehgp74n Ehgp75n Ehgp76n Ehgp77n Ehgp78n Ehgp79n Ehgp80n Ehgs1n Ehgs2n Ehgs3n Ehgs4n Ehgs5n Ehgs6n
  Ehgs7n Ehgs8n Ehgs9n Ehgs10n Ehgs11n Ehgs12n Ehgs13n Ehgs14n Ehgs15n Ehgs16n Ehcl1n Ehcl2n Ehcl3n
  Ehcl4n Ehcl5n Ehcl6n
  (fun H => proj2 (andb_prop _ _ (eq_trans (eq_sym Ehgt6) H)))) as Lhn.
(* the lexmax of k and h, on each side *)
pose proof (IeeeUpward4MulSteps.lexmax4 prec emax nan_plus nan_minus nan_mult nan_fma nan_opp
  nan_abs min_nl max_nl min_ok max_ok
  kgs13u kcl4u kcl5u kcl6u hgs13u hcl4u hcl5u hcl6u lx1u lx2u lx3u lx4u lx5u lx6u lx7u lx8u lx9u
  lx10u lx11u lx12u lx13u lx14u lx15u lx16u lx17u Elx1u Elx2u Elx3u Elx4u Elx5u Elx6u Elx7u Elx8u
  Elx9u Elx10u Elx11u Elx12u Elx13u Elx14u Elx15u Elx16u Elx17u) as LXu.
pose proof (IeeeUpward4MulSteps.lexmax4 prec emax nan_plus nan_minus nan_mult nan_fma nan_opp
  nan_abs min_nl max_nl min_ok max_ok
  kgs13n kcl4n kcl5n kcl6n hgs13n hcl4n hcl5n hcl6n lx1n lx2n lx3n lx4n lx5n lx6n lx7n lx8n lx9n
  lx10n lx11n lx12n lx13n lx14n lx15n lx16n lx17n Elx1n Elx2n Elx3n Elx4n Elx5n Elx6n Elx7n Elx8n
  Elx9n Elx10n Elx11n Elx12n Elx13n Elx14n Elx15n Elx16n Elx17n) as LXn.
(* what the conclusion reads: the selects, the tests and the outputs *)
clear -
  Lfu Lfn Lku Lkn Lhu Lhn LXu LXn Esp Ebx Eax Edy Ecy Enax Exneg Enbx Exz Ency Eyneg Endy Eyz Epa1u
  Epa1n Epa2u Epa2n Epa3u Epa3n Epa4u Epa4n Epb1u Epb1n Epb2u Epb2n Epb3u Epb3n Epb4u Epb4n Epq1u
  Epq1n Epq2u Epq2n Epq3u Epq3n Epq4u Epq4n Eqa1u Eqa1n Eqa2u Eqa2n Eqa3u Eqa3n Eqa4u Eqa4n Eqb1u
  Eqb1n Eqb2u Eqb2n Eqb3u Eqb3n Eqb4u Eqb4n Eqc1u Eqc1n Eqc2u Eqc2n Eqc3u Eqc3n Eqc4u Eqc4n Esap
  Esan Esa Esbp Esbn Esb Efa1u Efa1n Efa2u Efa2n Efa3u Efa3n Efa4u Efa4n Efb1u Efb1n Efb2u Efb2n
  Efb3u Efb3n Efb4u Efb4n Eqd1u Eqd1n Eqd2u Eqd2n Eqd3u Eqd3n Eqd4u Eqd4n Eqq1u Eqq1n Eqq2u Eqq2n
  Eqq3u Eqq3n Eqq4u Eqq4n Efpp1u Efpp1n Efg1u Efg1n Efg2u Efg2n Efg3u Efg3n Efbig Ekpp1u Ekpp1n
  Ekg1u Ekg1n Ekg2u Ekg2n Ekg3u Ekg3n Ekbig Ehpp1u Ehpp1n Ehg1u Ehg1n Ehg2u Ehg2n Ehg3u Ehg3n Ehbig
  Ezz Enzz Efsmall Eok Ekhbig Ekhsmall Eokz Eth1u Eth1n Eth2u Eth2n Eth3u Eth3n Eth4u Eth4n Ezu0
  Ezn0 Ezu1 Ezn1 Ezu2 Ezn2 Ezu3 Ezn3.
subst.
unfold mul4_parts. cbv zeta.
eexists. eexists.
exists
  fgs13u, fcl4u, fcl5u, fcl6u, fgs13n, fcl4n, fcl5n, fcl6n, kgs13u, kcl4u, kcl5u, kcl6u, kgs13n,
  kcl4n, kcl5n, kcl6n, hgs13u, hcl4u, hcl5u, hcl6u, hgs13n, hcl4n, hcl5n, hcl6n, lx14u, lx15u,
  lx16u, lx17u, lx14n, lx15n, lx16n, lx17n, su0, su1, su2, su3, sn0, sn1, sn2, sn3.
split; [reflexivity|]. split; [reflexivity|].
split; [exact Esp|].
split; [exact Lfu|].
split; [exact Lfn|].
split; [exact Lku|].
split; [exact Lkn|].
split; [exact Lhu|].
split; [exact Lhn|].
split; [exact LXu|]. split; [exact LXn|].
repeat (split; [reflexivity|]). reflexivity.
Qed.

End Walk.
