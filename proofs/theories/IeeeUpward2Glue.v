(* The glue between a generated two-limb kernel and the bridge rounded upward: one worked
   example, upward_add_2 (docs/developer/design/upward-multi.md, "The two models", step "in
   range"), for the proofs of the two-limb kernels to repeat.

   What is proved, for the sum of two intervals of two limbs (gen/kernels/upward_add_2.kernel,
   proofs/gen/Upward2Model.v):
   - upward_add_2_run: the generated function is a run of the bridge's IEEE program
     (IeeeBridgeUp.urunB) on the listing written as data, upward_add_2_prog: its four outputs
     are the values at four positions of the run. For every choice of the bridge's variables
     that the kernel does not use (the NaN functions of mul_ru, neg and fma_ru, the tests le0,
     lt0, same).
   - upward_add_2_bridge: through bridge_up, for finite limbs whose real run stays below
     2^emax (the hypotheses below_emax on the rounded values of each lane), the outputs are
     finite and have the values of the real-model function Upward2RealSumKernels.add_2: the
     heads are add_2's, and each second limb is add_2's when its head is below Omega in
     magnitude, 0 otherwise (the listing's specials: the select on big).
   - upward_add_2_real: when both heads are below Omega, the outputs read as a register ARE
     add_2 of the operands, so the real-model theorem add_2_correct applies to them: the
     result is canonical in the real model and contains every sum of members.
   Nothing here is about special values (NaN or infinite limbs), overflow or the IEEE
   statement upward_add_2_spec (proofs/gen/Upward2Statements.v): those are the other steps of
   the kernel's proof (the design page, "Each kernel's theorem then splits into").

   How to repeat it for another kernel K (the recipe of IeeeBridgeUp.v's header, as it went
   here):
   1. K_prog, the listing as a list of uinstr. Positions: the arguments of K's definition in
      Upward2Model.v, in its order (bound-major: xuh xul xnh xnl, then yuh ...), then the
      constants of the listing (here const inf, const max, 0), then one position per `let`
      of the generated definition, in its order (a pair line is two lets, lane 0 first). A
      select is Usel, an eq Ueq, a not Unot, and so on (the table of uinstr). A call of
      another kernel is written inline (its lets at that place). Writing the positions by
      hand is error-prone; K_run (step 2) checks them, so a mistake is a failed reflexivity,
      not a false theorem.
   2. K_run: K applied to the arguments = the tuple of `ufl prec emax (urunB ... K_prog
      K_in) k` at the output positions, proved by
        cbv [K urunB urun ustepB ufl ubo getF getB nth app K_prog]; reflexivity.
      The generated selects are `if m then a else b`, which ustepB builds for Usel. Quantify
      over the bridge's variables that K does not use, as upward_add_2_run does.
   3. The real inputs: urel_inputs on K_in, then upward_xval_finite on every finite argument
      and on const max (IeeeUpwardOps2.cmax_finite: the real input is XFin (val cmax), which
      bu_range bounds by abs_B2R_lt_emax), and `change` for const inf (XInf false) and 0
      (XFin 0).
   4. bridge_up, instantiated with K's variables and, for the others, any value of their
      type with its property: here the NaN function of fma_ru is made from nan_plus, and
      le0, lt0, same are the IEEE comparisons le0_cmp, lt0_cmp, same_cmp with
      IeeeUpwardBits's le0_cmp_ok, lt0_cmp_ok, same_cmp_ok. Protect the IEEE run with `set`
      (it must stay folded, so that the facts bridge_read gives are about the terms of the
      goal), then compute the real run with
        cbv [urunR urun ustepR rarith2 rarith3 rmap rminmax rcmp rsign rsame rbool2 rnot
             rsel rlimb rmaskv xmin_r xmax_r xnanb xzeronan xunord xlt xle xeq xabs xopp
             nth app Statements.RU K_prog] in B.
      Every value is then written with Flocq's round, Rmin, Rmax, Rabs and the tests
      Rlt_bool, ...; a select whose mask is a test is resolved by a case on it
      (`destruct (Rlt_bool ...) eqn:E`, found by matching the goal after `revert B`). Write
      the real-model function of the goal the same way, at the start (cbv zeta, then cbv of
      the real model's definitions, its add_up and sub_up included): the two are then the
      same terms, so that E, its bound val cmax rewritten to omega (cmax_val), rewrites the
      goal's test, and every later step is syntactic. Do not relate the two by `change` or
      any other conversion of terms that may differ: a conversion of two different nests of
      roundings takes very long to fail (minutes here). A listing with le0, lt0 or same on
      values that may be zeros needs bridge_up_forall instead (IeeeBridgeUp.abs_sel_bridge).
   5. The range: the hypotheses state that every value the listing rounds up (in the real
      model, per lane) is below 2^emax: below_emax of a list written with the listing's
      names, as add_2_lane_rounded. Split them into one hypothesis per value (Forall_inv),
      then bu_range discharges the computed run: the inputs and const max (finite limbs),
      the other constants, the rounded values, and the minima, maxima and absolute values of
      those. That list is what the kernel's lemma of magnitudes (M6, M7) must establish from
      the operands' heads.
   6. bridge_read at the output positions gives finite limbs with the real run's values,
      which are those of the real-model function written out (`reflexivity`, syntactic); its
      registers are written mkR (mkV uh nh) (mkV ul nl) (Upward2RealDefs.v: lane 0 the upper
      bound, lane 1 the negated lower bound).
   The Local Strategy below keeps the checks at Qed short. On an AMD EPYC 7452, the file
   compiles in about 20 seconds: 14 for the tactics of upward_add_2_bridge, 6 for its Qed. *)
From Stdlib Require Import Reals ZArith List Bool Lia Lra.
From Flocq Require Import Core Binary.
From Kairn.Gen Require Import Statements.
From Kairn Require Import IeeeVocabulary IeeeUpwardVocabulary IeeeBridgeUp.
From Kairn Require IeeeOperations IeeeUpwardOperations IeeeUpwardOps2 IeeeUpwardBits.
From Kairn Require Upward2RealSum.
From Kairn Require Import Upward2RealDefs Upward2RealSumKernels.
From Kairn.Gen Require Upward2Model.
Import ListNotations.
Open Scope R_scope.

(** * The listing as a program *)

(* upward_add_2 of gen/kernels/upward_add_2.kernel, in the order of Upward2Model.upward_add_2.
   Inputs: xuh (0), xul (1), xnh (2), xnl (3), yuh (4), yul (5), ynh (6), ynl (7), const inf
   (8), const max (9), 0 (10). Outputs: zuh (63), zul (71), znh (64), znl (72). *)
Definition upward_add_2_prog : list uinstr :=
  [(* (s, e) = two_sum(xh, yh) *)
   Uadd 0 4;       (* 11 su   = add_ru(xuh, yuh) *)
   Uadd 2 6;       (* 12 sn   = add_ru(xnh, ynh) *)
   Usub 0 11;      (* 13 ar1u = sub_ru(xuh, su) *)
   Usub 2 12;      (* 14 ar1n = sub_ru(xnh, sn) *)
   Uadd 13 4;      (* 15 at1u = add_ru(ar1u, yuh) *)
   Uadd 14 6;      (* 16 at1n = add_ru(ar1n, ynh) *)
   Usub 4 11;      (* 17 ar2u = sub_ru(yuh, su) *)
   Usub 6 12;      (* 18 ar2n = sub_ru(ynh, sn) *)
   Uadd 17 0;      (* 19 at2u = add_ru(ar2u, xuh) *)
   Uadd 18 2;      (* 20 at2n = add_ru(ar2n, xnh) *)
   Umin 15 19;     (* 21 eu   = min_nl(at1u, at2u) *)
   Umin 16 20;     (* 22 en   = min_nl(at1n, at2n) *)
   (* (t, f) = two_sum_nonpos(xl, yl) *)
   Umin 1 5;       (* 23 lou  = min_nl(xul, yul) *)
   Umin 3 7;       (* 24 lon  = min_nl(xnl, ynl) *)
   Umax 1 5;       (* 25 hiu  = max_nl(xul, yul) *)
   Umax 3 7;       (* 26 hin  = max_nl(xnl, ynl) *)
   Uadd 23 25;     (* 27 tu   = add_ru(lou, hiu) *)
   Uadd 24 26;     (* 28 tn   = add_ru(lon, hin) *)
   Usub 23 27;     (* 29 bru  = sub_ru(lou, tu) *)
   Usub 24 28;     (* 30 brn  = sub_ru(lon, tn) *)
   Uadd 29 25;     (* 31 fu   = add_ru(bru, hiu) *)
   Uadd 30 26;     (* 32 fn   = add_ru(brn, hin) *)
   Uadd 21 27;     (* 33 cu   = add_ru(eu, tu) *)
   Uadd 22 28;     (* 34 cn   = add_ru(en, tn) *)
   (* (v, g) = two_sum(s, c) *)
   Uadd 11 33;     (* 35 vu   = add_ru(su, cu) *)
   Uadd 12 34;     (* 36 vn   = add_ru(sn, cn) *)
   Usub 11 35;     (* 37 cr1u = sub_ru(su, vu) *)
   Usub 12 36;     (* 38 cr1n = sub_ru(sn, vn) *)
   Uadd 37 33;     (* 39 ct1u = add_ru(cr1u, cu) *)
   Uadd 38 34;     (* 40 ct1n = add_ru(cr1n, cn) *)
   Usub 33 35;     (* 41 cr2u = sub_ru(cu, vu) *)
   Usub 34 36;     (* 42 cr2n = sub_ru(cn, vn) *)
   Uadd 41 11;     (* 43 ct2u = add_ru(cr2u, su) *)
   Uadd 42 12;     (* 44 ct2n = add_ru(cr2n, sn) *)
   Umin 39 43;     (* 45 gu   = min_nl(ct1u, ct2u) *)
   Umin 40 44;     (* 46 gn   = min_nl(ct1n, ct2n) *)
   Uadd 31 45;     (* 47 wu   = add_ru(fu, gu) *)
   Uadd 32 46;     (* 48 wn   = add_ru(fn, gn) *)
   (* (z1, z2) = two_sum(v, w) *)
   Uadd 35 47;     (* 49 hu   = add_ru(vu, wu) *)
   Uadd 36 48;     (* 50 hn   = add_ru(vn, wn) *)
   Usub 35 49;     (* 51 dr1u = sub_ru(vu, hu) *)
   Usub 36 50;     (* 52 dr1n = sub_ru(vn, hn) *)
   Uadd 51 47;     (* 53 dt1u = add_ru(dr1u, wu) *)
   Uadd 52 48;     (* 54 dt1n = add_ru(dr1n, wn) *)
   Usub 47 49;     (* 55 dr2u = sub_ru(wu, hu) *)
   Usub 48 50;     (* 56 dr2n = sub_ru(wn, hn) *)
   Uadd 55 35;     (* 57 dt2u = add_ru(dr2u, vu) *)
   Uadd 56 36;     (* 58 dt2n = add_ru(dr2n, vn) *)
   Umin 53 57;     (* 59 lu   = min_nl(dt1u, dt2u) *)
   Umin 54 58;     (* 60 ln   = min_nl(dt1n, dt2n) *)
   (* the specials *)
   Ueq 11 8;       (* 61 siu  = eq(su, const inf) *)
   Ueq 12 8;       (* 62 sin  = eq(sn, const inf) *)
   Usel 61 8 49;   (* 63 zuh  = select(siu, const inf, hu) *)
   Usel 62 8 50;   (* 64 znh  = select(sin, const inf, hn) *)
   Uabs 63;        (* 65 mau  = abs(zuh) *)
   Uabs 64;        (* 66 man  = abs(znh) *)
   Ult 65 9;       (* 67 mku  = lt(mau, const max) *)
   Ult 66 9;       (* 68 mkn  = lt(man, const max) *)
   Unot 67;        (* 69 mbu  = not(mku) *)
   Unot 68;        (* 70 mbn  = not(mkn) *)
   Usel 69 10 59;  (* 71 zul  = select(mbu, 0, lu) *)
   Usel 70 10 60]. (* 72 znl  = select(mbn, 0, ln) *)

(** * The range hypothesis, in the real model *)

(* Every real number of l is below 2^emax in magnitude. *)
Definition below_emax (emax : Z) (l : list R) : Prop :=
  Forall (fun r => Rabs r < bpow radix2 emax) l.

(* The values one lane of upward_add_2 rounds up, in the real model (RU of Statements.v), with
   the names of the listing: the twenty results of add_ru and sub_ru of the lane (its five
   minima and maxima are not listed: each is one of its operands). On the lane of the upper
   bounds, xh xl yh yl are xuh xul yuh yul; on the other, xnh xnl ynh ynl. *)
Definition add_2_lane_rounded (emin prec : Z) (xh xl yh yl : R) : list R :=
  let s := RU emin prec (xh + yh) in
  let ar1 := RU emin prec (xh - s) in
  let at1 := RU emin prec (ar1 + yh) in
  let ar2 := RU emin prec (yh - s) in
  let at2 := RU emin prec (ar2 + xh) in
  let e := Rmin at1 at2 in
  let lo := Rmin xl yl in
  let hi := Rmax xl yl in
  let t := RU emin prec (lo + hi) in
  let br := RU emin prec (lo - t) in
  let f := RU emin prec (br + hi) in
  let c := RU emin prec (e + t) in
  let v := RU emin prec (s + c) in
  let cr1 := RU emin prec (s - v) in
  let ct1 := RU emin prec (cr1 + c) in
  let cr2 := RU emin prec (c - v) in
  let ct2 := RU emin prec (cr2 + s) in
  let g := Rmin ct1 ct2 in
  let w := RU emin prec (f + g) in
  let h := RU emin prec (v + w) in
  let dr1 := RU emin prec (v - h) in
  let dt1 := RU emin prec (dr1 + w) in
  let dr2 := RU emin prec (w - h) in
  let dt2 := RU emin prec (dr2 + v) in
  [s; ar1; at1; ar2; at2; t; br; f; c; v; cr1; ct1; cr2; ct2; w; h; dr1; dt1; dr2; dt2].

(* One hypothesis per value of a list below_emax: Rabs v < bpow radix2 emax, v as the list
   writes it (the lets substituted). *)
Ltac below_split H :=
  cbv [below_emax add_2_lane_rounded Statements.RU] in H;
  repeat (let K := fresh "Hr" in
          pose proof (Forall_inv H) as K; cbv beta in K; apply Forall_inv_tail in H);
  clear H.

(* The proof below writes both models' values with Flocq's round, Rmin and Rmax, and the
   conversions that check it (at Qed) compare a term computed lazily with one written out.
   Left to its default, the conversion may unfold round, Rmin and Rmax of the written-out side
   first, and the comparison of the unfolded terms grows with every nested rounding (the Qed
   of upward_add_2_bridge did not end within five minutes); marked opaque here, they are
   unfolded only when nothing else is left, and the two sides meet at their head (6 seconds).
   Local: this changes nothing outside this file. *)
Local Strategy opaque [round Rmin Rmax].

(** * The IEEE model *)

Section Glue.
Variable prec emax : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.
Context {prec_lt_emax_ : BinarySingleNaN.Prec_lt_emax prec emax}.

Notation float := (binary_float prec emax).
Notation nan_of := {x : float | is_nan prec emax x = true}.

(* The variables of Upward2Model.upward_add_2, and the properties of its minimum and maximum. *)
Variable nan_plus nan_minus : float -> float -> nan_of.
Variable nan_abs : float -> nan_of.
Variable min_nl max_nl : float -> float -> float.
Hypothesis min_ok : IeeeUpwardOperations.min_nl_ok prec emax min_nl.
Hypothesis max_ok : IeeeUpwardOperations.max_nl_ok prec emax max_nl.

Notation emin := (3 - emax - prec)%Z.
Notation pzero := (IeeeOperations.pzero prec emax).
Notation pinf := (IeeeOperations.pinf prec emax).
Notation cmax := (IeeeUpwardOperations.cmax prec emax).

(* The inputs of the program: the arguments, then const inf, const max and 0. *)
Definition upward_add_2_in (xuh xul xnh xnl yuh yul ynh ynl : float) : list (uval float) :=
  [Limb xuh; Limb xul; Limb xnh; Limb xnl; Limb yuh; Limb yul; Limb ynh; Limb ynl;
   Limb pinf; Limb cmax; Limb pzero].

(* Step 2: the generated function is the run of the program, whatever the bridge's variables
   that it does not use. *)
Lemma upward_add_2_run :
  forall (nan_mult : float -> float -> nan_of) (nan_opp : float -> nan_of)
         (nan_fma : float -> float -> float -> nan_of)
         (le0 lt0 : float -> bool) (same : float -> float -> bool)
         (xuh xul xnh xnl yuh yul ynh ynl : float),
  Upward2Model.upward_add_2 prec emax nan_plus nan_minus nan_abs min_nl max_nl
    xuh xul xnh xnl yuh yul ynh ynl =
  (ufl prec emax (urunB prec emax nan_plus nan_minus nan_mult nan_opp nan_abs nan_fma
                    min_nl max_nl le0 lt0 same upward_add_2_prog
                    (upward_add_2_in xuh xul xnh xnl yuh yul ynh ynl)) 63,
   ufl prec emax (urunB prec emax nan_plus nan_minus nan_mult nan_opp nan_abs nan_fma
                    min_nl max_nl le0 lt0 same upward_add_2_prog
                    (upward_add_2_in xuh xul xnh xnl yuh yul ynh ynl)) 71,
   ufl prec emax (urunB prec emax nan_plus nan_minus nan_mult nan_opp nan_abs nan_fma
                    min_nl max_nl le0 lt0 same upward_add_2_prog
                    (upward_add_2_in xuh xul xnh xnl yuh yul ynh ynl)) 64,
   ufl prec emax (urunB prec emax nan_plus nan_minus nan_mult nan_opp nan_abs nan_fma
                    min_nl max_nl le0 lt0 same upward_add_2_prog
                    (upward_add_2_in xuh xul xnh xnl yuh yul ynh ynl)) 72).
Proof.
intros.
cbv [Upward2Model.upward_add_2 urunB urun ustepB ufl ubo getF getB nth app upward_add_2_prog
     upward_add_2_in].
reflexivity.
Qed.

(* Steps 3 to 6: in range, the outputs have the values of the real-model function add_2. *)
Theorem upward_add_2_bridge :
  forall xuh xul xnh xnl yuh yul ynh ynl : float,
  finite xuh -> finite xul -> finite xnh -> finite xnl ->
  finite yuh -> finite yul -> finite ynh -> finite ynl ->
  below_emax emax (add_2_lane_rounded emin prec (val xuh) (val xul) (val yuh) (val yul)) ->
  below_emax emax (add_2_lane_rounded emin prec (val xnh) (val xnl) (val ynh) (val ynl)) ->
  let z := add_2 emin prec (mkR (mkV (val xuh) (val xnh)) (mkV (val xul) (val xnl)))
                           (mkR (mkV (val yuh) (val ynh)) (mkV (val yul) (val ynl))) in
  let '(zuh, zul, znh, znl) :=
    Upward2Model.upward_add_2 prec emax nan_plus nan_minus nan_abs min_nl max_nl
      xuh xul xnh xnl yuh yul ynh ynl in
  finite zuh /\ finite zul /\ finite znh /\ finite znl /\
  val zuh = lane0 (hreg z) /\
  val zul = (if Rlt_bool (Rabs (lane0 (hreg z))) (omega prec emax) then lane0 (lreg z) else 0) /\
  val znh = lane1 (hreg z) /\
  val znl = (if Rlt_bool (Rabs (lane1 (hreg z))) (omega prec emax) then lane1 (lreg z) else 0).
Proof.
intros xuh xul xnh xnl yuh yul ynh ynl Fxuh Fxul Fxnh Fxnl Fyuh Fyul Fynh Fynl R0 R1.
(* the real-model function written out, its roundings as Flocq's round: the terms the real run
   computes below, so that every later step is syntactic (a conversion of two such terms that
   differ takes very long to fail) *)
cbv zeta.
cbv [add_2 Upward2RealSum.add_r Upward2RealSum.two_sum Upward2RealSum.two_sum_nonpos
     Upward2RealSum.fast_two_sum Upward2RealSum.add_up Upward2RealSum.sub_up
     lane0 lane1 hreg lreg fst snd].
(* the variables the kernel does not use *)
pose (nf := fun (a b : float) (_ : float) => nan_plus a b).
pose (le0c := IeeeUpwardOperations.le0_cmp prec emax).
pose (lt0c := IeeeUpwardOperations.lt0_cmp prec emax).
pose (samec := IeeeUpwardOperations.same_cmp prec emax).
(* step 2 *)
rewrite (upward_add_2_run nan_plus nan_abs nf le0c lt0c samec).
cbv beta iota.
(* step 3 *)
assert (In := urel_inputs prec emax (upward_add_2_in xuh xul xnh xnl yuh yul ynh ynl)).
cbn [map uinput upward_add_2_in] in In.
rewrite (upward_xval_finite prec emax xuh Fxuh), (upward_xval_finite prec emax xul Fxul),
  (upward_xval_finite prec emax xnh Fxnh), (upward_xval_finite prec emax xnl Fxnl),
  (upward_xval_finite prec emax yuh Fyuh), (upward_xval_finite prec emax yul Fyul),
  (upward_xval_finite prec emax ynh Fynh), (upward_xval_finite prec emax ynl Fynl),
  (upward_xval_finite prec emax cmax (IeeeUpwardOps2.cmax_finite prec emax)) in In.
change (xval pinf) with (XInf false) in In. change (xval pzero) with (XFin 0) in In.
(* step 4 *)
assert (B := bridge_up prec emax nan_plus nan_minus nan_plus nan_abs nan_abs nf
               min_nl max_nl le0c lt0c samec min_ok max_ok
               (IeeeUpwardBits.le0_cmp_ok prec emax) (IeeeUpwardBits.lt0_cmp_ok prec emax)
               (IeeeUpwardBits.same_cmp_ok prec emax) upward_add_2_prog _ _ In).
unfold upward_add_2_in.
set (BB := urunB prec emax nan_plus nan_minus nan_plus nan_abs nan_abs nf min_nl max_nl
             le0c lt0c samec upward_add_2_prog _) in *.
cbv [urunR urun ustepR rarith2 rarith3 rmap rminmax rcmp rsign rsame rbool2 rnot rsel rlimb
     rmaskv xmin_r xmax_r xnanb xzeronan xunord xlt xle xeq xabs xopp nth app Statements.RU
     upward_add_2_prog] in B.
(* step 5 *)
below_split R0. below_split R1.
revert B.
do 2 (match goal with
      | |- context [Rlt_bool (Rabs ?h) (val ?m)] =>
          let E := fresh "E" in destruct (Rlt_bool (Rabs h) (val m)) eqn:E
      end);
  intros B; cbv [negb] in B; specialize (B ltac:(bu_range));
  (* step 6 *)
  destruct (bridge_read prec emax _ _ 63 _ B eq_refl) as [F63 V63];
  destruct (bridge_read prec emax _ _ 71 _ B eq_refl) as [F71 V71];
  destruct (bridge_read prec emax _ _ 64 _ B eq_refl) as [F64 V64];
  destruct (bridge_read prec emax _ _ 72 _ B eq_refl) as [F72 V72];
  repeat match goal with
  | E : Rlt_bool _ (val cmax) = _ |- _ =>
      rewrite (IeeeUpwardOps2.cmax_val prec emax) in E; rewrite E; clear E
  end;
  rewrite V63, V71, V64, V72;
  (split; [exact F63|]); (split; [exact F71|]); (split; [exact F64|]); (split; [exact F72|]);
  (split; [reflexivity|]); (split; [reflexivity|]); (split; [reflexivity|]); reflexivity.
Qed.

(* When both heads are below Omega, the outputs read as a register are add_2 of the operands,
   and the real-model theorem of add_2 applies to them: canonical in the real model, and every
   sum of members of the operands is a member. *)
Corollary upward_add_2_real :
  forall xuh xul xnh xnl yuh yul ynh ynl : float,
  finite xuh -> finite xul -> finite xnh -> finite xnl ->
  finite yuh -> finite yul -> finite ynh -> finite ynl ->
  below_emax emax (add_2_lane_rounded emin prec (val xuh) (val xul) (val yuh) (val yul)) ->
  below_emax emax (add_2_lane_rounded emin prec (val xnh) (val xnl) (val ynh) (val ynl)) ->
  let x := mkR (mkV (val xuh) (val xnh)) (mkV (val xul) (val xnl)) in
  let y := mkR (mkV (val yuh) (val ynh)) (mkV (val yul) (val ynl)) in
  Rabs (lane0 (hreg (add_2 emin prec x y))) < omega prec emax ->
  Rabs (lane1 (hreg (add_2 emin prec x y))) < omega prec emax ->
  let '(zuh, zul, znh, znl) :=
    Upward2Model.upward_add_2 prec emax nan_plus nan_minus nan_abs min_nl max_nl
      xuh xul xnh xnl yuh yul ynh ynl in
  finite zuh /\ finite zul /\ finite znh /\ finite znl /\
  mkR (mkV (val zuh) (val znh)) (mkV (val zul) (val znl)) = add_2 emin prec x y /\
  canonical emin prec (mkR (mkV (val zuh) (val znh)) (mkV (val zul) (val znl))) /\
  forall t s, mem x t -> mem y s ->
  mem (mkR (mkV (val zuh) (val znh)) (mkV (val zul) (val znl))) (t + s).
Proof.
intros xuh xul xnh xnl yuh yul ynh ynl Fxuh Fxul Fxnh Fxnl Fyuh Fyul Fynh Fynl R0 R1 x y H0 H1.
pose proof (upward_add_2_bridge xuh xul xnh xnl yuh yul ynh ynl
              Fxuh Fxul Fxnh Fxnl Fyuh Fyul Fynh Fynl R0 R1) as Hb.
cbv zeta in Hb.
change (mkR (mkV (val xuh) (val xnh)) (mkV (val xul) (val xnl))) with x in Hb.
change (mkR (mkV (val yuh) (val ynh)) (mkV (val yul) (val ynl))) with y in Hb.
rewrite (Rlt_bool_true _ _ H0), (Rlt_bool_true _ _ H1) in Hb.
revert Hb.
destruct (Upward2Model.upward_add_2 prec emax nan_plus nan_minus nan_abs min_nl max_nl
            xuh xul xnh xnl yuh yul ynh ynl) as [[[zuh zul] znh] znl].
cbv beta iota.
intros [Fuh [Ful [Fnh [Fnl [Vuh [Vul [Vnh Vnl]]]]]]].
assert (E : mkR (mkV (val zuh) (val znh)) (mkV (val zul) (val znl)) = add_2 emin prec x y).
{ rewrite Vuh, Vul, Vnh, Vnl. destruct (add_2 emin prec x y) as [[a b] [c d]]. reflexivity. }
destruct (add_2_correct emin prec x y) as [C M].
rewrite E. split; [exact Fuh|split; [exact Ful|split; [exact Fnh|split; [exact Fnl|]]]].
split; [reflexivity|split; [exact C|exact M]].
Qed.

End Glue.
