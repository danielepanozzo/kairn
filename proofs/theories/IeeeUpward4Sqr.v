(* The square of a state of four limbs of the round-up interval, upward_sqr_4
   (gen/kernels/upward_sqr_4.kernel; docs/developer/design/upward-k.md, "The products: the sums'
   direct argument" and "The minimum precision of the products"), in the IEEE model: the theorem
   of its generated statement, upward_sqr_4_correct, from precision 4.

   The walk (IeeeUpward4SqrWalk.upward_sqr_4_parts) gives the result in pieces: lane 0 multiplies
   M by M, M the lexicographic maximum of the two bounds, lane 1 multiplies m by -m, m the lower
   bound negated where its head tests <= 0, else the upper bound where its head tests <= 0, else
   0; the test ok of the two leading products chooses between the lanes and the slow path. Here:
   - on ok: the leading product of lane 0 is finite, so M's head is, and so are both heads of x (a
     head +infinity is the greater, the one M takes: sqr_heads); x is then nonempty with two upper
     expansions as bounds, M is one of them and at least both in value, so M's head is >= 0 and
     lane 0 is of the first kind of IeeeUpward4MulSteps (plus_kind), above every x x (sqr_u_lane);
     lane 1 is of the second kind (minus_kind), and minus it is below every x x (sqr_n_lane);
   - the four conclusions follow from those two bounds (unary_bounds, the shared lemma
     IeeeUpwardKFacts.upwardk_arith_facts with only the bounds of the range it uses);
   - otherwise the result is the slow path's, whose theorem
     (IeeeUpward4MulSpecial.upward_mul_special_4_correct, on x and x) gives the statement. *)
From Stdlib Require Import Reals ZArith List Bool Lia Lra Psatz.
From Flocq Require Import Core Binary.
From Kairn Require Import IeeeVocabulary IeeeIntervalVocabulary IeeeInterval1 IeeeDirected.
From Kairn Require Import IeeeUpwardVocabulary IeeeUpwardVocabulary2 IeeeUpwardVocabularyK.
From Kairn Require Import IeeeUpwardExact IeeeUpwardKFacts.
From Kairn Require IeeeOperations IeeeUpwardOperations.
From Kairn Require IeeeUpward4MulSteps IeeeUpward4MulWalk IeeeUpward4SqrWalk IeeeUpward4MulSpecial.
From Kairn Require IeeeUpward4Mul.
From Kairn.Gen Require Import Upward4Statements.
From Kairn.Gen Require Upward4Model.
Import ListNotations.
Open Scope R_scope.

Section Sqr4.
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
Hypothesis le0_ok : IeeeUpwardOperations.sign_ok prec emax le0.
Local Set Default Proof Using "All".

Notation Om := (omega prec emax).
Notation pzero := (IeeeOperations.pzero prec emax).
Notation pinf := (infinity prec emax false).
Notation fneg := (IeeeOperations.neg prec emax nan_opp).
Notation flt := (IeeeOperations.lt prec emax).
Notation feq := (IeeeOperations.eq prec emax).
Notation tot := (IeeeUpward4MulWalk.tot prec emax).
Notation small := (IeeeUpward4MulWalk.small prec emax nan_mult nan_abs).
Notation lane_good := (IeeeUpward4MulWalk.lane_good prec emax nan_mult nan_abs).
Notation sel_m := (IeeeUpward4SqrWalk.sel_m prec emax).
Notation plus_kind := (IeeeUpward4MulSteps.plus_kind prec).
Notation minus_kind := IeeeUpward4MulSteps.minus_kind.
Notation exp4 := (IeeeUpward4Mul.exp4 prec emax).
Notation sgn := IeeeUpward4Mul.sgn.

(* The lemmas of the product's proof, on this section's variables. *)
Local Notation fneg_finite' := (IeeeUpward4Mul.fneg_finite' prec emax nan_plus nan_minus nan_mult
  nan_fma nan_opp nan_abs nan_const min_nl max_nl min_ok max_ok le0 le0_ok).
Local Notation fneg_val := (IeeeUpward4Mul.fneg_val prec emax nan_plus nan_minus nan_mult
  nan_fma nan_opp nan_abs nan_const min_nl max_nl min_ok max_ok le0 le0_ok).
Local Notation tot_neg := (IeeeUpward4Mul.tot_neg prec emax nan_plus nan_minus nan_mult
  nan_fma nan_opp nan_abs nan_const min_nl max_nl min_ok max_ok le0 le0_ok).
Local Notation xval_tot := (IeeeUpward4Mul.xval_tot prec emax nan_plus nan_minus nan_mult
  nan_fma nan_opp nan_abs nan_const min_nl max_nl min_ok max_ok le0 le0_ok).
Local Notation val_k_tot := (IeeeUpward4Mul.val_k_tot prec emax nan_plus nan_minus nan_mult
  nan_fma nan_opp nan_abs nan_const min_nl max_nl min_ok max_ok le0 le0_ok).
Local Notation rle_inv := (IeeeUpward4Mul.rle_inv prec emax nan_plus nan_minus nan_mult
  nan_fma nan_opp nan_abs nan_const min_nl max_nl min_ok max_ok le0 le0_ok).
Local Notation small_fin := (IeeeUpward4Mul.small_fin prec emax nan_plus nan_minus nan_mult
  nan_fma nan_opp nan_abs nan_const min_nl max_nl min_ok max_ok le0 le0_ok).
Local Notation le0_sgn := (IeeeUpward4Mul.le0_sgn prec emax nan_plus nan_minus nan_mult
  nan_fma nan_opp nan_abs nan_const min_nl max_nl min_ok max_ok le0 le0_ok).
Local Notation exp4_of := (IeeeUpward4Mul.exp4_of prec emax nan_plus nan_minus nan_mult
  nan_fma nan_opp nan_abs nan_const min_nl max_nl min_ok max_ok le0 le0_ok).
Local Notation tot_sign := (IeeeUpward4Mul.tot_sign prec emax nan_plus nan_minus nan_mult
  nan_fma nan_opp nan_abs nan_const min_nl max_nl min_ok max_ok le0 le0_ok).
Local Notation plus_of := (IeeeUpward4Mul.plus_of prec emax nan_plus nan_minus nan_mult
  nan_fma nan_opp nan_abs nan_const min_nl max_nl min_ok max_ok le0 le0_ok).
Local Notation minus_of := (IeeeUpward4Mul.minus_of prec emax nan_plus nan_minus nan_mult
  nan_fma nan_opp nan_abs nan_const min_nl max_nl min_ok max_ok le0 le0_ok).
Local Notation state_exps := (IeeeUpward4Mul.state_exps prec emax nan_plus nan_minus nan_mult
  nan_fma nan_opp nan_abs nan_const min_nl max_nl min_ok max_ok le0 le0_ok).
Local Notation nonempty_le := (IeeeUpward4Mul.nonempty_le prec emax nan_plus nan_minus nan_mult
  nan_fma nan_opp nan_abs nan_const min_nl max_nl min_ok max_ok le0 le0_ok).

(** * Comparisons with +infinity *)

Lemma flt_fin_pinf : forall a : float, finite a -> flt a pinf = true.
Proof. intros [s|s|s pl H|s m e H] F; try discriminate F; reflexivity. Qed.

Lemma flt_pinf_l : forall a : float, flt pinf a = false.
Proof. intros [s|[|]|s pl H|s m e H]; reflexivity. Qed.

Lemma feq_fin_pinf : forall a : float, finite a -> feq a pinf = false.
Proof. intros [s|s|s pl H|s m e H] F; try discriminate F; reflexivity. Qed.

(* M's head finite: both heads of x are, a head +infinity being the one the lexmax takes. *)
Lemma sqr_heads :
  forall (xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 mu0 : float) (lx lx11 : bool),
  upward_k [xu0; xu1; xu2; xu3] [xn0; xn1; xn2; xn3] ->
  lx = orb (flt xn0 xu0) (andb (feq xu0 xn0) lx11) ->
  mu0 = (if lx then xu0 else xn0) -> finite mu0 -> finite xu0 /\ finite xn0.
Proof.
intros xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 mu0 lx lx11 [E|N] Elx Em F.
- exfalso. destruct E as [Nu [Nn _]].
  destruct lx; subst mu0;
    [exact (upwardk_nan_not_finite prec emax xu0 Nu F)|exact (upwardk_nan_not_finite prec emax xn0 Nn F)].
- destruct N as [Bu [Bn _]].
  destruct (upward_bound_k_cases prec emax _ _ Bu) as [[Uu _]|[Pu _]];
    destruct (upward_bound_k_cases prec emax _ _ Bn) as [[Un _]|[Pn _]].
  + exact (conj (proj1 (upper_exp_finite prec emax _ _ Uu)) (proj1 (upper_exp_finite prec emax _ _ Un))).
  + exfalso. subst xn0. assert (Fu := proj1 (upper_exp_finite prec emax _ _ Uu)).
    rewrite flt_pinf_l, (feq_fin_pinf _ Fu) in Elx. cbn [andb orb] in Elx. subst lx mu0.
    discriminate F.
  + exfalso. subst xu0. assert (Fn := proj1 (upper_exp_finite prec emax _ _ Un)).
    rewrite (flt_fin_pinf _ Fn) in Elx. cbn [orb] in Elx. subst lx mu0. discriminate F.
  + exfalso. subst xu0 xn0. destruct lx; subst mu0; discriminate F.
Qed.

(** * The two lanes *)

(* Lane 0: M M is at least every x x. *)
Lemma sqr_u_lane : (4 <= prec)%Z ->
  forall (xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 mu0 mu1 mu2 mu3 fu0 fu1 fu2 fu3 : float),
  exp4 xu0 xu1 xu2 xu3 -> exp4 xn0 xn1 xn2 xn3 ->
  - tot xn0 xn1 xn2 xn3 <= tot xu0 xu1 xu2 xu3 ->
  ([mu0; mu1; mu2; mu3] = [xu0; xu1; xu2; xu3] \/ [mu0; mu1; mu2; mu3] = [xn0; xn1; xn2; xn3]) ->
  tot xu0 xu1 xu2 xu3 <= tot mu0 mu1 mu2 mu3 -> tot xn0 xn1 xn2 xn3 <= tot mu0 mu1 mu2 mu3 ->
  lane_good mu0 mu1 mu2 mu3 mu0 mu1 mu2 mu3 fu0 fu1 fu2 fu3 ->
  small mu0 mu0 = true ->
  upward_bound_k [fu0; fu1; fu2; fu3] /\
  xle (XFin (tot mu0 mu1 mu2 mu3 * tot mu0 mu1 mu2 mu3)) (xval_k [fu0; fu1; fu2; fu3]) = true /\
  (forall x : R, - tot xn0 xn1 xn2 xn3 <= x <= tot xu0 xu1 xu2 xu3 ->
   x * x <= tot mu0 mu1 mu2 mu3 * tot mu0 mu1 mu2 mu3).
Proof.
intros H4 xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 mu0 mu1 mu2 mu3 fu0 fu1 fu2 fu3 Exu Exn Lx Mx M1 M2 L S.
assert (Em : exp4 mu0 mu1 mu2 mu3)
  by (destruct Mx as [E|E]; injection E as -> -> -> ->; assumption).
assert (P : 0 <= tot mu0 mu1 mu2 mu3) by lra.
assert (P0 : 0 <= val mu0).
{ destruct Em as [_ [_ [_ [_ [N1 [N2 [N3 _]]]]]]]. unfold IeeeUpward4MulWalk.tot in P. lra. }
pose proof Em as [F0 [F1 [F2 [F3 _]]]].
destruct (L F0 F1 F2 F3 F0 F1 F2 F3 (or_introl (plus_of _ _ _ _ _ _ _ _ Em Em P0 P0)) S)
  as [_ [B K]].
split; [exact B|split; [exact K|]].
intros x [Hl Hu].
assert (A1 : 0 <= tot mu0 mu1 mu2 mu3 - x) by lra.
assert (A2 : 0 <= tot mu0 mu1 mu2 mu3 + x) by lra.
nra.
Qed.

(* Lane 1: minus m (-m) is at most every x x. *)
Lemma sqr_n_lane :
  forall (az bz : bool) (xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 fn0 fn1 fn2 fn3 : float),
  sgn az (val xn0) -> sgn bz (val xu0) ->
  exp4 xu0 xu1 xu2 xu3 -> exp4 xn0 xn1 xn2 xn3 ->
  - tot xn0 xn1 xn2 xn3 <= tot xu0 xu1 xu2 xu3 ->
  let k0 := sel_m az bz xu0 xn0 in let k1 := sel_m az bz xu1 xn1 in
  let k2 := sel_m az bz xu2 xn2 in let k3 := sel_m az bz xu3 xn3 in
  lane_good k0 k1 k2 k3 (fneg k0) (fneg k1) (fneg k2) (fneg k3) fn0 fn1 fn2 fn3 ->
  small k0 (fneg k0) = true ->
  exists VN : R,
  upward_bound_k [fn0; fn1; fn2; fn3] /\ xle (XFin VN) (xval_k [fn0; fn1; fn2; fn3]) = true /\
  (forall x : R, - tot xn0 xn1 xn2 xn3 <= x <= tot xu0 xu1 xu2 xu3 -> - VN <= x * x).
Proof.
intros az bz xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 fn0 fn1 fn2 fn3 [Sa1 Sa0] [Sb1 Sb0] Exu Exn Lx.
cbv zeta. intros L S.
pose proof Exu as [Fu0 [Fu1 [Fu2 [Fu3 [Nu1 [Nu2 [Nu3 _]]]]]]].
pose proof Exn as [Fn0 [Fn1 [Fn2 [Fn3 [Nn1 [Nn2 [Nn3 _]]]]]]].
destruct az; [|destruct bz]; cbn [orb IeeeUpward4SqrWalk.sel_m] in L, S.
- (* a >= 0: m is the lower bound negated *)
  specialize (Sa1 eq_refl).
  destruct (L Fn0 Fn1 Fn2 Fn3 (fneg_finite' _ Fn0) (fneg_finite' _ Fn1) (fneg_finite' _ Fn2)
              (fneg_finite' _ Fn3) (or_intror (minus_of _ _ _ _ _ _ _ _ Exn Exn Sa1 Sa1)) S)
    as [_ [B K]].
  exists (tot xn0 xn1 xn2 xn3 * tot (fneg xn0) (fneg xn1) (fneg xn2) (fneg xn3)).
  split; [exact B|split; [exact K|]].
  rewrite tot_neg. intros x [Hl Hu].
  assert (T : tot xn0 xn1 xn2 xn3 <= 0) by (unfold IeeeUpward4MulWalk.tot; lra).
  assert (A1 : 0 <= x + tot xn0 xn1 xn2 xn3) by lra.
  assert (A2 : 0 <= x - tot xn0 xn1 xn2 xn3) by lra.
  nra.
- (* b <= 0: m is the upper bound *)
  specialize (Sb1 eq_refl).
  destruct (L Fu0 Fu1 Fu2 Fu3 (fneg_finite' _ Fu0) (fneg_finite' _ Fu1) (fneg_finite' _ Fu2)
              (fneg_finite' _ Fu3) (or_intror (minus_of _ _ _ _ _ _ _ _ Exu Exu Sb1 Sb1)) S)
    as [_ [B K]].
  exists (tot xu0 xu1 xu2 xu3 * tot (fneg xu0) (fneg xu1) (fneg xu2) (fneg xu3)).
  split; [exact B|split; [exact K|]].
  rewrite tot_neg. intros x [Hl Hu].
  assert (T : tot xu0 xu1 xu2 xu3 <= 0) by (unfold IeeeUpward4MulWalk.tot; lra).
  assert (A1 : 0 <= tot xu0 xu1 xu2 xu3 - x) by lra.
  assert (A2 : 0 <= - tot xu0 xu1 xu2 xu3 - x) by lra.
  nra.
- (* 0 is inside x: m is 0 *)
  assert (Fz : finite pzero) by reflexivity.
  assert (Fz' : finite (fneg pzero)) by reflexivity.
  assert (Kz : minus_kind (val pzero) (val pzero) (val pzero) (val pzero)
                 (val (fneg pzero)) (val (fneg pzero)) (val (fneg pzero)) (val (fneg pzero))).
  { unfold IeeeUpward4MulSteps.minus_kind. rewrite !fneg_val.
    change (val pzero) with 0. lra. }
  destruct (L Fz Fz Fz Fz Fz' Fz' Fz' Fz' (or_intror Kz) S) as [_ [B K]].
  exists (tot pzero pzero pzero pzero * tot (fneg pzero) (fneg pzero) (fneg pzero) (fneg pzero)).
  split; [exact B|split; [exact K|]].
  rewrite tot_neg. unfold IeeeUpward4MulWalk.tot. change (val pzero) with 0.
  intros x _. nra.
Qed.

(** * The four conclusions from two bounds *)

(* A nonempty state x, two bounds of the result, one above every op x and one whose negation is
   below every op x: the four conclusions (IeeeUpwardKFacts.upwardk_arith_facts uses only these
   bounds of the range). *)
Lemma unary_bounds :
  forall (op : R -> R) (xu xn zu zn : float) (xus xns zus zns : list float) (VU VN : R),
  upward_nonempty_k (xu :: xus) (xn :: xns) ->
  upward_bound_k (zu :: zus) -> upward_bound_k (zn :: zns) ->
  xle (XFin VU) (xval_k (zu :: zus)) = true -> xle (XFin VN) (xval_k (zn :: zns)) = true ->
  (forall x : R, in_upward_k (xu :: xus) (xn :: xns) x -> - VN <= op x <= VU) ->
  upward_k (zu :: zus) (zn :: zns) /\
  (upward_empty_k (zu :: zus) (zn :: zns) <-> upward_empty_k (xu :: xus) (xn :: xns)) /\
  (forall x : R, in_upward_k (xu :: xus) (xn :: xns) x -> in_upward_k (zu :: zus) (zn :: zns) (op x)) /\
  (upward_bounded_k (zu :: zus) (zn :: zns) ->
   forall z : R, range_1 op (in_upward_k (xu :: xus) (xn :: xns)) z -> Rabs z <= Om).
Proof.
intros op xu xn zu zn xus xns zus zns VU VN NX Bu Bn Lu Ln C.
assert (I3 : forall x : R, in_upward_k (xu :: xus) (xn :: xns) x ->
             in_upward_k (zu :: zus) (zn :: zns) (op x)).
{ intros x Hx. destruct (C x Hx) as [C1 C2]. split.
  - apply (xle_trans _ (XFin (- VN))).
    + change (XFin (- VN)) with (xopp (XFin VN)). apply xle_opp. exact Ln.
    + cbn [xle]. apply Rle_bool_true. exact C1.
  - apply (xle_trans _ (XFin VU)); [cbn [xle]; apply Rle_bool_true; exact C2|exact Lu]. }
destruct (upward_nonempty_k_member prec emax _ _ _ _ NX) as [x0 Hx0].
assert (NZ : upward_nonempty_k (zu :: zus) (zn :: zns)).
{ split; [exact Bu|split; [exact Bn|]]. exact (xmember_nonempty _ _ _ (I3 x0 Hx0)). }
assert (I1 : upward_k (zu :: zus) (zn :: zns)) by (right; exact NZ).
split; [exact I1|split; [|split; [exact I3|]]].
- split; intros E; exfalso.
  + exact (upward_empty_not_nonempty_k prec emax _ _ _ _ E NZ).
  + exact (upward_empty_not_nonempty_k prec emax _ _ _ _ E NX).
- intros HB z [x [Hx E]]. subst z.
  exact (upward_k_bounded_members prec emax _ _ _ _ I1 HB (op x) (I3 x Hx)).
Qed.

(* The members of a nonempty state with finite heads lie between its two values. *)
Lemma members_between :
  forall xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 : float, finite xu0 -> finite xn0 ->
  forall x : R, in_upward_k [xu0; xu1; xu2; xu3] [xn0; xn1; xn2; xn3] x ->
  - tot xn0 xn1 xn2 xn3 <= x <= tot xu0 xu1 xu2 xu3.
Proof.
intros xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 Fu Fn x [K1 K2].
rewrite (xval_tot _ _ _ _ Fn) in K1. rewrite (xval_tot _ _ _ _ Fu) in K2.
cbn [xopp xle] in K1, K2. apply rle_inv in K1. apply rle_inv in K2. lra.
Qed.

(** * The fast path and the slow path *)

Lemma sqr4_main : (4 <= prec)%Z ->
  forall (xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 zu0 zu1 zu2 zu3 zn0 zn1 zn2 zn3 : float),
  upward_k [xu0; xu1; xu2; xu3] [xn0; xn1; xn2; xn3] ->
  IeeeUpward4SqrWalk.sqr4_parts prec emax nan_mult nan_opp nan_abs nan_const max_nl
    (le0 xu0) (le0 xn0) xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 zu0 zu1 zu2 zu3 zn0 zn1 zn2 zn3 ->
  let X := in_upward_k [xu0; xu1; xu2; xu3] [xn0; xn1; xn2; xn3] in
  upward_k [zu0; zu1; zu2; zu3] [zn0; zn1; zn2; zn3] /\
  (upward_empty_k [zu0; zu1; zu2; zu3] [zn0; zn1; zn2; zn3] <->
   upward_empty_k [xu0; xu1; xu2; xu3] [xn0; xn1; xn2; xn3]) /\
  (forall x : R, X x -> in_upward_k [zu0; zu1; zu2; zu3] [zn0; zn1; zn2; zn3] (x * x)) /\
  (upward_bounded_k [zu0; zu1; zu2; zu3] [zn0; zn1; zn2; zn3] ->
   forall z : R, range_1 (fun x : R => x * x) X z -> Rabs z <= omega prec emax).
Proof.
intros H4 xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 zu0 zu1 zu2 zu3 zn0 zn1 zn2 zn3 CX W.
unfold IeeeUpward4SqrWalk.sqr4_parts in W. cbv zeta in W.
destruct W as [ok [lx [lx11 [mu0 [mu1 [mu2 [mu3 [fu0 [fu1 [fu2 [fu3 [fn0 [fn1 [fn2 [fn3
  [su0 [su1 [su2 [su3 [sn0 [sn1 [sn2 [sn3 W]]]]]]]]]]]]]]]]]]]]]]].
destruct W as [Eok [Elx [Em0 [Em1 [Em2 [Em3 [Esp [Lfu [Lfn [LX
  [Ezu0 [Ezn0 [Ezu1 [Ezn1 [Ezu2 [Ezn2 [Ezu3 Ezn3]]]]]]]]]]]]]]]]].
destruct ok.
- (* the two lanes *)
  cbv iota in Ezu0, Ezn0, Ezu1, Ezn1, Ezu2, Ezn2, Ezu3, Ezn3.
  subst zu0 zn0 zu1 zn1 zu2 zn2 zu3 zn3. cbv zeta.
  symmetry in Eok. apply negb_true_iff in Eok. apply orb_false_iff in Eok.
  destruct Eok as [Su Sn]. apply negb_false_iff in Su. apply negb_false_iff in Sn.
  destruct (small_fin _ _ Su) as [Fm0 _].
  destruct (sqr_heads _ _ _ _ _ _ _ _ _ _ _ CX Elx Em0 Fm0) as [Fxu Fxn].
  destruct (state_exps _ _ _ _ _ _ _ _ CX (or_introl Fxu) (or_introl Fxu) (or_introl Fxn))
    as [NX [Uxu Uxn]].
  assert (Exu := exp4_of _ _ _ _ Uxu). assert (Exn := exp4_of _ _ _ _ Uxn).
  assert (Lx := nonempty_le _ _ _ _ _ _ _ _ NX Fxu Fxn).
  destruct (LX Uxu Uxn) as [Mx [M1 M2]]. rewrite !val_k_tot in M1, M2.
  destruct (sqr_u_lane H4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exu Exn Lx Mx M1 M2 Lfu Su)
    as [Bu [Ku Cu]].
  destruct (sqr_n_lane (le0 xn0) (le0 xu0) _ _ _ _ _ _ _ _ _ _ _ _
              (le0_sgn _ Fxn) (le0_sgn _ Fxu) Exu Exn Lx Lfn Sn) as [VN [Bn [Kn Cn]]].
  apply (unary_bounds (fun x : R => x * x) _ _ _ _ _ _ _ _ _ _ NX Bu Bn Ku Kn).
  intros x Hx. destruct (members_between _ _ _ _ _ _ _ _ Fxu Fxn x Hx) as [Hl Hu].
  split; [exact (Cn x (conj Hl Hu))|exact (Cu x (conj Hl Hu))].
- (* the slow path *)
  subst zu0 zn0 zu1 zn1 zu2 zn2 zu3 zn3. cbv iota.
  generalize (IeeeUpward4MulSpecial.upward_mul_special_4_correct prec emax prec_gt_0_
                prec_lt_emax_ nan_mult nan_opp nan_const max_nl max_ok
                xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 CX CX).
  rewrite <- Esp. cbv beta iota zeta. intros [I1 [I2 [I3 I5]]].
  split; [exact I1|split; [tauto|split]].
  + intros x Hx. exact (I3 x x Hx Hx).
  + intros B z [x [Hx E]]. apply (I5 B z). exists x, x. split; [exact Hx|split; [exact Hx|exact E]].
Qed.

End Sqr4.

Theorem upward_sqr_4_correct : upward_sqr_4_spec.
Proof.
intros prec emax Hp He nan_plus nan_minus nan_mult nan_fma nan_opp nan_abs nan_const min_nl max_nl
  Hmin Hmax le0 Hle0 H4 xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 CX.
generalize (IeeeUpward4SqrWalk.upward_sqr_4_parts prec emax nan_plus nan_minus nan_mult nan_fma
              nan_opp nan_abs nan_const min_nl max_nl Hmin Hmax le0 H4
              xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3 _ eq_refl).
destruct (Upward4Model.upward_sqr_4 prec emax nan_plus nan_minus nan_mult nan_fma nan_opp nan_abs
            nan_const min_nl max_nl le0 xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3)
  as [[[[[[[zu0 zu1] zu2] zu3] zn0] zn1] zn2] zn3].
intros W. cbv beta iota in W. cbv beta iota zeta.
exact (sqr4_main prec emax nan_plus nan_minus nan_mult nan_fma nan_opp nan_abs nan_const min_nl
         max_nl Hmin Hmax le0 Hle0 H4 xu0 xu1 xu2 xu3 xn0 xn1 xn2 xn3
         zu0 zu1 zu2 zu3 zn0 zn1 zn2 zn3 CX W).
Qed.
