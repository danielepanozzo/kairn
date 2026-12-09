(* The product of two states of two limbs on arrays, upward_mul_sel2_2
   (gen/kernels/upward_mul_sel2_2.kernel; docs/developer/design/upward-multi.md, "The products'
   fast paths" and decision 12), in the IEEE model: the theorem of its generated statement,
   upward_mul_sel2_2_correct.

   The listing tests the signs of the four heads (le0 on x's, lt0 on y's), forms four masks from
   them, and computes four lanes (IeeeUpward2MulLane.mul_lane): for each bound of the result two
   candidates, each the product of a bound of x by a bound of y, the bound of y negated where the
   candidate's mask says (cand here), compared lane by lane by lexmax. Its result is the lexmax of
   the candidates when the four leading products and the four candidates' heads pass the test
   lt(abs(.), const max) (ok), else the type's product upward_mul_2.

   What is proved, for every precision from 7, every choice of the NaN each operation returns,
   every max_nl with max_nl_ok, all sign tests le0 and lt0 with sign_ok and every test same with
   same_ok and same_refl_ok:
   - sel2_eq: the generated function is sel2_pick of three pieces (the test ok, the lexmax of the
     candidates, upward_mul_2), by computation;
   - one candidate (lane_w, lane_ok, cand_core, cand_facts): the head that a lane computes is the
     real model's p + w rounded up with overflow (lane_w: the first steps of
     IeeeUpward2MulLane.mul_lane_real, which need no bound on the head); the test of the head
     puts it below Omega in magnitude, so mul_lane_real applies, and the lane computes the real
     model's pair_mul exactly: an upper-normalized pair above the exact product of its operands
     and within 40 u^2 |v| + 8 eta of every v beyond it (Upward2RealPairMul.pair_mul_upper,
     Upward2RealMulKernels.lane_upper and lane_lower). Without the test of the head, the head
     could round up to Omega with a second limb that is not zero, which upper_pair excludes;
   - lexmax_real_refl, lexmax_pair: the listing's lexmax of two such pairs is the real model's,
     whatever the signs of the heads: when the greater head is a zero and the other is not, max_nl
     returns the zero, same answers true on it (same_refl_ok: the use of that property) and false
     on the other (same_ok); the result is upper-normalized, its value the greater of the two;
   - the masks (upper_corner, lower_corner, corners_sel2): by the signs the tests give, the
     greater of the two upper candidates is at least every product of members, and the lesser of
     the two lower ones (negated) at most every one. A bound of x that no candidate uses may be
     infinite; the masks leave a bound of x unused only when both tests of y are true, and then
     y is [0, 0] and every candidate's exact product 0 (mask_true, cex_zero);
   - the five conclusions then follow (sel2_finish, assemble): canonical, since both heads are
     below Omega in magnitude; the width from the candidates' bounds, the exact products of
     members;
   - otherwise the result is upward_mul_2's, whose theorem (IeeeUpward2Mul.upward_mul_2_correct)
     gives the five conclusions. *)
From Stdlib Require Import Reals ZArith Bool Lia Lra Psatz.
From Flocq Require Import Core Binary.
From Kairn.Gen Require Import Statements.
From Kairn Require Import Format Directed2.
From Kairn Require Import Upward2RealDefs Upward2RealOrder Upward2RealPairMul Upward2RealMulKernels.
From Kairn Require Import IeeeBridge IeeeVocabulary IeeeOps IeeeExt IeeeDirected.
From Kairn Require Import IeeeIntervalVocabulary IeeeInterval1 IeeeUpwardVocabulary.
From Kairn Require Import IeeeUpwardVocabulary2.
From Kairn Require Import IeeeUpwardOperations IeeeUpwardOps IeeeUpwardOps2 IeeeBridgeUp.
From Kairn Require Import IeeeUpward2Facts IeeeUpward2SumFacts IeeeUpward2MulLane.
From Kairn Require IeeeOperations IeeeUpward2Mul.
From Kairn.Gen Require Import Upward2Statements.
From Kairn.Gen Require Upward2Model.
Open Scope R_scope.

(** * Real numbers: the corners the masks choose *)

(* The bounds of x are -na and b, those of y -nc and d (na, nc: the values of the negated lower
   bounds). The upper candidates: by the masks' signs, every product of members is at most one
   of them. *)
Lemma upper_corner :
  forall (ma mb : bool) (b na d nc t s : R),
  - na <= t <= b -> - nc <= s <= d ->
  (ma = true -> b <= 0 /\ nc <= 0) -> (ma = false -> 0 <= b \/ 0 <= nc) ->
  (mb = true -> na <= 0 /\ d <= 0) -> (mb = false -> 0 <= na \/ 0 <= d) ->
  t * s <= (if ma then b * (- nc) else na * nc) \/ t * s <= (if mb then na * (- d) else b * d).
Proof.
intros ma mb b na d nc t s [T1 T2] [S1 S2] A1 A0 B1 B0.
destruct ma, mb; cbv iota.
- destruct (A1 eq_refl) as [Hb Hc]. destruct (B1 eq_refl) as [Ha Hd].
  left. assert (Et : t = 0) by lra. assert (Eb : b = 0) by lra.
  rewrite Et, Eb, !Rmult_0_l. lra.
- destruct (A1 eq_refl) as [Hb Hc]. left.
  assert (0 <= s) by lra. nra.
- destruct (B1 eq_refl) as [Ha Hd]. right.
  assert (s <= 0) by lra. nra.
- destruct (Rle_or_lt 0 t) as [Ht|Ht]; destruct (Rle_or_lt 0 s) as [Hs|Hs].
  + right. nra.
  + destruct (B0 eq_refl) as [Ha|Hd]; [left; nra|right; nra].
  + destruct (A0 eq_refl) as [Hb|Hc]; [right; nra|left; nra].
  + left. nra.
Qed.

(* The lower candidates, negated: every product of members is at least one of them. *)
Lemma lower_corner :
  forall (mc md : bool) (b na d nc t s : R),
  - na <= t <= b -> - nc <= s <= d ->
  (mc = true -> b <= 0 /\ d <= 0) -> (mc = false -> 0 <= b \/ 0 <= d) ->
  (md = true -> na <= 0 /\ nc <= 0) -> (md = false -> 0 <= na \/ 0 <= nc) ->
  - (if mc then b * (- d) else na * d) <= t * s \/
  - (if md then na * (- nc) else b * nc) <= t * s.
Proof.
intros mc md b na d nc t s [T1 T2] [S1 S2] C1 C0 D1 D0.
destruct mc, md; cbv iota.
- destruct (C1 eq_refl) as [Hb Hd]. destruct (D1 eq_refl) as [Ha Hc].
  left. assert (Et : t = 0) by lra. assert (Eb : b = 0) by lra.
  rewrite Et, Eb, !Rmult_0_l. lra.
- destruct (C1 eq_refl) as [Hb Hd]. left.
  assert (s <= 0) by lra. nra.
- destruct (D1 eq_refl) as [Ha Hc]. right.
  assert (0 <= s) by lra. nra.
- destruct (Rle_or_lt 0 t) as [Ht|Ht]; destruct (Rle_or_lt 0 s) as [Hs|Hs].
  + destruct (D0 eq_refl) as [Ha|Hc]; [left; nra|right; nra].
  + right. nra.
  + left. nra.
  + destruct (C0 eq_refl) as [Hb|Hd]; [right; nra|left; nra].
Qed.

(* What a conjunction of two tests says, from what each one says. *)
Lemma and_facts :
  forall (p q : bool) (P1 P0 Q1 Q0 : Prop),
  (p = true -> P1) -> (p = false -> P0) -> (q = true -> Q1) -> (q = false -> Q0) ->
  (p && q = true -> P1 /\ Q1) /\ (p && q = false -> P0 \/ Q0).
Proof.
intros p q P1 P0 Q1 Q0 H1 H0 K1 K0.
destruct p, q; cbn; split; intros E; try discriminate E.
- split; [apply H1|apply K1]; reflexivity.
- right. apply K0. reflexivity.
- left. apply H0. reflexivity.
- left. apply H0. reflexivity.
Qed.

(* The four candidates, from the four tests: the greater upper one is at least every product of
   members, the lesser lower one at most every one. *)
Lemma corners_sel2 :
  forall (bz az dn cp : bool) (b na d nc vu1 vu2 vn1 vn2 t s : R),
  (bz = true -> b <= 0) -> (bz = false -> 0 <= b) ->
  (az = true -> na <= 0) -> (az = false -> 0 <= na) ->
  (dn = true -> d <= 0) -> (dn = false -> 0 <= d) ->
  (cp = true -> nc <= 0) -> (cp = false -> 0 <= nc) ->
  - na <= t <= b -> - nc <= s <= d ->
  (if bz && cp then b * (- nc) else na * nc) <= vu1 ->
  (if az && dn then na * (- d) else b * d) <= vu2 ->
  (if bz && dn then b * (- d) else na * d) <= vn1 ->
  (if az && cp then na * (- nc) else b * nc) <= vn2 ->
  - Rmax vn1 vn2 <= t * s <= Rmax vu1 vu2.
Proof.
intros bz az dn cp b na d nc vu1 vu2 vn1 vn2 t s Sb1 Sb0 Sa1 Sa0 Sd1 Sd0 Sc1 Sc0 Ht Hs
  E1 E2 E3 E4.
destruct (and_facts bz cp _ _ _ _ Sb1 Sb0 Sc1 Sc0) as [Ma1 Ma0].
destruct (and_facts az dn _ _ _ _ Sa1 Sa0 Sd1 Sd0) as [Mb1 Mb0].
destruct (and_facts bz dn _ _ _ _ Sb1 Sb0 Sd1 Sd0) as [Mc1 Mc0].
destruct (and_facts az cp _ _ _ _ Sa1 Sa0 Sc1 Sc0) as [Md1 Md0].
assert (R1 := Rmax_l vu1 vu2). assert (R2 := Rmax_r vu1 vu2).
assert (R3 := Rmax_l vn1 vn2). assert (R4 := Rmax_r vn1 vn2).
split.
- destruct (lower_corner (bz && dn) (az && cp) b na d nc t s Ht Hs Mc1 Mc0 Md1 Md0) as [K|K];
    lra.
- destruct (upper_corner (bz && cp) (az && dn) b na d nc t s Ht Hs Ma1 Ma0 Mb1 Mb0) as [K|K];
    lra.
Qed.

Section Sel2.
Variable prec emax : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.
Context {prec_lt_emax_ : BinarySingleNaN.Prec_lt_emax prec emax}.

Notation float := (binary_float prec emax).
Notation nan_of := {x : float | is_nan prec emax x = true}.
Variable nan_plus nan_minus nan_mult : float -> float -> nan_of.
Variable nan_fma : float -> float -> float -> nan_of.
Variable nan_opp nan_abs : float -> nan_of.
Variable nan_const : nan_of.
Variable max_nl : float -> float -> float.
Hypothesis max_nl_ok_ : IeeeUpwardOperations.max_nl_ok prec emax max_nl.
Variable le0 lt0 : float -> bool.
Hypothesis le0_ok_ : IeeeUpwardOperations.sign_ok prec emax le0.
Hypothesis lt0_ok_ : IeeeUpwardOperations.sign_ok prec emax lt0.
Variable same : float -> float -> bool.
Hypothesis same_ok_ : IeeeUpwardOperations.same_ok prec emax same.
Hypothesis same_refl_ok_ : IeeeUpwardOperations.same_refl_ok prec emax same.

Notation emin := (3 - emax - prec)%Z.
Notation ru := (RU emin prec).
Notation xv := (@xval prec emax).
Notation Om := (omega prec emax).
Notation fneg := (IeeeOperations.neg prec emax nan_opp).
Notation add_ru := (IeeeUpwardOperations.add_ru prec emax nan_plus).
Notation sub_ru := (IeeeUpwardOperations.sub_ru prec emax nan_minus).
Notation mul_ru := (IeeeUpwardOperations.mul_ru prec emax nan_mult).
Notation fma_ru := (IeeeUpwardOperations.fma_ru prec emax nan_fma).
Notation fms_ru := (IeeeUpwardOperations.fms_ru prec emax nan_opp nan_fma).
Notation lane := (mul_lane prec emax nan_plus nan_minus nan_mult nan_fma nan_opp).
Notation notbig := (IeeeUpward2MulLane.notbig prec emax nan_abs).
Notation lexmax_f := (IeeeUpward2MulLane.lexmax_f prec emax max_nl same).
Notation mul2 := (Upward2Model.upward_mul_2 prec emax nan_plus nan_minus nan_mult nan_fma nan_opp
                    nan_abs nan_const max_nl le0 same).
Local Notation pm a b c d := (pair_mul emin prec (val a) (val b) (val c) (val d)).

(** * The listing in three pieces *)

(* A candidate: the pair (p1, l1) times the pair (q, ql) negated when m is true, else the pair
   (p2, l2) times (q, ql). *)
Definition cand (m : bool) (p1 l1 p2 l2 q ql : float) : float * (float * float) :=
  lane (if m then p1 else p2) (if m then l1 else l2) (if m then fneg q else q)
    (if m then fneg ql else ql).

Definition s2_ok (xuh xul xnh xnl yuh yul ynh ynl : float) : bool :=
  let ma := andb (le0 xuh) (lt0 ynh) in
  let mc := andb (le0 xuh) (lt0 yuh) in
  let mb := andb (le0 xnh) (lt0 yuh) in
  let md := andb (le0 xnh) (lt0 ynh) in
  let fu := cand ma xuh xul xnh xnl ynh ynl in
  let fn := cand mc xuh xul xnh xnl yuh yul in
  let ku := cand mb xnh xnl xuh xul yuh yul in
  let kn := cand md xnh xnl xuh xul ynh ynl in
  negb (orb (orb (orb (negb (notbig (fst fu))) (negb (notbig (fst ku))))
                 (orb (negb (notbig (fst (snd fu)))) (negb (notbig (fst (snd ku))))))
            (orb (orb (negb (notbig (fst fn))) (negb (notbig (fst kn))))
                 (orb (negb (notbig (fst (snd fn)))) (negb (notbig (fst (snd kn))))))).

Definition s2_m (xuh xul xnh xnl yuh yul ynh ynl : float) : float * float * float * float :=
  let ma := andb (le0 xuh) (lt0 ynh) in
  let mc := andb (le0 xuh) (lt0 yuh) in
  let mb := andb (le0 xnh) (lt0 yuh) in
  let md := andb (le0 xnh) (lt0 ynh) in
  let fu := cand ma xuh xul xnh xnl ynh ynl in
  let fn := cand mc xuh xul xnh xnl yuh yul in
  let ku := cand mb xnh xnl xuh xul yuh yul in
  let kn := cand md xnh xnl xuh xul ynh ynl in
  let mu := lexmax_f (fst (snd fu)) (snd (snd fu)) (fst (snd ku)) (snd (snd ku)) in
  let mn := lexmax_f (fst (snd fn)) (snd (snd fn)) (fst (snd kn)) (snd (snd kn)) in
  (fst mu, snd mu, fst mn, snd mn).

Definition sel2_pick (ok : bool) (m s : float * float * float * float)
  : float * float * float * float :=
  let '(muh, mul, mnh, mnl) := m in
  let '(suh, sul, snh, snl) := s in
  (if ok then muh else suh, if ok then mul else sul,
   if ok then mnh else snh, if ok then mnl else snl).

Lemma sel2_eq :
  forall xuh xul xnh xnl yuh yul ynh ynl : float,
  Upward2Model.upward_mul_sel2_2 prec emax nan_plus nan_minus nan_mult nan_fma nan_opp nan_abs
    nan_const max_nl le0 lt0 same xuh xul xnh xnl yuh yul ynh ynl =
  sel2_pick (s2_ok xuh xul xnh xnl yuh yul ynh ynl) (s2_m xuh xul xnh xnl yuh yul ynh ynl)
    (mul2 xuh xul xnh xnl yuh yul ynh ynl).
Proof. intros. reflexivity. Qed.

Lemma pick_true : forall m s, sel2_pick true m s = m.
Proof. intros [[[a b] c] d] [[[e g] h] i]. reflexivity. Qed.

Lemma pick_false : forall m s, sel2_pick false m s = s.
Proof. intros [[[a b] c] d] [[[e g] h] i]. reflexivity. Qed.

(* The five conclusions of the statement, for a result z. *)
Definition concl (xuh xul xnh xnl yuh yul ynh ynl zuh zul znh znl : float) : Prop :=
  let X := in_upward_2 xuh xul xnh xnl in
  let Y := in_upward_2 yuh yul ynh ynl in
  let A := 40 * (bpow radix2 (- prec)) ^ 2 in
  let B := 8 * bpow radix2 (ieee_emin prec emax) in
  upward_2 zuh zul znh znl /\
  (upward_empty_2 zuh zul znh znl <->
   upward_empty_2 xuh xul xnh xnl \/ upward_empty_2 yuh yul ynh ynl) /\
  (forall x y : R, X x -> Y y -> in_upward_2 zuh zul znh znl (x * y)) /\
  (upward_bounded_2 xuh xul xnh xnl -> upward_bounded_2 yuh yul ynh ynl ->
   forall lo hi : R,
   range_lower (range_2 Rmult X Y) (XFin lo) ->
   range_upper (range_2 Rmult X Y) (XFin hi) ->
   Rabs lo <= bpow radix2 (emax - 1) -> Rabs hi <= bpow radix2 (emax - 1) ->
   upward_bounded_2 zuh zul znh znl /\
   lo - (- (val znh + val znl)) <= A * Rabs lo + B /\
   (val zuh + val zul) - hi <= A * Rabs hi + B) /\
  (upward_bounded_2 zuh zul znh znl ->
   forall z : R, range_2 Rmult X Y z -> Rabs z <= omega prec emax).

(** * Single values *)

Lemma fneg_finite : forall a : float, finite (fneg a) -> finite a.
Proof. intros a F. unfold finite, IeeeOperations.neg in *. rewrite is_finite_Bopp in F. exact F. Qed.

Lemma fneg_finite' : forall a : float, finite a -> finite (fneg a).
Proof. intros a F. unfold finite, IeeeOperations.neg in *. rewrite is_finite_Bopp. exact F. Qed.

Lemma fneg_val : forall a : float, val (fneg a) = - val a.
Proof. intros a. unfold val, IeeeOperations.neg. apply B2R_Bopp. Qed.

Lemma lane_fst : forall ph pl qh ql : float, fst (lane ph pl qh ql) = mul_ru ph qh.
Proof. reflexivity. Qed.

Lemma not_finite : forall a : float, is_finite prec emax a = false -> ~ finite a.
Proof. intros a E F. unfold finite in F. rewrite E in F. discriminate F. Qed.

(* What a sign test with sign_ok says of a finite head: true on a head < 0, false on a head > 0,
   either on a zero. *)
Lemma sign_spec_ieee :
  forall s : float -> bool, IeeeUpwardOperations.sign_ok prec emax s ->
  forall h : float, finite h -> le0_spec (s h) (val h).
Proof.
intros s Ok h F. unfold le0_spec.
destruct h as [sg|sg|sg pl Hpl|sg m e He]; try discriminate F.
- unfold val. cbn [B2R]. split; intros _; lra.
- assert (Nn : ~ nan (B754_finite prec emax sg m e He)) by (unfold nan; cbn; discriminate).
  assert (Nz : ~ zero (B754_finite prec emax sg m e He)) by (intros [s' K]; discriminate K).
  rewrite (Ok _ Nn Nz), (upward_xval_finite prec emax _ F). cbn [xlt].
  destruct (Rlt_bool_spec (val (B754_finite prec emax sg m e He)) 0) as [K|K];
    split; intros E; try discriminate E; lra.
Qed.

(* The same, of the value of an upper pair. *)
Lemma sign_value :
  forall s : float -> bool, IeeeUpwardOperations.sign_ok prec emax s ->
  forall h l : float, upper_pair h l ->
  (s h = true -> val h + val l <= 0) /\ (s h = false -> 0 <= val h + val l).
Proof.
intros s Ok h l P.
exact (value_sign emin prec (s h) _ _ (upper_pair_normalized prec emax _ _ P)
         (sign_spec_ieee s Ok h (proj1 P))).
Qed.

Lemma nonempty_of_finite :
  forall uh ul nh nl : float, upward_2 uh ul nh nl -> finite uh \/ finite nh ->
  upward_nonempty_2 uh ul nh nl.
Proof.
intros uh ul nh nl [E|N] F; [exfalso|exact N].
destruct E as [Nu [Nn _]].
destruct F as [F|F].
- exact (upward2_nan_not_finite prec emax uh Nu F).
- exact (upward2_nan_not_finite prec emax nh Nn F).
Qed.

(* A state whose bounds are upper pairs: its lower bound is at most its upper one, and its
   members are the numbers between them. *)
Lemma pairs_members :
  forall uh ul nh nl : float, upward_nonempty_2 uh ul nh nl -> upper_pair uh ul ->
  upper_pair nh nl ->
  - (val nh + val nl) <= val uh + val ul /\
  (forall t, in_upward_2 uh ul nh nl t <-> - (val nh + val nl) <= t <= val uh + val ul).
Proof.
intros uh ul nh nl N Pu Pn.
assert (M : forall t, in_upward_2 uh ul nh nl t <-> - (val nh + val nl) <= t <= val uh + val ul).
{ intros t. unfold in_upward_2, xmember.
  rewrite (upper_pair_xval_2 prec emax _ _ Pu), (upper_pair_xval_2 prec emax _ _ Pn).
  cbn [xopp]. split.
  - intros [K1 K2]. apply upward2_xle_fin in K1. apply upward2_xle_fin in K2. lra.
  - intros [K1 K2]. split; apply upward2_xle_fin; lra. }
split; [|exact M].
destruct (upward_nonempty_2_member prec emax _ _ _ _ N) as [t K].
apply M in K. lra.
Qed.

Lemma sel_finite : forall (m : bool) (a b : float), finite (if m then a else b) -> finite a \/ finite b.
Proof. intros [|] a b F; [left|right]; exact F. Qed.

Lemma mask_true :
  forall (m : bool) (a b : float), finite (if m then a else b) -> ~ finite b -> m = true.
Proof. intros [|] a b F N; [reflexivity|contradiction]. Qed.

(** * One candidate *)

(* The head that a lane computes is the real model's p + w rounded up with overflow, when its
   leading product passes the test: the operations before it are exact (the first steps of
   IeeeUpward2MulLane.mul_lane_real, which need no bound on the head). *)
Lemma lane_w :
  (7 <= prec)%Z ->
  forall ph pl qh ql : float, finite ph -> finite pl -> finite qh -> finite ql ->
  up_or_neg emin prec (val ph) (val pl) -> up_or_neg emin prec (val qh) (val ql) ->
  notbig (fst (lane ph pl qh ql)) = true ->
  exists t : R,
  xv (fst (snd (lane ph pl qh ql))) = xru prec emax (XFin t) /\
  fst (snd (pm ph pl qh ql)) = ru t.
Proof.
intros H7 ph pl qh ql Fph Fpl Fqh Fql UP UQ NB.
destruct (up_or_neg_facts emin prec _ _ UP) as [_ [_ Tp]].
destruct (up_or_neg_facts emin prec _ _ UQ) as [_ [_ Tq]].
unfold small_tail in Tp, Tq.
unfold pair_mul, fast_two_sum, mul_up, fma_up, add_up, sub_up, Upward2RealDefs.neg.
cbv zeta. cbn [fst snd].
cbv [mul_lane] in NB |- *. cbv zeta in NB |- *. cbn [fst snd] in NB |- *.
destruct (notbig_mul prec emax nan_mult nan_abs ph qh NB) as [_ [_ [Ep Bp]]].
unfold val in *.
(* the magnitudes, against Y = |Ph Qh| *)
assert (U := u_le_128 prec H7). assert (U0 : 0 < u prec) by apply bpow_gt_0.
assert (E0 : 0 < eta emin) by apply bpow_gt_0.
assert (Es := eta_small prec emax H7). assert (Bh := bpow_emax_half emax).
assert (OB := omega_lt_emax prec emax).
assert (RS := ru_small prec emax H7).
set (Y := Rabs (B2R prec emax ph * B2R prec emax qh)).
assert (Y0 : 0 <= Y) by apply Rabs_pos.
assert (AX : Y = Rabs (B2R prec emax ph) * Rabs (B2R prec emax qh)) by apply Rabs_mult.
assert (Ah : 0 <= Rabs (B2R prec emax ph)) by apply Rabs_pos.
assert (Aq : 0 <= Rabs (B2R prec emax qh)) by apply Rabs_pos.
assert (UY : u prec * Y <= / 128 * Y) by (apply Rmult_le_compat_r; lra).
assert (UY0 : 0 <= u prec * Y) by (apply Rmult_le_pos; lra).
assert (C1 : Rabs (B2R prec emax pl * B2R prec emax qh) <= 2 * (u prec * Y)).
{ rewrite Rabs_mult, AX.
  apply Rle_trans with (2 * u prec * Rabs (B2R prec emax ph) * Rabs (B2R prec emax qh));
    [|right; ring].
  apply Rmult_le_compat_r; [exact Aq|exact Tp]. }
assert (C2 : Rabs (B2R prec emax ph * B2R prec emax ql) <= 2 * (u prec * Y)).
{ rewrite Rabs_mult, AX.
  apply Rle_trans with (Rabs (B2R prec emax ph) * (2 * u prec * Rabs (B2R prec emax qh)));
    [|right; ring].
  apply Rmult_le_compat_l; [exact Ah|exact Tq]. }
assert (C3 : Rabs (B2R prec emax pl * B2R prec emax ql) <= / 32 * (u prec * Y)).
{ rewrite Rabs_mult, AX.
  apply Rle_trans with ((2 * u prec * Rabs (B2R prec emax ph)) *
                        (2 * u prec * Rabs (B2R prec emax qh))).
  { apply Rmult_le_compat; trivial; apply Rabs_pos. }
  replace (2 * u prec * Rabs (B2R prec emax ph) * (2 * u prec * Rabs (B2R prec emax qh)))
    with ((4 * u prec) * (u prec * (Rabs (B2R prec emax ph) * Rabs (B2R prec emax qh))))
    by ring.
  apply Rmult_le_compat_r; [|lra].
  apply Rmult_le_pos; [lra|now apply Rmult_le_pos]. }
set (p := ru (B2R prec emax ph * B2R prec emax qh)) in *.
assert (Gp : 0 <= p - B2R prec emax ph * B2R prec emax qh <= eta emin + 2 * (u prec * Y)).
{ generalize (ru_gap emin prec (B2R prec emax ph * B2R prec emax qh)). fold p. fold Y.
  intros [G1 G2]. split; [exact G1|].
  apply Rle_trans with (1 := G2). unfold Rmax.
  destruct (Rle_dec (eta emin) (2 * u prec * Y)); lra. }
assert (YB : Y <= 2 * bpow radix2 emax).
{ assert (T : Y <= Rabs p + Rabs (B2R prec emax ph * B2R prec emax qh - p)).
  { generalize (Rabs_triang p (B2R prec emax ph * B2R prec emax qh - p)).
    replace (p + (B2R prec emax ph * B2R prec emax qh - p))
      with (B2R prec emax ph * B2R prec emax qh) by ring.
    fold Y. auto. }
  rewrite (Rabs_minus_sym _ p), (Rabs_pos_eq (p - _)) in T by lra. lra. }
assert (He : Rabs (B2R prec emax ph * B2R prec emax qh - p) <= eta emin + 2 * (u prec * Y))
  by (rewrite Rabs_minus_sym, Rabs_pos_eq by lra; lra).
(* each operation before the head, in range *)
destruct (upward_xval_real prec emax _ _ Ep) as [Fp Vp]. unfold val in Vp.
set (fp := mul_ru ph qh) in *.
assert (Ee : xv (fms_ru ph qh fp) = XFin (ru (B2R prec emax ph * B2R prec emax qh + - p))).
{ rewrite <- Vp.
  replace (B2R prec emax ph * B2R prec emax qh + - B2R prec emax fp)
    with (B2R prec emax ph * B2R prec emax qh - B2R prec emax fp) by ring.
  apply (bu_fms_ru_in prec emax nan_opp nan_fma); try assumption.
  rewrite Vp. apply RS. lra. }
destruct (upward_xval_real prec emax _ _ Ee) as [Fe Ve]. unfold val in Ve.
set (fe := fms_ru ph qh fp) in *.
set (e := ru (B2R prec emax ph * B2R prec emax qh + - p)) in *.
assert (Ae : Rabs e <= eta emin + 2 * (u prec * Y)).
{ assert (L : B2R prec emax ph * B2R prec emax qh + - p <= e)
    by (unfold e; apply (ru_ge emin prec)).
  assert (R0 : e <= 0) by (unfold e; apply (ru_nonpos emin prec); lra).
  rewrite (Rabs_left1 e) by exact R0. lra. }
assert (E1 : xv (mul_ru pl ql) = XFin (ru (B2R prec emax pl * B2R prec emax ql))).
{ apply (bu_mul_ru_in prec emax nan_mult); try assumption. apply RS. lra. }
destruct (upward_xval_real prec emax _ _ E1) as [F1 V1]. unfold val in V1.
set (f1 := mul_ru pl ql) in *. set (c1 := ru (B2R prec emax pl * B2R prec emax ql)) in *.
assert (B1 := ru_abs_le emin prec H7 (B2R prec emax pl * B2R prec emax ql)). fold c1 in B1.
assert (T2 := Rabs_triang (B2R prec emax pl * B2R prec emax qh) c1).
assert (E2 : xv (fma_ru pl qh f1) = XFin (ru (B2R prec emax pl * B2R prec emax qh + c1))).
{ rewrite <- V1. apply (bu_fma_ru_in prec emax nan_fma); try assumption.
  rewrite V1. apply RS. lra. }
destruct (upward_xval_real prec emax _ _ E2) as [F2 V2]. unfold val in V2.
set (f2 := fma_ru pl qh f1) in *.
set (c2 := ru (B2R prec emax pl * B2R prec emax qh + c1)) in *.
assert (B2 := ru_abs_le emin prec H7 (B2R prec emax pl * B2R prec emax qh + c1)). fold c2 in B2.
assert (T3 := Rabs_triang (B2R prec emax ph * B2R prec emax ql) c2).
assert (E3 : xv (fma_ru ph ql f2) = XFin (ru (B2R prec emax ph * B2R prec emax ql + c2))).
{ rewrite <- V2. apply (bu_fma_ru_in prec emax nan_fma); try assumption.
  rewrite V2. apply RS. lra. }
destruct (upward_xval_real prec emax _ _ E3) as [F3 V3]. unfold val in V3.
set (f3 := fma_ru ph ql f2) in *.
set (c := ru (B2R prec emax ph * B2R prec emax ql + c2)) in *.
assert (B3 := ru_abs_le emin prec H7 (B2R prec emax ph * B2R prec emax ql + c2)). fold c in B3.
assert (T4 := Rabs_triang e c).
assert (Ew : xv (add_ru fe f3) = XFin (ru (e + c))).
{ rewrite <- Ve, <- V3. apply (bu_add_ru_in prec emax nan_plus); try assumption.
  rewrite Ve, V3. apply RS. lra. }
set (fw := add_ru fe f3) in *. set (w := ru (e + c)) in *.
(* the head: p + w rounded up, with overflow *)
exists (p + w). split; [|reflexivity].
rewrite (add_ru_xval prec emax nan_plus fp fw), Ep, Ew. reflexivity.
Qed.

(* A lane whose leading product and head pass the test computes the real model's pair_mul, and
   its head is below Omega in magnitude. *)
Lemma lane_ok :
  (7 <= prec)%Z ->
  forall ph pl qh ql : float, finite ph -> finite pl -> finite qh -> finite ql ->
  up_or_neg emin prec (val ph) (val pl) -> up_or_neg emin prec (val qh) (val ql) ->
  notbig (fst (lane ph pl qh ql)) = true -> notbig (fst (snd (lane ph pl qh ql))) = true ->
  xv (fst (snd (lane ph pl qh ql))) = XFin (fst (snd (pm ph pl qh ql))) /\
  xv (snd (snd (lane ph pl qh ql))) = XFin (snd (snd (pm ph pl qh ql))) /\
  Rabs (fst (snd (pm ph pl qh ql))) < Om.
Proof.
intros H7 ph pl qh ql Fph Fpl Fqh Fql UP UQ NP NH.
destruct (lane_w H7 ph pl qh ql Fph Fpl Fqh Fql UP UQ NP) as [t [Et Rt]].
unfold IeeeUpward2MulLane.notbig in NH.
apply (lt_abs_cmax prec emax nan_abs) in NH. destruct NH as [Fh Lh].
rewrite (upward_xval_finite prec emax _ Fh), (xru_real prec emax) in Et.
assert (OO : Omega prec emax = Om) by reflexivity. rewrite OO in Et.
assert (O0 : 0 < Om) by exact (upward2_omega_pos prec emax).
set (hv := val (fst (snd (lane ph pl qh ql)))) in *.
assert (E : hv = fst (snd (pm ph pl qh ql))).
{ rewrite Rt. revert Et.
  destruct (Rlt_bool_spec Om t) as [K1|K1]; [intros K; discriminate K|].
  destruct (Rlt_bool_spec t (- Om)) as [K2|K2]; intros K; injection K as K.
  - rewrite K, Rabs_Ropp, Rabs_pos_eq in Lh by lra. lra.
  - exact K. }
assert (A : Rabs (fst (snd (pm ph pl qh ql))) < Om) by (rewrite <- E; exact Lh).
assert (Rg : - Om <= fst (snd (pm ph pl qh ql)) <= Om)
  by (destruct (Rabs_def2 _ _ A) as [A1 A2]; lra).
destruct (mul_lane_real prec emax nan_plus nan_minus nan_mult nan_fma nan_opp nan_abs H7
            ph pl qh ql Fph Fpl Fqh Fql UP UQ NP Rg) as [_ [V W]].
exact (conj V (conj W A)).
Qed.

(* What a candidate gives: a pair of the format, upper-normalized, with its head below Omega in
   magnitude, at least the exact product ex of its operands, and within 40 u^2 |v| + 8 eta of
   every v at least ex, and (negated) of every v at most -ex. *)
Definition lane_good (h l : float) (ex : R) : Prop :=
  finite h /\ finite l /\ upper_normalized emin prec (val h) (val l) /\ Rabs (val h) < Om /\
  ex <= val h + val l /\
  (forall v, ex <= v -> val h + val l - v <= 40 * (u prec * u prec) * Rabs v + 8 * eta emin) /\
  (forall v, v <= - ex ->
   v - (- (val h + val l)) <= 40 * (u prec * u prec) * Rabs v + 8 * eta emin).

Lemma cand_core :
  (7 <= prec)%Z ->
  forall ph pl qh ql : float,
  upward_bound_2 ph pl -> finite qh -> finite ql -> up_or_neg emin prec (val qh) (val ql) ->
  notbig (fst (lane ph pl qh ql)) = true -> notbig (fst (snd (lane ph pl qh ql))) = true ->
  upper_pair ph pl /\
  lane_good (fst (snd (lane ph pl qh ql))) (snd (snd (lane ph pl qh ql)))
    ((val ph + val pl) * (val qh + val ql)).
Proof.
intros H7 ph pl qh ql Bp Fqh Fql UQ NP NH.
assert (Fph : finite ph) by exact (proj1 (notbig_mul prec emax nan_mult nan_abs ph qh NP)).
assert (Pp := upward2_bound_finite prec emax ph pl Bp Fph).
assert (UP : up_or_neg emin prec (val ph) (val pl))
  by exact (un_up emin prec _ _ (upper_pair_normalized prec emax _ _ Pp)).
destruct (lane_ok H7 ph pl qh ql Fph (proj1 (proj2 Pp)) Fqh Fql UP UQ NP NH) as [V [W A]].
destruct (upward_xval_real prec emax _ _ V) as [Fh Vh].
destruct (upward_xval_real prec emax _ _ W) as [Fl Vl].
split; [exact Pp|]. unfold lane_good. rewrite Vh, Vl.
split; [exact Fh|split; [exact Fl|split; [|split; [exact A|split; [|split]]]]].
- exact (pair_mul_normalized emin prec _ _ _ _).
- exact (pair_mul_upper emin prec _ _ _ _).
- intros v K. exact (lane_upper emin prec H7 _ _ _ _ v UP UQ K).
- intros v K. exact (lane_lower emin prec H7 _ _ _ _ v UP UQ K).
Qed.

(* The exact product of a candidate's operands. *)
Definition cex (m : bool) (p1 l1 p2 l2 q ql : float) : R :=
  if m then (val p1 + val l1) * (- (val q + val ql)) else (val p2 + val l2) * (val q + val ql).

Lemma cex_zero :
  forall (m : bool) (p1 l1 p2 l2 q ql : float), val q + val ql = 0 -> cex m p1 l1 p2 l2 q ql = 0.
Proof. intros [|] p1 l1 p2 l2 q ql E; unfold cex; rewrite E; ring. Qed.

Lemma cand_heads :
  forall (m : bool) (p1 l1 p2 l2 q ql : float),
  notbig (fst (cand m p1 l1 p2 l2 q ql)) = true -> finite (if m then p1 else p2) /\ finite q.
Proof.
intros m p1 l1 p2 l2 q ql K. unfold cand in K. rewrite lane_fst in K.
destruct (notbig_mul prec emax nan_mult nan_abs _ _ K) as [F1 [F2 _]].
split; [exact F1|]. destruct m; [exact (fneg_finite q F2)|exact F2].
Qed.

Lemma cand_facts :
  (7 <= prec)%Z ->
  forall (m : bool) (p1 l1 p2 l2 q ql : float),
  upward_bound_2 p1 l1 -> upward_bound_2 p2 l2 -> upward_bound_2 q ql ->
  notbig (fst (cand m p1 l1 p2 l2 q ql)) = true ->
  notbig (fst (snd (cand m p1 l1 p2 l2 q ql))) = true ->
  lane_good (fst (snd (cand m p1 l1 p2 l2 q ql))) (snd (snd (cand m p1 l1 p2 l2 q ql)))
    (cex m p1 l1 p2 l2 q ql).
Proof.
intros H7 m p1 l1 p2 l2 q ql B1 B2 Bq NP NH.
destruct (cand_heads _ _ _ _ _ _ _ NP) as [_ Fq].
assert (Pq := upward2_bound_finite prec emax q ql Bq Fq).
assert (Nq := upper_pair_normalized prec emax q ql Pq).
assert (Fql := proj1 (proj2 Pq)).
unfold cand in NP, NH |- *. unfold cex.
destruct m.
- assert (UQ : up_or_neg emin prec (val (fneg q)) (val (fneg ql)))
    by (rewrite !fneg_val; exact (un_neg emin prec _ _ Nq)).
  destruct (cand_core H7 p1 l1 (fneg q) (fneg ql) B1 (fneg_finite' q Fq) (fneg_finite' ql Fql)
              UQ NP NH) as [_ K].
  rewrite !fneg_val in K.
  replace (- val q + - val ql) with (- (val q + val ql)) in K by ring. exact K.
- destruct (cand_core H7 p2 l2 q ql B2 Fq Fql (un_up emin prec _ _ Nq) NP NH) as [_ K]. exact K.
Qed.

(** * The lexmax of two candidates *)

(* The listing's lexmax of two pairs of finite limbs, each with a zero second limb at a zero
   head, has the real model's lexmax as its values, whatever the signs of the heads. *)
Lemma lexmax_real_refl :
  forall ah al bh bl : float, finite ah -> finite al -> finite bh -> finite bl ->
  (val ah = 0 -> val al = 0) -> (val bh = 0 -> val bl = 0) ->
  let m := lexmax_f ah al bh bl in
  let r := lexmax (val ah) (val al) (val bh) (val bl) in
  finite (fst m) /\ finite (snd m) /\ val (fst m) = fst r /\ val (snd m) = snd r.
Proof.
intros ah al bh bl Fah Fal Fbh Fbl Za Zb. cbv zeta.
unfold IeeeUpward2MulLane.lexmax_f, lexmax, vmax, eqb, blend. cbv zeta. cbn [fst snd].
destruct (max_nl_real prec emax max_nl max_nl_ok_ ah bh Fah Fbh) as [Fm [Vm Em]].
destruct (max_nl_real prec emax max_nl max_nl_ok_ al bl Fal Fbl) as [F1 [V1 _]].
assert (Nah : ~ nan ah) by (intros N; exact (upward2_nan_not_finite prec emax ah N Fah)).
assert (Nbh : ~ nan bh) by (intros N; exact (upward2_nan_not_finite prec emax bh N Fbh)).
set (mh := max_nl ah bh) in *.
assert (Vr : val mh = (if Rlt_bool (val bh) (val ah) then val ah else val bh)).
{ rewrite Vm. unfold Rmax. destruct (Rlt_bool_spec (val bh) (val ah));
  destruct (Rle_dec (val ah) (val bh)); lra. }
split; [exact Fm|]. rewrite <- Vr.
(* same on two different values: false *)
assert (Sne : forall a b : float, finite a -> finite b -> val a <> val b -> same a b = false).
{ intros a b Fa Fb D.
  assert (Na : ~ nan a) by (intros N; exact (upward2_nan_not_finite prec emax a N Fa)).
  assert (Nb : ~ nan b) by (intros N; exact (upward2_nan_not_finite prec emax b N Fb)).
  destruct (same a b) eqn:S; [|reflexivity]. exfalso.
  destruct (same_ok_ a b Na Nb) as [S1 _]. specialize (S1 S).
  rewrite (upward_xval_finite prec emax a Fa), (upward_xval_finite prec emax b Fb) in S1.
  injection S1 as S1. exact (D S1). }
destruct (Req_dec (val mh) 0) as [Z|Z].
- destruct (Req_dec (val ah) 0) as [A0|A0]; destruct (Req_dec (val bh) 0) as [B0|B0].
  + (* both heads zeros: so are the second limbs, whichever is chosen *)
    assert (A1 := Za A0). assert (B1 := Zb B0).
    rewrite Z, A0, B0. rewrite (Req_bool_true 0 0 eq_refl).
    destruct (same mh ah); destruct (same mh bh); cbn [andb];
      (split; [assumption|split; [reflexivity|]]); rewrite ?V1; rewrite ?A1, ?B1;
      unfold Rmax; try destruct (Rle_dec 0 0); try destruct (Rlt_bool 0 0); reflexivity.
  + (* ah is the zero, bh < 0: max_nl returns ah, on which same is true (same_refl_ok) *)
    assert (E : mh = ah).
    { destruct Em as [E|E]; [exact E|]. exfalso. apply B0. rewrite <- E. exact Z. }
    rewrite E. rewrite (same_refl_ok_ ah Nah).
    rewrite (Sne ah bh Fah Fbh ltac:(rewrite A0; intros K; apply B0; symmetry; exact K)).
    rewrite (Req_bool_true (val ah) (val ah) eq_refl).
    rewrite (Req_bool_false (val ah) (val bh)) by (rewrite A0; intros K; apply B0; symmetry; exact K).
    cbn [andb]. split; [exact Fal|split; reflexivity].
  + (* bh is the zero, ah < 0 *)
    assert (E : mh = bh).
    { destruct Em as [E|E]; [|exact E]. exfalso. apply A0. rewrite <- E. exact Z. }
    rewrite E. rewrite (same_refl_ok_ bh Nbh).
    rewrite (Sne bh ah Fbh Fah ltac:(rewrite B0; intros K; apply A0; symmetry; exact K)).
    rewrite (Req_bool_true (val bh) (val bh) eq_refl).
    rewrite (Req_bool_false (val bh) (val ah)) by (rewrite B0; intros K; apply A0; symmetry; exact K).
    cbn [andb]. split; [exact Fbl|split; reflexivity].
  + exfalso. destruct Em as [E|E]; rewrite E in Z; [exact (A0 Z)|exact (B0 Z)].
- rewrite (same_real prec emax same same_ok_ mh ah Fm Fah Z),
    (same_real prec emax same same_ok_ mh bh Fm Fbh Z).
  destruct (Req_bool (val mh) (val ah)); destruct (Req_bool (val mh) (val bh)); cbn [andb];
    (split; [assumption|split; [reflexivity|]]); try reflexivity.
  rewrite V1. unfold Rmax. destruct (Rlt_bool_spec (val bl) (val al));
    destruct (Rle_dec (val al) (val bl)); lra.
Qed.

(* The lexmax of two candidates: an upper-normalized pair of the format with its head below
   Omega in magnitude, of value the greater of the two. *)
Lemma lexmax_pair :
  forall ah al bh bl : float, finite ah -> finite al -> finite bh -> finite bl ->
  upper_normalized emin prec (val ah) (val al) -> upper_normalized emin prec (val bh) (val bl) ->
  Rabs (val ah) < Om -> Rabs (val bh) < Om ->
  let m := lexmax_f ah al bh bl in
  finite (fst m) /\ finite (snd m) /\ upper_normalized emin prec (val (fst m)) (val (snd m)) /\
  Rabs (val (fst m)) < Om /\ val (fst m) + val (snd m) = Rmax (val ah + val al) (val bh + val bl).
Proof.
intros ah al bh bl Fah Fal Fbh Fbl Na Nb Aa Ab. cbv zeta.
destruct (lexmax_real_refl ah al bh bl Fah Fal Fbh Fbl
            (proj2 (proj2 (upper_normalized_sign emin prec _ _ Na)))
            (proj2 (proj2 (upper_normalized_sign emin prec _ _ Nb)))) as [F1 [F2 [V1 V2]]].
destruct (lexmax_correct emin prec _ _ _ _ Na Nb) as [C [S U]].
rewrite V1, V2.
split; [exact F1|split; [exact F2|split; [exact U|split; [|exact S]]]].
destruct C as [E|E]; rewrite E; cbn [fst]; assumption.
Qed.

(** * The five conclusions *)

Lemma sel2_finish :
  forall xuh xul xnh xnl yuh yul ynh ynl zuh zul znh znl : float,
  upward_2 xuh xul xnh xnl -> upward_2 yuh yul ynh ynl ->
  upward_nonempty_2 xuh xul xnh xnl -> upward_nonempty_2 yuh yul ynh ynl ->
  finite zuh -> finite zul -> finite znh -> finite znl ->
  upper_normalized emin prec (val zuh) (val zul) -> upper_normalized emin prec (val znh) (val znl) ->
  Rabs (val zuh) < Om -> Rabs (val znh) < Om ->
  (forall t s, in_upward_2 xuh xul xnh xnl t -> in_upward_2 yuh yul ynh ynl s ->
   - (val znh + val znl) <= t * s <= val zuh + val zul) ->
  (upward_bounded_2 xuh xul xnh xnl -> upward_bounded_2 yuh yul ynh ynl ->
   forall lo hi : R,
   range_lower (range_2 Rmult (in_upward_2 xuh xul xnh xnl) (in_upward_2 yuh yul ynh ynl)) (XFin lo) ->
   range_upper (range_2 Rmult (in_upward_2 xuh xul xnh xnl) (in_upward_2 yuh yul ynh ynl)) (XFin hi) ->
   lo - (- (val znh + val znl)) <= 40 * (u prec * u prec) * Rabs lo + 8 * eta emin /\
   (val zuh + val zul) - hi <= 40 * (u prec * u prec) * Rabs hi + 8 * eta emin) ->
  concl xuh xul xnh xnl yuh yul ynh ynl zuh zul znh znl.
Proof.
intros xuh xul xnh xnl yuh yul ynh ynl zuh zul znh znl CX CY NX NY Fzuh Fzul Fznh Fznl
  Nu Nn Au An MR W.
assert (Pzu : upper_pair zuh zul).
{ split; [exact Fzuh|split; [exact Fzul|split]].
  - exact (proj2 (proj2 Nu)).
  - intros K. lra. }
assert (Pzn : upper_pair znh znl).
{ split; [exact Fznh|split; [exact Fznl|split]].
  - exact (proj2 (proj2 Nn)).
  - intros K. lra. }
destruct (upward_nonempty_2_member prec emax _ _ _ _ NX) as [x0 Hx0].
destruct (upward_nonempty_2_member prec emax _ _ _ _ NY) as [y0 Hy0].
destruct (MR _ _ Hx0 Hy0) as [M1 M2].
assert (Nz : upward_nonempty_2 zuh zul znh znl).
{ split; [left; exact Pzu|split; [left; exact Pzn|]].
  rewrite (upper_pair_xval_2 prec emax _ _ Pzu), (upper_pair_xval_2 prec emax _ _ Pzn).
  split; [|split; reflexivity]. cbn [xopp]. apply upward2_xle_fin. lra. }
assert (I3 : forall x y : R, in_upward_2 xuh xul xnh xnl x -> in_upward_2 yuh yul ynh ynl y ->
             in_upward_2 zuh zul znh znl (x * y)).
{ intros x y Hx Hy. destruct (MR _ _ Hx Hy) as [K1 K2].
  unfold in_upward_2, xmember.
  rewrite (upper_pair_xval_2 prec emax _ _ Pzu), (upper_pair_xval_2 prec emax _ _ Pzn).
  cbn [xopp]. split; apply upward2_xle_fin; lra. }
unfold concl. cbv zeta.
split; [right; exact Nz|].
split.
{ split.
  - intros E. elim (upward_empty_not_nonempty_2 prec emax _ _ _ _ E Nz).
  - intros [E|E].
    + elim (upward_empty_not_nonempty_2 prec emax _ _ _ _ E NX).
    + elim (upward_empty_not_nonempty_2 prec emax _ _ _ _ E NY). }
split; [exact I3|].
split.
{ intros BX BY lo0 hi0 L U _ _.
  destruct (W BX BY lo0 hi0 L U) as [W1 W2].
  assert (E1 : 40 * (bpow radix2 (- prec)) ^ 2 = 40 * (u prec * u prec)) by (unfold u; ring).
  assert (E2 : bpow radix2 (ieee_emin prec emax) = eta emin) by reflexivity.
  rewrite E1, E2.
  split; [split; assumption|split; assumption]. }
intros Bz z [x [y [Hx [Hy E]]]]. subst z.
exact (upward_2_bounded_range prec emax _ _ _ _ Nz (proj1 Bz) (proj2 Bz) _ (I3 x y Hx Hy)).
Qed.

(* The four candidates, of the four tests, give the five conclusions. The tests of x's heads say
   their sign when the head is finite; a candidate uses the bound of x its mask chooses. *)
Lemma assemble :
  forall (xuh xul xnh xnl yuh yul ynh ynl : float) (bz az dn cp : bool)
         (f1h f1l f2h f2l f3h f3l f4h f4l : float),
  upward_2 xuh xul xnh xnl -> upward_2 yuh yul ynh ynl ->
  upward_nonempty_2 xuh xul xnh xnl -> upward_nonempty_2 yuh yul ynh ynl ->
  upper_pair yuh yul -> upper_pair ynh ynl ->
  (forall l : float, upper_pair xuh l -> (bz = true -> val xuh + val l <= 0) /\
                                         (bz = false -> 0 <= val xuh + val l)) ->
  (forall l : float, upper_pair xnh l -> (az = true -> val xnh + val l <= 0) /\
                                         (az = false -> 0 <= val xnh + val l)) ->
  (dn = true -> val yuh + val yul <= 0) -> (dn = false -> 0 <= val yuh + val yul) ->
  (cp = true -> val ynh + val ynl <= 0) -> (cp = false -> 0 <= val ynh + val ynl) ->
  finite (if bz && cp then xuh else xnh) -> finite (if bz && dn then xuh else xnh) ->
  finite (if az && dn then xnh else xuh) -> finite (if az && cp then xnh else xuh) ->
  lane_good f1h f1l (cex (bz && cp) xuh xul xnh xnl ynh ynl) ->
  lane_good f2h f2l (cex (az && dn) xnh xnl xuh xul yuh yul) ->
  lane_good f3h f3l (cex (bz && dn) xuh xul xnh xnl yuh yul) ->
  lane_good f4h f4l (cex (az && cp) xnh xnl xuh xul ynh ynl) ->
  concl xuh xul xnh xnl yuh yul ynh ynl
    (fst (lexmax_f f1h f1l f2h f2l)) (snd (lexmax_f f1h f1l f2h f2l))
    (fst (lexmax_f f3h f3l f4h f4l)) (snd (lexmax_f f3h f3l f4h f4l)).
Proof.
intros xuh xul xnh xnl yuh yul ynh ynl bz az dn cp f1h f1l f2h f2l f3h f3l f4h f4l
  CX CY NX NY Pyu Pyn Sbz Saz Sd1 Sd0 Sc1 Sc0 G1 G2 G3 G4 L1 L2 L3 L4.
destruct L1 as [F1h [F1l [N1 [A1 [E1 [W1 V1]]]]]].
destruct L2 as [F2h [F2l [N2 [A2 [E2 [W2 V2]]]]]].
destruct L3 as [F3h [F3l [N3 [A3 [E3 [W3 V3]]]]]].
destruct L4 as [F4h [F4l [N4 [A4 [E4 [W4 V4]]]]]].
destruct (lexmax_pair _ _ _ _ F1h F1l F2h F2l N1 N2 A1 A2) as [Gu1 [Gu2 [Gnu [Gau Gsu]]]].
destruct (lexmax_pair _ _ _ _ F3h F3l F4h F4l N3 N4 A3 A4) as [Gn1 [Gn2 [Gnn [Gan Gsn]]]].
destruct (pairs_members _ _ _ _ NY Pyu Pyn) as [Ey MY].
(* when x's bounds are finite: upper pairs, their signs, the members *)
assert (Cx : finite xuh -> finite xnh ->
   (bz = true -> val xuh + val xul <= 0) /\ (bz = false -> 0 <= val xuh + val xul) /\
   (az = true -> val xnh + val xnl <= 0) /\ (az = false -> 0 <= val xnh + val xnl) /\
   - (val xnh + val xnl) <= val xuh + val xul /\
   (forall t, in_upward_2 xuh xul xnh xnl t <->
              - (val xnh + val xnl) <= t <= val xuh + val xul)).
{ intros Fxu Fxn. pose proof NX as [Bxu [Bxn _]].
  assert (Pxu := upward2_bound_finite prec emax _ _ Bxu Fxu).
  assert (Pxn := upward2_bound_finite prec emax _ _ Bxn Fxn).
  destruct (pairs_members _ _ _ _ NX Pxu Pxn) as [Ex MX].
  destruct (Sbz xul Pxu) as [Sb1 Sb0]. destruct (Saz xnl Pxn) as [Sa1 Sa0].
  exact (conj Sb1 (conj Sb0 (conj Sa1 (conj Sa0 (conj Ex MX))))). }
apply sel2_finish; try assumption.
- (* containment *)
  intros t s Ht Hs. rewrite Gsu, Gsn. apply MY in Hs.
  destruct (finite_dec prec emax xuh) as [Fxu|Fxu];
    [destruct (finite_dec prec emax xnh) as [Fxn|Fxn]|].
  + (* x's bounds finite: the corners *)
    destruct (Cx Fxu Fxn) as [Sb1 [Sb0 [Sa1 [Sa0 [Ex MX]]]]]. apply MX in Ht.
    exact (corners_sel2 bz az dn cp _ _ _ _ _ _ _ _ t s Sb1 Sb0 Sa1 Sa0 Sd1 Sd0 Sc1 Sc0 Ht Hs
             E1 E2 E3 E4).
  + (* the lower bound of x infinite: the masks of the candidates that would use it are true, so
       both tests of y are true and y is [0, 0] *)
    apply not_finite in Fxn.
    assert (Ma := mask_true _ _ _ G1 Fxn). assert (Mc := mask_true _ _ _ G2 Fxn).
    apply andb_prop in Ma. apply andb_prop in Mc.
    assert (Yd := Sd1 (proj2 Mc)). assert (Yc := Sc1 (proj2 Ma)).
    assert (Y0 : val yuh + val yul = 0) by lra. assert (Y1 : val ynh + val ynl = 0) by lra.
    assert (S0 : s = 0) by lra. rewrite S0, Rmult_0_r.
    rewrite (cex_zero _ _ _ _ _ _ _ Y1) in E1. rewrite (cex_zero _ _ _ _ _ _ _ Y0) in E3.
    assert (R1 := Rmax_l (val f1h + val f1l) (val f2h + val f2l)).
    assert (R3 := Rmax_l (val f3h + val f3l) (val f4h + val f4l)).
    lra.
  + (* the upper bound of x infinite: the same, with the other two masks *)
    apply not_finite in Fxu.
    assert (Mb := mask_true _ _ _ G3 Fxu). assert (Md := mask_true _ _ _ G4 Fxu).
    apply andb_prop in Mb. apply andb_prop in Md.
    assert (Yd := Sd1 (proj2 Mb)). assert (Yc := Sc1 (proj2 Md)).
    assert (Y0 : val yuh + val yul = 0) by lra. assert (Y1 : val ynh + val ynl = 0) by lra.
    assert (S0 : s = 0) by lra. rewrite S0, Rmult_0_r.
    rewrite (cex_zero _ _ _ _ _ _ _ Y0) in E2. rewrite (cex_zero _ _ _ _ _ _ _ Y1) in E4.
    assert (R2 := Rmax_r (val f1h + val f1l) (val f2h + val f2l)).
    assert (R4 := Rmax_r (val f3h + val f3l) (val f4h + val f4l)).
    lra.
- (* the width *)
  intros [Fxu Fxn] _ lo0 hi0 [L _] [U _].
  destruct (Cx Fxu Fxn) as [_ [_ [_ [_ [Ex MX]]]]].
  rewrite Gsu, Gsn.
  assert (Hi : forall t s, - (val xnh + val xnl) <= t <= val xuh + val xul ->
               - (val ynh + val ynl) <= s <= val yuh + val yul -> t * s <= hi0).
  { intros t s Ht Hs. apply upward2_xle_fin. apply U.
    exists t, s. split; [apply MX; exact Ht|split; [apply MY; exact Hs|reflexivity]]. }
  assert (Lo : forall t s, - (val xnh + val xnl) <= t <= val xuh + val xul ->
               - (val ynh + val ynl) <= s <= val yuh + val yul -> lo0 <= t * s).
  { intros t s Ht Hs. apply upward2_xle_fin. apply L.
    exists t, s. split; [apply MX; exact Ht|split; [apply MY; exact Hs|reflexivity]]. }
  assert (K1 : (if bz && cp then (val xuh + val xul) * (- (val ynh + val ynl))
                else (val xnh + val xnl) * (val ynh + val ynl)) <= hi0).
  { destruct (bz && cp).
    - apply Hi; lra.
    - replace ((val xnh + val xnl) * (val ynh + val ynl))
        with ((- (val xnh + val xnl)) * (- (val ynh + val ynl))) by ring. apply Hi; lra. }
  assert (K2 : (if az && dn then (val xnh + val xnl) * (- (val yuh + val yul))
                else (val xuh + val xul) * (val yuh + val yul)) <= hi0).
  { destruct (az && dn).
    - replace ((val xnh + val xnl) * (- (val yuh + val yul)))
        with ((- (val xnh + val xnl)) * (val yuh + val yul)) by ring. apply Hi; lra.
    - apply Hi; lra. }
  assert (K3 : lo0 <= - (if bz && dn then (val xuh + val xul) * (- (val yuh + val yul))
                         else (val xnh + val xnl) * (val yuh + val yul))).
  { destruct (bz && dn).
    - replace (- ((val xuh + val xul) * (- (val yuh + val yul))))
        with ((val xuh + val xul) * (val yuh + val yul)) by ring. apply Lo; lra.
    - replace (- ((val xnh + val xnl) * (val yuh + val yul)))
        with ((- (val xnh + val xnl)) * (val yuh + val yul)) by ring. apply Lo; lra. }
  assert (K4 : lo0 <= - (if az && cp then (val xnh + val xnl) * (- (val ynh + val ynl))
                         else (val xuh + val xul) * (val ynh + val ynl))).
  { destruct (az && cp).
    - replace (- ((val xnh + val xnl) * (- (val ynh + val ynl))))
        with ((- (val xnh + val xnl)) * (- (val ynh + val ynl))) by ring. apply Lo; lra.
    - replace (- ((val xuh + val xul) * (val ynh + val ynl)))
        with ((val xuh + val xul) * (- (val ynh + val ynl))) by ring. apply Lo; lra. }
  split.
  + unfold Rmax. destruct (Rle_dec _ _); [exact (V4 lo0 K4)|exact (V3 lo0 K3)].
  + unfold Rmax. destruct (Rle_dec _ _); [exact (W2 hi0 K2)|exact (W1 hi0 K1)].
Qed.

(** * The fast path *)

Lemma ok_case :
  (7 <= prec)%Z ->
  forall xuh xul xnh xnl yuh yul ynh ynl : float,
  upward_2 xuh xul xnh xnl -> upward_2 yuh yul ynh ynl ->
  s2_ok xuh xul xnh xnl yuh yul ynh ynl = true ->
  let '(zuh, zul, znh, znl) := s2_m xuh xul xnh xnl yuh yul ynh ynl in
  concl xuh xul xnh xnl yuh yul ynh ynl zuh zul znh znl.
Proof.
intros H7 xuh xul xnh xnl yuh yul ynh ynl CX CY OK.
unfold s2_ok in OK. unfold s2_m. cbv beta iota zeta in OK |- *.
(* the eight tests *)
apply negb_true_iff, orb_false_iff in OK. destruct OK as [OU ON].
apply orb_false_iff in OU. destruct OU as [OU1 OU2].
apply orb_false_iff in OU1. destruct OU1 as [N1 N2].
apply orb_false_iff in OU2. destruct OU2 as [N3 N4].
apply orb_false_iff in ON. destruct ON as [ON1 ON2].
apply orb_false_iff in ON1. destruct ON1 as [N5 N6].
apply orb_false_iff in ON2. destruct ON2 as [N7 N8].
apply negb_false_iff in N1. apply negb_false_iff in N2. apply negb_false_iff in N3.
apply negb_false_iff in N4. apply negb_false_iff in N5. apply negb_false_iff in N6.
apply negb_false_iff in N7. apply negb_false_iff in N8.
(* the heads the candidates use are finite: y's two, and at least one of x's *)
destruct (cand_heads _ _ _ _ _ _ _ N1) as [G1 Fynh].
destruct (cand_heads _ _ _ _ _ _ _ N2) as [G2 _].
destruct (cand_heads _ _ _ _ _ _ _ N5) as [G3 Fyuh].
destruct (cand_heads _ _ _ _ _ _ _ N6) as [G4 _].
assert (NY := nonempty_of_finite _ _ _ _ CY (or_introl Fyuh)).
assert (NX := nonempty_of_finite _ _ _ _ CX (sel_finite _ _ _ G1)).
pose proof NX as [Bxu [Bxn _]]. pose proof NY as [Byu [Byn _]].
assert (Pyu := upward2_bound_finite prec emax _ _ Byu Fyuh).
assert (Pyn := upward2_bound_finite prec emax _ _ Byn Fynh).
destruct (sign_value lt0 lt0_ok_ _ _ Pyu) as [Sd1 Sd0].
destruct (sign_value lt0 lt0_ok_ _ _ Pyn) as [Sc1 Sc0].
apply (assemble xuh xul xnh xnl yuh yul ynh ynl (le0 xuh) (le0 xnh) (lt0 yuh) (lt0 ynh));
  try assumption.
- intros l P. exact (sign_value le0 le0_ok_ _ _ P).
- intros l P. exact (sign_value le0 le0_ok_ _ _ P).
- exact (cand_facts H7 _ _ _ _ _ _ _ Bxu Bxn Byn N1 N3).
- exact (cand_facts H7 _ _ _ _ _ _ _ Bxn Bxu Byu N2 N4).
- exact (cand_facts H7 _ _ _ _ _ _ _ Bxu Bxn Byu N5 N7).
- exact (cand_facts H7 _ _ _ _ _ _ _ Bxn Bxu Byn N6 N8).
Qed.

(** * The theorem, in the section *)

Theorem sel2_main :
  (7 <= prec)%Z ->
  forall xuh xul xnh xnl yuh yul ynh ynl : float,
  upward_2 xuh xul xnh xnl -> upward_2 yuh yul ynh ynl ->
  let '(zuh, zul, znh, znl) :=
    Upward2Model.upward_mul_sel2_2 prec emax nan_plus nan_minus nan_mult nan_fma nan_opp nan_abs
      nan_const max_nl le0 lt0 same xuh xul xnh xnl yuh yul ynh ynl in
  concl xuh xul xnh xnl yuh yul ynh ynl zuh zul znh znl.
Proof.
intros H7 xuh xul xnh xnl yuh yul ynh ynl CX CY.
rewrite sel2_eq.
destruct (s2_ok xuh xul xnh xnl yuh yul ynh ynl) eqn:OK.
- rewrite pick_true. exact (ok_case H7 _ _ _ _ _ _ _ _ CX CY OK).
- rewrite pick_false.
  exact (IeeeUpward2Mul.upward_mul_2_correct prec emax prec_gt_0_ prec_lt_emax_ nan_plus
           nan_minus nan_mult nan_fma nan_opp nan_abs nan_const max_nl max_nl_ok_ le0 le0_ok_
           same same_ok_ H7 xuh xul xnh xnl yuh yul ynh ynl CX CY).
Qed.

End Sel2.

Theorem upward_mul_sel2_2_correct : upward_mul_sel2_2_spec.
Proof.
intros prec emax Hp He nan_plus nan_minus nan_mult nan_fma nan_opp nan_abs nan_const max_nl Hmax
  le0 lt0 Hle0 Hlt0 same Hsame Hrefl H7 xuh xul xnh xnl yuh yul ynh ynl CX CY.
exact (@sel2_main prec emax Hp He nan_plus nan_minus nan_mult nan_fma nan_opp nan_abs nan_const
         max_nl Hmax le0 lt0 Hle0 Hlt0 same Hsame Hrefl H7 xuh xul xnh xnl yuh yul ynh ynl CX CY).
Qed.
