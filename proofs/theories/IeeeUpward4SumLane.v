(* One lane of the four-limb sums in the IEEE model, on all values: upward_add_4 (and so
   upward_sub_4, upward_width_4, upward_radius_4) and upward_add_num_4
   (docs/developer/design/upward-k.md, "The IEEE layer at four limbs").

   The lemmas follow the listings (gen/kernels/upward_add_4.kernel,
   gen/kernels/upward_add_num_4.kernel), each statement a named value with its equation. The
   blocks of the networks are the lemmas of IeeeUpward4SumSteps.v (ts_w, fts_w, addn_block,
   casc_block, test2), which hold for every number of limbs; what is particular to four limbs is
   which block feeds which, here:
   - heads4: the heads' two-sum and the cascade; levels_add, levels_num: the later limbs and the
     levels; front_add, front_num: up to the five limbs that are renormalized;
   - renorm5: their renormalization into the first candidate; pass4: one pass of the guard (twice);
     fallback4: the two-limb normalization; back: the three tests and the selection;
   - add4_lane_ieee, add_num4_lane_ieee: the lanes with their specials.

   The argument (the one of the two-limb lanes, IeeeUpward2SumLane.add_lane_bound, with four
   limbs). On finite operands whose heads' sum is at most Omega, every value is finite, every
   later limb is at most 0, and the limbs of each candidate add up to at least x + y: every block
   moves the total up (cand, the conjunct on S). The candidate the guard keeps is normalized when
   its head is above -Omega: its first two pairs by the IEEE test that kept it (test2: a passed
   test add_ru(h, l) == h with h above -Omega is a clean operation, so RU(h + l) = h, and l is
   above -U), its last pair because it comes from a block whose sum is above -Omega, hence clean
   (cand, the last conjunct); the fallback's pair by its two-sum, its zeros trivially. The
   specials keep the limbs when the head is strictly within Omega, and give zeros when it is
   +-Omega (IeeeUpward4SumSteps.specials_k): no hypothesis on the precision. A heads' sum above
   Omega, or an operand +infinity, gives (+infinity, 0, 0, 0); a NaN operand gives a NaN head and
   zeros. *)
From Stdlib Require Import Reals ZArith List Bool Lia Lra.
From Flocq Require Import Core Binary.
From Kairn Require Import IeeeVocabulary IeeeExt IeeeDirected IeeeInterval1.
From Kairn Require Import IeeeUpwardVocabulary IeeeUpwardVocabulary2 IeeeUpwardVocabularyK.
From Kairn Require Import IeeeUpwardMax IeeeUpwardOps.
From Kairn Require IeeeOperations IeeeUpwardOperations IeeeUpwardOps2 Upward2RealSum.
From Kairn Require IeeeUpwardKFacts IeeeUpward4SumSteps.
Import ListNotations.
Open Scope R_scope.

Section Lane.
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
(* Every lemma takes all the variables above, in this order. *)
Local Set Default Proof Using "All".

Notation emin := (3 - emax - prec)%Z.
Notation fexp := (FLT_exp emin prec).
Notation format := (generic_format radix2 fexp).
Notation RUf := (round radix2 fexp Zceil).
Notation Om := (omega prec emax).
Notation xv := (@xval prec emax).
Notation add_ru := (IeeeUpwardOperations.add_ru prec emax nan_plus).
Notation sub_ru := (IeeeUpwardOperations.sub_ru prec emax nan_minus).
Notation fabs := (IeeeOperations.abs prec emax nan_abs).
Notation fle := (IeeeOperations.le prec emax).
Notation flt := (IeeeOperations.lt prec emax).
Notation feq := (IeeeOperations.eq prec emax).
Notation pzero := (IeeeOperations.pzero prec emax).
Notation pinf := (IeeeOperations.pinf prec emax).
Notation cmax := (IeeeUpwardOperations.cmax prec emax).

Local Notation ts_w := (IeeeUpward4SumSteps.ts_w prec emax nan_plus nan_minus nan_abs min_nl max_nl min_ok max_ok).
Local Notation fts_w := (IeeeUpward4SumSteps.fts_w prec emax nan_plus nan_minus nan_abs min_nl max_nl min_ok max_ok).
Local Notation addn_block :=
  (IeeeUpward4SumSteps.addn_block prec emax nan_plus nan_minus nan_abs min_nl max_nl min_ok max_ok).
Local Notation ts_block :=
  (IeeeUpward4SumSteps.ts_block prec emax nan_plus nan_minus nan_abs min_nl max_nl min_ok max_ok).
Local Notation casc_block :=
  (IeeeUpward4SumSteps.casc_block prec emax nan_plus nan_minus nan_abs min_nl max_nl min_ok max_ok).
Local Notation test2 := (IeeeUpward4SumSteps.test2 prec emax nan_plus nan_minus nan_abs min_nl max_nl min_ok max_ok).
Local Notation specials_k :=
  (IeeeUpward4SumSteps.specials_k prec emax nan_plus nan_minus nan_abs min_nl max_nl min_ok max_ok).
Local Notation upper_exp_4 :=
  (IeeeUpward4SumSteps.upper_exp_4 prec emax nan_plus nan_minus nan_abs min_nl max_nl min_ok max_ok).
Local Notation sum_le_Om :=
  (IeeeUpward4SumSteps.sum_le_Om prec emax nan_plus nan_minus nan_abs min_nl max_nl min_ok max_ok).
Local Notation val_fmt := (IeeeUpward4SumSteps.val_fmt prec emax nan_plus nan_minus nan_abs min_nl max_nl min_ok max_ok).
Local Notation Om_pos := (IeeeUpward4SumSteps.Om_pos prec emax nan_plus nan_minus nan_abs min_nl max_nl min_ok max_ok).
Local Notation ru_pairs := (IeeeUpward4SumSteps.ru_pairs prec emax).
Local Notation upward_bound_k_cases := (IeeeUpwardKFacts.upward_bound_k_cases prec emax).

(** * Candidates and the front of a lane *)

(* A candidate (c0, c1, c2, c3) of a lane below a head h0 and above a total S: finite, its
   later limbs at most 0, its head at most h0, its total at least S, its last pair normalized
   when its third limb is above -Omega. *)
Definition cand (h0 S : R) (c0 c1 c2 c3 : float) : Prop :=
  finite c0 /\ finite c1 /\ finite c2 /\ finite c3 /\
  val c1 <= 0 /\ val c2 <= 0 /\ val c3 <= 0 /\ val c0 <= h0 /\
  S <= val c0 + val c1 + val c2 + val c3 /\
  (- Om < val c2 -> RUf (val c2 + val c3) = val c2).

(* The five limbs (a0, ..., a4) that the first renormalization takes, after the heads' sum h:
   finite, the later ones at most 0, their total at least S. *)
Definition front (h : float) (S : R) (a0 a1 a2 a3 a4 : float) : Prop :=
  finite h /\ finite a0 /\ finite a1 /\ finite a2 /\ finite a3 /\ finite a4 /\
  val a1 <= 0 /\ val a2 <= 0 /\ val a3 <= 0 /\ val a4 <= 0 /\
  S <= val a0 + val a1 + val a2 + val a3 + val a4.

Lemma cand_trans :
  forall (h0 S : R) (c0 c1 c2 c3 q0 q1 q2 q3 : float),
  cand h0 S c0 c1 c2 c3 -> cand (val c0) (val c0 + val c1 + val c2 + val c3) q0 q1 q2 q3 ->
  cand h0 S q0 q1 q2 q3.
Proof.
intros h0 S c0 c1 c2 c3 q0 q1 q2 q3 [_ [_ [_ [_ [_ [_ [_ [M [L _]]]]]]]]]
  [F0 [F1 [F2 [F3 [N1 [N2 [N3 [M' [L' C']]]]]]]]].
repeat (split; [assumption|]). split; [lra|]. split; [lra|]. exact C'.
Qed.

Lemma cand_test :
  forall (h0 S : R) (c0 c1 c2 c3 t1 t3 : float) (b2 b4 b5 : bool),
  cand h0 S c0 c1 c2 c3 ->
  t1 = add_ru c0 c1 -> b2 = feq t1 c0 -> t3 = add_ru c1 c2 -> b4 = feq t3 c1 -> b5 = andb b2 b4 ->
  b5 = true -> - Om < val c0 ->
  RUf (val c0 + val c1) = val c0 /\ RUf (val c1 + val c2) = val c1 /\ - Om < val c2.
Proof.
intros h0 S c0 c1 c2 c3 t1 t3 b2 b4 b5 [F0 [F1 [F2 [_ [N1 [N2 _]]]]]] E1 E2 E3 E4 E5 B H.
exact (test2 c0 c1 c2 t1 t3 b2 b4 b5 E1 E2 E3 E4 E5 B F0 F1 F2 N1 N2 H).
Qed.

(** * The selects and the specials *)

(* The select on both lanes' tests (gt6) takes the first candidate only where this lane's test
   (gt5) does. *)
Lemma sel6 :
  forall (g r o g' : float) (b5 b6 : bool),
  (b6 = true -> b5 = true) -> g = (if b5 then r else o) -> g' = (if b6 then r else g) -> g' = g.
Proof.
intros g r o g' b5 b6 H E E'. destruct b6; [|exact E'].
specialize (H eq_refl). subst b5 g g'. reflexivity.
Qed.

(* A NaN at the top of the head line: every head of a candidate is NaN. *)
Lemma back_nan :
  forall (hs1 rn13 rn16 gp8 gp11 gp44 gp47 gp74 gp75 gs1 gs5 gs9 : float) (gt5 gp36 gp72 : bool),
  rn16 = add_ru hs1 rn13 -> gp11 = add_ru rn16 gp8 -> gp47 = add_ru gp11 gp44 ->
  gp75 = add_ru gp47 gp74 -> gs1 = (if gp72 then gp47 else gp75) ->
  gs5 = (if gp36 then gp11 else gs1) -> gs9 = (if gt5 then rn16 else gs5) ->
  nan hs1 -> nan gs9.
Proof.
intros hs1 rn13 rn16 gp8 gp11 gp44 gp47 gp74 gp75 gs1 gs5 gs9 gt5 gp36 gp72 E1 E2 E3 E4 E5 E6 E7 N.
assert (N1 : nan rn16) by (rewrite E1; apply add_ru_nan_l; exact N).
assert (N2 : nan gp11) by (rewrite E2; apply add_ru_nan_l; exact N1).
assert (N3 : nan gp47) by (rewrite E3; apply add_ru_nan_l; exact N2).
assert (N4 : nan gp75) by (rewrite E4; apply add_ru_nan_l; exact N3).
subst gs9 gs5 gs1. destruct gt5; [exact N1|]. destruct gp36; [exact N2|].
destruct gp72; [exact N3|exact N4].
Qed.

(* The specials of a lane: +infinity when the heads' sum is, the later limbs zeros when the head
   is not strictly within Omega. *)
Lemma specials4 :
  forall (hd1 g0 g1 g2 g3 zu0 cl1 zu1 zu2 zu3 : float) (sp1 cl2 cl3 : bool),
  sp1 = feq hd1 pinf -> zu0 = (if sp1 then pinf else g0) -> cl1 = fabs zu0 -> cl2 = flt cl1 cmax ->
  cl3 = negb cl2 -> zu1 = (if cl3 then pzero else g1) -> zu2 = (if cl3 then pzero else g2) ->
  zu3 = (if cl3 then pzero else g3) ->
  (hd1 = pinf -> zu0 = pinf /\ zero zu1 /\ zero zu2 /\ zero zu3) /\
  (nan hd1 -> nan g0 -> nan zu0 /\ zero zu1 /\ zero zu2 /\ zero zu3) /\
  (finite hd1 -> finite g0 -> zu0 = g0 /\
   [zu1; zu2; zu3] = map (fun a => if negb (Rlt_bool (Rabs (val g0)) Om) then pzero else a) [g1; g2; g3]).
Proof.
intros hd1 g0 g1 g2 g3 zu0 cl1 zu1 zu2 zu3 sp1 cl2 cl3 Esp Ez0 Ec1 Ec2 Ec3 Ez1 Ez2 Ez3.
assert (Zp : zero pzero) by (exists false; reflexivity).
split; [|split].
- intros E. subst hd1.
  assert (S : sp1 = true) by (rewrite Esp, (eq_xval prec emax); reflexivity).
  rewrite S in Ez0. cbv iota in Ez0. subst zu0.
  assert (K : cl2 = false).
  { rewrite Ec2, Ec1. destruct (flt (fabs pinf) cmax) eqn:K; [|reflexivity].
    apply (IeeeUpwardOps2.lt_abs_cmax prec emax nan_abs) in K. destruct K as [K _]. discriminate K. }
  rewrite K in Ec3. cbn in Ec3. subst cl3 zu1 zu2 zu3.
  split; [reflexivity|]. split; [exact Zp|]. split; exact Zp.
- intros N1 N0.
  assert (S : sp1 = false)
    by (rewrite Esp, (eq_xval prec emax), (proj2 (upward_xval_nan prec emax hd1) N1); reflexivity).
  rewrite S in Ez0. cbv iota in Ez0. subst zu0.
  assert (K : cl2 = false).
  { rewrite Ec2, Ec1. destruct (flt (fabs g0) cmax) eqn:K; [|reflexivity].
    apply (IeeeUpwardOps2.lt_abs_cmax prec emax nan_abs) in K. destruct K as [K _].
    elim (IeeeUpwardOps2.upward_nan_finite prec emax g0 N0 K). }
  rewrite K in Ec3. cbn in Ec3. subst cl3 zu1 zu2 zu3.
  split; [exact N0|]. split; [exact Zp|]. split; exact Zp.
- intros F1 F0.
  assert (S : sp1 = false)
    by (rewrite Esp, (eq_xval prec emax), (upward_xval_finite prec emax hd1 F1); reflexivity).
  rewrite S in Ez0. cbv iota in Ez0. subst zu0. split; [reflexivity|].
  assert (K : cl2 = Rlt_bool (Rabs (val g0)) Om).
  { rewrite Ec2, Ec1. destruct (flt (fabs g0) cmax) eqn:K.
    - apply (IeeeUpwardOps2.lt_abs_cmax prec emax nan_abs) in K. destruct K as [_ K].
      rewrite (Rlt_bool_true _ _ K). reflexivity.
    - destruct (Rlt_bool_spec (Rabs (val g0)) Om) as [Q|Q]; [|reflexivity].
      rewrite (proj2 (IeeeUpwardOps2.lt_abs_cmax prec emax nan_abs g0) (conj F0 Q)) in K.
      discriminate K. }
  rewrite K in Ec3. subst cl3 zu1 zu2 zu3. reflexivity.
Qed.

(* (+infinity, 0, 0, 0) is a bound above every value that is not NaN. *)
Lemma pinf4 :
  forall (V : xreal) (zu0 zu1 zu2 zu3 : float), V <> XNaN ->
  zu0 = pinf /\ zero zu1 /\ zero zu2 /\ zero zu3 ->
  upward_bound_k [zu0; zu1; zu2; zu3] /\ xle V (xval_k [zu0; zu1; zu2; zu3]) = true.
Proof.
intros V zu0 zu1 zu2 zu3 N [E [Z1 [Z2 Z3]]]. subst zu0. split.
- right. split; [reflexivity|]. repeat (constructor; [assumption|]). constructor.
- change (xval_k [pinf; zu1; zu2; zu3]) with (XInf false).
  destruct V as [|[|]|r]; try reflexivity. elim N. reflexivity.
Qed.

(* The kept candidate after the specials, on a finite heads' sum. *)
Lemma finish4 :
  forall (X : R) (hd1 g0 g1 g2 g3 zu0 zu1 zu2 zu3 : float) (h0 S : R),
  (finite hd1 -> finite g0 -> zu0 = g0 /\
   [zu1; zu2; zu3] = map (fun a => if negb (Rlt_bool (Rabs (val g0)) Om) then pzero else a) [g1; g2; g3]) ->
  finite hd1 -> X <= S -> cand h0 S g0 g1 g2 g3 ->
  (- Om < val g0 -> RUf (val g0 + val g1) = val g0 /\ RUf (val g1 + val g2) = val g1 /\ - Om < val g2) ->
  upward_bound_k [zu0; zu1; zu2; zu3] /\ xle (XFin X) (xval_k [zu0; zu1; zu2; zu3]) = true.
Proof.
intros X hd1 g0 g1 g2 g3 zu0 zu1 zu2 zu3 h0 S SP F1 XS
  [F0 [Fg1 [Fg2 [Fg3 [N1 [N2 [N3 [_ [L C]]]]]]]]] P.
destruct (SP F1 F0) as [Z0 Zl].
change [zu0; zu1; zu2; zu3] with (zu0 :: [zu1; zu2; zu3]). rewrite Z0, Zl.
apply specials_k.
- exact F0.
- repeat (constructor; [assumption|]). constructor.
- repeat (constructor; [assumption|]). constructor.
- unfold val_k. cbn [fold_right]. lra.
- intros H. destruct (P H) as [P1 [P2 P3]].
  split; [exact P1|]. split; [exact P2|]. split; [exact (C P3)|exact I].
- reflexivity.
Qed.

(** * Operands *)

Lemma bound_k_not_nan : forall (h : float) t, upward_bound_k (h :: t) -> ~ nan h.
Proof. exact (IeeeUpwardKFacts.upward_bound_k_not_nan prec emax). Qed.

Lemma bound_k_not_ninf : forall (h : float) t, upward_bound_k (h :: t) -> h <> infinity prec emax true.
Proof.
intros h t B E. subst h.
destruct (upward_bound_k_cases _ t B) as [[U _]|[E _]].
- destruct (IeeeUpwardKFacts.upper_exp_finite prec emax _ t U) as [F _]. discriminate F.
- discriminate E.
Qed.

Lemma fin_not_nan : forall a : float, finite a -> ~ nan a.
Proof. intros a F N. exact (IeeeUpwardOps2.upward_nan_finite prec emax a N F). Qed.

Lemma fin_not_ninf : forall a : float, finite a -> a <> infinity prec emax true.
Proof. intros a F E. subst a. discriminate F. Qed.

Lemma fin_xval : forall a : float, finite a -> xv a = XFin (val a).
Proof. exact (upward_xval_finite prec emax). Qed.

Lemma bound_k_xval :
  forall (h : float) t, upward_bound_k (h :: t) ->
  xval_k (h :: t) = XInf false \/ exists r, xval_k (h :: t) = XFin r.
Proof.
intros h t B. destruct (upward_bound_k_cases h t B) as [[_ [E _]]|[_ [_ [E _]]]].
- right. exists (val_k (h :: t)). exact E.
- left. exact E.
Qed.

Lemma bounds_xadd_not_nan :
  forall (x0 : float) xs (y0 : float) ys, upward_bound_k (x0 :: xs) -> upward_bound_k (y0 :: ys) ->
  xadd (xval_k (x0 :: xs)) (xval_k (y0 :: ys)) <> XNaN.
Proof.
intros x0 xs y0 ys Bx By.
destruct (bound_k_xval x0 xs Bx) as [Ex|[rx Ex]]; destruct (bound_k_xval y0 ys By) as [Ey|[ry Ey]];
  rewrite Ex, Ey; discriminate.
Qed.

Lemma bound_num_xadd_not_nan :
  forall (x0 : float) xs (t : float), upward_bound_k (x0 :: xs) -> finite t ->
  xadd (xval_k (x0 :: xs)) (xv t) <> XNaN.
Proof.
intros x0 xs t Bx F. rewrite (fin_xval t F).
destruct (bound_k_xval x0 xs Bx) as [Ex|[rx Ex]]; rewrite Ex; discriminate.
Qed.

(* The sum rounded up of +infinity and an operand that is neither NaN nor -infinity. *)
Lemma add_ru_pinf_l :
  forall a b : float, a = pinf -> ~ nan b -> b <> infinity prec emax true -> add_ru a b = pinf.
Proof.
intros a b -> Nb Mb. apply (upward_xval_inf prec emax).
rewrite (add_ru_xval prec emax nan_plus).
destruct (upward_xval_cases prec emax b) as [[N _]|[[sb [Eb V]]|[_ V]]].
- elim (Nb N).
- rewrite V. destruct sb; [elim (Mb Eb)|reflexivity].
- rewrite V. reflexivity.
Qed.

Lemma add_ru_pinf_r :
  forall a b : float, b = pinf -> ~ nan a -> a <> infinity prec emax true -> add_ru a b = pinf.
Proof.
intros a b -> Na Ma. apply (upward_xval_inf prec emax).
rewrite (add_ru_xval prec emax nan_plus).
destruct (upward_xval_cases prec emax a) as [[N _]|[[sa [Ea V]]|[_ V]]].
- elim (Na N).
- rewrite V. destruct sa; [elim (Ma Ea)|reflexivity].
- rewrite V. reflexivity.
Qed.

(* Overflow upward: a sum of finite operands above Omega. *)
Lemma add_ru_over :
  forall a b : float, finite a -> finite b -> Om < val a + val b -> add_ru a b = pinf.
Proof.
intros a b Fa Fb K. apply (upward_xval_inf prec emax).
rewrite (add_ru_finite prec emax nan_plus a b Fa Fb), (xru_real prec emax).
change (IeeeBridge.Omega prec emax) with Om. rewrite Rlt_bool_true; [reflexivity|exact K].
Qed.

(** * The blocks of the listings *)

(* The levels of upward_add_4: the errors of the heads and the later limbs gathered. *)
Lemma levels_add :
  forall
         (hd6 hd14 hd16 lm3 lm5 lm8 lm10 lm13 lm15 lv1 lv2 lv3 : float)
         (lv4 lv5 lv6 lv7 lv8 lv9 lv10 lv11 lv12 lv13 lv14 lv15 : float)
         (lv16 lv17 lv18 lv19 lv20 lv21 lv22 lv23 lv24 lv25 lv26 lv27 : float)
         (lv28 lv29 lv30 lv31 lv32 lv33 lv34 lv35 lv36 lv37 lv38 lv39 : float)
         (lv40 lv41 lv42 lv43 lv44 lv45 lv46 lv47 lv48 lv49 lv50 : float),
  lv1 = min_nl hd6 lm3 ->
  lv2 = max_nl hd6 lm3 ->
  lv3 = add_ru lv1 lv2 ->
  lv4 = sub_ru lv1 lv3 ->
  lv5 = add_ru lv4 lv2 ->
  lv6 = min_nl hd14 lm8 ->
  lv7 = max_nl hd14 lm8 ->
  lv8 = add_ru lv6 lv7 ->
  lv9 = sub_ru lv6 lv8 ->
  lv10 = add_ru lv9 lv7 ->
  lv11 = min_nl lv8 lm5 ->
  lv12 = max_nl lv8 lm5 ->
  lv13 = add_ru lv11 lv12 ->
  lv14 = sub_ru lv11 lv13 ->
  lv15 = add_ru lv14 lv12 ->
  lv16 = min_nl lv13 lv5 ->
  lv17 = max_nl lv13 lv5 ->
  lv18 = add_ru lv16 lv17 ->
  lv19 = sub_ru lv16 lv18 ->
  lv20 = add_ru lv19 lv17 ->
  lv21 = min_nl hd16 lm13 ->
  lv22 = max_nl hd16 lm13 ->
  lv23 = add_ru lv21 lv22 ->
  lv24 = sub_ru lv21 lv23 ->
  lv25 = add_ru lv24 lv22 ->
  lv26 = min_nl lv23 lm10 ->
  lv27 = max_nl lv23 lm10 ->
  lv28 = add_ru lv26 lv27 ->
  lv29 = sub_ru lv26 lv28 ->
  lv30 = add_ru lv29 lv27 ->
  lv31 = min_nl lv28 lv10 ->
  lv32 = max_nl lv28 lv10 ->
  lv33 = add_ru lv31 lv32 ->
  lv34 = sub_ru lv31 lv33 ->
  lv35 = add_ru lv34 lv32 ->
  lv36 = min_nl lv33 lv15 ->
  lv37 = max_nl lv33 lv15 ->
  lv38 = add_ru lv36 lv37 ->
  lv39 = sub_ru lv36 lv38 ->
  lv40 = add_ru lv39 lv37 ->
  lv41 = min_nl lv38 lv20 ->
  lv42 = max_nl lv38 lv20 ->
  lv43 = add_ru lv41 lv42 ->
  lv44 = sub_ru lv41 lv43 ->
  lv45 = add_ru lv44 lv42 ->
  lv46 = add_ru lm15 lv25 ->
  lv47 = add_ru lv46 lv30 ->
  lv48 = add_ru lv47 lv35 ->
  lv49 = add_ru lv48 lv40 ->
  lv50 = add_ru lv49 lv45 ->
  finite hd6 ->
  finite hd14 ->
  finite hd16 ->
  finite lm3 ->
  finite lm5 ->
  finite lm8 ->
  finite lm10 ->
  finite lm13 ->
  finite lm15 ->
  val hd6 <= 0 ->
  val hd14 <= 0 ->
  val hd16 <= 0 ->
  val lm3 <= 0 ->
  val lm5 <= 0 ->
  val lm8 <= 0 ->
  val lm10 <= 0 ->
  val lm13 <= 0 ->
  val lm15 <= 0 ->
  finite lv3 /\ finite lv18 /\ finite lv43 /\ finite lv50 /\
  val lv3 <= 0 /\ val lv18 <= 0 /\ val lv43 <= 0 /\ val lv50 <= 0 /\
  val hd6 + val hd14 + val hd16 + val lm3 + val lm5 + val lm8 + val lm10 + val lm13 + val lm15
    <= val lv3 + val lv18 + val lv43 + val lv50.
Proof.
intros hd6 hd14 hd16 lm3 lm5 lm8 lm10 lm13 lm15 lv1 lv2 lv3 lv4 lv5 lv6 lv7 lv8 lv9 lv10 lv11 lv12
lv13 lv14 lv15 lv16 lv17 lv18 lv19 lv20 lv21 lv22 lv23 lv24 lv25 lv26 lv27 lv28 lv29 lv30 lv31 lv32
lv33 lv34 lv35 lv36 lv37 lv38 lv39 lv40 lv41 lv42 lv43 lv44 lv45 lv46 lv47 lv48 lv49 lv50 Elv1 Elv2
Elv3 Elv4 Elv5 Elv6 Elv7 Elv8 Elv9 Elv10 Elv11 Elv12 Elv13 Elv14 Elv15 Elv16 Elv17 Elv18 Elv19 Elv20
Elv21 Elv22 Elv23 Elv24 Elv25 Elv26 Elv27 Elv28 Elv29 Elv30 Elv31 Elv32 Elv33 Elv34 Elv35 Elv36
Elv37 Elv38 Elv39 Elv40 Elv41 Elv42 Elv43 Elv44 Elv45 Elv46 Elv47 Elv48 Elv49 Elv50 F_hd6 F_hd14
F_hd16 F_lm3 F_lm5 F_lm8 F_lm10 F_lm13 F_lm15 N_hd6 N_hd14 N_hd16 N_lm3 N_lm5 N_lm8 N_lm10 N_lm13
N_lm15.
destruct (fts_w hd6 lm3 lv1 lv2 lv3 lv4 lv5 Elv1 Elv2 Elv3 Elv4 Elv5 F_hd6 F_lm3 N_hd6 N_lm3) as [F_lv3 [F_lv5 [N_lv3 [N_lv5 [L_lv3 C_lv3]]]]].
destruct (fts_w hd14 lm8 lv6 lv7 lv8 lv9 lv10 Elv6 Elv7 Elv8 Elv9 Elv10 F_hd14 F_lm8 N_hd14 N_lm8) as [F_lv8 [F_lv10 [N_lv8 [N_lv10 [L_lv8 C_lv8]]]]].
destruct (fts_w lv8 lm5 lv11 lv12 lv13 lv14 lv15 Elv11 Elv12 Elv13 Elv14 Elv15 F_lv8 F_lm5 N_lv8 N_lm5) as [F_lv13 [F_lv15 [N_lv13 [N_lv15 [L_lv13 C_lv13]]]]].
destruct (fts_w lv13 lv5 lv16 lv17 lv18 lv19 lv20 Elv16 Elv17 Elv18 Elv19 Elv20 F_lv13 F_lv5 N_lv13 N_lv5) as [F_lv18 [F_lv20 [N_lv18 [N_lv20 [L_lv18 C_lv18]]]]].
destruct (fts_w hd16 lm13 lv21 lv22 lv23 lv24 lv25 Elv21 Elv22 Elv23 Elv24 Elv25 F_hd16 F_lm13 N_hd16 N_lm13) as [F_lv23 [F_lv25 [N_lv23 [N_lv25 [L_lv23 C_lv23]]]]].
destruct (fts_w lv23 lm10 lv26 lv27 lv28 lv29 lv30 Elv26 Elv27 Elv28 Elv29 Elv30 F_lv23 F_lm10 N_lv23 N_lm10) as [F_lv28 [F_lv30 [N_lv28 [N_lv30 [L_lv28 C_lv28]]]]].
destruct (fts_w lv28 lv10 lv31 lv32 lv33 lv34 lv35 Elv31 Elv32 Elv33 Elv34 Elv35 F_lv28 F_lv10 N_lv28 N_lv10) as [F_lv33 [F_lv35 [N_lv33 [N_lv35 [L_lv33 C_lv33]]]]].
destruct (fts_w lv33 lv15 lv36 lv37 lv38 lv39 lv40 Elv36 Elv37 Elv38 Elv39 Elv40 F_lv33 F_lv15 N_lv33 N_lv15) as [F_lv38 [F_lv40 [N_lv38 [N_lv40 [L_lv38 C_lv38]]]]].
destruct (fts_w lv38 lv20 lv41 lv42 lv43 lv44 lv45 Elv41 Elv42 Elv43 Elv44 Elv45 F_lv38 F_lv20 N_lv38 N_lv20) as [F_lv43 [F_lv45 [N_lv43 [N_lv45 [L_lv43 C_lv43]]]]].
destruct (addn_block lv46 lm15 lv25 Elv46 F_lm15 F_lv25 N_lm15 N_lv25) as [F_lv46 [N_lv46 [L_lv46 _]]].
destruct (addn_block lv47 lv46 lv30 Elv47 F_lv46 F_lv30 N_lv46 N_lv30) as [F_lv47 [N_lv47 [L_lv47 _]]].
destruct (addn_block lv48 lv47 lv35 Elv48 F_lv47 F_lv35 N_lv47 N_lv35) as [F_lv48 [N_lv48 [L_lv48 _]]].
destruct (addn_block lv49 lv48 lv40 Elv49 F_lv48 F_lv40 N_lv48 N_lv40) as [F_lv49 [N_lv49 [L_lv49 _]]].
destruct (addn_block lv50 lv49 lv45 Elv50 F_lv49 F_lv45 N_lv49 N_lv45) as [F_lv50 [N_lv50 [L_lv50 _]]].
repeat (split; [assumption|]). lra.
Qed.

(* The levels of upward_add_num_4: the errors of the heads and the later limbs of x. *)
Lemma levels_num :
  forall
         (hd6 hd14 hd16 x1 x2 x3 lv1 lv2 lv3 lv4 lv5 lv6 : float)
         (lv7 lv8 lv9 lv10 lv11 lv12 lv13 lv14 lv15 lv16 lv17 lv18 : float)
         (lv19 lv20 lv21 lv22 lv23 lv24 lv25 lv26 lv27 lv28 lv29 lv30 : float)
         (lv31 lv32 : float),
  lv1 = min_nl hd6 x1 ->
  lv2 = max_nl hd6 x1 ->
  lv3 = add_ru lv1 lv2 ->
  lv4 = sub_ru lv1 lv3 ->
  lv5 = add_ru lv4 lv2 ->
  lv6 = min_nl hd14 x2 ->
  lv7 = max_nl hd14 x2 ->
  lv8 = add_ru lv6 lv7 ->
  lv9 = sub_ru lv6 lv8 ->
  lv10 = add_ru lv9 lv7 ->
  lv11 = min_nl lv8 lv5 ->
  lv12 = max_nl lv8 lv5 ->
  lv13 = add_ru lv11 lv12 ->
  lv14 = sub_ru lv11 lv13 ->
  lv15 = add_ru lv14 lv12 ->
  lv16 = min_nl hd16 x3 ->
  lv17 = max_nl hd16 x3 ->
  lv18 = add_ru lv16 lv17 ->
  lv19 = sub_ru lv16 lv18 ->
  lv20 = add_ru lv19 lv17 ->
  lv21 = min_nl lv18 lv10 ->
  lv22 = max_nl lv18 lv10 ->
  lv23 = add_ru lv21 lv22 ->
  lv24 = sub_ru lv21 lv23 ->
  lv25 = add_ru lv24 lv22 ->
  lv26 = min_nl lv23 lv15 ->
  lv27 = max_nl lv23 lv15 ->
  lv28 = add_ru lv26 lv27 ->
  lv29 = sub_ru lv26 lv28 ->
  lv30 = add_ru lv29 lv27 ->
  lv31 = add_ru lv20 lv25 ->
  lv32 = add_ru lv31 lv30 ->
  finite hd6 ->
  finite hd14 ->
  finite hd16 ->
  finite x1 ->
  finite x2 ->
  finite x3 ->
  val hd6 <= 0 ->
  val hd14 <= 0 ->
  val hd16 <= 0 ->
  val x1 <= 0 ->
  val x2 <= 0 ->
  val x3 <= 0 ->
  finite lv3 /\ finite lv13 /\ finite lv28 /\ finite lv32 /\
  val lv3 <= 0 /\ val lv13 <= 0 /\ val lv28 <= 0 /\ val lv32 <= 0 /\
  val hd6 + val hd14 + val hd16 + val x1 + val x2 + val x3
    <= val lv3 + val lv13 + val lv28 + val lv32.
Proof.
intros hd6 hd14 hd16 x1 x2 x3 lv1 lv2 lv3 lv4 lv5 lv6 lv7 lv8 lv9 lv10 lv11 lv12 lv13 lv14 lv15 lv16
lv17 lv18 lv19 lv20 lv21 lv22 lv23 lv24 lv25 lv26 lv27 lv28 lv29 lv30 lv31 lv32 Elv1 Elv2 Elv3 Elv4
Elv5 Elv6 Elv7 Elv8 Elv9 Elv10 Elv11 Elv12 Elv13 Elv14 Elv15 Elv16 Elv17 Elv18 Elv19 Elv20 Elv21
Elv22 Elv23 Elv24 Elv25 Elv26 Elv27 Elv28 Elv29 Elv30 Elv31 Elv32 F_hd6 F_hd14 F_hd16 F_x1 F_x2 F_x3
N_hd6 N_hd14 N_hd16 N_x1 N_x2 N_x3.
destruct (fts_w hd6 x1 lv1 lv2 lv3 lv4 lv5 Elv1 Elv2 Elv3 Elv4 Elv5 F_hd6 F_x1 N_hd6 N_x1) as [F_lv3 [F_lv5 [N_lv3 [N_lv5 [L_lv3 C_lv3]]]]].
destruct (fts_w hd14 x2 lv6 lv7 lv8 lv9 lv10 Elv6 Elv7 Elv8 Elv9 Elv10 F_hd14 F_x2 N_hd14 N_x2) as [F_lv8 [F_lv10 [N_lv8 [N_lv10 [L_lv8 C_lv8]]]]].
destruct (fts_w lv8 lv5 lv11 lv12 lv13 lv14 lv15 Elv11 Elv12 Elv13 Elv14 Elv15 F_lv8 F_lv5 N_lv8 N_lv5) as [F_lv13 [F_lv15 [N_lv13 [N_lv15 [L_lv13 C_lv13]]]]].
destruct (fts_w hd16 x3 lv16 lv17 lv18 lv19 lv20 Elv16 Elv17 Elv18 Elv19 Elv20 F_hd16 F_x3 N_hd16 N_x3) as [F_lv18 [F_lv20 [N_lv18 [N_lv20 [L_lv18 C_lv18]]]]].
destruct (fts_w lv18 lv10 lv21 lv22 lv23 lv24 lv25 Elv21 Elv22 Elv23 Elv24 Elv25 F_lv18 F_lv10 N_lv18 N_lv10) as [F_lv23 [F_lv25 [N_lv23 [N_lv25 [L_lv23 C_lv23]]]]].
destruct (fts_w lv23 lv15 lv26 lv27 lv28 lv29 lv30 Elv26 Elv27 Elv28 Elv29 Elv30 F_lv23 F_lv15 N_lv23 N_lv15) as [F_lv28 [F_lv30 [N_lv28 [N_lv30 [L_lv28 C_lv28]]]]].
destruct (addn_block lv31 lv20 lv25 Elv31 F_lv20 F_lv25 N_lv20 N_lv25) as [F_lv31 [N_lv31 [L_lv31 _]]].
destruct (addn_block lv32 lv31 lv30 Elv32 F_lv31 F_lv30 N_lv31 N_lv30) as [F_lv32 [N_lv32 [L_lv32 _]]].
repeat (split; [assumption|]). lra.
Qed.

(* The renormalization of the five limbs into four: the first candidate. *)
Lemma renorm5 :
  forall
         (hs1 hs6 lv18 lv43 lv50 rn1 rn2 rn3 rn4 rn5 rn6 rn7 : float)
         (rn8 rn9 rn10 rn11 rn12 rn13 rn14 rn15 rn16 rn17 rn18 rn19 : float)
         (rn20 rn21 rn22 rn23 rn24 rn25 rn26 rn27 rn28 rn29 rn30 rn31 : float)
         (rn32 rn33 rn34 rn35 rn36 rn37 rn38 rn39 rn40 rn41 rn42 : float),
  rn1 = min_nl lv43 lv50 ->
  rn2 = max_nl lv43 lv50 ->
  rn3 = add_ru rn1 rn2 ->
  rn4 = sub_ru rn1 rn3 ->
  rn5 = add_ru rn4 rn2 ->
  rn6 = min_nl lv18 rn3 ->
  rn7 = max_nl lv18 rn3 ->
  rn8 = add_ru rn6 rn7 ->
  rn9 = sub_ru rn6 rn8 ->
  rn10 = add_ru rn9 rn7 ->
  rn11 = min_nl hs6 rn8 ->
  rn12 = max_nl hs6 rn8 ->
  rn13 = add_ru rn11 rn12 ->
  rn14 = sub_ru rn11 rn13 ->
  rn15 = add_ru rn14 rn12 ->
  rn16 = add_ru hs1 rn13 ->
  rn17 = sub_ru hs1 rn16 ->
  rn18 = add_ru rn17 rn13 ->
  rn19 = sub_ru rn13 rn16 ->
  rn20 = add_ru rn19 hs1 ->
  rn21 = min_nl rn18 rn20 ->
  rn22 = min_nl rn10 rn5 ->
  rn23 = max_nl rn10 rn5 ->
  rn24 = add_ru rn22 rn23 ->
  rn25 = sub_ru rn22 rn24 ->
  rn26 = add_ru rn25 rn23 ->
  rn27 = min_nl rn15 rn24 ->
  rn28 = max_nl rn15 rn24 ->
  rn29 = add_ru rn27 rn28 ->
  rn30 = sub_ru rn27 rn29 ->
  rn31 = add_ru rn30 rn28 ->
  rn32 = min_nl rn21 rn29 ->
  rn33 = max_nl rn21 rn29 ->
  rn34 = add_ru rn32 rn33 ->
  rn35 = sub_ru rn32 rn34 ->
  rn36 = add_ru rn35 rn33 ->
  rn37 = add_ru rn26 rn31 ->
  rn38 = min_nl rn36 rn37 ->
  rn39 = max_nl rn36 rn37 ->
  rn40 = add_ru rn38 rn39 ->
  rn41 = sub_ru rn38 rn40 ->
  rn42 = add_ru rn41 rn39 ->
  finite hs1 ->
  finite hs6 ->
  finite lv18 ->
  finite lv43 ->
  finite lv50 ->
  val hs6 <= 0 ->
  val lv18 <= 0 ->
  val lv43 <= 0 ->
  val lv50 <= 0 ->
  cand (val hs1) (val hs1 + val hs6 + val lv18 + val lv43 + val lv50) rn16 rn34 rn40 rn42.
Proof.
intros hs1 hs6 lv18 lv43 lv50 rn1 rn2 rn3 rn4 rn5 rn6 rn7 rn8 rn9 rn10 rn11 rn12 rn13 rn14 rn15 rn16
rn17 rn18 rn19 rn20 rn21 rn22 rn23 rn24 rn25 rn26 rn27 rn28 rn29 rn30 rn31 rn32 rn33 rn34 rn35 rn36
rn37 rn38 rn39 rn40 rn41 rn42 Ern1 Ern2 Ern3 Ern4 Ern5 Ern6 Ern7 Ern8 Ern9 Ern10 Ern11 Ern12 Ern13
Ern14 Ern15 Ern16 Ern17 Ern18 Ern19 Ern20 Ern21 Ern22 Ern23 Ern24 Ern25 Ern26 Ern27 Ern28 Ern29
Ern30 Ern31 Ern32 Ern33 Ern34 Ern35 Ern36 Ern37 Ern38 Ern39 Ern40 Ern41 Ern42 F_hs1 F_hs6 F_lv18
F_lv43 F_lv50 N_hs6 N_lv18 N_lv43 N_lv50.
destruct (fts_w lv43 lv50 rn1 rn2 rn3 rn4 rn5 Ern1 Ern2 Ern3 Ern4 Ern5 F_lv43 F_lv50 N_lv43 N_lv50) as [F_rn3 [F_rn5 [N_rn3 [N_rn5 [L_rn3 C_rn3]]]]].
destruct (fts_w lv18 rn3 rn6 rn7 rn8 rn9 rn10 Ern6 Ern7 Ern8 Ern9 Ern10 F_lv18 F_rn3 N_lv18 N_rn3) as [F_rn8 [F_rn10 [N_rn8 [N_rn10 [L_rn8 C_rn8]]]]].
destruct (fts_w hs6 rn8 rn11 rn12 rn13 rn14 rn15 Ern11 Ern12 Ern13 Ern14 Ern15 F_hs6 F_rn8 N_hs6 N_rn8) as [F_rn13 [F_rn15 [N_rn13 [N_rn15 [L_rn13 C_rn13]]]]].
destruct (ts_w hs1 rn13 rn16 rn17 rn18 rn19 rn20 rn21 Ern16 Ern17 Ern18 Ern19 Ern20 Ern21 F_hs1 F_rn13 (sum_le_Om hs1 rn13 N_rn13)) as [F_rn16 [F_rn21 [N_rn21 [L_rn16 [K_rn16 [M_rn16 C_rn16]]]]]].
specialize (M_rn16 N_rn13).
destruct (fts_w rn10 rn5 rn22 rn23 rn24 rn25 rn26 Ern22 Ern23 Ern24 Ern25 Ern26 F_rn10 F_rn5 N_rn10 N_rn5) as [F_rn24 [F_rn26 [N_rn24 [N_rn26 [L_rn24 C_rn24]]]]].
destruct (fts_w rn15 rn24 rn27 rn28 rn29 rn30 rn31 Ern27 Ern28 Ern29 Ern30 Ern31 F_rn15 F_rn24 N_rn15 N_rn24) as [F_rn29 [F_rn31 [N_rn29 [N_rn31 [L_rn29 C_rn29]]]]].
destruct (fts_w rn21 rn29 rn32 rn33 rn34 rn35 rn36 Ern32 Ern33 Ern34 Ern35 Ern36 F_rn21 F_rn29 N_rn21 N_rn29) as [F_rn34 [F_rn36 [N_rn34 [N_rn36 [L_rn34 C_rn34]]]]].
destruct (addn_block rn37 rn26 rn31 Ern37 F_rn26 F_rn31 N_rn26 N_rn31) as [F_rn37 [N_rn37 [L_rn37 _]]].
destruct (fts_w rn36 rn37 rn38 rn39 rn40 rn41 rn42 Ern38 Ern39 Ern40 Ern41 Ern42 F_rn36 F_rn37 N_rn36 N_rn37) as [F_rn40 [F_rn42 [N_rn40 [N_rn42 [L_rn40 C_rn40]]]]].
unfold cand. repeat (split; [assumption|]). split; [lra|]. exact C_rn40.
Qed.

(* One pass of the guard: the renormalization of four limbs. *)
Lemma pass4 :
  forall
         (h0 S : R)
         (rn16 rn34 rn40 rn42 gp1 gp2 gp3 gp4 gp5 gp6 gp7 gp8 : float)
         (gp9 gp10 gp11 gp12 gp13 gp14 gp15 gp16 gp17 gp18 gp19 gp20 : float)
         (gp21 gp22 gp23 gp24 gp25 gp26 gp27 gp28 gp29 gp30 gp31 : float),
  gp1 = min_nl rn40 rn42 ->
  gp2 = max_nl rn40 rn42 ->
  gp3 = add_ru gp1 gp2 ->
  gp4 = sub_ru gp1 gp3 ->
  gp5 = add_ru gp4 gp2 ->
  gp6 = min_nl rn34 gp3 ->
  gp7 = max_nl rn34 gp3 ->
  gp8 = add_ru gp6 gp7 ->
  gp9 = sub_ru gp6 gp8 ->
  gp10 = add_ru gp9 gp7 ->
  gp11 = add_ru rn16 gp8 ->
  gp12 = sub_ru rn16 gp11 ->
  gp13 = add_ru gp12 gp8 ->
  gp14 = sub_ru gp8 gp11 ->
  gp15 = add_ru gp14 rn16 ->
  gp16 = min_nl gp13 gp15 ->
  gp17 = min_nl gp10 gp5 ->
  gp18 = max_nl gp10 gp5 ->
  gp19 = add_ru gp17 gp18 ->
  gp20 = sub_ru gp17 gp19 ->
  gp21 = add_ru gp20 gp18 ->
  gp22 = min_nl gp16 gp19 ->
  gp23 = max_nl gp16 gp19 ->
  gp24 = add_ru gp22 gp23 ->
  gp25 = sub_ru gp22 gp24 ->
  gp26 = add_ru gp25 gp23 ->
  gp27 = min_nl gp26 gp21 ->
  gp28 = max_nl gp26 gp21 ->
  gp29 = add_ru gp27 gp28 ->
  gp30 = sub_ru gp27 gp29 ->
  gp31 = add_ru gp30 gp28 ->
  cand h0 S rn16 rn34 rn40 rn42 ->
  cand (val rn16) (val rn16 + val rn34 + val rn40 + val rn42) gp11 gp24 gp29 gp31.
Proof.
intros h0 S rn16 rn34 rn40 rn42 gp1 gp2 gp3 gp4 gp5 gp6 gp7 gp8 gp9 gp10 gp11 gp12 gp13 gp14 gp15
gp16 gp17 gp18 gp19 gp20 gp21 gp22 gp23 gp24 gp25 gp26 gp27 gp28 gp29 gp30 gp31 Egp1 Egp2 Egp3 Egp4
Egp5 Egp6 Egp7 Egp8 Egp9 Egp10 Egp11 Egp12 Egp13 Egp14 Egp15 Egp16 Egp17 Egp18 Egp19 Egp20 Egp21
Egp22 Egp23 Egp24 Egp25 Egp26 Egp27 Egp28 Egp29 Egp30 Egp31 H_c.
destruct H_c as [F_rn16 [F_rn34 [F_rn40 [F_rn42 [N_rn34 [N_rn40 [N_rn42 [M_c [S_c C_c]]]]]]]]].
destruct (fts_w rn40 rn42 gp1 gp2 gp3 gp4 gp5 Egp1 Egp2 Egp3 Egp4 Egp5 F_rn40 F_rn42 N_rn40 N_rn42) as [F_gp3 [F_gp5 [N_gp3 [N_gp5 [L_gp3 C_gp3]]]]].
destruct (fts_w rn34 gp3 gp6 gp7 gp8 gp9 gp10 Egp6 Egp7 Egp8 Egp9 Egp10 F_rn34 F_gp3 N_rn34 N_gp3) as [F_gp8 [F_gp10 [N_gp8 [N_gp10 [L_gp8 C_gp8]]]]].
destruct (ts_w rn16 gp8 gp11 gp12 gp13 gp14 gp15 gp16 Egp11 Egp12 Egp13 Egp14 Egp15 Egp16 F_rn16 F_gp8 (sum_le_Om rn16 gp8 N_gp8)) as [F_gp11 [F_gp16 [N_gp16 [L_gp11 [K_gp11 [M_gp11 C_gp11]]]]]].
specialize (M_gp11 N_gp8).
destruct (fts_w gp10 gp5 gp17 gp18 gp19 gp20 gp21 Egp17 Egp18 Egp19 Egp20 Egp21 F_gp10 F_gp5 N_gp10 N_gp5) as [F_gp19 [F_gp21 [N_gp19 [N_gp21 [L_gp19 C_gp19]]]]].
destruct (fts_w gp16 gp19 gp22 gp23 gp24 gp25 gp26 Egp22 Egp23 Egp24 Egp25 Egp26 F_gp16 F_gp19 N_gp16 N_gp19) as [F_gp24 [F_gp26 [N_gp24 [N_gp26 [L_gp24 C_gp24]]]]].
destruct (fts_w gp26 gp21 gp27 gp28 gp29 gp30 gp31 Egp27 Egp28 Egp29 Egp30 Egp31 F_gp26 F_gp21 N_gp26 N_gp21) as [F_gp29 [F_gp31 [N_gp29 [N_gp31 [L_gp29 C_gp29]]]]].
unfold cand. repeat (split; [assumption|]). split; [lra|]. exact C_gp29.
Qed.

(* The fallback: the two-limb normalization, two zeros after it. *)
Lemma fallback4 :
  forall
         (h0 S : R)
         (gp47 gp60 gp65 gp67 gp73 gp74 gp75 gp76 gp77 gp78 gp79 gp80 : float),
  gp73 = add_ru gp67 gp65 ->
  gp74 = add_ru gp73 gp60 ->
  gp75 = add_ru gp47 gp74 ->
  gp76 = sub_ru gp47 gp75 ->
  gp77 = add_ru gp76 gp74 ->
  gp78 = sub_ru gp74 gp75 ->
  gp79 = add_ru gp78 gp47 ->
  gp80 = min_nl gp77 gp79 ->
  cand h0 S gp47 gp60 gp65 gp67 ->
  cand (val gp47) (val gp47 + val gp60 + val gp65 + val gp67) gp75 gp80 pzero pzero /\
  (- Om < val gp75 -> RUf (val gp75 + val gp80) = val gp75 /\ RUf (val gp80 + val pzero) = val gp80).
Proof.
intros h0 S gp47 gp60 gp65 gp67 gp73 gp74 gp75 gp76 gp77 gp78 gp79 gp80 Egp73 Egp74 Egp75 Egp76
Egp77 Egp78 Egp79 Egp80 H_c.
destruct H_c as [F_gp47 [F_gp60 [F_gp65 [F_gp67 [N_gp60 [N_gp65 [N_gp67 [M_c [S_c C_c]]]]]]]]].
destruct (addn_block gp73 gp67 gp65 Egp73 F_gp67 F_gp65 N_gp67 N_gp65) as [F_gp73 [N_gp73 [L_gp73 _]]].
destruct (addn_block gp74 gp73 gp60 Egp74 F_gp73 F_gp60 N_gp73 N_gp60) as [F_gp74 [N_gp74 [L_gp74 _]]].
destruct (ts_w gp47 gp74 gp75 gp76 gp77 gp78 gp79 gp80 Egp75 Egp76 Egp77 Egp78 Egp79 Egp80 F_gp47 F_gp74 (sum_le_Om gp47 gp74 N_gp74)) as [F_gp75 [F_gp80 [N_gp80 [L_gp75 [K_gp75 [M_gp75 C_gp75]]]]]].
specialize (M_gp75 N_gp74).
assert (Z : val pzero = 0) by reflexivity. assert (FZ : finite pzero) by reflexivity.
split.
- unfold cand. rewrite Z. split; [assumption|]. split; [assumption|]. split; [exact FZ|].
  split; [exact FZ|]. split; [assumption|]. split; [lra|]. split; [lra|]. split; [assumption|].
  split; [lra|]. intros _. rewrite Rplus_0_r. apply (Upward2RealSum.RU_id emin prec).
  apply generic_format_0.
- intros H. split; [exact (C_gp75 H)|]. rewrite Z, Rplus_0_r.
  apply (Upward2RealSum.RU_id emin prec). apply val_fmt.
Qed.

(* The heads: two_sum, then the cascade with the operand of the greater magnitude. *)
Lemma heads4 :
  forall
         (x0 y0 hd1 hd2 hd3 hd4 hd5 hd6 hd7 hd8 hd10 hd11 : float)
         (hd12 hd13 hd14 hd15 hd16 : float)
         (hd9 : bool),
  hd1 = add_ru x0 y0 ->
  hd2 = sub_ru x0 hd1 ->
  hd3 = add_ru hd2 y0 ->
  hd4 = sub_ru y0 hd1 ->
  hd5 = add_ru hd4 x0 ->
  hd6 = min_nl hd3 hd5 ->
  hd7 = fabs y0 ->
  hd8 = fabs x0 ->
  hd9 = fle hd7 hd8 ->
  hd10 = (if hd9 then x0 else y0) ->
  hd11 = (if hd9 then y0 else x0) ->
  hd12 = sub_ru hd10 hd1 ->
  hd13 = sub_ru hd12 hd6 ->
  hd14 = add_ru hd11 hd13 ->
  hd15 = sub_ru hd13 hd14 ->
  hd16 = add_ru hd11 hd15 ->
  finite x0 ->
  finite y0 ->
  val x0 + val y0 <= Om ->
  finite hd1 /\ finite hd6 /\ finite hd14 /\ finite hd16 /\
  val hd6 <= 0 /\ val hd14 <= 0 /\ val hd16 <= 0 /\
  val x0 + val y0 <= val hd1 + val hd6 + val hd14 + val hd16.
Proof.
intros x0 y0 hd1 hd2 hd3 hd4 hd5 hd6 hd7 hd8 hd10 hd11 hd12 hd13 hd14 hd15 hd16 hd9 Ehd1 Ehd2 Ehd3
Ehd4 Ehd5 Ehd6 Ehd7 Ehd8 Ehd9 Ehd10 Ehd11 Ehd12 Ehd13 Ehd14 Ehd15 Ehd16 F_x0 F_y0 K.
destruct (ts_block x0 y0 hd1 hd2 hd3 hd4 hd5 hd6 Ehd1 Ehd2 Ehd3 Ehd4 Ehd5 Ehd6 F_x0 F_y0 K)
  as [[F_hd1 [_ [_ [_ [_ F_hd6]]]]] [L1 [G1 [N_hd6 [L6 Cl]]]]].
destruct (casc_block x0 y0 hd1 hd6 hd7 hd8 hd9 hd10 hd11 hd12 hd13 hd14 hd15 hd16
           F_x0 F_y0 F_hd1 F_hd6 K L1 G1 (fun H => proj1 (Cl H)) N_hd6 L6
           Ehd7 Ehd8 Ehd9 Ehd10 Ehd11 Ehd12 Ehd13 Ehd14 Ehd15 Ehd16)
  as [[_ [_ [_ [_ [_ [_ [F_hd14 [_ F_hd16]]]]]]]] [_ [_ [_ [_ [_ [N_hd14 [N_hd16 [L _]]]]]]]]].
repeat (split; [assumption|]). exact L.
Qed.

(* The front of a lane of upward_add_4: up to the five limbs renormalized. *)
Lemma front_add :
  forall
         (x0 x1 x2 x3 y0 y1 y2 y3 hd1 hd2 hd3 hd4 : float)
         (hd5 hd6 hd7 hd8 hd10 hd11 hd12 hd13 hd14 hd15 hd16 lm1 : float)
         (lm2 lm3 lm4 lm5 lm6 lm7 lm8 lm9 lm10 lm11 lm12 lm13 : float)
         (lm14 lm15 lv1 lv2 lv3 lv4 lv5 lv6 lv7 lv8 lv9 lv10 : float)
         (lv11 lv12 lv13 lv14 lv15 lv16 lv17 lv18 lv19 lv20 lv21 lv22 : float)
         (lv23 lv24 lv25 lv26 lv27 lv28 lv29 lv30 lv31 lv32 lv33 lv34 : float)
         (lv35 lv36 lv37 lv38 lv39 lv40 lv41 lv42 lv43 lv44 lv45 lv46 : float)
         (lv47 lv48 lv49 lv50 hs1 hs2 hs3 hs4 hs5 hs6 : float)
         (hd9 : bool),
  hd1 = add_ru x0 y0 ->
  hd2 = sub_ru x0 hd1 ->
  hd3 = add_ru hd2 y0 ->
  hd4 = sub_ru y0 hd1 ->
  hd5 = add_ru hd4 x0 ->
  hd6 = min_nl hd3 hd5 ->
  hd7 = fabs y0 ->
  hd8 = fabs x0 ->
  hd9 = fle hd7 hd8 ->
  hd10 = (if hd9 then x0 else y0) ->
  hd11 = (if hd9 then y0 else x0) ->
  hd12 = sub_ru hd10 hd1 ->
  hd13 = sub_ru hd12 hd6 ->
  hd14 = add_ru hd11 hd13 ->
  hd15 = sub_ru hd13 hd14 ->
  hd16 = add_ru hd11 hd15 ->
  lm1 = min_nl x1 y1 ->
  lm2 = max_nl x1 y1 ->
  lm3 = add_ru lm1 lm2 ->
  lm4 = sub_ru lm1 lm3 ->
  lm5 = add_ru lm4 lm2 ->
  lm6 = min_nl x2 y2 ->
  lm7 = max_nl x2 y2 ->
  lm8 = add_ru lm6 lm7 ->
  lm9 = sub_ru lm6 lm8 ->
  lm10 = add_ru lm9 lm7 ->
  lm11 = min_nl x3 y3 ->
  lm12 = max_nl x3 y3 ->
  lm13 = add_ru lm11 lm12 ->
  lm14 = sub_ru lm11 lm13 ->
  lm15 = add_ru lm14 lm12 ->
  lv1 = min_nl hd6 lm3 ->
  lv2 = max_nl hd6 lm3 ->
  lv3 = add_ru lv1 lv2 ->
  lv4 = sub_ru lv1 lv3 ->
  lv5 = add_ru lv4 lv2 ->
  lv6 = min_nl hd14 lm8 ->
  lv7 = max_nl hd14 lm8 ->
  lv8 = add_ru lv6 lv7 ->
  lv9 = sub_ru lv6 lv8 ->
  lv10 = add_ru lv9 lv7 ->
  lv11 = min_nl lv8 lm5 ->
  lv12 = max_nl lv8 lm5 ->
  lv13 = add_ru lv11 lv12 ->
  lv14 = sub_ru lv11 lv13 ->
  lv15 = add_ru lv14 lv12 ->
  lv16 = min_nl lv13 lv5 ->
  lv17 = max_nl lv13 lv5 ->
  lv18 = add_ru lv16 lv17 ->
  lv19 = sub_ru lv16 lv18 ->
  lv20 = add_ru lv19 lv17 ->
  lv21 = min_nl hd16 lm13 ->
  lv22 = max_nl hd16 lm13 ->
  lv23 = add_ru lv21 lv22 ->
  lv24 = sub_ru lv21 lv23 ->
  lv25 = add_ru lv24 lv22 ->
  lv26 = min_nl lv23 lm10 ->
  lv27 = max_nl lv23 lm10 ->
  lv28 = add_ru lv26 lv27 ->
  lv29 = sub_ru lv26 lv28 ->
  lv30 = add_ru lv29 lv27 ->
  lv31 = min_nl lv28 lv10 ->
  lv32 = max_nl lv28 lv10 ->
  lv33 = add_ru lv31 lv32 ->
  lv34 = sub_ru lv31 lv33 ->
  lv35 = add_ru lv34 lv32 ->
  lv36 = min_nl lv33 lv15 ->
  lv37 = max_nl lv33 lv15 ->
  lv38 = add_ru lv36 lv37 ->
  lv39 = sub_ru lv36 lv38 ->
  lv40 = add_ru lv39 lv37 ->
  lv41 = min_nl lv38 lv20 ->
  lv42 = max_nl lv38 lv20 ->
  lv43 = add_ru lv41 lv42 ->
  lv44 = sub_ru lv41 lv43 ->
  lv45 = add_ru lv44 lv42 ->
  lv46 = add_ru lm15 lv25 ->
  lv47 = add_ru lv46 lv30 ->
  lv48 = add_ru lv47 lv35 ->
  lv49 = add_ru lv48 lv40 ->
  lv50 = add_ru lv49 lv45 ->
  hs1 = add_ru hd1 lv3 ->
  hs2 = sub_ru hd1 hs1 ->
  hs3 = add_ru hs2 lv3 ->
  hs4 = sub_ru lv3 hs1 ->
  hs5 = add_ru hs4 hd1 ->
  hs6 = min_nl hs3 hs5 ->
  finite x0 ->
  finite x1 ->
  finite x2 ->
  finite x3 ->
  finite y0 ->
  finite y1 ->
  finite y2 ->
  finite y3 ->
  val x1 <= 0 ->
  val x2 <= 0 ->
  val x3 <= 0 ->
  val y1 <= 0 ->
  val y2 <= 0 ->
  val y3 <= 0 ->
  val x0 + val y0 <= Om ->
  front hd1 (val_k [x0; x1; x2; x3] + val_k [y0; y1; y2; y3]) hs1 hs6 lv18 lv43 lv50.
Proof.
intros x0 x1 x2 x3 y0 y1 y2 y3 hd1 hd2 hd3 hd4 hd5 hd6 hd7 hd8 hd10 hd11 hd12 hd13 hd14 hd15 hd16
lm1 lm2 lm3 lm4 lm5 lm6 lm7 lm8 lm9 lm10 lm11 lm12 lm13 lm14 lm15 lv1 lv2 lv3 lv4 lv5 lv6 lv7 lv8
lv9 lv10 lv11 lv12 lv13 lv14 lv15 lv16 lv17 lv18 lv19 lv20 lv21 lv22 lv23 lv24 lv25 lv26 lv27 lv28
lv29 lv30 lv31 lv32 lv33 lv34 lv35 lv36 lv37 lv38 lv39 lv40 lv41 lv42 lv43 lv44 lv45 lv46 lv47 lv48
lv49 lv50 hs1 hs2 hs3 hs4 hs5 hs6 hd9 Ehd1 Ehd2 Ehd3 Ehd4 Ehd5 Ehd6 Ehd7 Ehd8 Ehd9 Ehd10 Ehd11 Ehd12
Ehd13 Ehd14 Ehd15 Ehd16 Elm1 Elm2 Elm3 Elm4 Elm5 Elm6 Elm7 Elm8 Elm9 Elm10 Elm11 Elm12 Elm13 Elm14
Elm15 Elv1 Elv2 Elv3 Elv4 Elv5 Elv6 Elv7 Elv8 Elv9 Elv10 Elv11 Elv12 Elv13 Elv14 Elv15 Elv16 Elv17
Elv18 Elv19 Elv20 Elv21 Elv22 Elv23 Elv24 Elv25 Elv26 Elv27 Elv28 Elv29 Elv30 Elv31 Elv32 Elv33
Elv34 Elv35 Elv36 Elv37 Elv38 Elv39 Elv40 Elv41 Elv42 Elv43 Elv44 Elv45 Elv46 Elv47 Elv48 Elv49
Elv50 Ehs1 Ehs2 Ehs3 Ehs4 Ehs5 Ehs6 F_x0 F_x1 F_x2 F_x3 F_y0 F_y1 F_y2 F_y3 N_x1 N_x2 N_x3 N_y1 N_y2
N_y3 K.
destruct (heads4 x0 y0 hd1 hd2 hd3 hd4 hd5 hd6 hd7 hd8 hd10 hd11 hd12 hd13 hd14 hd15 hd16 hd9 Ehd1
Ehd2 Ehd3 Ehd4 Ehd5 Ehd6 Ehd7 Ehd8 Ehd9 Ehd10 Ehd11 Ehd12 Ehd13 Ehd14 Ehd15 Ehd16 F_x0 F_y0 K) as
[F_hd1 [F_hd6 [F_hd14 [F_hd16 [N_hd6 [N_hd14 [N_hd16 L_hd]]]]]]].
destruct (fts_w x1 y1 lm1 lm2 lm3 lm4 lm5 Elm1 Elm2 Elm3 Elm4 Elm5 F_x1 F_y1 N_x1 N_y1) as [F_lm3 [F_lm5 [N_lm3 [N_lm5 [L_lm3 C_lm3]]]]].
destruct (fts_w x2 y2 lm6 lm7 lm8 lm9 lm10 Elm6 Elm7 Elm8 Elm9 Elm10 F_x2 F_y2 N_x2 N_y2) as [F_lm8 [F_lm10 [N_lm8 [N_lm10 [L_lm8 C_lm8]]]]].
destruct (fts_w x3 y3 lm11 lm12 lm13 lm14 lm15 Elm11 Elm12 Elm13 Elm14 Elm15 F_x3 F_y3 N_x3 N_y3) as [F_lm13 [F_lm15 [N_lm13 [N_lm15 [L_lm13 C_lm13]]]]].
destruct (levels_add hd6 hd14 hd16 lm3 lm5 lm8 lm10 lm13 lm15 lv1 lv2 lv3 lv4 lv5 lv6 lv7 lv8 lv9
lv10 lv11 lv12 lv13 lv14 lv15 lv16 lv17 lv18 lv19 lv20 lv21 lv22 lv23 lv24 lv25 lv26 lv27 lv28 lv29
lv30 lv31 lv32 lv33 lv34 lv35 lv36 lv37 lv38 lv39 lv40 lv41 lv42 lv43 lv44 lv45 lv46 lv47 lv48 lv49
lv50 Elv1 Elv2 Elv3 Elv4 Elv5 Elv6 Elv7 Elv8 Elv9 Elv10 Elv11 Elv12 Elv13 Elv14 Elv15 Elv16 Elv17
Elv18 Elv19 Elv20 Elv21 Elv22 Elv23 Elv24 Elv25 Elv26 Elv27 Elv28 Elv29 Elv30 Elv31 Elv32 Elv33
Elv34 Elv35 Elv36 Elv37 Elv38 Elv39 Elv40 Elv41 Elv42 Elv43 Elv44 Elv45 Elv46 Elv47 Elv48 Elv49
Elv50 F_hd6 F_hd14 F_hd16 F_lm3 F_lm5 F_lm8 F_lm10 F_lm13 F_lm15 N_hd6 N_hd14 N_hd16 N_lm3 N_lm5
N_lm8 N_lm10 N_lm13 N_lm15) as [F_lv3 [F_lv18 [F_lv43 [F_lv50 [N_lv3 [N_lv18 [N_lv43 [N_lv50
L_lv]]]]]]]].
destruct (ts_w hd1 lv3 hs1 hs2 hs3 hs4 hs5 hs6 Ehs1 Ehs2 Ehs3 Ehs4 Ehs5 Ehs6 F_hd1 F_lv3 (sum_le_Om hd1 lv3 N_lv3)) as [F_hs1 [F_hs6 [N_hs6 [L_hs1 [K_hs1 [M_hs1 C_hs1]]]]]].
specialize (M_hs1 N_lv3).
unfold front, val_k. cbn [fold_right]. repeat (split; [assumption|]). lra.
Qed.

(* The front of a lane of upward_add_num_4: up to the five limbs renormalized. *)
Lemma front_num :
  forall
         (x0 x1 x2 x3 tt1 hd1 hd2 hd3 hd4 hd5 hd6 hd7 : float)
         (hd8 hd10 hd11 hd12 hd13 hd14 hd15 hd16 lv1 lv2 lv3 lv4 : float)
         (lv5 lv6 lv7 lv8 lv9 lv10 lv11 lv12 lv13 lv14 lv15 lv16 : float)
         (lv17 lv18 lv19 lv20 lv21 lv22 lv23 lv24 lv25 lv26 lv27 lv28 : float)
         (lv29 lv30 lv31 lv32 hs1 hs2 hs3 hs4 hs5 hs6 : float)
         (hd9 : bool),
  hd1 = add_ru x0 tt1 ->
  hd2 = sub_ru x0 hd1 ->
  hd3 = add_ru hd2 tt1 ->
  hd4 = sub_ru tt1 hd1 ->
  hd5 = add_ru hd4 x0 ->
  hd6 = min_nl hd3 hd5 ->
  hd7 = fabs tt1 ->
  hd8 = fabs x0 ->
  hd9 = fle hd7 hd8 ->
  hd10 = (if hd9 then x0 else tt1) ->
  hd11 = (if hd9 then tt1 else x0) ->
  hd12 = sub_ru hd10 hd1 ->
  hd13 = sub_ru hd12 hd6 ->
  hd14 = add_ru hd11 hd13 ->
  hd15 = sub_ru hd13 hd14 ->
  hd16 = add_ru hd11 hd15 ->
  lv1 = min_nl hd6 x1 ->
  lv2 = max_nl hd6 x1 ->
  lv3 = add_ru lv1 lv2 ->
  lv4 = sub_ru lv1 lv3 ->
  lv5 = add_ru lv4 lv2 ->
  lv6 = min_nl hd14 x2 ->
  lv7 = max_nl hd14 x2 ->
  lv8 = add_ru lv6 lv7 ->
  lv9 = sub_ru lv6 lv8 ->
  lv10 = add_ru lv9 lv7 ->
  lv11 = min_nl lv8 lv5 ->
  lv12 = max_nl lv8 lv5 ->
  lv13 = add_ru lv11 lv12 ->
  lv14 = sub_ru lv11 lv13 ->
  lv15 = add_ru lv14 lv12 ->
  lv16 = min_nl hd16 x3 ->
  lv17 = max_nl hd16 x3 ->
  lv18 = add_ru lv16 lv17 ->
  lv19 = sub_ru lv16 lv18 ->
  lv20 = add_ru lv19 lv17 ->
  lv21 = min_nl lv18 lv10 ->
  lv22 = max_nl lv18 lv10 ->
  lv23 = add_ru lv21 lv22 ->
  lv24 = sub_ru lv21 lv23 ->
  lv25 = add_ru lv24 lv22 ->
  lv26 = min_nl lv23 lv15 ->
  lv27 = max_nl lv23 lv15 ->
  lv28 = add_ru lv26 lv27 ->
  lv29 = sub_ru lv26 lv28 ->
  lv30 = add_ru lv29 lv27 ->
  lv31 = add_ru lv20 lv25 ->
  lv32 = add_ru lv31 lv30 ->
  hs1 = add_ru hd1 lv3 ->
  hs2 = sub_ru hd1 hs1 ->
  hs3 = add_ru hs2 lv3 ->
  hs4 = sub_ru lv3 hs1 ->
  hs5 = add_ru hs4 hd1 ->
  hs6 = min_nl hs3 hs5 ->
  finite x0 ->
  finite x1 ->
  finite x2 ->
  finite x3 ->
  finite tt1 ->
  val x1 <= 0 ->
  val x2 <= 0 ->
  val x3 <= 0 ->
  val x0 + val tt1 <= Om ->
  front hd1 (val_k [x0; x1; x2; x3] + val tt1) hs1 hs6 lv13 lv28 lv32.
Proof.
intros x0 x1 x2 x3 tt1 hd1 hd2 hd3 hd4 hd5 hd6 hd7 hd8 hd10 hd11 hd12 hd13 hd14 hd15 hd16 lv1 lv2
lv3 lv4 lv5 lv6 lv7 lv8 lv9 lv10 lv11 lv12 lv13 lv14 lv15 lv16 lv17 lv18 lv19 lv20 lv21 lv22 lv23
lv24 lv25 lv26 lv27 lv28 lv29 lv30 lv31 lv32 hs1 hs2 hs3 hs4 hs5 hs6 hd9 Ehd1 Ehd2 Ehd3 Ehd4 Ehd5
Ehd6 Ehd7 Ehd8 Ehd9 Ehd10 Ehd11 Ehd12 Ehd13 Ehd14 Ehd15 Ehd16 Elv1 Elv2 Elv3 Elv4 Elv5 Elv6 Elv7
Elv8 Elv9 Elv10 Elv11 Elv12 Elv13 Elv14 Elv15 Elv16 Elv17 Elv18 Elv19 Elv20 Elv21 Elv22 Elv23 Elv24
Elv25 Elv26 Elv27 Elv28 Elv29 Elv30 Elv31 Elv32 Ehs1 Ehs2 Ehs3 Ehs4 Ehs5 Ehs6 F_x0 F_x1 F_x2 F_x3
F_tt1 N_x1 N_x2 N_x3 K.
destruct (heads4 x0 tt1 hd1 hd2 hd3 hd4 hd5 hd6 hd7 hd8 hd10 hd11 hd12 hd13 hd14 hd15 hd16 hd9 Ehd1
Ehd2 Ehd3 Ehd4 Ehd5 Ehd6 Ehd7 Ehd8 Ehd9 Ehd10 Ehd11 Ehd12 Ehd13 Ehd14 Ehd15 Ehd16 F_x0 F_tt1 K) as
[F_hd1 [F_hd6 [F_hd14 [F_hd16 [N_hd6 [N_hd14 [N_hd16 L_hd]]]]]]].
destruct (levels_num hd6 hd14 hd16 x1 x2 x3 lv1 lv2 lv3 lv4 lv5 lv6 lv7 lv8 lv9 lv10 lv11 lv12 lv13
lv14 lv15 lv16 lv17 lv18 lv19 lv20 lv21 lv22 lv23 lv24 lv25 lv26 lv27 lv28 lv29 lv30 lv31 lv32 Elv1
Elv2 Elv3 Elv4 Elv5 Elv6 Elv7 Elv8 Elv9 Elv10 Elv11 Elv12 Elv13 Elv14 Elv15 Elv16 Elv17 Elv18 Elv19
Elv20 Elv21 Elv22 Elv23 Elv24 Elv25 Elv26 Elv27 Elv28 Elv29 Elv30 Elv31 Elv32 F_hd6 F_hd14 F_hd16
F_x1 F_x2 F_x3 N_hd6 N_hd14 N_hd16 N_x1 N_x2 N_x3) as [F_lv3 [F_lv13 [F_lv28 [F_lv32 [N_lv3 [N_lv13
[N_lv28 [N_lv32 L_lv]]]]]]]].
destruct (ts_w hd1 lv3 hs1 hs2 hs3 hs4 hs5 hs6 Ehs1 Ehs2 Ehs3 Ehs4 Ehs5 Ehs6 F_hd1 F_lv3 (sum_le_Om hd1 lv3 N_lv3)) as [F_hs1 [F_hs6 [N_hs6 [L_hs1 [K_hs1 [M_hs1 C_hs1]]]]]].
specialize (M_hs1 N_lv3).
unfold front, val_k. cbn [fold_right]. repeat (split; [assumption|]). lra.
Qed.

(* The back of a lane: the renormalization, the guard and its selection. *)
Lemma back :
  forall
         (hs1 hs6 lv18 lv43 lv50 rn1 rn2 rn3 rn4 rn5 rn6 rn7 : float)
         (rn8 rn9 rn10 rn11 rn12 rn13 rn14 rn15 rn16 rn17 rn18 rn19 : float)
         (rn20 rn21 rn22 rn23 rn24 rn25 rn26 rn27 rn28 rn29 rn30 rn31 : float)
         (rn32 rn33 rn34 rn35 rn36 rn37 rn38 rn39 rn40 rn41 rn42 gt1 : float)
         (gt3 gp1 gp2 gp3 gp4 gp5 gp6 gp7 gp8 gp9 gp10 gp11 : float)
         (gp12 gp13 gp14 gp15 gp16 gp17 gp18 gp19 gp20 gp21 gp22 gp23 : float)
         (gp24 gp25 gp26 gp27 gp28 gp29 gp30 gp31 gp32 gp34 gp37 gp38 : float)
         (gp39 gp40 gp41 gp42 gp43 gp44 gp45 gp46 gp47 gp48 gp49 gp50 : float)
         (gp51 gp52 gp53 gp54 gp55 gp56 gp57 gp58 gp59 gp60 gp61 gp62 : float)
         (gp63 gp64 gp65 gp66 gp67 gp68 gp70 gp73 gp74 gp75 gp76 gp77 : float)
         (gp78 gp79 gp80 gs1 gs2 gs3 gs4 gs5 gs6 gs7 gs8 gs9 : float)
         (gs10 gs11 gs12 : float)
         (gt2 gt4 gt5 gp33 gp35 gp36 gp69 gp71 gp72 : bool),
  rn1 = min_nl lv43 lv50 ->
  rn2 = max_nl lv43 lv50 ->
  rn3 = add_ru rn1 rn2 ->
  rn4 = sub_ru rn1 rn3 ->
  rn5 = add_ru rn4 rn2 ->
  rn6 = min_nl lv18 rn3 ->
  rn7 = max_nl lv18 rn3 ->
  rn8 = add_ru rn6 rn7 ->
  rn9 = sub_ru rn6 rn8 ->
  rn10 = add_ru rn9 rn7 ->
  rn11 = min_nl hs6 rn8 ->
  rn12 = max_nl hs6 rn8 ->
  rn13 = add_ru rn11 rn12 ->
  rn14 = sub_ru rn11 rn13 ->
  rn15 = add_ru rn14 rn12 ->
  rn16 = add_ru hs1 rn13 ->
  rn17 = sub_ru hs1 rn16 ->
  rn18 = add_ru rn17 rn13 ->
  rn19 = sub_ru rn13 rn16 ->
  rn20 = add_ru rn19 hs1 ->
  rn21 = min_nl rn18 rn20 ->
  rn22 = min_nl rn10 rn5 ->
  rn23 = max_nl rn10 rn5 ->
  rn24 = add_ru rn22 rn23 ->
  rn25 = sub_ru rn22 rn24 ->
  rn26 = add_ru rn25 rn23 ->
  rn27 = min_nl rn15 rn24 ->
  rn28 = max_nl rn15 rn24 ->
  rn29 = add_ru rn27 rn28 ->
  rn30 = sub_ru rn27 rn29 ->
  rn31 = add_ru rn30 rn28 ->
  rn32 = min_nl rn21 rn29 ->
  rn33 = max_nl rn21 rn29 ->
  rn34 = add_ru rn32 rn33 ->
  rn35 = sub_ru rn32 rn34 ->
  rn36 = add_ru rn35 rn33 ->
  rn37 = add_ru rn26 rn31 ->
  rn38 = min_nl rn36 rn37 ->
  rn39 = max_nl rn36 rn37 ->
  rn40 = add_ru rn38 rn39 ->
  rn41 = sub_ru rn38 rn40 ->
  rn42 = add_ru rn41 rn39 ->
  gt1 = add_ru rn16 rn34 ->
  gt2 = feq gt1 rn16 ->
  gt3 = add_ru rn34 rn40 ->
  gt4 = feq gt3 rn34 ->
  gt5 = andb gt2 gt4 ->
  gp1 = min_nl rn40 rn42 ->
  gp2 = max_nl rn40 rn42 ->
  gp3 = add_ru gp1 gp2 ->
  gp4 = sub_ru gp1 gp3 ->
  gp5 = add_ru gp4 gp2 ->
  gp6 = min_nl rn34 gp3 ->
  gp7 = max_nl rn34 gp3 ->
  gp8 = add_ru gp6 gp7 ->
  gp9 = sub_ru gp6 gp8 ->
  gp10 = add_ru gp9 gp7 ->
  gp11 = add_ru rn16 gp8 ->
  gp12 = sub_ru rn16 gp11 ->
  gp13 = add_ru gp12 gp8 ->
  gp14 = sub_ru gp8 gp11 ->
  gp15 = add_ru gp14 rn16 ->
  gp16 = min_nl gp13 gp15 ->
  gp17 = min_nl gp10 gp5 ->
  gp18 = max_nl gp10 gp5 ->
  gp19 = add_ru gp17 gp18 ->
  gp20 = sub_ru gp17 gp19 ->
  gp21 = add_ru gp20 gp18 ->
  gp22 = min_nl gp16 gp19 ->
  gp23 = max_nl gp16 gp19 ->
  gp24 = add_ru gp22 gp23 ->
  gp25 = sub_ru gp22 gp24 ->
  gp26 = add_ru gp25 gp23 ->
  gp27 = min_nl gp26 gp21 ->
  gp28 = max_nl gp26 gp21 ->
  gp29 = add_ru gp27 gp28 ->
  gp30 = sub_ru gp27 gp29 ->
  gp31 = add_ru gp30 gp28 ->
  gp32 = add_ru gp11 gp24 ->
  gp33 = feq gp32 gp11 ->
  gp34 = add_ru gp24 gp29 ->
  gp35 = feq gp34 gp24 ->
  gp36 = andb gp33 gp35 ->
  gp37 = min_nl gp29 gp31 ->
  gp38 = max_nl gp29 gp31 ->
  gp39 = add_ru gp37 gp38 ->
  gp40 = sub_ru gp37 gp39 ->
  gp41 = add_ru gp40 gp38 ->
  gp42 = min_nl gp24 gp39 ->
  gp43 = max_nl gp24 gp39 ->
  gp44 = add_ru gp42 gp43 ->
  gp45 = sub_ru gp42 gp44 ->
  gp46 = add_ru gp45 gp43 ->
  gp47 = add_ru gp11 gp44 ->
  gp48 = sub_ru gp11 gp47 ->
  gp49 = add_ru gp48 gp44 ->
  gp50 = sub_ru gp44 gp47 ->
  gp51 = add_ru gp50 gp11 ->
  gp52 = min_nl gp49 gp51 ->
  gp53 = min_nl gp46 gp41 ->
  gp54 = max_nl gp46 gp41 ->
  gp55 = add_ru gp53 gp54 ->
  gp56 = sub_ru gp53 gp55 ->
  gp57 = add_ru gp56 gp54 ->
  gp58 = min_nl gp52 gp55 ->
  gp59 = max_nl gp52 gp55 ->
  gp60 = add_ru gp58 gp59 ->
  gp61 = sub_ru gp58 gp60 ->
  gp62 = add_ru gp61 gp59 ->
  gp63 = min_nl gp62 gp57 ->
  gp64 = max_nl gp62 gp57 ->
  gp65 = add_ru gp63 gp64 ->
  gp66 = sub_ru gp63 gp65 ->
  gp67 = add_ru gp66 gp64 ->
  gp68 = add_ru gp47 gp60 ->
  gp69 = feq gp68 gp47 ->
  gp70 = add_ru gp60 gp65 ->
  gp71 = feq gp70 gp60 ->
  gp72 = andb gp69 gp71 ->
  gp73 = add_ru gp67 gp65 ->
  gp74 = add_ru gp73 gp60 ->
  gp75 = add_ru gp47 gp74 ->
  gp76 = sub_ru gp47 gp75 ->
  gp77 = add_ru gp76 gp74 ->
  gp78 = sub_ru gp74 gp75 ->
  gp79 = add_ru gp78 gp47 ->
  gp80 = min_nl gp77 gp79 ->
  gs1 = (if gp72 then gp47 else gp75) ->
  gs2 = (if gp72 then gp60 else gp80) ->
  gs3 = (if gp72 then gp65 else pzero) ->
  gs4 = (if gp72 then gp67 else pzero) ->
  gs5 = (if gp36 then gp11 else gs1) ->
  gs6 = (if gp36 then gp24 else gs2) ->
  gs7 = (if gp36 then gp29 else gs3) ->
  gs8 = (if gp36 then gp31 else gs4) ->
  gs9 = (if gt5 then rn16 else gs5) ->
  gs10 = (if gt5 then rn34 else gs6) ->
  gs11 = (if gt5 then rn40 else gs7) ->
  gs12 = (if gt5 then rn42 else gs8) ->
  finite hs1 ->
  finite hs6 ->
  finite lv18 ->
  finite lv43 ->
  finite lv50 ->
  val hs6 <= 0 ->
  val lv18 <= 0 ->
  val lv43 <= 0 ->
  val lv50 <= 0 ->
  cand (val hs1) (val hs1 + val hs6 + val lv18 + val lv43 + val lv50) gs9 gs10 gs11 gs12 /\
  (- Om < val gs9 ->
   RUf (val gs9 + val gs10) = val gs9 /\ RUf (val gs10 + val gs11) = val gs10 /\ - Om < val gs11).
Proof.
intros hs1 hs6 lv18 lv43 lv50 rn1 rn2 rn3 rn4 rn5 rn6 rn7 rn8 rn9 rn10 rn11 rn12 rn13 rn14 rn15 rn16
rn17 rn18 rn19 rn20 rn21 rn22 rn23 rn24 rn25 rn26 rn27 rn28 rn29 rn30 rn31 rn32 rn33 rn34 rn35 rn36
rn37 rn38 rn39 rn40 rn41 rn42 gt1 gt3 gp1 gp2 gp3 gp4 gp5 gp6 gp7 gp8 gp9 gp10 gp11 gp12 gp13 gp14
gp15 gp16 gp17 gp18 gp19 gp20 gp21 gp22 gp23 gp24 gp25 gp26 gp27 gp28 gp29 gp30 gp31 gp32 gp34 gp37
gp38 gp39 gp40 gp41 gp42 gp43 gp44 gp45 gp46 gp47 gp48 gp49 gp50 gp51 gp52 gp53 gp54 gp55 gp56 gp57
gp58 gp59 gp60 gp61 gp62 gp63 gp64 gp65 gp66 gp67 gp68 gp70 gp73 gp74 gp75 gp76 gp77 gp78 gp79 gp80
gs1 gs2 gs3 gs4 gs5 gs6 gs7 gs8 gs9 gs10 gs11 gs12 gt2 gt4 gt5 gp33 gp35 gp36 gp69 gp71 gp72 Ern1
Ern2 Ern3 Ern4 Ern5 Ern6 Ern7 Ern8 Ern9 Ern10 Ern11 Ern12 Ern13 Ern14 Ern15 Ern16 Ern17 Ern18 Ern19
Ern20 Ern21 Ern22 Ern23 Ern24 Ern25 Ern26 Ern27 Ern28 Ern29 Ern30 Ern31 Ern32 Ern33 Ern34 Ern35
Ern36 Ern37 Ern38 Ern39 Ern40 Ern41 Ern42 Egt1 Egt2 Egt3 Egt4 Egt5 Egp1 Egp2 Egp3 Egp4 Egp5 Egp6
Egp7 Egp8 Egp9 Egp10 Egp11 Egp12 Egp13 Egp14 Egp15 Egp16 Egp17 Egp18 Egp19 Egp20 Egp21 Egp22 Egp23
Egp24 Egp25 Egp26 Egp27 Egp28 Egp29 Egp30 Egp31 Egp32 Egp33 Egp34 Egp35 Egp36 Egp37 Egp38 Egp39
Egp40 Egp41 Egp42 Egp43 Egp44 Egp45 Egp46 Egp47 Egp48 Egp49 Egp50 Egp51 Egp52 Egp53 Egp54 Egp55
Egp56 Egp57 Egp58 Egp59 Egp60 Egp61 Egp62 Egp63 Egp64 Egp65 Egp66 Egp67 Egp68 Egp69 Egp70 Egp71
Egp72 Egp73 Egp74 Egp75 Egp76 Egp77 Egp78 Egp79 Egp80 Egs1 Egs2 Egs3 Egs4 Egs5 Egs6 Egs7 Egs8 Egs9
Egs10 Egs11 Egs12 F_hs1 F_hs6 F_lv18 F_lv43 F_lv50 N_hs6 N_lv18 N_lv43 N_lv50.
assert (R1 := renorm5 hs1 hs6 lv18 lv43 lv50 rn1 rn2 rn3 rn4 rn5 rn6 rn7 rn8 rn9 rn10 rn11 rn12 rn13
rn14 rn15 rn16 rn17 rn18 rn19 rn20 rn21 rn22 rn23 rn24 rn25 rn26 rn27 rn28 rn29 rn30 rn31 rn32 rn33
rn34 rn35 rn36 rn37 rn38 rn39 rn40 rn41 rn42 Ern1 Ern2 Ern3 Ern4 Ern5 Ern6 Ern7 Ern8 Ern9 Ern10
Ern11 Ern12 Ern13 Ern14 Ern15 Ern16 Ern17 Ern18 Ern19 Ern20 Ern21 Ern22 Ern23 Ern24 Ern25 Ern26
Ern27 Ern28 Ern29 Ern30 Ern31 Ern32 Ern33 Ern34 Ern35 Ern36 Ern37 Ern38 Ern39 Ern40 Ern41 Ern42
F_hs1 F_hs6 F_lv18 F_lv43 F_lv50 N_hs6 N_lv18 N_lv43 N_lv50).
assert (T1 := cand_test _ _ rn16 rn34 rn40 rn42 gt1 gt3 gt2 gt4 gt5 R1 Egt1 Egt2 Egt3 Egt4 Egt5).
assert (P1 := pass4 _ _ rn16 rn34 rn40 rn42 gp1 gp2 gp3 gp4 gp5 gp6 gp7 gp8 gp9 gp10 gp11 gp12 gp13
gp14 gp15 gp16 gp17 gp18 gp19 gp20 gp21 gp22 gp23 gp24 gp25 gp26 gp27 gp28 gp29 gp30 gp31 Egp1 Egp2
Egp3 Egp4 Egp5 Egp6 Egp7 Egp8 Egp9 Egp10 Egp11 Egp12 Egp13 Egp14 Egp15 Egp16 Egp17 Egp18 Egp19 Egp20
Egp21 Egp22 Egp23 Egp24 Egp25 Egp26 Egp27 Egp28 Egp29 Egp30 Egp31 R1).
assert (T2 := cand_test _ _ gp11 gp24 gp29 gp31 gp32 gp34 gp33 gp35 gp36 P1
                Egp32 Egp33 Egp34 Egp35 Egp36).
assert (P2 := pass4 _ _ gp11 gp24 gp29 gp31 gp37 gp38 gp39 gp40 gp41 gp42 gp43 gp44 gp45 gp46 gp47
gp48 gp49 gp50 gp51 gp52 gp53 gp54 gp55 gp56 gp57 gp58 gp59 gp60 gp61 gp62 gp63 gp64 gp65 gp66 gp67
Egp37 Egp38 Egp39 Egp40 Egp41 Egp42 Egp43 Egp44 Egp45 Egp46 Egp47 Egp48 Egp49 Egp50 Egp51 Egp52
Egp53 Egp54 Egp55 Egp56 Egp57 Egp58 Egp59 Egp60 Egp61 Egp62 Egp63 Egp64 Egp65 Egp66 Egp67 P1).
assert (T3 := cand_test _ _ gp47 gp60 gp65 gp67 gp68 gp70 gp69 gp71 gp72 P2
                Egp68 Egp69 Egp70 Egp71 Egp72).
destruct (fallback4 _ _ gp47 gp60 gp65 gp67 gp73 gp74 gp75 gp76 gp77 gp78 gp79 gp80 Egp73 Egp74
Egp75 Egp76 Egp77 Egp78 Egp79 Egp80 P2) as [P3 C3].
assert (Q1 := cand_trans _ _ _ _ _ _ _ _ _ _ R1 P1).
assert (Q2 := cand_trans _ _ _ _ _ _ _ _ _ _ Q1 P2).
assert (Q3 := cand_trans _ _ _ _ _ _ _ _ _ _ Q2 P3).
subst gs9 gs10 gs11 gs12 gs5 gs6 gs7 gs8 gs1 gs2 gs3 gs4.
destruct gt5; [|destruct gp36; [|destruct gp72]]; cbv iota.
- split; [exact R1|]. intros H. exact (T1 eq_refl H).
- split; [exact Q1|]. intros H. exact (T2 eq_refl H).
- split; [exact Q2|]. intros H. exact (T3 eq_refl H).
- split; [exact Q3|]. intros H. destruct (C3 H) as [A B]. split; [exact A|]. split; [exact B|].
  change (val pzero) with 0. generalize Om_pos; lra.
Qed.

(* One lane of upward_add_4 on all values: the listing from the heads to the specials. *)
Lemma add4_lane_ieee :
  forall
         (x0 x1 x2 x3 y0 y1 y2 y3 hd1 hd2 hd3 hd4 : float)
         (hd5 hd6 hd7 hd8 hd10 hd11 hd12 hd13 hd14 hd15 hd16 lm1 : float)
         (lm2 lm3 lm4 lm5 lm6 lm7 lm8 lm9 lm10 lm11 lm12 lm13 : float)
         (lm14 lm15 lv1 lv2 lv3 lv4 lv5 lv6 lv7 lv8 lv9 lv10 : float)
         (lv11 lv12 lv13 lv14 lv15 lv16 lv17 lv18 lv19 lv20 lv21 lv22 : float)
         (lv23 lv24 lv25 lv26 lv27 lv28 lv29 lv30 lv31 lv32 lv33 lv34 : float)
         (lv35 lv36 lv37 lv38 lv39 lv40 lv41 lv42 lv43 lv44 lv45 lv46 : float)
         (lv47 lv48 lv49 lv50 hs1 hs2 hs3 hs4 hs5 hs6 rn1 rn2 : float)
         (rn3 rn4 rn5 rn6 rn7 rn8 rn9 rn10 rn11 rn12 rn13 rn14 : float)
         (rn15 rn16 rn17 rn18 rn19 rn20 rn21 rn22 rn23 rn24 rn25 rn26 : float)
         (rn27 rn28 rn29 rn30 rn31 rn32 rn33 rn34 rn35 rn36 rn37 rn38 : float)
         (rn39 rn40 rn41 rn42 gt1 gt3 gp1 gp2 gp3 gp4 gp5 gp6 : float)
         (gp7 gp8 gp9 gp10 gp11 gp12 gp13 gp14 gp15 gp16 gp17 gp18 : float)
         (gp19 gp20 gp21 gp22 gp23 gp24 gp25 gp26 gp27 gp28 gp29 gp30 : float)
         (gp31 gp32 gp34 gp37 gp38 gp39 gp40 gp41 gp42 gp43 gp44 gp45 : float)
         (gp46 gp47 gp48 gp49 gp50 gp51 gp52 gp53 gp54 gp55 gp56 gp57 : float)
         (gp58 gp59 gp60 gp61 gp62 gp63 gp64 gp65 gp66 gp67 gp68 gp70 : float)
         (gp73 gp74 gp75 gp76 gp77 gp78 gp79 gp80 gs1 gs2 gs3 gs4 : float)
         (gs5 gs6 gs7 gs8 gs9 gs10 gs11 gs12 : float)
         (hd9 gt2 gt4 gt5 gp33 gp35 gp36 gp69 gp71 gp72 : bool)
         (gs13 gs14 gs15 gs16 zu0 cl1 zu1 zu2 zu3 : float) (gt6 sp1 cl2 cl3 : bool),
  hd1 = add_ru x0 y0 ->
  hd2 = sub_ru x0 hd1 ->
  hd3 = add_ru hd2 y0 ->
  hd4 = sub_ru y0 hd1 ->
  hd5 = add_ru hd4 x0 ->
  hd6 = min_nl hd3 hd5 ->
  hd7 = fabs y0 ->
  hd8 = fabs x0 ->
  hd9 = fle hd7 hd8 ->
  hd10 = (if hd9 then x0 else y0) ->
  hd11 = (if hd9 then y0 else x0) ->
  hd12 = sub_ru hd10 hd1 ->
  hd13 = sub_ru hd12 hd6 ->
  hd14 = add_ru hd11 hd13 ->
  hd15 = sub_ru hd13 hd14 ->
  hd16 = add_ru hd11 hd15 ->
  lm1 = min_nl x1 y1 ->
  lm2 = max_nl x1 y1 ->
  lm3 = add_ru lm1 lm2 ->
  lm4 = sub_ru lm1 lm3 ->
  lm5 = add_ru lm4 lm2 ->
  lm6 = min_nl x2 y2 ->
  lm7 = max_nl x2 y2 ->
  lm8 = add_ru lm6 lm7 ->
  lm9 = sub_ru lm6 lm8 ->
  lm10 = add_ru lm9 lm7 ->
  lm11 = min_nl x3 y3 ->
  lm12 = max_nl x3 y3 ->
  lm13 = add_ru lm11 lm12 ->
  lm14 = sub_ru lm11 lm13 ->
  lm15 = add_ru lm14 lm12 ->
  lv1 = min_nl hd6 lm3 ->
  lv2 = max_nl hd6 lm3 ->
  lv3 = add_ru lv1 lv2 ->
  lv4 = sub_ru lv1 lv3 ->
  lv5 = add_ru lv4 lv2 ->
  lv6 = min_nl hd14 lm8 ->
  lv7 = max_nl hd14 lm8 ->
  lv8 = add_ru lv6 lv7 ->
  lv9 = sub_ru lv6 lv8 ->
  lv10 = add_ru lv9 lv7 ->
  lv11 = min_nl lv8 lm5 ->
  lv12 = max_nl lv8 lm5 ->
  lv13 = add_ru lv11 lv12 ->
  lv14 = sub_ru lv11 lv13 ->
  lv15 = add_ru lv14 lv12 ->
  lv16 = min_nl lv13 lv5 ->
  lv17 = max_nl lv13 lv5 ->
  lv18 = add_ru lv16 lv17 ->
  lv19 = sub_ru lv16 lv18 ->
  lv20 = add_ru lv19 lv17 ->
  lv21 = min_nl hd16 lm13 ->
  lv22 = max_nl hd16 lm13 ->
  lv23 = add_ru lv21 lv22 ->
  lv24 = sub_ru lv21 lv23 ->
  lv25 = add_ru lv24 lv22 ->
  lv26 = min_nl lv23 lm10 ->
  lv27 = max_nl lv23 lm10 ->
  lv28 = add_ru lv26 lv27 ->
  lv29 = sub_ru lv26 lv28 ->
  lv30 = add_ru lv29 lv27 ->
  lv31 = min_nl lv28 lv10 ->
  lv32 = max_nl lv28 lv10 ->
  lv33 = add_ru lv31 lv32 ->
  lv34 = sub_ru lv31 lv33 ->
  lv35 = add_ru lv34 lv32 ->
  lv36 = min_nl lv33 lv15 ->
  lv37 = max_nl lv33 lv15 ->
  lv38 = add_ru lv36 lv37 ->
  lv39 = sub_ru lv36 lv38 ->
  lv40 = add_ru lv39 lv37 ->
  lv41 = min_nl lv38 lv20 ->
  lv42 = max_nl lv38 lv20 ->
  lv43 = add_ru lv41 lv42 ->
  lv44 = sub_ru lv41 lv43 ->
  lv45 = add_ru lv44 lv42 ->
  lv46 = add_ru lm15 lv25 ->
  lv47 = add_ru lv46 lv30 ->
  lv48 = add_ru lv47 lv35 ->
  lv49 = add_ru lv48 lv40 ->
  lv50 = add_ru lv49 lv45 ->
  hs1 = add_ru hd1 lv3 ->
  hs2 = sub_ru hd1 hs1 ->
  hs3 = add_ru hs2 lv3 ->
  hs4 = sub_ru lv3 hs1 ->
  hs5 = add_ru hs4 hd1 ->
  hs6 = min_nl hs3 hs5 ->
  rn1 = min_nl lv43 lv50 ->
  rn2 = max_nl lv43 lv50 ->
  rn3 = add_ru rn1 rn2 ->
  rn4 = sub_ru rn1 rn3 ->
  rn5 = add_ru rn4 rn2 ->
  rn6 = min_nl lv18 rn3 ->
  rn7 = max_nl lv18 rn3 ->
  rn8 = add_ru rn6 rn7 ->
  rn9 = sub_ru rn6 rn8 ->
  rn10 = add_ru rn9 rn7 ->
  rn11 = min_nl hs6 rn8 ->
  rn12 = max_nl hs6 rn8 ->
  rn13 = add_ru rn11 rn12 ->
  rn14 = sub_ru rn11 rn13 ->
  rn15 = add_ru rn14 rn12 ->
  rn16 = add_ru hs1 rn13 ->
  rn17 = sub_ru hs1 rn16 ->
  rn18 = add_ru rn17 rn13 ->
  rn19 = sub_ru rn13 rn16 ->
  rn20 = add_ru rn19 hs1 ->
  rn21 = min_nl rn18 rn20 ->
  rn22 = min_nl rn10 rn5 ->
  rn23 = max_nl rn10 rn5 ->
  rn24 = add_ru rn22 rn23 ->
  rn25 = sub_ru rn22 rn24 ->
  rn26 = add_ru rn25 rn23 ->
  rn27 = min_nl rn15 rn24 ->
  rn28 = max_nl rn15 rn24 ->
  rn29 = add_ru rn27 rn28 ->
  rn30 = sub_ru rn27 rn29 ->
  rn31 = add_ru rn30 rn28 ->
  rn32 = min_nl rn21 rn29 ->
  rn33 = max_nl rn21 rn29 ->
  rn34 = add_ru rn32 rn33 ->
  rn35 = sub_ru rn32 rn34 ->
  rn36 = add_ru rn35 rn33 ->
  rn37 = add_ru rn26 rn31 ->
  rn38 = min_nl rn36 rn37 ->
  rn39 = max_nl rn36 rn37 ->
  rn40 = add_ru rn38 rn39 ->
  rn41 = sub_ru rn38 rn40 ->
  rn42 = add_ru rn41 rn39 ->
  gt1 = add_ru rn16 rn34 ->
  gt2 = feq gt1 rn16 ->
  gt3 = add_ru rn34 rn40 ->
  gt4 = feq gt3 rn34 ->
  gt5 = andb gt2 gt4 ->
  gp1 = min_nl rn40 rn42 ->
  gp2 = max_nl rn40 rn42 ->
  gp3 = add_ru gp1 gp2 ->
  gp4 = sub_ru gp1 gp3 ->
  gp5 = add_ru gp4 gp2 ->
  gp6 = min_nl rn34 gp3 ->
  gp7 = max_nl rn34 gp3 ->
  gp8 = add_ru gp6 gp7 ->
  gp9 = sub_ru gp6 gp8 ->
  gp10 = add_ru gp9 gp7 ->
  gp11 = add_ru rn16 gp8 ->
  gp12 = sub_ru rn16 gp11 ->
  gp13 = add_ru gp12 gp8 ->
  gp14 = sub_ru gp8 gp11 ->
  gp15 = add_ru gp14 rn16 ->
  gp16 = min_nl gp13 gp15 ->
  gp17 = min_nl gp10 gp5 ->
  gp18 = max_nl gp10 gp5 ->
  gp19 = add_ru gp17 gp18 ->
  gp20 = sub_ru gp17 gp19 ->
  gp21 = add_ru gp20 gp18 ->
  gp22 = min_nl gp16 gp19 ->
  gp23 = max_nl gp16 gp19 ->
  gp24 = add_ru gp22 gp23 ->
  gp25 = sub_ru gp22 gp24 ->
  gp26 = add_ru gp25 gp23 ->
  gp27 = min_nl gp26 gp21 ->
  gp28 = max_nl gp26 gp21 ->
  gp29 = add_ru gp27 gp28 ->
  gp30 = sub_ru gp27 gp29 ->
  gp31 = add_ru gp30 gp28 ->
  gp32 = add_ru gp11 gp24 ->
  gp33 = feq gp32 gp11 ->
  gp34 = add_ru gp24 gp29 ->
  gp35 = feq gp34 gp24 ->
  gp36 = andb gp33 gp35 ->
  gp37 = min_nl gp29 gp31 ->
  gp38 = max_nl gp29 gp31 ->
  gp39 = add_ru gp37 gp38 ->
  gp40 = sub_ru gp37 gp39 ->
  gp41 = add_ru gp40 gp38 ->
  gp42 = min_nl gp24 gp39 ->
  gp43 = max_nl gp24 gp39 ->
  gp44 = add_ru gp42 gp43 ->
  gp45 = sub_ru gp42 gp44 ->
  gp46 = add_ru gp45 gp43 ->
  gp47 = add_ru gp11 gp44 ->
  gp48 = sub_ru gp11 gp47 ->
  gp49 = add_ru gp48 gp44 ->
  gp50 = sub_ru gp44 gp47 ->
  gp51 = add_ru gp50 gp11 ->
  gp52 = min_nl gp49 gp51 ->
  gp53 = min_nl gp46 gp41 ->
  gp54 = max_nl gp46 gp41 ->
  gp55 = add_ru gp53 gp54 ->
  gp56 = sub_ru gp53 gp55 ->
  gp57 = add_ru gp56 gp54 ->
  gp58 = min_nl gp52 gp55 ->
  gp59 = max_nl gp52 gp55 ->
  gp60 = add_ru gp58 gp59 ->
  gp61 = sub_ru gp58 gp60 ->
  gp62 = add_ru gp61 gp59 ->
  gp63 = min_nl gp62 gp57 ->
  gp64 = max_nl gp62 gp57 ->
  gp65 = add_ru gp63 gp64 ->
  gp66 = sub_ru gp63 gp65 ->
  gp67 = add_ru gp66 gp64 ->
  gp68 = add_ru gp47 gp60 ->
  gp69 = feq gp68 gp47 ->
  gp70 = add_ru gp60 gp65 ->
  gp71 = feq gp70 gp60 ->
  gp72 = andb gp69 gp71 ->
  gp73 = add_ru gp67 gp65 ->
  gp74 = add_ru gp73 gp60 ->
  gp75 = add_ru gp47 gp74 ->
  gp76 = sub_ru gp47 gp75 ->
  gp77 = add_ru gp76 gp74 ->
  gp78 = sub_ru gp74 gp75 ->
  gp79 = add_ru gp78 gp47 ->
  gp80 = min_nl gp77 gp79 ->
  gs1 = (if gp72 then gp47 else gp75) ->
  gs2 = (if gp72 then gp60 else gp80) ->
  gs3 = (if gp72 then gp65 else pzero) ->
  gs4 = (if gp72 then gp67 else pzero) ->
  gs5 = (if gp36 then gp11 else gs1) ->
  gs6 = (if gp36 then gp24 else gs2) ->
  gs7 = (if gp36 then gp29 else gs3) ->
  gs8 = (if gp36 then gp31 else gs4) ->
  gs9 = (if gt5 then rn16 else gs5) ->
  gs10 = (if gt5 then rn34 else gs6) ->
  gs11 = (if gt5 then rn40 else gs7) ->
  gs12 = (if gt5 then rn42 else gs8) ->
  (gt6 = true -> gt5 = true) ->
  gs13 = (if gt6 then rn16 else gs9) ->
  gs14 = (if gt6 then rn34 else gs10) ->
  gs15 = (if gt6 then rn40 else gs11) ->
  gs16 = (if gt6 then rn42 else gs12) ->
  sp1 = feq hd1 pinf ->
  zu0 = (if sp1 then pinf else gs13) ->
  cl1 = fabs zu0 ->
  cl2 = flt cl1 cmax ->
  cl3 = negb cl2 ->
  zu1 = (if cl3 then pzero else gs14) ->
  zu2 = (if cl3 then pzero else gs15) ->
  zu3 = (if cl3 then pzero else gs16) ->
  (nan x0 \/ nan y0 -> nan zu0 /\ zero zu1 /\ zero zu2 /\ zero zu3) /\
  (upward_bound_k [x0; x1; x2; x3] -> upward_bound_k [y0; y1; y2; y3] ->
   upward_bound_k [zu0; zu1; zu2; zu3] /\
   xle (xadd (xval_k [x0; x1; x2; x3]) (xval_k [y0; y1; y2; y3])) (xval_k [zu0; zu1; zu2; zu3]) = true).
Proof.
intros x0 x1 x2 x3 y0 y1 y2 y3 hd1 hd2 hd3 hd4 hd5 hd6 hd7 hd8 hd10 hd11 hd12 hd13 hd14 hd15 hd16
lm1 lm2 lm3 lm4 lm5 lm6 lm7 lm8 lm9 lm10 lm11 lm12 lm13 lm14 lm15 lv1 lv2 lv3 lv4 lv5 lv6 lv7 lv8
lv9 lv10 lv11 lv12 lv13 lv14 lv15 lv16 lv17 lv18 lv19 lv20 lv21 lv22 lv23 lv24 lv25 lv26 lv27 lv28
lv29 lv30 lv31 lv32 lv33 lv34 lv35 lv36 lv37 lv38 lv39 lv40 lv41 lv42 lv43 lv44 lv45 lv46 lv47 lv48
lv49 lv50 hs1 hs2 hs3 hs4 hs5 hs6 rn1 rn2 rn3 rn4 rn5 rn6 rn7 rn8 rn9 rn10 rn11 rn12 rn13 rn14 rn15
rn16 rn17 rn18 rn19 rn20 rn21 rn22 rn23 rn24 rn25 rn26 rn27 rn28 rn29 rn30 rn31 rn32 rn33 rn34 rn35
rn36 rn37 rn38 rn39 rn40 rn41 rn42 gt1 gt3 gp1 gp2 gp3 gp4 gp5 gp6 gp7 gp8 gp9 gp10 gp11 gp12 gp13
gp14 gp15 gp16 gp17 gp18 gp19 gp20 gp21 gp22 gp23 gp24 gp25 gp26 gp27 gp28 gp29 gp30 gp31 gp32 gp34
gp37 gp38 gp39 gp40 gp41 gp42 gp43 gp44 gp45 gp46 gp47 gp48 gp49 gp50 gp51 gp52 gp53 gp54 gp55 gp56
gp57 gp58 gp59 gp60 gp61 gp62 gp63 gp64 gp65 gp66 gp67 gp68 gp70 gp73 gp74 gp75 gp76 gp77 gp78 gp79
gp80 gs1 gs2 gs3 gs4 gs5 gs6 gs7 gs8 gs9 gs10 gs11 gs12 hd9 gt2 gt4 gt5 gp33 gp35 gp36 gp69 gp71
gp72 gs13 gs14 gs15 gs16 zu0 cl1 zu1 zu2 zu3 gt6 sp1 cl2 cl3 Ehd1 Ehd2 Ehd3 Ehd4 Ehd5 Ehd6 Ehd7 Ehd8
Ehd9 Ehd10 Ehd11 Ehd12 Ehd13 Ehd14 Ehd15 Ehd16 Elm1 Elm2 Elm3 Elm4 Elm5 Elm6 Elm7 Elm8 Elm9 Elm10
Elm11 Elm12 Elm13 Elm14 Elm15 Elv1 Elv2 Elv3 Elv4 Elv5 Elv6 Elv7 Elv8 Elv9 Elv10 Elv11 Elv12 Elv13
Elv14 Elv15 Elv16 Elv17 Elv18 Elv19 Elv20 Elv21 Elv22 Elv23 Elv24 Elv25 Elv26 Elv27 Elv28 Elv29
Elv30 Elv31 Elv32 Elv33 Elv34 Elv35 Elv36 Elv37 Elv38 Elv39 Elv40 Elv41 Elv42 Elv43 Elv44 Elv45
Elv46 Elv47 Elv48 Elv49 Elv50 Ehs1 Ehs2 Ehs3 Ehs4 Ehs5 Ehs6 Ern1 Ern2 Ern3 Ern4 Ern5 Ern6 Ern7 Ern8
Ern9 Ern10 Ern11 Ern12 Ern13 Ern14 Ern15 Ern16 Ern17 Ern18 Ern19 Ern20 Ern21 Ern22 Ern23 Ern24 Ern25
Ern26 Ern27 Ern28 Ern29 Ern30 Ern31 Ern32 Ern33 Ern34 Ern35 Ern36 Ern37 Ern38 Ern39 Ern40 Ern41
Ern42 Egt1 Egt2 Egt3 Egt4 Egt5 Egp1 Egp2 Egp3 Egp4 Egp5 Egp6 Egp7 Egp8 Egp9 Egp10 Egp11 Egp12 Egp13
Egp14 Egp15 Egp16 Egp17 Egp18 Egp19 Egp20 Egp21 Egp22 Egp23 Egp24 Egp25 Egp26 Egp27 Egp28 Egp29
Egp30 Egp31 Egp32 Egp33 Egp34 Egp35 Egp36 Egp37 Egp38 Egp39 Egp40 Egp41 Egp42 Egp43 Egp44 Egp45
Egp46 Egp47 Egp48 Egp49 Egp50 Egp51 Egp52 Egp53 Egp54 Egp55 Egp56 Egp57 Egp58 Egp59 Egp60 Egp61
Egp62 Egp63 Egp64 Egp65 Egp66 Egp67 Egp68 Egp69 Egp70 Egp71 Egp72 Egp73 Egp74 Egp75 Egp76 Egp77
Egp78 Egp79 Egp80 Egs1 Egs2 Egs3 Egs4 Egs5 Egs6 Egs7 Egs8 Egs9 Egs10 Egs11 Egs12 H6 Egs13 Egs14
Egs15 Egs16 Esp1 Ezu0 Ecl1 Ecl2 Ecl3 Ezu1 Ezu2 Ezu3.
rewrite (sel6 _ _ _ _ _ _ H6 Egs9 Egs13) in Ezu0.
rewrite (sel6 _ _ _ _ _ _ H6 Egs10 Egs14) in Ezu1.
rewrite (sel6 _ _ _ _ _ _ H6 Egs11 Egs15) in Ezu2.
rewrite (sel6 _ _ _ _ _ _ H6 Egs12 Egs16) in Ezu3.
destruct (specials4 hd1 gs9 gs10 gs11 gs12 zu0 cl1 zu1 zu2 zu3 sp1 cl2 cl3
           Esp1 Ezu0 Ecl1 Ecl2 Ecl3 Ezu1 Ezu2 Ezu3) as [SPi [SPn SPf]].
split.
- intros N.
  assert (N1 : nan hd1).
  { rewrite Ehd1. destruct N as [N|N]; [apply add_ru_nan_l|apply add_ru_nan_r]; exact N. }
  assert (N2 : nan hs1) by (rewrite Ehs1; apply add_ru_nan_l; exact N1).
  exact (SPn N1 (back_nan hs1 rn13 rn16 gp8 gp11 gp44 gp47 gp74 gp75 gs1 gs5 gs9 gt5 gp36 gp72
                  Ern16 Egp11 Egp47 Egp75 Egs1 Egs5 Egs9 N2)).
- intros Bx By.
  assert (NN := bounds_xadd_not_nan _ _ _ _ Bx By).
  assert (Pinf := fun E => pinf4 _ zu0 zu1 zu2 zu3 NN (SPi E)).
  destruct (upward_bound_k_cases x0 [x1; x2; x3] Bx) as [[Px [Vx _]]|[Ex [_ [Vx _]]]].
  2:{ apply Pinf. rewrite Ehd1. apply add_ru_pinf_l; [exact Ex|exact (bound_k_not_nan _ _ By)
      |exact (bound_k_not_ninf _ _ By)]. }
  destruct (upward_bound_k_cases y0 [y1; y2; y3] By) as [[Py [Vy _]]|[Ey [_ [Vy _]]]].
  2:{ apply Pinf. rewrite Ehd1. apply add_ru_pinf_r; [exact Ey|exact (bound_k_not_nan _ _ Bx)
      |exact (bound_k_not_ninf _ _ Bx)]. }
  destruct (upper_exp_4 x0 x1 x2 x3 Px) as [F_x0 [F_x1 [F_x2 [F_x3 [N_x1 [N_x2 N_x3]]]]]].
  destruct (upper_exp_4 y0 y1 y2 y3 Py) as [F_y0 [F_y1 [F_y2 [F_y3 [N_y1 [N_y2 N_y3]]]]]].
  destruct (Rle_or_lt (val x0 + val y0) Om) as [K|K].
  2:{ apply Pinf. rewrite Ehd1. exact (add_ru_over x0 y0 F_x0 F_y0 K). }
destruct (front_add x0 x1 x2 x3 y0 y1 y2 y3 hd1 hd2 hd3 hd4 hd5 hd6 hd7 hd8 hd10 hd11 hd12 hd13 hd14
hd15 hd16 lm1 lm2 lm3 lm4 lm5 lm6 lm7 lm8 lm9 lm10 lm11 lm12 lm13 lm14 lm15 lv1 lv2 lv3 lv4 lv5 lv6
lv7 lv8 lv9 lv10 lv11 lv12 lv13 lv14 lv15 lv16 lv17 lv18 lv19 lv20 lv21 lv22 lv23 lv24 lv25 lv26
lv27 lv28 lv29 lv30 lv31 lv32 lv33 lv34 lv35 lv36 lv37 lv38 lv39 lv40 lv41 lv42 lv43 lv44 lv45 lv46
lv47 lv48 lv49 lv50 hs1 hs2 hs3 hs4 hs5 hs6 hd9 Ehd1 Ehd2 Ehd3 Ehd4 Ehd5 Ehd6 Ehd7 Ehd8 Ehd9 Ehd10
Ehd11 Ehd12 Ehd13 Ehd14 Ehd15 Ehd16 Elm1 Elm2 Elm3 Elm4 Elm5 Elm6 Elm7 Elm8 Elm9 Elm10 Elm11 Elm12
Elm13 Elm14 Elm15 Elv1 Elv2 Elv3 Elv4 Elv5 Elv6 Elv7 Elv8 Elv9 Elv10 Elv11 Elv12 Elv13 Elv14 Elv15
Elv16 Elv17 Elv18 Elv19 Elv20 Elv21 Elv22 Elv23 Elv24 Elv25 Elv26 Elv27 Elv28 Elv29 Elv30 Elv31
Elv32 Elv33 Elv34 Elv35 Elv36 Elv37 Elv38 Elv39 Elv40 Elv41 Elv42 Elv43 Elv44 Elv45 Elv46 Elv47
Elv48 Elv49 Elv50 Ehs1 Ehs2 Ehs3 Ehs4 Ehs5 Ehs6 F_x0 F_x1 F_x2 F_x3 F_y0 F_y1 F_y2 F_y3 N_x1 N_x2
N_x3 N_y1 N_y2 N_y3 K) as [F_hd1 [F_hs1 [F_hs6 [F_lv18 [F_lv43 [F_lv50 [N_hs6 [N_lv18 [N_lv43
[N_lv50 S_f]]]]]]]]]].
destruct (back hs1 hs6 lv18 lv43 lv50 rn1 rn2 rn3 rn4 rn5 rn6 rn7 rn8 rn9 rn10 rn11 rn12 rn13 rn14
rn15 rn16 rn17 rn18 rn19 rn20 rn21 rn22 rn23 rn24 rn25 rn26 rn27 rn28 rn29 rn30 rn31 rn32 rn33 rn34
rn35 rn36 rn37 rn38 rn39 rn40 rn41 rn42 gt1 gt3 gp1 gp2 gp3 gp4 gp5 gp6 gp7 gp8 gp9 gp10 gp11 gp12
gp13 gp14 gp15 gp16 gp17 gp18 gp19 gp20 gp21 gp22 gp23 gp24 gp25 gp26 gp27 gp28 gp29 gp30 gp31 gp32
gp34 gp37 gp38 gp39 gp40 gp41 gp42 gp43 gp44 gp45 gp46 gp47 gp48 gp49 gp50 gp51 gp52 gp53 gp54 gp55
gp56 gp57 gp58 gp59 gp60 gp61 gp62 gp63 gp64 gp65 gp66 gp67 gp68 gp70 gp73 gp74 gp75 gp76 gp77 gp78
gp79 gp80 gs1 gs2 gs3 gs4 gs5 gs6 gs7 gs8 gs9 gs10 gs11 gs12 gt2 gt4 gt5 gp33 gp35 gp36 gp69 gp71
gp72 Ern1 Ern2 Ern3 Ern4 Ern5 Ern6 Ern7 Ern8 Ern9 Ern10 Ern11 Ern12 Ern13 Ern14 Ern15 Ern16 Ern17
Ern18 Ern19 Ern20 Ern21 Ern22 Ern23 Ern24 Ern25 Ern26 Ern27 Ern28 Ern29 Ern30 Ern31 Ern32 Ern33
Ern34 Ern35 Ern36 Ern37 Ern38 Ern39 Ern40 Ern41 Ern42 Egt1 Egt2 Egt3 Egt4 Egt5 Egp1 Egp2 Egp3 Egp4
Egp5 Egp6 Egp7 Egp8 Egp9 Egp10 Egp11 Egp12 Egp13 Egp14 Egp15 Egp16 Egp17 Egp18 Egp19 Egp20 Egp21
Egp22 Egp23 Egp24 Egp25 Egp26 Egp27 Egp28 Egp29 Egp30 Egp31 Egp32 Egp33 Egp34 Egp35 Egp36 Egp37
Egp38 Egp39 Egp40 Egp41 Egp42 Egp43 Egp44 Egp45 Egp46 Egp47 Egp48 Egp49 Egp50 Egp51 Egp52 Egp53
Egp54 Egp55 Egp56 Egp57 Egp58 Egp59 Egp60 Egp61 Egp62 Egp63 Egp64 Egp65 Egp66 Egp67 Egp68 Egp69
Egp70 Egp71 Egp72 Egp73 Egp74 Egp75 Egp76 Egp77 Egp78 Egp79 Egp80 Egs1 Egs2 Egs3 Egs4 Egs5 Egs6 Egs7
Egs8 Egs9 Egs10 Egs11 Egs12 F_hs1 F_hs6 F_lv18 F_lv43 F_lv50 N_hs6 N_lv18 N_lv43 N_lv50) as [CA PA].
  rewrite Vx, Vy. cbn [xadd].
  exact (finish4 _ hd1 gs9 gs10 gs11 gs12 zu0 zu1 zu2 zu3 _ _ SPf F_hd1 S_f CA PA).
Qed.

(* One lane of upward_add_num_4 on all values: the listing from the heads to the selects on t. *)
Lemma add_num4_lane_ieee :
  forall
         (x0 x1 x2 x3 tt1 hd1 hd2 hd3 hd4 hd5 hd6 hd7 : float)
         (hd8 hd10 hd11 hd12 hd13 hd14 hd15 hd16 lv1 lv2 lv3 lv4 : float)
         (lv5 lv6 lv7 lv8 lv9 lv10 lv11 lv12 lv13 lv14 lv15 lv16 : float)
         (lv17 lv18 lv19 lv20 lv21 lv22 lv23 lv24 lv25 lv26 lv27 lv28 : float)
         (lv29 lv30 lv31 lv32 hs1 hs2 hs3 hs4 hs5 hs6 rn1 rn2 : float)
         (rn3 rn4 rn5 rn6 rn7 rn8 rn9 rn10 rn11 rn12 rn13 rn14 : float)
         (rn15 rn16 rn17 rn18 rn19 rn20 rn21 rn22 rn23 rn24 rn25 rn26 : float)
         (rn27 rn28 rn29 rn30 rn31 rn32 rn33 rn34 rn35 rn36 rn37 rn38 : float)
         (rn39 rn40 rn41 rn42 gt1 gt3 gp1 gp2 gp3 gp4 gp5 gp6 : float)
         (gp7 gp8 gp9 gp10 gp11 gp12 gp13 gp14 gp15 gp16 gp17 gp18 : float)
         (gp19 gp20 gp21 gp22 gp23 gp24 gp25 gp26 gp27 gp28 gp29 gp30 : float)
         (gp31 gp32 gp34 gp37 gp38 gp39 gp40 gp41 gp42 gp43 gp44 gp45 : float)
         (gp46 gp47 gp48 gp49 gp50 gp51 gp52 gp53 gp54 gp55 gp56 gp57 : float)
         (gp58 gp59 gp60 gp61 gp62 gp63 gp64 gp65 gp66 gp67 gp68 gp70 : float)
         (gp73 gp74 gp75 gp76 gp77 gp78 gp79 gp80 gs1 gs2 gs3 gs4 : float)
         (gs5 gs6 gs7 gs8 gs9 gs10 gs11 gs12 : float)
         (hd9 gt2 gt4 gt5 gp33 gp35 gp36 gp69 gp71 gp72 : bool)
         (gs13 gs14 gs15 gs16 sp2 cl1 cl4 cl5 cl6 nf4 zu0 zu1 zu2 zu3 : float)
         (gt6 sp1 cl2 cl3 nf3 : bool),
  hd1 = add_ru x0 tt1 ->
  hd2 = sub_ru x0 hd1 ->
  hd3 = add_ru hd2 tt1 ->
  hd4 = sub_ru tt1 hd1 ->
  hd5 = add_ru hd4 x0 ->
  hd6 = min_nl hd3 hd5 ->
  hd7 = fabs tt1 ->
  hd8 = fabs x0 ->
  hd9 = fle hd7 hd8 ->
  hd10 = (if hd9 then x0 else tt1) ->
  hd11 = (if hd9 then tt1 else x0) ->
  hd12 = sub_ru hd10 hd1 ->
  hd13 = sub_ru hd12 hd6 ->
  hd14 = add_ru hd11 hd13 ->
  hd15 = sub_ru hd13 hd14 ->
  hd16 = add_ru hd11 hd15 ->
  lv1 = min_nl hd6 x1 ->
  lv2 = max_nl hd6 x1 ->
  lv3 = add_ru lv1 lv2 ->
  lv4 = sub_ru lv1 lv3 ->
  lv5 = add_ru lv4 lv2 ->
  lv6 = min_nl hd14 x2 ->
  lv7 = max_nl hd14 x2 ->
  lv8 = add_ru lv6 lv7 ->
  lv9 = sub_ru lv6 lv8 ->
  lv10 = add_ru lv9 lv7 ->
  lv11 = min_nl lv8 lv5 ->
  lv12 = max_nl lv8 lv5 ->
  lv13 = add_ru lv11 lv12 ->
  lv14 = sub_ru lv11 lv13 ->
  lv15 = add_ru lv14 lv12 ->
  lv16 = min_nl hd16 x3 ->
  lv17 = max_nl hd16 x3 ->
  lv18 = add_ru lv16 lv17 ->
  lv19 = sub_ru lv16 lv18 ->
  lv20 = add_ru lv19 lv17 ->
  lv21 = min_nl lv18 lv10 ->
  lv22 = max_nl lv18 lv10 ->
  lv23 = add_ru lv21 lv22 ->
  lv24 = sub_ru lv21 lv23 ->
  lv25 = add_ru lv24 lv22 ->
  lv26 = min_nl lv23 lv15 ->
  lv27 = max_nl lv23 lv15 ->
  lv28 = add_ru lv26 lv27 ->
  lv29 = sub_ru lv26 lv28 ->
  lv30 = add_ru lv29 lv27 ->
  lv31 = add_ru lv20 lv25 ->
  lv32 = add_ru lv31 lv30 ->
  hs1 = add_ru hd1 lv3 ->
  hs2 = sub_ru hd1 hs1 ->
  hs3 = add_ru hs2 lv3 ->
  hs4 = sub_ru lv3 hs1 ->
  hs5 = add_ru hs4 hd1 ->
  hs6 = min_nl hs3 hs5 ->
  rn1 = min_nl lv28 lv32 ->
  rn2 = max_nl lv28 lv32 ->
  rn3 = add_ru rn1 rn2 ->
  rn4 = sub_ru rn1 rn3 ->
  rn5 = add_ru rn4 rn2 ->
  rn6 = min_nl lv13 rn3 ->
  rn7 = max_nl lv13 rn3 ->
  rn8 = add_ru rn6 rn7 ->
  rn9 = sub_ru rn6 rn8 ->
  rn10 = add_ru rn9 rn7 ->
  rn11 = min_nl hs6 rn8 ->
  rn12 = max_nl hs6 rn8 ->
  rn13 = add_ru rn11 rn12 ->
  rn14 = sub_ru rn11 rn13 ->
  rn15 = add_ru rn14 rn12 ->
  rn16 = add_ru hs1 rn13 ->
  rn17 = sub_ru hs1 rn16 ->
  rn18 = add_ru rn17 rn13 ->
  rn19 = sub_ru rn13 rn16 ->
  rn20 = add_ru rn19 hs1 ->
  rn21 = min_nl rn18 rn20 ->
  rn22 = min_nl rn10 rn5 ->
  rn23 = max_nl rn10 rn5 ->
  rn24 = add_ru rn22 rn23 ->
  rn25 = sub_ru rn22 rn24 ->
  rn26 = add_ru rn25 rn23 ->
  rn27 = min_nl rn15 rn24 ->
  rn28 = max_nl rn15 rn24 ->
  rn29 = add_ru rn27 rn28 ->
  rn30 = sub_ru rn27 rn29 ->
  rn31 = add_ru rn30 rn28 ->
  rn32 = min_nl rn21 rn29 ->
  rn33 = max_nl rn21 rn29 ->
  rn34 = add_ru rn32 rn33 ->
  rn35 = sub_ru rn32 rn34 ->
  rn36 = add_ru rn35 rn33 ->
  rn37 = add_ru rn26 rn31 ->
  rn38 = min_nl rn36 rn37 ->
  rn39 = max_nl rn36 rn37 ->
  rn40 = add_ru rn38 rn39 ->
  rn41 = sub_ru rn38 rn40 ->
  rn42 = add_ru rn41 rn39 ->
  gt1 = add_ru rn16 rn34 ->
  gt2 = feq gt1 rn16 ->
  gt3 = add_ru rn34 rn40 ->
  gt4 = feq gt3 rn34 ->
  gt5 = andb gt2 gt4 ->
  gp1 = min_nl rn40 rn42 ->
  gp2 = max_nl rn40 rn42 ->
  gp3 = add_ru gp1 gp2 ->
  gp4 = sub_ru gp1 gp3 ->
  gp5 = add_ru gp4 gp2 ->
  gp6 = min_nl rn34 gp3 ->
  gp7 = max_nl rn34 gp3 ->
  gp8 = add_ru gp6 gp7 ->
  gp9 = sub_ru gp6 gp8 ->
  gp10 = add_ru gp9 gp7 ->
  gp11 = add_ru rn16 gp8 ->
  gp12 = sub_ru rn16 gp11 ->
  gp13 = add_ru gp12 gp8 ->
  gp14 = sub_ru gp8 gp11 ->
  gp15 = add_ru gp14 rn16 ->
  gp16 = min_nl gp13 gp15 ->
  gp17 = min_nl gp10 gp5 ->
  gp18 = max_nl gp10 gp5 ->
  gp19 = add_ru gp17 gp18 ->
  gp20 = sub_ru gp17 gp19 ->
  gp21 = add_ru gp20 gp18 ->
  gp22 = min_nl gp16 gp19 ->
  gp23 = max_nl gp16 gp19 ->
  gp24 = add_ru gp22 gp23 ->
  gp25 = sub_ru gp22 gp24 ->
  gp26 = add_ru gp25 gp23 ->
  gp27 = min_nl gp26 gp21 ->
  gp28 = max_nl gp26 gp21 ->
  gp29 = add_ru gp27 gp28 ->
  gp30 = sub_ru gp27 gp29 ->
  gp31 = add_ru gp30 gp28 ->
  gp32 = add_ru gp11 gp24 ->
  gp33 = feq gp32 gp11 ->
  gp34 = add_ru gp24 gp29 ->
  gp35 = feq gp34 gp24 ->
  gp36 = andb gp33 gp35 ->
  gp37 = min_nl gp29 gp31 ->
  gp38 = max_nl gp29 gp31 ->
  gp39 = add_ru gp37 gp38 ->
  gp40 = sub_ru gp37 gp39 ->
  gp41 = add_ru gp40 gp38 ->
  gp42 = min_nl gp24 gp39 ->
  gp43 = max_nl gp24 gp39 ->
  gp44 = add_ru gp42 gp43 ->
  gp45 = sub_ru gp42 gp44 ->
  gp46 = add_ru gp45 gp43 ->
  gp47 = add_ru gp11 gp44 ->
  gp48 = sub_ru gp11 gp47 ->
  gp49 = add_ru gp48 gp44 ->
  gp50 = sub_ru gp44 gp47 ->
  gp51 = add_ru gp50 gp11 ->
  gp52 = min_nl gp49 gp51 ->
  gp53 = min_nl gp46 gp41 ->
  gp54 = max_nl gp46 gp41 ->
  gp55 = add_ru gp53 gp54 ->
  gp56 = sub_ru gp53 gp55 ->
  gp57 = add_ru gp56 gp54 ->
  gp58 = min_nl gp52 gp55 ->
  gp59 = max_nl gp52 gp55 ->
  gp60 = add_ru gp58 gp59 ->
  gp61 = sub_ru gp58 gp60 ->
  gp62 = add_ru gp61 gp59 ->
  gp63 = min_nl gp62 gp57 ->
  gp64 = max_nl gp62 gp57 ->
  gp65 = add_ru gp63 gp64 ->
  gp66 = sub_ru gp63 gp65 ->
  gp67 = add_ru gp66 gp64 ->
  gp68 = add_ru gp47 gp60 ->
  gp69 = feq gp68 gp47 ->
  gp70 = add_ru gp60 gp65 ->
  gp71 = feq gp70 gp60 ->
  gp72 = andb gp69 gp71 ->
  gp73 = add_ru gp67 gp65 ->
  gp74 = add_ru gp73 gp60 ->
  gp75 = add_ru gp47 gp74 ->
  gp76 = sub_ru gp47 gp75 ->
  gp77 = add_ru gp76 gp74 ->
  gp78 = sub_ru gp74 gp75 ->
  gp79 = add_ru gp78 gp47 ->
  gp80 = min_nl gp77 gp79 ->
  gs1 = (if gp72 then gp47 else gp75) ->
  gs2 = (if gp72 then gp60 else gp80) ->
  gs3 = (if gp72 then gp65 else pzero) ->
  gs4 = (if gp72 then gp67 else pzero) ->
  gs5 = (if gp36 then gp11 else gs1) ->
  gs6 = (if gp36 then gp24 else gs2) ->
  gs7 = (if gp36 then gp29 else gs3) ->
  gs8 = (if gp36 then gp31 else gs4) ->
  gs9 = (if gt5 then rn16 else gs5) ->
  gs10 = (if gt5 then rn34 else gs6) ->
  gs11 = (if gt5 then rn40 else gs7) ->
  gs12 = (if gt5 then rn42 else gs8) ->
  (gt6 = true -> gt5 = true) ->
  gs13 = (if gt6 then rn16 else gs9) ->
  gs14 = (if gt6 then rn34 else gs10) ->
  gs15 = (if gt6 then rn40 else gs11) ->
  gs16 = (if gt6 then rn42 else gs12) ->
  sp1 = feq hd1 pinf ->
  sp2 = (if sp1 then pinf else gs13) ->
  cl1 = fabs sp2 ->
  cl2 = flt cl1 cmax ->
  cl3 = negb cl2 ->
  cl4 = (if cl3 then pzero else gs14) ->
  cl5 = (if cl3 then pzero else gs15) ->
  cl6 = (if cl3 then pzero else gs16) ->
  nf4 = add_ru x0 pinf ->
  zu0 = (if nf3 then nf4 else sp2) ->
  zu1 = (if nf3 then pzero else cl4) ->
  zu2 = (if nf3 then pzero else cl5) ->
  zu3 = (if nf3 then pzero else cl6) ->
  (nan x0 -> nan zu0 /\ zero zu1 /\ zero zu2 /\ zero zu3) /\
  (nf3 = true -> upward_bound_k [x0; x1; x2; x3] -> zu0 = pinf /\ zero zu1 /\ zero zu2 /\ zero zu3) /\
  (nf3 = false -> finite tt1 -> upward_bound_k [x0; x1; x2; x3] ->
   upward_bound_k [zu0; zu1; zu2; zu3] /\
   xle (xadd (xval_k [x0; x1; x2; x3]) (xval tt1)) (xval_k [zu0; zu1; zu2; zu3]) = true).
Proof.
intros x0 x1 x2 x3 tt1 hd1 hd2 hd3 hd4 hd5 hd6 hd7 hd8 hd10 hd11 hd12 hd13 hd14 hd15 hd16 lv1 lv2
lv3 lv4 lv5 lv6 lv7 lv8 lv9 lv10 lv11 lv12 lv13 lv14 lv15 lv16 lv17 lv18 lv19 lv20 lv21 lv22 lv23
lv24 lv25 lv26 lv27 lv28 lv29 lv30 lv31 lv32 hs1 hs2 hs3 hs4 hs5 hs6 rn1 rn2 rn3 rn4 rn5 rn6 rn7 rn8
rn9 rn10 rn11 rn12 rn13 rn14 rn15 rn16 rn17 rn18 rn19 rn20 rn21 rn22 rn23 rn24 rn25 rn26 rn27 rn28
rn29 rn30 rn31 rn32 rn33 rn34 rn35 rn36 rn37 rn38 rn39 rn40 rn41 rn42 gt1 gt3 gp1 gp2 gp3 gp4 gp5
gp6 gp7 gp8 gp9 gp10 gp11 gp12 gp13 gp14 gp15 gp16 gp17 gp18 gp19 gp20 gp21 gp22 gp23 gp24 gp25 gp26
gp27 gp28 gp29 gp30 gp31 gp32 gp34 gp37 gp38 gp39 gp40 gp41 gp42 gp43 gp44 gp45 gp46 gp47 gp48 gp49
gp50 gp51 gp52 gp53 gp54 gp55 gp56 gp57 gp58 gp59 gp60 gp61 gp62 gp63 gp64 gp65 gp66 gp67 gp68 gp70
gp73 gp74 gp75 gp76 gp77 gp78 gp79 gp80 gs1 gs2 gs3 gs4 gs5 gs6 gs7 gs8 gs9 gs10 gs11 gs12 hd9 gt2
gt4 gt5 gp33 gp35 gp36 gp69 gp71 gp72 gs13 gs14 gs15 gs16 sp2 cl1 cl4 cl5 cl6 nf4 zu0 zu1 zu2 zu3
gt6 sp1 cl2 cl3 nf3 Ehd1 Ehd2 Ehd3 Ehd4 Ehd5 Ehd6 Ehd7 Ehd8 Ehd9 Ehd10 Ehd11 Ehd12 Ehd13 Ehd14 Ehd15
Ehd16 Elv1 Elv2 Elv3 Elv4 Elv5 Elv6 Elv7 Elv8 Elv9 Elv10 Elv11 Elv12 Elv13 Elv14 Elv15 Elv16 Elv17
Elv18 Elv19 Elv20 Elv21 Elv22 Elv23 Elv24 Elv25 Elv26 Elv27 Elv28 Elv29 Elv30 Elv31 Elv32 Ehs1 Ehs2
Ehs3 Ehs4 Ehs5 Ehs6 Ern1 Ern2 Ern3 Ern4 Ern5 Ern6 Ern7 Ern8 Ern9 Ern10 Ern11 Ern12 Ern13 Ern14 Ern15
Ern16 Ern17 Ern18 Ern19 Ern20 Ern21 Ern22 Ern23 Ern24 Ern25 Ern26 Ern27 Ern28 Ern29 Ern30 Ern31
Ern32 Ern33 Ern34 Ern35 Ern36 Ern37 Ern38 Ern39 Ern40 Ern41 Ern42 Egt1 Egt2 Egt3 Egt4 Egt5 Egp1 Egp2
Egp3 Egp4 Egp5 Egp6 Egp7 Egp8 Egp9 Egp10 Egp11 Egp12 Egp13 Egp14 Egp15 Egp16 Egp17 Egp18 Egp19 Egp20
Egp21 Egp22 Egp23 Egp24 Egp25 Egp26 Egp27 Egp28 Egp29 Egp30 Egp31 Egp32 Egp33 Egp34 Egp35 Egp36
Egp37 Egp38 Egp39 Egp40 Egp41 Egp42 Egp43 Egp44 Egp45 Egp46 Egp47 Egp48 Egp49 Egp50 Egp51 Egp52
Egp53 Egp54 Egp55 Egp56 Egp57 Egp58 Egp59 Egp60 Egp61 Egp62 Egp63 Egp64 Egp65 Egp66 Egp67 Egp68
Egp69 Egp70 Egp71 Egp72 Egp73 Egp74 Egp75 Egp76 Egp77 Egp78 Egp79 Egp80 Egs1 Egs2 Egs3 Egs4 Egs5
Egs6 Egs7 Egs8 Egs9 Egs10 Egs11 Egs12 H6 Egs13 Egs14 Egs15 Egs16 Esp1 Esp2 Ecl1 Ecl2 Ecl3 Ecl4 Ecl5
Ecl6 Enf4 Ezu0 Ezu1 Ezu2 Ezu3.
rewrite (sel6 _ _ _ _ _ _ H6 Egs9 Egs13) in Esp2.
rewrite (sel6 _ _ _ _ _ _ H6 Egs10 Egs14) in Ecl4.
rewrite (sel6 _ _ _ _ _ _ H6 Egs11 Egs15) in Ecl5.
rewrite (sel6 _ _ _ _ _ _ H6 Egs12 Egs16) in Ecl6.
destruct (specials4 hd1 gs9 gs10 gs11 gs12 sp2 cl1 cl4 cl5 cl6 sp1 cl2 cl3
           Esp1 Esp2 Ecl1 Ecl2 Ecl3 Ecl4 Ecl5 Ecl6) as [SPi [SPn SPf]].
assert (Zp : zero pzero) by (exists false; reflexivity).
split; [|split].
- intros N. destruct nf3; subst zu0 zu1 zu2 zu3.
  + split; [rewrite Enf4; apply add_ru_nan_l; exact N|]. split; [exact Zp|]. split; exact Zp.
  + assert (N1 : nan hd1) by (rewrite Ehd1; apply add_ru_nan_l; exact N).
    assert (N2 : nan hs1) by (rewrite Ehs1; apply add_ru_nan_l; exact N1).
    exact (SPn N1 (back_nan hs1 rn13 rn16 gp8 gp11 gp44 gp47 gp74 gp75 gs1 gs5 gs9 gt5 gp36 gp72
                    Ern16 Egp11 Egp47 Egp75 Egs1 Egs5 Egs9 N2)).
- intros B3 Bx. subst nf3 zu0 zu1 zu2 zu3.
  split; [|split; [exact Zp|split; exact Zp]].
  rewrite Enf4. apply add_ru_pinf_r; [reflexivity|exact (bound_k_not_nan _ _ Bx)
    |exact (bound_k_not_ninf _ _ Bx)].
- intros B3 Ft Bx. subst nf3 zu0 zu1 zu2 zu3.
  assert (NN := bound_num_xadd_not_nan _ _ tt1 Bx Ft).
  assert (Pinf := fun E => pinf4 _ sp2 cl4 cl5 cl6 NN (SPi E)).
  destruct (upward_bound_k_cases x0 [x1; x2; x3] Bx) as [[Px [Vx _]]|[Ex [_ [Vx _]]]].
  2:{ apply Pinf. rewrite Ehd1. apply add_ru_pinf_l; [exact Ex|exact (fin_not_nan _ Ft)
      |exact (fin_not_ninf _ Ft)]. }
  destruct (upper_exp_4 x0 x1 x2 x3 Px) as [F_x0 [F_x1 [F_x2 [F_x3 [N_x1 [N_x2 N_x3]]]]]].
  assert (F_tt1 := Ft).
  destruct (Rle_or_lt (val x0 + val tt1) Om) as [K|K].
  2:{ apply Pinf. rewrite Ehd1. exact (add_ru_over x0 tt1 F_x0 F_tt1 K). }
destruct (front_num x0 x1 x2 x3 tt1 hd1 hd2 hd3 hd4 hd5 hd6 hd7 hd8 hd10 hd11 hd12 hd13 hd14 hd15
hd16 lv1 lv2 lv3 lv4 lv5 lv6 lv7 lv8 lv9 lv10 lv11 lv12 lv13 lv14 lv15 lv16 lv17 lv18 lv19 lv20 lv21
lv22 lv23 lv24 lv25 lv26 lv27 lv28 lv29 lv30 lv31 lv32 hs1 hs2 hs3 hs4 hs5 hs6 hd9 Ehd1 Ehd2 Ehd3
Ehd4 Ehd5 Ehd6 Ehd7 Ehd8 Ehd9 Ehd10 Ehd11 Ehd12 Ehd13 Ehd14 Ehd15 Ehd16 Elv1 Elv2 Elv3 Elv4 Elv5
Elv6 Elv7 Elv8 Elv9 Elv10 Elv11 Elv12 Elv13 Elv14 Elv15 Elv16 Elv17 Elv18 Elv19 Elv20 Elv21 Elv22
Elv23 Elv24 Elv25 Elv26 Elv27 Elv28 Elv29 Elv30 Elv31 Elv32 Ehs1 Ehs2 Ehs3 Ehs4 Ehs5 Ehs6 F_x0 F_x1
F_x2 F_x3 F_tt1 N_x1 N_x2 N_x3 K) as [F_hd1 [F_hs1 [F_hs6 [F_lv13 [F_lv28 [F_lv32 [N_hs6 [N_lv13
[N_lv28 [N_lv32 S_f]]]]]]]]]].
destruct (back hs1 hs6 lv13 lv28 lv32 rn1 rn2 rn3 rn4 rn5 rn6 rn7 rn8 rn9 rn10 rn11 rn12 rn13 rn14
rn15 rn16 rn17 rn18 rn19 rn20 rn21 rn22 rn23 rn24 rn25 rn26 rn27 rn28 rn29 rn30 rn31 rn32 rn33 rn34
rn35 rn36 rn37 rn38 rn39 rn40 rn41 rn42 gt1 gt3 gp1 gp2 gp3 gp4 gp5 gp6 gp7 gp8 gp9 gp10 gp11 gp12
gp13 gp14 gp15 gp16 gp17 gp18 gp19 gp20 gp21 gp22 gp23 gp24 gp25 gp26 gp27 gp28 gp29 gp30 gp31 gp32
gp34 gp37 gp38 gp39 gp40 gp41 gp42 gp43 gp44 gp45 gp46 gp47 gp48 gp49 gp50 gp51 gp52 gp53 gp54 gp55
gp56 gp57 gp58 gp59 gp60 gp61 gp62 gp63 gp64 gp65 gp66 gp67 gp68 gp70 gp73 gp74 gp75 gp76 gp77 gp78
gp79 gp80 gs1 gs2 gs3 gs4 gs5 gs6 gs7 gs8 gs9 gs10 gs11 gs12 gt2 gt4 gt5 gp33 gp35 gp36 gp69 gp71
gp72 Ern1 Ern2 Ern3 Ern4 Ern5 Ern6 Ern7 Ern8 Ern9 Ern10 Ern11 Ern12 Ern13 Ern14 Ern15 Ern16 Ern17
Ern18 Ern19 Ern20 Ern21 Ern22 Ern23 Ern24 Ern25 Ern26 Ern27 Ern28 Ern29 Ern30 Ern31 Ern32 Ern33
Ern34 Ern35 Ern36 Ern37 Ern38 Ern39 Ern40 Ern41 Ern42 Egt1 Egt2 Egt3 Egt4 Egt5 Egp1 Egp2 Egp3 Egp4
Egp5 Egp6 Egp7 Egp8 Egp9 Egp10 Egp11 Egp12 Egp13 Egp14 Egp15 Egp16 Egp17 Egp18 Egp19 Egp20 Egp21
Egp22 Egp23 Egp24 Egp25 Egp26 Egp27 Egp28 Egp29 Egp30 Egp31 Egp32 Egp33 Egp34 Egp35 Egp36 Egp37
Egp38 Egp39 Egp40 Egp41 Egp42 Egp43 Egp44 Egp45 Egp46 Egp47 Egp48 Egp49 Egp50 Egp51 Egp52 Egp53
Egp54 Egp55 Egp56 Egp57 Egp58 Egp59 Egp60 Egp61 Egp62 Egp63 Egp64 Egp65 Egp66 Egp67 Egp68 Egp69
Egp70 Egp71 Egp72 Egp73 Egp74 Egp75 Egp76 Egp77 Egp78 Egp79 Egp80 Egs1 Egs2 Egs3 Egs4 Egs5 Egs6 Egs7
Egs8 Egs9 Egs10 Egs11 Egs12 F_hs1 F_hs6 F_lv13 F_lv28 F_lv32 N_hs6 N_lv13 N_lv28 N_lv32) as [CA PA].
  rewrite Vx, (fin_xval tt1 Ft). cbn [xadd].
  exact (finish4 _ hd1 gs9 gs10 gs11 gs12 sp2 cl4 cl5 cl6 _ _ SPf F_hd1 S_f CA PA).
Qed.

End Lane.
