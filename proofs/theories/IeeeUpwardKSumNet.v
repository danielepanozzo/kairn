(* The network of the sum of the round-up interval of k limbs (UpwardKModel.v), proved in the IEEE
   model for EVERY k >= 2, by induction on the lists (docs/developer/design/upward-k.md, "Every
   number of limbs"); IeeeUpwardKSum.v proves the kernels from it.

   The argument is the direct argument of the four-limb sums (proofs/theories/IeeeUpward4SumLane.v,
   docs/developer/design/upward-k.md, "The sums: a direct argument on all values"), with its
   invariant made explicit and carried by induction instead of walked statement by statement:

     a list of floats is a CANDIDATE above S when every limb is finite, every limb after the head
     is at most 0, the sum of the limbs is at least S, and its last pair (a, b) is normalized,
     RU(a + b) = a, whenever a > -Omega (last_ok).

   Every block of the networks (IeeeUpward4SumSteps.v: ts_w, fts_w, addn_block, test_pair,
   specials_k, which do not depend on k) keeps its outputs finite, its later outputs at most 0,
   and moves the total up; the cascade of the heads is proved here for any length (casc_ok); the
   levels (gather_ok), the renormalization (renorm_np_ok, renorm_ts_ok) and the guard (guard_ok)
   by induction on the lists or on k. The guard returns a candidate whose pairs are all
   normalized when its head is above -Omega: those it tested by the IEEE test (test_pair: a test
   passed with a head above -Omega is clean), the last one by construction. The specials then
   give an upward_bound_k above the exact sum (specials_k). Nothing depends on the precision. *)
From Stdlib Require Import Reals ZArith List Bool Lia Lra.
From Flocq Require Import Core Binary Sterbenz.
From Kairn Require Import IeeeVocabulary IeeeExt IeeeDirected IeeeInterval1 IeeeIntervalVocabulary.
From Kairn Require Import IeeeUpwardVocabulary IeeeUpwardVocabulary2 IeeeUpwardVocabularyK.
From Kairn Require Import IeeeUpwardMax IeeeUpwardOps.
From Kairn Require IeeeOperations IeeeUpwardOperations IeeeUpwardOps2 Upward2RealSum.
From Kairn Require IeeeUpwardKFacts IeeeUpward4SumSteps IeeeUpward4Glue.
From Kairn.Gen Require UpwardKModel.
Import ListNotations.
Open Scope R_scope.

Section IeeeUpwardKSumNet.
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

Notation emin := (3 - emax - prec)%Z.
Notation fexp := (FLT_exp emin prec).
Notation format := (generic_format radix2 fexp).
Notation RUf := (round radix2 fexp Zceil).
Notation Om := (omega prec emax).
Notation U := (bpow radix2 (emax - prec)).
Notation T := (bpow radix2 emax).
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

(* The generic definitions on this section's operations. *)
Local Notation two_sum := (UpwardKModel.two_sum prec emax nan_plus nan_minus min_nl).
Local Notation two_sum_nonpos := (UpwardKModel.two_sum_nonpos prec emax nan_plus nan_minus min_nl max_nl).
Local Notation rusum_from := (UpwardKModel.rusum_from prec emax nan_plus).
Local Notation rusum_left := (UpwardKModel.rusum_left prec emax nan_plus).
Local Notation rusum_bottom := (UpwardKModel.rusum_bottom prec emax nan_plus).
Local Notation casc := (UpwardKModel.casc prec emax nan_plus nan_minus).
Local Notation heads := (UpwardKModel.heads prec emax nan_plus nan_minus nan_abs min_nl).
Local Notation tsn_from := (UpwardKModel.tsn_from prec emax nan_plus nan_minus min_nl max_nl).
Local Notation gather := (UpwardKModel.gather prec emax nan_plus nan_minus min_nl max_nl).
Local Notation zipw := (@UpwardKModel.zipw prec emax).
Local Notation vsum := (UpwardKModel.vsum prec emax nan_plus nan_minus min_nl max_nl).
Local Notation renorm := (UpwardKModel.renorm prec emax nan_plus nan_minus min_nl max_nl).
Local Notation add_k_heads := (UpwardKModel.add_k_heads prec emax nan_plus nan_minus nan_abs min_nl max_nl).
Local Notation test := (UpwardKModel.test prec emax nan_plus).
Local Notation fallback_two := (UpwardKModel.fallback_two prec emax nan_plus nan_minus min_nl).
Local Notation safe_n := (UpwardKModel.safe_n prec emax nan_plus nan_minus min_nl max_nl).
Local Notation guard := (UpwardKModel.guard prec emax nan_plus nan_minus min_nl max_nl).
Local Notation clamp := (UpwardKModel.clamp prec emax nan_abs).
Local Notation specials_sum := (UpwardKModel.specials_sum prec emax nan_abs).
Local Notation add_lane := (UpwardKModel.add_lane prec emax nan_plus nan_minus nan_abs min_nl max_nl).
Local Notation upward_add_k := (UpwardKModel.upward_add_k prec emax nan_plus nan_minus nan_abs min_nl max_nl).

(* The blocks of the four-limb sums, which hold for every k. *)
Local Notation ts_w := (IeeeUpward4SumSteps.ts_w prec emax nan_plus nan_minus nan_abs min_nl max_nl min_ok max_ok).
Local Notation ts_block := (IeeeUpward4SumSteps.ts_block prec emax nan_plus nan_minus nan_abs min_nl max_nl min_ok max_ok).
Local Notation fts_w := (IeeeUpward4SumSteps.fts_w prec emax nan_plus nan_minus nan_abs min_nl max_nl min_ok max_ok).
Local Notation addn_block :=
  (IeeeUpward4SumSteps.addn_block prec emax nan_plus nan_minus nan_abs min_nl max_nl min_ok max_ok).
Local Notation test_pair :=
  (IeeeUpward4SumSteps.test_pair prec emax nan_plus nan_minus nan_abs min_nl max_nl min_ok max_ok).
Local Notation specials_k :=
  (IeeeUpward4SumSteps.specials_k prec emax nan_plus nan_minus nan_abs min_nl max_nl min_ok max_ok).
Local Notation usub := (IeeeUpward4SumSteps.usub prec emax nan_plus nan_minus nan_abs min_nl max_nl min_ok max_ok).
Local Notation uadd := (IeeeUpward4SumSteps.uadd prec emax nan_plus nan_minus nan_abs min_nl max_nl min_ok max_ok).
Local Notation val_fmt := (IeeeUpward4SumSteps.val_fmt prec emax nan_plus nan_minus nan_abs min_nl max_nl min_ok max_ok).
Local Notation val_Om := (IeeeUpward4SumSteps.val_Om prec emax nan_plus nan_minus nan_abs min_nl max_nl min_ok max_ok).
Local Notation Om_pos := (IeeeUpward4SumSteps.Om_pos prec emax nan_plus nan_minus nan_abs min_nl max_nl min_ok max_ok).
Local Notation Om_U := (IeeeUpward4SumSteps.Om_U prec emax nan_plus nan_minus nan_abs min_nl max_nl min_ok max_ok).
Local Notation U_pos := (IeeeUpward4SumSteps.U_pos prec emax nan_plus nan_minus nan_abs min_nl max_nl min_ok max_ok).
Local Notation U_le_half := (IeeeUpward4SumSteps.U_le_half prec emax nan_plus nan_minus nan_abs min_nl max_nl min_ok max_ok).
Local Notation format_Om := (IeeeUpward4SumSteps.format_Om prec emax nan_plus nan_minus nan_abs min_nl max_nl min_ok max_ok).
Local Notation format_mOm := (IeeeUpward4SumSteps.format_mOm prec emax nan_plus nan_minus nan_abs min_nl max_nl min_ok max_ok).
Local Notation fmt_lt_T := (IeeeUpward4SumSteps.fmt_lt_T prec emax nan_plus nan_minus nan_abs min_nl max_nl min_ok max_ok).
Local Notation ru_lt := (IeeeUpward4SumSteps.ru_lt prec emax nan_plus nan_minus nan_abs min_nl max_nl min_ok max_ok).
Local Notation ru_pairs := (IeeeUpward4SumSteps.ru_pairs prec emax).

(** * Lists *)

Definition fins (l : list float) : Prop := Forall (fun a => finite a) l.
Definition nps (l : list float) : Prop := Forall (fun a => val a <= 0) l.

Lemma vk_cons : forall (a : float) l, val_k (a :: l) = val a + val_k l.
Proof. reflexivity. Qed.

Lemma vk_nil : val_k (@nil float) = 0.
Proof. reflexivity. Qed.

Lemma vk_app : forall l1 l2 : list float, val_k (l1 ++ l2) = val_k l1 + val_k l2.
Proof. induction l1 as [|a l1 IH]; intros l2; cbn [app]; rewrite ?vk_cons, ?IH, ?vk_nil; ring. Qed.

Lemma pzero_fin : finite pzero.
Proof. reflexivity. Qed.

Lemma pzero_val : val pzero = 0.
Proof. reflexivity. Qed.

Lemma pzero_zero : zero pzero.
Proof. exists false. reflexivity. Qed.

Lemma vk_zeros : forall n, val_k (repeat pzero n) = 0.
Proof. induction n as [|n IH]; [reflexivity|]. cbn [repeat]. rewrite vk_cons, IH, pzero_val. ring. Qed.

Lemma fins_zeros : forall n, fins (repeat pzero n).
Proof. induction n; constructor; [exact pzero_fin|assumption]. Qed.

Lemma nps_zeros : forall n, nps (repeat pzero n).
Proof. induction n; constructor; [rewrite pzero_val; lra|assumption]. Qed.

Lemma fins_app : forall l1 l2, fins l1 -> fins l2 -> fins (l1 ++ l2).
Proof. intros. apply Forall_app. now split. Qed.

Lemma nps_app : forall l1 l2, nps l1 -> nps l2 -> nps (l1 ++ l2).
Proof. intros. apply Forall_app. now split. Qed.

Lemma vk_nonpos : forall l, nps l -> val_k l <= 0.
Proof.
induction l as [|a l IH]; intros N; [rewrite vk_nil; lra|].
inversion N as [|? ? Na Nl]; subst. rewrite vk_cons. specialize (IH Nl). lra.
Qed.

(* The last pair of a list, normalized when its first limb is above -Omega. *)
Fixpoint last_ok (z : list float) : Prop :=
  match z with
  | [a; b] => - Om < val a -> RUf (val a + val b) = val a
  | _ :: t => last_ok t
  | [] => True
  end.

Lemma last_ok_cons : forall (a b c : float) t, last_ok (b :: c :: t) -> last_ok (a :: b :: c :: t).
Proof. intros a b c t H. exact H. Qed.

Lemma RU_fmt_id : forall a : float, RUf (val a + val pzero) = val a.
Proof.
intros a. rewrite pzero_val, Rplus_0_r. apply (Upward2RealSum.RU_id emin prec). apply val_fmt.
Qed.

Lemma last_ok_zeros : forall (a : float) n, last_ok (a :: repeat pzero n).
Proof.
intros a n. revert a. induction n as [|n IH]; intros a; [exact I|].
destruct n as [|n]; [intros _; apply RU_fmt_id|]. cbn [repeat]. apply last_ok_cons.
exact (IH pzero).
Qed.

Lemma ru_pairs_zeros : forall (a : float) n, ru_pairs (a :: repeat pzero n).
Proof.
intros a n. revert a. induction n as [|n IH]; intros a; [exact I|].
cbn [repeat]. split; [apply RU_fmt_id|]. exact (IH pzero).
Qed.

(** * The blocks on the generic definitions *)

Lemma ts_ok : forall a b s e : float, two_sum a b = (s, e) ->
  finite a -> finite b -> val a + val b <= Om ->
  finite s /\ finite e /\ val e <= 0 /\ val a + val b <= val s + val e /\ val s <= Om /\
  (val b <= 0 -> val s <= val a) /\ (- Om < val s -> RUf (val s + val e) = val s) /\
  s = add_ru a b.
Proof.
intros a b s e E Fa Fb K. unfold UpwardKModel.two_sum in E. injection E as Es Ee.
rewrite Es in Ee.
destruct (ts_w a b s _ _ _ _ e (eq_sym Es) eq_refl eq_refl eq_refl eq_refl (eq_sym Ee) Fa Fb K)
  as [Fs [Fe [Ne [L [M [H C]]]]]].
repeat (split; [assumption|]). now symmetry.
Qed.

Lemma fts_ok : forall a b s e : float, two_sum_nonpos a b = (s, e) ->
  finite a -> finite b -> val a <= 0 -> val b <= 0 ->
  finite s /\ finite e /\ val s <= 0 /\ val e <= 0 /\ val a + val b <= val s + val e /\
  (- Om < val s -> RUf (val s + val e) = val s).
Proof.
intros a b s e E Fa Fb Na Nb. unfold UpwardKModel.two_sum_nonpos, UpwardKModel.fast_two_sum in E.
injection E as Es Ee. rewrite Es in Ee.
exact (fts_w a b _ _ s _ e eq_refl eq_refl (eq_sym Es) eq_refl (eq_sym Ee) Fa Fb Na Nb).
Qed.

Lemma ts_head : forall a b, fst (two_sum a b) = add_ru a b.
Proof. reflexivity. Qed.

(** * Sums rounded up of a list of numbers at most 0 *)

Lemma rusum_from_ok : forall l acc, finite acc -> val acc <= 0 -> fins l -> nps l ->
  finite (rusum_from acc l) /\ val (rusum_from acc l) <= 0 /\ val acc + val_k l <= val (rusum_from acc l).
Proof.
induction l as [|t l IH]; intros acc Fa Na Fl Nl.
- cbn [UpwardKModel.rusum_from]. rewrite vk_nil. repeat split; try assumption; lra.
- inversion Fl as [|? ? Ft Fl']; subst. inversion Nl as [|? ? Nt Nl']; subst.
  cbn [UpwardKModel.rusum_from].
  destruct (addn_block (add_ru acc t) acc t eq_refl Fa Ft Na Nt) as [Fv [Nv [Lv _]]].
  destruct (IH _ Fv Nv Fl' Nl') as [F [N L]]. rewrite vk_cons.
  repeat split; try assumption; lra.
Qed.

Lemma rusum_left_ok : forall l, fins l -> nps l ->
  finite (rusum_left l) /\ val (rusum_left l) <= 0 /\ val_k l <= val (rusum_left l).
Proof.
intros [|a l] Fl Nl.
- cbn [UpwardKModel.rusum_left]. rewrite vk_nil, pzero_val. split; [exact pzero_fin|split; lra].
- inversion Fl as [|? ? Fa Fl']; subst. inversion Nl as [|? ? Na Nl']; subst.
  cbn [UpwardKModel.rusum_left]. rewrite vk_cons. exact (rusum_from_ok l a Fa Na Fl' Nl').
Qed.

Lemma rusum_bottom_ok : forall l, fins l -> nps l ->
  finite (rusum_bottom l) /\ val (rusum_bottom l) <= 0 /\ val_k l <= val (rusum_bottom l).
Proof.
induction l as [|a l IH]; intros Fl Nl.
- cbn [UpwardKModel.rusum_bottom]. rewrite vk_nil, pzero_val. split; [exact pzero_fin|split; lra].
- inversion Fl as [|? ? Fa Fl']; subst. inversion Nl as [|? ? Na Nl']; subst.
  destruct l as [|b l'].
  + cbn [UpwardKModel.rusum_bottom]. rewrite vk_cons, vk_nil. repeat split; try assumption; lra.
  + change (rusum_bottom (a :: b :: l')) with (add_ru (rusum_bottom (b :: l')) a).
    destruct (IH Fl' Nl') as [F [N L]].
    destruct (addn_block _ _ a eq_refl F Fa N Na) as [Fv [Nv [Lv _]]].
    rewrite vk_cons. repeat split; try assumption; lra.
Qed.

(** * The cascade of the heads *)

(* With b the head of the smaller magnitude and T0 = x0 + y0: each step n' = RU(n - prev),
   c = RU(b + n') keeps T0 - acc <= b + n - prev <= 0, where acc is the sum of s and the c's so
   far; so every c is at most 0 and the c's, with s, add up to at least T0. *)
Lemma casc_ok : forall j (b n prev : float) (acc T0 : R),
  finite b -> finite n -> finite prev ->
  T0 - acc <= val b + val n - val prev -> val b + val n - val prev <= 0 ->
  fins (casc b n prev j) /\ nps (casc b n prev j) /\ T0 <= acc + val_k (casc b n prev j) /\
  length (casc b n prev j) = j.
Proof.
induction j as [|j IH]; intros b n prev acc T0 Fb Fn Fp L1 L2.
- cbn [UpwardKModel.casc length]. rewrite vk_nil. split; [constructor|split; [constructor|split; [lra|reflexivity]]].
- cbn [UpwardKModel.casc].
  assert (Kb := val_Om b). assert (Op := Om_pos).
  destruct (usub (sub_ru n prev) n prev eq_refl Fn Fp ltac:(lra)) as [Fn' [Ln' [Gn' _]]].
  assert (Hn' : val (sub_ru n prev) <= - val b).
  { apply Gn'; [apply generic_format_opp, val_fmt | lra | lra]. }
  destruct (uadd (add_ru b (sub_ru n prev)) b (sub_ru n prev) eq_refl Fb Fn' ltac:(lra))
    as [Fc [Lc [Gc _]]].
  assert (Nc : val (add_ru b (sub_ru n prev)) <= 0).
  { apply Gc; [apply generic_format_0 | lra | lra]. }
  set (n' := sub_ru n prev) in *. set (c := add_ru b n') in *.
  destruct (IH b n' c (acc + val c) T0 Fb Fn' Fc ltac:(lra) ltac:(lra)) as [F [N [L Len]]].
  split; [constructor; assumption|]. split; [constructor; assumption|].
  rewrite vk_cons. split; [lra|]. cbn [length]. rewrite Len. reflexivity.
Qed.

(* big - s is exact: Fast2Sum's first step when s = RU(x0 + y0), Sterbenz's lemma when s is
   -Omega below -2^emax (the argument of IeeeUpward4SumSteps.casc_block). *)
Lemma big_minus_s_exact : forall (big small s : float),
  finite big -> finite small -> finite s ->
  Rabs (val small) <= Rabs (val big) -> val big + val small <= Om ->
  val big + val small <= val s ->
  (forall g : R, format g -> - Om <= g -> val big + val small <= g -> val s <= g) ->
  (- T < val big + val small -> val s = Upward2RealSum.add_up emin prec (val big) (val small)) ->
  val (sub_ru big s) = val big - val s.
Proof.
intros big small s Fbig Fsm Fs Mbs K Ls Gs Rs.
assert (Op := Om_pos). assert (UT := Om_U). assert (UP := U_pos). assert (UH := U_le_half).
assert (Ksm := val_Om small). assert (Kbg := val_Om big).
assert (X : format (val big - val s)).
{ destruct (Rlt_or_le (- T) (val big + val small)) as [C|C].
  - rewrite (Rs C). unfold Upward2RealSum.add_up.
    replace (val big - RUf (val big + val small)) with (- (RUf (val big + val small) - val big)) by ring.
    apply generic_format_opp.
    apply (Upward2RealSum.fast2sum_first_exact emin prec Zceil); try apply val_fmt; exact Mbs.
  - assert (Vs : val s = - Om).
    { assert (S1 : val s <= - Om) by (apply Gs; [exact format_mOm | lra | lra]).
      generalize (val_Om s). lra. }
    assert (Nb : val big <= - (T / 2)).
    { destruct (Rle_or_lt 0 (val big)) as [P|P].
      - rewrite (Rabs_pos_eq (val big)) in Mbs by exact P. apply Rabs_le_inv in Mbs. lra.
      - rewrite (Rabs_left (val big)) in Mbs by exact P. apply Rabs_le_inv in Mbs. lra. }
    rewrite Vs. replace (val big - - Om) with (Om - - val big) by ring.
    apply sterbenz.
    all: first [typeclasses eauto | exact format_Om | apply generic_format_opp, val_fmt | lra]. }
assert (Kd : val big - val s <= Om) by lra.
destruct (usub (sub_ru big s) big s eq_refl Fbig Fs Kd) as [Fd [Ld [Gd _]]].
assert (Dt : - T < val big - val s).
{ destruct (Rlt_or_le (- T) (val big + val small)) as [C|C].
  - assert (G2 : val s < val big + val small + U) by (rewrite (Rs C); apply ru_lt; lra). lra.
  - assert (Vs : val s = - Om).
    { assert (S1 : val s <= - Om) by (apply Gs; [exact format_mOm | lra | lra]).
      generalize (val_Om s). lra. }
    lra. }
assert (Dm : - Om <= val big - val s).
{ assert (A : Rabs (val big - val s) <= Om) by (apply fmt_lt_T; [exact X | apply Rabs_def1; lra]).
  apply Rabs_le_inv in A. lra. }
apply Rle_antisym; [apply Gd; [exact X | exact Dm | lra] | exact Ld].
Qed.

Lemma heads_ok : forall (x0 y0 : float) (m : nat) (s : float) (cs : list float),
  heads x0 y0 m = (s, cs) -> finite x0 -> finite y0 -> val x0 + val y0 <= Om ->
  finite s /\ fins cs /\ nps cs /\ val x0 + val y0 <= val s + val_k cs /\
  length cs = Nat.max 1 m /\ s = add_ru x0 y0.
Proof.
intros x0 y0 m s cs E Fx Fy K.
unfold UpwardKModel.heads in E.
destruct (two_sum x0 y0) as [s1 c1] eqn:Ets.
assert (Ets' := Ets). unfold UpwardKModel.two_sum in Ets'. injection Ets' as Es1 Ec1.
rewrite Es1 in Ec1.
destruct (ts_block x0 y0 s1 _ _ _ _ c1 (eq_sym Es1) eq_refl eq_refl eq_refl eq_refl (eq_sym Ec1) Fx Fy K)
  as [[Fs [_ [_ [_ [_ Fc1]]]]] [Ls [Gs [Nc1 [Lc1 Cl]]]]].
destruct m as [|[|m'']]; injection E as <- <-.
- cbn [length Nat.max]. rewrite vk_cons, vk_nil.
  split; [exact Fs|]. split; [constructor; [exact Fc1|constructor]|].
  split; [constructor; [exact Nc1|constructor]|]. split; [lra|]. split; [reflexivity|].
  symmetry; exact Es1.
- cbn [length Nat.max]. rewrite vk_cons, vk_nil.
  split; [exact Fs|]. split; [constructor; [exact Fc1|constructor]|].
  split; [constructor; [exact Nc1|constructor]|]. split; [lra|]. split; [reflexivity|].
  symmetry; exact Es1.
- set (big := fle (fabs y0) (fabs x0)).
  set (a := if big then x0 else y0). set (b := if big then y0 else x0).
  assert (Fa : finite a) by (unfold a; destruct big; assumption).
  assert (Fb : finite b) by (unfold b; destruct big; assumption).
  assert (Sab : val a + val b = val x0 + val y0) by (unfold a, b; destruct big; ring).
  assert (Mab : Rabs (val b) <= Rabs (val a)).
  { unfold a, b, big.
    destruct (IeeeUpward4Glue.g_abs (nan_abs := nan_abs) _ y0 eq_refl Fy) as [Fay Vay].
    destruct (IeeeUpward4Glue.g_abs (nan_abs := nan_abs) _ x0 eq_refl Fx) as [Fax Vax].
    rewrite (IeeeUpward4Glue.g_le _ _ _ eq_refl Fay Fax), Vay, Vax.
    destruct (Rle_bool_spec (Rabs (val y0)) (Rabs (val x0))); lra. }
  assert (Xd : val (sub_ru a s1) = val a - val s1).
  { apply (big_minus_s_exact a b s1 Fa Fb Fs Mab); rewrite Sab; try assumption.
    intros Ht. rewrite (proj1 (Cl Ht)). unfold Upward2RealSum.add_up. rewrite Sab. reflexivity. }
  assert (Fd : finite (sub_ru a s1)).
  { assert (Op := Om_pos). assert (Ka := val_Om a).
    destruct (usub (sub_ru a s1) a s1 eq_refl Fa Fs ltac:(generalize (val_Om b); lra)) as [F _].
    exact F. }
  destruct (casc_ok (S m'') b (sub_ru a s1) c1 (val s1 + val c1) (val x0 + val y0) Fb Fd Fc1
              ltac:(rewrite Xd; lra) ltac:(rewrite Xd; lra)) as [F [N [L Len]]].
  change (add_ru b (sub_ru (sub_ru a s1) c1) :: casc b (sub_ru (sub_ru a s1) c1)
            (add_ru b (sub_ru (sub_ru a s1) c1)) m'') with (casc b (sub_ru a s1) c1 (S m'')).
  cbn [length]. rewrite Len, vk_cons.
  split; [exact Fs|]. split; [constructor; assumption|]. split; [constructor; assumption|].
  split; [lra|]. split; [reflexivity|]. symmetry; exact Es1.
Qed.

(** * The later limbs and the levels *)

Definition pairs_ok (ps : list (float * float)) : Prop :=
  Forall (fun p => finite (fst p) /\ finite (snd p) /\ val (fst p) <= 0 /\ val (snd p) <= 0) ps.

Fixpoint psum (ps : list (float * float)) : R :=
  match ps with
  | [] => 0
  | p :: ps' => val (fst p) + val (snd p) + psum ps'
  end.

Lemma zipw_ok : forall xs ys : list float, length xs = length ys -> fins xs -> nps xs -> fins ys -> nps ys ->
  pairs_ok (zipw two_sum_nonpos xs ys) /\ val_k xs + val_k ys <= psum (zipw two_sum_nonpos xs ys) /\
  length (zipw two_sum_nonpos xs ys) = length xs.
Proof.
induction xs as [|x xs IH]; intros [|y ys] Len Fx Nx Fy Ny; try discriminate.
- cbn [UpwardKModel.zipw psum length]. rewrite vk_nil. repeat split; [constructor|lra].
- injection Len as Len.
  inversion Fx as [|? ? Fx0 Fx']; subst. inversion Nx as [|? ? Nx0 Nx']; subst.
  inversion Fy as [|? ? Fy0 Fy']; subst. inversion Ny as [|? ? Ny0 Ny']; subst.
  cbn [UpwardKModel.zipw psum length].
  destruct (two_sum_nonpos x y) as [s e] eqn:E.
  destruct (fts_ok x y s e E Fx0 Fy0 Nx0 Ny0) as [Fs [Fe [Ns [Ne [L _]]]]].
  destruct (IH ys Len Fx' Nx' Fy' Ny') as [P [S Ln]].
  cbn [fst snd]. rewrite !vk_cons, Ln.
  split; [constructor; [repeat split; assumption|exact P]|]. split; [lra|reflexivity].
Qed.

Lemma tsn_from_ok : forall l (acc r : float) (es : list float), tsn_from acc l = (r, es) ->
  finite acc -> val acc <= 0 -> fins l -> nps l ->
  finite r /\ val r <= 0 /\ fins es /\ nps es /\ val acc + val_k l <= val r + val_k es.
Proof.
induction l as [|t l IH]; intros acc r es E Fa Na Fl Nl.
- cbn [UpwardKModel.tsn_from] in E. injection E as <- <-. rewrite !vk_nil. repeat split; try assumption; try constructor; lra.
- inversion Fl as [|? ? Ft Fl']; subst. inversion Nl as [|? ? Nt Nl']; subst.
  cbn [UpwardKModel.tsn_from] in E.
  destruct (two_sum_nonpos acc t) as [a e] eqn:E1.
  destruct (tsn_from a l) as [r' es'] eqn:E2. injection E as <- <-.
  destruct (fts_ok acc t a e E1 Fa Ft Na Nt) as [Fa' [Fe [Na' [Ne [L _]]]]].
  destruct (IH a r' es' E2 Fa' Na' Fl' Nl') as [Fr [Nr [Fes [Nes L']]]].
  rewrite !vk_cons. repeat split; try assumption; try (constructor; assumption). lra.
Qed.

Lemma gather_ok : forall (cs : list float) (ps : list (float * float)) (eprev carries : list float),
  length cs = length ps -> fins cs -> nps cs -> pairs_ok ps ->
  fins eprev -> nps eprev -> fins carries -> nps carries ->
  fins (gather cs ps eprev carries) /\ nps (gather cs ps eprev carries) /\
  val_k cs + psum ps + val_k eprev + val_k carries <= val_k (gather cs ps eprev carries) /\
  length (gather cs ps eprev carries) = S (length cs).
Proof.
induction cs as [|c cs IH]; intros [|[s e] ps] eprev carries Len Fc Nc Pp Fe Ne Fca Nca;
  try discriminate.
- cbn [UpwardKModel.gather].
  destruct (rusum_left_ok (eprev ++ carries) (fins_app _ _ Fe Fca) (nps_app _ _ Ne Nca)) as [F [N L]].
  rewrite vk_app in L. cbn [psum length]. rewrite vk_nil, vk_cons, vk_nil.
  repeat split; try (constructor; [assumption|constructor]). lra.
- injection Len as Len.
  inversion Fc as [|? ? Fc0 Fc']; subst. inversion Nc as [|? ? Nc0 Nc']; subst.
  inversion Pp as [|? ? [Fs [Fe0 [Ns Ne0]]] Pp']; subst. cbn [fst snd] in *.
  cbn [UpwardKModel.gather].
  destruct (tsn_from c (s :: eprev ++ carries)) as [t errs] eqn:E.
  assert (Fl : fins (s :: eprev ++ carries)) by (constructor; [assumption|apply fins_app; assumption]).
  assert (Nl : nps (s :: eprev ++ carries)) by (constructor; [assumption|apply nps_app; assumption]).
  destruct (tsn_from_ok _ c t errs E Fc0 Nc0 Fl Nl) as [Ft [Nt [Fer [Ner L]]]].
  destruct (IH ps [e] errs Len Fc' Nc' Pp' ltac:(constructor; [assumption|constructor])
              ltac:(constructor; [assumption|constructor]) Fer Ner) as [F [N [L' Ln]]].
  rewrite vk_cons, vk_app in L. rewrite vk_cons, vk_nil in L'.
  cbn [psum fst snd length]. rewrite !vk_cons, Ln.
  split; [constructor; assumption|]. split; [constructor; assumption|]. split; [lra|reflexivity].
Qed.

(** * The renormalization *)

Lemma vsum_ok : forall l, fins l -> nps l ->
  finite (fst (vsum l)) /\ val (fst (vsum l)) <= 0 /\ fins (snd (vsum l)) /\ nps (snd (vsum l)) /\
  val_k l <= val (fst (vsum l)) + val_k (snd (vsum l)) /\
  length (snd (vsum l)) = Nat.pred (length l).
Proof.
induction l as [|t l IH]; intros Fl Nl.
- cbn [UpwardKModel.vsum fst snd length]. rewrite vk_nil, pzero_val.
  split; [exact pzero_fin|]. split; [lra|]. split; [constructor|]. split; [constructor|].
  split; [lra|reflexivity].
- inversion Fl as [|? ? Ft Fl']; subst. inversion Nl as [|? ? Nt Nl']; subst.
  destruct l as [|u l'].
  + cbn [UpwardKModel.vsum fst snd length]. rewrite vk_cons, !vk_nil.
    split; [exact Ft|]. split; [exact Nt|]. split; [constructor|]. split; [constructor|].
    split; [lra|reflexivity].
  + change (vsum (t :: u :: l')) with
      (let '(v, es) := vsum (u :: l') in let '(v', w) := two_sum_nonpos t v in (v', w :: es)).
    destruct (IH Fl' Nl') as [Fv [Nv [Fes [Nes [L Ln]]]]].
    revert Fv Nv Fes Nes L Ln. destruct (vsum (u :: l')) as [v es]. cbn [fst snd].
    intros Fv Nv Fes Nes L Ln.
    destruct (two_sum_nonpos t v) as [v' w] eqn:E2.
    destruct (fts_ok t v v' w E2 Ft Fv Nt Nv) as [Fv' [Fw [Nv' [Nw [L2 _]]]]].
    cbn [fst snd length]. cbn [length] in Ln. rewrite !vk_cons, Ln.
    repeat split; try assumption; try (constructor; assumption). rewrite vk_cons in L. lra.
Qed.

Lemma renorm_S3 : forall top (b0 r0 : float) rest' k3,
  renorm top (b0 :: r0 :: rest') (S (S (S k3))) =
  (let '(v, es) := vsum (r0 :: rest') in
   let '(z0, w1) := top b0 v in z0 :: renorm two_sum_nonpos (w1 :: es) (S (S k3))).
Proof. reflexivity. Qed.

(* The passes after the first: two_sum_nonpos at the top, every term at most 0. *)
Lemma renorm_np_ok : forall k (b : list float), (1 <= k)%nat -> fins b -> nps b ->
  length (renorm two_sum_nonpos b k) = k /\ fins (renorm two_sum_nonpos b k) /\
  nps (renorm two_sum_nonpos b k) /\ val_k b <= val_k (renorm two_sum_nonpos b k) /\
  last_ok (renorm two_sum_nonpos b k).
Proof.
induction k as [|k IH]; intros b Hk Fb Nb; [lia|].
destruct k as [|k''].
- cbn [UpwardKModel.renorm]. destruct (rusum_bottom_ok b Fb Nb) as [F [N L]].
  rewrite vk_cons, vk_nil. repeat split; try (constructor; [assumption|constructor]); try exact I. lra.
- destruct b as [|b0 rest].
  + cbn [UpwardKModel.renorm]. rewrite vk_nil, vk_zeros. split; [apply repeat_length|].
    split; [apply fins_zeros|]. split; [apply nps_zeros|]. split; [lra|]. apply last_ok_zeros.
  + inversion Fb as [|? ? Fb0 Fr]; subst. inversion Nb as [|? ? Nb0 Nr]; subst.
    destruct rest as [|r0 rest'].
    * cbn [UpwardKModel.renorm]. rewrite vk_cons, vk_nil, vk_cons, vk_zeros.
      split; [cbn [length]; rewrite repeat_length; reflexivity|].
      split; [constructor; [assumption|apply fins_zeros]|].
      split; [constructor; [assumption|apply nps_zeros]|]. split; [lra|]. apply last_ok_zeros.
    * destruct k'' as [|k3].
      -- cbn [UpwardKModel.renorm].
         destruct (rusum_bottom_ok (r0 :: rest') Fr Nr) as [Fw [Nw Lw]].
         destruct (two_sum_nonpos b0 (rusum_bottom (r0 :: rest'))) as [z0 z1] eqn:E.
         destruct (fts_ok _ _ z0 z1 E Fb0 Fw Nb0 Nw) as [F0 [F1 [N0 [N1 [L C]]]]].
         assert (E1 : val_k (b0 :: r0 :: rest') = val b0 + val_k (r0 :: rest')) by reflexivity.
         assert (E2 : val_k [z0; z1] = val z0 + val z1) by (rewrite !vk_cons, vk_nil; ring).
         rewrite E1, E2.
         split; [reflexivity|]. split; [constructor; [exact F0|constructor; [exact F1|constructor]]|].
         split; [constructor; [exact N0|constructor; [exact N1|constructor]]|]. split; [lra|]. exact C.
      -- rewrite renorm_S3.
         destruct (vsum_ok (r0 :: rest') Fr Nr) as [Fv [Nv [Fes [Nes [Lv Ln]]]]].
         destruct (vsum (r0 :: rest')) as [v es] eqn:Ev. cbn [fst snd] in *.
         destruct (two_sum_nonpos b0 v) as [z0 w1] eqn:E.
         destruct (fts_ok _ _ z0 w1 E Fb0 Fv Nb0 Nv) as [F0 [F1 [N0 [N1 [L _]]]]].
         destruct (IH (w1 :: es) ltac:(lia) ltac:(constructor; assumption) ltac:(constructor; assumption))
           as [Len [F [N [L' C]]]].
         rewrite vk_cons in L'.
         assert (E1 : val_k (b0 :: r0 :: rest') = val b0 + val_k (r0 :: rest')) by reflexivity.
         assert (E3 : val_k (z0 :: renorm two_sum_nonpos (w1 :: es) (S (S k3))) =
                      val z0 + val_k (renorm two_sum_nonpos (w1 :: es) (S (S k3)))) by reflexivity.
         rewrite E1, E3.
         split; [cbn [length]; rewrite Len; reflexivity|].
         split; [constructor; assumption|]. split; [constructor; assumption|]. split; [lra|].
         destruct (renorm two_sum_nonpos (w1 :: es) (S (S k3))) as [|a [|b' t']] eqn:Er;
           cbn [length] in Len; try lia.
         exact C.
Qed.

(* The first pass: two_sum at the top, any finite head, later terms at most 0. *)
Lemma renorm_ts_ok : forall k (b0 : float) (rest : list float), (2 <= k)%nat ->
  finite b0 -> fins rest -> nps rest ->
  length (renorm two_sum (b0 :: rest) k) = k /\ fins (renorm two_sum (b0 :: rest) k) /\
  nps (tl (renorm two_sum (b0 :: rest) k)) /\
  val (hd pzero (renorm two_sum (b0 :: rest) k)) <= val b0 /\
  val b0 + val_k rest <= val_k (renorm two_sum (b0 :: rest) k) /\
  last_ok (renorm two_sum (b0 :: rest) k).
Proof.
intros k b0 rest Hk Fb0 Fr Nr. assert (Kb := val_Om b0).
destruct k as [|[|k'']]; [lia|lia|].
destruct rest as [|r0 rest'].
- cbn [UpwardKModel.renorm]. rewrite vk_cons, vk_zeros, vk_nil.
  split; [cbn [length]; rewrite repeat_length; reflexivity|].
  split; [constructor; [assumption|apply fins_zeros]|].
  split; [apply nps_zeros|]. split; [cbn [hd]; lra|]. split; [lra|]. apply last_ok_zeros.
- destruct k'' as [|k3].
  + cbn [UpwardKModel.renorm].
    destruct (rusum_bottom_ok (r0 :: rest') Fr Nr) as [Fw [Nw Lw]].
    destruct (two_sum b0 (rusum_bottom (r0 :: rest'))) as [z0 z1] eqn:E.
    destruct (ts_ok _ _ z0 z1 E Fb0 Fw ltac:(lra)) as [F0 [F1 [N1 [L [_ [M [C _]]]]]]].
    assert (E2 : val_k [z0; z1] = val z0 + val z1) by (rewrite !vk_cons, vk_nil; ring).
    rewrite E2.
    split; [reflexivity|]. split; [constructor; [exact F0|constructor; [exact F1|constructor]]|].
    split; [cbn [tl]; constructor; [exact N1|constructor]|]. split; [cbn [hd]; apply M; exact Nw|].
    split; [lra|]. exact C.
  + rewrite renorm_S3.
    destruct (vsum_ok (r0 :: rest') Fr Nr) as [Fv [Nv [Fes [Nes [Lv Ln]]]]].
    destruct (vsum (r0 :: rest')) as [v es] eqn:Ev. cbn [fst snd] in *.
    destruct (two_sum b0 v) as [z0 w1] eqn:E.
    destruct (ts_ok _ _ z0 w1 E Fb0 Fv ltac:(lra)) as [F0 [F1 [N1 [L [_ [M _]]]]]].
    destruct (renorm_np_ok (S (S k3)) (w1 :: es) ltac:(lia) ltac:(constructor; assumption)
                ltac:(constructor; assumption)) as [Len [F [N [L' C]]]].
    rewrite vk_cons in L'.
    assert (E3 : val_k (z0 :: renorm two_sum_nonpos (w1 :: es) (S (S k3))) =
                 val z0 + val_k (renorm two_sum_nonpos (w1 :: es) (S (S k3)))) by reflexivity.
    rewrite E3.
    split; [cbn [length]; rewrite Len; reflexivity|].
    split; [constructor; assumption|]. split; [exact N|]. split; [cbn [hd]; apply M; exact Nv|].
    split; [lra|].
    destruct (renorm two_sum_nonpos (w1 :: es) (S (S k3))) as [|a [|b' t']] eqn:Er;
      cbn [length] in Len; try lia.
    exact C.
Qed.

Lemma renorm_length : forall k top (b : list float), (1 <= k)%nat -> length (renorm top b k) = k.
Proof.
induction k as [|k IH]; intros top b Hk; [lia|].
destruct k as [|k'']; [reflexivity|].
destruct b as [|b0 [|r0 rest']].
- cbn [UpwardKModel.renorm]. apply repeat_length.
- cbn [UpwardKModel.renorm length]. rewrite repeat_length. reflexivity.
- destruct k'' as [|k3].
  + cbn [UpwardKModel.renorm]. destruct (top b0 (rusum_bottom (r0 :: rest'))). reflexivity.
  + rewrite renorm_S3. destruct (vsum (r0 :: rest')) as [v es]. destruct (top b0 v) as [z0 w1].
    cbn [length]. rewrite IH; [reflexivity|lia].
Qed.

(* A NaN head stays the head's NaN through the renormalization with two_sum at the top. *)
Lemma renorm_ts_nan : forall k (b0 : float) (rest : list float), (2 <= k)%nat -> nan b0 ->
  nan (hd pzero (renorm two_sum (b0 :: rest) k)).
Proof.
intros k b0 rest Hk N.
destruct k as [|[|[|k3]]]; try lia; destruct rest as [|r0 rest'].
- cbn [UpwardKModel.renorm hd]. exact N.
- cbn [UpwardKModel.renorm].
  destruct (two_sum b0 (rusum_bottom (r0 :: rest'))) as [z0 z1] eqn:E. cbn [hd].
  replace z0 with (fst (two_sum b0 (rusum_bottom (r0 :: rest')))) by (rewrite E; reflexivity).
  rewrite ts_head. apply add_ru_nan_l. exact N.
- cbn [UpwardKModel.renorm hd]. exact N.
- rewrite renorm_S3.
  destruct (vsum (r0 :: rest')) as [v es]. destruct (two_sum b0 v) as [z0 w1] eqn:E. cbn [hd].
  replace z0 with (fst (two_sum b0 v)) by (rewrite E; reflexivity).
  rewrite ts_head. apply add_ru_nan_l. exact N.
Qed.

(** * The test and the guard *)

Lemma test_ru_pairs : forall z : list float, fins z -> nps (tl z) -> last_ok z -> test z = true ->
  - Om < val (hd pzero z) -> ru_pairs z.
Proof.
induction z as [|a z IH]; intros Fz Nz Lz Tz H; [exact I|].
destruct z as [|b z']; [exact I|].
inversion Fz as [|? ? Fa Fz']; subst. inversion Fz' as [|? ? Fb Fz'']; subst.
inversion Nz as [|? ? Nb Nz']; subst. cbn [hd] in H.
destruct z' as [|c z''].
- split; [exact (Lz H)|exact I].
- cbn [UpwardKModel.test] in Tz. apply andb_prop in Tz. destruct Tz as [T1 T2].
  destruct (test_pair (add_ru a b) a b _ eq_refl eq_refl T1 Fa Fb Nb H) as [R G].
  split; [exact R|]. apply IH; try assumption.
  cbn [hd]. generalize U_le_half Om_U Om_pos; lra.
Qed.

Lemma safe_n_pass : forall n z, test z = true -> safe_n n z = z.
Proof. intros [|n] z E; cbn [UpwardKModel.safe_n]; rewrite E; reflexivity. Qed.

Lemma guard_ok : forall n (z : list float) (S : R), (2 <= length z)%nat ->
  fins z -> nps (tl z) -> S <= val_k z -> last_ok z ->
  length (safe_n n z) = length z /\ fins (safe_n n z) /\ nps (tl (safe_n n z)) /\
  S <= val_k (safe_n n z) /\ (- Om < val (hd pzero (safe_n n z)) -> ru_pairs (safe_n n z)).
Proof.
induction n as [|n IH]; intros z S Hz Fz Nz Sz Lz;
  (destruct (test z) eqn:Tz; [rewrite (safe_n_pass _ _ Tz); repeat split; try assumption;
                              intros H; exact (test_ru_pairs z Fz Nz Lz Tz H)|]).
- cbn [UpwardKModel.safe_n]. rewrite Tz.
  destruct z as [|z0 [|z1 rest]]; cbn [length] in Hz; try lia.
  inversion Fz as [|? ? F0 Fr]; subst. cbn [tl] in Nz. cbn [UpwardKModel.fallback_two].
  destruct (rusum_bottom_ok (z1 :: rest) Fr Nz) as [Fw [Nw Lw]].
  destruct (two_sum z0 (rusum_bottom (z1 :: rest))) as [h l] eqn:E.
  destruct (ts_ok _ _ h l E F0 Fw ltac:(generalize (val_Om z0); lra)) as [Fh [Fl [Nl [L [_ [_ [C _]]]]]]].
  rewrite vk_cons in Sz.
  split; [cbn [length Nat.pred]; rewrite repeat_length; reflexivity|].
  split; [constructor; [assumption|constructor; [assumption|apply fins_zeros]]|].
  split; [constructor; [assumption|apply nps_zeros]|].
  split; [rewrite vk_cons, vk_cons, vk_zeros; lra|].
  intros H. cbn [hd] in H. split; [exact (C H)|].
  cbn [Nat.pred length]. apply ru_pairs_zeros.
- cbn [UpwardKModel.safe_n]. rewrite Tz.
  destruct z as [|z0 rest]; cbn [length] in Hz; try lia.
  inversion Fz as [|? ? F0 Fr]; subst. cbn [tl] in Nz.
  destruct (renorm_ts_ok (length (z0 :: rest)) z0 rest Hz F0 Fr Nz) as [Len [F [N [_ [L C]]]]].
  rewrite vk_cons in Sz.
  destruct (IH (renorm two_sum (z0 :: rest) (length (z0 :: rest))) S ltac:(rewrite Len; exact Hz)
              F N ltac:(lra) C) as [Len' [F' [N' [S' P']]]].
  rewrite Len'. repeat split; try assumption; lia.
Qed.

Lemma safe_n_nan : forall n (z : list float), (2 <= length z)%nat -> nan (hd pzero z) ->
  nan (hd pzero (safe_n n z)).
Proof.
induction n as [|n IH]; intros z Hz N; cbn [UpwardKModel.safe_n]; destruct (test z); try exact N.
- destruct z as [|z0 [|z1 rest]]; cbn [length] in Hz; try lia. cbn [UpwardKModel.fallback_two].
  destruct (two_sum z0 (rusum_bottom (z1 :: rest))) as [h l] eqn:E. cbn [hd].
  replace h with (fst (two_sum z0 (rusum_bottom (z1 :: rest)))) by (rewrite E; reflexivity).
  rewrite ts_head. apply add_ru_nan_l. exact N.
- destruct z as [|z0 rest]; cbn [length] in Hz; try lia.
  apply IH.
  + rewrite renorm_length; [exact Hz|cbn [length]; lia].
  + exact (renorm_ts_nan _ z0 rest Hz N).
Qed.

End IeeeUpwardKSumNet.
