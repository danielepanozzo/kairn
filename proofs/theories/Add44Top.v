(* Part of the proof of the four-limb sum add_4_4 (Add44.v), from step E3 of experiments/expansion4
   (README.md, where the method is described).

   The sum add_4_4 and the difference sub_4_4 of four-limb numbers, proved from the 21 checked
   certificates (the files certs/Add44Cert_NAME.v):
     O1  every Fast2Sum gate is exact (14 certificates, crit5 to crit31: a = 0 or b = 0 or
         M_b <= V_a + 1, hence mag b <= mag a);
     O3  the result is normalized (3 certificates, o3_0 to o3_2: each limb absorbs the next);
     O2  the four dropped errors are at most 2^(M(z0) - 4p) times 4, 2, 1, 1 (4 certificates, o2r_6_2,
         o2r_16_1, o2r_21_0, o2r_27_0);
   then, from the normalization of the result, |z0| (1 - 2u) <= |x + y|, which gives the bound
   16 / (1 - 2u) u^4 |x + y|, from precision 18 (the largest precision a certificate needs). *)
From Stdlib Require Import Reals ZArith List Lia Lra.
From Flocq Require Import Core.
From Kairn.Gen Require Import Model Statements.
From Kairn Require Import Format EFT.
From Kairn Require Import Add44Net Add44Value DlCheck AbsAttr AbsFacts1 AbsFacts2 AbsClauses AbsSem AbsSound Add44Run AbsRefute.
From Kairn.certs Require Import Add44Cert_crit5 Add44Cert_crit10 Add44Cert_crit12 Add44Cert_crit13
  Add44Cert_crit15 Add44Cert_crit19 Add44Cert_crit22 Add44Cert_crit24 Add44Cert_crit25
  Add44Cert_crit26 Add44Cert_crit28 Add44Cert_crit29 Add44Cert_crit30 Add44Cert_crit31
  Add44Cert_o3_0 Add44Cert_o3_1 Add44Cert_o3_2 Add44Cert_o2r_6_2 Add44Cert_o2r_16_1
  Add44Cert_o2r_21_0 Add44Cert_o2r_27_0.
Import ListNotations.
Open Scope R_scope.

Ltac cbn_l := cbn [AbsSem.csem AbsSem.lsem isz nz pos npos le ng rx ry rc0 rc1 rp negb] in *.

(* a list of clauses, each proved by tac *)
Ltac all_cls tac := repeat (apply Forall_cons; [tac|]); apply Forall_nil.

(* a goal refuted by a checked certificate H, given the base clauses B *)
Ltac refuted H B :=
  let c := fresh "c" in let Hc := fresh "Hc" in
  destruct H as [c Hc]; apply (refutes_sound _ _ _ _ _ _ Hc); [lia | exact B].

(** * What a refuted goal says *)

Section Goals.
Variables emin prec : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.
Hypothesis Hp3 : (3 <= prec)%Z.
Variable sigma : N -> Z.
Hypothesis S0 : sigma 0%N = 0%Z.
Variable V : N -> R.

Notation fexp := (FLT_exp emin prec).
Notation format := (generic_format radix2 fexp).
Notation rnd := (round radix2 fexp (Znearest tie_even)).
Notation csem := (csem prec sigma).

Lemma aok_facts : forall o, aok sigma V o ->
  att_ok (V o) (att_of sigma o) /\ (0 <= sigma (va 0 o) <= 1)%Z /\ (0 <= sigma (va 1 o) <= 1)%Z /\
  (V o = 0 <-> sigma (va 0 o) = 1%Z).
Proof using All.
intros o [H Hz]. pose proof (base_facts _ _ H) as [B _]. cbn [att_of aZ aS] in B.
split; [exact H|]. split; [lia|]. split; [lia|]. split.
- intros E. exact (att_x0 _ _ H E).
- intros E. exact (att_Z1 _ _ H E).
Qed.

(* O1: the exactness condition of a Fast2Sum gate *)
Lemma crit_fs : forall a b, aok sigma V a -> aok sigma V b -> ~ Forall csem (crit_goal a b) ->
  fs_ok (V a) (V b).
Proof using All.
intros a b Ha Hb N.
destruct (aok_facts a Ha) as [Ta [Za [_ Ea]]]. destruct (aok_facts b Hb) as [Tb [Zb [_ Eb]]].
destruct (Req_dec (V a) 0) as [A|A]; [now left|].
destruct (Req_dec (V b) 0) as [B|B]; [right; now left|].
right; right; right.
pose proof (att_xnz _ _ Ta A) as Za0. pose proof (att_xnz _ _ Tb B) as Zb0.
rewrite <- (AbsFacts2.att_M _ _ Ta A), <- (AbsFacts2.att_M _ _ Tb B).
pose proof (AbsFacts2.att_VM _ _ Ta A) as VMa.
cbn [att_of aZ aM aV] in *.
destruct (Z_le_gt_dec (sigma (va 2 b)) (sigma (va 2 a))) as [L|L]; [exact L|].
exfalso. apply N. unfold crit_goal. all_cls ltac:(cbn_l; lia).
Qed.

(* O3: two limbs of the result are normalized *)
Lemma o3_norm : forall a b, aok sigma V a -> aok sigma V b -> format (V a) -> format (V b) ->
  ~ Forall csem (o3_goal a b) -> V a = rnd (V a + V b).
Proof using All.
intros a b Ha Hb Fa Fb N.
destruct (aok_facts a Ha) as [Ta [Za [Sa Ea]]]. destruct (aok_facts b Hb) as [Tb [Zb [Sb Eb]]].
destruct (Req_dec (V b) 0) as [B|B].
{ rewrite B, Rplus_0_r. symmetry. apply round_generic; auto with typeclass_instances. }
assert (Zb0 : sigma (va 0 b) = 0%Z) by (destruct (Z.eq_dec (sigma (va 0 b)) 1); [tauto | lia]).
assert (NB : csem [nz b]) by (cbn_l; lia).
destruct (Req_dec (V a) 0) as [A|A].
{ exfalso. apply N. constructor; [exact NB|].
  apply Forall_forall. intros c Hc. apply in_map_iff in Hc. destruct Hc as [cd [<- _]].
  cbn_l. left. apply Ea in A. lia. }
assert (Za0 : sigma (va 0 a) = 0%Z) by (destruct (Z.eq_dec (sigma (va 0 a)) 1); [tauto | lia]).
symmetry. apply (absorb_sound emin prec Hp3 (V a) (V b) (att_of sigma a) (att_of sigma b) Fa Fb Ta Tb Za0 Zb0).
cbn [att_of aZ aS aM aV aH].
match goal with |- ?D => assert (Dd : D \/ ~ D) by lia; destruct Dd as [D1|D0]; [exact D1|] end.
exfalso. apply N. constructor; [exact NB|].
unfold absorb_conds. cbn [map]. clear N Ta Tb. all_cls ltac:(cbn_l; lia).
Qed.

(* O2: the error of a sum whose error is dropped *)
Lemma o2r_bound : forall e z k, aok sigma V e -> aok sigma V z -> ~ Forall csem (o2r_goal e z k) ->
  V e = 0 \/ (V z <> 0 /\ Rabs (V e) <= bpow radix2 (mag radix2 (V z) + k - 4 * prec)).
Proof using All.
intros e z k He Hz N.
destruct (aok_facts e He) as [Te [Ze [_ Ee]]]. destruct (aok_facts z Hz) as [Tz [Zz [_ Ez]]].
destruct (Req_dec (V e) 0) as [E|E]; [now left|]. right.
assert (Ze0 : sigma (va 0 e) = 0%Z) by (destruct (Z.eq_dec (sigma (va 0 e)) 1); [tauto | lia]).
destruct (Req_dec (V z) 0) as [Z|Z].
{ exfalso. apply Ez in Z. apply N. unfold o2r_goal. all_cls ltac:(cbn_l; lia). }
assert (Zz0 : sigma (va 0 z) = 0%Z) by (destruct (Z.eq_dec (sigma (va 0 z)) 1); [tauto | lia]).
split; [exact Z|].
assert (M : (sigma (va 2 e) <= sigma (va 2 z) + k - 4 * prec)%Z).
{ destruct (Z_le_gt_dec (sigma (va 2 e)) (sigma (va 2 z) + k - 4 * prec)) as [L|L]; [exact L|].
  exfalso. apply N. unfold o2r_goal. all_cls ltac:(cbn_l; lia). }
pose proof (AbsFacts2.att_Mb _ _ Te E) as [_ B]. pose proof (AbsFacts2.att_M _ _ Tz Z) as Mz.
cbn [att_of aM] in B, Mz. rewrite <- Mz.
apply Rlt_le. eapply Rlt_le_trans; [exact B|]. apply bpow_le. exact M.
Qed.

End Goals.

(** * Two normalized limbs: |b| <= u |a| *)

Lemma norm_bound : forall emin prec, (3 <= prec)%Z -> forall a b,
  fmt emin prec a -> fmt emin prec b -> a = RN emin prec (a + b) -> Rabs b <= u prec * Rabs a.
Proof.
intros emin prec Hp3 a b Fa Fb E.
assert (Hg : Prec_gt_0 prec) by (unfold Prec_gt_0; lia).
destruct (att_exists a emin (fmt_emin emin prec a Fa)) as [ta Ha].
destruct (att_exists b emin (fmt_emin emin prec b Fb)) as [tb Hb].
pose proof (input_facts emin prec Hp3 a b ta tb Fa Fb E Ha Hb) as [I1 [I2 _]].
pose proof (Rabs_pos a) as Pa. pose proof (Rabs_pos b) as Pb.
assert (U : 0 < u prec) by apply bpow_gt_0.
destruct (Req_dec b 0) as [B|B]; [rewrite B, Rabs_R0; nra|].
assert (A : a <> 0).
{ intros A. apply (att_Z0 _ _ Hb (att_xnz _ _ Hb B)). apply (att_Z1 _ _ Hb). apply I1. exact (att_x0 _ _ Ha A). }
specialize (I2 (att_xnz _ _ Hb B)).
pose proof (AbsFacts2.att_H _ _ Hb B) as [H1 _].
pose proof (AbsFacts2.att_Mb _ _ Ha A) as [M1 _].
apply (Rle_trans _ _ _ H1).
apply (Rle_trans _ (bpow radix2 (aM ta - 1) * u prec)).
- unfold u. rewrite <- bpow_plus. apply bpow_le. lia.
- rewrite Rmult_comm. apply Rmult_le_compat_l; [lra | exact M1].
Qed.

(** * The run of add44 on normalized operands *)

Lemma dsum_add44 : forall W : N -> R, dsum W add44_net 0 = W 25%N + W 55%N + W 70%N + W 88%N.
Proof. intros W. cbn. ring. Qed.

Lemma add44_gates_eq : add44_gates_o =
  [(KTS, 0, 4, 0); (KTS, 1, 5, 1); (KTS, 2, 6, 2); (KTS, 3, 7, 3); (KFS, 9, 12, 4); (KPL, 10, 19, 5);
   (KTS, 13, 15, 6); (KTS, 16, 18, 7); (KTS, 24, 31, 8); (KFS, 22, 27, 9); (KTS, 28, 30, 10);
   (KFS, 21, 36, 11); (KFS, 37, 39, 12); (KTS, 33, 45, 13); (KFS, 43, 34, 14); (KPL, 46, 40, 15);
   (KTS, 48, 51, 16); (KTS, 49, 54, 17); (KFS, 42, 57, 18); (KTS, 58, 60, 19); (KPL, 61, 52, 20);
   (KFS, 64, 66, 21); (KTS, 67, 69, 22); (KFS, 63, 72, 23); (KFS, 73, 75, 24); (KFS, 79, 81, 25);
   (KPL, 82, 76, 26); (KFS, 78, 84, 27); (KFS, 85, 87, 28); (KFS, 91, 93, 29); (KFS, 97, 94, 30)]%N.
Proof. vm_compute. reflexivity. Qed.

Lemma gates_bounds : forallb (fun g => let '(_, a, b, t) := g in ((a <? 101)%N && (b <? 101)%N && (oe t <? 101)%N)%bool)
  add44_gates_o = true.
Proof. vm_compute. reflexivity. Qed.

(** * Arithmetic of O2, on plain reals *)

Lemma u_pos : forall prec, 0 < u prec.
Proof. intros prec. apply bpow_gt_0. Qed.

Lemma u_small : forall prec, (3 <= prec)%Z -> u prec <= / 8.
Proof.
intros prec H. unfold u. change (/ 8) with (bpow radix2 (-3)). apply bpow_le. lia.
Qed.

(* a dropped error bounded relative to 2^(M(z) - 4p) is bounded relative to |z| (2^(M(z)-1) <= |z|) *)
Lemma e_bound : forall (prec : Z) (z e : R) (k : Z),
  e = 0 \/ (z <> 0 /\ Rabs e <= bpow radix2 (mag radix2 z + k - 4 * prec)) ->
  Rabs e <= bpow radix2 k * 2 * u prec ^ 4 * Rabs z.
Proof.
intros prec z e k [E | [NZ L]].
- rewrite E, Rabs_R0.
  apply Rmult_le_pos; [|apply Rabs_pos]. apply Rmult_le_pos; [|apply pow_le, Rlt_le, u_pos].
  apply Rmult_le_pos; [apply bpow_ge_0 | lra].
- eapply Rle_trans; [exact L|].
  assert (P : bpow radix2 (mag radix2 z - 1) <= Rabs z) by (apply bpow_mag_le; exact NZ).
  replace (bpow radix2 (mag radix2 z + k - 4 * prec))
    with (bpow radix2 k * 2 * u prec ^ 4 * bpow radix2 (mag radix2 z - 1)).
  + apply Rmult_le_compat_l; [|exact P].
    apply Rmult_le_pos; [|apply pow_le, Rlt_le, u_pos]. apply Rmult_le_pos; [apply bpow_ge_0 | lra].
  + unfold u. cbn [pow]. rewrite Rmult_1_r. change 2 with (bpow radix2 1). rewrite <- !bpow_plus. f_equal. lia.
Qed.

(* the four dropped errors: (4 + 2 + 1 + 1) 2 = 16 *)
Lemma o2_sum : forall w a e1 e2 e3 e4 : R,
  Rabs e1 <= bpow radix2 2 * 2 * w * a -> Rabs e2 <= bpow radix2 1 * 2 * w * a ->
  Rabs e3 <= bpow radix2 0 * 2 * w * a -> Rabs e4 <= bpow radix2 0 * 2 * w * a ->
  Rabs (e1 + e2 + e3 + e4) <= 16 * w * a.
Proof.
intros w a e1 e2 e3 e4 C1 C2 C3 C4.
change (bpow radix2 2) with 4 in C1. change (bpow radix2 1) with 2 in C2.
change (bpow radix2 0) with 1 in C3, C4.
pose proof (Rabs_triang (e1 + e2 + e3) e4). pose proof (Rabs_triang (e1 + e2) e3).
pose proof (Rabs_triang e1 e2). set (c := w * a) in *.
replace (4 * 2 * w * a) with (8 * c) in C1 by (unfold c; ring).
replace (2 * 2 * w * a) with (4 * c) in C2 by (unfold c; ring).
replace (1 * 2 * w * a) with (2 * c) in C3, C4 by (unfold c; ring).
replace (16 * w * a) with (16 * c) by (unfold c; ring). lra.
Qed.

(* |z1| <= u |z0|, |z2| <= u |z1|, |z3| <= u |z2| and |d| <= 16 u^4 |z0| give
   |z0 + z1 + z2 + z3 + d| >= (1 - 2u) |z0|, hence the bound relative to the exact sum *)
Lemma o2_final : forall w z0 z1 z2 z3 d : R, 0 < w -> w <= / 8 ->
  Rabs z1 <= w * Rabs z0 -> Rabs z2 <= w * Rabs z1 -> Rabs z3 <= w * Rabs z2 ->
  Rabs d <= 16 * w ^ 4 * Rabs z0 ->
  Rabs d <= 16 / (1 - 2 * w) * w ^ 4 * Rabs (z0 + z1 + z2 + z3 + d).
Proof.
intros w z0 z1 z2 z3 d U0 U1 B1 B2 B3 Bd.
assert (Low : (1 - 2 * w) * Rabs z0 <= Rabs (z0 + z1 + z2 + z3 + d)).
{ pose proof (Rabs_triang_inv z0 (- (z1 + z2 + z3 + d))) as T.
  replace (z0 - - (z1 + z2 + z3 + d)) with (z0 + z1 + z2 + z3 + d) in T by ring.
  rewrite Rabs_Ropp in T.
  pose proof (Rabs_triang (z1 + z2 + z3) d). pose proof (Rabs_triang (z1 + z2) z3).
  pose proof (Rabs_triang z1 z2).
  set (a := Rabs z0) in *. set (r1 := Rabs z1) in *. set (r2 := Rabs z2) in *.
  set (r3 := Rabs z3) in *. set (rd := Rabs d) in *.
  assert (Pa : 0 <= a) by apply Rabs_pos. assert (P1 : 0 <= r1) by apply Rabs_pos.
  assert (P2 : 0 <= r2) by apply Rabs_pos.
  assert (W4 : w ^ 4 <= w / 512).
  { assert (w ^ 3 <= / 512).
    { replace (/ 512) with ((/ 8) ^ 3) by field. apply pow_incr. lra. }
    replace (w ^ 4) with (w * w ^ 3) by ring. nra. }
  assert (Q1 : r2 <= w * a / 8) by nra.
  assert (Q2 : r3 <= w * a / 64) by nra.
  assert (Q3 : rd <= w * a / 32) by nra.
  nra. }
assert (Pw : 0 < 1 - 2 * w) by lra.
apply (Rle_trans _ (16 * w ^ 4 * Rabs z0)); [exact Bd|].
replace (16 * w ^ 4 * Rabs z0) with (16 / (1 - 2 * w) * w ^ 4 * ((1 - 2 * w) * Rabs z0)) by (field; lra).
apply Rmult_le_compat_l; [|exact Low].
apply Rmult_le_pos; [|apply pow_le; lra]. apply Rmult_le_pos; [lra|]. apply Rlt_le, Rinv_0_lt_compat; lra.
Qed.

Section Top.
Variables emin prec : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.
Hypothesis Hp : (18 <= prec)%Z.

Notation fexp := (FLT_exp emin prec).
Notation format := (generic_format radix2 fexp).
Notation rnd := (round radix2 fexp (Znearest tie_even)).

Lemma Hp3' : (3 <= prec)%Z. Proof. lia. Qed.

Variables x0 x1 x2 x3 y0 y1 y2 y3 : R.
Hypothesis Hx : normalized_4 emin prec x0 x1 x2 x3.
Hypothesis Hy : normalized_4 emin prec y0 y1 y2 y3.

Definition vinit (o : N) : R := nth (N.to_nat o) [x0; x1; x2; x3; y0; y1; y2; y3] 0.
Definition V : N -> R := vals_from emin prec add44_gates_o vinit.

Lemma V_in : forall o, (o < 8)%N -> V o = vinit o.
Proof. intros o L. unfold V. eapply vals_from_old; [exact add44_gates_wf | exact L]. Qed.

Lemma V0 : V 0 = x0. Proof. rewrite V_in by lia. reflexivity. Qed.
Lemma V1 : V 1 = x1. Proof. rewrite V_in by lia. reflexivity. Qed.
Lemma V2 : V 2 = x2. Proof. rewrite V_in by lia. reflexivity. Qed.
Lemma V3 : V 3 = x3. Proof. rewrite V_in by lia. reflexivity. Qed.
Lemma V4 : V 4 = y0. Proof. rewrite V_in by lia. reflexivity. Qed.
Lemma V5 : V 5 = y1. Proof. rewrite V_in by lia. reflexivity. Qed.
Lemma V6 : V 6 = y2. Proof. rewrite V_in by lia. reflexivity. Qed.
Lemma V7 : V 7 = y3. Proof. rewrite V_in by lia. reflexivity. Qed.

Lemma V_gate : forall g, In g add44_gates_o -> gate_eqs emin prec V g.
Proof. intros g Hg. unfold V. eapply vals_from_gate; [exact add44_gates_wf | exact Hg]. Qed.

Lemma init_eq : fst (add44_init x0 x1 x2 x3 y0 y1 y2 y3) = map (oval V) init_regs.
Proof.
unfold add44_init, init_regs. cbn [fst map oval].
rewrite V0, V1, V2, V3, V4, V5, V6, V7. reflexivity.
Qed.

Lemma init_fmt : Forall format (fst (add44_init x0 x1 x2 x3 y0 y1 y2 y3)).
Proof.
destruct Hx as [F0 [F1 [F2 [F3 _]]]]. destruct Hy as [G0 [G1 [G2 [G3 _]]]].
unfold add44_init. cbn [fst]. all_cls assumption.
Qed.

Lemma gates_from_add44 : gates_from add44_net 0 init_regs = add44_gates_o.
Proof. reflexivity. Qed.

Lemma ts_run :
  Add44Net.run emin prec (map tsify (map net_gate add44_net)) (add44_init x0 x1 x2 x3 y0 y1 y2 y3) =
    (map (oval V) add44_out, 0 + dsum V add44_net 0) /\
  (forall k a b t', In (k, a, b, t') add44_gates_o -> format (V a) /\ format (V b)) /\
  ((forall a b t', In (KFS, a, b, t') add44_gates_o -> fs_ok (V a) (V b)) ->
     pre_ts emin prec (map net_gate add44_net) (add44_init x0 x1 x2 x3 y0 y1 y2 y3)).
Proof.
rewrite <- gates_from_add44.
pose proof init_eq as E. pose proof init_fmt as F.
unfold add44_init in E, F |- *. cbn [fst] in E, F.
apply (net_inv emin prec Hp3' V add44_net 0 init_regs _ 0 E F add44_reads_ok).
intros g Hg. apply V_gate. rewrite <- gates_from_add44. exact Hg.
Qed.

Lemma V_mult : forall o, mult emin (V o).
Proof.
assert (H : forall o, mult emin (vinit o)).
{ intros o. unfold vinit.
  destruct Hx as [F0 [F1 [F2 [F3 _]]]]. destruct Hy as [G0 [G1 [G2 [G3 _]]]].
  destruct (N.to_nat o) as [|[|[|[|[|[|[|[|n]]]]]]]]; cbn [nth]; try (apply (fmt_emin emin prec); assumption).
  destruct n; apply mult_0. }
intros o. unfold V. exact (vals_from_mult emin prec add44_gates_o vinit H o).
Qed.

Lemma gate_out_fmt : forall k a b t, In (k, a, b, t) add44_gates_o ->
  format (V a) /\ format (V b) /\ format (V (os t)) /\ format (V (oe t)).
Proof.
intros k a b t Hg. destruct ts_run as [_ [TF _]].
destruct (V_gate _ Hg) as [Ec [Es Ee]]. destruct (TF _ _ _ _ Hg) as [Fa Fb].
pose proof (two_sum_exact emin prec ltac:(lia) (V a) (V b) Fa Fb) as [S1 S2].
split; [exact Fa|]. split; [exact Fb|]. split.
- rewrite Es. apply generic_format_round; auto with typeclass_instances.
- assert (E : V (oe t) = snd (Model.two_sum emin prec tie_even (V a) (V b))) by (rewrite Ee, Es, Ec, <- S1; lra).
  rewrite E. exact (fmt_snd_two_sum emin prec (V a) (V b)).
Qed.

(** * The attributes, and the base clauses *)

Section Sigma.
Variable sigma : N -> Z.
Hypothesis S0 : sigma 0%N = 0%Z.
Hypothesis Hs : forall o, (N.to_nat o < 101)%nat -> aok sigma V o.

Lemma aok_lt : forall o, (o < 101)%N -> aok sigma V o.
Proof. intros o L. apply Hs. lia. Qed.

Lemma inputs_0 : inputs_ok emin prec sigma V 0.
Proof.
destruct Hx as [F0 [F1 [F2 [F3 [N0 [N1 N2]]]]]].
unfold inputs_ok. change (0 + 1)%N with 1%N. change (0 + 2)%N with 2%N. change (0 + 3)%N with 3%N.
refine (conj (aok_lt 0 _) (conj (aok_lt 1 _) (conj (aok_lt 2 _) (conj (aok_lt 3 _) _)))); try lia.
rewrite V0, V1, V2, V3. repeat apply conj; assumption.
Qed.

Lemma inputs_4 : inputs_ok emin prec sigma V 4.
Proof.
destruct Hy as [F0 [F1 [F2 [F3 [N0 [N1 N2]]]]]].
unfold inputs_ok. change (4 + 1)%N with 5%N. change (4 + 2)%N with 6%N. change (4 + 3)%N with 7%N.
refine (conj (aok_lt 4 _) (conj (aok_lt 5 _) (conj (aok_lt 6 _) (conj (aok_lt 7 _) _)))); try lia.
rewrite V4, V5, V6, V7. repeat apply conj; assumption.
Qed.

Lemma gates_ok : Forall (gate_ok emin prec sigma V) add44_gates_o.
Proof.
pose proof gates_bounds as GB. rewrite forallb_forall in GB.
apply Forall_forall. intros [[[k a] b] t] Hg.
pose proof (GB _ Hg) as B.
change (((a <? 101)%N && (b <? 101)%N && (oe t <? 101)%N)%bool = true) in B.
repeat rewrite Bool.andb_true_iff in B. destruct B as [[Ba Bb] Be].
apply N.ltb_lt in Ba. apply N.ltb_lt in Bb. apply N.ltb_lt in Be.
destruct (V_gate _ Hg) as [Ec [Es Ee]]. destruct (gate_out_fmt _ _ _ _ Hg) as [Fa [Fb [Fs Fe]]].
unfold gate_ok.
refine (conj (aok_lt a _) (conj (aok_lt b _) (conj (aok_lt (oc t) _) (conj (aok_lt (os t) _)
  (conj (aok_lt (oe t) (Be)) (conj Fa (conj Fb (conj Fs (conj Fe (conj Ec (conj Es Ee)))))))))));
  unfold oc, os, oe in *; lia.
Qed.

Lemma base_ok : Forall (AbsSem.csem prec sigma) base_cls.
Proof. exact (base_sound emin prec Hp3' sigma S0 V inputs_0 inputs_4 gates_ok). Qed.

(* O1 in the run of TwoSum gates *)
Lemma fs_all : forall a b t', In (KFS, a, b, t') add44_gates_o -> fs_ok (V a) (V b).
Proof.
pose proof base_ok as B.
intros a b t' Hin. rewrite add44_gates_eq in Hin. cbn [In] in Hin.
repeat match goal with H : _ \/ _ |- _ => destruct H as [H|H] end.
all: try contradiction. all: try discriminate.
all: injection Hin; intros; subst.
all: apply (crit_fs emin prec Hp3' sigma S0 V); try (apply aok_lt; lia).
- refuted crit5_ok B.
- refuted crit10_ok B.
- refuted crit12_ok B.
- refuted crit13_ok B.
- refuted crit15_ok B.
- refuted crit19_ok B.
- refuted crit22_ok B.
- refuted crit24_ok B.
- refuted crit25_ok B.
- refuted crit26_ok B.
- refuted crit28_ok B.
- refuted crit29_ok B.
- refuted crit30_ok B.
- refuted crit31_ok B.
Qed.

End Sigma.

Lemma sigma_ok : exists sigma : N -> Z, sigma 0%N = 0%Z /\ forall o, (N.to_nat o < 101)%nat -> aok sigma V o.
Proof. exact (sigma_exists V emin V_mult 101). Qed.

(** * The real run is the run of TwoSum gates: O1 *)

Lemma pre_ts_add44 : pre_ts emin prec (map net_gate add44_net) (add44_init x0 x1 x2 x3 y0 y1 y2 y3).
Proof.
destruct sigma_ok as [sigma [S0 Hs]]. destruct ts_run as [_ [_ P]]. apply P. exact (fs_all sigma S0 Hs).
Qed.

Lemma real_run :
  add44_run emin prec x0 x1 x2 x3 y0 y1 y2 y3 = (map (oval V) add44_out, 0 + dsum V add44_net 0) /\
  Add44Net.pre emin prec add44_gates (add44_init x0 x1 x2 x3 y0 y1 y2 y3).
Proof.
destruct ts_run as [R _].
destruct (run_ts emin prec Hp3' (map net_gate add44_net) (add44_init x0 x1 x2 x3 y0 y1 y2 y3) init_fmt
  pre_ts_add44) as [E P].
rewrite add44_net_gates in E, P. unfold add44_run. rewrite E. split; [|exact P].
rewrite <- add44_net_gates. exact R.
Qed.

Theorem O1 : Add44Net.pre emin prec add44_gates (add44_init x0 x1 x2 x3 y0 y1 y2 y3).
Proof using All. exact (proj2 real_run). Qed.

Lemma result_eq : add_4_4 emin prec x0 x1 x2 x3 y0 y1 y2 y3 = (V 90, V 96, V 99, V 100).
Proof.
unfold add_4_4. destruct real_run as [E _]. rewrite E. rewrite add44_out_eq. reflexivity.
Qed.

Lemma dropped_eq : add_4_4_dropped emin prec x0 x1 x2 x3 y0 y1 y2 y3 = V 25 + V 55 + V 70 + V 88.
Proof.
unfold add_4_4_dropped. destruct real_run as [E _]. rewrite E. cbn [snd]. rewrite dsum_add44.
apply Rplus_0_l.
Qed.

(** * O3 *)

Lemma out_fmt : format (V 90) /\ format (V 96) /\ format (V 99) /\ format (V 100).
Proof.
assert (G27 : In (KFS, 78, 84, 27)%N add44_gates_o) by (apply (nth_error_In _ 27); vm_compute; reflexivity).
assert (G29 : In (KFS, 91, 93, 29)%N add44_gates_o) by (apply (nth_error_In _ 29); vm_compute; reflexivity).
assert (G30 : In (KFS, 97, 94, 30)%N add44_gates_o) by (apply (nth_error_In _ 30); vm_compute; reflexivity).
destruct (gate_out_fmt _ _ _ _ G27) as [_ [_ [A _]]]. destruct (gate_out_fmt _ _ _ _ G29) as [_ [_ [B _]]].
destruct (gate_out_fmt _ _ _ _ G30) as [_ [_ [C D]]].
exact (conj A (conj B (conj C D))).
Qed.

Lemma result_norm : normalized_4 emin prec (V 90) (V 96) (V 99) (V 100).
Proof.
destruct sigma_ok as [sigma [S0 Hs]].
destruct out_fmt as [F0 [F1 [F2 F3]]].
assert (A : forall o, (o < 101)%N -> aok sigma V o) by (intros o L; apply Hs; lia).
pose proof (base_ok sigma S0 Hs) as B.
unfold normalized_4, fmt, RN. refine (conj F0 (conj F1 (conj F2 (conj F3 (conj _ (conj _ _)))))).
- apply (o3_norm emin prec Hp3' sigma S0 V 90 96 (A 90%N ltac:(lia)) (A 96%N ltac:(lia)) F0 F1).
  refuted o3_0_ok B.
- apply (o3_norm emin prec Hp3' sigma S0 V 96 99 (A 96%N ltac:(lia)) (A 99%N ltac:(lia)) F1 F2).
  refuted o3_1_ok B.
- apply (o3_norm emin prec Hp3' sigma S0 V 99 100 (A 99%N ltac:(lia)) (A 100%N ltac:(lia)) F2 F3).
  refuted o3_2_ok B.
Qed.

Theorem O3 : let '(z0, z1, z2, z3) := add_4_4 emin prec x0 x1 x2 x3 y0 y1 y2 y3 in
  normalized_4 emin prec z0 z1 z2 z3.
Proof using All. rewrite result_eq. exact result_norm. Qed.

(** * O2 *)

Lemma o2_errors : Rabs (V 25 + V 55 + V 70 + V 88) <= 16 * u prec ^ 4 * Rabs (V 90).
Proof.
destruct sigma_ok as [sigma [S0 Hs]].
assert (A : forall o, (o < 101)%N -> aok sigma V o) by (intros o L; apply Hs; lia).
pose proof (base_ok sigma S0 Hs) as B.
assert (C1 : Rabs (V 25) <= bpow radix2 2 * 2 * u prec ^ 4 * Rabs (V 90)).
{ apply e_bound. apply (o2r_bound emin prec Hp3' sigma S0 V 25 90 2 (A 25%N ltac:(lia)) (A 90%N ltac:(lia))).
  refuted o2r_6_2_ok B. }
assert (C2 : Rabs (V 55) <= bpow radix2 1 * 2 * u prec ^ 4 * Rabs (V 90)).
{ apply e_bound. apply (o2r_bound emin prec Hp3' sigma S0 V 55 90 1 (A 55%N ltac:(lia)) (A 90%N ltac:(lia))).
  refuted o2r_16_1_ok B. }
assert (C3 : Rabs (V 70) <= bpow radix2 0 * 2 * u prec ^ 4 * Rabs (V 90)).
{ apply e_bound. apply (o2r_bound emin prec Hp3' sigma S0 V 70 90 0 (A 70%N ltac:(lia)) (A 90%N ltac:(lia))).
  refuted o2r_21_0_ok B. }
assert (C4 : Rabs (V 88) <= bpow radix2 0 * 2 * u prec ^ 4 * Rabs (V 90)).
{ apply e_bound. apply (o2r_bound emin prec Hp3' sigma S0 V 88 90 0 (A 88%N ltac:(lia)) (A 90%N ltac:(lia))).
  refuted o2r_27_0_ok B. }
exact (o2_sum _ _ _ _ _ _ C1 C2 C3 C4).
Qed.

Theorem O2 : Rabs (add_4_4_dropped emin prec x0 x1 x2 x3 y0 y1 y2 y3)
  <= 16 / (1 - 2 * u prec) * u prec ^ 4 * Rabs ((x0 + x1 + x2 + x3) + (y0 + y1 + y2 + y3)).
Proof using All.
pose proof (add_4_4_value emin prec ltac:(lia) x0 x1 x2 x3 y0 y1 y2 y3 init_fmt O1) as Val.
rewrite result_eq in Val. cbv beta iota in Val. rewrite dropped_eq in Val. rewrite dropped_eq, <- Val.
destruct result_norm as [F0 [F1 [F2 [F3 [N0 [N1 N2]]]]]].
exact (o2_final _ _ _ _ _ _ (u_pos prec) (u_small prec Hp3')
  (norm_bound emin prec Hp3' _ _ F0 F1 N0) (norm_bound emin prec Hp3' _ _ F1 F2 N1)
  (norm_bound emin prec Hp3' _ _ F2 F3 N2) o2_errors).
Qed.

End Top.

(** * The theorems *)

Theorem add_4_4_proved : add_4_4_spec 18 (fun p => 16 / (1 - 2 * u p)).
Proof.
apply add_4_4_correct_from; [lia | | |]; intros emin prec Hp x0 x1 x2 x3 y0 y1 y2 y3 Hx Hy;
  assert (Hg : Prec_gt_0 prec) by (unfold Prec_gt_0; lia).
- exact (O1 emin prec Hp x0 x1 x2 x3 y0 y1 y2 y3 Hx Hy).
- exact (O2 emin prec Hp x0 x1 x2 x3 y0 y1 y2 y3 Hx Hy).
- exact (O3 emin prec Hp x0 x1 x2 x3 y0 y1 y2 y3 Hx Hy).
Qed.

(* x - y: the sum with the negation of y (gen/kernels/sub_4_4.kernel) *)
Definition sub_4_4 (emin prec : Z) (x0 x1 x2 x3 y0 y1 y2 y3 : R) : R * R * R * R :=
  add_4_4 emin prec x0 x1 x2 x3 (- y0) (- y1) (- y2) (- y3).

Definition sub_4_4_spec (pmin : Z) (c : Z -> R) : Prop :=
  forall emin prec : Z, (pmin <= prec)%Z ->
  forall x0 x1 x2 x3 y0 y1 y2 y3 : R,
  normalized_4 emin prec x0 x1 x2 x3 ->
  normalized_4 emin prec y0 y1 y2 y3 ->
  let '(z0, z1, z2, z3) := sub_4_4 emin prec x0 x1 x2 x3 y0 y1 y2 y3 in
  normalized_4 emin prec z0 z1 z2 z3 /\
  Rabs ((z0 + z1 + z2 + z3) - ((x0 + x1 + x2 + x3) - (y0 + y1 + y2 + y3)))
    <= c prec * u prec ^ 4 * Rabs ((x0 + x1 + x2 + x3) - (y0 + y1 + y2 + y3)).

Lemma normalized_4_opp : forall emin prec y0 y1 y2 y3, normalized_4 emin prec y0 y1 y2 y3 ->
  normalized_4 emin prec (- y0) (- y1) (- y2) (- y3).
Proof.
intros emin prec y0 y1 y2 y3 [F0 [F1 [F2 [F3 [N0 [N1 N2]]]]]].
unfold normalized_4, fmt in *.
repeat split; try (apply generic_format_opp; assumption).
- rewrite <- Ropp_plus_distr, RN_opp, <- N0. reflexivity.
- rewrite <- Ropp_plus_distr, RN_opp, <- N1. reflexivity.
- rewrite <- Ropp_plus_distr, RN_opp, <- N2. reflexivity.
Qed.

Theorem sub_4_4_proved : sub_4_4_spec 18 (fun p => 16 / (1 - 2 * u p)).
Proof.
intros emin prec Hp x0 x1 x2 x3 y0 y1 y2 y3 Hx Hy.
pose proof (add_4_4_proved emin prec Hp x0 x1 x2 x3 (- y0) (- y1) (- y2) (- y3) Hx (normalized_4_opp _ _ _ _ _ _ Hy))
  as H.
unfold sub_4_4. destruct (add_4_4 emin prec x0 x1 x2 x3 (- y0) (- y1) (- y2) (- y3)) as [[[z0 z1] z2] z3].
replace ((x0 + x1 + x2 + x3) - (y0 + y1 + y2 + y3)) with ((x0 + x1 + x2 + x3) + (- y0 + - y1 + - y2 + - y3))
  by ring.
exact H.
Qed.
