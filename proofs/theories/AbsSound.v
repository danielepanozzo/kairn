(* Part of the proof of the four-limb sum add_4_4 (Add44.v), from step E3 of experiments/expansion4
   (README.md, where the method is described).

   The soundness of the clauses of AbsClauses.v: for the values of the objects of a run (val) and their
   attributes (sigma: the attributes of object o are the variables 8 o + 1 .. 8 o + 7 of AbsClauses.v, those
   of 0 being fixed to Z = 1 and 0 else), every clause the generator writes holds. Each family of
   clauses follows from the facts of AbsFacts1.v and AbsFacts2.v by integer arithmetic (lia). *)
From Stdlib Require Import Reals ZArith List Lia Lra.
From Flocq Require Import Core.
From Kairn.Gen Require Import Model Statements.
From Kairn Require Import Add44Net DlCheck AbsAttr AbsFacts1 AbsFacts2 AbsClauses AbsSem.
Import ListNotations.
Open Scope R_scope.

(** * Tactics *)

Lemma imp_and1 {A B C : Prop} : (A -> B /\ C) -> (A -> B) /\ (A -> C).
Proof. tauto. Qed.
Lemma imp_and2 {A A' B C : Prop} : (A -> A' -> B /\ C) -> (A -> A' -> B) /\ (A -> A' -> C).
Proof. tauto. Qed.
Lemma imp_and3 {A A' A'' B C : Prop} : (A -> A' -> A'' -> B /\ C) -> (A -> A' -> A'' -> B) /\ (A -> A' -> A'' -> C).
Proof. tauto. Qed.

(* split a fact into conjunctions of implications with one conclusion each *)
Ltac split_hyp H :=
  lazymatch type of H with
  | _ /\ _ => let H1 := fresh "F" in let H2 := fresh "F" in destruct H as [H1 H2]; split_hyp H1; split_hyp H2
  | ?A -> ?A' -> ?A'' -> _ /\ _ => apply imp_and3 in H; split_hyp H
  | ?A -> ?A' -> _ /\ _ => apply imp_and2 in H; split_hyp H
  | ?A -> _ /\ _ => apply imp_and1 in H; split_hyp H
  | _ => idtac
  end.

Lemma not_or2 {A B : Prop} : ~ (A \/ B) -> ~ A /\ ~ B.
Proof. tauto. Qed.

(* split the negation of a disjunction into negations *)
Ltac split_neg :=
  repeat match goal with H : ~ (_ \/ _) |- _ => apply not_or2 in H; destruct H end.

Ltac is_prop_imp H :=
  lazymatch type of H with ?A -> ?B => lazymatch type of A with Prop => lazymatch type of B with Prop => idtac end end end.
Ltac clear_imps := repeat match goal with H : ?A -> ?B |- _ => is_prop_imp H; clear H end.
Ltac clear_imps_but H :=
  repeat match goal with H' : ?A -> ?B |- _ => tryif constr_eq H' H then fail else (is_prop_imp H'; clear H') end.
Ltac clear_imps_but2 H1 H2 :=
  repeat match goal with H' : ?A -> ?B |- _ =>
    tryif constr_eq H' H1 then fail else tryif constr_eq H' H2 then fail else (is_prop_imp H'; clear H') end.

(* a clause (a disjunction of linear constraints) from the facts in the context: with no implication,
   with one, then with two *)
Ltac cl1 :=
  first
  [ solve [clear_imps; lia]
  | match goal with H : ?A -> ?B |- _ => is_prop_imp H; solve [clear_imps_but H; lia] end ].

Ltac cbn_lits := cbn [AbsSem.csem AbsSem.lsem isz nz pos npos le ng eqv rx ry rc0 rc1 rp negb app].

Ltac forall_cls :=
  match goal with
  | |- Forall _ [] => apply Forall_nil
  | |- Forall _ (_ :: _) =>
      apply Forall_cons;
      [cbn_lits; first [cl1 | match goal with |- ?G => idtac "FAILED CLAUSE:" G end; fail 2] | forall_cls]
  end.

Section Bridge.
Variables emin prec : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.
Hypothesis Hp3 : (3 <= prec)%Z.
Variable sigma : N -> Z.
Hypothesis S0 : sigma 0%N = 0%Z.
Variable val : N -> R.

Notation fexp := (FLT_exp emin prec).
Notation format := (generic_format radix2 fexp).
Notation rnd := (round radix2 fexp (Znearest tie_even)).
Notation csem := (csem prec sigma).
Notation lsem := (lsem prec sigma).

Definition att_of (o : N) : att :=
  mkAtt (sigma (va 0 o)) (sigma (va 1 o)) (sigma (va 2 o)) (sigma (va 3 o)) (sigma (va 4 o))
        (sigma (va 5 o)) (sigma (va 6 o)).
Definition zero_att : att := mkAtt 1 0 0 0 0 0 0.

(* the attributes of object o are those of its value, those of 0 being fixed *)
Definition aok (o : N) : Prop := att_ok (val o) (att_of o) /\ (val o = 0 -> att_of o = zero_att).

Ltac cbn_cl := cbn [AbsSem.csem AbsSem.lsem isz nz pos npos le ng eqv rx ry rc0 rc1 rp negb app zl qA qQ qR qv qo
  qz qw qobj aZ aS aM aV aH aN aL att_of zero_att] in *.

(* the integer facts of one object *)
Lemma aok_int : forall o, aok o ->
  ((0 <= sigma (va 0 o) <= 1 /\ 0 <= sigma (va 1 o) <= 1 /\ (sigma (va 0 o) = 1 -> sigma (va 1 o) = 0))%Z /\
  (sigma (va 0 o) = 1 -> sigma (va 2 o) = 0 /\ sigma (va 3 o) = 0 /\ sigma (va 4 o) = 0 /\
     sigma (va 5 o) = 0 /\ sigma (va 6 o) = 0)%Z /\
  (sigma (va 0 o) = 0 ->
    sigma (va 3 o) <= sigma (va 2 o) - 1 /\ sigma (va 2 o) - 1 <= sigma (va 4 o) <= sigma (va 2 o) /\
    (sigma (va 2 o) - sigma (va 3 o) >= 2 -> sigma (va 4 o) = sigma (va 2 o)) /\
    (sigma (va 2 o) - sigma (va 3 o) <= 1 -> sigma (va 4 o) = sigma (va 2 o) - 1) /\
    sigma (va 5 o) <= sigma (va 2 o) - 1 /\ sigma (va 3 o) <= sigma (va 5 o) /\
    (sigma (va 2 o) - sigma (va 3 o) >= 2 -> sigma (va 5 o) <= sigma (va 2 o) - 2) /\
    (sigma (va 2 o) - sigma (va 3 o) <= 1 -> sigma (va 5 o) >= sigma (va 2 o) - 1) /\
    sigma (va 6 o) <= sigma (va 2 o) - 1 /\
    (sigma (va 2 o) - sigma (va 3 o) >= 2 -> sigma (va 6 o) >= sigma (va 3 o) + 1) /\
    (sigma (va 2 o) - sigma (va 3 o) <= 1 -> sigma (va 6 o) = sigma (va 3 o) - 1) /\
    (sigma (va 6 o) >= sigma (va 2 o) - 1 -> sigma (va 5 o) <= sigma (va 2 o) - 2) /\
    (sigma (va 6 o) <= sigma (va 2 o) - 2 -> sigma (va 5 o) >= sigma (va 2 o) - 2))%Z).
Proof.
intros o [H Hz]. pose proof (base_facts _ _ H) as B. cbn [att_of aZ aS aM aV aH aN aL] in B.
destruct B as [B1 B2]. split; [exact B1|split; [|exact B2]].
intros E. assert (Ev : val o = 0) by (apply (att_Z1 _ _ H); exact E).
specialize (Hz Ev). unfold att_of, zero_att in Hz. injection Hz. lia.
Qed.

Ltac facts_obj o H :=
  let F := fresh "FO" in pose proof (aok_int o H) as F; split_hyp F.
(* only the ranges of Z and S *)
Ltac ranges_obj o H :=
  let F := fresh "FO" in pose proof (proj1 (aok_int o H)) as F; split_hyp F.

(* a format number has at most prec significant bits *)
Lemma fmt_MV : forall x t, format x -> att_ok x t -> aZ t = 0%Z -> (aM t - aV t <= prec)%Z.
Proof.
intros x t Fx H Z0.
assert (Hx : x <> 0) by (intros E; apply att_x0 in H; [lia | exact E]).
destruct H as [_ [_ H]]. destruct (H Hx) as [HM [Hv _]].
assert (Hm : mult (aM t - prec) x).
{ apply (multk_fmt emin prec); auto. unfold cexp. rewrite <- HM. unfold FLT_exp. lia. }
assert (aM t - prec <= aV t)%Z by (eapply AbsFacts1.isval_ge; eauto). lia.
Qed.

(** * One object *)

Lemma obj_cls_sound : forall o (fmt : bool), aok o -> (fmt = true -> format (val o)) ->
  Forall csem (obj_cls o fmt).
Proof.
intros o fmt Ho Hf.
assert (HMV : fmt = true -> sigma (va 0 o) = 0%Z -> (sigma (va 2 o) - sigma (va 3 o) <= prec)%Z).
{ intros Ef Z0. exact (fmt_MV (val o) (att_of o) (Hf Ef) (proj1 Ho) Z0). }
facts_obj o Ho. clear Hf.
destruct fmt; [specialize (HMV eq_refl) | clear HMV]; unfold obj_cls; cbn_cl; forall_cls.
Qed.

(** * Two objects of the same value *)

Lemma same0_sound : forall a b, aok a -> aok b -> val a = val b -> Forall csem (same0 a b).
Proof.
intros a b Ha Hb E.
destruct (att_unique_ZS (val a) (att_of a) (att_of b) (proj1 Ha) ltac:(rewrite E; exact (proj1 Hb))) as [EZ ES].
assert (Hnz : sigma (va 0 a) = 0%Z -> att_of a = att_of b).
{ intros Z0. apply (att_unique (val a)); [exact (proj1 Ha) | rewrite E; exact (proj1 Hb) |].
  intros E0. pose proof (att_x0 _ _ (proj1 Ha) E0) as E1. cbn in E1. lia. }
assert (Hnz' : sigma (va 0 a) = 0%Z ->
  sigma (va 2 a) = sigma (va 2 b) /\ sigma (va 3 a) = sigma (va 3 b) /\ sigma (va 4 a) = sigma (va 4 b) /\
  sigma (va 5 a) = sigma (va 5 b) /\ sigma (va 6 a) = sigma (va 6 b)).
{ intros Z0. specialize (Hnz Z0). unfold att_of in Hnz. injection Hnz. lia. }
clear Hnz. facts_obj a Ha. cbn [att_of aZ aS] in EZ, ES.
unfold same0; cbn_cl; forall_cls.
Qed.

Lemma same_sound : forall pre a b, aok a -> aok b -> (~ csem pre -> val a = val b) -> Forall csem (same pre a b).
Proof. intros pre a b Ha Hb H. apply Forall_pfx. intros Hn. apply same0_sound; auto. Qed.

(** * Sums of nonnegative quantities *)

Definition zsem (z : option rlit) : Prop := match z with Some l => lsem l | None => False end.
Definition qok (Q : qty) : Prop := match qz Q with Some l => rp l = true /\ rc1 l = 0%Z | None => True end.
Definition qsem (Q : qty) (r : R) : Prop :=
  qty_ok r (zsem (qz Q)) (sigma (qv Q) + qo Q) (sigma (qw Q)) /\
  match qobj Q with
  | Some o => r = Rabs (val o) /\ aok o /\ qv Q = va 2 o /\ qo Q = 0%Z /\ qz Q = Some (isz o)
  | None => True
  end.

(* X = Y + |z|, X a power of two and |z| in the binade below it: Y = q_z (if z = 0, Y = X = 1) *)
Lemma powq_gen : forall xr yr z vX oX zX wX vY oY zY wY,
  xr = yr + Rabs (val z) -> aok z ->
  qty_ok xr zX (sigma vX + oX) (sigma wX) -> qty_ok yr zY (sigma vY + oY) (sigma wY) ->
  ~ zX -> (sigma wX >= sigma vX + oX - 1)%Z -> ~ zY -> (sigma (va 2 z) = sigma vX + oX - 1)%Z ->
  (sigma vY + oY = sigma (va 5 z) + 1)%Z.
Proof.
intros xr yr z vX oX zX wX vY oY zY wY E Hz HX HY nX pX nY adj.
destruct (Req_dec (val z) 0) as [Z0 | Z0].
- pose proof (aok_int z Hz) as F. destruct F as [_ [F _]].
  pose proof (att_x0 _ _ (proj1 Hz) Z0) as Zz. cbn in Zz. specialize (F Zz).
  rewrite Z0, Rabs_R0, Rplus_0_r in E. subst xr.
  destruct HX as [_ [HX1 HX2]]. destruct HY as [_ [HY1 HY2]].
  assert (yr <> 0) by (intros E0; apply HX1 in E0; contradiction).
  destruct (HX2 H) as [M1 _]. destruct (HY2 H) as [M2 _]. lia.
- pose proof (att_xnz _ _ (proj1 Hz) Z0) as Zz.
  assert (Mz : aM (att_of z) = mag radix2 (Rabs (val z))).
  { destruct (proj1 Hz) as [_ [_ H]]. destruct (H Z0) as [HM _]. rewrite HM. now rewrite mag_abs. }
  cbn [att_of aM] in Mz.
  apply (plus_powq xr yr (val z) (att_of z) zX zY (sigma vX + oX)%Z (sigma vY + oY)%Z (sigma wX) (sigma wY)
    E HX HY (proj1 Hz) nX pX nY Zz). cbn. lia.
Qed.

Lemma plus0_sound : forall X Y Z xr yr zr, qok X -> qok Y -> qok Z ->
  xr = yr + zr -> qsem X xr -> qsem Y yr -> qsem Z zr -> Forall csem (plus0 X Y Z).
Proof.
intros [vX oX zX wX objX] [vY oY zY wY objY] [vZ oZ zZ wZ objZ] xr yr zr QX QY QZ E [HX OX] [HY OY] [HZ OZ].
unfold qok in QX, QY, QZ; cbn [qz qv qo qw qobj] in *.
pose proof (plus_facts xr yr zr _ _ _ _ _ _ _ _ _ E HX HY HZ) as PF.
assert (PQZ : match objZ with Some z => ~ zsem zX -> (sigma wX >= sigma vX + oX - 1)%Z -> ~ zsem zY ->
    (sigma (va 2 z) = sigma vX + oX - 1)%Z -> (sigma vY + oY = sigma (va 5 z) + 1)%Z | None => True end).
{ destruct objZ as [z|]; auto. destruct OZ as [Ez [Hz _]].
  apply (powq_gen xr yr z vX oX _ wX vY oY _ wY); auto. now rewrite E, Ez. }
assert (PQY : match objY with Some z => ~ zsem zX -> (sigma wX >= sigma vX + oX - 1)%Z -> ~ zsem zZ ->
    (sigma (va 2 z) = sigma vX + oX - 1)%Z -> (sigma vZ + oZ = sigma (va 5 z) + 1)%Z | None => True end).
{ destruct objY as [z|]; auto. destruct OY as [Ez [Hz _]].
  apply (powq_gen xr zr z vX oX _ wX vZ oZ _ wZ); auto. rewrite E, Ez. ring. }
clear HX HY HZ E OX.
destruct objY as [y|];
  [destruct OY as [_ [Hy [-> [-> ->]]]]; facts_obj y Hy|];
  (destruct objZ as [z|]; [destruct OZ as [_ [Hz [-> [-> ->]]]]; facts_obj z Hz|]);
  try clear OY; try clear OZ;
  (destruct zX as [[x1 y1 c1 d1 [|]]|]; cbn in QX; try (destruct QX; discriminate));
  (try (destruct zY as [[x2 y2 c2 d2 [|]]|]; cbn in QY; try (destruct QY; discriminate)));
  (try (destruct zZ as [[x3 y3 c3 d3 [|]]|]; cbn in QZ; try (destruct QZ; discriminate)));
  repeat match goal with H : true = true /\ _ |- _ => destruct H as [_ H]; subst end;
  split_hyp PF;
  unfold plus0, plus_pow, plus_far, zsem in *; cbn_cl; forall_cls.
Qed.

(** * The quantities of an object *)

Definition rA (o : N) : R := AbsAttr.qA (val o) (att_of o).
Definition rQ (o : N) : R := AbsAttr.qQ (val o) (att_of o).
Definition rR (o : N) : R := AbsAttr.qR (val o) (att_of o).

Lemma aok_z : forall o, aok o -> val o <> 0 -> sigma (va 0 o) = 0%Z.
Proof. intros o H E. exact (att_xnz _ _ (proj1 H) E). Qed.
Lemma aok_nz : forall o, aok o -> sigma (va 0 o) = 0%Z -> val o <> 0.
Proof. intros o H Z0 E. pose proof (att_x0 _ _ (proj1 H) E) as Z1. cbn in Z1. lia. Qed.
Lemma aok_0 : forall o, aok o -> val o = 0 -> sigma (va 0 o) = 1%Z.
Proof. intros o H E. exact (att_x0 _ _ (proj1 H) E). Qed.

Lemma qty_conv : forall X z z' m m' w w', qty_ok X z m w -> (z <-> z') -> m = m' -> w = w' -> qty_ok X z' m' w'.
Proof. intros X z z' m m' w w' [H1 [H2 H3]] Hz -> ->. split; [exact H1|split; [rewrite <- Hz; exact H2|exact H3]]. Qed.

Lemma qsem_A : forall o, aok o -> qsem (AbsClauses.qA o) (rA o).
Proof.
intros o H. pose proof (aok_int o H) as [[F1 _] _]. split.
- eapply qty_conv; [exact (qA_ok _ _ (proj1 H)) | | cbn; ring | reflexivity].
  cbn; lia.
- cbn. split; [reflexivity|split; [exact H|split; [reflexivity|split; reflexivity]]].
Qed.

Lemma qsem_Q : forall o, aok o -> val o <> 0 -> qsem (AbsClauses.qQ o) (rQ o).
Proof.
intros o H E. split; [|exact I].
eapply qty_conv; [exact (qQ_ok _ _ (proj1 H) E) | | reflexivity | reflexivity]. cbn. tauto.
Qed.

Lemma qsem_R : forall o, aok o -> val o <> 0 -> qsem (AbsClauses.qR o) (rR o).
Proof.
intros o H E. split; [|exact I].
eapply qty_conv; [exact (qR_ok _ _ (proj1 H) E) | | cbn; ring | reflexivity]. cbn. lia.
Qed.

Lemma qok_A : forall o, qok (AbsClauses.qA o). Proof. intros. cbn. auto. Qed.
Lemma qok_Q : forall o, qok (AbsClauses.qQ o). Proof. intros. cbn. auto. Qed.
Lemma qok_R : forall o, qok (AbsClauses.qR o). Proof. intros. cbn. auto. Qed.

Lemma plus_sound : forall pre X Y Z, qok X -> qok Y -> qok Z ->
  (~ csem pre -> exists xr yr zr, xr = yr + zr /\ qsem X xr /\ qsem Y yr /\ qsem Z zr) ->
  Forall csem (plus pre X Y Z).
Proof.
intros pre X Y Z QX QY QZ H. apply Forall_pfx. intros Hn.
destruct (H Hn) as [xr [yr [zr [E [HX [HY HZ]]]]]]. eapply plus0_sound; eauto.
Qed.

(* the plus clauses of an identity between quantities *)
Ltac plus_by id :=
  apply plus_sound; [apply qok_A || apply qok_Q || apply qok_R ..|];
  intros Hn; cbn_cl;
  eexists _, _, _; split; [apply id | split; [|split]];
  first [apply qsem_A | apply qsem_Q | apply qsem_R]; auto.

Lemma Forall_app2 : forall (P : rclause -> Prop) l1 l2, Forall P l1 -> Forall P l2 -> Forall P (l1 ++ l2).
Proof. intros. apply Forall_app. now split. Qed.

(** * An exact sum c = a + b *)

Section SumCase.
Variables c u w : N.
Hypothesis Hu : aok u.
Hypothesis Hw : aok w.
Hypothesis Hc : aok c.
Hypothesis E : val c = val u + val w.
Hypothesis Ku : exists k, mult k (val u).
Hypothesis Kw : exists k, mult k (val w).

Ltac sum_facts_in :=
  pose proof (sum_facts (val u) (val w) (val c) (att_of u) (att_of w) (att_of c) E (proj1 Hu) (proj1 Hw) (proj1 Hc)
    Ku Kw) as SF;
  destruct SF as [_ [_ SF]]; cbn [att_of aZ aS aM aV aH aN aL] in SF; split_hyp SF;
  facts_obj u Hu; facts_obj w Hw; facts_obj c Hc.

(* the identity lemmas of AbsFacts1 for c = u + w, u and w nonzero *)
Ltac idc lem := apply (lem (val u) (val w) (val c) (att_of u) (att_of w) (att_of c) E (proj1 Hu) (proj1 Hw) (proj1 Hc)
  Ku Kw); cbn [att_of aZ aS aM aV aH aN aL]; lia.

Lemma same_nz : sigma (va 0 u) = 0%Z -> sigma (va 0 w) = 0%Z -> sigma (va 1 u) = sigma (va 1 w) ->
  sigma (va 0 c) = 0%Z.
Proof.
intros Zu Zw Su.
pose proof (sum_facts (val u) (val w) (val c) (att_of u) (att_of w) (att_of c) E (proj1 Hu) (proj1 Hw) (proj1 Hc)
    Ku Kw) as SF. cbn [att_of aZ aS] in SF. tauto.
Qed.

Lemma sum_same_uw_sound : forall pre,
  (~ csem pre -> sigma (va 0 u) = 0%Z /\ sigma (va 0 w) = 0%Z /\ sigma (va 1 u) = sigma (va 1 w)) ->
  Forall csem (sum_same_uw pre c u w).
Proof.
intros pre Hpre. unfold sum_same_uw.
repeat apply Forall_app2.
- apply plus_sound; [apply qok_R | apply qok_R | apply qok_A |]. intros Hn.
  rewrite !csem_app in Hn. cbn_cl.
  destruct (Hpre ltac:(tauto)) as [Zu [Zw Su]].
  exists (rR c), (rR u), (rA w). split; [|split; [|split]].
  + apply (id_same_nocarry (val u) (val w) (val c) (att_of u) (att_of w) (att_of c) E (proj1 Hu) (proj1 Hw)
      (proj1 Hc) Ku Kw); cbn [att_of aZ aS aM]; clear_imps; lia.
  + apply qsem_R; auto. apply aok_nz; auto. now apply same_nz.
  + apply qsem_R; auto. apply aok_nz; auto.
  + apply qsem_A; auto.
- apply plus_sound; [apply qok_Q | apply qok_Q | apply qok_A |]. intros Hn.
  rewrite !csem_app in Hn. cbn_cl.
  destruct (Hpre ltac:(tauto)) as [Zu [Zw Su]].
  exists (rQ u), (rQ c), (rA w). split; [|split; [|split]].
  + apply (id_same_nocarry (val u) (val w) (val c) (att_of u) (att_of w) (att_of c) E (proj1 Hu) (proj1 Hw)
      (proj1 Hc) Ku Kw); cbn [att_of aZ aS aM]; clear_imps; lia.
  + apply qsem_Q; auto. apply aok_nz; auto.
  + apply qsem_Q; auto. apply aok_nz; auto. now apply same_nz.
  + apply qsem_A; auto.
- apply plus_sound; [apply qok_A | apply qok_R | apply qok_Q |]. intros Hn.
  rewrite !csem_app in Hn. cbn_cl.
  destruct (Hpre ltac:(tauto)) as [Zu [Zw Su]].
  exists (rA w), (rR c), (rQ u). split; [|split; [|split]].
  + apply (id_same_carry (val u) (val w) (val c) (att_of u) (att_of w) (att_of c) E (proj1 Hu) (proj1 Hw)
      (proj1 Hc) Ku Kw); cbn [att_of aZ aS aM]; clear_imps; lia.
  + apply qsem_A; auto.
  + apply qsem_R; auto. apply aok_nz; auto. now apply same_nz.
  + apply qsem_Q; auto. apply aok_nz; auto.
Qed.

Lemma opp_nz : sigma (va 0 u) = 0%Z -> sigma (va 0 w) = 0%Z -> sigma (va 1 u) <> sigma (va 1 w) ->
  (sigma (va 2 w) < sigma (va 2 u))%Z -> sigma (va 0 c) = 0%Z /\ sigma (va 1 c) = sigma (va 1 u).
Proof.
intros Zu Zw Su Mw.
pose proof (sum_facts (val u) (val w) (val c) (att_of u) (att_of w) (att_of c) E (proj1 Hu) (proj1 Hw) (proj1 Hc)
    Ku Kw) as SF. cbn [att_of aZ aS aM] in SF. tauto.
Qed.

Ltac pre_of Hpre := destruct (Hpre ltac:(tauto)) as [Zu [Zw [Su Sw]]]; split_neg;
  repeat match goal with H : ~ AbsSem.csem _ _ ?x |- _ => is_var x; clear H end;
  ranges_obj c Hc; ranges_obj u Hu; ranges_obj w Hw.

Lemma sum_opp_uw_sound : forall pre eqM (pu : bool),
  (eqM = eqv (va 2 u) (va 2 w) \/ eqM = eqv (va 2 w) (va 2 u)) ->
  (~ csem pre -> sigma (va 0 u) = 0%Z /\ sigma (va 0 w) = 0%Z /\
      sigma (va 1 u) = (if pu then 1 else 0)%Z /\ sigma (va 1 w) = (if pu then 0 else 1)%Z) ->
  Forall csem (sum_opp_uw pre eqM c u w (if pu then npos c else pos c) (if pu then pos c else npos c)).
Proof.
intros pre eqM pu HeqM Hpre.
assert (Nu : ~ csem pre -> val u <> 0) by (intros Hn; apply aok_nz; auto; apply (Hpre Hn)).
assert (Nw : ~ csem pre -> val w <> 0) by (intros Hn; apply aok_nz; auto; apply (Hpre Hn)).
assert (Eq : ~ csem eqM -> sigma (va 2 u) = sigma (va 2 w)).
{ intros Hn. destruct HeqM as [-> | ->]; cbn_cl; lia. }
clear HeqM.
unfold sum_opp_uw; cbv zeta.
apply Forall_app2; [|apply Forall_app2; [|apply Forall_app2; [|apply Forall_app2; [|apply Forall_app2;
  [|apply Forall_app2; [|apply Forall_app2; [|apply Forall_app2]]]]]]].
- (* |u| = |c| + |w| *)
  apply plus_sound; [apply qok_A | apply qok_A | apply qok_A |]. intros Hn. rewrite !csem_app in Hn.
  pose proof (Nu ltac:(tauto)). pose proof (Nw ltac:(tauto)).
  pre_of Hpre. cbn_cl.
  exists (rA u), (rA c), (rA w). split; [|split; [|split]]; [|apply qsem_A; auto ..].
  apply (id_opp (val u) (val w) (val c) (att_of u) (att_of w) (att_of c) E (proj1 Hu) (proj1 Hw)
    (proj1 Hc) Ku Kw); cbn [att_of aZ aS]; destruct pu; cbn_cl; clear_imps; lia.
- apply plus_sound; [apply qok_R | apply qok_A | apply qok_R |]. intros Hn. rewrite !csem_app in Hn.
  pose proof (Nu ltac:(tauto)). pose proof (Nw ltac:(tauto)). pose proof (Eq ltac:(tauto)).
  pre_of Hpre. cbn_cl.
  exists (rR u), (rA c), (rR w). split; [|split; [|split]]; [|apply qsem_R; auto|apply qsem_A; auto|apply qsem_R; auto].
  apply (id_opp_eq (val u) (val w) (val c) (att_of u) (att_of w) (att_of c) E (proj1 Hu) (proj1 Hw)
    (proj1 Hc) Ku Kw); cbn [att_of aZ aS aM]; destruct pu; cbn_cl; clear_imps; lia.
- apply plus_sound; [apply qok_Q | apply qok_A | apply qok_Q |]. intros Hn. rewrite !csem_app in Hn.
  pose proof (Nu ltac:(tauto)). pose proof (Nw ltac:(tauto)). pose proof (Eq ltac:(tauto)).
  pre_of Hpre. cbn_cl.
  exists (rQ w), (rA c), (rQ u). split; [|split; [|split]]; [|apply qsem_Q; auto|apply qsem_A; auto|apply qsem_Q; auto].
  apply (id_opp_eq (val u) (val w) (val c) (att_of u) (att_of w) (att_of c) E (proj1 Hu) (proj1 Hw)
    (proj1 Hc) Ku Kw); cbn [att_of aZ aS aM]; destruct pu; cbn_cl; clear_imps; lia.
- (* M_w < M_u: c has the sign of u *)
  apply (Forall_pfx prec sigma pre [[ng (le (va 2 w) (va 2 u) (-1) 0); nz c];
                         [ng (le (va 2 w) (va 2 u) (-1) 0); if pu then pos c else npos c]]).
  intros Hn. pre_of Hpre.
  assert (O : (sigma (va 2 w) < sigma (va 2 u))%Z -> sigma (va 0 c) = 0%Z /\ sigma (va 1 c) = sigma (va 1 u)).
  { intros. apply opp_nz; auto. destruct pu; clear_imps; lia. }
  clear_imps_but O. destruct pu; cbn_lits; forall_cls.
- apply plus_sound; [apply qok_R | apply qok_R | apply qok_A |]. intros Hn. rewrite !csem_app in Hn.
  pose proof (Nu ltac:(tauto)). pose proof (Nw ltac:(tauto)).
  pre_of Hpre. cbn_cl.
  assert (Nc : val c <> 0).
  { apply aok_nz; auto. apply opp_nz; auto; destruct pu; cbn_cl; clear_imps; lia. }
  exists (rR u), (rR c), (rA w). split; [|split; [|split]]; [|apply qsem_R; auto|apply qsem_R; auto|apply qsem_A; auto].
  apply (id_opp_noborrow (val u) (val w) (val c) (att_of u) (att_of w) (att_of c) E (proj1 Hu) (proj1 Hw)
    (proj1 Hc) Ku Kw); cbn [att_of aZ aS aM]; destruct pu; cbn_cl; clear_imps; lia.
- apply plus_sound; [apply qok_Q | apply qok_Q | apply qok_A |]. intros Hn. rewrite !csem_app in Hn.
  pose proof (Nu ltac:(tauto)). pose proof (Nw ltac:(tauto)).
  pre_of Hpre. cbn_cl.
  assert (Nc : val c <> 0).
  { apply aok_nz; auto. apply opp_nz; auto; destruct pu; cbn_cl; clear_imps; lia. }
  exists (rQ c), (rQ u), (rA w). split; [|split; [|split]]; [|apply qsem_Q; auto|apply qsem_Q; auto|apply qsem_A; auto].
  apply (id_opp_noborrow (val u) (val w) (val c) (att_of u) (att_of w) (att_of c) E (proj1 Hu) (proj1 Hw)
    (proj1 Hc) Ku Kw); cbn [att_of aZ aS aM]; destruct pu; cbn_cl; clear_imps; lia.
- apply plus_sound; [apply qok_A | apply qok_R | apply qok_Q |]. intros Hn. rewrite !csem_app in Hn.
  pose proof (Nu ltac:(tauto)). pose proof (Nw ltac:(tauto)).
  pre_of Hpre. cbn_cl.
  exists (rA c), (rR u), (rQ w). split; [|split; [|split]]; [|apply qsem_A; auto|apply qsem_R; auto|apply qsem_Q; auto].
  apply (id_opp_borrow1 (val u) (val w) (val c) (att_of u) (att_of w) (att_of c) E (proj1 Hu) (proj1 Hw)
    (proj1 Hc) Ku Kw); cbn [att_of aZ aS aM]; destruct pu; cbn_cl; clear_imps; lia.
- (* M_w <= M_u - 2: M_c >= M_u - 1 *)
  apply (Forall_pfx prec sigma pre [[ng (le (va 2 w) (va 2 u) (-2) 0); le (va 2 u) (va 2 c) 1 0]]).
  intros Hn. pre_of Hpre.
  assert (G : (sigma (va 2 w) <= sigma (va 2 u) - 2 -> sigma (va 2 c) >= sigma (va 2 u) - 1)%Z)
    by (intros L; exact (sum_mag_ge (val u) (val w) (val c) (att_of u) (att_of w) (att_of c) E (proj1 Hu)
          (proj1 Hw) (proj1 Hc) Zu Zw L)).
  clear_imps_but G. destruct pu; cbn_lits; forall_cls.
- apply plus_sound; [apply qok_A | apply qok_Q | apply qok_R |]. intros Hn. rewrite !csem_app in Hn.
  pose proof (Nu ltac:(tauto)). pose proof (Nw ltac:(tauto)).
  pre_of Hpre. cbn_cl.
  assert (Nc : val c <> 0).
  { apply aok_nz; auto. apply opp_nz; auto; destruct pu; cbn_cl; clear_imps; lia. }
  exists (rA w), (rQ c), (rR u). split; [|split; [|split]]; [|apply qsem_A; auto|apply qsem_Q; auto|apply qsem_R; auto].
  apply (id_opp_borrow2 (val u) (val w) (val c) (att_of u) (att_of w) (att_of c) E (proj1 Hu) (proj1 Hw)
    (proj1 Hc) Ku Kw); cbn [att_of aZ aS aM]; destruct pu; cbn_cl; clear_imps; lia.
Qed.

End SumCase.

Lemma sum_same_sound : forall a b c (sg : bool), aok a -> aok b -> aok c -> val c = val a + val b ->
  (exists k, mult k (val a)) -> (exists k, mult k (val b)) -> Forall csem (sum_same a b c sg).
Proof.
intros a b c sg Ha Hb Hc E Ka Kb.
assert (E' : val c = val b + val a) by (rewrite E; ring).
set (pre := [isz a; isz b] ++ (if sg then [npos a; npos b] else [pos a; pos b])).
assert (Hpre : ~ csem pre -> sigma (va 0 a) = 0%Z /\ sigma (va 0 b) = 0%Z /\
   sigma (va 1 a) = (if sg then 1 else 0)%Z /\ sigma (va 1 b) = (if sg then 1 else 0)%Z).
{ intros Hn. unfold pre in Hn. pose proof (aok_int a Ha) as [[Fa [Fa' _]] _].
  pose proof (aok_int b Hb) as [[Fb [Fb' _]] _].
  destruct sg; cbn_cl; split_neg; lia. }
assert (Nab : ~ csem pre -> val a <> 0 /\ val b <> 0).
{ intros Hn. split; apply aok_nz; auto; apply (Hpre Hn). }
pose proof (sum_facts (val a) (val b) (val c) (att_of a) (att_of b) (att_of c) E (proj1 Ha) (proj1 Hb) (proj1 Hc)
    Ka Kb) as SF. destruct SF as [_ [_ SF]]. cbn [att_of aZ aS aM aV aH aN aL] in SF.
unfold sum_same; cbv zeta. fold pre.
apply Forall_app2; [|apply Forall_app2; [|apply Forall_app2; [|apply Forall_app2; [|apply Forall_app2]]]].
- apply (Forall_pfx prec sigma pre [[nz c]; [if sg then pos c else npos c]]). intros Hn.
  destruct (Hpre Hn) as [Za [Zb [Sa Sb]]]. split_hyp SF. destruct sg; cbn_lits; forall_cls.
- apply plus_sound; [apply qok_A | apply qok_A | apply qok_A |]. intros Hn.
  destruct (Hpre Hn) as [Za [Zb [Sa Sb]]]. destruct (Nab Hn).
  exists (rA c), (rA a), (rA b). split; [|split; [|split]]; [|apply qsem_A; auto ..].
  clear SF. apply (id_same (val a) (val b) (val c) (att_of a) (att_of b) (att_of c) E (proj1 Ha) (proj1 Hb)
    (proj1 Hc) Ka Kb); cbn [att_of aZ aS]; destruct sg; clear_imps; lia.
- apply (Forall_pfx prec sigma pre [eqv (va 2 a) (va 2 b) ++ [le (va 2 a) (va 2 c) (-1) 0]]). intros Hn.
  destruct (Hpre Hn) as [Za [Zb [Sa Sb]]]. split_hyp SF. destruct sg; cbn_lits; forall_cls.
- apply plus_sound; [apply qok_R | apply qok_R | apply qok_R |]. intros Hn. rewrite csem_app in Hn.
  destruct (Hpre ltac:(tauto)) as [Za [Zb [Sa Sb]]]. destruct (Nab ltac:(tauto)). cbn_cl.
  assert (Nc : val c <> 0) by (apply aok_nz; auto; apply (same_nz c a b); auto; destruct sg; clear SF; clear_imps; lia).
  exists (rR c), (rR a), (rR b). split; [|split; [|split]]; [|apply qsem_R; auto ..].
  apply (id_same_eq (val a) (val b) (val c) (att_of a) (att_of b) (att_of c) E (proj1 Ha) (proj1 Hb)
    (proj1 Hc) Ka Kb); cbn [att_of aZ aS aM]; destruct sg; clear SF; clear_imps; lia.
- apply plus_sound; [apply qok_Q | apply qok_Q | apply qok_Q |]. intros Hn. rewrite csem_app in Hn.
  destruct (Hpre ltac:(tauto)) as [Za [Zb [Sa Sb]]]. destruct (Nab ltac:(tauto)). cbn_cl.
  assert (Nc : val c <> 0) by (apply aok_nz; auto; apply (same_nz c a b); auto; destruct sg; clear SF; clear_imps; lia).
  exists (rQ c), (rQ a), (rQ b). split; [|split; [|split]]; [|apply qsem_Q; auto ..].
  apply (id_same_eq (val a) (val b) (val c) (att_of a) (att_of b) (att_of c) E (proj1 Ha) (proj1 Hb)
    (proj1 Hc) Ka Kb); cbn [att_of aZ aS aM]; destruct sg; clear SF; clear_imps; lia.
- clear SF. apply Forall_app2.
  + apply (sum_same_uw_sound c a b); auto. intros Hn. destruct (Hpre Hn) as [Za [Zb [Sa Sb]]].
    destruct sg; clear_imps; lia.
  + apply (sum_same_uw_sound c b a); auto. intros Hn. destruct (Hpre Hn) as [Za [Zb [Sa Sb]]].
    destruct sg; clear_imps; lia.
Qed.

Lemma sum_opp_sound : forall a b c (sg : bool), aok a -> aok b -> aok c -> val c = val a + val b ->
  (exists k, mult k (val a)) -> (exists k, mult k (val b)) -> Forall csem (sum_opp a b c sg).
Proof.
intros a b c sg Ha Hb Hc E Ka Kb.
assert (E' : val c = val b + val a) by (rewrite E; ring).
pose proof (aok_int a Ha) as [[Fa [Fa' _]] _]. pose proof (aok_int b Hb) as [[Fb [Fb' _]] _].
unfold sum_opp; cbv zeta. destruct sg; apply Forall_app2.
- apply (sum_opp_uw_sound c a b Ha Hb Hc E Ka Kb _ _ true); [now left|]. intros Hn. cbn_cl. split_neg. lia.
- apply (sum_opp_uw_sound c b a Hb Ha Hc E' Kb Ka _ _ false); [now right|]. intros Hn. cbn_cl. split_neg. lia.
- apply (sum_opp_uw_sound c a b Ha Hb Hc E Ka Kb _ _ false); [now left|]. intros Hn. cbn_cl. split_neg. lia.
- apply (sum_opp_uw_sound c b a Hb Ha Hc E' Kb Ka _ _ true); [now right|]. intros Hn. cbn_cl. split_neg. lia.
Qed.

Lemma sum_cls_sound : forall a b c, aok a -> aok b -> aok c -> val c = val a + val b ->
  (exists k, mult k (val a)) -> (exists k, mult k (val b)) -> Forall csem (sum_cls a b c).
Proof.
intros a b c Ha Hb Hc E Ka Kb.
unfold sum_cls; cbv zeta.
apply Forall_app2; [apply obj_cls_sound; auto; discriminate|].
apply Forall_app2.
{ apply same_sound; auto. intros Hn. cbn_cl.
  assert (Za : val a = 0) by (apply (att_Z1 _ (att_of a) (proj1 Ha)); cbn; pose proof (aok_int a Ha); lia).
  rewrite E, Za. ring. }
apply Forall_app2.
{ apply same_sound; auto. intros Hn. cbn_cl.
  assert (Zb : val b = 0) by (apply (att_Z1 _ (att_of b) (proj1 Hb)); cbn; pose proof (aok_int b Hb); lia).
  rewrite E, Zb. ring. }
pose proof (sum_facts (val a) (val b) (val c) (att_of a) (att_of b) (att_of c) E (proj1 Ha) (proj1 Hb) (proj1 Hc)
    Ka Kb) as SF. destruct SF as [_ [_ SF]]. cbn [att_of aZ aS aM aV aH aN aL] in SF.
apply Forall_app2.
{ split_hyp SF. ranges_obj a Ha. ranges_obj b Hb. ranges_obj c Hc. cbn [flat_map app]; forall_cls. }
apply Forall_app2.
{ split_hyp SF. ranges_obj a Ha. ranges_obj b Hb. ranges_obj c Hc. cbn [flat_map app]; forall_cls. }
apply Forall_app2.
{ split_hyp SF. ranges_obj a Ha. ranges_obj b Hb. ranges_obj c Hc. cbn [flat_map app]; forall_cls. }
apply Forall_app2.
{ split_hyp SF. ranges_obj a Ha. ranges_obj b Hb. ranges_obj c Hc. cbn [flat_map app eqv]; forall_cls. }
apply Forall_app2; [apply sum_same_sound; auto|].
apply Forall_app2; [apply sum_same_sound; auto|].
apply Forall_app2; [apply sum_opp_sound; auto|].
apply Forall_app2; [apply sum_opp_sound; auto|].
split_hyp SF. ranges_obj a Ha. ranges_obj b Hb. ranges_obj c Hc. cbn [flat_map app]; forall_cls.
Qed.

(** * The rounding s = RN(c), e = c - s of a gate c = a + b *)

Section RndCase.
Variables a b c s e : N.
Hypothesis Ha : aok a.
Hypothesis Hb : aok b.
Hypothesis Hc : aok c.
Hypothesis Hs : aok s.
Hypothesis He : aok e.
Hypothesis Fa : format (val a).
Hypothesis Fb : format (val b).
Hypothesis Fs : format (val s).
Hypothesis Fe : format (val e).
Hypothesis Ec : val c = val a + val b.
Hypothesis Es : val s = rnd (val c).
Hypothesis Ee : val e = val c - val s.

Ltac gate lem H := pose proof (lem emin prec _ Hp3 (val a) (val b) (val c) (val s) (val e)
  (att_of a) (att_of b) (att_of c) (att_of s) (att_of e) Fa Fb Ec Es Ee (proj1 Ha) (proj1 Hb) (proj1 Hc)
  (proj1 Hs) (proj1 He)) as H.

Definition Ine : Prop := (sigma (va 0 c) = 0 /\ sigma (va 2 c) - sigma (va 3 c) >= prec + 1)%Z.

Lemma g_exact : sigma (va 0 c) = 0%Z -> (sigma (va 2 c) - sigma (va 3 c) <= prec)%Z -> val s = val c /\ val e = 0.
Proof. intros Z0 X. gate AbsFacts2.rnd_exact H. exact (H Z0 X). Qed.

Lemma g_ine_nz : Ine -> val c <> 0 /\ val s <> 0 /\ val e <> 0.
Proof.
intros I. gate rnd_inexact H. specialize (H I). cbn [att_of aZ aS aM aV aH] in H. unfold Ine in I.
split; [|split]; apply aok_nz; auto; lia.
Qed.

(* the inexact facts, specialized *)
Ltac ine_facts I :=
  let GR1 := fresh "Rf" in gate rnd_inexact GR1; specialize (GR1 I);
  let GR2 := fresh "Rf" in gate rnd_up GR2; specialize (GR2 I);
  let R3 := fresh "Rf" in gate rnd_tie R3; specialize (R3 I);
  let R4 := fresh "Rf" in gate rnd_notie R4; specialize (R4 I);
  let R5 := fresh "Rf" in gate rnd_lowpow R5; specialize (R5 I);
  let R6 := fresh "Rf" in gate rnd_pow_L R6; specialize (R6 I);
  let R7 := fresh "Rf" in gate rnd_N2 R7; specialize (R7 I);
  let R8 := fresh "Rf" in gate rnd_L2 R8; specialize (R8 I);
  let R9 := fresh "Rf" in gate rnd_L R9; specialize (R9 I);
  cbn [att_of aZ aS aM aV aH aN aL] in GR1, GR2, R3, R4, R5, R6, R7, R8, R9;
  split_hyp GR1; split_hyp GR2; split_hyp R3; split_hyp R4; split_hyp R5; split_hyp R6; split_hyp R7;
  split_hyp R8; split_hyp R9.

Lemma rnd_main_sound :
  let zc := isz c in let zs := isz s in let ze := isz e in
  let Mc := va 2 c in let Vc := va 3 c in let Nc := va 5 c in let Lc := va 6 c in
  let Ms := va 2 s in let Vs := va 3 s in let Ns := va 5 s in let Ls := va 6 s in
  let Me := va 2 e in let Ve := va 3 e in let He := va 4 e in
  let exact := le Mc Vc 0 1 in
  let ine := [zc; exact] in
  let up := le Mc Ms (-1) 0 in
  let tie := [ng (le Vc Mc (-1) (-1)); ng (le Mc Vc 1 1)] in
  let dn := [le Mc Vc 1 0; ng (le Lc Mc (-1) (-1))] in
  let big := [ng (le Mc Lc (-1) 1)] in
  Forall csem
  [[zc; ng exact; ze];
   ine ++ [ng zs]; ine ++ [ng ze];
   ine ++ [npos c; pos s]; ine ++ [pos c; npos s];
   ine ++ [le Mc Ms 0 0]; ine ++ [le Ms Mc 1 0];
   ine ++ [le Ve Vc 0 0]; ine ++ [le Vc Ve 0 0];
   ine ++ [le Me Mc 0 (-1)]; ine ++ [le He Mc (-1) (-1)];
   ine ++ [ng up; le Ms Vs 1 0];
   ine ++ [ng up; le Nc Mc (-1) (-1)];
   ine ++ [ng up; le Me Nc 1 0];
   ine ++ [ng up; le Nc Me (-1) 0];
   ine ++ [ng up; npos c; npos e];
   ine ++ [ng up; pos c; pos e];
   ine ++ tie ++ [le Mc Me 0 1];
   ine ++ tie ++ [le Me Ve 1 0];
   ine ++ tie ++ [le Ms Vs (-1) 1];
   ine ++ [ng (le Vc Mc (-2) (-1)); le Me Mc (-1) (-1)];
   ine ++ dn ++ [le Ms Vs 1 0];
   ine ++ dn ++ [le Ms Mc 0 0];
   ine ++ dn ++ [le Me Lc 0 0];
   ine ++ dn ++ [le Lc Me 0 0];
   ine ++ dn ++ [npos c; pos e];
   ine ++ dn ++ [pos c; npos e];
   ine ++ [le Mc Ms (-1) 0; ng (le Ms Vs 1 0); le Lc Mc 0 (-1)];
   ine ++ [le Mc Ms (-1) 0; le Ns Nc 1 0; le Ns Mc 0 (-1)];
   ine ++ [le Mc Ms (-1) 0; le Ms Vs 1 0; le Ls Lc 1 0; le Ls Mc 0 (-1)];
   ine ++ big ++ [le Mc Ms (-1) 0; le Ms Vs 2 0; le Lc Ls 0 0];
   ine ++ big ++ [le Mc Ms (-1) 0; le Ls Lc 1 0]].
Proof.
cbv zeta. ranges_obj c Hc. ranges_obj s Hs. ranges_obj e He.
destruct (Z.eq_dec (sigma (va 0 c)) 0) as [Zc|Zc].
2: { cbn_lits; forall_cls. }
destruct (Z_le_gt_dec (sigma (va 2 c) - sigma (va 3 c)) prec) as [X|X].
{ pose proof (g_exact Zc X) as [_ E0]. pose proof (aok_0 e He E0) as Ze. cbn_lits; forall_cls. }
assert (I : Ine) by (unfold Ine; lia).
ine_facts I. clear I. cbn_lits; forall_cls.
Qed.

(* the identities of the inexact gate with M_s <= M_c *)
Lemma dir_ids : forall l,
  ~ csem ([isz c; le (va 2 c) (va 3 c) 0 1] ++ [ng (le (va 2 s) (va 2 c) 0 0)] ++ l) ->
  (val c <> 0 /\ val s <> 0 /\ val e <> 0) /\
  (sigma (va 1 e) = sigma (va 1 c) -> rA c = rA s + rA e /\ rQ s = rQ c + rA e /\ rR c = rR s + rA e) /\
  (sigma (va 1 e) <> sigma (va 1 c) -> rA s = rA c + rA e /\ rQ c = rQ s + rA e /\ rR s = rR c + rA e) /\
  ~ csem l.
Proof.
intros l Hn. rewrite !csem_app in Hn. ranges_obj c Hc. cbn_cl. split_neg.
assert (I : Ine) by (unfold Ine; clear_imps; lia).
assert (M : (sigma (va 2 s) <= sigma (va 2 c))%Z) by (clear_imps; lia).
gate rnd_ids GR. specialize (GR I M). cbn [att_of aS] in GR.
split; [apply g_ine_nz; exact I|]. split; [apply GR|]. split; [apply GR|]. assumption.
Qed.

Lemma rnd_dir_sound : forall sg : bool,
  Forall csem (rnd_dir [isz c; le (va 2 c) (va 3 c) 0 1] [ng (le (va 2 s) (va 2 c) 0 0)] c s e sg).
Proof.
intros sg. unfold rnd_dir.
assert (Tw : forall l, (~ csem l -> sigma (va 1 e) = sigma (va 1 c)) ->
  Forall csem (plus ([isz c; le (va 2 c) (va 3 c) 0 1] ++ [ng (le (va 2 s) (va 2 c) 0 0)] ++ l)
                    (AbsClauses.qA c) (AbsClauses.qA s) (AbsClauses.qA e)) /\
  Forall csem (plus ([isz c; le (va 2 c) (va 3 c) 0 1] ++ [ng (le (va 2 s) (va 2 c) 0 0)] ++ l)
                    (AbsClauses.qQ s) (AbsClauses.qQ c) (AbsClauses.qA e)) /\
  Forall csem (plus ([isz c; le (va 2 c) (va 3 c) 0 1] ++ [ng (le (va 2 s) (va 2 c) 0 0)] ++ l)
                    (AbsClauses.qR c) (AbsClauses.qR s) (AbsClauses.qA e))).
{ intros l Hl. split; [|split]; (apply plus_sound; [apply qok_A || apply qok_Q || apply qok_R ..|]);
  intros Hn; destruct (dir_ids l Hn) as [[Nc [Ns Ne]] [T1 [_ L]]]; specialize (T1 (Hl L)).
  - exists (rA c), (rA s), (rA e). split; [apply T1|]. split; [|split]; apply qsem_A; auto.
  - exists (rQ s), (rQ c), (rA e). split; [apply T1|]. split; [|split]; [apply qsem_Q | apply qsem_Q | apply qsem_A]; auto.
  - exists (rR c), (rR s), (rA e). split; [apply T1|]. split; [|split]; [apply qsem_R | apply qsem_R | apply qsem_A]; auto. }
assert (Aw : forall l, (~ csem l -> sigma (va 1 e) <> sigma (va 1 c)) ->
  Forall csem (plus ([isz c; le (va 2 c) (va 3 c) 0 1] ++ [ng (le (va 2 s) (va 2 c) 0 0)] ++ l)
                    (AbsClauses.qA s) (AbsClauses.qA c) (AbsClauses.qA e)) /\
  Forall csem (plus ([isz c; le (va 2 c) (va 3 c) 0 1] ++ [ng (le (va 2 s) (va 2 c) 0 0)] ++ l)
                    (AbsClauses.qQ c) (AbsClauses.qQ s) (AbsClauses.qA e)) /\
  Forall csem (plus ([isz c; le (va 2 c) (va 3 c) 0 1] ++ [ng (le (va 2 s) (va 2 c) 0 0)] ++ l)
                    (AbsClauses.qR s) (AbsClauses.qR c) (AbsClauses.qA e))).
{ intros l Hl. split; [|split]; (apply plus_sound; [apply qok_A || apply qok_Q || apply qok_R ..|]);
  intros Hn; destruct (dir_ids l Hn) as [[Nc [Ns Ne]] [_ [T2 L]]]; specialize (T2 (Hl L)).
  - exists (rA s), (rA c), (rA e). split; [apply T2|]. split; [|split]; apply qsem_A; auto.
  - exists (rQ c), (rQ s), (rA e). split; [apply T2|]. split; [|split]; [apply qsem_Q | apply qsem_Q | apply qsem_A]; auto.
  - exists (rR s), (rR c), (rA e). split; [apply T2|]. split; [|split]; [apply qsem_R | apply qsem_R | apply qsem_A]; auto. }
ranges_obj c Hc. ranges_obj e He.
destruct sg.
- destruct (Tw [npos c; npos e]) as [T1 [T2 T3]]; [intros Hn; cbn_cl; split_neg; clear_imps; lia|].
  destruct (Aw [npos c; pos e]) as [A1 [A2 A3]]; [intros Hn; cbn_cl; split_neg; clear_imps; lia|].
  apply Forall_app2; [exact T1|]. apply Forall_app2; [exact T2|]. apply Forall_app2; [exact T3|].
  apply Forall_app2; [exact A1|]. apply Forall_app2; [exact A2|]. exact A3.
- destruct (Tw [pos c; pos e]) as [T1 [T2 T3]]; [intros Hn; cbn_cl; split_neg; clear_imps; lia|].
  destruct (Aw [pos c; npos e]) as [A1 [A2 A3]]; [intros Hn; cbn_cl; split_neg; clear_imps; lia|].
  apply Forall_app2; [exact T1|]. apply Forall_app2; [exact T2|]. apply Forall_app2; [exact T3|].
  apply Forall_app2; [exact A1|]. apply Forall_app2; [exact A2|]. exact A3.
Qed.

Lemma rnd_grid_uw_sound : forall u w, ((val u = val a /\ val w = val b) \/ (val u = val b /\ val w = val a)) ->
  aok u -> aok w -> Forall csem (rnd_grid_uw [isz c; le (va 2 c) (va 3 c) 0 1] c s e u w).
Proof.
intros u w Huw Hu Hw. unfold rnd_grid_uw; cbv zeta.
ranges_obj c Hc. ranges_obj u Hu. ranges_obj w Hw. ranges_obj e He.
assert (SM : ~ csem (([isz c; le (va 2 c) (va 3 c) 0 1] ++ [isz u; isz w] ++ [ng (le (va 2 c) (va 3 u) 0 1)]) ++
                     [ng (le (va 2 w) (va 2 c) (-1) (-1))]) -> val s = val u /\ val e = val w).
{ intros Hn. rewrite !csem_app in Hn. cbn_cl. split_neg.
  assert (I : Ine) by (unfold Ine; clear_imps; lia).
  assert (Zu : sigma (va 0 u) = 0%Z) by (clear_imps; lia).
  assert (Zw : sigma (va 0 w) = 0%Z) by (clear_imps; lia).
  assert (V1 : (sigma (va 3 u) >= sigma (va 2 c) - prec)%Z) by (clear_imps; lia).
  assert (M1 : (sigma (va 2 w) <= sigma (va 2 c) - prec - 1)%Z) by (clear_imps; lia).
  gate rnd_grid_small GR. exact (GR I (val u) (val w) (att_of u) (att_of w) Huw (proj1 Hu) (proj1 Hw) Zu Zw V1 M1). }
apply Forall_app2; [apply same_sound; auto; intros Hn; apply (SM Hn)|].
apply Forall_app2; [apply same_sound; auto; intros Hn; apply (SM Hn)|].
assert (MID : Ine -> sigma (va 0 u) = 0%Z -> sigma (va 0 w) = 0%Z -> (sigma (va 3 u) >= sigma (va 2 c) - prec)%Z ->
  sigma (va 2 w) = (sigma (va 2 c) - prec)%Z -> (sigma (va 2 w) - sigma (va 3 w) >= 2)%Z ->
  (sigma (va 2 e) = sigma (va 5 w) + 1 /\ sigma (va 3 e) = sigma (va 3 w) /\ sigma (va 1 e) = 1 - sigma (va 1 w))%Z).
{ intros I Zu Zw V1 M1 M2. gate rnd_grid_mid GR.
  exact (GR I (val u) (val w) (att_of u) (att_of w) Huw (proj1 Hu) (proj1 Hw) Zu Zw V1 M1 M2). }
unfold Ine in MID. cbn_lits; forall_cls.
Qed.

Lemma rnd_absorb_uw_sound : forall u w, ((val u = val a /\ val w = val b) \/ (val u = val b /\ val w = val a)) ->
  aok u -> aok w -> format (val u) -> format (val w) -> Forall csem (rnd_absorb_uw s e u w).
Proof.
intros u w Huw Hu Hw Fu Fw.
assert (Hsum : val u + val w = val c) by (destruct Huw as [[-> ->]|[-> ->]]; rewrite Ec; ring).
assert (K : forall cd, (~ csem ([isz u; isz w] ++ map ng cd) ->
    sigma (va 0 u) = 0%Z /\ sigma (va 0 w) = 0%Z /\
   ((sigma (va 2 w) <= sigma (va 2 u) - prec - 2) \/
    (sigma (va 2 w) <= sigma (va 2 u) - prec - 1 /\ sigma (va 2 u) - sigma (va 3 u) >= 2) \/
    (sigma (va 2 w) <= sigma (va 2 u) - prec - 1 /\ sigma (va 1 u) = sigma (va 1 w)) \/
    (sigma (va 4 w) <= sigma (va 2 u) - prec - 1 /\ sigma (va 2 u) - sigma (va 3 u) <= prec - 1 /\
       sigma (va 2 u) - sigma (va 3 u) >= 2) \/
    (sigma (va 4 w) <= sigma (va 2 u) - prec - 1 /\ sigma (va 2 u) - sigma (va 3 u) <= prec - 1 /\
       sigma (va 1 u) = sigma (va 1 w)) \/
    (sigma (va 4 w) <= sigma (va 2 u) - prec - 2))%Z) ->
  Forall csem (let pre := [isz u; isz w] ++ map ng cd in same pre s u ++ same pre e w)).
{ intros cd Hcd. cbv zeta.
  assert (Q : ~ csem ([isz u; isz w] ++ map ng cd) -> val s = val u /\ val e = val w).
  { intros Hn. destruct (Hcd Hn) as [Zu [Zw D]].
    pose proof (absorb_sound emin prec Hp3 (val u) (val w) (att_of u) (att_of w) Fu Fw (proj1 Hu) (proj1 Hw)
      Zu Zw D) as A.
    rewrite Hsum in A. split; [rewrite Es; exact A|]. rewrite Ee, Es, A, <- Hsum. ring. }
  apply Forall_app2; apply same_sound; auto; intros Hn; apply (Q Hn). }
ranges_obj u Hu. ranges_obj w Hw.
unfold rnd_absorb_uw, absorb_conds. cbn [flat_map].
repeat (apply Forall_app2; [apply K; intros Hn; cbn_cl; cbn [map] in Hn; cbn_cl; split_neg; clear_imps; lia|]).
apply Forall_nil.
Qed.

Lemma rnd_cls_sound : Forall csem (rnd_cls a b c s e).
Proof.
unfold rnd_cls; cbv zeta.
apply Forall_app2; [apply obj_cls_sound; [exact Hs | intros _; exact Fs]|].
apply Forall_app2; [apply obj_cls_sound; [exact He | intros _; exact Fe]|].
apply Forall_app2.
{ gate AbsFacts2.rnd_zero GR. cbn [att_of aZ] in GR. split_hyp GR. ranges_obj c Hc. ranges_obj s Hs. ranges_obj e He.
  cbn_lits; forall_cls. }
apply Forall_app2.
{ apply same_sound; auto. intros Hn. ranges_obj c Hc. cbn_cl. split_neg.
  apply g_exact; clear_imps; lia. }
apply Forall_app2; [apply rnd_main_sound|].
apply Forall_app2; [apply rnd_dir_sound|].
apply Forall_app2; [apply rnd_dir_sound|].
apply Forall_app2.
{ gate rnd_err_le GR. cbn [att_of aZ aM aH] in GR. split_hyp GR. ranges_obj a Ha. ranges_obj b Hb. ranges_obj e He.
  cbn [flat_map app]. cbn_lits; forall_cls. }
apply Forall_app2.
{ gate rnd_H GR1. gate rnd_N GR2. cbn [att_of aZ aM aH aN] in GR1, GR2. ranges_obj c Hc.
  cbn_lits; forall_cls. }
apply Forall_app2.
{ gate rnd_Hlt GR. cbn [att_of aZ aM aH] in GR. split_hyp GR. ranges_obj a Ha. ranges_obj b Hb. ranges_obj s Hs.
  cbn [flat_map app]. cbn_lits; forall_cls. }
apply Forall_app2; [apply rnd_grid_uw_sound; auto|].
apply Forall_app2; [apply rnd_grid_uw_sound; auto|].
apply Forall_app2; apply rnd_absorb_uw_sound; auto.
Qed.

End RndCase.

(** * The inputs: a normalized expansion *)

Lemma input_pair_sound : forall a b, aok a -> aok b -> format (val a) -> format (val b) ->
  val a = rnd (val a + val b) -> Forall csem (input_pair a b).
Proof.
intros a b Ha Hb Fa Fb E.
pose proof (input_facts emin prec Hp3 (val a) (val b) (att_of a) (att_of b) Fa Fb E (proj1 Ha) (proj1 Hb)) as GR.
cbn [att_of aZ aS aM aV aH] in GR. split_hyp GR. ranges_obj a Ha. ranges_obj b Hb.
unfold input_pair. cbn_lits; forall_cls.
Qed.

Lemma input_cls_sound : forall o, aok o -> aok (o + 1) -> aok (o + 2) -> aok (o + 3) ->
  format (val o) -> format (val (o + 1)) -> format (val (o + 2)) -> format (val (o + 3)) ->
  val o = rnd (val o + val (o + 1)) -> val (o + 1) = rnd (val (o + 1) + val (o + 2)) ->
  val (o + 2) = rnd (val (o + 2) + val (o + 3)) -> Forall csem (input_cls o).
Proof.
intros o H0 H1 H2 H3 F0 F1 F2 F3 E0 E1 E2. unfold input_cls.
apply Forall_app2; [apply obj_cls_sound; auto|].
apply Forall_app2; [apply obj_cls_sound; auto|].
apply Forall_app2; [apply obj_cls_sound; auto|].
apply Forall_app2; [apply obj_cls_sound; auto|].
apply Forall_app2; [apply input_pair_sound; auto|].
apply Forall_app2.
- replace (o + 2)%N with (o + 1 + 1)%N in * by lia. apply input_pair_sound; auto.
- replace (o + 3)%N with (o + 2 + 1)%N in * by lia. replace (o + 2)%N with (o + 1 + 1)%N in * by lia.
  apply input_pair_sound; auto.
Qed.

(** * All the base clauses *)

(* a gate c = a + b, s = RN(c), e = c - s: the attributes of its five objects, the format of its operands
   and of its outputs *)
Definition gate_ok (g : kind * N * N * N) : Prop :=
  let '(_, a, b, t) := g in
  aok a /\ aok b /\ aok (oc t) /\ aok (os t) /\ aok (oe t) /\
  format (val a) /\ format (val b) /\ format (val (os t)) /\ format (val (oe t)) /\
  val (oc t) = val a + val b /\ val (os t) = rnd (val (oc t)) /\ val (oe t) = val (oc t) - val (os t).

Lemma gate_cls_sound : forall g, gate_ok g -> Forall csem (gate_cls g).
Proof.
intros [[[k a] b] t] (Ha & Hb & Hc & Hs & He & Fa & Fb & Fs & Fe & Ec & Es & Ee). unfold gate_cls.
apply Forall_app2.
- apply sum_cls_sound; auto; eexists; apply (fmt_emin emin prec); assumption.
- apply rnd_cls_sound; auto.
Qed.

(* four limbs, objects o .. o + 3, normalized *)
Definition inputs_ok (o : N) : Prop :=
  aok o /\ aok (o + 1) /\ aok (o + 2) /\ aok (o + 3) /\
  format (val o) /\ format (val (o + 1)) /\ format (val (o + 2)) /\ format (val (o + 3)) /\
  val o = rnd (val o + val (o + 1)) /\ val (o + 1) = rnd (val (o + 1) + val (o + 2)) /\
  val (o + 2) = rnd (val (o + 2) + val (o + 3)).

Lemma Forall_flat_map2 : forall (A : Type) (P : rclause -> Prop) (f : A -> list rclause) l,
  Forall (fun x => Forall P (f x)) l -> Forall P (flat_map f l).
Proof. intros A P f l H. induction H; cbn; [constructor | apply Forall_app2; auto]. Qed.

Theorem base_sound : inputs_ok 0 -> inputs_ok 4 -> Forall gate_ok add44_gates_o -> Forall csem base_cls.
Proof using All.
intros H0 H4 HG. unfold base_cls.
apply Forall_app2.
{ destruct H0 as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ?). apply input_cls_sound; auto. }
apply Forall_app2.
{ destruct H4 as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ?). apply input_cls_sound; auto. }
apply Forall_flat_map2. eapply Forall_impl; [|exact HG]. intros g Hg. apply gate_cls_sound; exact Hg.
Qed.

End Bridge.
