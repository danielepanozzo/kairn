(* Part of the proof of the four-limb sum add_4_4 (Add44.v), from step E3 of experiments/expansion4
   (README.md, where the method is described).

   The meaning of the raw clauses of AbsClauses.v, and the soundness of the numbering of their atoms: if every
   raw clause holds, every numbered clause given to the checker (DlCheck.v) holds. *)
From Stdlib Require Import ZArith List Lia.
From Stdlib Require Import FSets.FMapPositive.
From Kairn Require Import DlCheck AbsClauses.
Import ListNotations.
Open Scope Z_scope.

Section Sem.
Variable p : Z.
Variable sigma : N -> Z.

Definition lsem (l : rlit) : Prop :=
  if rp l then sigma (rx l) - sigma (ry l) <= rc0 l + rc1 l * p
  else ~ (sigma (rx l) - sigma (ry l) <= rc0 l + rc1 l * p).

Fixpoint csem (c : rclause) : Prop :=
  match c with [] => False | l :: t => lsem l \/ csem t end.

Lemma lsem_dec : forall l, lsem l \/ ~ lsem l.
Proof. intros [x y c0 c1 [|]]; unfold lsem; cbn; lia. Qed.

Lemma csem_dec : forall c, csem c \/ ~ csem c.
Proof.
induction c as [|l t IH]; cbn; [tauto|]. destruct (lsem_dec l); tauto.
Qed.

Lemma csem_app : forall c d, csem (c ++ d) <-> csem c \/ csem d.
Proof. induction c as [|l t IH]; intros d; cbn; [tauto|]. rewrite IH. tauto. Qed.

Lemma csem_In : forall c, csem c <-> exists l, In l c /\ lsem l.
Proof.
induction c as [|l t IH]; cbn; [firstorder|]. rewrite IH. split.
- intros [H | [l' [H1 H2]]]; eauto.
- intros [l' [[<- | H1] H2]]; eauto.
Qed.

(* a prefixed list of clauses holds if the prefix holds or every clause does *)
Lemma Forall_pfx : forall pre cs, (~ csem pre -> Forall csem cs) -> Forall csem (pfx pre cs).
Proof.
intros pre cs H. unfold pfx. destruct (csem_dec pre) as [Hp | Hp].
- induction cs as [|c t IH]; cbn; constructor; auto.
  + apply csem_app. now left.
  + apply IH. intros Hn. contradiction.
- specialize (H Hp). induction H as [|c t Hc Ht IH]; cbn; constructor; auto.
  apply csem_app. now right.
Qed.

(** * The numbering of the atoms *)

Definition rat_sem (l : rlit) (a : atom) : Prop :=
  (a = rat l /\ rp l = true) \/ (a = rnat l /\ rp l = false).
Definition rat_sem_neg (l : rlit) (a : atom) : Prop :=
  (a = rat l /\ rp l = false) \/ (a = rnat l /\ rp l = true).

(* the number z stands for the raw literal l in the list of atoms al *)
Definition lit_ok (al : list atom) (z : Z) (l : rlit) : Prop :=
  match z with
  | Zpos i => exists a, atom_at al i = Some a /\ rat_sem l a
  | Zneg i => exists a, atom_at al i = Some a /\ rat_sem_neg l a
  | Z0 => False
  end.

Lemma lit_ok_sem : forall al z l, lit_ok al z l -> lsem l -> lit_sem al p sigma z.
Proof.
intros al [|i|i] l H Hl; cbn in H |- *; [contradiction| |];
  destruct H as [a [Ha Hs]]; rewrite Ha; unfold atom_sem, lsem, rat, rnat in *;
  destruct Hs as [[-> Hr] | [-> Hr]]; rewrite Hr in Hl; cbn; lia.
Qed.

Definition prefix (l1 l2 : list atom) : Prop := exists t, l2 = l1 ++ t.

Lemma prefix_refl : forall l, prefix l l.
Proof. intros l. exists []. now rewrite app_nil_r. Qed.

Lemma prefix_trans : forall l1 l2 l3, prefix l1 l2 -> prefix l2 l3 -> prefix l1 l3.
Proof. intros l1 l2 l3 [t1 ->] [t2 ->]. exists (t1 ++ t2). now rewrite app_assoc. Qed.

Lemma atom_at_prefix : forall l1 l2 i a, prefix l1 l2 -> atom_at l1 i = Some a -> atom_at l2 i = Some a.
Proof.
intros l1 l2 i a [t ->] H. unfold atom_at in *. rewrite nth_error_app1; auto.
apply nth_error_Some. now rewrite H.
Qed.

Lemma lit_ok_prefix : forall l1 l2 z l, prefix l1 l2 -> lit_ok l1 z l -> lit_ok l2 z l.
Proof.
intros l1 l2 [|i|i] l Hp H; cbn in *; auto; destruct H as [a [Ha Hs]]; exists a; split; auto;
  eapply atom_at_prefix; eauto.
Qed.

(* the invariant of the numbering state *)
Definition inv (st : istate) : Prop :=
  length (iatoms st) = Nat.pred (Pos.to_nat (inext st)) /\
  forall k i a, PositiveMap.find k (imap st) = Some (i, a) -> atom_at (rev (iatoms st)) i = Some a.

Lemma inv_start : inv istart.
Proof.
split; cbn; auto. intros k i a H. rewrite PositiveMap.gempty in H. discriminate.
Qed.

Lemma atom_eqb_eq : forall a b, atom_eqb a b = true -> a = b.
Proof.
intros [x1 y1 c1 d1] [x2 y2 c2 d2] H. unfold atom_eqb in H. cbn in H.
repeat rewrite Bool.andb_true_iff in H. destruct H as [[[H1 H2] H3] H4].
apply N.eqb_eq in H1. apply N.eqb_eq in H2. apply Z.eqb_eq in H3. apply Z.eqb_eq in H4. now subst.
Qed.

Lemma lookup_ok : forall st a i, inv st -> lookup st a = Some i -> atom_at (rev (iatoms st)) i = Some a.
Proof.
intros st a i [_ Hm] H. unfold lookup in H.
destruct (PositiveMap.find (akey a) (imap st)) as [[j b]|] eqn:E; [|discriminate].
destruct (atom_eqb a b) eqn:Eb; [|discriminate]. injection H as <-.
apply atom_eqb_eq in Eb. subst b. eapply Hm. exact E.
Qed.

Lemma intern_lit_spec : forall st l, inv st ->
  inv (fst (intern_lit st l)) /\ prefix (rev (iatoms st)) (rev (iatoms (fst (intern_lit st l)))) /\
  lit_ok (rev (iatoms (fst (intern_lit st l)))) (snd (intern_lit st l)) l.
Proof.
intros st l Hi. unfold intern_lit.
destruct (lookup st (rat l)) as [i|] eqn:E1.
{ apply lookup_ok in E1; auto. cbn. split; [auto|split; [apply prefix_refl|]].
  destruct (rp l) eqn:Er; cbn; exists (rat l); split; auto; unfold rat_sem, rat_sem_neg; auto. }
destruct (lookup st (rnat l)) as [i|] eqn:E2.
{ apply lookup_ok in E2; auto. cbn. split; [auto|split; [apply prefix_refl|]].
  destruct (rp l) eqn:Er; cbn; exists (rnat l); split; auto; unfold rat_sem, rat_sem_neg; auto. }
destruct Hi as [Hl Hm].
assert (Hnew : atom_at (rev (rat l :: iatoms st)) (inext st) = Some (rat l)).
{ unfold atom_at. cbn. rewrite nth_error_app2; rewrite length_rev; [|lia].
  replace (Nat.pred (Pos.to_nat (inext st)) - length (iatoms st))%nat with O by lia. reflexivity. }
assert (Hpre : prefix (rev (iatoms st)) (rev (rat l :: iatoms st))) by (exists [rat l]; reflexivity).
cbn. split; [split|split; [exact Hpre|]].
- cbn. rewrite Pos2Nat.inj_succ. lia.
- intros k i a H. cbn in H.
  destruct (Pos.eq_dec k (akey (rat l))) as [-> | Hk].
  + rewrite PositiveMap.gss in H. injection H as <- <-. exact Hnew.
  + rewrite PositiveMap.gso in H by exact Hk.
    eapply atom_at_prefix; [exact Hpre|]. eapply Hm. exact H.
- destruct (rp l) eqn:Er; cbn; exists (rat l); split; auto; unfold rat_sem, rat_sem_neg; auto.
Qed.

Lemma intern_clause_spec : forall c st acc, inv st ->
  let r := intern_clause st c acc in
  inv (fst r) /\ prefix (rev (iatoms st)) (rev (iatoms (fst r))) /\
  (forall z, In z acc -> In z (snd r)) /\
  (forall l, In l c -> exists z, In z (snd r) /\ lit_ok (rev (iatoms (fst r))) z l).
Proof.
induction c as [|l t IH]; intros st acc Hi; cbn.
- split; [auto|split; [apply prefix_refl|split]].
  + intros z Hz. unfold rev'. rewrite <- rev_alt. now apply in_rev in Hz.
  + intros l [].
- destruct (intern_lit_spec st l Hi) as [Hi1 [Hp1 Hl1]].
  destruct (intern_lit st l) as [st1 z] eqn:E. cbn in *.
  destruct (IH st1 (z :: acc) Hi1) as [Hi2 [Hp2 [Hacc Hc]]].
  split; [exact Hi2|split; [eapply prefix_trans; eauto|split]].
  + intros z' Hz'. apply Hacc. now right.
  + intros l' [<- | Hl'].
    * exists z. split; [apply Hacc; now left|]. eapply lit_ok_prefix; eauto.
    * now apply Hc.
Qed.

Lemma intern_all_spec : forall cs st acc, inv st ->
  let r := intern_all st cs acc in
  (forall zs, In zs acc -> In zs (snd r)) /\
  prefix (rev (iatoms st)) (rev (iatoms (fst r))) /\
  (forall zs, In zs (snd r) -> In zs acc \/
     exists c, In c cs /\ forall l, In l c -> exists z, In z zs /\ lit_ok (rev (iatoms (fst r))) z l).
Proof.
induction cs as [|c t IH]; intros st acc Hi; cbn.
- split; [|split; [apply prefix_refl|]].
  + intros zs Hz. unfold rev'. rewrite <- rev_alt. now apply in_rev in Hz.
  + intros zs Hz. left. unfold rev' in Hz. rewrite <- rev_alt in Hz. now apply in_rev in Hz.
- destruct (intern_clause_spec c st [] Hi) as [Hi1 [Hp1 [_ Hc1]]].
  destruct (intern_clause st c []) as [st1 zs1] eqn:E. cbn in *.
  destruct (IH st1 (zs1 :: acc) Hi1) as [Hacc [Hp2 Hall]].
  split; [intros zs Hz; apply Hacc; now right|split; [eapply prefix_trans; eauto|]].
  intros zs Hz. destruct (Hall zs Hz) as [[<- | Ha] | [c' [Hc' Hl']]].
  + right. exists c. split; [now left|]. intros l Hl. destruct (Hc1 l Hl) as [z [Hz1 Hz2]].
    exists z. split; auto. eapply lit_ok_prefix; eauto.
  + now left.
  + right. exists c'. split; [now right|exact Hl'].
Qed.

(* the soundness of the numbering *)
Theorem intern_sound : forall cs gs atoms cls, intern cs gs = (atoms, cls) ->
  Forall csem cs -> Forall csem gs -> Forall (clause_sem atoms p sigma) cls.
Proof.
intros cs gs atoms cls H Hcs Hgs. unfold intern in H.
destruct (intern_all_spec (rev_append (rev' cs) gs) istart [] inv_start) as [_ [_ Hall]].
destruct (intern_all istart (rev_append (rev' cs) gs) []) as [st zs]. injection H as <- <-.
cbn in Hall. apply Forall_forall. intros zs' Hz.
destruct (Hall zs' Hz) as [[] | [c [Hc Hl]]].
assert (Hcsem : csem c).
{ rewrite rev_append_rev in Hc. unfold rev' in Hc. rewrite <- rev_alt, rev_involutive in Hc.
  apply in_app_or in Hc. destruct Hc as [Hc | Hc]; [eapply Forall_forall in Hcs | eapply Forall_forall in Hgs]; eauto. }
apply csem_In in Hcsem. destruct Hcsem as [l [Hl1 Hl2]].
destruct (Hl l Hl1) as [z [Hz1 Hz2]]. exists z. split; auto.
unfold rev'. rewrite <- rev_alt. eapply lit_ok_sem; eauto.
Qed.

End Sem.

(* a checked certificate refutes the problem *)
Theorem check_intern_sound : forall pmin cs gs cert p sigma,
  (let (atoms, cls) := intern cs gs in check pmin atoms cls cert) = true ->
  (pmin <= p) -> Forall (csem p sigma) cs -> ~ Forall (csem p sigma) gs.
Proof.
intros pmin cs gs cert p sigma Hc Hp Hcs Hgs.
destruct (intern cs gs) as [atoms cls] eqn:E.
eapply check_sound; eauto. eapply intern_sound; eauto.
Qed.
