(* Facts over lists for the slow path of the four-limb products of the round-up interval
   (docs/developer/design/upward-k.md, "The products' slow path"), in the IEEE model, on the
   vocabulary over lists of IeeeUpwardVocabularyK.v and the facts of IeeeUpwardKFacts.v. Stated
   for lists of every length; the four-limb products use them on lists of four.

   What is proved, for every precision and every emax:
   - uk_heads_1: the heads of a canonical state (upward_k) are a canonical state of one limb,
     empty exactly when the state is, around every member of the state (the limbs after a head
     sum to at most 0: IeeeUpwardKFacts.upward_k_heads);
   - uk_xval_pad, uk_bound_pad, uk_pad_1: a canonical state of one limb with later limbs +0 (any
     number of them) is a canonical state of that many limbs plus one, with the same value,
     emptiness, members and boundedness. *)
From Stdlib Require Import Reals ZArith List Bool Lia Lra.
From Flocq Require Import Core Binary.
From Kairn Require Import IeeeVocabulary IeeeIntervalVocabulary IeeeInterval1.
From Kairn Require Import IeeeUpwardVocabulary IeeeUpwardVocabulary2 IeeeUpwardVocabularyK.
From Kairn Require Import IeeeUpwardExact IeeeUpward2Facts IeeeUpwardKFacts.
From Kairn Require IeeeOperations.
Import ListNotations.
Open Scope R_scope.

Section Facts.
Variable prec emax : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.
Context {prec_lt_emax_ : BinarySingleNaN.Prec_lt_emax prec emax}.

Notation float := (binary_float prec emax).
Notation xv := (@xval prec emax).
Notation pzero := (IeeeOperations.pzero prec emax).

(* The heads of a canonical state of k limbs. *)
Lemma uk_heads_1 :
  forall (u n : float) (us ns : list float), upward_k (u :: us) (n :: ns) ->
  upward_1 u n /\ (upward_empty_k (u :: us) (n :: ns) <-> upward_empty_1 u n) /\
  (forall x : R, in_upward_k (u :: us) (n :: ns) x -> in_upward_1 u n x).
Proof.
intros u n us ns C. split; [|split].
- destruct C as [[Nu [Nn _]]|N]; [left; split; assumption|].
  right. exact (proj2 (proj2 (proj2 (proj2 (upward_k_heads prec emax u n us ns N))))).
- split; [intros [Nu [Nn _]]; split; assumption|].
  intros [Nu _]. exact (proj2 (upward_k_empty_iff prec emax u n us ns C) Nu).
- intros x K. assert (N := in_upward_k_nonempty prec emax u n us ns x C K).
  destruct (upward_k_heads prec emax u n us ns N) as [_ [_ [L1 [L2 _]]]].
  destruct K as [K1 K2].
  split; [exact (xle_trans _ _ _ L1 K1)|exact (xle_trans _ _ _ K2 L2)].
Qed.

Lemma uk_zeros : forall m : nat, Forall (fun a : float => zero a) (repeat pzero m).
Proof.
intros m. apply Forall_forall. intros x K. rewrite (repeat_spec m pzero x K).
exact (upward2_pzero_zero prec emax).
Qed.

Lemma uk_xval_pad : forall (u : float) (m : nat), xval_k (u :: repeat pzero m) = xv u.
Proof.
intros u m. unfold xval_k, xval. destruct (is_finite prec emax u); [|reflexivity].
rewrite (val_k_cons prec emax), (val_k_zeros prec emax _ (uk_zeros m)), Rplus_0_r. reflexivity.
Qed.

(* A head that is not a NaN and not -infinity, followed by +0s, is a bound. *)
Lemma uk_bound_pad :
  forall (u : float) (m : nat), xlt (XInf true) (xv u) = true -> upward_bound_k (u :: repeat pzero m).
Proof.
intros u m K.
destruct (upward_xval_cases prec emax u) as [[_ E]|[[s [E1 E2]]|[F _]]].
- rewrite E in K. discriminate K.
- subst u. destruct s; [rewrite E2 in K; discriminate K|].
  exact (upward_bound_k_inf prec emax _ (uk_zeros m)).
- left. exact (upper_exp_zeros prec emax u _ F (uk_zeros m)).
Qed.

(* A canonical state of one limb padded with +0s. *)
Lemma uk_pad_1 :
  forall (u n : float) (m : nat), upward_1 u n ->
  upward_k (u :: repeat pzero m) (n :: repeat pzero m) /\
  (upward_empty_k (u :: repeat pzero m) (n :: repeat pzero m) <-> upward_empty_1 u n) /\
  (forall x : R, in_upward_k (u :: repeat pzero m) (n :: repeat pzero m) x <-> in_upward_1 u n x) /\
  (upward_bounded_k (u :: repeat pzero m) (n :: repeat pzero m) <-> upward_bounded_1 u n).
Proof.
intros u n m C.
assert (ZZ : Forall (fun a : float => nan a \/ zero a) (repeat pzero m))
  by (eapply Forall_impl; [|exact (uk_zeros m)]; intros a Z; right; exact Z).
assert (M : forall x : R, in_upward_k (u :: repeat pzero m) (n :: repeat pzero m) x <->
                          in_upward_1 u n x).
{ intros x. unfold in_upward_k, in_upward_1. rewrite 2!uk_xval_pad. tauto. }
assert (B : upward_bounded_k (u :: repeat pzero m) (n :: repeat pzero m) <-> upward_bounded_1 u n)
  by (split; intros K; exact K).
assert (E : upward_empty_k (u :: repeat pzero m) (n :: repeat pzero m) <-> upward_empty_1 u n).
{ split; [intros [Nu [Nn _]]; split; assumption|].
  intros [Nu Nn]. split; [exact Nu|split; [exact Nn|split; exact ZZ]]. }
split; [|split; [exact E|split; [exact M|exact B]]].
destruct C as [CE|N].
- left. exact (proj2 E CE).
- right. destruct N as [N1 [N2 N3]].
  assert (Bn : xlt (XInf true) (xv n) = true).
  { change (XInf true) with (xopp (XInf false)).
    rewrite <- (xopp_involutive (xv n)). rewrite upward_xlt_opp. exact N2. }
  split; [exact (uk_bound_pad u m N3)|split; [exact (uk_bound_pad n m Bn)|]].
  unfold upward_nonempty_1 in *. rewrite 2!uk_xval_pad. split; [exact N1|split; assumption].
Qed.

End Facts.
