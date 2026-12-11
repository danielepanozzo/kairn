(* Finite sums for the product of k limbs (docs/developer/design/upward-k.md, "Every number of
   limbs"): the bookkeeping that the network of UpwardKModel.mul_k_lead needs and that does not
   depend on floats.

   The network computes the product P Q level by level: level j holds the products p_i q_(j-i)
   (the anti-diagonal i + j' = j), levels 0 to k - 2 one by one, the levels k - 1 to 2 k - 2 in
   one chain of fma over UpwardKModel.chain_pairs. That the two parts add up to the whole product is
   the Cauchy product of two finite sums with zeros past k (diag_pad), and that the chain covers
   the upper levels exactly is psum2_chain. The same identity counts the positive products of a
   lane (IeeeUpwardKMulNet.v): (k - 1)^2 products of two later limbs. *)
From Stdlib Require Import Reals List Bool Lia Lra.
From Kairn.Gen Require UpwardKModel.
Import ListNotations.
Open Scope R_scope.

(** * Sums over lists of indices *)

Definition rsum (f : nat -> R) (l : list nat) : R := fold_right (fun i s => f i + s) 0 l.

Lemma rsum_nil : forall f, rsum f [] = 0.
Proof. reflexivity. Qed.

Lemma rsum_cons : forall f i l, rsum f (i :: l) = f i + rsum f l.
Proof. reflexivity. Qed.

Lemma rsum_app : forall f l1 l2, rsum f (l1 ++ l2) = rsum f l1 + rsum f l2.
Proof.
intros f l1 l2. induction l1 as [|i l1 IH]; cbn [app].
- rewrite rsum_nil. ring.
- rewrite !rsum_cons, IH. ring.
Qed.

Lemma rsum_ext : forall f g l, (forall i, In i l -> f i = g i) -> rsum f l = rsum g l.
Proof.
intros f g l H. induction l as [|i l IH]; [reflexivity|].
rewrite !rsum_cons, (H i (or_introl eq_refl)).
rewrite IH; [reflexivity|]. intros x Hx. apply H. right. exact Hx.
Qed.

Lemma rsum_le : forall f g l, (forall i, In i l -> f i <= g i) -> rsum f l <= rsum g l.
Proof.
intros f g l H. induction l as [|i l IH]; [rewrite !rsum_nil; lra|].
rewrite !rsum_cons. assert (A := H i (or_introl eq_refl)).
assert (B : rsum f l <= rsum g l) by (apply IH; intros x Hx; apply H; right; exact Hx).
lra.
Qed.

Lemma rsum_plus : forall f g l, rsum (fun i => f i + g i) l = rsum f l + rsum g l.
Proof.
intros f g l. induction l as [|i l IH]; [rewrite !rsum_nil; ring|].
rewrite !rsum_cons, IH. ring.
Qed.

Lemma rsum_scal : forall c f l, rsum (fun i => c * f i) l = c * rsum f l.
Proof.
intros c f l. induction l as [|i l IH]; [rewrite !rsum_nil; ring|].
rewrite !rsum_cons, IH. ring.
Qed.

Lemma rsum_const : forall c l, rsum (fun _ => c) l = INR (length l) * c.
Proof.
intros c l. induction l as [|i l IH].
- rewrite rsum_nil. cbn [length]. rewrite INR_0. ring.
- rewrite rsum_cons, IH. cbn [length]. rewrite S_INR. ring.
Qed.

Lemma rsum_zero : forall f l, (forall i, In i l -> f i = 0) -> rsum f l = 0.
Proof.
intros f l H. rewrite (rsum_ext f (fun _ => 0) l H), rsum_const. ring.
Qed.

Lemma rsum_rev : forall f l, rsum f (rev l) = rsum f l.
Proof.
intros f l. induction l as [|i l IH]; [reflexivity|].
cbn [rev]. rewrite rsum_app, IH, !rsum_cons, rsum_nil. ring.
Qed.

Lemma rsum_seq_app : forall f s n m,
  rsum f (seq s (n + m)) = rsum f (seq s n) + rsum f (seq (s + n) m).
Proof. intros f s n m. rewrite seq_app, rsum_app. reflexivity. Qed.

Lemma rsum_seq_shift : forall f s n, rsum f (seq (S s) n) = rsum (fun i => f (S i)) (seq s n).
Proof.
intros f s n. revert s. induction n as [|n IH]; intros s; [reflexivity|].
cbn [seq]. rewrite !rsum_cons, IH. reflexivity.
Qed.

Lemma rsum_seq_S : forall f s n, rsum f (seq s (S n)) = rsum f (seq s n) + f (s + n)%nat.
Proof.
intros f s n. rewrite seq_S, rsum_app, rsum_cons, rsum_nil. ring.
Qed.

(* Level j >= 1 in the network's order: p_0 q_j, p_j q_0, then the products of two later limbs. *)
Lemma rsum_level : forall f j, (1 <= j)%nat ->
  rsum f (seq 0 (S j)) = f 0%nat + f j + rsum f (seq 1 (Nat.pred j)).
Proof.
intros f j Hj. destruct j as [|j']; [lia|]. cbn [Nat.pred].
rewrite rsum_seq_S. cbn [seq]. rewrite rsum_cons. cbn [Nat.add]. ring.
Qed.

(* Sums of natural numbers, as real numbers. *)
Lemma INR_list_sum_map : forall (f : nat -> nat) l,
  INR (list_sum (map f l)) = rsum (fun i => INR (f i)) l.
Proof.
intros f l. induction l as [|i l IH]; [reflexivity|].
cbn [map list_sum fold_right]. rewrite plus_INR. fold (list_sum (map f l)).
rewrite IH, rsum_cons. reflexivity.
Qed.

(** * The Cauchy product of two finite sums *)

(* The anti-diagonal l of A B: the sum of A i B (l - i), i = 0 .. l. *)
Definition diag (A B : nat -> R) (l : nat) : R := rsum (fun i => A i * B (l - i)%nat) (seq 0 (S l)).

Lemma diag_sum : forall A B N,
  rsum (diag A B) (seq 0 (S N)) = rsum (fun i => A i * rsum B (seq 0 (S (N - i)))) (seq 0 (S N)).
Proof.
intros A B N. induction N as [|N IH].
- unfold diag, rsum. cbn. ring.
- rewrite rsum_seq_S, IH. replace (0 + S N)%nat with (S N) by lia.
  rewrite (rsum_seq_S (fun i => A i * rsum B (seq 0 (S (S N - i)))) 0 (S N)).
  replace (0 + S N)%nat with (S N) by lia.
  rewrite (rsum_ext (fun i => A i * rsum B (seq 0 (S (S N - i))))
             (fun i => A i * rsum B (seq 0 (S (N - i))) + A i * B (S N - i)%nat) (seq 0 (S N))).
  2:{ intros i Hi. apply in_seq in Hi. cbv beta. replace (S N - i)%nat with (S (N - i)) by lia.
      rewrite rsum_seq_S. replace (0 + S (N - i))%nat with (S (N - i)) by lia. ring. }
  rewrite rsum_plus. unfold diag.
  rewrite (rsum_seq_S (fun i => A i * B (S N - i)%nat) 0 (S N)).
  replace (0 + S N)%nat with (S N) by lia. cbv beta.
  replace (S N - S N)%nat with 0%nat by lia.
  change (seq 0 1) with [0%nat]. rewrite rsum_cons, rsum_nil. ring.
Qed.

(* With A and B zero from k on: the anti-diagonals 0 .. 2 k - 2 add up to (sum A) (sum B). *)
Lemma diag_pad : forall (A B : nat -> R) (k : nat), (1 <= k)%nat ->
  (forall i, (k <= i)%nat -> A i = 0) -> (forall j, (k <= j)%nat -> B j = 0) ->
  rsum (diag A B) (seq 0 (2 * k - 1)) = rsum A (seq 0 k) * rsum B (seq 0 k).
Proof.
intros A B k Hk HA HB.
replace (2 * k - 1)%nat with (S (2 * k - 2)) by lia.
rewrite diag_sum.
replace (S (2 * k - 2)) with (k + (k - 1))%nat by lia.
rewrite rsum_seq_app.
rewrite (rsum_zero (fun i => A i * rsum B (seq 0 (S (2 * k - 2 - i)))) (seq (0 + k) (k - 1)))
  by (intros i Hi; apply in_seq in Hi; cbv beta; rewrite HA by lia; ring).
rewrite Rplus_0_r.
rewrite (rsum_ext (fun i => A i * rsum B (seq 0 (S (2 * k - 2 - i))))
           (fun i => rsum B (seq 0 k) * A i) (seq 0 k)).
2:{ intros i Hi. apply in_seq in Hi. cbv beta.
    replace (S (2 * k - 2 - i)) with (k + (k - 1 - i))%nat by lia.
    rewrite rsum_seq_app, (rsum_zero B (seq (0 + k) (k - 1 - i)))
      by (intros j Hj; apply in_seq in Hj; apply HB; lia).
    ring. }
rewrite rsum_scal. ring.
Qed.

(** * Sums over pairs of indices, and the chain's pairs *)

Definition psum2 (F : nat -> nat -> R) (l : list (nat * nat)) : R :=
  fold_right (fun ij s => F (fst ij) (snd ij) + s) 0 l.

Lemma psum2_app : forall F l1 l2, psum2 F (l1 ++ l2) = psum2 F l1 + psum2 F l2.
Proof.
intros F l1 l2. induction l1 as [|ij l1 IH]; cbn [app].
- change (psum2 F []) with 0. ring.
- unfold psum2 in *. cbn [fold_right]. rewrite IH. ring.
Qed.

Lemma psum2_flat_map : forall F (g : nat -> list (nat * nat)) l,
  psum2 F (flat_map g l) = rsum (fun x => psum2 F (g x)) l.
Proof.
intros F g l. induction l as [|x l IH]; [reflexivity|].
cbn [flat_map]. rewrite psum2_app, IH, rsum_cons. reflexivity.
Qed.

Lemma psum2_ext : forall F G l, (forall i j, In (i, j) l -> F i j = G i j) -> psum2 F l = psum2 G l.
Proof.
intros F G l H. induction l as [|[i j] l IH]; [reflexivity|].
unfold psum2 in *. cbn [fold_right fst snd]. rewrite (H i j (or_introl eq_refl)).
rewrite IH; [reflexivity|]. intros a b Hab. apply H. right. exact Hab.
Qed.

Lemma INR_list_sum_pairs : forall (g : nat -> nat -> nat) l,
  INR (list_sum (map (fun ij => g (fst ij) (snd ij)) l)) = psum2 (fun i j => INR (g i j)) l.
Proof.
intros g l. induction l as [|[i j] l IH]; [reflexivity|].
cbn [map list_sum fold_right fst snd]. rewrite plus_INR.
fold (list_sum (map (fun ij => g (fst ij) (snd ij)) l)). rewrite IH. reflexivity.
Qed.

Lemma chain_pairs_in : forall k i j, In (i, j) (UpwardKModel.chain_pairs k) ->
  (i < k)%nat /\ (j < k)%nat /\ (k - 1 <= i + j)%nat.
Proof.
intros k i j H. unfold UpwardKModel.chain_pairs in H.
apply in_flat_map in H. destruct H as [lev [Hlev H]].
apply (proj2 (in_rev _ _)) in Hlev. apply in_seq in Hlev.
apply in_flat_map in H. destruct H as [i' [Hi' H]].
apply (proj2 (in_rev _ _)) in Hi'. apply in_seq in Hi'.
revert H. destruct (Nat.leb i' lev && Nat.ltb (lev - i') k) eqn:E; intros H; [|destruct H].
destruct H as [H|[]]. injection H as <- <-. apply andb_prop in E. destruct E as [E1 E2].
apply Nat.leb_le in E1. apply Nat.ltb_lt in E2. lia.
Qed.

(* The chain covers the anti-diagonals k - 1 .. 2 k - 2, for any F zero past k. *)
Lemma psum2_chain : forall (F : nat -> nat -> R) k, (1 <= k)%nat ->
  (forall i j, (k <= i)%nat \/ (k <= j)%nat -> F i j = 0) ->
  psum2 F (UpwardKModel.chain_pairs k) =
  rsum (fun lev => rsum (fun i => F i (lev - i)%nat) (seq 0 (S lev))) (seq (k - 1) k).
Proof.
intros F k Hk HF. unfold UpwardKModel.chain_pairs.
rewrite psum2_flat_map, rsum_rev. apply rsum_ext. intros lev Hlev. apply in_seq in Hlev.
rewrite psum2_flat_map, rsum_rev.
replace (S lev) with (k + (S lev - k))%nat by lia.
rewrite rsum_seq_app, (rsum_zero _ (seq (0 + k) (S lev - k)))
  by (intros i Hi; apply in_seq in Hi; apply HF; lia).
rewrite Rplus_0_r. apply rsum_ext. intros i Hi. apply in_seq in Hi. cbv beta.
destruct (Nat.leb i lev) eqn:E1; [|apply Nat.leb_gt in E1; lia].
destruct (Nat.ltb (lev - i) k) eqn:E2; cbn [andb]; unfold psum2; cbn [fold_right fst snd].
- ring.
- apply Nat.ltb_ge in E2. rewrite (HF i (lev - i)%nat) by lia. ring.
Qed.

(* The whole product: levels 0 .. k - 2 one by one and the chain, for A B zero past k. *)
Lemma levels_chain_product : forall (A B : nat -> R) k, (1 <= k)%nat ->
  (forall i, (k <= i)%nat -> A i = 0) -> (forall j, (k <= j)%nat -> B j = 0) ->
  rsum (diag A B) (seq 0 (k - 1)) + psum2 (fun i j => A i * B j) (UpwardKModel.chain_pairs k) =
  rsum A (seq 0 k) * rsum B (seq 0 k).
Proof.
intros A B k Hk HA HB.
rewrite <- (diag_pad A B k Hk HA HB).
replace (2 * k - 1)%nat with ((k - 1) + k)%nat by lia.
rewrite rsum_seq_app. replace (0 + (k - 1))%nat with (k - 1)%nat by lia.
f_equal.
rewrite (psum2_chain (fun i j => A i * B j) k Hk).
2:{ intros i j [H|H]; [rewrite HA by exact H|rewrite HB by exact H]; ring. }
apply rsum_ext. intros lev _. unfold diag. reflexivity.
Qed.
