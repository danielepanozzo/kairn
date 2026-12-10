(* Round-up expansions of k limbs, for every k, in the real model: the repaired product
   (docs/developer/design/upward-k.md, "The product"). Model and definitions: UpwardKReal.v; the
   network is mul_kv of experiments/upward-k/py/mulfix.py with flags 9 (ORDER and CHAINFIRST).

   For every number of limbs k and ALL real inputs P, Q of the same length k (no hypothesis
   that they are numbers of F, nor canonical, nor of any sign):
   - mul_k_upper: lsum P * lsum Q <= lsum (mul_k P Q): the result is an upper bound of the
     product of the values (with P or Q negated, of the negated corner products the interval
     product's case table needs: UpwardKRealGuard.gmul_opp_l);
   - mul_k_length: the result has k limbs;
   - mul_k_format: every limb is a number of F;
   - mul_k_tail_nonpos: every limb after the head is <= 0;
   - mul_k_last: the last two limbs are an upper-normalized pair (k >= 2), by construction.

   As for the sum, none of these needs a lemma of exactness: every operation rounds upward, so
   each product, error, fused operation, two-sum and sum of the network is at least its exact
   value, and where the network keeps no error (a list summed into one number) that number is at
   least the exact sum. The upper bound then rests on
   counting: the leading product and its error, the products of the levels 1..k-2 with their
   errors (each carried to the next level), and the chain of fused operations over the pairs
   (i, j) with i + j >= k - 1 cover every pair (i, j), i, j < k, exactly once (the pairs of the
   levels and of the chain are a permutation of the grid: levels_chain_perm), so the sum of
   all the terms the renormalization receives is at least sum_{i,j} p_i q_j = (lsum P)(lsum Q).
   The two errors of two_sum3 a b are not positive when b is a number of F, whatever the
   magnitudes (two_sum3_err_nonpos, from Upward2RealSum.candidate_nonpos twice), which gives the
   signs of the later limbs. Nothing here bounds the width of the result: these are containment,
   format and shape only. Every theorem holds for every precision and every emin. *)
From Stdlib Require Import Reals ZArith Lia Lra List Bool Permutation.
From Flocq Require Import Core.
From Kairn Require Import Format.
From Kairn Require Upward2RealSum.
From Kairn Require Import UpwardKReal UpwardKRealSum.
Import ListNotations.
Open Scope R_scope.

(** * Sums over lists *)

Lemma lsum_map_plus : forall (A : Type) (f g : A -> R) (l : list A),
  lsum (map (fun x => f x + g x) l) = lsum (map f l) + lsum (map g l).
Proof. intros A f g. induction l as [|x l IH]; simpl; [ring | rewrite IH; ring]. Qed.

Lemma lsum_map_le : forall (A : Type) (f g : A -> R) (l : list A),
  (forall x, In x l -> f x <= g x) -> lsum (map f l) <= lsum (map g l).
Proof.
intros A f g. induction l as [|x l IH]; intros H; simpl; [lra|].
generalize (H x (or_introl eq_refl)) (IH (fun y Hy => H y (or_intror Hy))). lra.
Qed.

Lemma lsum_map_scale : forall (A : Type) (c : R) (f : A -> R) (l : list A),
  lsum (map (fun x => c * f x) l) = c * lsum (map f l).
Proof. intros A c f. induction l as [|x l IH]; simpl; [ring | rewrite IH; ring]. Qed.

Lemma lsum_flat_map : forall (A B : Type) (g : B -> R) (f : A -> list B) (l : list A),
  lsum (map g (flat_map f l)) = lsum (map (fun x => lsum (map g (f x))) l).
Proof.
intros A B g f. induction l as [|x l IH]; simpl; [reflexivity|].
rewrite map_app, lsum_app, IH. reflexivity.
Qed.

Lemma lsum_perm : forall l l', Permutation l l' -> lsum l = lsum l'.
Proof. intros l l' H. induction H; simpl; lra. Qed.

Lemma lsum_nth_seq : forall l, lsum (map (fun i => nth i l 0) (seq 0 (length l))) = lsum l.
Proof.
induction l as [|a l IH]; [reflexivity|].
cbn [length seq map lsum nth]. rewrite <- seq_shift, map_map. cbn [nth]. now rewrite IH.
Qed.

Lemma lsum_nth_seq_scale : forall c l,
  lsum (map (fun i => c * nth i l 0) (seq 0 (length l))) = c * lsum l.
Proof.
intros c. induction l as [|a l IH]; [simpl; ring|].
cbn [length seq map lsum nth]. rewrite <- seq_shift, map_map. cbn [nth]. rewrite IH. ring.
Qed.

(** * Lists without repetition *)

Lemma NoDup_flat_map_disj : forall (A B : Type) (f : A -> list B) (l : list A),
  NoDup l -> (forall x, In x l -> NoDup (f x)) ->
  (forall x y b, In x l -> In y l -> In b (f x) -> In b (f y) -> x = y) ->
  NoDup (flat_map f l).
Proof.
intros A B f. induction l as [|x l IH]; intros Hl Hf Hd; [constructor|].
cbn [flat_map]. inversion Hl as [|? ? Hx Hl']; subst.
apply NoDup_app.
- apply Hf. now left.
- apply IH; [exact Hl' | intros y Hy; apply Hf; now right |].
  intros y z b Hy Hz Hb1 Hb2. apply (Hd y z b); auto; now right.
- intros b Hb1 Hb2. apply in_flat_map in Hb2. destruct Hb2 as [y [Hy Hb2]].
  assert (E : x = y) by (apply (Hd x y b); auto; [now left | now right]).
  subst y. contradiction.
Qed.

(** * The pairs of the levels, of the chain, and the grid *)

(* The pairs (i, l - i) of the levels 0..k-2. *)
Definition level_pairs (l : nat) : list (nat * nat) := map (fun i => (i, (l - i)%nat)) (seq 0 (S l)).
Definition lpairs (k : nat) : list (nat * nat) := flat_map level_pairs (seq 0 (k - 1)).
Definition grid (k : nat) : list (nat * nat) :=
  flat_map (fun i => map (fun j => (i, j)) (seq 0 k)) (seq 0 k).

Lemma in_level_pairs : forall l i j, In (i, j) (level_pairs l) <-> (i <= l /\ j = l - i)%nat.
Proof.
intros l i j. unfold level_pairs. rewrite in_map_iff. split.
- intros [i' [E Hi]]. apply in_seq in Hi. injection E as E1 E2. subst. lia.
- intros [Hi Hj]. exists i. split; [now subst | apply in_seq; lia].
Qed.

Lemma in_lpairs : forall k i j, In (i, j) (lpairs k) <-> (i + j < k - 1)%nat.
Proof.
intros k i j. unfold lpairs. rewrite in_flat_map. split.
- intros [l [Hl Hp]]. apply in_seq in Hl. apply in_level_pairs in Hp. lia.
- intros H. exists (i + j)%nat. split; [apply in_seq; lia | apply in_level_pairs; lia].
Qed.

Lemma in_chain_step : forall k lev l i j,
  In (i, j) (flat_map (fun i => if Nat.leb i lev && Nat.ltb (lev - i) k then [(i, (lev - i)%nat)] else []) l) <->
  (In i l /\ i <= lev /\ j = lev - i /\ lev - i < k)%nat.
Proof.
intros k lev l i j. rewrite in_flat_map. split.
- intros [i' [Hi Hp]].
  destruct (Nat.leb i' lev && Nat.ltb (lev - i') k)%bool eqn:C; [|contradiction].
  apply andb_true_iff in C. destruct C as [C1 C2].
  apply Nat.leb_le in C1. apply Nat.ltb_lt in C2.
  destruct Hp as [Hp|[]]. injection Hp as E1 E2. subst. auto.
- intros [Hi [H1 [H2 H3]]]. exists i. split; [exact Hi|].
  assert (C : (Nat.leb i lev && Nat.ltb (lev - i) k)%bool = true).
  { apply andb_true_iff. split; [now apply Nat.leb_le | now apply Nat.ltb_lt]. }
  rewrite C. left. now subst.
Qed.

Lemma in_chain_pairs : forall k i j,
  In (i, j) (chain_pairs k) <-> (i < k /\ j < k /\ k - 1 <= i + j)%nat.
Proof.
intros k i j. unfold chain_pairs. rewrite in_flat_map. split.
- intros [lev [Hl Hp]]. rewrite <- in_rev, in_seq in Hl.
  apply in_chain_step in Hp. destruct Hp as [Hi [H1 [H2 H3]]]. rewrite <- in_rev, in_seq in Hi. lia.
- intros [Hi [Hj Hk]]. exists (i + j)%nat. split; [rewrite <- in_rev, in_seq; lia|].
  apply in_chain_step. split; [rewrite <- in_rev, in_seq; lia | lia].
Qed.

Lemma in_grid : forall k i j, In (i, j) (grid k) <-> (i < k /\ j < k)%nat.
Proof.
intros k i j. unfold grid. rewrite in_flat_map. split.
- intros [i' [Hi Hp]]. apply in_map_iff in Hp. destruct Hp as [j' [E Hj]].
  injection E as E1 E2. subst. apply in_seq in Hi. apply in_seq in Hj. lia.
- intros [Hi Hj]. exists i. split; [apply in_seq; lia|]. apply in_map_iff. exists j.
  split; [reflexivity | apply in_seq; lia].
Qed.

Lemma NoDup_level_pairs : forall l, NoDup (level_pairs l).
Proof.
intros l. unfold level_pairs. apply FinFun.Injective_map_NoDup; [|apply seq_NoDup].
intros a b E. now injection E.
Qed.

Lemma NoDup_lpairs : forall k, NoDup (lpairs k).
Proof.
intros k. unfold lpairs. apply NoDup_flat_map_disj; [apply seq_NoDup | intros; apply NoDup_level_pairs|].
intros x y [i j] _ _ H1 H2. apply in_level_pairs in H1, H2. lia.
Qed.

Lemma NoDup_chain_pairs : forall k, NoDup (chain_pairs k).
Proof.
intros k. unfold chain_pairs. apply NoDup_flat_map_disj; [apply NoDup_rev, seq_NoDup| |].
- intros lev _. apply NoDup_flat_map_disj; [apply NoDup_rev, seq_NoDup| |].
  + intros i _. destruct (Nat.leb i lev && Nat.ltb (lev - i) k)%bool; repeat constructor. easy.
  + intros x y [i j] _ _ H1 H2.
    destruct (Nat.leb x lev && Nat.ltb (lev - x) k)%bool; [|contradiction].
    destruct (Nat.leb y lev && Nat.ltb (lev - y) k)%bool; [|contradiction].
    destruct H1 as [H1|[]]; destruct H2 as [H2|[]]. injection H1 as E1 _. injection H2 as E2 _.
    congruence.
- intros x y [i j] _ _ H1 H2. apply in_chain_step in H1, H2. lia.
Qed.

Lemma NoDup_grid : forall k, NoDup (grid k).
Proof.
intros k. unfold grid. apply NoDup_flat_map_disj; [apply seq_NoDup| |].
- intros i _. apply FinFun.Injective_map_NoDup; [|apply seq_NoDup]. intros a b E. now injection E.
- intros x y [i j] _ _ H1 H2. apply in_map_iff in H1, H2.
  destruct H1 as [a [E1 _]]. destruct H2 as [b [E2 _]]. injection E1 as -> _. now injection E2 as -> _.
Qed.

(* Every pair (i, j) of the grid is in the levels 0..k-2 or in the chain, exactly once. *)
Theorem levels_chain_perm : forall k, Permutation (lpairs k ++ chain_pairs k) (grid k).
Proof.
intros k. apply NoDup_Permutation.
- apply NoDup_app; [apply NoDup_lpairs | apply NoDup_chain_pairs|].
  intros [i j] H1 H2. apply in_lpairs in H1. apply in_chain_pairs in H2. lia.
- apply NoDup_grid.
- intros [i j]. rewrite in_app_iff, in_lpairs, in_chain_pairs, in_grid. lia.
Qed.

Section Mul.
Variable emin prec : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.

Notation format := (generic_format radix2 (FLT_exp emin prec)).
Notation RU := (round radix2 (FLT_exp emin prec) Zceil).
Notation add_up := (Upward2RealSum.add_up emin prec).
Notation sub_up := (Upward2RealSum.sub_up emin prec).
Notation two_sum := (Upward2RealSum.two_sum emin prec).
Notation fast_two_sum := (Upward2RealSum.fast_two_sum emin prec).
Notation two_sum_nonpos := (Upward2RealSum.two_sum_nonpos emin prec).
Notation unorm := (Upward2RealSum.upper_normalized emin prec).
Notation rusum_left := (rusum_left emin prec).
Notation rusum_bottom := (rusum_bottom emin prec).
Notation tsn_from := (tsn_from emin prec).
Notation renorm := (renorm emin prec).
Notation mul_up := (mul_up emin prec).
Notation fma_up := (fma_up emin prec).
Notation fms_up := (fms_up emin prec).
Notation two_sum3 := (two_sum3 emin prec).
Notation two_sum3_any := (two_sum3_any emin prec).
Notation ts_from := (ts_from emin prec).
Notation ts3_from := (ts3_from emin prec).
Notation ts_by := (ts_by emin prec).
Notation level_comb := (level_comb emin prec).
Notation vsum_m := (vsum_m emin prec).
Notation renorm_mul := (renorm_mul emin prec).
Notation mul_k := (mul_k emin prec).

(** * The operations *)

Lemma RU_ge' : forall x, x <= RU x.
Proof. apply (Upward2RealSum.RU_ge emin prec). Qed.
Lemma RU_fmt' : forall x, format (RU x).
Proof. apply (Upward2RealSum.RU_fmt emin prec). Qed.

Lemma mul_up_ge : forall a b, a * b <= mul_up a b.
Proof. intros a b. apply RU_ge'. Qed.
Lemma fma_up_ge : forall a b c, a * b + c <= fma_up a b c.
Proof. intros a b c. apply RU_ge'. Qed.
Lemma fms_up_ge : forall a b c, a * b - c <= fms_up a b c.
Proof. intros a b c. apply RU_ge'. Qed.
Lemma mul_up_fmt : forall a b, format (mul_up a b).
Proof. intros a b. apply RU_fmt'. Qed.
Lemma fma_up_fmt : forall a b c, format (fma_up a b c).
Proof. intros a b c. apply RU_fmt'. Qed.
Lemma fms_up_fmt : forall a b c, format (fms_up a b c).
Proof. intros a b c. apply RU_fmt'. Qed.

(** * two_sum3 *)

Definition sum3 (t : R * R * R) : R := fst (fst t) + snd (fst t) + snd t.
Definition fmt3 (t : R * R * R) : Prop := format (fst (fst t)) /\ format (snd (fst t)) /\ format (snd t).

Lemma two_sum3_upper : forall a b, a + b <= sum3 (two_sum3 a b).
Proof.
intros a b. unfold UpwardKReal.two_sum3, sum3. cbv beta zeta.
generalize (fast_two_sum_upper' emin prec (sub_up a (add_up a b)) b)
  (sub_up_ge emin prec a (add_up a b)).
destruct (fast_two_sum (sub_up a (add_up a b)) b) as [y k]. cbn [fst snd]. lra.
Qed.

Lemma two_sum3_fmt : forall a b, fmt3 (two_sum3 a b).
Proof.
intros a b. unfold UpwardKReal.two_sum3, fmt3. cbv beta zeta.
generalize (fast_two_sum_format' emin prec (sub_up a (add_up a b)) b).
destruct (fast_two_sum (sub_up a (add_up a b)) b) as [y k]. cbn [fst snd].
intros [Fy Fk]. split; [apply (add_up_fmt emin prec) | split; assumption].
Qed.

(* Both errors are at most zero for b in F, whatever the magnitudes: with s = RU(a + b) >= a + b,
   y = RU(RU(a - s) + b) <= 0, and k = RU(RU(r - y) + b) <= 0 with r = RU(a - s) and
   y >= r + b (Upward2RealSum.candidate_nonpos, twice). *)
Lemma two_sum3_err_nonpos : forall a b, format b ->
  snd (fst (two_sum3 a b)) <= 0 /\ snd (two_sum3 a b) <= 0.
Proof.
intros a b Fb. unfold UpwardKReal.two_sum3, Upward2RealSum.fast_two_sum. cbv beta zeta iota.
cbn [fst snd]. split.
- apply (Upward2RealSum.candidate_nonpos emin prec); [exact Fb | apply (add_up_ge emin prec)].
- apply (Upward2RealSum.candidate_nonpos emin prec); [exact Fb | apply (add_up_ge emin prec)].
Qed.

Lemma two_sum3_any_eq : forall a b,
  two_sum3_any a b = if Rle_bool (Rabs b) (Rabs a) then two_sum3 a b else two_sum3 b a.
Proof. intros a b. unfold UpwardKReal.two_sum3_any. now destruct (Rle_bool (Rabs b) (Rabs a)). Qed.

Lemma two_sum3_any_upper : forall a b, a + b <= sum3 (two_sum3_any a b).
Proof.
intros a b. rewrite two_sum3_any_eq. destruct (Rle_bool (Rabs b) (Rabs a)).
- apply two_sum3_upper.
- generalize (two_sum3_upper b a). lra.
Qed.

Lemma two_sum3_any_fmt : forall a b, fmt3 (two_sum3_any a b).
Proof.
intros a b. rewrite two_sum3_any_eq. destruct (Rle_bool (Rabs b) (Rabs a)); apply two_sum3_fmt.
Qed.

Lemma two_sum3_any_err_nonpos : forall a b, format a -> format b ->
  snd (fst (two_sum3_any a b)) <= 0 /\ snd (two_sum3_any a b) <= 0.
Proof.
intros a b Fa Fb. rewrite two_sum3_any_eq.
destruct (Rle_bool (Rabs b) (Rabs a)); now apply two_sum3_err_nonpos.
Qed.

(* A triple (two_sum3_any a b) named (s, y, k) keeps its facts. *)
Lemma two_sum3_any_named : forall a b s y k, two_sum3_any a b = (s, y, k) ->
  a + b <= s + y + k /\ format s /\ format y /\ format k.
Proof.
intros a b s y k E. generalize (two_sum3_any_upper a b) (two_sum3_any_fmt a b).
rewrite E. unfold sum3, fmt3. cbn [fst snd]. tauto.
Qed.

(** * The sums of a level *)

Lemma ts_from_ge : forall l acc, acc + lsum l <= fst (ts_from acc l) + lsum (snd (ts_from acc l)).
Proof.
induction l as [|t l IH]; intros acc; cbn [UpwardKReal.ts_from lsum fst snd]; [lra|].
destruct (two_sum acc t) as [a e] eqn:E.
generalize (top_upper_eq _ _ _ _ _ (two_sum_upper' emin prec) E). intros H.
specialize (IH a). destruct (ts_from a l) as [r es]. cbn [fst snd lsum] in *. lra.
Qed.

Lemma ts_from_fmt : forall l acc, format acc ->
  format (fst (ts_from acc l)) /\ Forall format (snd (ts_from acc l)).
Proof.
induction l as [|t l IH]; intros acc Fa; cbn [UpwardKReal.ts_from fst snd]; [auto|].
destruct (two_sum acc t) as [a e] eqn:E.
destruct (top_format_eq emin prec _ _ _ _ _ (two_sum_format' emin prec) E) as [Fa' Fe].
specialize (IH a Fa'). destruct (ts_from a l) as [r es]. cbn [fst snd] in *.
split; [tauto | constructor; tauto].
Qed.

Lemma ts3_from_ge : forall l acc, acc + lsum l <= fst (ts3_from acc l) + lsum (snd (ts3_from acc l)).
Proof.
induction l as [|t l IH]; intros acc; cbn [UpwardKReal.ts3_from lsum fst snd]; [lra|].
destruct (two_sum3_any acc t) as [[a y] k] eqn:E.
destruct (two_sum3_any_named _ _ _ _ _ E) as [H _].
specialize (IH a). destruct (ts3_from a l) as [r es]. cbn [fst snd lsum] in *. lra.
Qed.

Lemma ts3_from_fmt : forall l acc, format acc ->
  format (fst (ts3_from acc l)) /\ Forall format (snd (ts3_from acc l)).
Proof.
induction l as [|t l IH]; intros acc Fa; cbn [UpwardKReal.ts3_from fst snd]; [auto|].
destruct (two_sum3_any acc t) as [[a y] k] eqn:E.
destruct (two_sum3_any_named _ _ _ _ _ E) as [_ [Fa' [Fy Fk]]].
specialize (IH a Fa'). destruct (ts3_from a l) as [r es]. cbn [fst snd] in *.
split; [tauto | repeat constructor; tauto].
Qed.

Lemma ts_by_ge : forall b acc l, acc + lsum l <= fst (ts_by b acc l) + lsum (snd (ts_by b acc l)).
Proof. intros [|] acc l; [apply ts3_from_ge | apply ts_from_ge]. Qed.

Lemma ts_by_fmt : forall b acc l, format acc ->
  format (fst (ts_by b acc l)) /\ Forall format (snd (ts_by b acc l)).
Proof. intros [|] acc l Fa; [now apply ts3_from_fmt | now apply ts_from_fmt]. Qed.

Lemma level_comb_ge : forall b ps pa ea,
  pa + ea <= fst (level_comb b ps pa ea) + lsum (snd (level_comb b ps pa ea)).
Proof.
intros b [|t ps] pa ea; unfold UpwardKReal.level_comb.
- destruct (two_sum_nonpos pa ea) as [s e] eqn:E.
  generalize (top_upper_eq _ _ _ _ _ (two_sum_nonpos_upper' emin prec) E).
  cbn [fst snd lsum]. lra.
- destruct b.
  + destruct (two_sum3_any pa ea) as [[s y] k] eqn:E.
    destruct (two_sum3_any_named _ _ _ _ _ E) as [H _]. cbn [fst snd lsum]. lra.
  + destruct (two_sum pa ea) as [s e] eqn:E.
    generalize (top_upper_eq _ _ _ _ _ (two_sum_upper' emin prec) E).
    cbn [fst snd lsum]. lra.
Qed.

Lemma level_comb_fmt : forall b ps pa ea,
  format (fst (level_comb b ps pa ea)) /\ Forall format (snd (level_comb b ps pa ea)).
Proof.
intros b [|t ps] pa ea; unfold UpwardKReal.level_comb.
- destruct (two_sum_nonpos pa ea) as [s e] eqn:E.
  destruct (top_format_eq emin prec _ _ _ _ _ (two_sum_nonpos_format' emin prec) E).
  cbn [fst snd]. repeat constructor; assumption.
- destruct b.
  + destruct (two_sum3_any pa ea) as [[s y] k] eqn:E.
    destruct (two_sum3_any_named _ _ _ _ _ E) as [_ [Fs [Fy Fk]]].
    cbn [fst snd]. repeat constructor; assumption.
  + destruct (two_sum pa ea) as [s e] eqn:E.
    destruct (top_format_eq emin prec _ _ _ _ _ (two_sum_format' emin prec) E).
    cbn [fst snd]. repeat constructor; assumption.
Qed.

(** * The terms of the product *)

Section Terms.
Variables P Q : list R.

Notation mterm := (mterm emin prec P Q).
Notation eterm := (eterm emin prec P Q).
Notation lerrs := (lerrs emin prec P Q).
Notation level := (level emin prec P Q).
Notation levels := (levels emin prec P Q).
Notation chain := (chain emin prec P Q).
Notation chain_step := (chain_step emin prec P Q).

Definition pq (ij : nat * nat) : R := nth (fst ij) P 0 * nth (snd ij) Q 0.

(* The rounded products of level j. *)
Definition levterms (j : nat) : R := lsum (map (fun i => mterm i (j - i)) (seq 0 (S j))).

Lemma mterm_fmt : forall i j, format (mterm i j).
Proof. intros i j. apply mul_up_fmt. Qed.

Lemma lerrs_fmt : forall j, Forall format (lerrs j).
Proof.
intros j. unfold UpwardKReal.lerrs. apply Forall_forall. intros x Hx.
apply in_map_iff in Hx. destruct Hx as [i [<- _]]. apply fms_up_fmt.
Qed.

(* A product and its error: at least the exact product. *)
Lemma mterm_eterm_ge : forall i j, nth i P 0 * nth j Q 0 <= mterm i j + eterm i j.
Proof.
intros i j. generalize (fms_up_ge (nth i P 0) (nth j Q 0) (mterm i j)).
unfold UpwardKReal.eterm. lra.
Qed.

(* Level l's products with their errors (those of level l + 1): at least the exact products. *)
Lemma level_terms_ge : forall l,
  lsum (map pq (level_pairs l)) <= levterms l + lsum (lerrs (S l)).
Proof.
intros l. unfold levterms, UpwardKReal.lerrs, level_pairs. cbn [Nat.pred].
rewrite map_map, <- lsum_map_plus. apply lsum_map_le. intros i _.
unfold pq. cbn [fst snd]. apply mterm_eterm_ge.
Qed.

(* The products of level j >= 1, as the level gathers them: m_{0,j}, then the products of two
   tails, then m_{j,0}. *)
Lemma levterms_split : forall j, (1 <= j)%nat ->
  levterms j = mterm 0 j + mterm j 0 + lsum (map (fun i => mterm i (j - i)) (seq 1 (Nat.pred j))).
Proof.
intros [|j] Hj; [lia|]. unfold levterms.
rewrite (seq_S (S j) 0), map_app, lsum_app. cbn [Nat.pred seq map lsum Nat.add].
rewrite Nat.sub_diag, Nat.sub_0_r. ring.
Qed.

Lemma level_ge : forall k j carries, (1 <= j)%nat ->
  levterms j + lsum (lerrs j) + lsum carries <=
  fst (level k j carries) + lsum (snd (level k j carries)).
Proof.
intros k j carries Hj. rewrite (levterms_split j Hj). unfold UpwardKReal.level.
set (use3 := Nat.leb j (k - 3)).
destruct (two_sum_nonpos (mterm 0 j) (mterm j 0)) as [pa0 c1] eqn:E1.
generalize (top_upper_eq _ _ _ _ _ (two_sum_nonpos_upper' emin prec) E1). intros H1.
set (ps := map (fun i => mterm i (j - i)) (seq 1 (Nat.pred j))).
generalize (ts_by_ge use3 pa0 ps). destruct (ts_by use3 pa0 ps) as [pa c2]. cbn [fst snd]. intros H2.
set (L := lerrs j ++ carries).
generalize (tsn_from_ge emin prec (tl L) (hd 0 L)).
destruct (tsn_from (hd 0 L) (tl L)) as [ea c3]. cbn [fst snd]. intros H3.
assert (HL : hd 0 L + lsum (tl L) = lsum (lerrs j) + lsum carries).
{ unfold L. rewrite <- lsum_app. destruct (lerrs j ++ carries); cbn [hd tl lsum]; ring. }
generalize (level_comb_ge use3 ps pa ea). destruct (level_comb use3 ps pa ea) as [acc c4].
cbn [fst snd]. intros H4.
cbn [fst snd lsum]. rewrite !lsum_app. lra.
Qed.

Lemma level_fmt : forall k j carries, Forall format carries ->
  format (fst (level k j carries)) /\ Forall format (snd (level k j carries)).
Proof.
intros k j carries Fc. unfold UpwardKReal.level.
set (use3 := Nat.leb j (k - 3)).
destruct (two_sum_nonpos (mterm 0 j) (mterm j 0)) as [pa0 c1] eqn:E1.
destruct (top_format_eq emin prec _ _ _ _ _ (two_sum_nonpos_format' emin prec) E1) as [Fp0 Fc1].
set (ps := map (fun i => mterm i (j - i)) (seq 1 (Nat.pred j))).
generalize (ts_by_fmt use3 pa0 ps Fp0). destruct (ts_by use3 pa0 ps) as [pa c2]. cbn [fst snd].
intros [Fpa Fc2].
set (L := lerrs j ++ carries).
assert (FL : Forall format L) by (apply Forall_app; split; [apply lerrs_fmt | exact Fc]).
assert (Fh : format (hd 0 L)) by (destruct L; [apply generic_format_0 | now inversion FL]).
generalize (tsn_from_fmt emin prec (tl L) (hd 0 L) Fh).
destruct (tsn_from (hd 0 L) (tl L)) as [ea c3]. cbn [fst snd]. intros [Fea Fc3].
generalize (level_comb_fmt use3 ps pa ea). destruct (level_comb use3 ps pa ea) as [acc c4].
cbn [fst snd]. intros [Facc Fc4].
split; [exact Facc|]. constructor; [exact Fc1|]. repeat (apply Forall_app; split); assumption.
Qed.

Lemma levels_ge : forall n k j carries, (1 <= j)%nat ->
  lsum (map (fun l => levterms l + lsum (lerrs l)) (seq j n)) + lsum carries <=
  lsum (fst (levels k j n carries)) + lsum (snd (levels k j n carries)).
Proof.
induction n as [|n IH]; intros k j carries Hj; cbn [UpwardKReal.levels seq map lsum fst snd]; [lra|].
generalize (level_ge k j carries Hj). destruct (level k j carries) as [t c]. cbn [fst snd]. intros H1.
generalize (IH k (S j) c ltac:(lia)). destruct (levels k (S j) n c) as [ts c']. cbn [fst snd lsum].
intros H2. lra.
Qed.

Lemma levels_fmt : forall n k j carries, Forall format carries ->
  Forall format (fst (levels k j n carries)) /\ Forall format (snd (levels k j n carries)).
Proof.
induction n as [|n IH]; intros k j carries Fc; cbn [UpwardKReal.levels fst snd]; [auto|].
generalize (level_fmt k j carries Fc). destruct (level k j carries) as [t c]. cbn [fst snd].
intros [Ft Fcc]. generalize (IH k (S j) c Fcc). destruct (levels k (S j) n c) as [ts c'].
cbn [fst snd]. intros [Fts Fc']. split; [constructor; assumption | exact Fc'].
Qed.

Lemma levels_len : forall n k j carries, length (fst (levels k j n carries)) = n.
Proof.
induction n as [|n IH]; intros k j carries; cbn [UpwardKReal.levels fst]; [reflexivity|].
destruct (level k j carries) as [t c]. specialize (IH k (S j) c).
destruct (levels k (S j) n c) as [ts c']. cbn [fst length] in *. now rewrite IH.
Qed.

(** * The chain *)

Lemma fold_chain_ge : forall L c, c + lsum (map pq L) <= fold_left chain_step L c.
Proof.
induction L as [|ij L IH]; intros c; cbn [fold_left map lsum]; [lra|].
generalize (IH (chain_step c ij)).
unfold UpwardKReal.chain_step, pq. generalize (fma_up_ge (nth (fst ij) P 0) (nth (snd ij) Q 0) c). lra.
Qed.

Lemma fold_chain_fmt : forall L c, format c -> format (fold_left chain_step L c).
Proof.
induction L as [|ij L IH]; intros c Fc; cbn [fold_left]; [exact Fc|]. apply IH, fma_up_fmt.
Qed.

Lemma chain_ge : forall k, lsum (map pq (chain_pairs k)) <= chain k.
Proof.
intros k. unfold UpwardKReal.chain. destruct (chain_pairs k) as [|ij rest]; [simpl; lra|].
generalize (fold_chain_ge rest (mul_up (nth (fst ij) P 0) (nth (snd ij) Q 0)))
  (mul_up_ge (nth (fst ij) P 0) (nth (snd ij) Q 0)).
cbn [map lsum]. unfold pq. lra.
Qed.

Lemma chain_fmt : forall k, format (chain k).
Proof.
intros k. unfold UpwardKReal.chain. destruct (chain_pairs k) as [|ij rest];
  [apply generic_format_0 | apply fold_chain_fmt, mul_up_fmt].
Qed.

(** * Counting: the levels and the chain give the product of the values *)

Lemma grid_sum : length P = length Q ->
  lsum (map pq (grid (length P))) = lsum P * lsum Q.
Proof.
intros HL. unfold grid. rewrite lsum_flat_map.
rewrite (map_ext (fun x => lsum (map pq (map (fun j => (x, j)) (seq 0 (length P)))))
                 (fun x => nth x P 0 * lsum Q)).
- rewrite (map_ext (fun x => nth x P 0 * lsum Q) (fun x => lsum Q * nth x P 0)) by (intros; ring).
  rewrite lsum_nth_seq_scale. ring.
- intros x. rewrite map_map. unfold pq. cbn [fst snd]. rewrite HL. apply lsum_nth_seq_scale.
Qed.

Theorem levels_chain_sum : length P = length Q ->
  lsum (map pq (lpairs (length P))) + lsum (map pq (chain_pairs (length P))) = lsum P * lsum Q.
Proof.
intros HL. rewrite <- lsum_app, <- map_app, <- (grid_sum HL).
apply lsum_perm, Permutation_map, levels_chain_perm.
Qed.

End Terms.

(** * The first pass of the product's renormalization *)

Lemma vsum_m_cons2 : forall n t t' l,
  vsum_m n (t :: t' :: l) =
  let '(v, es) := vsum_m (Nat.pred n) (t' :: l) in
  match n with
  | O => let '(v', w) := two_sum t v in (v', w :: es)
  | S _ => let '(s, y, k3) := two_sum3_any t v in (s, y :: k3 :: es)
  end.
Proof. reflexivity. Qed.

Lemma vsum_m_ge : forall l n, lsum l <= fst (vsum_m n l) + lsum (snd (vsum_m n l)).
Proof.
induction l as [|t l IH]; intros n; [simpl; lra|].
destruct l as [|t' l]; [simpl; lra|].
rewrite vsum_m_cons2. specialize (IH (Nat.pred n)).
destruct (vsum_m (Nat.pred n) (t' :: l)) as [v es]. cbn [fst snd] in IH.
destruct n as [|n].
- destruct (two_sum t v) as [v' w] eqn:E.
  generalize (top_upper_eq _ _ _ _ _ (two_sum_upper' emin prec) E). cbn [fst snd lsum] in *. lra.
- destruct (two_sum3_any t v) as [[s y] k] eqn:E.
  destruct (two_sum3_any_named _ _ _ _ _ E) as [H _]. cbn [fst snd lsum] in *. lra.
Qed.

Lemma vsum_m_fmt : forall l n, Forall format l ->
  format (fst (vsum_m n l)) /\ Forall format (snd (vsum_m n l)).
Proof.
induction l as [|t l IH]; intros n H; [split; [apply generic_format_0 | constructor]|].
destruct l as [|t' l]; [simpl; split; [now inversion H | constructor]|].
inversion H as [|? ? Ft H']; subst.
rewrite vsum_m_cons2. destruct (IH (Nat.pred n) H') as [_ Fes].
destruct (vsum_m (Nat.pred n) (t' :: l)) as [v es]. cbn [snd] in Fes.
destruct n as [|n].
- destruct (two_sum t v) as [v' w] eqn:E.
  destruct (top_format_eq emin prec _ _ _ _ _ (two_sum_format' emin prec) E). cbn [fst snd].
  split; [assumption | constructor; assumption].
- destruct (two_sum3_any t v) as [[s y] k] eqn:E.
  destruct (two_sum3_any_named _ _ _ _ _ E) as [_ [Fs [Fy Fk]]]. cbn [fst snd].
  split; [assumption | repeat constructor; assumption].
Qed.

Lemma vsum_m_err_nonpos : forall l n, Forall format l -> Forall (le0r) (snd (vsum_m n l)).
Proof.
induction l as [|t l IH]; intros n H; [constructor|].
destruct l as [|t' l]; [constructor|].
inversion H as [|? ? Ft H']; subst.
rewrite vsum_m_cons2. generalize (IH (Nat.pred n) H') (vsum_m_fmt (t' :: l) (Nat.pred n) H').
destruct (vsum_m (Nat.pred n) (t' :: l)) as [v es]. cbn [fst snd]. intros Nes [Fv _].
destruct n as [|n].
- generalize (snd_nonpos emin prec _ t v (two_sum_format' emin prec) (two_sum_normalized' emin prec) Ft Fv).
  destruct (two_sum t v) as [v' w]. cbn [snd]. intros Hw. constructor; assumption.
- generalize (two_sum3_any_err_nonpos t v Ft Fv).
  destruct (two_sum3_any t v) as [[s y] k]. cbn [fst snd]. intros [Hy Hk].
  constructor; [exact Hy | constructor; [exact Hk | exact Nes]].
Qed.

Lemma renorm_mul_pass : forall b0 r1 rest k3,
  renorm_mul (b0 :: r1 :: rest) (S (S (S k3))) =
  let '(v, es) := vsum_m k3 (r1 :: rest) in
  let '(z0, w1) := fast_two_sum b0 v in
  z0 :: renorm two_sum_nonpos (w1 :: es) (S (S k3)).
Proof. reflexivity. Qed.

Lemma renorm_mul_two : forall b0 r1 rest,
  renorm_mul (b0 :: r1 :: rest) 2 =
  let '(z0, z1) := fast_two_sum b0 (rusum_bottom (r1 :: rest)) in [z0; z1].
Proof. reflexivity. Qed.

Lemma renorm_mul_ge : forall k b, (1 <= k)%nat -> lsum b <= lsum (renorm_mul b k).
Proof.
intros k b Hk. destruct k as [|[|k]]; [lia| |].
- cbn [UpwardKReal.renorm_mul lsum]. generalize (rusum_bottom_ge emin prec b). lra.
- destruct b as [|b0 [|r1 rest]].
  + change (lsum [] <= lsum (repeat 0 (S (S k)))). rewrite lsum_repeat0. simpl. lra.
  + change (lsum [b0] <= lsum (b0 :: repeat 0 (S k))). cbn [lsum]. rewrite lsum_repeat0. lra.
  + destruct k as [|k].
    * rewrite renorm_mul_two. destruct (fast_two_sum b0 (rusum_bottom (r1 :: rest))) as [z0 z1] eqn:E.
      generalize (top_upper_eq _ _ _ _ _ (fast_two_sum_upper' emin prec) E)
        (rusum_bottom_ge emin prec (r1 :: rest)).
      cbn [lsum]. lra.
    * rewrite renorm_mul_pass. generalize (vsum_m_ge (r1 :: rest) k).
      destruct (vsum_m k (r1 :: rest)) as [v es]. cbn [fst snd]. intros H1.
      destruct (fast_two_sum b0 v) as [z0 w1] eqn:E.
      generalize (top_upper_eq _ _ _ _ _ (fast_two_sum_upper' emin prec) E).
      generalize (renorm_ge emin prec (S (S k)) two_sum_nonpos (w1 :: es)
                    (two_sum_nonpos_upper' emin prec) ltac:(lia)).
      cbn [lsum] in *. lra.
Qed.

Lemma renorm_mul_len : forall k b, (1 <= k)%nat -> length (renorm_mul b k) = k.
Proof.
intros k b Hk. destruct k as [|[|k]]; [lia | reflexivity|].
destruct b as [|b0 [|r1 rest]].
- simpl. now rewrite repeat_length.
- simpl. now rewrite repeat_length.
- destruct k as [|k]; [rewrite renorm_mul_two; now destruct (fast_two_sum _ _)|].
  rewrite renorm_mul_pass. destruct (vsum_m k (r1 :: rest)) as [v es].
  destruct (fast_two_sum b0 v) as [z0 w1].
  cbn [length]. rewrite (renorm_len emin prec); [reflexivity | lia].
Qed.

Lemma renorm_mul_fmt : forall k b, Forall format b -> Forall format (renorm_mul b k).
Proof.
intros k b Hb. destruct k as [|[|k]]; [constructor | constructor; [now apply (rusum_bottom_fmt emin prec) | constructor]|].
destruct b as [|b0 [|r1 rest]].
- apply (Forall_repeat0 emin prec).
- inversion Hb; subst. constructor; [assumption | apply (Forall_repeat0 emin prec)].
- inversion Hb as [|? ? F0 Hr]; subst.
  destruct k as [|k].
  + rewrite renorm_mul_two. destruct (fast_two_sum b0 (rusum_bottom (r1 :: rest))) as [z0 z1] eqn:E.
    destruct (top_format_eq emin prec _ _ _ _ _ (fast_two_sum_format' emin prec) E).
    repeat constructor; assumption.
  + rewrite renorm_mul_pass. destruct (vsum_m_fmt (r1 :: rest) k Hr) as [Fv Fes].
    destruct (vsum_m k (r1 :: rest)) as [v es]. destruct (fast_two_sum b0 v) as [z0 w1] eqn:E.
    destruct (top_format_eq emin prec _ _ _ _ _ (fast_two_sum_format' emin prec) E). cbn [fst snd] in *.
    constructor; [assumption|].
    apply (renorm_fmt emin prec); [exact (two_sum_nonpos_format' emin prec) | constructor; assumption].
Qed.

Lemma renorm_mul_last : forall k b, (2 <= k)%nat -> Forall format b -> last2_ok emin prec (renorm_mul b k).
Proof.
intros k b Hk Hb. destruct k as [|[|k]]; [lia | lia|].
destruct b as [|b0 [|r1 rest]].
- change (last2_ok emin prec (0 :: repeat 0 (S k))). apply (last2_ok_zeros emin prec), generic_format_0.
- inversion Hb; subst. now apply (last2_ok_zeros emin prec).
- inversion Hb as [|? ? F0 Hr]; subst.
  destruct k as [|k].
  + rewrite renorm_mul_two.
    generalize (fast_two_sum_normalized' emin prec b0 (rusum_bottom (r1 :: rest)) F0
                  (rusum_bottom_fmt emin prec _ Hr)).
    destruct (fast_two_sum b0 (rusum_bottom (r1 :: rest))). easy.
  + rewrite renorm_mul_pass. destruct (vsum_m_fmt (r1 :: rest) k Hr) as [Fv Fes].
    destruct (vsum_m k (r1 :: rest)) as [v es]. destruct (fast_two_sum b0 v) as [z0 w1] eqn:E.
    destruct (top_format_eq emin prec _ _ _ _ _ (fast_two_sum_format' emin prec) E) as [_ Fw].
    cbn [fst snd] in *.
    assert (IHk : last2_ok emin prec (renorm two_sum_nonpos (w1 :: es) (S (S k)))).
    { apply (renorm_last emin prec); [lia | exact (two_sum_nonpos_format' emin prec) |
                          exact (two_sum_nonpos_normalized' emin prec) | constructor; assumption]. }
    assert (L : length (renorm two_sum_nonpos (w1 :: es) (S (S k))) = S (S k))
      by (apply (renorm_len emin prec); lia).
    revert IHk L. generalize (renorm two_sum_nonpos (w1 :: es) (S (S k))).
    intros [|l1 [|l2 L']] IHk L; simpl in L; try lia. exact IHk.
Qed.

Lemma renorm_mul_tail_nonpos : forall k b, Forall format b -> Forall le0r (tl (renorm_mul b k)).
Proof.
intros k b Fb. destruct k as [|[|k]]; [constructor | constructor|].
destruct b as [|b0 [|r1 rest]].
- exact (Forall_repeat0_nonpos (S k)).
- exact (Forall_repeat0_nonpos (S k)).
- inversion Fb as [|? ? F0 Fr]; subst.
  destruct k as [|k].
  + rewrite renorm_mul_two.
    generalize (snd_nonpos emin prec _ b0 (rusum_bottom (r1 :: rest)) (fast_two_sum_format' emin prec)
                  (fast_two_sum_normalized' emin prec) F0 (rusum_bottom_fmt emin prec _ Fr)).
    destruct (fast_two_sum b0 (rusum_bottom (r1 :: rest))) as [z0 z1]. cbn [snd tl].
    intros H1. constructor; [exact H1 | constructor].
  + rewrite renorm_mul_pass.
    generalize (vsum_m_fmt (r1 :: rest) k Fr) (vsum_m_err_nonpos (r1 :: rest) k Fr).
    destruct (vsum_m k (r1 :: rest)) as [v es]. cbn [fst snd]. intros [Fv Fes] Nes.
    generalize (snd_nonpos emin prec _ b0 v (fast_two_sum_format' emin prec)
                  (fast_two_sum_normalized' emin prec) F0 Fv) (fast_two_sum_format' emin prec b0 v).
    destruct (fast_two_sum b0 v) as [z0 w1]. cbn [fst snd tl]. intros H1 [_ Fw].
    apply (renorm_nonpos emin prec); constructor; assumption.
Qed.

(** * The product *)

(* f j, then f (S l) over j..j+n-1, is f over j..j+n-1, then f (j + n). *)
Lemma lsum_shift : forall (f : nat -> R) n j,
  f j + lsum (map (fun l => f (S l)) (seq j n)) = lsum (map f (seq j n)) + f (j + n)%nat.
Proof.
intros f. induction n as [|n IH]; intros j; cbn [seq map lsum].
- rewrite Nat.add_0_r. ring.
- generalize (IH (S j)). rewrite <- Nat.add_succ_comm. intros H. lra.
Qed.

Lemma mul_k_cons2 : forall P Q k2, length P = S (S k2) ->
  mul_k P Q =
  let p := UpwardKReal.mterm emin prec P Q 0 0 in
  let '(ts, carries) := UpwardKReal.levels emin prec P Q (S (S k2)) 1 k2 [] in
  let tlast := rusum_left (UpwardKReal.chain emin prec P Q (S (S k2)) ::
                           UpwardKReal.lerrs emin prec P Q (S k2) ++ carries) in
  renorm_mul (p :: ts ++ [tlast]) (S (S k2)).
Proof. intros P Q k2 H. unfold UpwardKReal.mul_k. now rewrite H. Qed.

(* The network for k >= 2: the renormalization of terms that are numbers of F, whose sum is at
   least the product of the values when the operands have the same length. *)
Lemma mul_k_net : forall P Q k2, length P = S (S k2) ->
  exists b, mul_k P Q = renorm_mul b (S (S k2)) /\ Forall format b /\
  (length Q = length P -> lsum P * lsum Q <= lsum b).
Proof.
intros P Q k2 HP. rewrite (mul_k_cons2 P Q k2 HP).
set (k := S (S k2)).
generalize (levels_ge P Q k2 k 1 [] ltac:(lia)) (levels_fmt P Q k2 k 1 [] (Forall_nil _)).
destruct (UpwardKReal.levels emin prec P Q k 1 k2 []) as [ts c']. cbn [fst snd lsum].
intros Hl [Fts Fc'].
set (ch := UpwardKReal.chain emin prec P Q k).
set (le := UpwardKReal.lerrs emin prec P Q) in *.
set (tlast := rusum_left (ch :: le (S k2) ++ c')).
set (p := UpwardKReal.mterm emin prec P Q 0 0).
exists (p :: ts ++ [tlast]). split; [reflexivity|]. split.
- constructor; [apply mul_up_fmt|]. apply Forall_app. split; [exact Fts|].
  constructor; [|constructor]. apply (rusum_left_fmt emin prec). constructor; [apply chain_fmt|].
  apply Forall_app. split; [apply lerrs_fmt | exact Fc'].
- intros HQ.
  assert (Ht : ch + lsum (le (S k2)) + lsum c' <= tlast).
  { generalize (rusum_left_ge emin prec (ch :: le (S k2) ++ c')).
    unfold tlast. cbn [lsum]. rewrite lsum_app. lra. }
  assert (Hc : lsum (map (pq P Q) (chain_pairs k)) <= ch) by apply chain_ge.
  (* the levels 0..k-2, each with its products' errors *)
  assert (Hlev : lsum (map (pq P Q) (lpairs k)) <=
                 lsum (map (fun l => levterms P Q l + lsum (le (S l))) (seq 0 (S k2)))).
  { unfold lpairs. rewrite lsum_flat_map. replace (k - 1)%nat with (S k2) by (unfold k; lia).
    apply lsum_map_le. intros l _. apply level_terms_ge. }
  (* regrouped: the errors of level l + 1 go with the products of level l *)
  assert (H0 : levterms P Q 0 = p).
  { unfold levterms, p. cbn [seq map lsum Nat.sub]. ring. }
  assert (Hre : lsum (map (fun l => levterms P Q l + lsum (le (S l))) (seq 0 (S k2))) =
                p + lsum (map (fun l => levterms P Q l + lsum (le l)) (seq 1 k2))
                + lsum (le (S k2))).
  { rewrite !lsum_map_plus. cbn [seq map lsum]. rewrite H0.
    generalize (lsum_shift (fun l => lsum (le l)) k2 1). cbn [Nat.add]. intros E. lra. }
  generalize (levels_chain_sum P Q (eq_sym HQ)). rewrite HP. fold k. intros Hsum.
  cbn [lsum]. rewrite lsum_app. cbn [lsum]. lra.
Qed.

Theorem mul_k_upper : forall P Q, length Q = length P -> lsum P * lsum Q <= lsum (mul_k P Q).
Proof.
intros P Q HQ. destruct P as [|a [|a' P']].
- destruct Q; [|discriminate]. simpl. lra.
- destruct Q as [|b [|b' Q']]; try discriminate.
  cbn [UpwardKReal.mul_k length nth lsum]. generalize (mul_up_ge a b). lra.
- destruct (mul_k_net (a :: a' :: P') Q (length P') eq_refl) as [b [E [_ H]]].
  rewrite E. generalize (renorm_mul_ge (S (S (length P'))) b ltac:(lia)) (H HQ). lra.
Qed.

Theorem mul_k_length : forall P Q, length (mul_k P Q) = length P.
Proof.
intros P Q. destruct P as [|a [|a' P']]; [reflexivity | reflexivity|].
destruct (mul_k_net (a :: a' :: P') Q (length P') eq_refl) as [b [E _]].
rewrite E, renorm_mul_len; [reflexivity | lia].
Qed.

Theorem mul_k_format : forall P Q, Forall format (mul_k P Q).
Proof.
intros P Q. destruct P as [|a [|a' P']]; [constructor | repeat constructor; apply mul_up_fmt|].
destruct (mul_k_net (a :: a' :: P') Q (length P') eq_refl) as [b [E [F _]]].
rewrite E. now apply renorm_mul_fmt.
Qed.

Theorem mul_k_last : forall P Q, (2 <= length P)%nat -> last2_ok emin prec (mul_k P Q).
Proof.
intros P Q Hk. destruct P as [|a [|a' P']]; simpl in Hk; try lia.
destruct (mul_k_net (a :: a' :: P') Q (length P') eq_refl) as [b [E [F _]]].
rewrite E. apply renorm_mul_last; [lia | exact F].
Qed.

Theorem mul_k_tail_nonpos : forall P Q, Forall le0r (tl (mul_k P Q)).
Proof.
intros P Q. destruct P as [|a [|a' P']]; [constructor | constructor|].
destruct (mul_k_net (a :: a' :: P') Q (length P') eq_refl) as [b [E [F _]]].
rewrite E. now apply renorm_mul_tail_nonpos.
Qed.

End Mul.
