(* Round-up expansions of k limbs, for every k, in the real model: the test, the fallback, the
   guarded sum and product, and what the interval product's case table needs
   (docs/developer/design/upward-k.md, "Values" and "The operations"). Model and definitions:
   UpwardKReal.v.

   The test of the listings checks RU(z_i + z_{i+1}) = z_i for every pair but the last (k - 2
   pairs): the networks make the last pair upper-normalized by construction (last2_ok). Where the
   test fails, safe_n n renormalizes again (renorm with a two_sum top, the sum's network) up to
   n times and keeps the first result that passes; else fallback_two, two_sum(z0, RU-sum of the
   rest) padded with zeros, canonical by construction. Proved here, for every k and every n:
   - test_pairs, pairs_test: on a list whose last pair is upper-normalized, the test passes
     exactly when the list is canonical (its limbs being numbers of F);
   - fallback_two_correct: the fallback is canonical, an upper bound of the list's value, of the
     same length;
   - safe_n_correct, safe_correct: the guarded result of a list of numbers of F whose last pair
     is upper-normalized is canonical, an upper bound of the list's value, of the same length,
     whatever the number n of passes; safe_n_canonical: a canonical list is kept as it is;
   - gadd_correct, gmul_correct: the guarded sum (k - 2 passes) and the guarded product (n
     passes) are canonical, upper bounds of the sum and of the product of the values, of k limbs,
     for ALL real operands of the same length k (gmul_opp_l: with the first operand negated);
   - le0_canonical: on a canonical bound, the sign test of the head, le0(z_0) = (z_0 <= 0),
     reads the sign of the value (z_0 <= 0 exactly when the value is <= 0), so the case table of
     the two-limb product, which only reads these tests, applies at every k;
   - lexmax_sel_upper: the greater (lexmax_sel, the listings' form) of two CANONICAL upper
     bounds of the same length is canonical and an upper bound of both;
   - zero_zero_guarded: where both operands contain zero, the greater of two GUARDED candidates (each one the test and the fallback applied to its product)
     is canonical and at least both products.

   The order matters: the guard on each candidate, then the maximum. lexmax reads the order of
   the values on the limbs only for canonical lists (UpwardKRealInvariant.lexlt_iff); a maximum
   taken before the guard could pick the candidate of the smaller value if one of them were not
   canonical (for example (1, -3/4), of value 1/4, against (1/2, 0)), and the guard applied to
   that choice would then bound the smaller product only. Nothing here proves the products
   canonical before the guard, so the guard must come first. Every theorem holds for every
   precision and every emin. *)
From Stdlib Require Import Reals ZArith Lia Lra List Bool.
From Flocq Require Import Core.
From Kairn Require Import Format.
From Kairn Require Upward2RealSum Upward2RealDefs.
From Kairn Require Import UpwardKReal UpwardKRealSum UpwardKRealInvariant UpwardKRealMul.
Import ListNotations.
Open Scope R_scope.

Section Guard.
Variable emin prec : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.

Notation format := (generic_format radix2 (FLT_exp emin prec)).
Notation RU := (round radix2 (FLT_exp emin prec) Zceil).
Notation two_sum := (Upward2RealSum.two_sum emin prec).
Notation unorm := (Upward2RealSum.upper_normalized emin prec).
Notation pairs_ok := (pairs_ok emin prec).
Notation canonical_k := (canonical_k emin prec).
Notation last2_ok := (last2_ok emin prec).
Notation test := (test emin prec).
Notation fallback_two := (fallback_two emin prec).
Notation safe_n := (safe_n emin prec).
Notation safe := (safe emin prec).
Notation gadd := (gadd emin prec).
Notation gmul := (gmul emin prec).
Notation renorm := (renorm emin prec).
Notation rusum_bottom := (rusum_bottom emin prec).
Notation add_k := (add_k emin prec).
Notation mul_k := (mul_k emin prec).

(** * The test *)

Lemma test_cons3 : forall a b c z,
  test (a :: b :: c :: z) = (Req_bool (RU (a + b)) a && test (b :: c :: z))%bool.
Proof. reflexivity. Qed.

Lemma test_short : forall z, (length z <= 2)%nat -> test z = true.
Proof. intros [|a [|b [|c z]]] H; simpl in H; try lia; reflexivity. Qed.

Lemma last2_ok_short : forall z, (length z <= 1)%nat -> last2_ok z.
Proof. intros [|a [|b z]] H; simpl in H; try lia; exact I. Qed.

(* Where the last pair is upper-normalized, the test passes exactly on the canonical lists. *)
Theorem test_pairs : forall z, test z = true -> last2_ok z -> pairs_ok z.
Proof.
induction z as [|a z IH]; intros T L; [exact I|].
destruct z as [|b z]; [exact I|].
destruct z as [|c z].
- change (unorm a b /\ True). split; [exact L | exact I].
- rewrite test_cons3 in T. apply andb_true_iff in T. destruct T as [T1 T2].
  change (unorm a b /\ pairs_ok (b :: c :: z)). split.
  + unfold Upward2RealSum.upper_normalized.
    destruct (Req_dec (RU (a + b)) a) as [E|E]; [now symmetry|].
    rewrite Req_bool_false in T1 by exact E. discriminate.
  + apply IH; [exact T2 | exact L].
Qed.

Theorem pairs_test : forall z, pairs_ok z -> test z = true.
Proof.
induction z as [|a z IH]; intros H; [reflexivity|].
destruct z as [|b z]; [reflexivity|].
destruct z as [|c z]; [reflexivity|].
change (unorm a b /\ pairs_ok (b :: c :: z)) in H. destruct H as [H1 H2].
rewrite test_cons3. apply andb_true_iff. split.
- apply Req_bool_true. symmetry. exact H1.
- now apply IH.
Qed.

(** * The fallback *)

Lemma pairs_ok_zeros : forall n a, format a -> pairs_ok (a :: repeat 0 n).
Proof.
induction n as [|n IH]; intros a Fa; [exact I|].
change (unorm a 0 /\ pairs_ok (0 :: repeat 0 n)). split.
- now apply (unorm_x0 emin prec).
- apply IH, generic_format_0.
Qed.

Theorem fallback_two_correct : forall z, Forall format z ->
  canonical_k (fallback_two z) /\ lsum z <= lsum (fallback_two z) /\
  length (fallback_two z) = length z.
Proof.
intros [|z0 [|r rest]] F.
- split; [apply (canonical_nil emin prec) | simpl; split; [lra | reflexivity]].
- inversion F as [|? ? F0 _]; subst.
  split; [now apply (canonical_one emin prec) | simpl; split; [lra | reflexivity]].
- inversion F as [|? ? F0 Fr]; subst.
  unfold UpwardKReal.fallback_two.
  assert (Fb : format (rusum_bottom (r :: rest))) by now apply (rusum_bottom_fmt emin prec).
  generalize (two_sum_normalized' emin prec z0 (rusum_bottom (r :: rest)) F0 Fb)
    (rusum_bottom_ge emin prec (r :: rest)).
  destruct (two_sum z0 (rusum_bottom (r :: rest))) as [h l] eqn:E.
  destruct (top_format_eq emin prec _ _ _ _ _ (two_sum_format' emin prec) E) as [Fh Fl].
  generalize (top_upper_eq _ _ _ _ _ (two_sum_upper' emin prec) E).
  cbn [fst snd]. intros U N B. split; [|split].
  + split.
    * constructor; [exact Fh | constructor; [exact Fl | apply (Forall_repeat0 emin prec)]].
    * change (unorm h l /\ pairs_ok (l :: repeat 0 (Nat.pred (length (r :: rest))))).
      split; [exact N | now apply pairs_ok_zeros].
  + cbn [lsum]. rewrite lsum_repeat0. cbn [lsum] in B. lra.
  + cbn [length]. rewrite repeat_length. reflexivity.
Qed.

(** * The guarded forms *)

Lemma safe_n_O : forall z, safe_n 0 z = if test z then z else fallback_two z.
Proof. reflexivity. Qed.

Lemma safe_n_S : forall n z,
  safe_n (S n) z = if test z then z else safe_n n (renorm two_sum z (length z)).
Proof. reflexivity. Qed.

(* For any number n of passes. *)
Theorem safe_n_correct : forall n z, Forall format z -> last2_ok z ->
  canonical_k (safe_n n z) /\ lsum z <= lsum (safe_n n z) /\ length (safe_n n z) = length z.
Proof.
induction n as [|n IH]; intros z F L; [rewrite safe_n_O | rewrite safe_n_S];
  destruct (test z) eqn:T.
- split; [split; [exact F | now apply test_pairs] | split; [lra | reflexivity]].
- exact (fallback_two_correct z F).
- split; [split; [exact F | now apply test_pairs] | split; [lra | reflexivity]].
- assert (Hk : (3 <= length z)%nat).
  { destruct (le_lt_dec 3 (length z)) as [K|K]; [exact K|].
    rewrite test_short in T by lia. discriminate. }
  set (z' := renorm two_sum z (length z)).
  assert (F' : Forall format z').
  { apply (renorm_fmt emin prec); [exact (two_sum_format' emin prec) | exact F]. }
  assert (L' : last2_ok z').
  { apply (renorm_last emin prec);
      [lia | exact (two_sum_format' emin prec) | exact (two_sum_normalized' emin prec) | exact F]. }
  assert (V' : lsum z <= lsum z').
  { apply (renorm_ge emin prec); [exact (two_sum_upper' emin prec) | lia]. }
  assert (N' : length z' = length z) by (apply (renorm_len emin prec); lia).
  destruct (IH z' F' L') as [C [V Le]].
  split; [exact C | split; [lra | lia]].
Qed.

Theorem safe_correct : forall z, Forall format z -> last2_ok z ->
  canonical_k (safe z) /\ lsum z <= lsum (safe z) /\ length (safe z) = length z.
Proof. intros z. unfold UpwardKReal.safe. apply safe_n_correct. Qed.

(* A canonical list passes the test: the guard keeps it. *)
Theorem safe_n_canonical : forall n z, canonical_k z -> safe_n n z = z.
Proof.
intros [|n] z [_ P]; [rewrite safe_n_O | rewrite safe_n_S]; now rewrite (pairs_test z P).
Qed.

Theorem gadd_correct : forall m x y, length x = length y ->
  canonical_k (gadd m x y) /\ lsum x + lsum y <= lsum (gadd m x y) /\
  length (gadd m x y) = length x.
Proof.
intros m x y H. unfold UpwardKReal.gadd.
assert (F := add_k_format emin prec m x y H).
assert (L : last2_ok (add_k m x y)).
{ destruct (le_lt_dec 2 (length x)) as [K|K].
  - now apply (add_k_last emin prec).
  - apply last2_ok_short. rewrite (add_k_length emin prec m x y H). lia. }
destruct (safe_correct _ F L) as [C [V Le]].
generalize (add_k_upper emin prec m x y H) (add_k_length emin prec m x y H). intros U N.
split; [exact C | split; [lra | lia]].
Qed.

Theorem gmul_correct : forall n P Q, length Q = length P ->
  canonical_k (gmul n P Q) /\ lsum P * lsum Q <= lsum (gmul n P Q) /\
  length (gmul n P Q) = length P.
Proof.
intros n P Q H. unfold UpwardKReal.gmul.
assert (F := mul_k_format emin prec P Q).
assert (L : last2_ok (mul_k P Q)).
{ destruct (le_lt_dec 2 (length P)) as [K|K].
  - now apply (mul_k_last emin prec).
  - apply last2_ok_short. rewrite (mul_k_length emin prec P Q). lia. }
destruct (safe_n_correct n _ F L) as [C [V Le]].
generalize (mul_k_upper emin prec P Q H) (mul_k_length emin prec P Q). intros U N.
split; [exact C | split; [lra | lia]].
Qed.

(* The lanes of the case table on a negated bound: an upper bound of the negated product. *)
Corollary gmul_opp_l : forall n P Q, length Q = length P ->
  canonical_k (gmul n (map Ropp P) Q) /\ - (lsum P * lsum Q) <= lsum (gmul n (map Ropp P) Q) /\
  length (gmul n (map Ropp P) Q) = length P.
Proof.
intros n P Q H.
destruct (gmul_correct n (map Ropp P) Q ltac:(now rewrite length_map)) as [C [V L]].
rewrite lsum_map_opp in V. rewrite length_map in L.
split; [exact C | split; [lra | exact L]].
Qed.

(** * What the interval product's case table needs *)

(* The sign test of a head reads the sign of the value of a canonical list. *)
Theorem le0_canonical : forall a z, canonical_k (a :: z) ->
  (Upward2RealDefs.le0 a = true <-> lsum (a :: z) <= 0) /\
  (Upward2RealDefs.le0 a = false <-> 0 < lsum (a :: z)).
Proof.
intros a z H. destruct (head_sign emin prec a z H) as [N _].
unfold Upward2RealDefs.le0. split; split; intros K.
- apply N. destruct (Rle_dec a 0) as [D|D]; [exact D|].
  rewrite Rle_bool_false in K by lra. discriminate.
- apply Rle_bool_true. now apply N.
- destruct (Rle_dec a 0) as [D|D]; [rewrite Rle_bool_true in K by exact D; discriminate|].
  destruct (Rlt_or_le 0 (lsum (a :: z))) as [V|V]; [exact V|]. apply N in V. lra.
- apply Rle_bool_false. destruct (Rlt_or_le 0 a) as [D|D]; [exact D|]. apply N in D. lra.
Qed.

(* The greater of two CANONICAL upper bounds of the same length is an upper bound of both. *)
Theorem lexmax_sel_upper : forall z w a b, canonical_k z -> canonical_k w ->
  length z = length w -> a <= lsum z -> b <= lsum w ->
  canonical_k (lexmax_sel z w) /\ Rmax a b <= lsum (lexmax_sel z w) /\
  length (lexmax_sel z w) = length z.
Proof.
intros z w a b Cz Cw L Va Vb.
destruct (lexmax_sel_value emin prec _ _ Cz Cw L) as [C [V L']].
split; [exact C | split; [| exact L']]. rewrite V.
apply Rmax_lub.
- apply Rle_trans with (1 := Va). apply Rmax_l.
- apply Rle_trans with (1 := Vb). apply Rmax_r.
Qed.

(* Both operands contain zero: two GUARDED candidates, P Q and P' Q', then the greater. *)
Theorem zero_zero_guarded : forall n P Q P' Q',
  length Q = length P -> length P' = length P -> length Q' = length P ->
  canonical_k (lexmax_sel (gmul n P Q) (gmul n P' Q')) /\
  Rmax (lsum P * lsum Q) (lsum P' * lsum Q') <= lsum (lexmax_sel (gmul n P Q) (gmul n P' Q')) /\
  length (lexmax_sel (gmul n P Q) (gmul n P' Q')) = length P.
Proof.
intros n P Q P' Q' HQ HP' HQ'.
destruct (gmul_correct n P Q HQ) as [C1 [V1 L1]].
destruct (gmul_correct n P' Q' ltac:(lia)) as [C2 [V2 L2]].
destruct (lexmax_sel_upper _ _ _ _ C1 C2 ltac:(lia) V1 V2) as [C [V L]].
split; [exact C | split; [exact V | lia]].
Qed.

End Guard.
