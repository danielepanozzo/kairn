(* Round-up expansions of k limbs, for every k, in the real model: the invariant and the order
   (docs/developer/design/upward-k.md, "Values"). Model and definitions: UpwardKReal.v. Ported
   from the probe's rocq/UpkInvariant.v (experiments/upward-k/), with the signs of the head and
   the listing's form of lexmax added.

   canonical_k z: every limb a number of F and every adjacent pair upper-normalized,
   z_i = RU(z_i + z_{i+1}). Proved here, for every length:
   - canonical_strong: canonical_k z holds exactly when every limb is a number of F and every
     limb is the sum rounded up of itself and all the limbs below it,
     z_i = RU(z_i + z_{i+1} + ... + z_{k-1}) (the strong form);
   - head_round: the head is RU of the value v = z_0 + ... + z_{k-1}, so v <= z_0 and
     v > pred(z_0) (the head alone is an upper bound, within one gap of the format), and the
     limbs after the head sum to at most zero;
   - head_sign: z_0 <= 0 exactly when v <= 0, z_0 < 0 exactly when v < 0, and z_0 = 0 gives
     v = 0 (the sign tests of the product read the head; head_nonpos_iff is the first);
   - tail_nonpos, truncate: every sum of the limbs after the first j >= 1 is <= 0, so the first
     j limbs are still an upper bound of v, and they are still canonical;
   - canonical_unique: two canonical lists of the same length and the same value are equal
     (one representation per value);
   - lexlt_iff, lexmax_value, lexmax_canonical: for canonical lists of the same length the
     lexicographic order of the limbs is the order of the values, and lexmax (the first pair of
     limbs that differ decides) returns the list of the greater value, which is canonical;
   - lexmax_sel_eq, lexmax_sel_value: the listing's form lexmax_sel is lexmax for any two lists
     of the same length, so the same holds of it (canonical, the greater value, the length).

   The key step of canonical_strong (pairwise => strong) uses that pred(a) - a is a number of F
   for every a of F (it is -ulp of pred(a), or -ulp(-a) for a <= 0), so a limb b > pred(a) - a
   has pred(b) >= pred(a) - a. Every theorem holds for every precision and every emin. *)
From Stdlib Require Import Reals ZArith Lia Lra List Bool.
From Flocq Require Import Core.
From Kairn Require Import Format.
From Kairn Require Upward2RealSum Upward2RealDefs Upward2RealOrder.
From Kairn Require Import UpwardKReal UpwardKRealSum.
Import ListNotations.
Open Scope R_scope.

(** * Selects limb by limb *)

Lemma map2_blend_true : forall a b, length a = length b ->
  map2 (Upward2RealDefs.blend true) a b = a.
Proof.
induction a as [|x a IH]; intros [|y b] H; simpl in H; try lia; [reflexivity|].
cbn [map2]. rewrite IH by lia. reflexivity.
Qed.

Lemma map2_blend_false : forall a b, length a = length b ->
  map2 (Upward2RealDefs.blend false) a b = b.
Proof.
induction a as [|x a IH]; intros [|y b] H; simpl in H; try lia; [reflexivity|].
cbn [map2]. rewrite IH by lia. reflexivity.
Qed.

Lemma map2_length : forall f a b, length a = length b -> length (map2 f a b) = length a.
Proof. induction a as [|x a IH]; intros [|y b] H; simpl in *; try lia. f_equal. apply IH. lia. Qed.

Section Invariant.
Variable emin prec : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.

Notation fexp := (FLT_exp emin prec).
Notation format := (generic_format radix2 fexp).
Notation RU := (round radix2 fexp Zceil).
Notation pred := (pred radix2 fexp).
Notation unorm := (Upward2RealSum.upper_normalized emin prec).
Notation pairs_ok := (pairs_ok emin prec).
Notation canonical_k := (canonical_k emin prec).

Lemma pairs_ok_cons2 : forall a b z, pairs_ok (a :: b :: z) = (unorm a b /\ pairs_ok (b :: z)).
Proof. reflexivity. Qed.

Fixpoint strong (z : list R) : Prop :=
  match z with
  | [] => True
  | a :: z' => a = RU (a + lsum z') /\ strong z'
  end.

Lemma unorm_iff : forall h l, format h -> unorm h l <-> (l <= 0 /\ pred h < h + l).
Proof. intros h l Fh. now apply (Upward2RealSum.upper_normalized_iff emin prec). Qed.

(* pred(a) - a is a number of F. *)
Lemma pred_sub_fmt : forall a, format a -> format (pred a - a).
Proof.
intros a Fa. destruct (Rlt_or_le 0 a) as [Ha|Ha].
- replace (pred a - a) with (- ulp radix2 fexp (pred a)).
  + apply generic_format_opp, generic_format_ulp; auto with typeclass_instances.
  + generalize (pred_plus_ulp radix2 fexp a Ha Fa). lra.
- replace (pred a - a) with (- ulp radix2 fexp (- a)).
  + apply generic_format_opp, generic_format_ulp; auto with typeclass_instances.
  + assert (E : pred a = - succ radix2 fexp (- a)) by reflexivity.
    rewrite E, (succ_eq_pos radix2 fexp (- a)) by lra. ring.
Qed.

(* The step: a, b in F, (a, b) upper-normalized and b = RU(T) give (a, T) upper-normalized. *)
Lemma unorm_extend : forall a b T, format a -> format b ->
  unorm a b -> b = RU T -> unorm a T.
Proof.
intros a b T Fa Fb Hab HbT.
apply (proj1 (unorm_iff a b Fa)) in Hab. destruct Hab as [Hb0 Hpa].
assert (HbT' : unorm b (T - b)).
{ unfold Upward2RealSum.upper_normalized. now replace (b + (T - b)) with T by ring. }
apply (proj1 (unorm_iff b (T - b) Fb)) in HbT'. destruct HbT' as [HT HpbT].
assert (Hp : pred a - a <= pred b).
{ apply (pred_ge_gt radix2 fexp); [now apply pred_sub_fmt | exact Fb | lra]. }
apply (proj2 (unorm_iff a T Fa)). split; lra.
Qed.

(* The converse step: (a, T) upper-normalized and b = RU(T) give (a, b) upper-normalized. *)
Lemma unorm_shrink : forall a b T, format a -> unorm a T -> b = RU T -> unorm a b.
Proof.
intros a b T Fa HaT HbT.
apply (proj1 (unorm_iff a T Fa)) in HaT. destruct HaT as [HT Hp].
assert (H1 : T <= b) by (rewrite HbT; apply (Upward2RealSum.RU_ge emin prec)).
assert (H2 : b <= 0) by (rewrite HbT; now apply (Upward2RealSum.RU_nonpos emin prec)).
apply (proj2 (unorm_iff a b Fa)). split; lra.
Qed.

Theorem pairs_strong : forall z, Forall format z -> pairs_ok z -> strong z.
Proof.
induction z as [|a z IH]; intros Fz Hz; [exact I|].
inversion Fz as [|? ? Fa Fz']; subst.
destruct z as [|b z].
- split; [|exact I]. cbn [lsum]. rewrite Rplus_0_r.
  symmetry. now apply (Upward2RealSum.RU_id emin prec).
- rewrite pairs_ok_cons2 in Hz. destruct Hz as [Hab Hz].
  assert (S' : strong (b :: z)) by (apply IH; assumption).
  split; [|exact S'].
  destruct S' as [Hb _]. inversion Fz' as [|? ? Fb _]; subst.
  apply (unorm_extend a b (lsum (b :: z)) Fa Fb Hab). exact Hb.
Qed.

Theorem strong_pairs : forall z, Forall format z -> strong z -> pairs_ok z.
Proof.
induction z as [|a z IH]; intros Fz Hz; [exact I|].
inversion Fz as [|? ? Fa Fz']; subst.
destruct z as [|b z]; [exact I|].
rewrite pairs_ok_cons2. destruct Hz as [Ha Hz]. split; [|apply IH; assumption].
destruct Hz as [Hb _].
apply (unorm_shrink a b (lsum (b :: z)) Fa); [exact Ha | exact Hb].
Qed.

Theorem canonical_strong : forall z, canonical_k z <-> Forall format z /\ strong z.
Proof.
intros z. unfold UpwardKReal.canonical_k. split; intros [F H]; split; trivial.
- now apply pairs_strong.
- now apply strong_pairs.
Qed.

Lemma canonical_tail : forall a z, canonical_k (a :: z) -> canonical_k z.
Proof.
intros a z H. apply canonical_strong in H. destruct H as [F [_ S]].
apply canonical_strong. split; [now inversion F | exact S].
Qed.

Lemma canonical_nil : canonical_k [].
Proof. split; [constructor | exact I]. Qed.

Lemma canonical_one : forall a, format a -> canonical_k [a].
Proof. intros a Fa. split; [constructor; [exact Fa | constructor] | exact I]. Qed.

(** * The head *)

Theorem head_round : forall a z, canonical_k (a :: z) ->
  a = RU (lsum (a :: z)) /\ lsum (a :: z) <= a /\ pred a < lsum (a :: z) /\ lsum z <= 0.
Proof.
intros a z H. apply canonical_strong in H. destruct H as [F [Ha _]].
inversion F as [|? ? Fa _]; subst.
generalize Ha. intros Ha'. apply (proj1 (unorm_iff a (lsum z) Fa)) in Ha'.
cbn [lsum]. split; [exact Ha | repeat split; lra].
Qed.

Theorem head_nonpos_iff : forall a z, canonical_k (a :: z) -> (a <= 0 <-> lsum (a :: z) <= 0).
Proof.
intros a z H. destruct (head_round a z H) as [Ha [H1 _]]. split; intros K; [lra|].
rewrite Ha. now apply (Upward2RealSum.RU_nonpos emin prec).
Qed.

(* A canonical list whose head is zero has the value zero: its value is above pred(0) = -eta,
   and the next head, a number of F between that value and zero, is zero too. *)
Lemma head_zero : forall z a, canonical_k (a :: z) -> a = 0 -> lsum (a :: z) = 0.
Proof.
induction z as [|b z IH]; intros a H Ha.
- cbn [lsum]. lra.
- destruct (head_round a (b :: z) H) as [_ [H1 [H2 _]]].
  rewrite Ha, (pred_0 radix2 fexp), (ulp_FLT_0 radix2 emin prec) in H2.
  assert (Cb : canonical_k (b :: z)) by now apply canonical_tail with a.
  destruct (head_round b z Cb) as [Hb [Hb1 _]].
  assert (Fb : format b) by (destruct Cb as [Fl _]; now inversion Fl).
  assert (Lb : lsum (b :: z) <= 0) by (cbn [lsum] in H1 |- *; lra).
  assert (B0 : b <= 0) by (rewrite Hb; now apply (Upward2RealSum.RU_nonpos emin prec)).
  assert (Bz : b = 0).
  { apply (Upward2RealOrder.format_small_zero emin prec b Fb).
    unfold Statements.eta. rewrite Rabs_left1 by exact B0. cbn [lsum] in *. lra. }
  generalize (IH b Cb Bz). cbn [lsum] in *. lra.
Qed.

Theorem head_sign : forall a z, canonical_k (a :: z) ->
  (a <= 0 <-> lsum (a :: z) <= 0) /\ (a < 0 <-> lsum (a :: z) < 0) /\
  (a = 0 -> lsum (a :: z) = 0).
Proof.
intros a z H. destruct (head_round a z H) as [_ [H1 _]].
assert (N := head_nonpos_iff a z H). assert (Z := head_zero z a H).
split; [exact N | split; [split; intros K | exact Z]].
- lra.
- destruct (Req_dec a 0) as [E|E]; [generalize (Z E); lra|].
  generalize (proj2 N ltac:(lra)). lra.
Qed.

(** * Truncation *)

Theorem tail_nonpos : forall z j, canonical_k z -> (1 <= j)%nat -> lsum (skipn j z) <= 0.
Proof.
induction z as [|a z IH]; intros j H Hj; [rewrite skipn_nil; simpl; lra|].
destruct j as [|j]; [lia|]. cbn [skipn].
destruct j as [|j].
- cbn [skipn]. now destruct (head_round a z H) as [_ [_ [_ K]]].
- apply IH; [now apply canonical_tail with a | lia].
Qed.

Lemma canonical_firstn : forall j z, canonical_k z -> canonical_k (firstn j z).
Proof.
induction j as [|j IH]; intros z H; [split; [constructor | exact I]|].
destruct z as [|a z]; [split; [constructor | exact I]|].
cbn [firstn].
assert (Ht : canonical_k (firstn j z)) by (apply IH; now apply canonical_tail with a).
destruct H as [F P]. inversion F as [|? ? Fa _]; subst.
destruct z as [|b z].
- rewrite firstn_nil. split; [constructor; [exact Fa | constructor] | exact I].
- destruct j as [|j].
  + split; [constructor; [exact Fa | constructor] | exact I].
  + cbn [firstn] in *. destruct Ht as [Ft Pt]. split; [constructor; assumption|].
    rewrite pairs_ok_cons2 in P |- *. split; [tauto | exact Pt].
Qed.

Theorem truncate : forall z j v, canonical_k z -> (1 <= j)%nat -> v <= lsum z ->
  v <= lsum (firstn j z) /\ canonical_k (firstn j z).
Proof.
intros z j v H Hj Hv. split; [|now apply canonical_firstn].
rewrite <- (firstn_skipn j z), lsum_app in Hv.
generalize (tail_nonpos z j H Hj). lra.
Qed.

(** * One representation per value, and the order *)

Theorem canonical_unique : forall z w, canonical_k z -> canonical_k w ->
  length z = length w -> lsum z = lsum w -> z = w.
Proof.
induction z as [|a z IH]; intros [|b w] Hz Hw Hl Hs; simpl in Hl; try lia; [reflexivity|].
destruct (head_round a z Hz) as [Ha _]. destruct (head_round b w Hw) as [Hb _].
assert (E : a = b) by (rewrite Ha, Hb, Hs; reflexivity). subst b.
f_equal. apply IH; [now apply canonical_tail with a | now apply canonical_tail with a | lia |].
cbn [lsum] in Hs. lra.
Qed.

Fixpoint lexlt (z w : list R) : Prop :=
  match z, w with
  | a :: z', b :: w' => a < b \/ (a = b /\ lexlt z' w')
  | _, _ => False
  end.

Lemma lexlt_value : forall z w, canonical_k z -> canonical_k w -> length z = length w ->
  lexlt z w -> lsum z < lsum w.
Proof.
induction z as [|a z IH]; intros [|b w] Hz Hw Hl L; simpl in Hl, L; try lia; try contradiction.
destruct (head_round a z Hz) as [Ha _]. destruct (head_round b w Hw) as [Hb _].
destruct L as [L|[E L]].
- destruct (Rlt_or_le (lsum (a :: z)) (lsum (b :: w))) as [K|K]; [exact K|].
  exfalso. apply (Upward2RealSum.RU_le emin prec) in K. rewrite <- Ha, <- Hb in K. lra.
- subst b. cbn [lsum].
  assert (K : lsum z < lsum w).
  { apply IH; [now apply canonical_tail with a | now apply canonical_tail with a | lia | exact L]. }
  lra.
Qed.

Lemma lex_total : forall z w, length z = length w -> lexlt z w \/ z = w \/ lexlt w z.
Proof.
induction z as [|a z IH]; intros [|b w] Hl; simpl in Hl; try lia; [right; left; reflexivity|].
destruct (Rtotal_order a b) as [H|[H|H]].
- left. simpl. left. exact H.
- subst b. destruct (IH w ltac:(lia)) as [K|[K|K]].
  + left. simpl. right. split; [reflexivity | exact K].
  + right; left. now subst.
  + right; right. simpl. right. split; [reflexivity | exact K].
- right; right. simpl. left. exact H.
Qed.

Theorem lexlt_iff : forall z w, canonical_k z -> canonical_k w -> length z = length w ->
  (lexlt z w <-> lsum z < lsum w).
Proof.
intros z w Hz Hw Hl. split; [now apply lexlt_value|].
intros K. destruct (lex_total z w Hl) as [L|[E|L]]; [exact L| |].
- subst. lra.
- generalize (lexlt_value w z Hw Hz (eq_sym Hl) L). lra.
Qed.

Lemma lexmax_first_spec : forall z w, length z = length w ->
  if lexmax_first z w then (lexlt w z \/ z = w) else lexlt z w.
Proof.
induction z as [|a z IH]; intros [|b w] Hl; simpl in Hl; try lia; cbn [UpwardKReal.lexmax_first].
- now right.
- destruct (Req_EM_T a b) as [E|E].
  + subst b. specialize (IH w ltac:(lia)). revert IH.
    destruct (lexmax_first z w); intros IH; simpl.
    * destruct IH as [IH|IH]; [left; right; split; [reflexivity | exact IH] | right; now subst].
    * right. split; [reflexivity | exact IH].
  + destruct (Rlt_dec b a) as [L|L]; simpl.
    * left. left. exact L.
    * left. destruct (Rtotal_order a b) as [H|[H|H]]; [exact H | now elim E | now elim L].
Qed.

Theorem lexmax_value : forall z w, canonical_k z -> canonical_k w -> length z = length w ->
  lsum (lexmax z w) = Rmax (lsum z) (lsum w).
Proof.
intros z w Hz Hw Hl. unfold UpwardKReal.lexmax.
generalize (lexmax_first_spec z w Hl). destruct (lexmax_first z w); intros H.
- destruct H as [H|H].
  + generalize (lexlt_value w z Hw Hz (eq_sym Hl) H). intros K.
    rewrite Rmax_left; lra.
  + subst. rewrite Rmax_left; lra.
- generalize (lexlt_value z w Hz Hw Hl H). intros K. rewrite Rmax_right; lra.
Qed.

Theorem lexmax_canonical : forall z w, canonical_k z -> canonical_k w ->
  canonical_k (lexmax z w) /\ (length z = length w -> length (lexmax z w) = length z).
Proof.
intros z w Hz Hw. unfold UpwardKReal.lexmax.
destruct (lexmax_first z w); split; trivial. intros L. now rewrite L.
Qed.

(** * The listing's form of lexmax *)

Lemma lexmax_sel_length : forall z w, length z = length w -> length (lexmax_sel z w) = length z.
Proof.
induction z as [|a z IH]; intros [|b w] H; simpl in H; try lia; [reflexivity|].
cbn [UpwardKReal.lexmax_sel length]. f_equal.
rewrite map2_length; [apply IH; lia|]. rewrite IH by lia. rewrite map2_length; lia.
Qed.

Theorem lexmax_sel_eq : forall z w, length z = length w -> lexmax_sel z w = lexmax z w.
Proof.
induction z as [|a z IH]; intros [|b w] H; simpl in H; try lia; [reflexivity|].
assert (Lz : length z = length w) by lia.
assert (Ls : forall f, length (lexmax_sel z w) = length (map2 f z w)).
{ intros f. rewrite lexmax_sel_length, map2_length; lia. }
cbn [UpwardKReal.lexmax_sel]. unfold UpwardKReal.lexmax. cbn [UpwardKReal.lexmax_first].
unfold Upward2RealDefs.vmax, Upward2RealDefs.eqb.
destruct (Req_EM_T a b) as [E|E].
- subst b. rewrite (Rlt_bool_false a a) by lra. rewrite Req_bool_true by reflexivity.
  cbn [andb]. rewrite map2_blend_true by apply Ls.
  rewrite IH by exact Lz. unfold UpwardKReal.lexmax. now destruct (lexmax_first z w).
- destruct (Rlt_dec b a) as [L|L].
  + rewrite (Rlt_bool_true b a L). rewrite Req_bool_true by reflexivity.
    rewrite (Req_bool_false a b E). cbn [andb].
    rewrite map2_blend_false by apply Ls. rewrite map2_blend_true by exact Lz. reflexivity.
  + rewrite (Rlt_bool_false b a) by lra. rewrite (Req_bool_false b a) by (intros K; now elim E).
    rewrite Req_bool_true by reflexivity. cbn [andb].
    rewrite map2_blend_false by apply Ls. rewrite map2_blend_false by exact Lz. reflexivity.
Qed.

Theorem lexmax_sel_value : forall z w, canonical_k z -> canonical_k w -> length z = length w ->
  canonical_k (lexmax_sel z w) /\ lsum (lexmax_sel z w) = Rmax (lsum z) (lsum w) /\
  length (lexmax_sel z w) = length z.
Proof.
intros z w Hz Hw Hl. rewrite lexmax_sel_eq by exact Hl.
destruct (lexmax_canonical z w Hz Hw) as [C L].
split; [exact C | split; [now apply lexmax_value | now apply L]].
Qed.

End Invariant.
