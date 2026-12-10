(* Round-up expansions of k limbs: the sum, proved for every k (a probe).

   Model: UpkDefs.v (the library's real model: format F of precision prec, gradual underflow, no
   overflow, RU rounding toward +infinity). For every number of limbs k, every number m of
   levels gathered exactly, and ALL real inputs x, y of length k (no hypothesis that they are
   numbers of F, nor that they are canonical):

   - add_k_upper: lsum (add_k m x y) >= lsum x + lsum y (the result is an upper bound: an
     interval whose bounds are computed so contains the exact range);
   - add_k_length: the result has k limbs;
   - add_k_format: every limb is a number of F;
   - add_k_tail_nonpos: every limb after the head is <= 0;
   - add_k_last: the last two limbs are an upper-normalized pair (k >= 2), by construction;
   - gadd_correct: the guarded sum (the network, the invariant's test, the generic fallback with
     up to k - 2 passes of renormalization; safe_n_correct for any number of passes) is
     canonical (every adjacent pair upper-normalized, every limb in F), an upper bound, and of k
     limbs.

   None of these needs a lemma of exactness: each step's result is at least its exact value
   (the "upper-bound chain"), and normalization comes from the two-sums' own lemma
   (Upward2RealSum.two_sum_normalized), which holds for any first operand. The proofs are
   inductions on the lists: one lemma per building block (the sums of a list, the cascade of
   the heads, the gathering of the levels, the vector sum, the renormalization). *)
From Stdlib Require Import Reals ZArith Lia Lra List.
From Flocq Require Import Core.
From Kairn Require Import Format.
From Kairn Require Upward2RealSum.
From Upk Require Import UpkDefs.
Import ListNotations.
Open Scope R_scope.

Section Sum.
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
Notation rusum_from := (rusum_from emin prec).
Notation rusum_left := (rusum_left emin prec).
Notation rusum_bottom := (rusum_bottom emin prec).
Notation casc := (casc emin prec).
Notation heads := (heads emin prec).
Notation tsn_from := (tsn_from emin prec).
Notation gather := (gather emin prec).
Notation vsum := (vsum emin prec).
Notation renorm := (renorm emin prec).
Notation add_k := (add_k emin prec).
Notation pairs_ok := (pairs_ok emin prec).
Notation canonical_k := (canonical_k emin prec).
Notation test := (test emin prec).
Notation fallback_two := (fallback_two emin prec).
Notation safe_n := (safe_n emin prec).
Notation safe := (safe emin prec).
Notation gadd := (gadd emin prec).

(** * Facts on the operations *)

Lemma add_up_ge : forall a b, a + b <= add_up a b.
Proof. intros a b. apply (Upward2RealSum.RU_ge emin prec). Qed.

Lemma sub_up_ge : forall a b, a - b <= sub_up a b.
Proof. intros a b. apply (Upward2RealSum.RU_ge emin prec). Qed.

Lemma add_up_fmt : forall a b, format (add_up a b).
Proof. intros a b. apply (Upward2RealSum.RU_fmt emin prec). Qed.

Definition top_upper (top : R -> R -> R * R) : Prop :=
  forall a b, a + b <= fst (top a b) + snd (top a b).
Definition top_format (top : R -> R -> R * R) : Prop :=
  forall a b, format (fst (top a b)) /\ format (snd (top a b)).
Definition top_normalized (top : R -> R -> R * R) : Prop :=
  forall a b, format a -> format b -> unorm (fst (top a b)) (snd (top a b)).

Lemma two_sum_upper' : top_upper two_sum.
Proof. intros a b. apply (Upward2RealSum.two_sum_upper emin prec). Qed.
Lemma two_sum_format' : top_format two_sum.
Proof. intros a b. apply (Upward2RealSum.two_sum_format emin prec). Qed.
Lemma two_sum_normalized' : top_normalized two_sum.
Proof. intros a b _ Fb. now apply (Upward2RealSum.two_sum_normalized emin prec). Qed.

Lemma fast_two_sum_upper' : top_upper fast_two_sum.
Proof. intros a b. apply (Upward2RealSum.fast_two_sum_upper emin prec). Qed.
Lemma fast_two_sum_format' : top_format fast_two_sum.
Proof. intros a b. apply (Upward2RealSum.fast_two_sum_format emin prec). Qed.
Lemma fast_two_sum_normalized' : top_normalized fast_two_sum.
Proof. intros a b _ Fb. now apply (Upward2RealSum.fast_two_sum_normalized emin prec). Qed.

Lemma two_sum_nonpos_upper' : top_upper two_sum_nonpos.
Proof. intros a b. apply (Upward2RealSum.two_sum_nonpos_upper emin prec). Qed.
Lemma two_sum_nonpos_format' : top_format two_sum_nonpos.
Proof. intros a b. apply (Upward2RealSum.two_sum_nonpos_format emin prec). Qed.
Lemma two_sum_nonpos_normalized' : top_normalized two_sum_nonpos.
Proof. intros a b Fa Fb. now apply (Upward2RealSum.two_sum_nonpos_normalized emin prec). Qed.

(* A pair (top a b) named (s, t) keeps its facts. *)
Lemma top_upper_eq : forall top a b s t, top_upper top -> top a b = (s, t) -> a + b <= s + t.
Proof. intros top a b s t H E. generalize (H a b). rewrite E. easy. Qed.
Lemma top_format_eq : forall top a b s t, top_format top -> top a b = (s, t) -> format s /\ format t.
Proof. intros top a b s t H E. generalize (H a b). rewrite E. easy. Qed.

(** * Lists *)

Lemma lsum_app : forall a b, lsum (a ++ b) = lsum a + lsum b.
Proof. induction a as [|x a IH]; intros b; simpl; [ring | rewrite IH; ring]. Qed.

Lemma lsum_repeat0 : forall n, lsum (repeat 0 n) = 0.
Proof. induction n as [|n IH]; simpl; [reflexivity | rewrite IH; ring]. Qed.

Lemma Forall_repeat0 : forall n, Forall format (repeat 0 n).
Proof. induction n; simpl; constructor; auto. apply generic_format_0. Qed.

Lemma lsum_map_opp : forall l, lsum (map Ropp l) = - lsum l.
Proof. induction l as [|a l IH]; simpl; [ring | rewrite IH; ring]. Qed.

(** * Sums rounded up of a list *)

Lemma rusum_from_ge : forall l acc, acc + lsum l <= rusum_from acc l.
Proof.
induction l as [|t l IH]; intros acc; cbn [UpkDefs.rusum_from lsum]; [lra|].
generalize (IH (add_up acc t)) (add_up_ge acc t). lra.
Qed.

Lemma rusum_from_fmt : forall l acc, format acc -> format (rusum_from acc l).
Proof.
induction l as [|t l IH]; intros acc Fa; cbn [UpkDefs.rusum_from]; [exact Fa|].
apply IH, add_up_fmt.
Qed.

Lemma rusum_left_ge : forall l, lsum l <= rusum_left l.
Proof. intros [|a l]; cbn [UpkDefs.rusum_left lsum]; [lra | apply rusum_from_ge]. Qed.

Lemma rusum_left_fmt : forall l, Forall format l -> format (rusum_left l).
Proof.
intros [|a l] H; cbn [UpkDefs.rusum_left]; [apply generic_format_0|].
apply rusum_from_fmt. now inversion H.
Qed.

Lemma rusum_bottom_cons2 : forall a b l,
  rusum_bottom (a :: b :: l) = add_up (rusum_bottom (b :: l)) a.
Proof. reflexivity. Qed.

Lemma rusum_bottom_ge : forall l, lsum l <= rusum_bottom l.
Proof.
induction l as [|a l IH]; [simpl; lra|].
destruct l as [|b l]; [simpl; lra|].
rewrite rusum_bottom_cons2. cbn [lsum] in *.
generalize (add_up_ge (rusum_bottom (b :: l)) a). lra.
Qed.

Lemma rusum_bottom_fmt : forall l, Forall format l -> format (rusum_bottom l).
Proof.
induction l as [|a l IH]; intros H; [apply generic_format_0|].
destruct l as [|b l]; cbn [UpkDefs.rusum_bottom]; [now inversion H | apply add_up_fmt].
Qed.

(** * The heads *)

Lemma casc_len : forall j b n p, length (casc b n p j) = j.
Proof. induction j as [|j IH]; intros b n p; simpl; [reflexivity | now rewrite IH]. Qed.

Lemma casc_fmt : forall j b n p, Forall format (casc b n p j).
Proof. induction j as [|j IH]; intros b n p; simpl; constructor; auto. apply add_up_fmt. Qed.

(* The cascade's chain: D <= b + n gives D <= prev + the cascade, with no lemma of exactness. *)
Lemma casc_ge : forall j b n prev D,
  D <= b + n -> (j = O -> D <= prev) -> D <= prev + lsum (casc b n prev j).
Proof.
induction j as [|j IH]; intros b n prev D H1 H2; cbn [UpkDefs.casc lsum].
- specialize (H2 eq_refl). lra.
- set (n' := sub_up n prev). set (c := add_up b n').
  assert (E1 : n - prev <= n') by apply sub_up_ge.
  assert (E2 : b + n' <= c) by apply add_up_ge.
  assert (K : D - prev <= c + lsum (casc b n' c j)).
  { apply IH; [lra | intros _; lra]. }
  lra.
Qed.

Lemma heads_ge : forall x0 y0 m, x0 + y0 <= fst (heads x0 y0 m) + lsum (snd (heads x0 y0 m)).
Proof.
intros x0 y0 m. unfold UpkDefs.heads.
destruct (two_sum x0 y0) as [s c1] eqn:E.
generalize (top_upper_eq _ _ _ _ _ two_sum_upper' E). intros H.
destruct m as [|[|m]]; cbn [fst snd lsum]; [lra | lra|].
set (big := Rle_bool (Rabs y0) (Rabs x0)).
set (a := if big then x0 else y0). set (b := if big then y0 else x0).
assert (Hab : a + b = x0 + y0) by (unfold a, b; destruct big; ring).
assert (Hr : a - s <= sub_up a s) by apply sub_up_ge.
assert (K : x0 + y0 - s <= c1 + lsum (casc b (sub_up a s) c1 (S m))).
{ apply casc_ge; [lra | discriminate]. }
lra.
Qed.

Lemma heads_len : forall x0 y0 m, (1 <= m)%nat -> length (snd (heads x0 y0 m)) = m.
Proof.
intros x0 y0 m Hm. unfold UpkDefs.heads. destruct (two_sum x0 y0) as [s c1].
destruct m as [|[|m]]; simpl; [lia | reflexivity | now rewrite casc_len].
Qed.

Lemma heads_fmt : forall x0 y0 m, Forall format (snd (heads x0 y0 m)).
Proof.
intros x0 y0 m. unfold UpkDefs.heads.
destruct (two_sum x0 y0) as [s c1] eqn:E.
destruct (top_format_eq _ _ _ _ _ two_sum_format' E) as [_ F1].
destruct m as [|[|m]]; cbn [snd].
- repeat constructor; assumption.
- repeat constructor; assumption.
- constructor; [assumption | apply casc_fmt].
Qed.

(** * The levels *)

Lemma tsn_from_ge : forall l acc,
  acc + lsum l <= fst (tsn_from acc l) + lsum (snd (tsn_from acc l)).
Proof.
induction l as [|t l IH]; intros acc; cbn [UpkDefs.tsn_from lsum fst snd]; [lra|].
destruct (two_sum_nonpos acc t) as [a e] eqn:E.
generalize (top_upper_eq _ _ _ _ _ two_sum_nonpos_upper' E). intros H.
specialize (IH a). destruct (tsn_from a l) as [r es]. cbn [fst snd lsum] in *. lra.
Qed.

Lemma tsn_from_fmt : forall l acc, format acc ->
  format (fst (tsn_from acc l)) /\ Forall format (snd (tsn_from acc l)).
Proof.
induction l as [|t l IH]; intros acc Fa; cbn [UpkDefs.tsn_from fst snd]; [auto|].
destruct (two_sum_nonpos acc t) as [a e] eqn:E.
destruct (top_format_eq _ _ _ _ _ two_sum_nonpos_format' E) as [Fa' Fe].
specialize (IH a Fa'). destruct (tsn_from a l) as [r es]. cbn [fst snd] in *.
split; [tauto | constructor; tauto].
Qed.

Definition psum (p : R * R) : R := fst p + snd p.

Lemma zipw_len : forall f a b, length a = length b -> length (zipw f a b) = length a.
Proof. induction a as [|x a IH]; intros [|y b] H; simpl in *; try lia. f_equal. apply IH. lia. Qed.

Lemma zipw_ge : forall f, top_upper f -> forall a b, length a = length b ->
  lsum a + lsum b <= lsum (map psum (zipw f a b)).
Proof.
intros f Hf. induction a as [|x a IH]; intros [|y b] H; simpl in *; try lia; [lra|].
generalize (Hf x y) (IH b ltac:(lia)). unfold psum. lra.
Qed.

Lemma zipw_fmt : forall f, top_format f -> forall a b,
  Forall (fun p => format (fst p) /\ format (snd p)) (zipw f a b).
Proof. intros f Hf. induction a as [|x a IH]; intros [|y b]; simpl; constructor; auto. Qed.

Lemma gather_ge : forall cs ps m eprev carries, length cs = length ps ->
  lsum cs + lsum (map psum ps) + lsum eprev + lsum carries <= lsum (gather m cs ps eprev carries).
Proof.
induction cs as [|c cs IH]; intros [|[s e] ps] m eprev carries Hl; simpl in Hl; try lia.
- cbn [UpkDefs.gather lsum map]. generalize (rusum_left_ge (eprev ++ carries)).
  rewrite lsum_app. lra.
- destruct m as [|m]; cbn [UpkDefs.gather lsum map psum fst snd].
  + generalize (rusum_left_ge (c :: s :: eprev ++ carries)) (IH ps O [e] [] ltac:(lia)).
    cbn [lsum]. rewrite lsum_app. unfold psum. cbn [fst snd]. lra.
  + generalize (tsn_from_ge (s :: eprev ++ carries) c).
    destruct (tsn_from c (s :: eprev ++ carries)) as [t errs]. cbn [fst snd lsum].
    generalize (IH ps m [e] errs ltac:(lia)). cbn [lsum]. rewrite lsum_app.
    unfold psum. cbn [fst snd]. lra.
Qed.

Lemma gather_cons : forall cs ps m eprev carries,
  exists t rest, gather m cs ps eprev carries = t :: rest.
Proof.
intros [|c cs] [|[s e] ps] m eprev carries; cbn [UpkDefs.gather]; eauto.
destruct m; [eauto|]. destruct (tsn_from c (s :: eprev ++ carries)). eauto.
Qed.

Lemma gather_fmt : forall cs ps m eprev carries,
  Forall format cs -> Forall (fun p => format (fst p) /\ format (snd p)) ps ->
  Forall format eprev -> Forall format carries ->
  Forall format (gather m cs ps eprev carries).
Proof.
induction cs as [|c cs IH]; intros [|[s e] ps] m eprev carries Hc Hp He Hk; cbn [UpkDefs.gather].
1-3: constructor; [apply rusum_left_fmt, Forall_app; tauto | constructor].
inversion Hc as [|? ? Fc Hc']; subst. inversion Hp as [|? ? [Fs Fe] Hp']; subst.
cbn [fst snd] in Fs, Fe.
destruct m as [|m].
- constructor.
  + apply rusum_left_fmt. constructor; [exact Fc | constructor; [exact Fs | apply Forall_app; tauto]].
  + apply IH; auto.
- destruct (tsn_from_fmt (s :: eprev ++ carries) c Fc) as [Ft Ferr].
  destruct (tsn_from c (s :: eprev ++ carries)) as [t errs]. cbn [fst snd] in *.
  constructor; [exact Ft | apply IH; auto].
Qed.

(** * Renormalization *)

Lemma vsum_cons2 : forall t t' l,
  vsum (t :: t' :: l) =
  let '(v, es) := vsum (t' :: l) in let '(v', w) := two_sum_nonpos t v in (v', w :: es).
Proof. reflexivity. Qed.

Lemma vsum_ge : forall l, lsum l <= fst (vsum l) + lsum (snd (vsum l)).
Proof.
induction l as [|t l IH]; [simpl; lra|].
destruct l as [|t' l]; [simpl; lra|].
rewrite vsum_cons2. destruct (vsum (t' :: l)) as [v es]. cbn [fst snd] in IH.
destruct (two_sum_nonpos t v) as [v' w] eqn:E.
generalize (top_upper_eq _ _ _ _ _ two_sum_nonpos_upper' E). cbn [fst snd lsum] in *. lra.
Qed.

Lemma vsum_fmt : forall l, Forall format l -> format (fst (vsum l)) /\ Forall format (snd (vsum l)).
Proof.
induction l as [|t l IH]; intros H; [split; [apply generic_format_0 | constructor]|].
destruct l as [|t' l]; [simpl; split; [now inversion H | constructor]|].
inversion H as [|? ? Ft H']; subst.
rewrite vsum_cons2. destruct (IH H') as [_ Fes]. destruct (vsum (t' :: l)) as [v es].
destruct (two_sum_nonpos t v) as [v' w] eqn:E.
destruct (top_format_eq _ _ _ _ _ two_sum_nonpos_format' E). cbn [fst snd] in *.
split; [assumption | constructor; assumption].
Qed.

Lemma renorm_pass : forall top b0 r1 rest k,
  renorm top (b0 :: r1 :: rest) (S (S (S k))) =
  let '(v, es) := vsum (r1 :: rest) in
  let '(z0, w1) := top b0 v in
  z0 :: renorm two_sum_nonpos (w1 :: es) (S (S k)).
Proof. reflexivity. Qed.

Lemma renorm_two : forall top b0 r1 rest,
  renorm top (b0 :: r1 :: rest) 2 =
  let '(z0, z1) := top b0 (rusum_bottom (r1 :: rest)) in [z0; z1].
Proof. reflexivity. Qed.

Lemma renorm_ge : forall k top b, top_upper top -> (1 <= k)%nat ->
  lsum b <= lsum (renorm top b k).
Proof.
induction k as [|k IH]; intros top b Ht Hk; [lia|].
destruct k as [|k].
- cbn [UpkDefs.renorm lsum]. generalize (rusum_bottom_ge b). lra.
- destruct b as [|b0 [|r1 rest]].
  + change (lsum [] <= lsum (repeat 0 (S (S k)))). rewrite lsum_repeat0. simpl. lra.
  + change (lsum [b0] <= lsum (b0 :: repeat 0 (S k))). cbn [lsum]. rewrite lsum_repeat0. lra.
  + destruct k as [|k].
    * rewrite renorm_two. destruct (top b0 (rusum_bottom (r1 :: rest))) as [z0 z1] eqn:E.
      generalize (top_upper_eq _ _ _ _ _ Ht E) (rusum_bottom_ge (r1 :: rest)).
      cbn [lsum]. lra.
    * rewrite renorm_pass. generalize (vsum_ge (r1 :: rest)).
      destruct (vsum (r1 :: rest)) as [v es]. cbn [fst snd]. intros H1.
      destruct (top b0 v) as [z0 w1] eqn:E.
      generalize (top_upper_eq _ _ _ _ _ Ht E).
      generalize (IH two_sum_nonpos (w1 :: es) two_sum_nonpos_upper' ltac:(lia)).
      cbn [lsum] in *. lra.
Qed.

Lemma renorm_len : forall k top b, (1 <= k)%nat -> length (renorm top b k) = k.
Proof.
induction k as [|k IH]; intros top b Hk; [lia|].
destruct k as [|k]; [reflexivity|].
destruct b as [|b0 [|r1 rest]].
- simpl. now rewrite repeat_length.
- simpl. now rewrite repeat_length.
- destruct k as [|k]; [rewrite renorm_two; now destruct (top _ _)|].
  rewrite renorm_pass. destruct (vsum (r1 :: rest)) as [v es]. destruct (top b0 v) as [z0 w1].
  cbn [length]. rewrite IH; [reflexivity | lia].
Qed.

Lemma renorm_fmt : forall k top b, top_format top -> Forall format b ->
  Forall format (renorm top b k).
Proof.
induction k as [|k IH]; intros top b Ht Hb; [constructor|].
destruct k as [|k]; [constructor; [now apply rusum_bottom_fmt | constructor]|].
destruct b as [|b0 [|r1 rest]].
- apply Forall_repeat0.
- inversion Hb; subst. constructor; [assumption | apply Forall_repeat0].
- inversion Hb as [|? ? F0 Hr]; subst.
  destruct k as [|k].
  + rewrite renorm_two. destruct (top b0 (rusum_bottom (r1 :: rest))) as [z0 z1] eqn:E.
    destruct (top_format_eq _ _ _ _ _ Ht E). repeat constructor; assumption.
  + rewrite renorm_pass. destruct (vsum_fmt _ Hr) as [Fv Fes].
    destruct (vsum (r1 :: rest)) as [v es]. destruct (top b0 v) as [z0 w1] eqn:E.
    destruct (top_format_eq _ _ _ _ _ Ht E). cbn [fst snd] in *.
    constructor; [assumption|]. apply IH; [exact two_sum_nonpos_format' | constructor; assumption].
Qed.

(** * The last pair of a list *)

Fixpoint last2_ok (z : list R) : Prop :=
  match z with
  | [] => True
  | a :: z' =>
      match z' with
      | [] => True
      | b :: z'' =>
          match z'' with
          | [] => unorm a b
          | _ :: _ => last2_ok z'
          end
      end
  end.

Lemma unorm_00 : unorm 0 0.
Proof. unfold Upward2RealSum.upper_normalized. rewrite Rplus_0_r, round_0; auto with typeclass_instances. Qed.

Lemma unorm_x0 : forall a, format a -> unorm a 0.
Proof.
intros a Fa. unfold Upward2RealSum.upper_normalized. rewrite Rplus_0_r.
symmetry. now apply (Upward2RealSum.RU_id emin prec).
Qed.

Lemma last2_ok_zeros : forall n a, format a -> last2_ok (a :: repeat 0 n).
Proof.
induction n as [|n IH]; intros a Fa; [exact I|].
destruct n as [|n]; [apply unorm_x0, Fa|].
change (last2_ok (0 :: repeat 0 (S n))). apply IH, generic_format_0.
Qed.

Lemma last2_ok_cons : forall a b c z, last2_ok (b :: c :: z) -> last2_ok (a :: b :: c :: z).
Proof. intros a b c z H. exact H. Qed.

Lemma renorm_last : forall k top b, (2 <= k)%nat -> top_format top -> top_normalized top ->
  Forall format b -> last2_ok (renorm top b k).
Proof.
induction k as [|k IH]; intros top b Hk Hf Ht Hb; [lia|].
destruct k as [|k]; [lia|].
destruct b as [|b0 [|r1 rest]].
- change (last2_ok (0 :: repeat 0 (S k))). apply last2_ok_zeros, generic_format_0.
- inversion Hb; subst. apply last2_ok_zeros. assumption.
- inversion Hb as [|? ? F0 Hr]; subst.
  destruct k as [|k].
  + rewrite renorm_two. specialize (Ht b0 (rusum_bottom (r1 :: rest)) F0 (rusum_bottom_fmt _ Hr)).
    destruct (top b0 (rusum_bottom (r1 :: rest))). exact Ht.
  + rewrite renorm_pass. destruct (vsum_fmt _ Hr) as [Fv Fes].
    destruct (vsum (r1 :: rest)) as [v es]. destruct (top b0 v) as [z0 w1] eqn:E.
    destruct (top_format_eq _ _ _ _ _ Hf E) as [_ Fw]. cbn [fst snd] in *.
    assert (IHk : last2_ok (renorm two_sum_nonpos (w1 :: es) (S (S k)))).
    { apply IH; [lia | exact two_sum_nonpos_format' | exact two_sum_nonpos_normalized' |
                 constructor; assumption]. }
    assert (L : length (renorm two_sum_nonpos (w1 :: es) (S (S k))) = S (S k))
      by (apply renorm_len; lia).
    revert IHk L. generalize (renorm two_sum_nonpos (w1 :: es) (S (S k))).
    intros [|l1 [|l2 L']] IHk L; simpl in L; try lia. exact IHk.
Qed.

(** * The sum *)

Lemma add_k_cons2 : forall m x0 x1 xs y0 ys,
  add_k m (x0 :: x1 :: xs) (y0 :: ys) =
  let '(s0, cs) := heads x0 y0 (length (x1 :: xs)) in
  match gather m cs (zipw two_sum_nonpos (x1 :: xs) ys) [] [] with
  | t1 :: trest =>
      let '(v, g) := two_sum s0 t1 in renorm two_sum (v :: g :: trest) (S (length (x1 :: xs)))
  | [] => []
  end.
Proof. reflexivity. Qed.

(* The facts of the sum's network, for all real operands of the same length k >= 2. *)
Lemma add_k_net : forall m x0 x1 xs y0 y1 ys,
  length xs = length ys ->
  exists v g trest,
  add_k m (x0 :: x1 :: xs) (y0 :: y1 :: ys) =
    renorm two_sum (v :: g :: trest) (S (length (x1 :: xs))) /\
  lsum (x0 :: x1 :: xs) + lsum (y0 :: y1 :: ys) <= lsum (v :: g :: trest) /\
  Forall format (v :: g :: trest).
Proof.
intros m x0 x1 xs y0 y1 ys Hl.
rewrite add_k_cons2.
generalize (heads_ge x0 y0 (length (x1 :: xs))) (heads_len x0 y0 (length (x1 :: xs)) ltac:(simpl; lia))
  (heads_fmt x0 y0 (length (x1 :: xs))).
destruct (heads x0 y0 (length (x1 :: xs))) as [s0 cs]. cbn [fst snd]. intros Hh Hlen Fcs.
assert (Lps : length (zipw two_sum_nonpos (x1 :: xs) (y1 :: ys)) = length (x1 :: xs))
  by (apply zipw_len; simpl; lia).
assert (Hz := zipw_ge _ two_sum_nonpos_upper' (x1 :: xs) (y1 :: ys) ltac:(simpl; lia)).
assert (Fps := zipw_fmt _ two_sum_nonpos_format' (x1 :: xs) (y1 :: ys)).
set (ps := zipw two_sum_nonpos (x1 :: xs) (y1 :: ys)) in *. clearbody ps.
generalize (gather_ge cs ps m [] [] ltac:(lia))
  (gather_fmt cs ps m [] [] Fcs Fps (Forall_nil _) (Forall_nil _)).
destruct (gather_cons cs ps m [] []) as [t1 [trest Eg]]. rewrite Eg.
intros Hg Fg. inversion Fg as [|? ? Ft1 Ftr]; subst.
destruct (two_sum s0 t1) as [v g] eqn:E.
generalize (top_upper_eq _ _ _ _ _ two_sum_upper' E). intros Hvg.
destruct (top_format_eq _ _ _ _ _ two_sum_format' E) as [Fv Fgg].
exists v, g, trest. split; [reflexivity|]. split.
- cbn [lsum] in Hg, Hz |- *. lra.
- repeat constructor; assumption.
Qed.

Theorem add_k_upper : forall m x y, length x = length y ->
  lsum x + lsum y <= lsum (add_k m x y).
Proof.
intros m [|x0 [|x1 xs]] [|y0 [|y1 ys]] Hl; simpl in Hl; try lia.
- simpl. lra.
- cbn [UpkDefs.add_k lsum]. generalize (add_up_ge x0 y0). lra.
- destruct (add_k_net m x0 x1 xs y0 y1 ys ltac:(lia)) as [v [g [trest [E [H _]]]]].
  rewrite E. generalize (renorm_ge (S (length (x1 :: xs))) two_sum (v :: g :: trest)
    two_sum_upper' ltac:(lia)). lra.
Qed.

Theorem add_k_length : forall m x y, length x = length y -> length (add_k m x y) = length x.
Proof.
intros m [|x0 [|x1 xs]] [|y0 [|y1 ys]] Hl; simpl in Hl; try lia; try reflexivity.
destruct (add_k_net m x0 x1 xs y0 y1 ys ltac:(lia)) as [v [g [trest [E _]]]].
rewrite E. apply renorm_len. simpl; lia.
Qed.

Theorem add_k_format : forall m x y, length x = length y -> Forall format (add_k m x y).
Proof.
intros m [|x0 [|x1 xs]] [|y0 [|y1 ys]] Hl; simpl in Hl; try lia.
- constructor.
- cbn [UpkDefs.add_k]. constructor; [apply add_up_fmt | constructor].
- destruct (add_k_net m x0 x1 xs y0 y1 ys ltac:(lia)) as [v [g [trest [E [_ F]]]]].
  rewrite E. apply renorm_fmt; [exact two_sum_format' | exact F].
Qed.

Theorem add_k_last : forall m x y, length x = length y -> (2 <= length x)%nat ->
  last2_ok (add_k m x y).
Proof.
intros m [|x0 [|x1 xs]] [|y0 [|y1 ys]] Hl Hk; simpl in Hl, Hk; try lia.
destruct (add_k_net m x0 x1 xs y0 y1 ys ltac:(lia)) as [v [g [trest [E [_ F]]]]].
rewrite E. apply renorm_last; [simpl; lia | exact two_sum_format' | exact two_sum_normalized' | exact F].
Qed.

(** * The limbs after the head are not positive *)

Definition nonpos (x : R) : Prop := x <= 0.

(* The second output of a top step on numbers of F is not positive (it is the low limb of an
   upper-normalized pair). *)
Lemma snd_nonpos : forall top a b, top_format top -> top_normalized top ->
  format a -> format b -> snd (top a b) <= 0.
Proof.
intros top a b Hf Hn Fa Fb.
destruct (Hf a b) as [F1 _].
exact (proj1 (proj1 (Upward2RealSum.upper_normalized_iff emin prec _ _ F1) (Hn a b Fa Fb))).
Qed.

Lemma tsn_fst_nonpos : forall a b, a <= 0 -> b <= 0 -> fst (two_sum_nonpos a b) <= 0.
Proof.
intros a b Ha Hb. rewrite (Upward2RealSum.two_sum_nonpos_fst emin prec).
apply (Upward2RealSum.RU_nonpos emin prec). lra.
Qed.

Lemma rusum_bottom_nonpos : forall l, Forall nonpos l -> rusum_bottom l <= 0.
Proof.
induction l as [|a l IH]; intros H; [simpl; lra|].
inversion H as [|? ? Ha Hl]; subst.
destruct l as [|b l]; [exact Ha|].
rewrite rusum_bottom_cons2. apply (Upward2RealSum.RU_nonpos emin prec).
generalize (IH Hl). unfold nonpos in Ha. lra.
Qed.

Lemma Forall_repeat0_nonpos : forall n, Forall nonpos (repeat 0 n).
Proof. induction n; simpl; constructor; auto. unfold nonpos. lra. Qed.

Lemma vsum_err_nonpos : forall l, Forall format l -> Forall nonpos (snd (vsum l)).
Proof.
induction l as [|t l IH]; intros H; [constructor|].
destruct l as [|t' l]; [constructor|].
inversion H as [|? ? Ft H']; subst.
rewrite vsum_cons2. generalize (IH H') (vsum_fmt _ H'). destruct (vsum (t' :: l)) as [v es].
cbn [fst snd]. intros Hes [Fv _].
generalize (snd_nonpos _ t v two_sum_nonpos_format' two_sum_nonpos_normalized' Ft Fv).
destruct (two_sum_nonpos t v) as [v' w]. cbn [snd]. intros Hw. constructor; assumption.
Qed.

Lemma vsum_fst_nonpos : forall l, Forall nonpos l -> fst (vsum l) <= 0.
Proof.
induction l as [|t l IH]; intros H; [simpl; lra|].
inversion H as [|? ? Ht H']; subst.
destruct l as [|t' l]; [exact Ht|].
rewrite vsum_cons2. generalize (IH H'). destruct (vsum (t' :: l)) as [v es]. cbn [fst].
intros Hv. generalize (tsn_fst_nonpos t v Ht Hv).
destruct (two_sum_nonpos t v) as [v' w]. easy.
Qed.

(* The passes after the first: terms of F, not positive, give limbs not positive. *)
Lemma renorm_nonpos : forall k l, Forall format l -> Forall nonpos l ->
  Forall nonpos (renorm two_sum_nonpos l k).
Proof.
induction k as [|k IH]; intros l Fl Nl; [constructor|].
destruct k as [|k]; [constructor; [now apply rusum_bottom_nonpos | constructor]|].
destruct l as [|b0 [|r1 rest]].
- apply Forall_repeat0_nonpos.
- inversion Nl; subst. constructor; [assumption | apply Forall_repeat0_nonpos].
- inversion Fl as [|? ? F0 Fr]; subst. inversion Nl as [|? ? N0 Nr]; subst.
  destruct k as [|k].
  + rewrite renorm_two.
    generalize (tsn_fst_nonpos b0 (rusum_bottom (r1 :: rest)) N0 (rusum_bottom_nonpos _ Nr))
      (snd_nonpos _ b0 (rusum_bottom (r1 :: rest)) two_sum_nonpos_format'
         two_sum_nonpos_normalized' F0 (rusum_bottom_fmt _ Fr)).
    destruct (two_sum_nonpos b0 (rusum_bottom (r1 :: rest))) as [z0 z1]. cbn [fst snd].
    intros H0 H1. constructor; [exact H0 | constructor; [exact H1 | constructor]].
  + rewrite renorm_pass.
    generalize (vsum_fmt _ Fr) (vsum_err_nonpos _ Fr) (vsum_fst_nonpos _ Nr).
    destruct (vsum (r1 :: rest)) as [v es]. cbn [fst snd]. intros [Fv Fes] Nes Nv.
    generalize (tsn_fst_nonpos b0 v N0 Nv)
      (snd_nonpos _ b0 v two_sum_nonpos_format' two_sum_nonpos_normalized' F0 Fv)
      (two_sum_nonpos_format' b0 v).
    destruct (two_sum_nonpos b0 v) as [z0 w1]. cbn [fst snd]. intros H0 H1 [_ Fw].
    constructor; [exact H0|]. apply IH; constructor; assumption.
Qed.

Lemma renorm_tail_nonpos : forall k top b, top_format top -> top_normalized top ->
  Forall format b -> Forall nonpos (tl (renorm top b k)).
Proof.
intros k top b Hf Hn Fb.
destruct k as [|[|k]]; [constructor | constructor|].
destruct b as [|b0 [|r1 rest]].
- exact (Forall_repeat0_nonpos (S k)).
- exact (Forall_repeat0_nonpos (S k)).
- inversion Fb as [|? ? F0 Fr]; subst.
  destruct k as [|k].
  + rewrite renorm_two.
    generalize (snd_nonpos _ b0 (rusum_bottom (r1 :: rest)) Hf Hn F0 (rusum_bottom_fmt _ Fr)).
    destruct (top b0 (rusum_bottom (r1 :: rest))) as [z0 z1]. cbn [snd tl].
    intros H1. constructor; [exact H1 | constructor].
  + rewrite renorm_pass.
    generalize (vsum_fmt _ Fr) (vsum_err_nonpos _ Fr).
    destruct (vsum (r1 :: rest)) as [v es]. cbn [fst snd]. intros [Fv Fes] Nes.
    generalize (snd_nonpos _ b0 v Hf Hn F0 Fv) (Hf b0 v).
    destruct (top b0 v) as [z0 w1]. cbn [fst snd tl]. intros H1 [_ Fw].
    apply renorm_nonpos; constructor; assumption.
Qed.

Theorem add_k_tail_nonpos : forall m x y, length x = length y ->
  Forall nonpos (tl (add_k m x y)).
Proof.
intros m [|x0 [|x1 xs]] [|y0 [|y1 ys]] Hl; simpl in Hl; try lia; try constructor.
destruct (add_k_net m x0 x1 xs y0 y1 ys ltac:(lia)) as [v [g [trest [E [_ F]]]]].
rewrite E. apply renorm_tail_nonpos; [exact two_sum_format' | exact two_sum_normalized' | exact F].
Qed.

(** * The guarded sum *)

Lemma test_cons2 : forall a b z,
  test (a :: b :: z) = andb (if Req_EM_T a (RU (a + b)) then true else false) (test (b :: z)).
Proof. reflexivity. Qed.

Lemma pairs_ok_cons2 : forall a b z, pairs_ok (a :: b :: z) = (unorm a b /\ pairs_ok (b :: z)).
Proof. reflexivity. Qed.

Lemma test_ok : forall z, test z = true <-> pairs_ok z.
Proof.
induction z as [|a z IH]; [simpl; tauto|].
destruct z as [|b z]; [simpl; tauto|].
rewrite test_cons2, pairs_ok_cons2.
destruct (Req_EM_T a (RU (a + b))) as [E|E]; cbn [andb].
- rewrite IH. unfold Upward2RealSum.upper_normalized. tauto.
- unfold Upward2RealSum.upper_normalized. split; [discriminate | tauto].
Qed.

Lemma pairs_ok_zeros : forall n a, format a -> pairs_ok (a :: repeat 0 n).
Proof.
induction n as [|n IH]; intros a Fa; [exact I|].
change (unorm a 0 /\ pairs_ok (0 :: repeat 0 n)).
split; [apply unorm_x0, Fa | apply IH, generic_format_0].
Qed.

Lemma fallback_two_correct : forall z, Forall format z ->
  canonical_k (fallback_two z) /\ lsum z <= lsum (fallback_two z) /\
  length (fallback_two z) = length z.
Proof.
intros [|z0 [|r1 rest]] Hz.
- split; [split; constructor | simpl; split; [lra | reflexivity]].
- split; [split; [exact Hz | exact I] | simpl; split; [lra | reflexivity]].
- inversion Hz as [|? ? F0 Hr]; subst.
  cbn [UpkDefs.fallback_two].
  generalize (rusum_bottom_fmt _ Hr) (rusum_bottom_ge (r1 :: rest)).
  destruct (two_sum z0 (rusum_bottom (r1 :: rest))) as [h l] eqn:E.
  intros Fw Hw.
  destruct (top_format_eq _ _ _ _ _ two_sum_format' E) as [Fh Fl].
  generalize (Upward2RealSum.two_sum_normalized emin prec z0 _ Fw). rewrite E. cbn [fst snd].
  intros N. generalize (top_upper_eq _ _ _ _ _ two_sum_upper' E). intros U.
  split; [split|split].
  + constructor; [exact Fh | constructor; [exact Fl | apply Forall_repeat0]].
  + change (unorm h l /\ pairs_ok (l :: repeat 0 (Nat.pred (length (r1 :: rest))))).
    split; [exact N | apply pairs_ok_zeros, Fl].
  + cbn [lsum]. rewrite lsum_repeat0. cbn [lsum] in Hw. lra.
  + cbn [length]. rewrite repeat_length. reflexivity.
Qed.

Lemma safe_n_correct : forall n z, Forall format z ->
  canonical_k (safe_n n z) /\ lsum z <= lsum (safe_n n z) /\ length (safe_n n z) = length z.
Proof.
induction n as [|n IH]; intros z Fz; cbn [UpkDefs.safe_n]; destruct (test z) eqn:T1.
- split; [split; [exact Fz | now apply test_ok] | split; [lra | reflexivity]].
- apply fallback_two_correct, Fz.
- split; [split; [exact Fz | now apply test_ok] | split; [lra | reflexivity]].
- assert (F2 : Forall format (renorm two_sum z (length z)))
    by (apply renorm_fmt; [exact two_sum_format' | exact Fz]).
  assert (G2 : lsum z <= lsum (renorm two_sum z (length z))).
  { destruct z as [|a z]; [simpl; lra|].
    apply renorm_ge; [exact two_sum_upper' | simpl; lia]. }
  assert (L2 : length (renorm two_sum z (length z)) = length z).
  { destruct z as [|a z]; [reflexivity|]. apply renorm_len. simpl; lia. }
  destruct (IH _ F2) as [C [G L]].
  split; [exact C | split; [lra | congruence]].
Qed.

Theorem safe_correct : forall z, Forall format z ->
  canonical_k (safe z) /\ lsum z <= lsum (safe z) /\ length (safe z) = length z.
Proof.
intros z Fz. unfold UpkDefs.safe. now apply safe_n_correct.
Qed.

Theorem gadd_correct : forall m x y, length x = length y ->
  canonical_k (gadd m x y) /\ lsum x + lsum y <= lsum (gadd m x y) /\
  length (gadd m x y) = length x.
Proof.
intros m x y Hl. unfold UpkDefs.gadd.
destruct (safe_correct (add_k m x y) (add_k_format m x y Hl)) as [C [G L]].
split; [exact C | split].
- generalize (add_k_upper m x y Hl). lra.
- rewrite L. now apply add_k_length.
Qed.

End Sum.
