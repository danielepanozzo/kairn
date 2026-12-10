(* Round-up expansions of k limbs, for every k, in the real model: the passes of the guard, and
   the renormalization of aligned lists of terms (docs/developer/design/upward-k.md, "The
   invariant, its test and its fallback"). Model and definitions: UpwardKReal.v. The first part
   is ported from the probe's rocq/UpkPasses.v (experiments/upward-k/, step W1) to the library's
   definitions; the second part is new: it is what UpwardKRealPassesNet.v uses to prove the
   hypothesis P_hyp on the network's results.

   The passes. A pass is pass z = renorm two_sum z (length z), what safe_n repeats. The invariant
   inv (a :: t :: ts): the limbs are numbers of F, the tail t :: ts is canonical with t <= 0, and
   the head a is a multiple of ulp(t). Proved, for every length:
   - carry_chain: renorm two_sum_nonpos (w :: t :: ts), for w <= 0 in F and a multiple of
     ulp(t), (t :: ts) canonical and t <= 0, is canonical, exact (its value is w + t + sum ts),
     its head is RU(w + t), and for w = 0 it is t :: ts ++ [0];
   - pass_step: one pass on a list with the invariant is exact (the error d = a + t - RU(a + t)
     of the head sum is a number of F, |d| <= |t|) and either gives a canonical list or shifts:
     a + t is a number of F and the result is (a + t) :: ts ++ [0], with the invariant and one
     more trailing zero;
   - passes_suffice: with the invariant, at least three limbs and at most n limbs of the tail
     before its trailing zeros, safe_n n never reaches its two-limb fallback: its result is
     canonical, it is the i-th pass for some i <= n, and its value is the input's, exactly;
   - safe_from_P, gadd_from_P: so the guarded sum takes at most k - 2 passes, never its two-limb
     fallback, and keeps the network's value, as soon as the network's result satisfies P_hyp:
     canonical, or the invariant with a trailing zero. UpwardKRealPassesNet.v proves P_hyp on
     the network's results.

   The renormalization of aligned lists (new). A list of terms l = [l_0, ..., l_n] is aligned
   when every term l_i (i < n) is a multiple of ulp(V_(i+1)), V_(i+1) the vector sum
   fst (vsum [l_(i+1), ..., l_n]) of the terms below it. For lists of numbers of F that are
   <= 0:
   - vsum_exact: the vector sum is exact, fst (vsum l) + lsum (snd (vsum l)) = lsum l;
   - vsum_cr: on an aligned list the vector sum is the sum rounded up, fst (vsum l) = RU(lsum l)
     (each step is in the window of one ulp below a multiple of that ulp, RU_window);
   - vsum_aligned: the errors of the vector sum of an aligned list are aligned again (each is a
     multiple of the ulp of the step's result, and the vector sum of the errors below it is
     smaller than that ulp);
   - renorm_aligned: so renorm two_sum_nonpos of an aligned list of K + 1 terms is canonical,
     and its head is RU of the list's value (every pass is a vector sum rounded correctly, and a
     head RU(v) followed by a limb at least the rest of v is upper-normalized);
   - renorm_zero_head: a leading zero stays: renorm two_sum_nonpos (0 :: es) K ends with 0;
   - top_P: the first pass of the sum's network, renorm two_sum (v :: c) K, satisfies P_hyp when
     c is aligned and v is a multiple of ulp(fst (vsum c)): if v + V (V the vector sum of c) is
     a number of F the top two_sum is exact, its error is zero and the result is the invariant
     with a trailing zero; otherwise RU(v + V) = RU(v + lsum c) (the windows below and above a
     multiple of ulp(V)) and the result is canonical.

   The quantum arguments use multiples of powers of two (mult e x: x is an integer times 2^e)
   and qe t, the exponent of ulp(t): a number of F of magnitude at least |t| is a multiple of
   ulp(t) (mult_qe), rounding up keeps a multiple of 2^e (RU_mult), and between X - ulp(t) and
   X, for X <= t <= 0 a multiple of ulp(t), there is no number of F (RU_window). Every theorem
   holds for every precision and every emin: nothing here assumes the limbs far from
   underflow. *)
From Stdlib Require Import Reals ZArith Lia Lra List Bool.
From Flocq Require Import Core Plus_error.
From Kairn Require Import Format.
From Kairn Require Upward2RealSum.
From Kairn Require Import UpwardKReal UpwardKRealSum UpwardKRealInvariant UpwardKRealGuard.
Import ListNotations.
Open Scope R_scope.

Section Passes.
Variable emin prec : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.

Notation fexp := (FLT_exp emin prec).
Notation format := (generic_format radix2 fexp).
Notation RU := (round radix2 fexp Zceil).
Notation pred := (pred radix2 fexp).
Notation unorm := (Upward2RealSum.upper_normalized emin prec).
Notation two_sum := (Upward2RealSum.two_sum emin prec).
Notation two_sum_nonpos := (Upward2RealSum.two_sum_nonpos emin prec).
Notation vsum := (UpwardKReal.vsum emin prec).
Notation renorm := (UpwardKReal.renorm emin prec).
Notation pairs_ok := (UpwardKReal.pairs_ok emin prec).
Notation canonical_k := (UpwardKReal.canonical_k emin prec).
Notation test := (UpwardKReal.test emin prec).
Notation safe_n := (UpwardKReal.safe_n emin prec).
Notation safe := (UpwardKReal.safe emin prec).
Notation gadd := (UpwardKReal.gadd emin prec).
Notation add_k := (UpwardKReal.add_k emin prec).
Notation rusum_bottom := (UpwardKReal.rusum_bottom emin prec).
Notation last2_ok := (UpwardKRealSum.last2_ok emin prec).

(** * Facts on rounding upward *)

Lemma Hprec : (0 < prec)%Z.
Proof. exact prec_gt_0_. Qed.

Lemma RUf : forall x, format (RU x).
Proof. apply (Upward2RealSum.RU_fmt emin prec). Qed.
Lemma RUge : forall x, x <= RU x.
Proof. apply (Upward2RealSum.RU_ge emin prec). Qed.
Lemma RUleast : forall x g, format g -> x <= g -> RU x <= g.
Proof. apply (Upward2RealSum.RU_least emin prec). Qed.
Lemma RUid : forall x, format x -> RU x = x.
Proof. apply (Upward2RealSum.RU_id emin prec). Qed.
Lemma RUle : forall x y, x <= y -> RU x <= RU y.
Proof. apply (Upward2RealSum.RU_le emin prec). Qed.
Lemma RUnp : forall x, x <= 0 -> RU x <= 0.
Proof. apply (Upward2RealSum.RU_nonpos emin prec). Qed.

Lemma predlt : forall h, pred h < h.
Proof. apply (Upward2RealSum.pred_lt emin prec). Qed.

(* A value is above the predecessor of its rounding upward. *)
Lemma pred_RU_lt : forall y, pred (RU y) < y.
Proof.
intros y. destruct (Rlt_or_le (pred (RU y)) y) as [H|H]; [exact H|]. exfalso.
assert (K : RU y <= pred (RU y)).
{ apply RUleast; [apply generic_format_pred; auto with typeclass_instances; apply RUf | exact H]. }
generalize (predlt (RU y)). lra.
Qed.

(** * Multiples of a power of two *)

Definition mult (e : Z) (x : R) : Prop := exists n : Z, x = IZR n * bpow radix2 e.

Lemma mult_0 : forall e, mult e 0.
Proof. intros e. exists 0%Z. ring. Qed.

Lemma mult_add : forall e x y, mult e x -> mult e y -> mult e (x + y).
Proof. intros e x y [a Ha] [b Hb]. exists (a + b)%Z. rewrite Ha, Hb, plus_IZR. ring. Qed.

Lemma mult_opp : forall e x, mult e x -> mult e (- x).
Proof. intros e x [a Ha]. exists (- a)%Z. rewrite Ha, opp_IZR. ring. Qed.

Lemma mult_sub : forall e x y, mult e x -> mult e y -> mult e (x - y).
Proof. intros e x y Hx Hy. unfold Rminus. apply mult_add; [exact Hx | now apply mult_opp]. Qed.

Lemma mult_le : forall e e' x, (e' <= e)%Z -> mult e x -> mult e' x.
Proof.
intros e e' x H [a Ha]. exists (a * Zpower radix2 (e - e'))%Z.
rewrite Ha, mult_IZR, IZR_Zpower by lia.
rewrite Rmult_assoc, <- bpow_plus. now replace (e - e' + e')%Z with e by ring.
Qed.

Lemma cexp_ge : forall x, (emin <= cexp radix2 fexp x)%Z.
Proof. intros x. unfold cexp, FLT_exp. lia. Qed.

Lemma mult_fmt : forall e x, format x -> (e <= cexp radix2 fexp x)%Z -> mult e x.
Proof. intros e x Fx H. destruct (ex_shift radix2 fexp x e Fx H) as [n Hn]. now exists n. Qed.

Lemma mult_emin : forall x, format x -> mult emin x.
Proof. intros x Fx. apply mult_fmt; [exact Fx | apply cexp_ge]. Qed.

(* A number of F of magnitude at least 2^(e + prec - 1) is a multiple of 2^e. *)
Lemma mult_big : forall e y, format y -> bpow radix2 (e + prec - 1) <= Rabs y -> mult e y.
Proof.
intros e y Fy H. apply mult_fmt; [exact Fy|].
assert (M : (e + prec <= Raux.mag radix2 y)%Z) by now apply mag_ge_bpow.
unfold cexp, FLT_exp. lia.
Qed.

(* A multiple of 2^e, e >= emin, of magnitude at most 2^(e + prec) is a number of F. *)
Lemma fmt_mult : forall e x, (emin <= e)%Z -> mult e x -> Rabs x <= bpow radix2 (e + prec) ->
  format x.
Proof. intros e x He [n Hn] H. subst x. now apply (format_multiple emin prec). Qed.

Lemma bpow_fmt : forall e, (emin <= e)%Z -> format (bpow radix2 e).
Proof. intros e He. assert (Hp := Hprec). apply generic_format_bpow. unfold FLT_exp. lia. Qed.

(* Rounding up keeps a multiple of 2^e, e >= emin. *)
Lemma RU_mult : forall e X, (emin <= e)%Z -> mult e X -> mult e (RU X).
Proof.
intros e X He HX. assert (Hp := Hprec).
destruct (Rle_or_lt (Rabs X) (bpow radix2 (e + prec))) as [H|H].
- rewrite RUid; [exact HX | now apply (fmt_mult e)].
- apply mult_big; [apply RUf|].
  assert (B1 : bpow radix2 (e + prec - 1) <= bpow radix2 (e + prec)) by (apply bpow_le; lia).
  assert (B0 : 0 < bpow radix2 (e + prec - 1)) by apply bpow_gt_0.
  destruct (Rle_or_lt 0 X) as [HX0|HX0].
  + rewrite Rabs_pos_eq in H by exact HX0. generalize (RUge X). intros G.
    rewrite Rabs_pos_eq by lra. lra.
  + rewrite Rabs_left in H by exact HX0.
    assert (K : RU X <= - bpow radix2 (e + prec)).
    { apply RUleast; [apply generic_format_opp, bpow_fmt; lia | lra]. }
    rewrite Rabs_left1 by lra. lra.
Qed.

(* Two multiples of 2^e are never closer than 2^e. *)
Lemma mult_gap : forall e X r, mult e X -> mult e r -> X - bpow radix2 e < r -> r < X -> False.
Proof.
intros e X r [a Ha] [c Hc] H1 H2. subst X r.
assert (Hb : 0 < bpow radix2 e) by apply bpow_gt_0.
assert (K1 : (c < a)%Z).
{ apply lt_IZR. apply Rmult_lt_reg_r with (bpow radix2 e); assumption. }
assert (K2 : (a - 1 < c)%Z).
{ apply lt_IZR. apply Rmult_lt_reg_r with (bpow radix2 e); [assumption|].
  rewrite minus_IZR.
  replace ((IZR a - IZR 1) * bpow radix2 e) with (IZR a * bpow radix2 e - bpow radix2 e)
    by (simpl; ring).
  exact H1. }
lia.
Qed.

(** * The quantum of a number: the exponent of its ulp *)

Definition qe (t : R) : Z := if Req_EM_T t 0 then emin else cexp radix2 fexp t.

Lemma qe_ge : forall t, (emin <= qe t)%Z.
Proof. intros t. unfold qe. destruct (Req_EM_T t 0); [lia | apply cexp_ge]. Qed.

Lemma ulp_qe : forall t, ulp radix2 fexp t = bpow radix2 (qe t).
Proof.
intros t. unfold qe. destruct (Req_EM_T t 0) as [->|H].
- apply (ulp_FLT_0 radix2 emin prec).
- now apply ulp_neq_0.
Qed.

(* A number of F of magnitude at least |t| is a multiple of ulp(t). *)
Lemma mult_qe : forall t y, format y -> Rabs t <= Rabs y -> mult (qe t) y.
Proof.
intros t y Fy H. unfold qe. destruct (Req_EM_T t 0) as [_|Ht].
- now apply mult_emin.
- apply mult_fmt; [exact Fy|].
  generalize (mag_le_abs radix2 t y Ht H). unfold cexp, FLT_exp. lia.
Qed.

Lemma mult_self : forall t, format t -> mult (qe t) t.
Proof. intros t Ft. apply mult_qe; [exact Ft | apply Rle_refl]. Qed.

Lemma qe_lt : forall t e, (emin <= e)%Z -> Rabs t < bpow radix2 e -> (qe t <= e)%Z.
Proof.
intros t e He H. unfold qe. destruct (Req_EM_T t 0) as [_|Ht]; [exact He|].
generalize (mag_le_bpow radix2 t e Ht H). assert (Hp := Hprec). unfold cexp, FLT_exp. lia.
Qed.

(* The sharp form: below 2^(e + prec) the quantum is at most 2^e. *)
Lemma qe_lt_p : forall t e, (emin <= e)%Z -> Rabs t < bpow radix2 (e + prec) -> (qe t <= e)%Z.
Proof.
intros t e He H. unfold qe. destruct (Req_EM_T t 0) as [_|Ht]; [exact He|].
generalize (mag_le_bpow radix2 t (e + prec) Ht H). unfold cexp, FLT_exp. lia.
Qed.

Lemma qe_le : forall a b, Rabs a <= Rabs b -> (qe a <= qe b)%Z.
Proof.
intros a b H. unfold qe. destruct (Req_EM_T a 0) as [_|Ha].
- destruct (Req_EM_T b 0); [lia | apply cexp_ge].
- destruct (Req_EM_T b 0) as [Hb|Hb].
  + exfalso. subst b. rewrite Rabs_R0 in H. generalize (Rabs_pos_lt a Ha). lra.
  + generalize (mag_le_abs radix2 a b Ha H). unfold cexp, FLT_exp. lia.
Qed.

Lemma abs_le_qe : forall t, Rabs t <= bpow radix2 (qe t + prec).
Proof.
intros t. unfold qe. destruct (Req_EM_T t 0) as [->|Ht].
- rewrite Rabs_R0. apply Rlt_le, bpow_gt_0.
- apply Rlt_le, Rlt_le_trans with (1 := bpow_mag_gt radix2 t). apply bpow_le.
  unfold cexp, FLT_exp. lia.
Qed.

Lemma pred_np : forall t, t <= 0 -> pred t = t - bpow radix2 (qe t).
Proof.
intros t Ht.
assert (E : pred t = - succ radix2 fexp (- t)) by reflexivity.
rewrite E, (succ_eq_pos radix2 fexp (- t)) by lra. rewrite ulp_opp, ulp_qe. ring.
Qed.

(* Rounding up adds less than the ulp of the result. *)
Lemma RU_gap : forall x, RU x - bpow radix2 (qe (RU x)) < x.
Proof.
intros x. destruct (Rle_or_lt (RU x) 0) as [H|H].
- generalize (pred_RU_lt x). rewrite pred_np by exact H. lra.
- assert (Hx : 0 < x).
  { destruct (Rlt_or_le 0 x) as [K|K]; [exact K|]. generalize (RUnp x K). lra. }
  generalize (error_lt_ulp radix2 fexp Zceil x (Rgt_not_eq x 0 Hx)).
  generalize (ulp_le radix2 fexp x (RU x)). rewrite (ulp_qe (RU x)).
  generalize (RUge x). intros G U E.
  rewrite Rabs_pos_eq in E by lra.
  assert (K : ulp radix2 fexp x <= bpow radix2 (qe (RU x))).
  { apply U. rewrite 2!Rabs_pos_eq by lra. exact G. }
  lra.
Qed.

Lemma abs_lt_qe : forall t, Rabs t < bpow radix2 (qe t + prec).
Proof.
intros t. unfold qe. destruct (Req_EM_T t 0) as [->|Ht].
- rewrite Rabs_R0. apply bpow_gt_0.
- apply Rlt_le_trans with (1 := bpow_mag_gt radix2 t). apply bpow_le.
  unfold cexp, FLT_exp. lia.
Qed.

(* Above emin the quantum gives a lower bound of the magnitude. *)
Lemma qe_normal : forall t, (emin < qe t)%Z -> bpow radix2 (qe t + prec - 1) <= Rabs t.
Proof.
intros t H. unfold qe in *. destruct (Req_EM_T t 0) as [_|Ht]; [lia|].
apply Rle_trans with (2 := bpow_mag_le radix2 t Ht). apply bpow_le.
unfold cexp, FLT_exp in *. lia.
Qed.

Lemma qe_of_big : forall t e, (emin <= e)%Z -> bpow radix2 (e + prec - 1) <= Rabs t ->
  (e <= qe t)%Z.
Proof.
intros t e He H. unfold qe. destruct (Req_EM_T t 0) as [Ht|Ht].
- exfalso. rewrite Ht, Rabs_R0 in H. generalize (bpow_gt_0 radix2 (e + prec - 1)). lra.
- assert (M : (e + prec <= mag radix2 t)%Z).
  { apply mag_ge_bpow. exact H. }
  unfold cexp, FLT_exp. lia.
Qed.

Lemma bpow_2 : forall e, bpow radix2 (e + 1) = 2 * bpow radix2 e.
Proof. intros e. rewrite bpow_plus. change (bpow radix2 1) with 2. ring. Qed.

(* The window: between X - ulp(t) (excluded) and X, for X a multiple of ulp(t) with X <= t <= 0,
   there is no number of F, so everything there rounds up to RU(X). *)
Lemma RU_window : forall t X x, format t -> t <= 0 -> mult (qe t) X -> X <= t ->
  X - bpow radix2 (qe t) < x -> x <= X -> RU x = RU X.
Proof.
intros t X x Ft Ht HX HXt H1 H2.
apply Rle_antisym; [now apply RUle|].
destruct (Rle_or_lt X (RU x)) as [H3|H3].
- apply RUleast; [apply RUf | exact H3].
- exfalso. apply (mult_gap (qe t) X (RU x) HX).
  + apply mult_qe; [apply RUf|]. rewrite 2!Rabs_left1 by lra. lra.
  + generalize (RUge x). lra.
  + exact H3.
Qed.

(* The window of a large multiple: for X a multiple of 2^e with |X| > 2^(e + prec), everything
   in (X - 2^e, X] rounds up to RU(X), as the numbers of F there are multiples of 2^e. *)
Lemma RU_window_big : forall e X x, (emin <= e)%Z -> mult e X ->
  bpow radix2 (e + prec) < Rabs X -> X - bpow radix2 e < x -> x <= X -> RU x = RU X.
Proof.
intros e X x He HX HB H1 H2. assert (Hp := Hprec).
apply Rle_antisym; [now apply RUle|].
destruct (Rle_or_lt X (RU x)) as [H3|H3].
- apply RUleast; [apply RUf | exact H3].
- exfalso.
  assert (B1 : bpow radix2 e <= bpow radix2 (e + prec - 1)) by (apply bpow_le; lia).
  assert (B2 : bpow radix2 (e + prec) = 2 * bpow radix2 (e + prec - 1))
    by (rewrite <- bpow_2; f_equal; ring).
  assert (B0 : 0 < bpow radix2 (e + prec - 1)) by apply bpow_gt_0.
  assert (G : x <= RU x) by apply RUge.
  assert (Mx : mult e (RU x)).
  { apply mult_big; [apply RUf|].
    destruct (Rle_or_lt 0 X) as [HX0|HX0].
    - rewrite Rabs_pos_eq in HB by exact HX0. rewrite Rabs_pos_eq by lra. lra.
    - rewrite Rabs_left in HB by exact HX0. rewrite Rabs_left by lra. lra. }
  apply (mult_gap e X (RU x) HX Mx); lra.
Qed.

(** * Pairs and canonical lists *)

Lemma unorm_np : forall a b, format a -> unorm a b -> b <= 0.
Proof. intros a b Fa H. exact (proj1 (proj1 (unorm_iff emin prec a b Fa) H)). Qed.

Lemma qe_pair : forall t1 t2, format t1 -> t1 <= 0 -> unorm t1 t2 -> (qe t2 <= qe t1)%Z.
Proof.
intros t1 t2 F1 H1 N. apply (unorm_iff emin prec t1 t2 F1) in N. destruct N as [N1 N2].
rewrite pred_np in N2 by exact H1.
apply qe_lt; [apply qe_ge|]. rewrite Rabs_left1 by exact N1. lra.
Qed.

Lemma canon_cons2 : forall a b z, canonical_k (a :: b :: z) ->
  format a /\ format b /\ unorm a b /\ canonical_k (b :: z).
Proof.
intros a b z [F P]. rewrite (pairs_ok_cons2 emin prec) in P. destruct P as [N P].
exact (conj (Forall_inv F) (conj (Forall_inv (Forall_inv_tail F))
  (conj N (conj (Forall_inv_tail F) P)))).
Qed.

(* The tail below a nonpositive head t sums to a value in (-ulp(t), 0]. *)
Lemma tail_window : forall t ts, canonical_k (t :: ts) -> t <= 0 ->
  - bpow radix2 (qe t) < lsum ts /\ lsum ts <= 0.
Proof.
intros t ts C Ht. destruct (head_round emin prec t ts C) as [_ [_ [H1 H2]]].
rewrite pred_np in H1 by exact Ht. cbn [lsum] in H1. split; lra.
Qed.

Lemma zeros_canon : forall a j, format a -> canonical_k (a :: repeat 0 j).
Proof.
intros a j Fa. split.
- constructor; [exact Fa | apply (Forall_repeat0 emin prec)].
- now apply (pairs_ok_zeros emin prec).
Qed.

(** * The vector sum of a canonical list changes nothing *)

Lemma vsum_canon : forall ts t, canonical_k (t :: ts) -> t <= 0 -> vsum (t :: ts) = (t, ts).
Proof.
induction ts as [|t1 ts IH]; intros t C Ht; [reflexivity|].
destruct (canon_cons2 _ _ _ C) as [Ft [F1 [N C1]]].
assert (H1 : t1 <= 0) by exact (unorm_np _ _ Ft N).
rewrite (vsum_cons2 emin prec), (IH t1 C1 H1). cbv beta iota.
destruct (two_sum_nonpos t t1) as [s e] eqn:E.
destruct (Upward2RealSum.two_sum_nonpos_spec emin prec t t1 s e Ft F1 Ht H1 E) as [Hs He].
assert (Es : s = t) by (rewrite Hs; symmetry; exact N).
assert (Ee : e = t1).
{ rewrite He, Es. replace (t + t1 - t) with t1 by ring. now apply RUid. }
rewrite Es, Ee. reflexivity.
Qed.

(** * The carry chain *)

Theorem carry_chain : forall ts t w, canonical_k (t :: ts) -> t <= 0 -> format w -> w <= 0 ->
  mult (qe t) w ->
  exists y R, renorm two_sum_nonpos (w :: t :: ts) (S (S (length ts))) = y :: R /\
    y = RU (w + t) /\ canonical_k (y :: R) /\ y + lsum R = w + t + lsum ts /\ y <= 0 /\
    (w = 0 -> y :: R = t :: ts ++ [0]).
Proof.
induction ts as [|t1 ts IH]; intros t w C Ht Fw Hw Mw.
- assert (Ft : format t) by exact (Forall_inv (proj1 C)).
  cbn [length]. rewrite (renorm_two emin prec). change (rusum_bottom [t]) with t.
  destruct (two_sum_nonpos w t) as [s e] eqn:E. cbv beta iota.
  destruct (Upward2RealSum.two_sum_nonpos_spec emin prec w t s e Fw Ft Hw Ht E) as [Hs He].
  assert (Fs : format s) by (rewrite Hs; apply RUf).
  assert (Fe : format e) by (rewrite He; apply RUf).
  assert (Ex : s + e = w + t).
  { generalize (Upward2RealSum.two_sum_nonpos_exact emin prec w t Fw Ft Hw Ht). rewrite E.
    intros H; exact H. }
  assert (N : unorm s e).
  { generalize (Upward2RealSum.two_sum_nonpos_normalized emin prec w t Fw Ft). rewrite E.
    intros H; exact H. }
  exists s, [e]. split; [reflexivity|]. split; [exact Hs|]. split.
  { split.
    - constructor; [exact Fs | constructor; [exact Fe | constructor]].
    - rewrite (pairs_ok_cons2 emin prec). split; [exact N | exact I]. }
  split; [cbn [lsum]; lra|]. split; [rewrite Hs; apply RUnp; lra|].
  intros W0. subst w.
  assert (Es : s = t) by (rewrite Hs, Rplus_0_l; now apply RUid).
  assert (Ee : e = 0).
  { rewrite He, Es. replace (0 + t - t) with 0 by ring. apply RUid, generic_format_0. }
  rewrite Es, Ee. reflexivity.
- destruct (canon_cons2 _ _ _ C) as [Ft [F1 [N1 C1]]].
  assert (H1 : t1 <= 0) by exact (unorm_np _ _ Ft N1).
  cbn [length]. rewrite (renorm_pass emin prec), (vsum_canon (t1 :: ts) t C Ht).
  cbv beta iota.
  destruct (two_sum_nonpos w t) as [s g] eqn:E. cbv beta iota.
  destruct (Upward2RealSum.two_sum_nonpos_spec emin prec w t s g Fw Ft Hw Ht E) as [Hs Hg].
  assert (Fs : format s) by (rewrite Hs; apply RUf).
  assert (Fg : format g) by (rewrite Hg; apply RUf).
  assert (Ex : s + g = w + t).
  { generalize (Upward2RealSum.two_sum_nonpos_exact emin prec w t Fw Ft Hw Ht). rewrite E.
    intros H; exact H. }
  assert (Hg0 : g <= 0).
  { generalize (Upward2RealSum.two_sum_nonpos_normalized emin prec w t Fw Ft). rewrite E.
    intros H. exact (unorm_np _ _ Fs H). }
  assert (Mt : mult (qe t) t) by (apply mult_qe; [exact Ft | apply Rle_refl]).
  assert (Ms : mult (qe t) s) by (rewrite Hs; apply RU_mult; [apply qe_ge | now apply mult_add]).
  assert (Mg : mult (qe t1) g).
  { apply (mult_le (qe t)); [now apply qe_pair|].
    replace g with (w + t - s) by lra. apply mult_sub; [now apply mult_add | exact Ms]. }
  destruct (IH t1 g C1 H1 Fg Hg0 Mg) as [y [R [ER [Hy [CR [SR [Ny Zw]]]]]]].
  rewrite ER. exists s, (y :: R).
  split; [reflexivity|]. split; [exact Hs|]. split.
  { destruct CR as [FR PR]. split; [constructor; [exact Fs | exact FR]|].
    rewrite (pairs_ok_cons2 emin prec). split; [|exact PR].
    destruct (head_round emin prec y R (conj FR PR)) as [Ey _].
    apply (unorm_shrink emin prec s y (lsum (y :: R)) Fs); [|exact Ey].
    unfold Upward2RealSum.upper_normalized.
    destruct (tail_window t (t1 :: ts) C Ht) as [W1 W2]. cbn [lsum] in W1, W2.
    rewrite Hs at 1. symmetry. apply (RU_window t); try assumption.
    - now apply mult_add.
    - lra.
    - cbn [lsum]. lra.
    - cbn [lsum]. lra. }
  split; [cbn [lsum]; cbn [lsum] in SR; lra|].
  split; [rewrite Hs; apply RUnp; lra|].
  intros W0. subst w.
  assert (Es : s = t) by (rewrite Hs, Rplus_0_l; now apply RUid).
  assert (Eg : g = 0) by lra.
  rewrite Es, (Zw Eg). reflexivity.
Qed.

(** * One pass *)

Definition pass (z : list R) : list R := renorm two_sum z (length z).

Definition inv (z : list R) : Prop :=
  match z with
  | a :: t :: ts => format a /\ canonical_k (t :: ts) /\ t <= 0 /\ mult (qe t) a
  | _ => False
  end.

(* The error of the head sum is a number of F: it is a multiple of ulp(t) and |d| <= |t|, as
   RU(a + t) is between a + t and a. *)
Lemma RU_head_err : forall a t z0, format a -> format t -> t <= 0 -> mult (qe t) a ->
  z0 = RU (a + t) -> RU (a + t - z0) = a + t - z0.
Proof.
intros a t z0 Fa Ft Ht Ma Hz. apply RUid.
assert (Mt : mult (qe t) t) by (apply mult_qe; [exact Ft | apply Rle_refl]).
assert (Mz : mult (qe t) z0) by (rewrite Hz; apply RU_mult; [apply qe_ge | now apply mult_add]).
assert (G1 : a + t <= z0) by (rewrite Hz; apply RUge).
assert (G2 : z0 <= a) by (rewrite Hz; apply RUleast; [exact Fa | lra]).
apply (fmt_mult (qe t)); [apply qe_ge | apply mult_sub; [now apply mult_add | exact Mz]|].
apply Rle_trans with (Rabs t); [|apply abs_le_qe].
rewrite 2!Rabs_left1 by lra. lra.
Qed.

Theorem pass_step : forall a t ts, inv (a :: t :: ts) ->
  (canonical_k (pass (a :: t :: ts)) /\ hd 0 (pass (a :: t :: ts)) = RU (a + t) /\
   lsum (pass (a :: t :: ts)) = lsum (a :: t :: ts))
  \/ (a + t = RU (a + t) /\ pass (a :: t :: ts) = (a + t) :: ts ++ [0] /\
      inv ((a + t) :: ts ++ [0])).
Proof.
intros a t ts [Fa [C [Ht Ma]]]. assert (Hp := Hprec).
assert (Ft : format t) by exact (Forall_inv (proj1 C)).
unfold pass.
destruct ts as [|t1 ts].
- (* two limbs: one two_sum, upper-normalized *)
  left. cbn [length]. rewrite (renorm_two emin prec). change (rusum_bottom [t]) with t.
  destruct (two_sum a t) as [z0 w1] eqn:E. cbv beta iota.
  destruct (Upward2RealSum.two_sum_spec emin prec a t z0 w1 Fa Ft E) as [Hz Hw].
  assert (N : unorm z0 w1).
  { generalize (Upward2RealSum.two_sum_normalized emin prec a t Ft). rewrite E.
    intros H; exact H. }
  split; [|split].
  + split.
    * constructor; [rewrite Hz; apply RUf | constructor; [rewrite Hw; apply RUf | constructor]].
    * rewrite (pairs_ok_cons2 emin prec). split; [exact N | exact I].
  + exact Hz.
  + cbn [lsum]. rewrite Hw, (RU_head_err a t z0) by assumption. ring.
- assert (C1 : canonical_k (t1 :: ts)) by exact (canonical_tail emin prec t (t1 :: ts) C).
  destruct (canon_cons2 _ _ _ C) as [_ [F1 [N1 _]]].
  assert (H1 : t1 <= 0) by exact (unorm_np _ _ Ft N1).
  cbn [length]. rewrite (renorm_pass emin prec), (vsum_canon (t1 :: ts) t C Ht).
  cbv beta iota.
  destruct (two_sum a t) as [z0 w1] eqn:E. cbv beta iota.
  destruct (Upward2RealSum.two_sum_spec emin prec a t z0 w1 Fa Ft E) as [Hz Hw].
  assert (Mt : mult (qe t) t) by (apply mult_qe; [exact Ft | apply Rle_refl]).
  assert (Mat : mult (qe t) (a + t)) by (now apply mult_add).
  assert (Mz : mult (qe t) z0) by (rewrite Hz; apply RU_mult; [apply qe_ge | exact Mat]).
  assert (Md : mult (qe t) (a + t - z0)) by (now apply mult_sub).
  assert (Mw : mult (qe t) w1) by (rewrite Hw; apply RU_mult; [apply qe_ge | exact Md]).
  assert (Gz : a + t <= z0) by (rewrite Hz; apply RUge).
  assert (Hw0 : w1 <= 0) by (rewrite Hw; apply RUnp; lra).
  assert (Fw : format w1) by (rewrite Hw; apply RUf).
  assert (Fz : format z0) by (rewrite Hz; apply RUf).
  assert (Gw : a + t - z0 <= w1) by (rewrite Hw; apply RUge).
  assert (Ed : w1 = a + t - z0) by (rewrite Hw; apply RU_head_err; assumption).
  assert (Q1 : (qe t1 <= qe t)%Z) by (now apply qe_pair).
  destruct (carry_chain ts t1 w1 C1 H1 Fw Hw0 (mult_le _ _ _ Q1 Mw))
    as [y [R [ER [Hy [CR [SR [Ny Zw]]]]]]].
  rewrite ER.
  destruct (tail_window t (t1 :: ts) C Ht) as [W1 W2]. cbn [lsum] in W1, W2.
  assert (Bq : 0 < bpow radix2 (qe t)) by apply bpow_gt_0.
  destruct (Req_dec w1 0) as [W0|W0].
  + (* the error is zero: the head sum is exact, the result is the shift *)
    right.
    assert (D0 : a + t - z0 = 0).
    { destruct (Rtotal_order (a + t - z0) 0) as [K|[K|K]]; [exfalso | exact K | exfalso; lra].
      destruct (Rle_or_lt (a + t - z0) (- bpow radix2 (qe t))) as [K1|K1].
      - assert (K2 : w1 <= - bpow radix2 (qe t)).
        { rewrite Hw. apply RUleast; [apply generic_format_opp, bpow_fmt, qe_ge | exact K1]. }
        lra.
      - apply (mult_gap (qe t) 0 (a + t - z0)); [apply mult_0 | exact Md | lra | exact K]. }
    assert (Ez : z0 = a + t) by lra.
    split; [rewrite <- Hz; lra|]. split.
    * rewrite (Zw W0), Ez. reflexivity.
    * rewrite (Zw W0) in CR. hnf.
      split; [rewrite <- Ez; exact Fz|]. split; [exact CR|]. split; [exact H1|].
      exact (mult_le _ _ _ Q1 Mat).
  + (* the error is not zero: a + t is not in F, the pass gives a canonical list *)
    left.
    assert (NF : ~ format (a + t)).
    { intros K. apply W0. rewrite Hw, Hz, (RUid (a + t) K).
      replace (a + t - (a + t)) with 0 by ring. apply RUid, generic_format_0. }
    assert (Big : bpow radix2 (qe t + prec) < Rabs (a + t)).
    { destruct (Rlt_or_le (bpow radix2 (qe t + prec)) (Rabs (a + t))) as [K|K]; [exact K|].
      exfalso. apply NF. apply (fmt_mult (qe t)); [apply qe_ge | exact Mat | exact K]. }
    assert (Bf : format (bpow radix2 (qe t + prec - 1)))
      by (apply bpow_fmt; generalize (qe_ge t); lia).
    assert (Bl : bpow radix2 (qe t + prec - 1) < bpow radix2 (qe t + prec)) by (apply bpow_lt; lia).
    assert (B0 : 0 < bpow radix2 (qe t + prec - 1)) by apply bpow_gt_0.
    assert (Pz : pred z0 < z0) by apply predlt.
    assert (Mp : mult (qe t) (pred z0)).
    { apply mult_big; [apply generic_format_pred; auto with typeclass_instances|].
      destruct (Rle_or_lt 0 (a + t)) as [K|K].
      - rewrite Rabs_pos_eq in Big by exact K.
        assert (K2 : bpow radix2 (qe t + prec - 1) <= pred z0)
          by (apply pred_ge_gt; try solve [auto with typeclass_instances]; lra).
        rewrite Rabs_pos_eq by lra. lra.
      - rewrite Rabs_left in Big by exact K.
        assert (K2 : z0 <= - bpow radix2 (qe t + prec)).
        { rewrite Hz. apply RUleast;
            [apply generic_format_opp, bpow_fmt; generalize (qe_ge t); lia | lra]. }
        rewrite Rabs_left by lra. lra. }
    assert (Pl : pred z0 < a + t).
    { destruct (Rlt_or_le (pred z0) (a + t)) as [K|K]; [exact K|]. exfalso.
      assert (K2 : z0 <= pred z0).
      { rewrite Hz at 1.
        apply RUleast; [apply generic_format_pred; auto with typeclass_instances | exact K]. }
      lra. }
    assert (Pl2 : pred z0 <= a + t - bpow radix2 (qe t)).
    { destruct (Rle_or_lt (pred z0) (a + t - bpow radix2 (qe t))) as [K|K]; [exact K|]. exfalso.
      exact (mult_gap (qe t) (a + t) (pred z0) Mat Mp K Pl). }
    split; [|split].
    * destruct CR as [FR PR]. split; [constructor; [exact Fz | exact FR]|].
      rewrite (pairs_ok_cons2 emin prec). split; [|exact PR].
      destruct (head_round emin prec y R (conj FR PR)) as [Ey _].
      apply (unorm_shrink emin prec z0 y (lsum (y :: R)) Fz); [|exact Ey].
      apply (proj2 (unorm_iff emin prec z0 _ Fz)). cbn [lsum]. split; lra.
    * exact Hz.
    * cbn [lsum]. lra.
Qed.

(** * The passes: at most n when the tail has at most n limbs before its trailing zeros *)

Definition spread (n : nat) (z : list R) : Prop :=
  exists a u j, z = a :: u ++ repeat 0 j /\ (length u <= n)%nat.

Lemma inv_fmt : forall z, inv z -> Forall format z.
Proof.
intros [|a [|t ts]] H; try (exfalso; exact H). destruct H as [Fa [[F _] _]].
constructor; assumption.
Qed.

(* With at least three limbs, the last pair of a list with the invariant is in its canonical
   tail: the test, which skips the last pair, then reads the invariant. *)
Lemma inv_last2 : forall z, inv z -> (3 <= length z)%nat -> last2_ok z.
Proof.
intros [|a [|t [|t1 ts]]] H L; cbn [length] in L; try lia.
destruct H as [_ [[_ P] _]].
assert (K : forall l, pairs_ok l -> last2_ok l).
{ induction l as [|b l IH]; intros Pl; [exact I|].
  destruct l as [|c l]; [exact I|]. destruct l as [|d l].
  - exact (proj1 Pl).
  - apply (last2_ok_cons emin prec). apply IH. exact (proj2 Pl). }
apply (last2_ok_cons emin prec). now apply K.
Qed.

Lemma test_canon : forall z, inv z -> (3 <= length z)%nat -> test z = true -> canonical_k z.
Proof.
intros z H L T. split; [now apply inv_fmt|].
apply (test_pairs emin prec z T). now apply inv_last2.
Qed.

Lemma safe_n_step : forall n z, test z = false -> safe_n (S n) z = safe_n n (pass z).
Proof. intros n z T. rewrite (safe_n_S emin prec). rewrite T. reflexivity. Qed.

Lemma iter_succ_r : forall (f : list R -> list R) i z, Nat.iter (S i) f z = Nat.iter i f (f z).
Proof.
intros f i. induction i as [|i IH]; intros z; [reflexivity|].
change (f (Nat.iter (S i) f z) = f (Nat.iter i f (f z))). now rewrite (IH z).
Qed.

Lemma repeat_snoc : forall (x : R) j, repeat x j ++ [x] = repeat x (S j).
Proof. intros x j. induction j as [|j IH]; [reflexivity|]. cbn [repeat app]. now rewrite IH. Qed.

Lemma pass_len : forall z, (1 <= length z)%nat -> length (pass z) = length z.
Proof. intros z H. unfold pass. now apply (renorm_len emin prec). Qed.

(* What the guard returns: canonical, the i-th pass, and of the same value as its input. *)
Definition guarded (n : nat) (z r : list R) : Prop :=
  canonical_k r /\ length r = length z /\
  (exists i, (i <= n)%nat /\ r = Nat.iter i pass z) /\
  lsum r = lsum z.

Lemma canon_done : forall n z, canonical_k z -> guarded n z (safe_n n z).
Proof.
intros n z Cz. rewrite (safe_n_canonical emin prec n z Cz).
split; [exact Cz|]. split; [reflexivity|]. split; [exists 0%nat; split; [lia | reflexivity]|].
reflexivity.
Qed.

Theorem passes_suffice : forall n z, inv z -> (3 <= length z)%nat -> spread n z ->
  guarded n z (safe_n n z).
Proof.
induction n as [|n IH]; intros z Iz Lz Sz.
- destruct Sz as [a [u [j [Ez Lu]]]].
  destruct u as [|u0 u]; [|cbn [length] in Lu; lia]. cbn [app] in Ez.
  assert (Fa : format a) by (rewrite Ez in Iz; exact (Forall_inv (inv_fmt _ Iz))).
  apply canon_done. rewrite Ez. now apply zeros_canon.
- destruct (test z) eqn:T.
  { apply canon_done. now apply test_canon. }
  rewrite (safe_n_step n z T).
  destruct z as [|a [|t ts]]; try (exfalso; exact Iz).
  destruct (pass_step a t ts Iz) as [[Cp [Hp Vp]] | [Ex [Ep Ip]]].
  + (* canonical after one pass *)
    rewrite (safe_n_canonical emin prec n _ Cp). split; [exact Cp|].
    split; [apply pass_len; cbn [length]; lia|].
    split; [exists 1%nat; split; [lia | reflexivity]|].
    exact Vp.
  + (* the shift: one more trailing zero, one fewer limb before them *)
    assert (Sp : spread n ((a + t) :: ts ++ [0])).
    { destruct Sz as [a' [u [j [Ez Lu]]]].
      destruct u as [|u0 u].
      - exfalso. cbn [app] in Ez.
        assert (Cz : canonical_k (a :: t :: ts)).
        { rewrite Ez. apply zeros_canon. injection Ez as Ea _. rewrite <- Ea. exact (proj1 Iz). }
        rewrite (pairs_test emin prec _ (proj2 Cz)) in T. discriminate.
      - cbn [app] in Ez. injection Ez as Ea Et Ets.
        exists (a + t), u, (S j). split.
        + rewrite Ets, <- app_assoc, repeat_snoc. reflexivity.
        + cbn [length] in Lu. lia. }
    assert (Lp : (3 <= length ((a + t)%R :: ts ++ [0%R]))%nat).
    { cbn [length] in Lz |- *. rewrite length_app. cbn [length]. lia. }
    rewrite Ep.
    destruct (IH _ Ip Lp Sp) as [C' [L' [[i [Hi Ei]] Vx]]].
    split; [exact C'|]. split.
    { rewrite L'. cbn [length]. rewrite length_app. cbn [length]. lia. }
    split.
    { exists (S i). split; [lia|]. rewrite iter_succ_r, Ep. exact Ei. }
    rewrite Vx. cbn [lsum]. rewrite (lsum_app ts [0]). cbn [lsum]. ring.
Qed.

(** * k - 2 passes, from the hypothesis on the network's result *)

(* The hypothesis P: the network's result is canonical, or it has the invariant and a trailing
   zero. UpwardKRealPassesNet.v proves it on every result of add_k. *)
Definition P_hyp (z : list R) : Prop := canonical_k z \/ (inv z /\ spread (length z - 2) z).

Theorem safe_from_P : forall z, (3 <= length z)%nat -> P_hyp z -> guarded (length z - 2) z (safe z).
Proof.
intros z L H. unfold UpwardKReal.safe.
destruct H as [C | [Iv Sv]]; [now apply canon_done | now apply passes_suffice].
Qed.

Theorem gadd_from_P : forall m x y, length x = length y -> (3 <= length x)%nat ->
  P_hyp (add_k m x y) -> guarded (length x - 2) (add_k m x y) (gadd m x y).
Proof.
intros m x y Hl L H. unfold UpwardKReal.gadd.
rewrite <- (add_k_length emin prec m x y Hl). apply safe_from_P; [|exact H].
rewrite (add_k_length emin prec m x y Hl). exact L.
Qed.

(** * The renormalization of aligned lists *)

Lemma lsum_nonpos : forall l, Forall le0r l -> lsum l <= 0.
Proof.
induction l as [|a l IH]; intros H; cbn [lsum]; [lra|].
inversion H as [|? ? Ha Hl]; subst. unfold le0r in Ha. generalize (IH Hl). lra.
Qed.

Lemma vsum_fst_cons2 : forall t t' l, fst (vsum (t :: t' :: l)) = RU (t + fst (vsum (t' :: l))).
Proof.
intros t t' l. rewrite (vsum_cons2 emin prec). destruct (vsum (t' :: l)) as [v es]. cbn [fst].
rewrite <- (Upward2RealSum.two_sum_nonpos_fst emin prec t v).
destruct (two_sum_nonpos t v) as [p q]. reflexivity.
Qed.

Lemma vsum_snd_cons2 : forall t t' l, snd (vsum (t :: t' :: l)) =
  snd (two_sum_nonpos t (fst (vsum (t' :: l)))) :: snd (vsum (t' :: l)).
Proof.
intros t t' l. rewrite (vsum_cons2 emin prec). destruct (vsum (t' :: l)) as [v es].
cbn [fst snd]. destruct (two_sum_nonpos t v) as [p q]. reflexivity.
Qed.

(* The vector sum on numbers of F that are <= 0 is exact. *)
Lemma vsum_exact : forall l, Forall format l -> Forall le0r l ->
  fst (vsum l) + lsum (snd (vsum l)) = lsum l.
Proof.
induction l as [|t l IH]; intros Fl Nl; [cbn [fst snd lsum UpwardKReal.vsum]; ring|].
destruct l as [|t' l]; [cbn [fst snd lsum UpwardKReal.vsum]; ring|].
inversion Fl as [|? ? Ft Fl']; subst. inversion Nl as [|? ? Nt Nl']; subst.
rewrite vsum_fst_cons2, vsum_snd_cons2.
assert (Fv : format (fst (vsum (t' :: l)))) by exact (proj1 (vsum_fmt emin prec _ Fl')).
assert (Nv := vsum_fst_nonpos emin prec _ Nl').
generalize (IH Fl' Nl') (Upward2RealSum.two_sum_nonpos_exact emin prec t _ Ft Fv Nt Nv)
  (Upward2RealSum.two_sum_nonpos_fst emin prec t (fst (vsum (t' :: l)))).
cbn [lsum]. lra.
Qed.

Lemma vsum_len : forall l, length (snd (vsum l)) = Nat.pred (length l).
Proof.
induction l as [|t l IH]; [reflexivity|].
destruct l as [|t' l]; [reflexivity|].
rewrite vsum_snd_cons2. cbn [length] in *. rewrite IH. reflexivity.
Qed.

Lemma vsum_ge_sum : forall l, Forall format l -> Forall le0r l -> lsum l <= fst (vsum l).
Proof.
intros l Fl Nl.
generalize (vsum_exact l Fl Nl) (lsum_nonpos _ (vsum_err_nonpos emin prec l Fl)). lra.
Qed.

Fixpoint aligned (l : list R) : Prop :=
  match l with
  | [] => True
  | a :: l' =>
      match l' with
      | [] => True
      | _ :: _ => mult (qe (fst (vsum l'))) a /\ aligned l'
      end
  end.

Lemma aligned_cons2 : forall a b l,
  aligned (a :: b :: l) = (mult (qe (fst (vsum (b :: l)))) a /\ aligned (b :: l)).
Proof. reflexivity. Qed.

(* On an aligned list of numbers of F that are <= 0, the vector sum is the sum rounded up. *)
Theorem vsum_cr : forall l, l <> [] -> Forall format l -> Forall le0r l -> aligned l ->
  fst (vsum l) = RU (lsum l).
Proof.
induction l as [|a l IH]; intros Hne Fl Nl Al; [now exfalso|].
inversion Fl as [|? ? Fa Fl']; subst. inversion Nl as [|? ? Na Nl']; subst.
unfold le0r in Na.
destruct l as [|b l].
- cbn [fst lsum UpwardKReal.vsum]. rewrite Rplus_0_r. symmetry. now apply RUid.
- rewrite aligned_cons2 in Al. destruct Al as [Ma Al].
  assert (Ev : fst (vsum (b :: l)) = RU (lsum (b :: l))) by (apply IH; easy).
  assert (Fv : format (fst (vsum (b :: l)))) by exact (proj1 (vsum_fmt emin prec _ Fl')).
  assert (Nv : fst (vsum (b :: l)) <= 0) by exact (vsum_fst_nonpos emin prec _ Nl').
  rewrite vsum_fst_cons2.
  change (lsum (a :: b :: l)) with (a + lsum (b :: l)).
  set (v := fst (vsum (b :: l))) in *.
  set (Sb := lsum (b :: l)) in *.
  assert (P1 : pred v < Sb) by (rewrite Ev; apply pred_RU_lt).
  rewrite pred_np in P1 by exact Nv.
  assert (P2 : Sb <= v) by (rewrite Ev; apply RUge).
  symmetry. apply (RU_window v);
    [exact Fv | exact Nv | apply mult_add; [exact Ma | now apply mult_self] | lra | lra | lra].
Qed.

(* The errors of the vector sum of an aligned list are aligned. *)
Theorem vsum_aligned : forall l, Forall format l -> Forall le0r l -> aligned l ->
  aligned (snd (vsum l)).
Proof.
induction l as [|a l IH]; intros Fl Nl Al; [exact I|].
destruct l as [|b l]; [exact I|].
inversion Fl as [|? ? Fa Fl']; subst. inversion Nl as [|? ? Na Nl']; subst.
unfold le0r in Na.
rewrite aligned_cons2 in Al. destruct Al as [Ma Al].
assert (Ev : fst (vsum (b :: l)) = RU (lsum (b :: l))) by (apply vsum_cr; easy).
assert (Fv : format (fst (vsum (b :: l)))) by exact (proj1 (vsum_fmt emin prec _ Fl')).
assert (Nv : fst (vsum (b :: l)) <= 0) by exact (vsum_fst_nonpos emin prec _ Nl').
assert (Fes : Forall format (snd (vsum (b :: l)))) by exact (proj2 (vsum_fmt emin prec _ Fl')).
assert (Nes : Forall le0r (snd (vsum (b :: l)))) by exact (vsum_err_nonpos emin prec _ Fl').
assert (Xs := vsum_exact (b :: l) Fl' Nl').
assert (IHa := IH Fl' Nl' Al).
rewrite vsum_snd_cons2.
set (v := fst (vsum (b :: l))) in *.
set (Sb := lsum (b :: l)) in *.
assert (Ex := Upward2RealSum.two_sum_nonpos_exact emin prec a v Fa Fv Na Nv).
assert (Hv' := Upward2RealSum.two_sum_nonpos_fst emin prec a v).
destruct (two_sum_nonpos a v) as [v' w]. cbn [fst snd] in Ex, Hv' |- *.
set (es0 := snd (vsum (b :: l))) in *. clearbody es0.
destruct es0 as [|e es]; [exact I|].
split; [|exact IHa].
assert (Mav : mult (qe v) (a + v)) by (apply mult_add; [exact Ma | now apply mult_self]).
assert (Mw : mult (qe v) w).
{ replace w with (a + v - v') by lra. rewrite Hv'.
  apply mult_sub; [exact Mav | apply RU_mult; [apply qe_ge | exact Mav]]. }
apply (mult_le (qe v)); [|exact Mw].
apply qe_lt_p; [apply qe_ge|].
assert (P1 : pred v < Sb) by (rewrite Ev; apply pred_RU_lt).
rewrite pred_np in P1 by exact Nv.
assert (G : lsum (e :: es) <= fst (vsum (e :: es))) by (now apply vsum_ge_sum).
assert (N0 : fst (vsum (e :: es)) <= 0) by (now apply (vsum_fst_nonpos emin prec)).
assert (B : bpow radix2 (qe v) < bpow radix2 (qe v + prec)) by (apply bpow_lt; generalize Hprec; lia).
rewrite Rabs_left1 by exact N0. lra.
Qed.

Lemma renorm_tsn_pass : forall B K, (3 <= K)%nat -> (2 <= length B)%nat ->
  renorm two_sum_nonpos B K = fst (vsum B) :: renorm two_sum_nonpos (snd (vsum B)) (Nat.pred K).
Proof.
intros [|b0 [|r1 rest]] K HK HB; cbn [length] in HB; try lia.
destruct K as [|[|[|K]]]; try lia.
rewrite (renorm_pass emin prec), vsum_fst_cons2, vsum_snd_cons2.
destruct (vsum (r1 :: rest)) as [v es]. cbn [fst snd].
rewrite <- (Upward2RealSum.two_sum_nonpos_fst emin prec b0 v).
destruct (two_sum_nonpos b0 v) as [z0 w1]. reflexivity.
Qed.

(* renorm two_sum_nonpos of an aligned list of K + 1 terms is canonical, with head RU of the
   value. *)
Theorem renorm_aligned : forall K B, (2 <= K)%nat -> length B = S K ->
  Forall format B -> Forall le0r B -> aligned B ->
  canonical_k (renorm two_sum_nonpos B K) /\ hd 0 (renorm two_sum_nonpos B K) = RU (lsum B).
Proof.
induction K as [|K IH]; intros B HK LB FB NB AB; [lia|].
destruct (Nat.eq_dec K 1) as [E1|E1].
- subst K. destruct B as [|b0 [|b1 [|b2 [|b3 B]]]]; cbn [length] in LB; try lia.
  rewrite (renorm_two emin prec).
  inversion FB as [|? ? F0 FB1]; subst.
  assert (Hv := vsum_cr [b0; b1; b2] ltac:(discriminate) FB NB AB).
  rewrite vsum_fst_cons2 in Hv.
  assert (Er : rusum_bottom [b1; b2] = fst (vsum [b1; b2])).
  { rewrite vsum_fst_cons2. cbn [UpwardKReal.rusum_bottom UpwardKReal.vsum fst].
    unfold Upward2RealSum.add_up. f_equal. ring. }
  rewrite Er.
  assert (Fw : format (fst (vsum [b1; b2]))) by exact (proj1 (vsum_fmt emin prec _ FB1)).
  generalize (Upward2RealSum.two_sum_nonpos_normalized emin prec b0 _ F0 Fw)
    (Upward2RealSum.two_sum_nonpos_format emin prec b0 (fst (vsum [b1; b2])))
    (Upward2RealSum.two_sum_nonpos_fst emin prec b0 (fst (vsum [b1; b2]))).
  destruct (two_sum_nonpos b0 (fst (vsum [b1; b2]))) as [z0 z1]. cbn [fst snd hd].
  intros N [Fz0 Fz1] Hz0.
  split.
  + split; [constructor; [exact Fz0 | constructor; [exact Fz1 | constructor]]|].
    rewrite (pairs_ok_cons2 emin prec). split; [exact N | exact I].
  + rewrite Hz0. exact Hv.
- assert (HK3 : (3 <= S K)%nat) by lia.
  rewrite (renorm_tsn_pass B (S K) HK3 ltac:(lia)). cbn [Nat.pred hd].
  assert (Hv := vsum_cr B ltac:(intros E; subst B; discriminate) FB NB AB).
  set (B' := snd (vsum B)).
  assert (LB' : length B' = S K) by (unfold B'; rewrite vsum_len, LB; reflexivity).
  assert (FB' : Forall format B') by exact (proj2 (vsum_fmt emin prec B FB)).
  assert (NB' : Forall le0r B') by exact (vsum_err_nonpos emin prec B FB).
  assert (AB' : aligned B') by exact (vsum_aligned B FB NB AB).
  assert (Xs := vsum_exact B FB NB). fold B' in Xs.
  destruct (IH B' ltac:(lia) LB' FB' NB' AB') as [C' H'].
  assert (Lr : length (renorm two_sum_nonpos B' K) = K) by (apply (renorm_len emin prec); lia).
  split; [|exact Hv].
  revert C' H' Lr. destruct (renorm two_sum_nonpos B' K) as [|z' R']; intros C' H' Lr;
    [cbn [length] in Lr; lia|].
  cbn [hd] in H'. destruct C' as [FR PR].
  assert (Fz : format (fst (vsum B))) by exact (proj1 (vsum_fmt emin prec B FB)).
  split; [constructor; [exact Fz | exact FR]|].
  rewrite (pairs_ok_cons2 emin prec). split; [|exact PR].
  apply (proj2 (unorm_iff emin prec _ z' Fz)).
  assert (S0 : lsum B' <= 0).
  { assert (K0 : lsum B' <= fst (vsum B')) by (now apply vsum_ge_sum).
    generalize (vsum_fst_nonpos emin prec B' NB'). lra. }
  assert (Z1 : lsum B' <= z') by (rewrite H'; apply RUge).
  split; [rewrite H'; now apply RUnp|].
  assert (P := pred_RU_lt (lsum B)). rewrite <- Hv in P. lra.
Qed.

(* A leading zero: two_sum_nonpos(0, W) = (W, 0) for W <= 0 in F, so the passes keep a zero at
   the top of their terms and the last limb is zero. *)
Lemma tsn_zero_l : forall W, format W -> W <= 0 -> two_sum_nonpos 0 W = (W, 0).
Proof.
intros W FW HW. unfold Upward2RealSum.two_sum_nonpos, Upward2RealSum.fast_two_sum.
rewrite Rmin_right, Rmax_left by lra.
unfold Upward2RealSum.add_up, Upward2RealSum.sub_up.
assert (Z0 : RU 0 = 0) by (apply RUid, generic_format_0).
rewrite Rplus_0_r, (RUid W FW). replace (W - W) with 0 by ring.
rewrite Z0, Rplus_0_r, Z0. reflexivity.
Qed.

Theorem renorm_zero_head : forall K es, (2 <= K)%nat -> length es = K ->
  Forall format es -> Forall le0r es ->
  exists u, renorm two_sum_nonpos (0 :: es) K = u ++ [0] /\ length u = Nat.pred K.
Proof.
induction K as [|K IH]; intros es HK Les Fes Nes; [lia|].
destruct (Nat.eq_dec K 1) as [E1|E1].
- subst K. destruct es as [|e1 [|e2 [|e3 es]]]; cbn [length] in Les; try lia.
  rewrite (renorm_two emin prec).
  assert (Fw : format (rusum_bottom [e1; e2])) by (now apply (rusum_bottom_fmt emin prec)).
  assert (Nw : rusum_bottom [e1; e2] <= 0) by (now apply (rusum_bottom_nonpos emin prec)).
  rewrite (tsn_zero_l _ Fw Nw). exists [rusum_bottom [e1; e2]]. split; reflexivity.
- rewrite (renorm_tsn_pass (0 :: es) (S K) ltac:(lia) ltac:(cbn [length]; lia)).
  destruct es as [|e1 es]; [cbn [length] in Les; lia|].
  rewrite vsum_snd_cons2.
  assert (Fv : format (fst (vsum (e1 :: es)))) by exact (proj1 (vsum_fmt emin prec _ Fes)).
  assert (Nv : fst (vsum (e1 :: es)) <= 0) by exact (vsum_fst_nonpos emin prec _ Nes).
  rewrite (tsn_zero_l _ Fv Nv). cbn [snd Nat.pred].
  destruct (IH (snd (vsum (e1 :: es))) ltac:(lia)
              ltac:(rewrite vsum_len; cbn [length] in *; lia)
              (proj2 (vsum_fmt emin prec _ Fes)) (vsum_err_nonpos emin prec _ Fes))
    as [u [Eu Lu]].
  rewrite Eu. exists (fst (vsum (0 :: e1 :: es)) :: u). split; [reflexivity | cbn [length]; lia].
Qed.

(* two_sum of two numbers of F whose sum is in F is exact, with a zero error. *)
Lemma two_sum_exact0 : forall a b, format a -> format b -> format (a + b) ->
  two_sum a b = (a + b, 0).
Proof.
intros a b Fa Fb Fab.
destruct (two_sum a b) as [s t] eqn:E.
destruct (Upward2RealSum.two_sum_spec emin prec a b s t Fa Fb E) as [Hs Ht].
rewrite (RUid _ Fab) in Hs. subst s.
rewrite Ht. replace (a + b - (a + b)) with 0 by ring.
rewrite (RUid 0 (generic_format_0 radix2 fexp)). reflexivity.
Qed.

(* The first pass of the sum's network: with c aligned and v a multiple of ulp(V), V the vector
   sum of c, the result of renorm two_sum (v :: c) K satisfies P_hyp. *)
Theorem top_P : forall v c K, (3 <= K)%nat -> length c = K ->
  format v -> Forall format c -> Forall le0r c -> aligned c -> mult (qe (fst (vsum c))) v ->
  P_hyp (renorm two_sum (v :: c) K).
Proof.
intros v c K HK Lc Fv Fc Nc Ac Mv. assert (Hp := Hprec).
destruct c as [|c0 rest]; [cbn [length] in Lc; lia|].
destruct K as [|[|[|K]]]; try lia.
rewrite (renorm_pass emin prec).
set (c := c0 :: rest) in *.
assert (Hne : c <> []) by discriminate.
assert (EV := vsum_cr c Hne Fc Nc Ac).
assert (FV : format (fst (vsum c))) by exact (proj1 (vsum_fmt emin prec c Fc)).
assert (NV : fst (vsum c) <= 0) by exact (vsum_fst_nonpos emin prec c Nc).
assert (Fes : Forall format (snd (vsum c))) by exact (proj2 (vsum_fmt emin prec c Fc)).
assert (Nes : Forall le0r (snd (vsum c))) by exact (vsum_err_nonpos emin prec c Fc).
assert (Aes : aligned (snd (vsum c))) by exact (vsum_aligned c Fc Nc Ac).
assert (Les : length (snd (vsum c)) = S (S K)) by (rewrite vsum_len, Lc; reflexivity).
assert (Xs := vsum_exact c Fc Nc).
generalize EV FV NV Fes Nes Aes Les Xs Mv.
destruct (vsum c) as [V es]. cbn [fst snd].
clear EV FV NV Fes Nes Aes Les Xs Mv.
intros EV FV NV Fes Nes Aes Les Xs Mv.
set (Q := qe V).
assert (MV : mult Q V) by (now apply mult_self).
assert (MX : mult Q (v + V)) by (now apply mult_add).
assert (P1 : pred V < lsum c) by (rewrite EV; apply pred_RU_lt).
rewrite pred_np in P1 by exact NV. fold Q in P1.
assert (P2 : lsum c <= V) by (rewrite EV; apply RUge).
assert (Ses : - bpow radix2 Q < lsum es) by lra.
assert (Ses' : lsum es <= 0) by lra.
assert (BQ : bpow radix2 Q < bpow radix2 (Q + prec)) by (apply bpow_lt; lia).
assert (Qes : forall w, mult Q w -> aligned (w :: es)).
{ intros w Mw. destruct es as [|e es']; [exact I|]. split; [|exact Aes].
  apply (mult_le Q); [|exact Mw]. apply qe_lt_p; [apply qe_ge|].
  assert (G : lsum (e :: es') <= fst (vsum (e :: es'))) by (now apply vsum_ge_sum).
  assert (N0 : fst (vsum (e :: es')) <= 0) by (now apply (vsum_fst_nonpos emin prec)).
  rewrite Rabs_left1 by exact N0. lra. }
destruct (Req_dec (RU (v + V)) (v + V)) as [EX|EX].
- (* v + V is in F: the top two_sum is exact, its error is zero, the result ends with 0 *)
  assert (FX : format (v + V)) by (rewrite <- EX; apply RUf).
  rewrite (two_sum_exact0 v V Fv FV FX). cbv beta iota.
  right.
  destruct (renorm_zero_head (S (S K)) es ltac:(lia) Les Fes Nes) as [u [Eu Lu]].
  assert (A0 : aligned (0 :: es)) by (apply Qes, mult_0).
  assert (F0 : Forall format (0 :: es)) by (constructor; [apply generic_format_0 | exact Fes]).
  assert (N0 : Forall le0r (0 :: es)) by (constructor; [unfold le0r; lra | exact Nes]).
  destruct (renorm_aligned (S (S K)) (0 :: es) ltac:(lia) ltac:(cbn [length]; lia) F0 N0 A0)
    as [Cr Hr].
  rewrite Eu in Cr, Hr |- *.
  destruct u as [|t u']; [cbn [length] in Lu; lia|].
  cbn [app hd lsum] in Cr, Hr |- *.
  assert (Ht : t <= 0) by (rewrite Hr; apply RUnp; lra).
  assert (Gt : 0 + lsum es <= t) by (rewrite Hr; apply RUge).
  split.
  + hnf. split; [exact FX|]. split; [exact Cr|]. split; [exact Ht|].
    apply (mult_le Q); [|exact MX]. apply qe_lt_p; [apply qe_ge|].
    rewrite Rabs_left1 by exact Ht. lra.
  + exists (v + V), (t :: u'), 1%nat. split; [reflexivity|].
    cbn [length] in Lu |- *. rewrite length_app. cbn [length]. lia.
- (* v + V is not in F: the result is canonical *)
  assert (NF : ~ format (v + V)) by (intros K'; apply EX; now apply RUid).
  assert (Big : bpow radix2 (Q + prec) < Rabs (v + V)).
  { destruct (Rlt_or_le (bpow radix2 (Q + prec)) (Rabs (v + V))) as [K'|K']; [exact K'|].
    exfalso. apply NF. apply (fmt_mult Q); [apply qe_ge | exact MX | exact K']. }
  destruct (two_sum v V) as [z0 w1] eqn:E. cbv beta iota.
  destruct (Upward2RealSum.two_sum_spec emin prec v V z0 w1 Fv FV E) as [Hz Hw].
  left.
  assert (Fz : format z0) by (rewrite Hz; apply RUf).
  assert (Fw : format w1) by (rewrite Hw; apply RUf).
  assert (Gz : v + V <= z0) by (rewrite Hz; apply RUge).
  assert (Nw : w1 <= 0) by (rewrite Hw; apply RUnp; lra).
  assert (Gw : v + V - z0 <= w1) by (rewrite Hw; apply RUge).
  assert (Mw : mult Q w1).
  { rewrite Hw. apply RU_mult; [apply qe_ge|]. apply mult_sub; [exact MX|].
    rewrite Hz. apply RU_mult; [apply qe_ge | exact MX]. }
  assert (F1 : Forall format (w1 :: es)) by (constructor; assumption).
  assert (N1 : Forall le0r (w1 :: es)) by (constructor; [exact Nw | exact Nes]).
  destruct (renorm_aligned (S (S K)) (w1 :: es) ltac:(lia) ltac:(cbn [length]; lia) F1 N1
              (Qes w1 Mw)) as [Cr Hr].
  assert (Lr : length (renorm two_sum_nonpos (w1 :: es) (S (S K))) = S (S K))
    by (apply (renorm_len emin prec); lia).
  revert Cr Hr Lr. destruct (renorm two_sum_nonpos (w1 :: es) (S (S K))) as [|t R];
    intros Cr Hr Lr; [cbn [length] in Lr; lia|].
  cbn [hd lsum] in Hr.
  destruct Cr as [FR PR].
  split; [constructor; [exact Fz | exact FR]|].
  rewrite (pairs_ok_cons2 emin prec). split; [|exact PR].
  apply (unorm_shrink emin prec z0 t (w1 + lsum es) Fz); [|exact Hr].
  unfold Upward2RealSum.upper_normalized.
  assert (W : RU (v + lsum c) = RU (v + V)).
  { apply (RU_window_big Q); [apply qe_ge | exact MX | exact Big | lra | lra]. }
  symmetry. transitivity (RU (v + lsum c)); [|rewrite W; symmetry; exact Hz].
  apply (Upward2RealSum.RU_sandwich emin prec); [lra|].
  rewrite W, <- Hz. lra.
Qed.

End Passes.
