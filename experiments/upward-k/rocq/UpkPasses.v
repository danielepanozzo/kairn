(* Round-up expansions of k limbs: the renormalization passes of the guard, and the exactness of
   the gathered levels (a probe, step W1 of docs/developer/design/upward-k.md).

   Model: UpkDefs.v (the library's real model: format F of precision prec, gradual underflow, no
   overflow, RU rounding toward +infinity). Every statement is for every number of limbs.

   The passes. A pass is pass z = renorm two_sum z (length z), what safe_n repeats. The invariant
   inv (a :: t :: ts): the limbs are numbers of F, the tail t :: ts is canonical with t <= 0, and
   the head a is a multiple of ulp(t). Proved:

   - vsum_canon: the vector sum of a canonical list of nonpositive limbs changes nothing;
   - carry_chain: renorm two_sum_nonpos (w :: t :: ts), for w <= 0 in F and a multiple of
     ulp(t), (t :: ts) canonical and t <= 0, is canonical, exact (its value is w + t + sum ts), its
     head is RU(w + t), and for w = 0 it is t :: ts ++ [0];
   - pass_step: one pass on a list with the invariant is exact (the value does not change: the
     error d = a + t - RU(a + t) of the head sum is a number of F, |d| <= |t|) and either gives a
     canonical list or shifts: a + t is a number of F and the result is (a + t) :: ts ++ [0], with
     the invariant and one more trailing zero;
   - passes_suffice: with the invariant and at most n limbs of the tail before its trailing zeros,
     safe_n n never reaches its two-limb fallback: its result is canonical, it is the i-th pass
     for some i <= n, and its value is the input's, exactly;
   - safe_from_P, gadd_from_P: so the guarded sum takes at most k - 2 passes, never its two-limb
     fallback, as soon as the network's result is canonical or satisfies the invariant with a
     trailing zero (the hypothesis P_hyp). P_hyp is NOT proved here: it is measured on every
     result of the network (experiments/upward-k/py/w1/), and it is a property of the network's
     levels (renorm two_sum_nonpos of arbitrary nonpositive terms is not canonical in general).

   The gathered levels. Proved, under any cancellation (no hypothesis on the magnitudes):

   - tsn_exact: tsn_from gathers numbers of F that are <= 0 exactly (the generic form of
     Upward2RealSum.two_sum_nonpos_exact);
   - heads_np: the heads' cascade gives numbers <= 0 (with BGM17's exact first step of Fast2Sum,
     Upward2RealSum.sub_up_exact);
   - levels_exact: with m >= k - 1 the levels 1..k-1 of the sum are exact: the gathered limbs t_j
     and the terms L of the bottom level sum to the cascade's terms plus the operands' tails,
     exactly; the only rounding of the levels is the bottom one, rusum_left L. The probe's
     counterexamples (py/w1/cex3.py, cex4.py) show that this rounding is exposed when the
     cancellation is deeper than k levels.

   The quantum arguments use multiples of powers of two (mult e x: x is an integer times 2^e) and
   qe t, the exponent of ulp(t): a number of F of magnitude at least |t| is a multiple of ulp(t),
   so a real between two consecutive multiples of ulp(t) below t rounds up to the upper one. *)
From Stdlib Require Import Reals ZArith Lia Lra List.
From Flocq Require Import Core Plus_error.
From Kairn Require Import Format.
From Kairn Require Upward2RealSum.
From Upk Require Import UpkDefs UpkSum UpkInvariant.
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
Notation vsum := (UpkDefs.vsum emin prec).
Notation renorm := (UpkDefs.renorm emin prec).
Notation pairs_ok := (UpkDefs.pairs_ok emin prec).
Notation canonical_k := (UpkDefs.canonical_k emin prec).
Notation test := (UpkDefs.test emin prec).
Notation safe_n := (UpkDefs.safe_n emin prec).
Notation safe := (UpkDefs.safe emin prec).
Notation gadd := (UpkDefs.gadd emin prec).
Notation add_k := (UpkDefs.add_k emin prec).
Notation tsn_from := (UpkDefs.tsn_from emin prec).
Notation casc := (UpkDefs.casc emin prec).
Notation heads := (UpkDefs.heads emin prec).
Notation gather := (UpkDefs.gather emin prec).
Notation zipw := UpkDefs.zipw.
Notation rusum_left := (UpkDefs.rusum_left emin prec).
Notation rusum_bottom := (UpkDefs.rusum_bottom emin prec).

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

Lemma lsum_app' : forall a b, lsum (a ++ b) = lsum a + lsum b.
Proof. induction a as [|x a IH]; intros b; cbn [app lsum]; [ring | rewrite IH; ring]. Qed.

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

Lemma qe_lt : forall t e, (emin <= e)%Z -> Rabs t < bpow radix2 e -> (qe t <= e)%Z.
Proof.
intros t e He H. unfold qe. destruct (Req_EM_T t 0) as [_|Ht]; [exact He|].
generalize (mag_le_bpow radix2 t e Ht H). assert (Hp := Hprec). unfold cexp, FLT_exp. lia.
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
exact (conj (Forall_inv F) (conj (Forall_inv (Forall_inv_tail F)) (conj N (conj (Forall_inv_tail F) P)))).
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
   lsum (pass (a :: t :: ts)) =
     lsum (a :: t :: ts))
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
    assert (Pz : pred z0 < z0) by apply (Upward2RealSum.pred_lt emin prec).
    assert (Mp : mult (qe t) (pred z0)).
    { apply mult_big; [apply generic_format_pred; auto with typeclass_instances|].
      destruct (Rle_or_lt 0 (a + t)) as [K|K].
      - rewrite Rabs_pos_eq in Big by exact K.
        assert (K2 : bpow radix2 (qe t + prec - 1) <= pred z0)
          by (apply pred_ge_gt; try solve [auto with typeclass_instances]; lra).
        rewrite Rabs_pos_eq by lra. lra.
      - rewrite Rabs_left in Big by exact K.
        assert (K2 : z0 <= - bpow radix2 (qe t + prec)).
        { rewrite Hz. apply RUleast; [apply generic_format_opp, bpow_fmt; generalize (qe_ge t); lia | lra]. }
        rewrite Rabs_left by lra. lra. }
    assert (Pl : pred z0 < a + t).
    { destruct (Rlt_or_le (pred z0) (a + t)) as [K|K]; [exact K|]. exfalso.
      assert (K2 : z0 <= pred z0).
      { rewrite Hz at 1. apply RUleast; [apply generic_format_pred; auto with typeclass_instances | exact K]. }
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
intros [|a [|t ts]] H; try (exfalso; exact H). destruct H as [Fa [[F _] _]]. constructor; assumption.
Qed.

Lemma safe_n_canon : forall n z, canonical_k z -> safe_n n z = z.
Proof.
intros n z [F P]. destruct n; cbn [UpkDefs.safe_n];
  rewrite (proj2 (test_ok emin prec z) P); reflexivity.
Qed.

Lemma safe_n_step : forall n z, test z = false -> safe_n (S n) z = safe_n n (pass z).
Proof. intros n z T. cbn [UpkDefs.safe_n]. rewrite T. reflexivity. Qed.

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
intros n z Cz. rewrite (safe_n_canon n z Cz).
split; [exact Cz|]. split; [reflexivity|]. split; [exists 0%nat; split; [lia | reflexivity]|].
reflexivity.
Qed.

Theorem passes_suffice : forall n z, inv z -> spread n z -> guarded n z (safe_n n z).
Proof.
induction n as [|n IH]; intros z Iz Sz.
- destruct Sz as [a [u [j [Ez Lu]]]].
  destruct u as [|u0 u]; [|cbn [length] in Lu; lia]. cbn [app] in Ez.
  assert (Fa : format a) by (rewrite Ez in Iz; exact (Forall_inv (inv_fmt _ Iz))).
  apply canon_done. rewrite Ez. now apply zeros_canon.
- destruct (test z) eqn:T.
  { apply canon_done. split; [now apply inv_fmt | now apply (test_ok emin prec)]. }
  rewrite (safe_n_step n z T).
  destruct z as [|a [|t ts]]; try (exfalso; exact Iz).
  destruct (pass_step a t ts Iz) as [[Cp [Hp Vp]] | [Ex [Ep Ip]]].
  + (* canonical after one pass *)
    rewrite (safe_n_canon n _ Cp). split; [exact Cp|].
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
        rewrite (proj2 (test_ok emin prec _) (proj2 Cz)) in T. discriminate.
      - cbn [app] in Ez. injection Ez as Ea Et Ets.
        exists (a + t), u, (S j). split.
        + rewrite Ets, <- app_assoc, repeat_snoc. reflexivity.
        + cbn [length] in Lu. lia. }
    rewrite Ep.
    destruct (IH _ Ip Sp) as [C' [L' [[i [Hi Ei]] Vx]]].
    split; [exact C'|]. split.
    { rewrite L'. cbn [length]. rewrite length_app. cbn [length]. lia. }
    split.
    { exists (S i). split; [lia|]. rewrite iter_succ_r, Ep. exact Ei. }
    rewrite Vx. cbn [lsum]. rewrite lsum_app'. cbn [lsum]. ring.
Qed.

(** * L-passes, from the hypothesis on the network's result *)

(* The hypothesis P: the network's result is canonical, or it has the invariant and a trailing
   zero. Measured on every result of add_k (py/w1/t10.py and the directed searches); not proved. *)
Definition P_hyp (z : list R) : Prop := canonical_k z \/ (inv z /\ spread (length z - 2) z).

Theorem safe_from_P : forall z, (3 <= length z)%nat -> P_hyp z -> guarded (length z - 2) z (safe z).
Proof.
intros z L H. unfold UpkDefs.safe.
replace (Nat.max 1 (length z - 2)) with (length z - 2)%nat by lia.
destruct H as [C | [Iv Sv]]; [now apply canon_done | now apply passes_suffice].
Qed.

Theorem gadd_from_P : forall m x y, length x = length y -> (3 <= length x)%nat ->
  P_hyp (add_k m x y) -> guarded (length x - 2) (add_k m x y) (gadd m x y).
Proof.
intros m x y Hl L H. unfold UpkDefs.gadd.
rewrite <- (add_k_length emin prec m x y Hl). apply safe_from_P; [|exact H].
rewrite (add_k_length emin prec m x y Hl). exact L.
Qed.

(** * The gathered levels are exact *)

Lemma tsn_exact : forall l acc, format acc -> acc <= 0 -> Forall format l -> Forall nonpos l ->
  fst (tsn_from acc l) + lsum (snd (tsn_from acc l)) = acc + lsum l /\
  format (fst (tsn_from acc l)) /\ fst (tsn_from acc l) <= 0 /\
  Forall format (snd (tsn_from acc l)) /\ Forall nonpos (snd (tsn_from acc l)).
Proof.
induction l as [|t l IH]; intros acc Fa Ha Fl Nl.
- cbn [UpkDefs.tsn_from fst snd lsum].
  split; [ring|]. split; [exact Fa|]. split; [exact Ha|]. split; constructor.
- assert (Ft := Forall_inv Fl). assert (Fl' := Forall_inv_tail Fl).
  assert (Nt : t <= 0) by exact (Forall_inv Nl). assert (Nl' := Forall_inv_tail Nl).
  cbn [UpkDefs.tsn_from].
  destruct (two_sum_nonpos acc t) as [a e] eqn:E.
  destruct (Upward2RealSum.two_sum_nonpos_spec emin prec acc t a e Fa Ft Ha Nt E) as [Hs He].
  assert (Fa' : format a) by (rewrite Hs; apply RUf).
  assert (Fe : format e) by (rewrite He; apply RUf).
  assert (Ha' : a <= 0) by (rewrite Hs; apply RUnp; lra).
  assert (Ex : a + e = acc + t).
  { generalize (Upward2RealSum.two_sum_nonpos_exact emin prec acc t Fa Ft Ha Nt). rewrite E.
    intros H; exact H. }
  assert (He0 : e <= 0).
  { generalize (Upward2RealSum.two_sum_nonpos_normalized emin prec acc t Fa Ft). rewrite E.
    intros H. exact (unorm_np _ _ Fa' H). }
  cbv beta iota zeta.
  generalize (IH a Fa' Ha' Fl' Nl'). destruct (tsn_from a l) as [r es].
  cbn [fst snd lsum]. intros [X1 [X2 [X3 [X4 X5]]]].
  split; [lra|]. split; [exact X2|]. split; [exact X3|].
  split; constructor; [exact Fe | exact X4 | exact He0 | exact X5].
Qed.

(* The cascade of the heads gives numbers of F that are <= 0. *)
Lemma casc_np : forall j b n prev, format b -> n - prev <= - b ->
  Forall format (casc b n prev j) /\ Forall nonpos (casc b n prev j).
Proof.
induction j as [|j IH]; intros b n prev Fb H; [split; constructor|].
cbn [UpkDefs.casc].
set (n' := Upward2RealSum.sub_up emin prec n prev).
assert (K : n' <= - b).
{ unfold n', Upward2RealSum.sub_up. apply RUleast; [now apply generic_format_opp | exact H]. }
set (c := Upward2RealSum.add_up emin prec b n').
assert (Kc : b + n' <= c) by (unfold c, Upward2RealSum.add_up; apply RUge).
assert (Kc0 : c <= 0) by (unfold c, Upward2RealSum.add_up; apply RUnp; lra).
destruct (IH b n' c Fb ltac:(lra)) as [F N].
split; constructor.
- unfold c, Upward2RealSum.add_up. apply RUf.
- exact F.
- exact Kc0.
- exact N.
Qed.

Theorem heads_np : forall x0 y0 m, format x0 -> format y0 ->
  Forall format (snd (heads x0 y0 m)) /\ Forall nonpos (snd (heads x0 y0 m)).
Proof.
intros x0 y0 m F0 G0. unfold UpkDefs.heads.
destruct (two_sum x0 y0) as [s c1] eqn:E.
destruct (Upward2RealSum.two_sum_spec emin prec x0 y0 s c1 F0 G0 E) as [Hs Hc].
assert (Fs : format s) by (rewrite Hs; apply RUf).
assert (Fc : format c1) by (rewrite Hc; apply RUf).
assert (Nc : c1 <= 0).
{ generalize (Upward2RealSum.two_sum_normalized emin prec x0 y0 G0). rewrite E.
  intros H. exact (unorm_np s c1 Fs H). }
assert (U : x0 + y0 <= s + c1).
{ generalize (Upward2RealSum.two_sum_upper emin prec x0 y0). rewrite E.
  unfold Upward2RealSum.upper_pair. intros H; exact H. }
cbv beta iota zeta.
destruct m as [|[|m]].
- cbn [snd]. split; constructor; [exact Fc | constructor | exact Nc | constructor].
- cbn [snd]. split; constructor; [exact Fc | constructor | exact Nc | constructor].
- cbn [snd]. destruct (Rle_bool_spec (Rabs y0) (Rabs x0)) as [B|B].
  + assert (Es : s = Upward2RealSum.add_up emin prec x0 y0) by exact Hs.
    assert (K : Upward2RealSum.sub_up emin prec x0 s - c1 <= - y0).
    { rewrite Es at 1. rewrite (Upward2RealSum.sub_up_exact emin prec x0 y0 F0 G0 B).
      rewrite <- Es. lra. }
    destruct (casc_np (S m) y0 _ c1 G0 K) as [F N].
    split; constructor; [exact Fc | exact F | exact Nc | exact N].
  + assert (Es : s = Upward2RealSum.add_up emin prec y0 x0).
    { rewrite Hs. unfold Upward2RealSum.add_up. f_equal. ring. }
    assert (K : Upward2RealSum.sub_up emin prec y0 s - c1 <= - x0).
    { rewrite Es at 1. rewrite (Upward2RealSum.sub_up_exact emin prec y0 x0 G0 F0 ltac:(lra)).
      rewrite <- Es. lra. }
    destruct (casc_np (S m) x0 _ c1 F0 K) as [F N].
    split; constructor; [exact Fc | exact F | exact Nc | exact N].
Qed.

Lemma zipw_len' : forall (f : R -> R -> R * R) a b, length a = length b ->
  length (zipw f a b) = length a.
Proof.
induction a as [|x a IH]; intros [|y b] H; cbn [length UpkDefs.zipw] in *; try lia.
now rewrite IH by lia.
Qed.

Definition pair_np (p : R * R) : Prop :=
  format (fst p) /\ format (snd p) /\ fst p <= 0 /\ snd p <= 0.

Lemma zipw_exact : forall xs ys, length xs = length ys ->
  Forall format xs -> Forall format ys -> Forall nonpos xs -> Forall nonpos ys ->
  lsum (map psum (zipw two_sum_nonpos xs ys)) = lsum xs + lsum ys /\
  Forall pair_np (zipw two_sum_nonpos xs ys).
Proof.
induction xs as [|x xs IH]; intros [|y ys] Hl Fx Fy Nx Ny; cbn [length] in Hl; try lia.
- cbn [UpkDefs.zipw map lsum]. split; [ring | constructor].
- assert (Fx0 := Forall_inv Fx). assert (Fy0 := Forall_inv Fy).
  assert (Nx0 : x <= 0) by exact (Forall_inv Nx). assert (Ny0 : y <= 0) by exact (Forall_inv Ny).
  destruct (IH ys ltac:(lia) (Forall_inv_tail Fx) (Forall_inv_tail Fy) (Forall_inv_tail Nx)
              (Forall_inv_tail Ny)) as [Sx Px].
  cbn [UpkDefs.zipw map lsum]. rewrite Sx.
  generalize (Upward2RealSum.two_sum_nonpos_exact emin prec x y Fx0 Fy0 Nx0 Ny0)
    (Upward2RealSum.two_sum_nonpos_fst emin prec x y)
    (Upward2RealSum.two_sum_nonpos_format emin prec x y)
    (Upward2RealSum.two_sum_nonpos_normalized emin prec x y Fx0 Fy0).
  destruct (two_sum_nonpos x y) as [s e]. unfold psum. cbn [fst snd].
  intros X1 X2 [X3 X4] X5.
  assert (Hs : s <= 0) by (rewrite X2; apply RUnp; lra).
  split; [lra|]. constructor; [|exact Px].
  split; [exact X3|]. split; [exact X4|]. split; [exact Hs | exact (unorm_np _ _ X3 X5)].
Qed.

Lemma gather_nil : forall m ps eprev carries,
  gather m [] ps eprev carries = [rusum_left (eprev ++ carries)].
Proof. reflexivity. Qed.

Lemma gather_S : forall m c cs s e ps eprev carries,
  gather (S m) (c :: cs) ((s, e) :: ps) eprev carries =
  let '(t, errs) := tsn_from c (s :: eprev ++ carries) in t :: gather m cs ps [e] errs.
Proof. reflexivity. Qed.

Lemma gather_exact : forall cs ps m eprev carries, length cs = length ps -> (length cs <= m)%nat ->
  Forall format cs -> Forall nonpos cs -> Forall pair_np ps ->
  Forall format eprev -> Forall nonpos eprev -> Forall format carries -> Forall nonpos carries ->
  exists ts L, gather m cs ps eprev carries = ts ++ [rusum_left L] /\ length ts = length cs /\
    lsum ts + lsum L = lsum cs + lsum (map psum ps) + lsum eprev + lsum carries /\
    Forall format ts /\ Forall nonpos ts /\ Forall format L /\ Forall nonpos L.
Proof.
induction cs as [|c cs IH]; intros ps m eprev carries Hl Hm Fc Nc Pp Fe Ne Fk Nk.
- exists [], (eprev ++ carries). rewrite gather_nil. split; [reflexivity|].
  split; [reflexivity|]. split.
  { destruct ps as [|p ps]; [|cbn [length] in Hl; lia].
    rewrite lsum_app'. cbn [map lsum app]. ring. }
  split; [constructor|]. split; [constructor|].
  split; apply Forall_app; split; assumption.
- destruct ps as [|[s e] ps]; [cbn [length] in Hl; lia|].
  destruct m as [|m]; [cbn [length] in Hm; lia|].
  assert (Fc0 := Forall_inv Fc). assert (Nc0 : c <= 0) by exact (Forall_inv Nc).
  destruct (Forall_inv Pp) as [Fs [Fe0 [Ns Ne0]]]. cbn [fst snd] in Fs, Fe0, Ns, Ne0.
  assert (Fl : Forall format (s :: eprev ++ carries))
    by (constructor; [exact Fs | apply Forall_app; split; assumption]).
  assert (Nl : Forall nonpos (s :: eprev ++ carries))
    by (constructor; [exact Ns | apply Forall_app; split; assumption]).
  rewrite gather_S.
  generalize (tsn_exact (s :: eprev ++ carries) c Fc0 Nc0 Fl Nl).
  destruct (tsn_from c (s :: eprev ++ carries)) as [t errs]. cbn [fst snd].
  intros [X1 [X2 [X3 [X4 X5]]]].
  destruct (IH ps m [e] errs ltac:(cbn [length] in Hl; lia) ltac:(cbn [length] in Hm; lia)
              (Forall_inv_tail Fc) (Forall_inv_tail Nc) (Forall_inv_tail Pp)
              ltac:(constructor; [exact Fe0 | constructor]) ltac:(constructor; [exact Ne0 | constructor])
              X4 X5) as [ts [L [G [Lt [Sg [Ft [Nt [FL NL]]]]]]]].
  exists (t :: ts), L. rewrite G. split; [reflexivity|]. split; [cbn [length]; lia|].
  split.
  { change (lsum (map psum ((s, e) :: ps))) with (s + e + lsum (map psum ps)).
    cbn [lsum] in *. rewrite lsum_app' in X1. lra. }
  split; [constructor; assumption|]. split; [constructor; assumption|]. split; assumption.
Qed.

(* The levels of add_k: with m >= k - 1 every level but the bottom one is gathered exactly, under
   any cancellation. The limbs t_1 .. t_(k-1) and the bottom level's terms L sum exactly to the
   cascade's terms plus the operands' tails; the network's only rounding in the levels is
   rusum_left L. *)
Theorem levels_exact : forall m x0 xs y0 ys, length xs = length ys -> (1 <= length xs)%nat ->
  (length xs <= m)%nat -> format x0 -> format y0 ->
  Forall format xs -> Forall format ys -> Forall nonpos xs -> Forall nonpos ys ->
  exists ts L, gather m (snd (heads x0 y0 (length xs))) (zipw two_sum_nonpos xs ys) [] [] =
      ts ++ [rusum_left L] /\ length ts = length xs /\
    lsum ts + lsum L = lsum (snd (heads x0 y0 (length xs))) + lsum xs + lsum ys /\
    Forall format ts /\ Forall nonpos ts /\ Forall format L /\ Forall nonpos L.
Proof.
intros m x0 xs y0 ys Hl H1 Hm F0 G0 Fx Fy Nx Ny.
destruct (heads_np x0 y0 (length xs) F0 G0) as [Fc Nc].
assert (Lc : length (snd (heads x0 y0 (length xs))) = length xs) by (now apply (heads_len emin prec)).
destruct (zipw_exact xs ys Hl Fx Fy Nx Ny) as [Sz Pz].
assert (Lz : length (zipw two_sum_nonpos xs ys) = length xs) by (now apply zipw_len').
destruct (gather_exact (snd (heads x0 y0 (length xs))) (zipw two_sum_nonpos xs ys) m [] []
            ltac:(lia) ltac:(lia) Fc Nc Pz ltac:(constructor) ltac:(constructor) ltac:(constructor)
            ltac:(constructor)) as [ts [L [G [Lt [E [Ft [Nt [FL NL]]]]]]]].
exists ts, L. split; [exact G|]. split; [lia|]. split.
{ rewrite E, Sz. cbn [lsum]. ring. }
repeat split; assumption.
Qed.

End Passes.
