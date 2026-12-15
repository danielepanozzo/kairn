(* Part of the proof of the four-limb sum add_4_4 (Add44.v), from step E3 of experiments/expansion4
   (README.md, where the method is described).

   Facts about rounding to nearest (ties to even, the format FLT emin prec with gradual underflow) in the
   integer form the clauses of AbsClauses.v use: for format numbers a, b, the exact sum c = a + b, its
   rounding s = RN(c) and the error e = c - s; the conditions under which RN(u + w) = u; and the facts
   of a normalized pair x0 = RN(x0 + x1) of an input. "Inexact" below is the hypothesis
   Ine : aZ tc = 0 /\ aM tc - aV tc >= prec + 1 (c has more than prec significant bits).

   The proofs rest on a few tools proved first: the attributes of a number read back as bounds
   (section Att), and two facts on the rounding itself: rnd_at (if x lies within half a unit of the
   grid 2^k of its exponent from a multiple u of 2^k, strictly or at a tie with u even, then RN(x) = u)
   and rnd_even (a midpoint rounds to an even multiple). The statements of the section are generalized
   over every section variable ("Proof using All"), the form in which they were first stated. *)
From Stdlib Require Import Reals ZArith Lia Lra.
From Flocq Require Import Core.
From Kairn.Gen Require Import Model Statements.
From Kairn Require Import Add44Net Add44Gate5 Add44Gate10 AbsAttr AbsFacts1.
Open Scope R_scope.

(** * Tools on powers of two, multiples and valuations *)

(* Powers of two: positive, doubling with the exponent, monotone and injective in it. *)
Lemma bp_gt0 : forall e, 0 < bp e.
Proof. intros e. apply bpow_gt_0. Qed.

Lemma bp_succ : forall e, bp (e + 1) = 2 * bp e.
Proof. intros e. rewrite bpow_plus. change (bp 1) with 2. ring. Qed.

Lemma bp_pred : forall e, bp e = 2 * bp (e - 1).
Proof. intros e. rewrite <- bp_succ. f_equal. ring. Qed.

Lemma bp_mono : forall e f, (e <= f)%Z -> bp e <= bp f.
Proof. intros e f H. now apply bpow_le. Qed.

Lemma bp_smono : forall e f, (e < f)%Z -> bp e < bp f.
Proof. intros e f H. now apply bpow_lt. Qed.

Lemma bp_inj_le : forall e f, bp e <= bp f -> (e <= f)%Z.
Proof. intros e f H. now apply (le_bpow radix2). Qed.

Lemma bp_inj_lt : forall e f, bp e < bp f -> (e < f)%Z.
Proof. intros e f H. now apply (lt_bpow radix2). Qed.

(* 2^k 2^-k = 1 and 2^(k-1) 2^-k = 1/2, to scale by the grid 2^k. *)
Lemma bp_one : forall k, bp k * bp (- k) = 1.
Proof. intros k. rewrite <- bpow_plus, Z.add_opp_diag_r. reflexivity. Qed.

Lemma bp_half : forall k, bp (k - 1) * bp (- k) = / 2.
Proof. intros k. rewrite <- bpow_plus. replace (k - 1 + - k)%Z with (-1)%Z by ring. reflexivity. Qed.

Ltac rcase := repeat match goal with |- context [Rcase_abs ?t] => destruct (Rcase_abs t) end.

(* The absolute value of a sum or a difference, by the signs. *)
Lemma abs_tri_low : forall x y, Rabs x - Rabs y <= Rabs (x + y).
Proof. intros x y. unfold Rabs. rcase; lra. Qed.

Lemma abs_same : forall x y, (0 < x /\ 0 < y) \/ (x < 0 /\ y < 0) -> Rabs (x + y) = Rabs x + Rabs y.
Proof. intros x y S. unfold Rabs. rcase; lra. Qed.

Lemma abs_diff : forall x y, (0 < x /\ y < 0) \/ (x < 0 /\ 0 < y) -> Rabs y <= Rabs x ->
  Rabs (x + y) = Rabs x - Rabs y.
Proof. intros x y S. unfold Rabs. rcase; intros; lra. Qed.

Lemma abs_sub_le : forall x y, (0 < x /\ 0 < y) \/ (x < 0 /\ y < 0) -> Rabs x <= Rabs y ->
  Rabs (x - y) = Rabs y - Rabs x.
Proof. intros x y S. unfold Rabs. rcase; intros; lra. Qed.

(* Multiples of 2^k: a multiple of 2^k is one of 2^j for j <= k; closed under +, -, opposite and
   absolute value; 2^j is a multiple of 2^k for k <= j. *)
Lemma mult_lower : forall j k x, (j <= k)%Z -> mult k x -> mult j x.
Proof. intros j k x H M. exact (multk_le j k x H M). Qed.

Lemma mult_plus : forall k x y, mult k x -> mult k y -> mult k (x + y).
Proof. intros k x y [n Hn] [m Hm]. exists (n + m)%Z. rewrite Hn, Hm, plus_IZR. ring. Qed.

Lemma mult_opp : forall k x, mult k x -> mult k (- x).
Proof. intros k x [n Hn]. exists (- n)%Z. rewrite Hn, opp_IZR. ring. Qed.

Lemma mult_minus : forall k x y, mult k x -> mult k y -> mult k (x - y).
Proof. intros k x y Mx My. unfold Rminus. apply mult_plus; [exact Mx | now apply mult_opp]. Qed.

Lemma mult_abs : forall k x, mult k x -> mult k (Rabs x).
Proof. intros k x M. unfold Rabs. destruct (Rcase_abs x); [now apply mult_opp | exact M]. Qed.

Lemma mult_bp : forall k j, (k <= j)%Z -> mult k (bp j).
Proof.
intros k j H. exists (Zpower radix2 (j - k)). rewrite IZR_Zpower by lia.
rewrite <- bpow_plus. f_equal. ring.
Qed.

Lemma mult_0 : forall k, mult k 0.
Proof. intros k. exists 0%Z. simpl. ring. Qed.

(* A nonzero multiple of 2^k is at least 2^k in magnitude. *)
Lemma mult_ge : forall k x, mult k x -> x <> 0 -> bp k <= Rabs x.
Proof. intros k x M H. exact (multk_abs_ge k x M H). Qed.

(* A valuation is defined for nonzero numbers only (0 is a multiple of every 2^k). *)
Lemma isval_nz : forall x v, isval x v -> x <> 0.
Proof. intros x v [_ H] Z. apply H. rewrite Z. apply mult_0. Qed.

(* The valuation is the largest k with x a multiple of 2^k. *)
Lemma isval_ge : forall j x v, mult j x -> isval x v -> (j <= v)%Z.
Proof.
intros j x v M [_ H]. destruct (Z_le_gt_dec j v) as [L|L]; [exact L|].
exfalso. apply H. apply (mult_lower _ j); [lia | exact M].
Qed.

(* Hence it is unique. *)
Lemma isval_unique : forall x v w, isval x v -> isval x w -> v = w.
Proof.
intros x v w Hv Hw. pose proof (isval_ge v x w (proj1 Hv) Hw).
pose proof (isval_ge w x v (proj1 Hw) Hv). lia.
Qed.

(* Adding a multiple of 2^(v+1) keeps the valuation v. *)
Lemma isval_plus : forall x y v, isval x v -> mult (v + 1) y -> isval (x + y) v.
Proof.
intros x y v [Mx Nx] My. split.
- apply mult_plus; [exact Mx|]. apply (mult_lower _ (v + 1)); [lia | exact My].
- intros M. apply Nx. replace x with ((x + y) - y) by ring. now apply mult_minus.
Qed.

(* The valuation does not depend on the sign. *)
Lemma isval_opp : forall x v, isval x v -> isval (- x) v.
Proof.
intros x v [M N]. split; [now apply mult_opp|].
intros H. apply N. replace x with (- - x) by ring. now apply mult_opp.
Qed.

Lemma isval_abs_inv : forall x v, isval (Rabs x) v -> isval x v.
Proof.
intros x v H. unfold Rabs in H. destruct (Rcase_abs x); [|exact H].
replace x with (- - x) by ring. now apply isval_opp.
Qed.

(* +-2^j has valuation j. *)
Lemma isval_pow : forall x j, Rabs x = bp j -> isval x j.
Proof.
intros x j H. apply isval_abs_inv. rewrite H. split; [apply mult_bp; lia|].
intros M. assert (G : bp (j + 1) <= Rabs (bp j)) by (apply mult_ge; [exact M | apply Rgt_not_eq, bp_gt0]).
rewrite Rabs_pos_eq in G by (apply Rlt_le, bp_gt0).
assert (bp j < bp (j + 1)) by (apply bp_smono; lia). lra.
Qed.

(** * The attributes of a number read back as bounds *)

Section Att.
Variables (x : R) (t : att).
Hypothesis Hx : att_ok x t.

(* Z and S read back: Z = 1 iff x = 0, S = 1 iff x > 0. *)
Lemma att_Z1 : aZ t = 1%Z -> x = 0.
Proof. intros H. destruct Hx as [[[E _]|[_ E]] _]; [exact E | exfalso; lia]. Qed.

Lemma att_Z0 : aZ t = 0%Z -> x <> 0.
Proof. intros H. destruct Hx as [[[_ E]|[E _]] _]; [exfalso; lia | exact E]. Qed.

Lemma att_zero : x = 0 -> aZ t = 1%Z.
Proof. intros H. destruct Hx as [[[_ E]|[E _]] _]; [exact E | contradiction]. Qed.

Lemma att_nz : x <> 0 -> aZ t = 0%Z.
Proof. intros H. destruct Hx as [[[E _]|[_ E]] _]; [contradiction | exact E]. Qed.

Lemma att_S_pos : 0 < x -> aS t = 1%Z.
Proof. intros H. destruct Hx as [_ [[[_ E]|[L _]] _]]; [exact E | exfalso; lra]. Qed.

Lemma att_S_neg : x < 0 -> aS t = 0%Z.
Proof. intros H. destruct Hx as [_ [[[L _]|[_ E]] _]]; [exfalso; lra | exact E]. Qed.

Lemma att_sgn : x <> 0 -> (0 < x /\ aS t = 1%Z) \/ (x < 0 /\ aS t = 0%Z).
Proof.
intros H. destruct (Rtotal_order x 0) as [L|[E|G]].
- right. split; [exact L | now apply att_S_neg].
- contradiction.
- left. split; [exact G | now apply att_S_pos].
Qed.

(* M, V, N, H of a nonzero x, as given by att_ok: 2^(M-1) <= |x| < 2^M, the valuation V,
   2^N <= 2^M - |x| < 2^(N+1), and H in {M - 1, M}. *)
Lemma att_M : x <> 0 -> aM t = mag radix2 x.
Proof. intros H. destruct Hx as [_ [_ K]]. now destruct (K H) as [E _]. Qed.

Lemma att_Mb : x <> 0 -> bp (aM t - 1) <= Rabs x < bp (aM t).
Proof. intros H. rewrite (att_M H). split; [now apply bpow_mag_le | apply bpow_mag_gt]. Qed.

Lemma att_V : x <> 0 -> isval x (aV t).
Proof. intros H. destruct Hx as [_ [_ K]]. now destruct (K H) as [_ [E _]]. Qed.

Lemma att_N : x <> 0 -> bp (aN t) <= bp (aM t) - Rabs x < bp (aN t + 1).
Proof. intros H. destruct Hx as [_ [_ K]]. now destruct (K H) as [_ [_ [E _]]]. Qed.

Lemma att_HM : x <> 0 -> (aM t - 1 <= aH t <= aM t)%Z.
Proof.
intros H. destruct Hx as [_ [_ K]].
destruct (K H) as [_ [_ [_ [[_ [E _]]|[[_ E] _]]]]]; lia.
Qed.

(* x is a nonzero multiple of 2^V below 2^M: V <= M - 1. *)
Lemma att_VM : x <> 0 -> (aV t <= aM t - 1)%Z.
Proof.
intros H. destruct (att_V H) as [M _]. pose proof (mult_ge _ _ M H). pose proof (att_Mb H).
assert (L : bp (aV t) < bp (aM t)) by lra. apply bp_inj_lt in L. lia.
Qed.

(* V = M - 1: x is a multiple of 2^(M-1) in [2^(M-1), 2^M), so +-2^(M-1). *)
Lemma att_pow : x <> 0 -> (aM t - aV t <= 1)%Z -> Rabs x = bp (aM t - 1).
Proof.
intros H Hv. assert (E : aV t = (aM t - 1)%Z) by (pose proof (att_VM H); lia).
destruct (att_V H) as [[n Hn] _]. rewrite E in Hn. pose proof (att_Mb H) as [B1 B2].
pose proof (bp_pred (aM t)) as E2.
assert (PB : 0 < bp (aM t - 1)) by apply bp_gt0.
rewrite Hn, Rabs_mult, (Rabs_pos_eq (bp (aM t - 1))), <- abs_IZR in B1, B2 by lra.
rewrite Hn, Rabs_mult, (Rabs_pos_eq (bp (aM t - 1))), <- abs_IZR by lra.
assert (L1 : 1 <= IZR (Z.abs n)) by (apply Rmult_le_reg_r with (bp (aM t - 1)); lra).
assert (L2 : IZR (Z.abs n) < 2) by (apply Rmult_lt_reg_r with (bp (aM t - 1)); lra).
apply le_IZR in L1. apply lt_IZR in L2. replace (Z.abs n) with 1%Z by lia. ring.
Qed.

(* V < M - 1: x lies above 2^(M-1) by a positive multiple of 2^V, the excess has exponent L. *)
Lemma att_npow : x <> 0 -> (aM t - aV t >= 2)%Z ->
  bp (aM t - 1) + bp (aV t) <= Rabs x /\ bp (aL t - 1) <= Rabs x - bp (aM t - 1) < bp (aL t) /\
  aH t = aM t.
Proof.
intros H Hv. pose proof (att_V H) as [M _]. destruct Hx as [_ [_ K]].
destruct (K H) as [_ [_ [_ [[E _]|[[_ E2] E3]]]]]; [lia|].
split; [|split; [exact E3 | exact E2]].
assert (P : 0 < Rabs x - bp (aM t - 1)) by (pose proof (bp_gt0 (aL t - 1)); lra).
assert (M' : mult (aV t) (Rabs x - bp (aM t - 1))).
{ apply mult_minus; [now apply mult_abs | apply mult_bp; lia]. }
pose proof (mult_ge _ _ M' (Rgt_not_eq _ _ P)) as G. rewrite Rabs_pos_eq in G by lra. lra.
Qed.

(* q = 2^M - |x| is a positive multiple of 2^V. *)
Lemma att_q : x <> 0 -> bp (aV t) <= bp (aM t) - Rabs x.
Proof.
intros H. pose proof (att_Mb H). destruct (att_V H) as [M _]. pose proof (att_VM H).
assert (M' : mult (aV t) (bp (aM t) - Rabs x)) by (apply mult_minus; [apply mult_bp; lia | now apply mult_abs]).
assert (P : 0 < bp (aM t) - Rabs x) by lra.
pose proof (mult_ge _ _ M' (Rgt_not_eq _ _ P)) as G. rewrite Rabs_pos_eq in G by lra. exact G.
Qed.

(* H is the least h with |x| <= 2^h. *)
Lemma att_H : x <> 0 -> Rabs x <= bp (aH t) /\ (forall h, Rabs x <= bp h -> (aH t <= h)%Z).
Proof.
intros H. pose proof (att_Mb H) as [B1 B2]. pose proof (att_VM H).
destruct (Z_le_gt_dec (aM t - aV t) 1) as [P|P].
- pose proof (att_pow H P) as A. destruct Hx as [_ [_ K]].
  destruct (K H) as [_ [_ [_ [[_ [E _]]|[[E _] _]]]]]; [|lia].
  rewrite E, A. split; [lra|]. intros h Hh. now apply bp_inj_le.
- destruct (att_npow H ltac:(lia)) as [L [_ E]]. rewrite E. split; [lra|].
  intros h Hh. pose proof (bp_gt0 (aV t)).
  assert (C : bp (aM t - 1) < bp h) by lra. apply bp_inj_lt in C. lia.
Qed.

(* Conversely, bounds and valuations determine M and V; +-2^j has M = j + 1 and V = j. *)
Lemma att_mag : x <> 0 -> forall m, bp (m - 1) <= Rabs x < bp m -> aM t = m.
Proof. intros H m Hm. rewrite (att_M H). now apply mag_unique. Qed.

Lemma att_val : forall v, isval x v -> aV t = v.
Proof. intros v Hv. apply (isval_unique x); [apply att_V; exact (isval_nz _ _ Hv) | exact Hv]. Qed.

Lemma att_powv : forall j, Rabs x = bp j -> aM t = (j + 1)%Z /\ aV t = j.
Proof.
intros j Hj. assert (H : x <> 0).
{ intros Z. rewrite Z, Rabs_R0 in Hj. pose proof (bp_gt0 j). lra. }
split.
- apply att_mag; [exact H|]. rewrite Hj. replace (j + 1 - 1)%Z with j by ring.
  split; [lra | apply bp_smono; lia].
- apply att_val. now apply isval_pow.
Qed.

End Att.

(* At a half-integer j + 1/2, rounding to nearest even returns the even one of j and j + 1. *)
Lemma Znearest_half : forall j, Znearest tie_even (IZR j + / 2) = if Z.even j then j else (j + 1)%Z.
Proof.
intros j. unfold Znearest.
rewrite (Zfloor_imp j) by (rewrite plus_IZR; lra).
replace (IZR j + / 2 - IZR j) with (/ 2) by ring. rewrite Rcompare_Eq by reflexivity.
unfold tie_even. destruct (Z.even j); cbn [negb]; [reflexivity|].
apply Zceil_imp. replace (j + 1 - 1)%Z with j by ring. rewrite plus_IZR. lra.
Qed.

Ltac abs_sign x := first [rewrite (Rabs_pos_eq x) by lra | rewrite (Rabs_left x) by lra].

Section Rounding.
Variable emin prec : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.
Hypothesis Hp3 : (3 <= prec)%Z.

Notation fexp := (FLT_exp emin prec).
Notation format := (generic_format radix2 fexp).
Notation rnd := (round radix2 fexp (Znearest tie_even)).

(** * Tools on the format and on the rounding *)

(* RN fixes the numbers of the format; these are multiples of 2^cexp, hence of 2^emin, and a multiple
   of 2^k (k >= emin) below 2^(k+prec) is one; 2^e (e >= emin) is one. *)
Lemma rnd_id : forall x, format x -> rnd x = x.
Proof. intros x Fx. apply round_generic; auto with typeclass_instances. Qed.

Lemma fmt_rnd' : forall x, format (rnd x).
Proof. intros x. apply generic_format_round; auto with typeclass_instances. Qed.

Lemma fmt_k : forall x, format x -> mult (cexp radix2 fexp x) x.
Proof. intros x Fx. exact (multk_cexp emin prec x Fx). Qed.

Lemma fmt_emin : forall x, format x -> mult emin x.
Proof. intros x Fx. apply (mult_lower _ (cexp radix2 fexp x)); [unfold cexp, FLT_exp; lia | now apply fmt_k]. Qed.

Lemma fmt_of : forall k x, (emin <= k)%Z -> mult k x -> Rabs x <= bp (k + prec) -> format x.
Proof. intros k x Hk M B. exact (fmt_mult emin prec k x Hk M B). Qed.

Lemma fmt_bp : forall e, (emin <= e)%Z -> format (bp e).
Proof. intros e He. apply generic_format_bpow. unfold FLT_exp. lia. Qed.

(* A number of the format is a multiple of 2^max(M - prec, emin): its valuation is at least both. *)
Lemma fmt_att : forall x t, format x -> att_ok x t -> x <> 0 ->
  (emin <= aV t)%Z /\ (aM t - prec <= aV t)%Z.
Proof.
intros x t Fx Hx H. pose proof (isval_ge _ _ _ (fmt_k x Fx) (att_V x t Hx H)) as G.
unfold cexp, FLT_exp in G. rewrite <- (att_M x t Hx H) in G. lia.
Qed.

(* A number in [2^(m-1), 2^m), m - prec >= emin, has the grid 2^(m - prec). *)
Lemma cexp_atM : forall x m, (emin + prec <= m)%Z -> bp (m - 1) <= Rabs x < bp m ->
  cexp radix2 fexp x = (m - prec)%Z.
Proof. intros x m Hm Hb. unfold cexp, FLT_exp. rewrite (mag_unique radix2 x m Hb). lia. Qed.

(* x of the format, not a power of two, with M - prec >= emin: x is at least 2^(M-prec) from the ends
   of its binade [2^(M-1), 2^M], so x + y stays inside when |y| <= 2^(M-prec-1). *)
Lemma cexp_near : forall x t y, format x -> att_ok x t -> x <> 0 -> (aM t - aV t >= 2)%Z ->
  (emin <= aM t - prec)%Z -> Rabs y <= bp (aM t - prec - 1) ->
  cexp radix2 fexp (x + y) = (aM t - prec)%Z.
Proof.
intros x t y Fx Hx X0 P E Ly.
destruct (att_npow x t Hx X0 P) as [Lx _].
pose proof (att_q x t Hx X0) as Qx.
pose proof (fmt_att x t Fx Hx X0) as [_ V].
assert (Bk : bp (aM t - prec) <= bp (aV t)) by (apply bp_mono; lia).
pose proof (bp_pred (aM t - prec)) as B2. pose proof (bp_gt0 (aM t - prec - 1)).
pose proof (Rabs_triang x y). pose proof (abs_tri_low x y).
apply cexp_atM; [lia|]. split; lra.
Qed.

(* RN on the grid of the exponent k of x: if |x - u| is below half of 2^k, or equal to it with u an
   even multiple of 2^k, then RN(x) = u (the scaled mantissa of x rounds to that of u). *)
Lemma rnd_at : forall x u k, cexp radix2 fexp x = k -> mult k u ->
  (Rabs (x - u) < bp (k - 1) \/ (Rabs (x - u) = bp (k - 1) /\ mult (k + 1) u)) -> rnd x = u.
Proof.
intros x u k Hk [m Hm] H.
assert (Bk : 0 < bp (- k)) by apply bp_gt0.
assert (D : x * bp (- k) = IZR m + (x - u) * bp (- k)).
{ rewrite Hm. replace ((x - IZR m * bp k) * bp (- k)) with (x * bp (- k) - IZR m * (bp k * bp (- k))) by ring.
  rewrite bp_one. ring. }
unfold round, F2R, scaled_mantissa. cbn [Fnum Fexp]. rewrite Hk, Hm.
apply (f_equal (fun z => IZR z * bp k)).
destruct H as [H|[H M2]].
- apply Znearest_imp. rewrite D. replace (IZR m + (x - u) * bp (- k) - IZR m) with ((x - u) * bp (- k)) by ring.
  rewrite Rabs_mult, (Rabs_pos_eq (bp (- k))) by lra. rewrite <- (bp_half k).
  apply Rmult_lt_compat_r; assumption.
- destruct M2 as [m' Hm'].
  assert (Em : m = (2 * m')%Z).
  { apply eq_IZR. apply Rmult_eq_reg_r with (bp k); [|apply Rgt_not_eq, bp_gt0].
    rewrite <- Hm, Hm', mult_IZR, bp_succ. ring. }
  revert H. unfold Rabs. destruct (Rcase_abs (x - u)) as [L|L]; intros H.
  + (* x below u: the scaled mantissa is (m - 1) + 1/2, m even *)
    assert (D' : x * bp (- k) = IZR (m - 1) + / 2).
    { rewrite D, minus_IZR. replace (x - u) with (- bp (k - 1)) by lra.
      replace (- bp (k - 1) * bp (- k)) with (- (bp (k - 1) * bp (- k))) by ring. rewrite bp_half. field. }
    rewrite D', Znearest_half.
    assert (E : Z.even (m - 1) = false) by (rewrite Em, Z.even_sub, Z.even_mul; reflexivity).
    rewrite E. simpl. lia.
  + (* x above u: the scaled mantissa is m + 1/2, m even *)
    assert (D' : x * bp (- k) = IZR m + / 2).
    { rewrite D. replace (x - u) with (bp (k - 1)) by lra. rewrite bp_half. ring. }
    rewrite D', Znearest_half.
    assert (E : Z.even m = true) by (rewrite Em, Z.even_mul; reflexivity).
    rewrite E. reflexivity.
Qed.

(* A midpoint x = (2j + 1) 2^(k-1) of the grid 2^k rounds to the even one of j 2^k, (j + 1) 2^k. *)
Lemma rnd_even : forall x k, cexp radix2 fexp x = k -> isval x (k - 1) -> mult (k + 1) (rnd x).
Proof.
intros x k Hk [[n Hn] Nn].
destruct (Z.Even_or_Odd n) as [[j Hj]|[j Hj]].
{ exfalso. apply Nn. exists j. replace (k - 1 + 1)%Z with k by ring.
  rewrite Hn, Hj, mult_IZR, (bp_pred k). ring. }
assert (D : x * bp (- k) = IZR j + / 2).
{ rewrite Hn. replace (IZR n * bp (k - 1) * bp (- k)) with (IZR n * (bp (k - 1) * bp (- k))) by ring.
  rewrite bp_half, Hj, plus_IZR, mult_IZR. field. }
unfold round, F2R, scaled_mantissa. cbn [Fnum Fexp]. rewrite Hk, D, Znearest_half.
assert (Ev : forall z, Z.even z = true -> mult (k + 1) (IZR z * bp k)).
{ intros z Hz. apply Z.even_spec in Hz. destruct Hz as [y Hy]. exists y. rewrite Hy, mult_IZR, bp_succ. ring. }
destruct (Z.even j) eqn:E; apply Ev; simpl; [exact E|]. rewrite Z.even_add, E. reflexivity.
Qed.

(* Monotony: bounds by numbers of the format pass through RN. *)
Lemma rnd_abs_le : forall x y, format y -> Rabs x <= y -> Rabs (rnd x) <= y.
Proof. intros x y Fy H. apply abs_round_le_generic; auto with typeclass_instances. Qed.

Lemma rnd_abs_ge : forall x y, format y -> y <= Rabs x -> y <= Rabs (rnd x).
Proof. intros x y Fy H. apply abs_round_ge_generic; auto with typeclass_instances. Qed.

(* RN(x) is a nearest number of the format. *)
Lemma rnd_near : forall x g, format g -> Rabs (rnd x - x) <= Rabs (g - x).
Proof. intros x g Fg. destruct (round_N_pt radix2 fexp tie_even x) as [_ H]. now apply H. Qed.

(* The error is at most half an ulp. *)
Lemma rnd_err : forall x, x <> 0 -> Rabs (rnd x - x) <= bp (cexp radix2 fexp x - 1).
Proof.
intros x H. pose proof (error_le_half_ulp radix2 fexp tie_even x) as E.
rewrite ulp_neq_0 in E by exact H. rewrite (bp_pred (cexp radix2 fexp x)) in E. lra.
Qed.

(* RN keeps the sign (0 is a number of the format). *)
Lemma rnd_pos : forall x, 0 <= x -> 0 <= rnd x.
Proof. intros x H. apply round_ge_generic; auto with typeclass_instances. apply generic_format_0. Qed.

Lemma rnd_neg : forall x, x <= 0 -> rnd x <= 0.
Proof. intros x H. apply round_le_generic; auto with typeclass_instances. apply generic_format_0. Qed.

(** * Absorption: conditions under which RN(u + w) = u *)

(* With k = M_u - prec (u is normal here, as |w| >= 2^emin), every case gives |w| <= 2^(k-1), half the
   spacing 2^k of the numbers around u. If u is not a power of two, u + w stays in the binade of u and
   rounds to u: strictly in the cases 1, 2, 3, 6, and in the cases 4, 5 at a tie only, u being even
   (M_u - V_u <= prec - 1). If u = +-2^(M-1) and w has its sign, the same holds (u is even). If w has
   the other sign, only the cases 1 and 6 apply: |w| <= 2^(k-2), half the spacing in the binade
   below, and a tie goes to u = 2^prec 2^(k-1), even. *)
Lemma absorb_sound : forall u w tu tw, format u -> format w -> att_ok u tu -> att_ok w tw ->
  aZ tu = 0%Z -> aZ tw = 0%Z ->
  ((aM tw <= aM tu - prec - 2) \/
   (aM tw <= aM tu - prec - 1 /\ aM tu - aV tu >= 2) \/
   (aM tw <= aM tu - prec - 1 /\ aS tu = aS tw) \/
   (aH tw <= aM tu - prec - 1 /\ aM tu - aV tu <= prec - 1 /\ aM tu - aV tu >= 2) \/
   (aH tw <= aM tu - prec - 1 /\ aM tu - aV tu <= prec - 1 /\ aS tu = aS tw) \/
   (aH tw <= aM tu - prec - 2))%Z ->
  rnd (u + w) = u.
Proof using All.
intros u w tu tw Fu Fw Hu Hw Zu Zw Hcase.
assert (U0 : u <> 0) by now apply (att_Z0 u tu).
assert (W0 : w <> 0) by now apply (att_Z0 w tw).
pose proof (att_Mb u tu Hu U0) as Bu. pose proof (att_Mb w tw Hw W0) as Bw.
destruct (att_H w tw Hw W0) as [Hw1 _].
pose proof (att_HM w tw Hw W0) as HMw.
pose proof (fmt_att w tw Fw Hw W0) as [Ew _].
pose proof (att_VM w tw Hw W0) as VMw.
pose proof (att_VM u tu Hu U0) as VMu.
pose proof (fmt_att u tu Fu Hu U0) as [_ Pu].
destruct (att_V u tu Hu U0) as [Mu _].
assert (Lw : Rabs w <= bp (aM tu - prec - 1)) by (apply Rle_trans with (1 := Hw1); apply bp_mono; lia).
assert (Kmin : (emin + 1 <= aM tu - prec)%Z) by lia.
assert (Strict : (aM tw <= aM tu - prec - 1 \/ aH tw <= aM tu - prec - 2)%Z -> Rabs w < bp (aM tu - prec - 1)).
{ intros [C|C].
  - apply Rlt_le_trans with (1 := proj2 Bw). apply bp_mono. lia.
  - apply Rle_lt_trans with (1 := Hw1). apply bp_smono. lia. }
assert (Quarter : (aM tw <= aM tu - prec - 2 \/ aH tw <= aM tu - prec - 2)%Z -> Rabs w <= bp (aM tu - prec - 2)).
{ intros [C|C].
  - left. apply Rlt_le_trans with (1 := proj2 Bw). apply bp_mono. lia.
  - apply Rle_trans with (1 := Hw1). apply bp_mono. lia. }
destruct (Z_le_gt_dec (aM tu - aV tu) 1) as [Pw|NPw].
- (* u = +-2^(M-1) *)
  pose proof (att_pow u tu Hu U0 Pw) as Au.
  assert (Mu1 : mult (aM tu - 1) u) by (apply (mult_lower _ (aV tu)); [lia | exact Mu]).
  pose proof (bp_pred (aM tu)) as B2.
  assert (Bk : bp (aM tu - prec - 1) < bp (aM tu - 1)) by (apply bp_smono; lia).
  assert (Same : (0 < u /\ 0 < w) \/ (u < 0 /\ w < 0) -> rnd (u + w) = u).
  { intros S. assert (A : Rabs (u + w) = Rabs u + Rabs w) by now apply abs_same.
    assert (Ck : cexp radix2 fexp (u + w) = (aM tu - prec)%Z).
    { apply cexp_atM; [lia|]. rewrite A. pose proof (Rabs_pos w). lra. }
    apply (rnd_at _ _ _ Ck); [apply (mult_lower _ (aM tu - 1)); [lia | exact Mu1] |].
    replace (u + w - u) with w by ring.
    destruct (Rlt_or_le (Rabs w) (bp (aM tu - prec - 1))) as [L|L]; [now left | right].
    split; [lra | apply (mult_lower _ (aM tu - 1)); [lia | exact Mu1]]. }
  assert (Opp : (0 < u /\ w < 0) \/ (u < 0 /\ 0 < w) -> aS tu <> aS tw -> rnd (u + w) = u).
  { intros S NS.
    assert (Q : Rabs w <= bp (aM tu - prec - 2)) by (apply Quarter; lia).
    assert (B3 : bp (aM tu - prec - 2) <= bp (aM tu - 1 - 1)) by (apply bp_mono; lia).
    pose proof (bp_pred (aM tu - 1)) as B4. pose proof (bp_gt0 (aM tu - 1 - 1)).
    assert (A : Rabs (u + w) = Rabs u - Rabs w) by (apply abs_diff; [exact S | lra]).
    pose proof (Rabs_pos_lt w W0) as Pw0.
    assert (Ck : cexp radix2 fexp (u + w) = (aM tu - 1 - prec)%Z).
    { apply cexp_atM; [lia|]. rewrite A. split; lra. }
    apply (rnd_at _ _ _ Ck); [apply (mult_lower _ (aM tu - 1)); [lia | exact Mu1] |].
    replace (u + w - u) with w by ring. replace (aM tu - 1 - prec - 1)%Z with (aM tu - prec - 2)%Z by ring.
    destruct (Rlt_or_le (Rabs w) (bp (aM tu - prec - 2))) as [L|L]; [now left | right].
    split; [lra | apply (mult_lower _ (aM tu - 1)); [lia | exact Mu1]]. }
  destruct (att_sgn u tu Hu U0) as [[Su SSu]|[Su SSu]];
    destruct (att_sgn w tw Hw W0) as [[Sw SSw]|[Sw SSw]].
  + apply Same. left; split; assumption.
  + apply Opp; [left; split; assumption | lia].
  + apply Opp; [right; split; assumption | lia].
  + apply Same. right; split; assumption.
- (* u not a power of two *)
  assert (Ck : cexp radix2 fexp (u + w) = (aM tu - prec)%Z).
  { apply cexp_near with (t := tu); auto; lia. }
  apply (rnd_at _ _ _ Ck); [apply (mult_lower _ (aV tu)); [lia | exact Mu] |].
  replace (u + w - u) with w by ring.
  destruct (Rlt_or_le (Rabs w) (bp (aM tu - prec - 1))) as [L|L]; [now left | right].
  assert (NS : ~ (aM tw <= aM tu - prec - 1 \/ aH tw <= aM tu - prec - 2)%Z).
  { intros C. pose proof (Strict C). lra. }
  split; [lra | apply (mult_lower _ (aV tu)); [lia | exact Mu]].
Qed.

(** * The rounding of an exact sum *)

Section Gate.
Variables a b c s e : R.
Variables ta tb tc ts te : att.
Hypothesis Fa : format a.
Hypothesis Fb : format b.
Hypothesis Hc : c = a + b.
Hypothesis Hs : s = rnd c.
Hypothesis He : e = c - s.
Hypothesis Ha : att_ok a ta.
Hypothesis Hb : att_ok b tb.
Hypothesis Hcc : att_ok c tc.
Hypothesis Hss : att_ok s ts.
Hypothesis Hee : att_ok e te.

(* c is a multiple of 2^emin, and s is nonzero when c is (|c| >= 2^emin, a number of the format). *)
Lemma g_cmult : mult emin c.
Proof. rewrite Hc. apply mult_plus; now apply fmt_emin. Qed.

Lemma g_snz : c <> 0 -> s <> 0.
Proof.
intros C0. pose proof (mult_ge _ _ g_cmult C0) as G.
assert (L : bp emin <= Rabs s) by (rewrite Hs; apply rnd_abs_ge; [apply fmt_bp; lia | exact G]).
intros S. rewrite S, Rabs_R0 in L. pose proof (bp_gt0 emin). lra.
Qed.

(* RN(0) = 0. *)
Lemma rnd_zero : aZ tc = 1%Z -> aZ ts = 1%Z /\ aZ te = 1%Z.
Proof using All.
intros Z. pose proof (att_Z1 c tc Hcc Z) as C0.
assert (S0 : s = 0) by (rewrite Hs, C0; apply round_0; auto with typeclass_instances).
split; [now apply (att_zero s ts Hss) | apply (att_zero e te Hee); rewrite He, C0, S0; ring].
Qed.

(* At most prec significant bits, V >= emin: c is a number of the format. *)
Lemma rnd_exact : aZ tc = 0%Z -> (aM tc - aV tc <= prec)%Z -> s = c /\ e = 0.
Proof using All.
intros Z Hb'. pose proof (att_Z0 c tc Hcc Z) as C0.
pose proof (isval_ge _ _ _ g_cmult (att_V c tc Hcc C0)) as Ev.
assert (Fc : format c).
{ apply (fmt_of (aV tc)); [exact Ev | exact (proj1 (att_V c tc Hcc C0)) |].
  pose proof (att_Mb c tc Hcc C0). apply Rlt_le. apply Rlt_le_trans with (bp (aM tc)); [lra | apply bp_mono; lia]. }
assert (S : s = c) by (rewrite Hs; now apply rnd_id).
split; [exact S | rewrite He, S; ring].
Qed.

Section Inexact.
Hypothesis Ine : (aZ tc = 0 /\ aM tc - aV tc >= prec + 1)%Z.

(* The common facts of an inexact sum, with k = M_c - prec: c is normal, cexp c = k; 2^(M_c-1) <= |s|
   <= 2^M_c; s is a multiple of 2^k with the sign of c; |e| <= 2^(k-1); e has the valuation of c. *)
Lemma i_cnz : c <> 0.
Proof. apply (att_Z0 c tc Hcc). lia. Qed.

Lemma i_emin : (emin <= aV tc)%Z.
Proof. exact (isval_ge _ _ _ g_cmult (att_V c tc Hcc i_cnz)). Qed.

Lemma i_k : (emin + 1 <= aM tc - prec)%Z.
Proof. pose proof i_emin. lia. Qed.

Lemma i_cb : bp (aM tc - 1) <= Rabs c < bp (aM tc).
Proof. exact (att_Mb c tc Hcc i_cnz). Qed.

Lemma i_cexp : cexp radix2 fexp c = (aM tc - prec)%Z.
Proof. apply cexp_atM; [pose proof i_k; lia | exact i_cb]. Qed.

Lemma i_sge : bp (aM tc - 1) <= Rabs s.
Proof. rewrite Hs. apply rnd_abs_ge; [apply fmt_bp; pose proof i_k; lia | exact (proj1 i_cb)]. Qed.

Lemma i_sle : Rabs s <= bp (aM tc).
Proof. rewrite Hs. apply rnd_abs_le; [apply fmt_bp; pose proof i_k; lia | exact (Rlt_le _ _ (proj2 i_cb))]. Qed.

Lemma i_snz : s <> 0.
Proof. exact (g_snz i_cnz). Qed.

Lemma i_smult : mult (aM tc - prec) s.
Proof.
apply (mult_lower _ (cexp radix2 fexp s)); [|apply fmt_k; rewrite Hs; apply fmt_rnd'].
assert (L : (aM tc <= mag radix2 s)%Z) by (apply mag_ge_bpow; exact i_sge).
unfold cexp, FLT_exp. lia.
Qed.

Lemma i_err : Rabs e <= bp (aM tc - prec - 1).
Proof.
pose proof (rnd_err c i_cnz) as E. rewrite i_cexp, <- Hs in E.
rewrite He, <- Rabs_Ropp. replace (- (c - s)) with (s - c) by ring. exact E.
Qed.

Lemma i_Ve : isval e (aV tc).
Proof.
rewrite He. unfold Rminus. apply isval_plus; [exact (att_V c tc Hcc i_cnz)|].
apply mult_opp. apply (mult_lower _ (aM tc - prec)); [lia | exact i_smult].
Qed.

Lemma i_enz : e <> 0.
Proof. exact (isval_nz _ _ i_Ve). Qed.

Lemma i_sign : (0 < c /\ 0 < s) \/ (c < 0 /\ s < 0).
Proof.
pose proof i_snz as S0. destruct (Rtotal_order c 0) as [L|[E|G]].
- right. split; [exact L|]. assert (N : s <= 0) by (rewrite Hs; apply rnd_neg; lra).
  destruct (Rle_lt_or_eq_dec _ _ N) as [N'|N']; [exact N' | contradiction].
- exfalso. exact (i_cnz E).
- left. split; [exact G|]. assert (P : 0 <= s) by (rewrite Hs; apply rnd_pos; lra).
  destruct (Rle_lt_or_eq_dec _ _ P) as [P'|P']; [exact P' | exfalso; apply S0; symmetry; exact P'].
Qed.

Lemma i_Ms : (aM tc <= aM ts <= aM tc + 1)%Z.
Proof.
rewrite (att_M s ts Hss i_snz). split.
- apply mag_ge_bpow. exact i_sge.
- apply mag_le_bpow; [exact i_snz|]. apply Rle_lt_trans with (1 := i_sle). apply bp_smono. lia.
Qed.

Lemma i_top : (aM ts = aM tc + 1)%Z -> Rabs s = bp (aM tc).
Proof.
intros H. pose proof (att_Mb s ts Hss i_snz) as B. rewrite H in B.
replace (aM tc + 1 - 1)%Z with (aM tc) in B by ring. pose proof i_sle. lra.
Qed.

(* The common facts above, in the integer form. *)
Lemma rnd_inexact :
  (aZ ts = 0 /\ aZ te = 0 /\ aS ts = aS tc /\ aM tc <= aM ts <= aM tc + 1 /\ aV te = aV tc /\
   aM te <= aM tc - prec /\ aH te <= aM tc - prec - 1)%Z.
Proof using All.
pose proof i_cnz as C0. pose proof i_snz as S0. pose proof i_enz as E0.
split; [now apply (att_nz s ts Hss)|].
split; [now apply (att_nz e te Hee)|].
split.
{ destruct i_sign as [[P Q]|[P Q]].
  - rewrite (att_S_pos s ts Hss Q), (att_S_pos c tc Hcc P). reflexivity.
  - rewrite (att_S_neg s ts Hss Q), (att_S_neg c tc Hcc P). reflexivity. }
split; [exact i_Ms|].
split; [exact (att_val e te Hee _ i_Ve)|].
split.
- rewrite (att_M e te Hee E0). apply mag_le_bpow; [exact E0|].
  apply Rle_lt_trans with (1 := i_err). apply bp_smono. lia.
- destruct (att_H e te Hee E0) as [_ H]. apply H. exact i_err.
Qed.

(* s in the next binade: |c| < 2^M_c <= |s| <= 2^M_c, so s = +-2^M_c (a power of two), and the error
   has the other sign and magnitude q_c = 2^M_c - |c| <= 2^(k-1). *)
Lemma rnd_up : (aM ts >= aM tc + 1 ->
  aM ts - aV ts <= 1 /\ aN tc <= aM tc - prec - 1 /\ aM te = aN tc + 1 /\ aS te = 1 - aS tc)%Z.
Proof using All.
intros Up. pose proof i_cnz as C0. pose proof i_enz as E0. pose proof i_Ms as Ms.
assert (Ts : Rabs s = bp (aM tc)) by (apply i_top; lia).
pose proof (att_Mb c tc Hcc C0) as Bc. pose proof (att_N c tc Hcc C0) as Nc.
assert (Ae : Rabs e = bp (aM tc) - Rabs c).
{ rewrite He, (abs_sub_le c s i_sign) by lra. rewrite Ts. ring. }
destruct (att_powv s ts Hss (aM tc) Ts) as [Ms' Vs].
pose proof i_err as Er.
split; [lia|]. split; [apply bp_inj_le; lra|]. split.
- apply (att_mag e te Hee E0). replace (aN tc + 1 - 1)%Z with (aN tc) by ring. rewrite Ae. exact Nc.
- destruct i_sign as [[Pc Ps]|[Pc Ps]].
  + rewrite (Rabs_pos_eq c) in Bc by lra. rewrite (Rabs_pos_eq s) in Ts by lra.
    rewrite (att_S_neg e te Hee) by (rewrite He; lra). rewrite (att_S_pos c tc Hcc Pc). reflexivity.
  + rewrite (Rabs_left c) in Bc by lra. rewrite (Rabs_left s) in Ts by lra.
    rewrite (att_S_pos e te Hee) by (rewrite He; lra). rewrite (att_S_neg c tc Hcc Pc). reflexivity.
Qed.

(* A tie: c = (2j + 1) 2^(k-1), so |e| = 2^(k-1) exactly, and s is an even multiple of 2^k (or the
   power of two 2^M_c), so it has at most prec - 1 significant bits. *)
Lemma rnd_tie : (aV tc = aM tc - prec - 1 ->
  aM te = aM tc - prec /\ aM te - aV te <= 1 /\ aM ts - aV ts <= prec - 1)%Z.
Proof using All.
intros T. pose proof i_cnz as C0. pose proof i_enz as E0. pose proof i_Ms as Ms.
assert (Ae : Rabs e = bp (aM tc - prec - 1)).
{ apply Rle_antisym; [exact i_err|]. replace (aM tc - prec - 1)%Z with (aV tc) by lia.
  apply mult_ge; [exact (proj1 i_Ve) | exact E0]. }
destruct (att_powv e te Hee _ Ae) as [Me Ve].
split; [lia|]. split; [lia|].
assert (Ev : mult (aM tc - prec + 1) s).
{ rewrite Hs. apply rnd_even; [exact i_cexp|]. replace (aM tc - prec - 1)%Z with (aV tc) by lia.
  exact (att_V c tc Hcc C0). }
destruct (Z.eq_dec (aM ts) (aM tc + 1)) as [Up|Up].
- destruct (att_powv s ts Hss (aM tc) (i_top Up)) as [_ Vs]. lia.
- pose proof (isval_ge _ _ _ Ev (att_V s ts Hss i_snz)). lia.
Qed.

(* No tie: e has valuation V_c <= k - 2, so |e| = 2^(k-1) is excluded and |e| < 2^(k-1). *)
Lemma rnd_notie : (aV tc <= aM tc - prec - 2 -> aM te <= aM tc - prec - 1)%Z.
Proof using All.
intros T. pose proof i_enz as E0.
assert (Lt : Rabs e < bp (aM tc - prec - 1)).
{ destruct (Rle_lt_or_eq_dec _ _ i_err) as [L|L]; [exact L|]. exfalso.
  pose proof (att_val e te Hee _ (isval_pow e _ L)). pose proof (att_val e te Hee _ i_Ve). lia. }
rewrite (att_M e te Hee E0). apply mag_le_bpow; auto.
Qed.

(* c just above a power of two: r_c = |c| - 2^(M_c-1) < 2^L_c <= 2^(k-1), so s = +-2^(M_c-1)
   (strictly nearest) and e = c - s has the sign of c and magnitude r_c, of exponent L_c. *)
Lemma rnd_lowpow : (aM tc - aV tc >= 2 -> aL tc <= aM tc - prec - 1 ->
  aM ts - aV ts <= 1 /\ aM ts <= aM tc /\ aM te = aL tc /\ aS te = aS tc)%Z.
Proof using All.
intros NP HL. pose proof i_cnz as C0. pose proof i_enz as E0.
destruct (att_npow c tc Hcc C0 NP) as [_ [Lc _]].
assert (Rc : Rabs c - bp (aM tc - 1) < bp (aM tc - prec - 1)).
{ apply Rlt_le_trans with (1 := proj2 Lc). apply bp_mono. lia. }
pose proof (bp_gt0 (aL tc - 1)) as PL.
assert (K : (aM tc - prec <= aM tc - 1)%Z) by lia.
destruct (att_sgn c tc Hcc C0) as [[Pc Sc]|[Pc Sc]].
- rewrite (Rabs_pos_eq c) in Lc, Rc by lra.
  assert (S : s = bp (aM tc - 1)).
  { rewrite Hs. apply (rnd_at _ _ _ i_cexp); [apply mult_bp; exact K|].
    left. rewrite Rabs_pos_eq by lra. exact Rc. }
  assert (Ee : e = c - bp (aM tc - 1)) by (rewrite He, S; reflexivity).
  assert (As : Rabs s = bp (aM tc - 1)) by (rewrite S; apply Rabs_pos_eq, Rlt_le, bp_gt0).
  destruct (att_powv s ts Hss _ As) as [Ms Vs].
  split; [lia|]. split; [lia|]. split.
  + apply (att_mag e te Hee E0). rewrite Ee, Rabs_pos_eq by lra. exact Lc.
  + rewrite (att_S_pos e te Hee) by (rewrite Ee; lra). now rewrite Sc.
- rewrite (Rabs_left c) in Lc, Rc by lra.
  assert (S : s = - bp (aM tc - 1)).
  { rewrite Hs. apply (rnd_at _ _ _ i_cexp); [apply mult_opp, mult_bp; exact K|]. left.
    replace (c - - bp (aM tc - 1)) with (c + bp (aM tc - 1)) by ring. rewrite Rabs_left by lra. lra. }
  assert (Ee : e = c + bp (aM tc - 1)) by (rewrite He, S; ring).
  assert (As : Rabs s = bp (aM tc - 1)) by (rewrite S, Rabs_Ropp; apply Rabs_pos_eq, Rlt_le, bp_gt0).
  destruct (att_powv s ts Hss _ As) as [Ms Vs].
  split; [lia|]. split; [lia|]. split.
  + apply (att_mag e te Hee E0). rewrite Ee, Rabs_left by lra.
    replace (- (c + bp (aM tc - 1))) with (- c - bp (aM tc - 1)) by ring. exact Lc.
  + rewrite (att_S_neg e te Hee) by (rewrite Ee; lra). now rewrite Sc.
Qed.

(* s = +-2^(M_c-1) in the binade of c: then r_c = |c| - |s| <= |e| <= 2^(k-1), and 2^(L_c-1) <= r_c
   (c is not a power of two, having more than prec bits). *)
Lemma rnd_pow_L : (aM ts <= aM tc -> aM ts - aV ts <= 1 -> aL tc <= aM tc - prec)%Z.
Proof using All.
intros M1 P1. pose proof i_cnz as C0. pose proof i_Ms as Ms.
assert (Es : Rabs s = bp (aM tc - 1)).
{ pose proof (att_pow s ts Hss i_snz P1) as A. replace (aM ts) with (aM tc) in A by lia. exact A. }
destruct (att_npow c tc Hcc C0 ltac:(lia)) as [_ [Lc _]].
assert (Tr : Rabs c - Rabs s <= Rabs e) by (rewrite He; apply Rabs_triang_inv).
pose proof i_err as Er.
assert (L : bp (aL tc - 1) <= bp (aM tc - prec - 1)) by lra. apply bp_inj_le in L. lia.
Qed.

(* q_s = 2^M_c - |s| <= q_c + |e| < 2^(N_c+1) + 2^(k-1), less than 2^(N_c+2) or than 2^k. *)
Lemma rnd_N2 : (aM ts <= aM tc -> aN ts <= aN tc + 1 \/ aN ts <= aM tc - prec)%Z.
Proof using All.
intros M1. pose proof i_cnz as C0. pose proof i_snz as S0. pose proof i_Ms as Ms.
assert (EM : aM ts = aM tc) by lia.
pose proof (att_N s ts Hss S0) as Ns. rewrite EM in Ns.
pose proof (att_N c tc Hcc C0) as Nc.
assert (Tr : Rabs c - Rabs e <= Rabs s).
{ replace s with (c - e) by (rewrite He; ring). apply Rabs_triang_inv. }
pose proof i_err as Er.
destruct (Z_le_gt_dec (aN tc + 1) (aM tc - prec - 1)) as [A|A].
- right. assert (bp (aN tc + 1) <= bp (aM tc - prec - 1)) by (apply bp_mono; lia).
  assert (L : bp (aN ts) < bp (aM tc - prec)) by (rewrite (bp_pred (aM tc - prec)); lra).
  apply bp_inj_lt in L. lia.
- left. assert (bp (aM tc - prec - 1) <= bp (aN tc + 1)) by (apply bp_mono; lia).
  assert (L : bp (aN ts) < bp (aN tc + 1 + 1)) by (rewrite bp_succ; lra).
  apply bp_inj_lt in L. lia.
Qed.

(* r_s = |s| - 2^(M_c-1) <= r_c + |e| < 2^L_c + 2^(k-1), less than 2^(L_c+1) or than 2^k. *)
Lemma rnd_L2 : (aM ts <= aM tc -> aM ts - aV ts >= 2 -> aL ts <= aL tc + 1 \/ aL ts <= aM tc - prec)%Z.
Proof using All.
intros M1 P2. pose proof i_cnz as C0. pose proof i_snz as S0. pose proof i_Ms as Ms.
assert (EM : aM ts = aM tc) by lia.
destruct (att_npow s ts Hss S0 P2) as [_ [Ls _]]. rewrite EM in Ls.
destruct (att_npow c tc Hcc C0 ltac:(lia)) as [_ [Lc _]].
assert (Tr : Rabs s <= Rabs c + Rabs e).
{ replace s with (c + - e) by (rewrite He; ring). rewrite <- (Rabs_Ropp e). apply Rabs_triang. }
pose proof i_err as Er.
destruct (Z_le_gt_dec (aL tc) (aM tc - prec - 1)) as [A|A].
- right. assert (bp (aL tc) <= bp (aM tc - prec - 1)) by (apply bp_mono; lia).
  assert (L : bp (aL ts - 1) < bp (aM tc - prec)) by (rewrite (bp_pred (aM tc - prec)); lra).
  apply bp_inj_lt in L. lia.
- left. assert (bp (aM tc - prec - 1) <= bp (aL tc)) by (apply bp_mono; lia).
  assert (L : bp (aL ts - 1) < bp (aL tc + 1)) by (rewrite bp_succ; lra).
  apply bp_inj_lt in L. lia.
Qed.

(* L_c >= k + 1: s is not a power of two (rnd_pow_L); 2^(M_c-1) + 2^(L_c-1) is a number of the format
   (a multiple of 2^k) at most |c|, so at most |s| by monotony: L_s >= L_c; and L_s <= L_c + 1 by
   rnd_L2. *)
Lemma rnd_L : (aL tc >= aM tc - prec + 1 -> aM ts <= aM tc ->
  (aM ts - aV ts <= 2 \/ aL tc <= aL ts) /\ aL ts <= aL tc + 1)%Z.
Proof using All.
intros HL M1. pose proof i_cnz as C0. pose proof i_snz as S0. pose proof i_Ms as Ms.
assert (EM : aM ts = aM tc) by lia.
assert (P2 : (aM ts - aV ts >= 2)%Z).
{ destruct (Z_le_gt_dec (aM ts - aV ts) 1) as [P|P]; [|lia]. pose proof (rnd_pow_L M1 P). lia. }
destruct (att_npow s ts Hss S0 P2) as [_ [Ls _]]. rewrite EM in Ls.
destruct (att_npow c tc Hcc C0 ltac:(lia)) as [_ [Lc _]].
pose proof i_cb as Bc.
split.
- right. pose proof (bp_gt0 (aM tc - 1)). pose proof (bp_gt0 (aL tc - 1)).
  assert (F : format (bp (aM tc - 1) + bp (aL tc - 1))).
  { apply (fmt_of (aM tc - prec)); [pose proof i_k; lia | apply mult_plus; apply mult_bp; lia |].
    rewrite Rabs_pos_eq by lra. replace (aM tc - prec + prec)%Z with (aM tc) by ring. lra. }
  assert (G : bp (aM tc - 1) + bp (aL tc - 1) <= Rabs s) by (rewrite Hs; apply rnd_abs_ge; [exact F | lra]).
  assert (L : bp (aL tc - 1) < bp (aL ts)) by lra. apply bp_inj_lt in L. lia.
- pose proof (rnd_L2 M1 P2). lia.
Qed.

(* the identities of the quantities when the binade does not change *)
(* M_s = M_c and c = s + e with s of the sign of c: |c| = |s| + |e| when e has the sign of c, and
   |s| = |c| + |e| otherwise; the identities on q and r follow, 2^M and 2^(M-1) being shared. *)
Lemma rnd_ids : (aM ts <= aM tc)%Z ->
  (aS te = aS tc ->
     qA c tc = qA s ts + qA e te /\ qQ s ts = qQ c tc + qA e te /\ qR c tc = qR s ts + qA e te) /\
  (aS te <> aS tc ->
     qA s ts = qA c tc + qA e te /\ qQ c tc = qQ s ts + qA e te /\ qR s ts = qR c tc + qA e te).
Proof using All.
intros M1. pose proof i_cnz as C0. pose proof i_enz as E0. pose proof i_Ms as Ms.
assert (EM : aM ts = aM tc) by lia.
unfold qA, qQ, qR. rewrite EM.
assert (Ec : c = s + e) by (rewrite He; ring).
destruct (att_sgn c tc Hcc C0) as [[Pc Sc]|[Pc Sc]];
  destruct (att_sgn e te Hee E0) as [[Pe Se]|[Pe Se]];
  rewrite Sc, Se; destruct i_sign as [[Qc Qs]|[Qc Qs]]; try (exfalso; lra);
  abs_sign c; abs_sign s; abs_sign e; split; intros H; try (exfalso; lia); repeat split; lra.
Qed.

(* u is one operand, w the other ({u, w} = {a, b}), u on the rounding grid of c *)
(* u is a multiple of 2^k and |c - u| = |w| < 2^(M_w) <= 2^(k-1): RN(c) = u, and e = w. *)
Lemma rnd_grid_small : forall u w tu tw, ((u = a /\ w = b) \/ (u = b /\ w = a)) ->
  att_ok u tu -> att_ok w tw -> aZ tu = 0%Z -> aZ tw = 0%Z ->
  (aV tu >= aM tc - prec)%Z -> (aM tw <= aM tc - prec - 1)%Z -> s = u /\ e = w.
Proof using All.
intros u w tu tw Huw Hu Hw Zu Zw Vu Mw.
assert (Ec : c = u + w) by (destruct Huw as [[-> ->]|[-> ->]]; rewrite Hc; ring).
assert (W0 : w <> 0) by now apply (att_Z0 w tw).
assert (U0 : u <> 0) by now apply (att_Z0 u tu).
pose proof (att_Mb w tw Hw W0) as Bw.
assert (S : s = u).
{ rewrite Hs. apply (rnd_at _ _ _ i_cexp).
  - apply (mult_lower _ (aV tu)); [lia | exact (proj1 (att_V u tu Hu U0))].
  - left. rewrite Ec. replace (u + w - u) with w by ring.
    apply Rlt_le_trans with (1 := proj2 Bw). apply bp_mono. lia. }
split; [exact S | rewrite He, S, Ec; ring].
Qed.

(* u a multiple of 2^k, 2^(k-1) < |w| < 2^k (M_w = k, w not a power of two): c = u + w is nearer to
   u + sign(w) 2^k, at distance 2^k - |w| = q_w < 2^(k-1); so e = w - sign(w) 2^k, of the sign opposite
   to w, magnitude q_w (exponent N_w + 1) and valuation V_w (2^k a multiple of 2^(V_w+1)). *)
Lemma rnd_grid_mid : forall u w tu tw, ((u = a /\ w = b) \/ (u = b /\ w = a)) ->
  att_ok u tu -> att_ok w tw -> aZ tu = 0%Z -> aZ tw = 0%Z ->
  (aV tu >= aM tc - prec)%Z -> aM tw = (aM tc - prec)%Z -> (aM tw - aV tw >= 2)%Z ->
  (aM te = aN tw + 1 /\ aV te = aV tw /\ aS te = 1 - aS tw)%Z.
Proof using All.
intros u w tu tw Huw Hu Hw Zu Zw Vu Mw Pw.
assert (Ec : c = u + w) by (destruct Huw as [[-> ->]|[-> ->]]; rewrite Hc; ring).
assert (W0 : w <> 0) by now apply (att_Z0 w tw).
assert (U0 : u <> 0) by now apply (att_Z0 u tu).
assert (Mu : mult (aM tc - prec) u) by (apply (mult_lower _ (aV tu)); [lia | exact (proj1 (att_V u tu Hu U0))]).
pose proof (att_Mb w tw Hw W0) as Bw. rewrite Mw in Bw.
destruct (att_npow w tw Hw W0 Pw) as [Lw _]. rewrite Mw in Lw.
pose proof (att_N w tw Hw W0) as Nw. rewrite Mw in Nw.
pose proof (att_V w tw Hw W0) as Vw.
pose proof (att_VM w tw Hw W0) as VMw.
pose proof (bp_pred (aM tc - prec)) as B2. pose proof (bp_gt0 (aV tw)) as PV.
pose proof i_enz as E0.
assert (Mk : mult (aV tw + 1) (bp (aM tc - prec))) by (apply mult_bp; lia).
destruct (att_sgn w tw Hw W0) as [[Pw' Sw]|[Pw' Sw]].
- (* w > 0: s = u + 2^k, e = w - 2^k < 0 *)
  rewrite (Rabs_pos_eq w) in Bw, Lw, Nw by lra.
  assert (S : s = u + bp (aM tc - prec)).
  { rewrite Hs. apply (rnd_at _ _ _ i_cexp); [apply mult_plus; [exact Mu | apply mult_bp; lia] |].
    left. rewrite Ec. replace (u + w - (u + bp (aM tc - prec))) with (w - bp (aM tc - prec)) by ring.
    rewrite Rabs_left by lra. lra. }
  assert (Ee : e = w - bp (aM tc - prec)) by (rewrite He, S, Ec; ring).
  split; [|split].
  + apply (att_mag e te Hee E0). replace (aN tw + 1 - 1)%Z with (aN tw) by ring.
    rewrite Ee, Rabs_left by lra. replace (- (w - bp (aM tc - prec))) with (bp (aM tc - prec) - w) by ring.
    exact Nw.
  + apply (att_val e te Hee). rewrite Ee. unfold Rminus. apply isval_plus; [exact Vw | now apply mult_opp].
  + rewrite (att_S_neg e te Hee) by (rewrite Ee; lra). lia.
- (* w < 0: s = u - 2^k, e = w + 2^k > 0 *)
  rewrite (Rabs_left w) in Bw, Lw, Nw by lra.
  assert (S : s = u - bp (aM tc - prec)).
  { rewrite Hs. apply (rnd_at _ _ _ i_cexp); [apply mult_minus; [exact Mu | apply mult_bp; lia] |].
    left. rewrite Ec. replace (u + w - (u - bp (aM tc - prec))) with (w + bp (aM tc - prec)) by ring.
    rewrite Rabs_pos_eq by lra. lra. }
  assert (Ee : e = w + bp (aM tc - prec)) by (rewrite He, S, Ec; ring).
  split; [|split].
  + apply (att_mag e te Hee E0). replace (aN tw + 1 - 1)%Z with (aN tw) by ring.
    rewrite Ee, Rabs_pos_eq by lra. replace (w + bp (aM tc - prec)) with (bp (aM tc - prec) - - w) by ring.
    exact Nw.
  + apply (att_val e te Hee). rewrite Ee. apply isval_plus; [exact Vw | exact Mk].
  + rewrite (att_S_pos e te Hee) by (rewrite Ee; lra). lia.
Qed.

End Inexact.

(* e <> 0: a, b are nonzero (else c is a number of the format), and RN(c) is at least as near to c as
   the numbers a and b of the format: |e| <= |c - a| = |b| and |e| <= |c - b| = |a|. *)
Lemma rnd_err_le : aZ te = 0%Z ->
  (aZ ta = 0 /\ aM te <= aM ta /\ aH te <= aH ta /\ aZ tb = 0 /\ aM te <= aM tb /\ aH te <= aH tb)%Z.
Proof using All.
intros Ze. pose proof (att_Z0 e te Hee Ze) as E0.
assert (A0 : a <> 0).
{ intros Z. apply E0. rewrite He, Hs, Hc, Z, Rplus_0_l, (rnd_id b Fb). ring. }
assert (B0 : b <> 0).
{ intros Z. apply E0. rewrite He, Hs, Hc, Z, Rplus_0_r, (rnd_id a Fa). ring. }
assert (Ea : Rabs e <= Rabs a).
{ pose proof (rnd_near c b Fb) as N. rewrite <- Hs in N. replace (b - c) with (- a) in N by (rewrite Hc; ring).
  rewrite Rabs_Ropp in N. rewrite He, <- Rabs_Ropp. replace (- (c - s)) with (s - c) by ring. exact N. }
assert (Eb : Rabs e <= Rabs b).
{ pose proof (rnd_near c a Fa) as N. rewrite <- Hs in N. replace (a - c) with (- b) in N by (rewrite Hc; ring).
  rewrite Rabs_Ropp in N. rewrite He, <- Rabs_Ropp. replace (- (c - s)) with (s - c) by ring. exact N. }
destruct (att_H a ta Ha A0) as [Ha1 _]. destruct (att_H b tb Hb B0) as [Hb1 _].
destruct (att_H e te Hee E0) as [_ He2].
split; [now apply (att_nz a ta Ha)|].
split; [rewrite (att_M e te Hee E0), (att_M a ta Ha A0); now apply mag_le_abs|].
split; [apply He2; lra|].
split; [now apply (att_nz b tb Hb)|].
split; [rewrite (att_M e te Hee E0), (att_M b tb Hb B0); now apply mag_le_abs|].
apply He2; lra.
Qed.

(* |c| <= 2^H_c, a number of the format (H_c >= emin), so |s| <= 2^H_c by monotony. *)
Lemma rnd_H : aZ tc = 0%Z -> (aH ts <= aH tc)%Z.
Proof using All.
intros Zc. pose proof (att_Z0 c tc Hcc Zc) as C0. pose proof (g_snz C0) as S0.
destruct (att_H c tc Hcc C0) as [Hc1 _]. destruct (att_H s ts Hss S0) as [_ Hs2].
apply Hs2. rewrite Hs. apply rnd_abs_le; [|exact Hc1]. apply fmt_bp.
pose proof (mult_ge _ _ g_cmult C0) as G. apply bp_inj_le. lra.
Qed.

(* M_s = M_c (s >= 2^(M_c-1) by monotony); 2^M_c - 2^N_c is a number of the format (a multiple of 2^N_c
   below 2^(N_c+prec)) at least |c|, so q_s >= 2^N_c. *)
Lemma rnd_N : aZ tc = 0%Z -> (aM ts <= aM tc -> aM tc - aN tc <= prec -> aN tc <= aN ts)%Z.
Proof using All.
intros Zc M1 HN. pose proof (att_Z0 c tc Hcc Zc) as C0. pose proof (g_snz C0) as S0.
pose proof (att_Mb c tc Hcc C0) as Bc. pose proof (att_N c tc Hcc C0) as Nc.
pose proof (att_N s ts Hss S0) as Ns.
pose proof (mult_ge _ _ g_cmult C0) as G.
assert (Em : (emin + 1 <= aM tc)%Z).
{ assert (L : bp emin < bp (aM tc)) by lra. apply bp_inj_lt in L. lia. }
assert (Sge : bp (aM tc - 1) <= Rabs s) by (rewrite Hs; apply rnd_abs_ge; [apply fmt_bp; lia | lra]).
assert (EM : aM ts = aM tc).
{ apply Z.le_antisymm; [exact M1|]. rewrite (att_M s ts Hss S0). apply mag_ge_bpow. exact Sge. }
rewrite EM in Ns.
assert (NM : (aN tc <= aM tc - 1)%Z).
{ pose proof (bp_pred (aM tc)). assert (L : bp (aN tc) <= bp (aM tc - 1)) by lra. now apply bp_inj_le. }
assert (EN : (emin <= aN tc)%Z).
{ assert (Mq : mult emin (bp (aM tc) - Rabs c)) by (apply mult_minus; [apply mult_bp; lia | apply mult_abs, g_cmult]).
  assert (P : 0 < bp (aM tc) - Rabs c) by lra.
  pose proof (mult_ge _ _ Mq (Rgt_not_eq _ _ P)) as G'. rewrite Rabs_pos_eq in G' by lra.
  assert (L : bp emin < bp (aN tc + 1)) by lra. apply bp_inj_lt in L. lia. }
assert (F : format (bp (aM tc) - bp (aN tc))).
{ apply (fmt_of (aN tc)); [exact EN | apply mult_minus; apply mult_bp; lia |].
  assert (bp (aN tc) <= bp (aM tc)) by (apply bp_mono; lia).
  assert (bp (aM tc) <= bp (aN tc + prec)) by (apply bp_mono; lia).
  pose proof (bp_gt0 (aN tc)). rewrite Rabs_pos_eq by lra. lra. }
assert (Ls : Rabs s <= bp (aM tc) - bp (aN tc)) by (rewrite Hs; apply rnd_abs_le; [exact F | lra]).
assert (L : bp (aN tc) < bp (aN ts + 1)) by lra. apply bp_inj_lt in L. lia.
Qed.

(* H_a < H_b: |c| <= 2^H_a + 2^H_b <= 3 2^(H_b-1), kept by RN (rnd_bound), below 2^(H_b+1). *)
Lemma rnd_Hlt : aZ ta = 0%Z -> aZ tb = 0%Z -> aZ ts = 0%Z ->
  (aH ta < aH tb -> aM ts <= aH tb + 1)%Z /\ (aH tb < aH ta -> aM ts <= aH ta + 1)%Z.
Proof using All.
intros Za Zb Zs. pose proof (att_Z0 a ta Ha Za) as A0. pose proof (att_Z0 b tb Hb Zb) as B0.
pose proof (att_Z0 s ts Hss Zs) as S0.
destruct (att_H a ta Ha A0) as [Ha1 _]. destruct (att_H b tb Hb B0) as [Hb1 _].
assert (Tri : Rabs c <= Rabs a + Rabs b) by (rewrite Hc; apply Rabs_triang).
assert (Gen : forall h1 h2, (h1 < h2)%Z -> Rabs c <= bp h1 + bp h2 -> (aM ts <= h2 + 1)%Z).
{ intros h1 h2 Lt Hcb.
  assert (L3 : Rabs c <= IZR 3 * bp (h2 - 1)).
  { assert (bp h1 <= bp (h2 - 1)) by (apply bp_mono; lia). rewrite (bp_pred h2) in Hcb. lra. }
  assert (Ls : Rabs s <= IZR 3 * bp (h2 - 1)).
  { rewrite Hs. apply (rnd_bound emin prec Hp3); [lia | | exact g_cmult | exact L3].
    assert (8 <= Zpower radix2 prec)%Z.
    { replace 8%Z with (Zpower radix2 3) by reflexivity. apply Zpower_le. lia. }
    lia. }
  rewrite (att_M s ts Hss S0). apply mag_le_bpow; [exact S0|].
  apply Rle_lt_trans with (1 := Ls). replace (h2 + 1)%Z with (h2 - 1 + 2)%Z by ring.
  rewrite bpow_plus. change (bp 2) with 4. pose proof (bp_gt0 (h2 - 1)). lra. }
split; intros Lt; [apply (Gen (aH ta)) | apply (Gen (aH tb))]; auto; lra.
Qed.

End Gate.

(** * A normalized pair of an input: x0 = RN(x0 + x1) *)

(* x0 = 0 forces x1 = RN(x1) = 0. Otherwise |x1| <= half an ulp of x0, and x0 is normal (else |x1| <
   2^emin), so |x1| <= 2^(k0-1), k0 = M0 - prec. If moreover M1 >= k0, then |x1| = 2^(k0-1): x0 + x1
   is a midpoint of the grid 2^k0 of x0 and RN chose x0, so x0 is even (or a power of two). If x0 is a
   power of two and x1 of the other sign, the number 2^(M0-1) - 2^(k0-1) of the format is at distance
   2^(k0-1) - |x1| from x0 + x1, so |x1| <= 2^(k0-1) - |x1|. *)
Lemma input_facts : forall x0 x1 t0 t1, format x0 -> format x1 -> x0 = rnd (x0 + x1) ->
  att_ok x0 t0 -> att_ok x1 t1 ->
  (aZ t0 = 1 -> aZ t1 = 1)%Z /\
  (aZ t1 = 0 -> aH t1 <= aM t0 - prec - 1)%Z /\
  (aZ t1 = 0 -> aM t0 - aM t1 <= prec -> aM t0 - aV t0 <= prec - 1)%Z /\
  (aZ t1 = 0 -> aM t0 - aV t0 <= 1 -> aS t0 <> aS t1 -> aH t1 <= aM t0 - prec - 2)%Z.
Proof using All.
intros x0 x1 t0 t1 F0 F1 N H0 H1.
assert (Z01 : x0 = 0 -> x1 = 0).
{ intros Z. rewrite Z, Rplus_0_l, (rnd_id x1 F1) in N. lra. }
assert (Hlf : x1 <> 0 -> x0 <> 0 /\ Rabs x1 <= bp (aM t0 - prec - 1) /\ (emin <= aM t0 - prec - 1)%Z).
{ intros X1. assert (X0 : x0 <> 0) by (intros Z; exact (X1 (Z01 Z))).
  destruct (normalized_halfulp emin prec x0 x1 F0 F1 N) as [_ Hh].
  pose proof (nz_fmt_ge emin prec x1 F1 X1) as G.
  assert (C : (emin <= cexp radix2 fexp x0 - 1)%Z) by (apply bp_inj_le; lra).
  unfold cexp, FLT_exp in C, Hh. rewrite <- (att_M x0 t0 H0 X0) in C, Hh.
  assert (E : Z.max (aM t0 - prec) emin = (aM t0 - prec)%Z) by lia. rewrite E in Hh.
  split; [exact X0 | split; [exact Hh | lia]]. }
split.
{ intros Z0. apply (att_zero x1 t1 H1). apply Z01. now apply (att_Z1 x0 t0 H0). }
split.
{ intros Z1. pose proof (att_Z0 x1 t1 H1 Z1) as X1. destruct (Hlf X1) as [_ [L _]].
  destruct (att_H x1 t1 H1 X1) as [_ HH]. now apply HH. }
split.
- (* a tie: x0 even *)
  intros Z1 Hd. pose proof (att_Z0 x1 t1 H1 Z1) as X1. destruct (Hlf X1) as [X0 [L E]].
  destruct (Z_le_gt_dec (aM t0 - aV t0) 1) as [P|P]; [lia|].
  pose proof (att_Mb x1 t1 H1 X1) as B1.
  assert (M1e : aM t1 = (aM t0 - prec)%Z).
  { assert (C : bp (aM t1 - 1) <= bp (aM t0 - prec - 1)) by lra. apply bp_inj_le in C. lia. }
  rewrite M1e in B1.
  assert (A1 : Rabs x1 = bp (aM t0 - prec - 1)) by lra.
  pose proof (fmt_att x0 t0 F0 H0 X0) as [_ V0].
  assert (Mx0 : mult (aM t0 - prec) x0).
  { apply (mult_lower _ (aV t0)); [lia | exact (proj1 (att_V x0 t0 H0 X0))]. }
  assert (Vs : isval (x0 + x1) (aM t0 - prec - 1)).
  { rewrite Rplus_comm. apply isval_plus; [now apply isval_pow|].
    replace (aM t0 - prec - 1 + 1)%Z with (aM t0 - prec)%Z by ring. exact Mx0. }
  assert (Cx : cexp radix2 fexp (x0 + x1) = (aM t0 - prec)%Z).
  { apply cexp_near with (t := t0); auto; try lia; lra. }
  pose proof (rnd_even (x0 + x1) _ Cx Vs) as Ev. rewrite <- N in Ev.
  pose proof (isval_ge _ _ _ Ev (att_V x0 t0 H0 X0)). lia.
- (* x0 a power of two, x1 of the other sign *)
  intros Z1 P S. pose proof (att_Z0 x1 t1 H1 Z1) as X1. destruct (Hlf X1) as [X0 [L E]].
  pose proof (att_pow x0 t0 H0 X0 P) as A0.
  assert (Fg : format (bp (aM t0 - 1) - bp (aM t0 - prec - 1))).
  { apply (fmt_of (aM t0 - prec - 1)); [lia | apply mult_minus; apply mult_bp; lia |].
    assert (bp (aM t0 - prec - 1) <= bp (aM t0 - 1)) by (apply bp_mono; lia).
    rewrite Rabs_pos_eq by lra. replace (aM t0 - prec - 1 + prec)%Z with (aM t0 - 1)%Z by ring.
    pose proof (bp_gt0 (aM t0 - prec - 1)). lra. }
  pose proof (rnd_near (x0 + x1)) as Hn. rewrite <- N in Hn.
  replace (x0 - (x0 + x1)) with (- x1) in Hn by ring. rewrite Rabs_Ropp in Hn.
  pose proof (bp_pred (aM t0 - prec - 1)) as Bh.
  replace (aM t0 - prec - 1 - 1)%Z with (aM t0 - prec - 2)%Z in Bh by ring.
  assert (Q : Rabs x1 <= bp (aM t0 - prec - 2)).
  { destruct (att_sgn x0 t0 H0 X0) as [[P0 S0]|[P0 S0]];
      destruct (att_sgn x1 t1 H1 X1) as [[P1 S1]|[P1 S1]]; try (exfalso; lia).
    - specialize (Hn _ Fg). rewrite Rabs_pos_eq in A0 by lra. rewrite (Rabs_left x1) in Hn, L |- * by lra.
      rewrite Rabs_left1 in Hn by lra. lra.
    - specialize (Hn _ (generic_format_opp _ _ _ Fg)). rewrite Rabs_left in A0 by lra.
      rewrite (Rabs_pos_eq x1) in Hn, L |- * by lra. rewrite Rabs_pos_eq in Hn by lra. lra. }
  destruct (att_H x1 t1 H1 X1) as [_ HH]. now apply HH.
Qed.

End Rounding.

Print Assumptions absorb_sound.
Print Assumptions rnd_inexact.
Print Assumptions rnd_tie.
Print Assumptions rnd_grid_mid.
Print Assumptions rnd_ids.
Print Assumptions input_facts.
