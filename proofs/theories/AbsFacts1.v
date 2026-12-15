(* Part of the proof of the four-limb sum add_4_4 (Add44.v), from step E3 of experiments/expansion4
   (README.md, where the method is described).

   Facts about the attributes of AbsAttr.v that need no rounding: existence and uniqueness of the
   attributes of a dyadic number, the facts of one number, the facts of an exact sum of two numbers, the
   generic facts of a sum of three nonnegative quantities, and the identities between the quantities
   of an exact sum, case by case. Each fact is stated in the integer form the clauses of AbsClauses.v use. *)
From Stdlib Require Import Reals ZArith Lia Lra.
From Flocq Require Import Core.
From Kairn Require Import AbsAttr.
Open Scope R_scope.

(** * Helpers: powers of two, multiples, valuations *)

(* Powers of two: 2^(e+1) = 2 * 2^e; their comparisons are those of their exponents (Flocq's bpow_lt,
   lt_bpow, bpow_le, le_bpow). A positive real lies in exactly one binade [2^n, 2^(n+1)). *)
Lemma bp_pos : forall e, 0 < bp e.
Proof. intros e. apply bpow_gt_0. Qed.

Lemma bp_S : forall e, bp (e + 1) = 2 * bp e.
Proof. intros e. rewrite bpow_plus. change (bpow radix2 1) with 2. ring. Qed.

Lemma bp_P : forall e, bp e = 2 * bp (e - 1).
Proof. intros e. rewrite <- bp_S. f_equal. ring. Qed.

Lemma bracket_exists : forall y, 0 < y -> exists n, bp n <= y < bp (n + 1).
Proof.
intros y Hy. exists (mag radix2 y - 1)%Z.
assert (Hy0 : y <> 0) by (intros K; lra).
assert (A1 := bpow_mag_le radix2 y Hy0). assert (A2 := bpow_mag_gt radix2 y).
rewrite Rabs_pos_eq in A1, A2 by lra.
replace (mag radix2 y - 1 + 1)%Z with (mag radix2 y : Z) by ring. lra.
Qed.

Lemma bracket_unique : forall y a b, bp a <= y < bp (a + 1) -> bp b <= y < bp (b + 1) -> a = b.
Proof.
intros y a b [A1 A2] [B1 B2].
assert (a < b + 1)%Z by (apply (lt_bpow radix2); lra).
assert (b < a + 1)%Z by (apply (lt_bpow radix2); lra). lia.
Qed.

Lemma bracket_unique' : forall y a b, bp (a - 1) <= y < bp a -> bp (b - 1) <= y < bp b -> a = b.
Proof.
intros y a b [A1 A2] [B1 B2].
assert (a - 1 < b)%Z by (apply (lt_bpow radix2); lra).
assert (b - 1 < a)%Z by (apply (lt_bpow radix2); lra). lia.
Qed.

(* Multiples of 2^k (the multk of Add44Net.v): closed under sum, negation and absolute value; a multiple
   of 2^k is one of 2^j for j <= k. A positive multiple n 2^k has n >= 1, so it is at least 2^k; hence
   two distinct multiples of 2^k are 2^k apart at least (Add44Net's multk_gap), and the only multiple of
   2^e in [2^e, 2^(e+1)) is 2^e. *)
Lemma mult_0 : forall k, mult k 0.
Proof. intros k. exists 0%Z. ring. Qed.

Lemma mult_plus : forall k x y, mult k x -> mult k y -> mult k (x + y).
Proof. intros k x y [a Ha] [b Hb]. exists (a + b)%Z. rewrite Ha, Hb, plus_IZR. ring. Qed.

Lemma mult_opp : forall k x, mult k x -> mult k (- x).
Proof. intros k x [a Ha]. exists (- a)%Z. rewrite Ha, opp_IZR. ring. Qed.

Lemma mult_sub : forall k x y, mult k x -> mult k y -> mult k (x - y).
Proof. intros k x y Hx Hy. unfold Rminus. apply mult_plus; [exact Hx | now apply mult_opp]. Qed.

Lemma mult_abs : forall k x, mult k x -> mult k (Rabs x).
Proof. intros k x H. unfold Rabs. destruct (Rcase_abs x); [now apply mult_opp | exact H]. Qed.

Lemma mult_abs_inv : forall k x, mult k (Rabs x) -> mult k x.
Proof.
intros k x H. unfold Rabs in H. destruct (Rcase_abs x); [|exact H].
replace x with (- - x) by ring. now apply mult_opp.
Qed.

Lemma mult_bpow : forall k e, (k <= e)%Z -> mult k (bp e).
Proof.
intros k e H. exists (Zpower radix2 (e - k)). rewrite IZR_Zpower by lia.
rewrite <- bpow_plus. f_equal. ring.
Qed.

Lemma mult_le : forall j k x, (j <= k)%Z -> mult k x -> mult j x.
Proof.
intros j k x H [n Hn]. exists (n * Zpower radix2 (k - j))%Z. rewrite Hn, mult_IZR, IZR_Zpower by lia.
rewrite Rmult_assoc, <- bpow_plus. f_equal. f_equal. ring.
Qed.

Lemma mult_pos_ge : forall k x, mult k x -> 0 < x -> bp k <= x.
Proof.
intros k x [n Hn] Hx. subst x. assert (Hb := bp_pos k).
assert (Hn : (0 < n)%Z).
{ apply lt_IZR. apply Rmult_lt_reg_r with (bp k); [exact Hb|]. rewrite Rmult_0_l. exact Hx. }
assert (Hn1 : 1 <= IZR n) by (apply IZR_le; lia).
rewrite <- (Rmult_1_l (bp k)) at 1. apply Rmult_le_compat_r; lra.
Qed.

Lemma mult_abs_ge : forall k x, mult k x -> x <> 0 -> bp k <= Rabs x.
Proof. intros k x H Hx. apply mult_pos_ge; [now apply mult_abs | now apply Rabs_pos_lt]. Qed.

Lemma mult_gap : forall k x y, mult k x -> mult k y -> x < y -> x + bp k <= y.
Proof.
intros k x y Hx Hy H. assert (bp k <= y - x) by (apply mult_pos_ge; [now apply mult_sub | lra]). lra.
Qed.

Lemma mult_pow : forall e y, mult e y -> bp e <= y < bp (e + 1) -> y = bp e.
Proof.
intros e y Hy [H1 H2]. destruct (Rle_lt_or_eq_dec _ _ H1) as [H|H]; [|now symmetry].
exfalso. assert (G := mult_gap e (bp e) y (mult_bpow e e (Z.le_refl e)) Hy H).
rewrite bp_S in H2. lra.
Qed.

(* Valuations. isval x v says x is a multiple of 2^v and not of 2^(v+1). Then x <> 0 (0 is a multiple
   of every power), every k with x a multiple of 2^k is at most v (else x would be a multiple of
   2^(v+1)), so v is unique; |x| >= 2^v, so v <= mag x - 1. The valuation of n 2^k with n odd is k;
   dividing out the factors 2 of a nonzero n (induction on its binary digits) gives the valuation of
   any nonzero multiple of a power of two. *)
Lemma isval_ne0 : forall x v, isval x v -> x <> 0.
Proof. intros x v [_ H] E. apply H. subst x. apply mult_0. Qed.

Lemma isval_ge : forall x v k, isval x v -> mult k x -> (k <= v)%Z.
Proof.
intros x v k [_ H] Hk. destruct (Z_le_gt_dec k v) as [L|L]; [exact L|].
exfalso. apply H. apply (mult_le _ k); [lia | exact Hk].
Qed.

Lemma isval_unique : forall x v1 v2, isval x v1 -> isval x v2 -> v1 = v2.
Proof.
intros x v1 v2 H1 H2.
assert (A := isval_ge x v1 v2 H1 (proj1 H2)). assert (B := isval_ge x v2 v1 H2 (proj1 H1)). lia.
Qed.

Lemma isval_abs : forall x v, isval x v -> isval (Rabs x) v.
Proof. intros x v [H1 H2]. split; [now apply mult_abs|]. intros H. apply H2. now apply mult_abs_inv. Qed.

Lemma isval_abs_inv : forall x v, isval (Rabs x) v -> isval x v.
Proof. intros x v [H1 H2]. split; [now apply mult_abs_inv|]. intros H. apply H2. now apply mult_abs. Qed.

Lemma isval_opp : forall x v, isval x v -> isval (- x) v.
Proof. intros x v H. apply isval_abs_inv. rewrite Rabs_Ropp. now apply isval_abs. Qed.

Lemma isval_bp : forall x v, isval x v -> bp v <= Rabs x.
Proof. intros x v H. apply mult_abs_ge; [exact (proj1 H) | exact (isval_ne0 _ _ H)]. Qed.

Lemma isval_lt_mag : forall x v, isval x v -> (v <= mag radix2 x - 1)%Z.
Proof.
intros x v H. assert (A := isval_bp x v H). assert (B := bpow_mag_gt radix2 x).
assert (C : bp v < bp (mag radix2 x)) by lra. apply lt_bpow in C. lia.
Qed.

Lemma isval_odd : forall n k, (forall m, n <> 2 * m)%Z -> isval (IZR n * bp k) k.
Proof.
intros n k Hn. split; [now exists n|]. intros [m Hm]. apply (Hn m).
apply eq_IZR. rewrite mult_IZR. rewrite bp_S in Hm. assert (Hb := bp_pos k).
apply Rmult_eq_reg_r with (bp k); [|lra]. rewrite Hm. ring.
Qed.

Lemma val_exists_pos : forall p k, exists v, isval (IZR (Zpos p) * bp k) v.
Proof.
induction p as [p IH|p IH|]; intros k.
- exists k. apply isval_odd. intros m. rewrite Pos2Z.inj_xI. lia.
- destruct (IH (k + 1)%Z) as [v Hv]. exists v.
  assert (E : IZR (Zpos (xO p)) * bp k = IZR (Zpos p) * bp (k + 1)).
  { rewrite bp_S, Pos2Z.inj_xO, mult_IZR. ring. }
  rewrite E. exact Hv.
- exists k. apply isval_odd. intros m. lia.
Qed.

Lemma val_exists : forall x k, mult k x -> x <> 0 -> exists v, isval x v.
Proof.
intros x k [n Hn] Hx. subst x. destruct n as [|p|p].
- exfalso. apply Hx. ring.
- apply val_exists_pos.
- destruct (val_exists_pos p k) as [v Hv]. exists v.
  assert (E : IZR (Zneg p) * bp k = - (IZR (Zpos p) * bp k)).
  { rewrite <- Pos2Z.opp_pos, opp_IZR. ring. }
  rewrite E. apply isval_opp. exact Hv.
Qed.

(* Valuations of a sum. If v(a) < v(b), then a + b is a multiple of 2^v(a), and not of 2^(v(a)+1),
   else so would be a = (a + b) - b: v(a + b) = v(a). If v(a) = v(b) = v, then a = n 2^v and b = m 2^v
   with n and m odd, so n + m is even and a + b is a multiple of 2^(v+1). *)
Lemma isval_add_lt : forall a b v, isval a v -> mult (v + 1) b -> isval (a + b) v.
Proof.
intros a b v [Ha1 Ha2] Hb. split.
- apply mult_plus; [exact Ha1 | apply (mult_le _ (v + 1)); [lia | exact Hb]].
- intros H. apply Ha2. replace a with (a + b - b) by ring. now apply mult_sub.
Qed.

Lemma isval_add_eq : forall a b v, isval a v -> isval b v -> mult (v + 1) (a + b).
Proof.
intros a b v [[n Hn] Ha] [[m Hm] Hb].
assert (On : exists i, n = (2 * i + 1)%Z).
{ destruct (Z.Even_or_Odd n) as [[i Hi]|[i Hi]]; [|now exists i].
  exfalso. apply Ha. exists i. rewrite Hn, Hi, bp_S, mult_IZR. ring. }
assert (Om : exists j, m = (2 * j + 1)%Z).
{ destruct (Z.Even_or_Odd m) as [[j Hj]|[j Hj]]; [|now exists j].
  exfalso. apply Hb. exists j. rewrite Hm, Hj, bp_S, mult_IZR. ring. }
destruct On as [i Hi]. destruct Om as [j Hj].
exists (i + j + 1)%Z. rewrite Hn, Hm, Hi, Hj, bp_S, !plus_IZR, !mult_IZR. ring.
Qed.

(** * The attributes of one number, unpacked *)

(* The parts of att_ok: Z says whether x = 0, S its sign, and for x <> 0 the rest. *)
Lemma att_Z1 : forall x t, att_ok x t -> aZ t = 1%Z -> x = 0.
Proof. intros x t [[[E _]|[_ E]] _] H; [exact E | lia]. Qed.

Lemma att_Z0 : forall x t, att_ok x t -> aZ t = 0%Z -> x <> 0.
Proof. intros x t [[[_ E]|[E _]] _] H; [lia | exact E]. Qed.

Lemma att_x0 : forall x t, att_ok x t -> x = 0 -> aZ t = 1%Z.
Proof. intros x t [[[_ E]|[E _]] _] H; [exact E | contradiction]. Qed.

Lemma att_xnz : forall x t, att_ok x t -> x <> 0 -> aZ t = 0%Z.
Proof. intros x t [[[E _]|[_ E]] _] H; [contradiction | exact E]. Qed.

Lemma att_S : forall x t, att_ok x t -> (0 < x /\ aS t = 1%Z) \/ (x <= 0 /\ aS t = 0%Z).
Proof. intros x t [_ [H _]]. exact H. Qed.

Lemma att_S_pos : forall x t, att_ok x t -> 0 < x -> aS t = 1%Z.
Proof. intros x t Ha H. destruct (att_S x t Ha) as [[_ E]|[K _]]; [exact E | exfalso; lra]. Qed.

Lemma att_S_neg : forall x t, att_ok x t -> x <= 0 -> aS t = 0%Z.
Proof. intros x t Ha H. destruct (att_S x t Ha) as [[K _]|[_ E]]; [exfalso; lra | exact E]. Qed.

Lemma att_sign_nz : forall x t, att_ok x t -> x <> 0 ->
  (0 < x /\ aS t = 1%Z) \/ (x < 0 /\ aS t = 0%Z).
Proof.
intros x t Ha Hx. destruct (att_S x t Ha) as [H|[H1 H2]]; [now left|].
right. split; [|exact H2]. destruct (Rle_lt_or_eq_dec _ _ H1) as [L|L]; [exact L | contradiction].
Qed.

Lemma att_nz : forall x t, att_ok x t -> x <> 0 ->
  aM t = mag radix2 x /\ isval x (aV t) /\
  bp (aN t) <= bp (aM t) - Rabs x < bp (aN t + 1) /\
  ((aV t = aM t - 1 /\ aH t = aM t - 1 /\ aL t = aV t - 1)%Z \/
   ((aV t < aM t - 1 /\ aH t = aM t)%Z /\ bp (aL t - 1) <= Rabs x - bp (aM t - 1) < bp (aL t))).
Proof. intros x t [_ [_ H]] Hx. exact (H Hx). Qed.

(* A nonzero x lies in its binade [2^(M-1), 2^M) and is a multiple of 2^V, V <= M - 1. It is the power
   of two 2^(M-1) exactly when V = M - 1: a multiple of 2^(M-1) in [2^(M-1), 2^M) is 2^(M-1), and
   2^(M-1) is a multiple of 2^(M-1). *)
Lemma att_bin : forall x t, att_ok x t -> x <> 0 ->
  (bp (aM t - 1) <= Rabs x < bp (aM t)) /\ (aV t <= aM t - 1)%Z /\ mult (aV t) (Rabs x).
Proof.
intros x t Ha Hx. destruct (att_nz x t Ha Hx) as [HM [HV _]].
rewrite HM. split; [split; [now apply bpow_mag_le | apply bpow_mag_gt]|].
split; [now apply isval_lt_mag | apply mult_abs; exact (proj1 HV)].
Qed.

Lemma att_pow : forall x t, att_ok x t -> x <> 0 -> (aV t = aM t - 1)%Z -> Rabs x = bp (aM t - 1).
Proof.
intros x t Ha Hx E. destruct (att_bin x t Ha Hx) as [[B1 B2] [_ HV]].
apply mult_pow; [rewrite <- E; exact HV|]. split; [exact B1|].
replace (aM t - 1 + 1)%Z with (aM t) by ring. exact B2.
Qed.

Lemma att_pow_val : forall x t, att_ok x t -> x <> 0 -> Rabs x = bp (aM t - 1) -> (aV t = aM t - 1)%Z.
Proof.
intros x t Ha Hx E. destruct (att_nz x t Ha Hx) as [_ [HV _]].
destruct (att_bin x t Ha Hx) as [_ [L _]].
assert (K : (aM t - 1 <= aV t)%Z).
{ apply (isval_ge x); [exact HV|]. apply mult_abs_inv. rewrite E. apply mult_bpow. lia. }
lia.
Qed.

(* q = 2^M - |x| is a multiple of 2^V (as 2^M and |x| are), and not of 2^(V+1), else so would be
   |x| = 2^M - q. *)
Lemma att_q : forall x t, att_ok x t -> x <> 0 ->
  (bp (aN t) <= qQ x t < bp (aN t + 1)) /\ isval (qQ x t) (aV t).
Proof.
intros x t Ha Hx. destruct (att_nz x t Ha Hx) as [_ [HV [HN _]]].
destruct (att_bin x t Ha Hx) as [_ [L _]].
unfold qQ. split; [exact HN|]. split.
- apply mult_sub; [apply mult_bpow; lia | apply mult_abs; exact (proj1 HV)].
- intros H. apply (proj2 HV). apply mult_abs_inv.
  replace (Rabs x) with (bp (aM t) - (bp (aM t) - Rabs x)) by ring.
  apply mult_sub; [apply mult_bpow; lia | exact H].
Qed.

(* r = |x| - 2^(M-1) >= 0 is zero exactly for a power of two (V = M - 1). Otherwise r is in
   [2^(L-1), 2^L), a multiple of 2^V, and not of 2^(V+1), else so would be |x| = r + 2^(M-1)
   (2^(M-1) is a multiple of 2^(V+1) as V + 1 <= M - 1). *)
Lemma att_r : forall x t, att_ok x t -> x <> 0 ->
  0 <= qR x t /\ (qR x t = 0 <-> (aV t = aM t - 1)%Z) /\
  ((aV t < aM t - 1)%Z -> (bp (aL t - 1) <= qR x t < bp (aL t)) /\ isval (qR x t) (aV t)).
Proof.
intros x t Ha Hx. destruct (att_nz x t Ha Hx) as [_ [HV [_ HC]]].
destruct (att_bin x t Ha Hx) as [[B1 B2] [L _]].
unfold qR. split; [lra|]. split.
- split.
  + intros E. apply (att_pow_val x t Ha Hx). lra.
  + intros E. rewrite (att_pow x t Ha Hx E). ring.
- intros Lt. destruct HC as [[E _]|[_ HL]]; [lia|]. split; [exact HL|]. split.
  + apply mult_sub; [apply mult_abs; exact (proj1 HV) | apply mult_bpow; lia].
  + intros H. apply (proj2 HV). apply mult_abs_inv.
    replace (Rabs x) with ((Rabs x - bp (aM t - 1)) + bp (aM t - 1)) by ring.
    apply mult_plus; [exact H | apply mult_bpow; lia].
Qed.

(* H is the least H with |x| <= 2^H: 2^(H-1) < |x| <= 2^H. For a power of two, |x| = 2^(M-1) = 2^H;
   otherwise H = M and |x| = 2^(M-1) + r with r > 0. *)
Lemma att_H : forall x t, att_ok x t -> x <> 0 -> bp (aH t - 1) < Rabs x <= bp (aH t).
Proof.
intros x t Ha Hx. destruct (att_nz x t Ha Hx) as [_ [_ [_ HC]]].
destruct (att_bin x t Ha Hx) as [[B1 B2] _].
destruct HC as [[E1 [E2 _]]|[[E1 E2] [HL _]]]; rewrite E2.
- rewrite (att_pow x t Ha Hx E1). split; [apply bpow_lt; lia | lra].
- assert (0 < bp (aL t - 1)) by apply bp_pos. split; lra.
Qed.

(** * Existence and uniqueness *)

(* Existence: x = 0 takes Z = 1 and anything else. For x = n 2^k <> 0: M = mag x, V its valuation
   (val_exists), N the binade of q = 2^M - |x| > 0, and, when x is not a power of two, L - 1 the
   binade of r = |x| - 2^(M-1) > 0 (r = 0 would make x a multiple of 2^(M-1), against V < M - 1). *)
Lemma att_exists : forall x k, mult k x -> exists t, att_ok x t.
Proof.
intros x k Hk.
assert (HS : exists s, (0 < x /\ s = 1%Z) \/ (x <= 0 /\ s = 0%Z)).
{ destruct (Rlt_le_dec 0 x) as [P|P]; [exists 1%Z; now left | exists 0%Z; now right]. }
destruct HS as [s HS].
destruct (Req_dec x 0) as [E|Hx].
{ exists (mkAtt 1%Z s 0%Z 0%Z 0%Z 0%Z 0%Z). unfold att_ok; cbn [aZ aS aM aV aH aN aL].
  split; [left; split; [exact E | reflexivity]|]. split; [exact HS|]. intros K; contradiction. }
destruct (val_exists x k Hk Hx) as [v Hv].
assert (Hv1 := isval_lt_mag x v Hv).
assert (B1 := bpow_mag_le radix2 x Hx). assert (B2 := bpow_mag_gt radix2 x).
destruct (bracket_exists (bp (mag radix2 x) - Rabs x)) as [n HN]; [lra|].
destruct (Z.eq_dec v (mag radix2 x - 1)%Z) as [Ev|Ev].
- exists (mkAtt 0%Z s (mag radix2 x) v (mag radix2 x - 1)%Z n (v - 1)%Z).
  unfold att_ok; cbn [aZ aS aM aV aH aN aL].
  split; [right; split; [exact Hx | reflexivity]|]. split; [exact HS|]. intros _.
  split; [reflexivity|]. split; [exact Hv|]. split; [exact HN|].
  left. split; [exact Ev|]. split; reflexivity.
- assert (Hr : 0 < Rabs x - bp (mag radix2 x - 1)).
  { destruct (Rle_lt_or_eq_dec _ _ B1) as [G|G]; [lra|]. exfalso.
    assert (K : (mag radix2 x - 1 <= v)%Z).
    { apply (isval_ge x v); [exact Hv|]. apply mult_abs_inv. rewrite <- G. apply mult_bpow. lia. }
    lia. }
  destruct (bracket_exists _ Hr) as [l HL].
  exists (mkAtt 0%Z s (mag radix2 x) v (mag radix2 x) n (l + 1)%Z).
  unfold att_ok; cbn [aZ aS aM aV aH aN aL].
  split; [right; split; [exact Hx | reflexivity]|]. split; [exact HS|]. intros _.
  split; [reflexivity|]. split; [exact Hv|]. split; [exact HN|].
  right. split; [split; [lia | reflexivity]|].
  replace (l + 1 - 1)%Z with l by ring. exact HL.
Qed.

(* Uniqueness. M, V, H, N, L depend only on |x|: M = mag x = mag |x|; valuations are unique; N and L
   are the binades of q and r, which are unique (bracket_unique); and V = M - 1 or V < M - 1 picks the
   same branch for both. Z and S are fixed by x = 0 and x > 0. *)
Lemma att_mag_unique : forall x1 x2 t1 t2, att_ok x1 t1 -> att_ok x2 t2 -> x1 <> 0 ->
  Rabs x1 = Rabs x2 ->
  aM t1 = aM t2 /\ aV t1 = aV t2 /\ aH t1 = aH t2 /\ aN t1 = aN t2 /\ aL t1 = aL t2.
Proof.
intros x1 x2 t1 t2 H1 H2 Hx1 E.
assert (Hx2 : x2 <> 0).
{ assert (0 < Rabs x1) by (apply Rabs_pos_lt; exact Hx1). intros K. rewrite K, Rabs_R0 in E. lra. }
destruct (att_nz x1 t1 H1 Hx1) as [M1 [V1 [N1 C1]]].
destruct (att_nz x2 t2 H2 Hx2) as [M2 [V2 [N2 C2]]].
assert (EM : aM t1 = aM t2).
{ rewrite M2. symmetry. apply mag_unique. rewrite <- E. exact (proj1 (att_bin x1 t1 H1 Hx1)). }
assert (EV : aV t1 = aV t2).
{ apply (isval_unique (Rabs x1)); [now apply isval_abs | rewrite E; now apply isval_abs]. }
assert (EN : aN t1 = aN t2).
{ rewrite <- EM, <- E in N2. exact (bracket_unique _ _ _ N1 N2). }
assert (EHL : aH t1 = aH t2 /\ aL t1 = aL t2).
{ destruct C1 as [[A1 [A2 A3]]|[[A1 A2] A3]]; destruct C2 as [[B1 [B2 B3]]|[[B1 B2] B3]];
    try (exfalso; lia).
  - split; lia.
  - split; [lia|]. rewrite <- EM, <- E in B3. exact (bracket_unique' _ _ _ A3 B3). }
destruct EHL as [EH EL]. exact (conj EM (conj EV (conj EH (conj EN EL)))).
Qed.

(* CORRECTED: added the hypothesis x <> 0. att_ok leaves M V H N L of 0 unconstrained, so the original
   `forall x t1 t2, att_ok x t1 -> att_ok x t2 -> t1 = t2` is false: x = 0, t1 = mkAtt 1 0 0 0 0 0 0,
   t2 = mkAtt 1 0 1 0 0 0 0 (both satisfy att_ok 0). For x = 0 only Z and S agree: att_unique_ZS. *)
Lemma att_unique : forall x t1 t2, att_ok x t1 -> att_ok x t2 -> x <> 0 -> t1 = t2.
Proof.
intros x t1 t2 H1 H2 Hx.
destruct (att_mag_unique x x t1 t2 H1 H2 Hx eq_refl) as [EM [EV [EH [EN EL]]]].
assert (EZ : aZ t1 = aZ t2) by (rewrite (att_xnz x t1 H1 Hx), (att_xnz x t2 H2 Hx); reflexivity).
assert (ES : aS t1 = aS t2).
{ destruct (att_S x t1 H1) as [[P1 S1]|[P1 S1]]; destruct (att_S x t2 H2) as [[P2 S2]|[P2 S2]];
    rewrite S1, S2; try reflexivity; exfalso; lra. }
destruct t1, t2; cbn in *. f_equal; assumption.
Qed.

(* Added: the counterexample to the original statement of att_unique, checked. *)
Lemma att_ok_zero : forall m, att_ok 0 (mkAtt 1%Z 0%Z m 0%Z 0%Z 0%Z 0%Z).
Proof.
intros m. unfold att_ok; cbn [aZ aS]. split; [left; split; reflexivity|].
split; [right; split; [lra | reflexivity]|]. intros K. exfalso. apply K. reflexivity.
Qed.

Lemma att_unique_orig_false : ~ (forall x t1 t2, att_ok x t1 -> att_ok x t2 -> t1 = t2).
Proof. intros H. assert (E := H 0 _ _ (att_ok_zero 0%Z) (att_ok_zero 1%Z)). discriminate E. Qed.

(* Added: the part of uniqueness that also holds for x = 0. *)
Lemma att_unique_ZS : forall x t1 t2, att_ok x t1 -> att_ok x t2 -> aZ t1 = aZ t2 /\ aS t1 = aS t2.
Proof.
intros x t1 t2 H1 H2. split.
- destruct (Req_dec x 0) as [E|E].
  + now rewrite (att_x0 x t1 H1 E), (att_x0 x t2 H2 E).
  + now rewrite (att_xnz x t1 H1 E), (att_xnz x t2 H2 E).
- destruct (att_S x t1 H1) as [[P1 S1]|[P1 S1]]; destruct (att_S x t2 H2) as [[P2 S2]|[P2 S2]];
    rewrite S1, S2; try reflexivity; exfalso; lra.
Qed.

Lemma mult_add : forall k x y, mult k x -> mult k y -> mult k (x + y).
Proof. exact mult_plus. Qed.

(** * One number *)

(* For x <> 0: V <= M - 1 (att_bin). q = 2^M - |x| <= 2^M - 2^(M-1) = 2^(M-1) gives N <= M - 1, and q,
   a positive multiple of 2^V, is at least 2^V, so V <= N. A power of two (V = M - 1) has H = M - 1,
   L = V - 1 and q = 2^(M-1), so N = M - 1. Otherwise H = M and r = |x| - 2^(M-1) is in [2^(L-1), 2^L)
   and is a positive multiple of 2^V, so V + 1 <= L; r < 2^M - 2^(M-1) = 2^(M-1) gives L <= M - 1;
   q = 2^(M-1) - r < 2^(M-1) gives N <= M - 2; and if L <= M - 2, q > 2^(M-1) - 2^(M-2) = 2^(M-2),
   so N >= M - 2. *)
Lemma base_facts : forall x t, att_ok x t ->
  (0 <= aZ t <= 1 /\ 0 <= aS t <= 1 /\ (aZ t = 1 -> aS t = 0))%Z /\
  (aZ t = 0 ->
    aV t <= aM t - 1 /\ aM t - 1 <= aH t <= aM t /\
    (aM t - aV t >= 2 -> aH t = aM t) /\ (aM t - aV t <= 1 -> aH t = aM t - 1) /\
    aN t <= aM t - 1 /\ aV t <= aN t /\
    (aM t - aV t >= 2 -> aN t <= aM t - 2) /\ (aM t - aV t <= 1 -> aN t >= aM t - 1) /\
    aL t <= aM t - 1 /\ (aM t - aV t >= 2 -> aL t >= aV t + 1) /\ (aM t - aV t <= 1 -> aL t = aV t - 1) /\
    (aL t >= aM t - 1 -> aN t <= aM t - 2) /\ (aL t <= aM t - 2 -> aN t >= aM t - 2))%Z.
Proof.
intros x t Ha. split.
{ destruct Ha as [HZ [HS _]].
  destruct HZ as [[E1 Z1]|[E1 Z1]]; destruct HS as [[S1 S2]|[S1 S2]]; rewrite Z1, S2;
    try (exfalso; lra); lia. }
intros HZ0. assert (Hx := att_Z0 x t Ha HZ0).
destruct (att_nz x t Ha Hx) as [_ [_ [_ HC]]].
destruct (att_bin x t Ha Hx) as [[B1 B2] [VM _]].
destruct (att_q x t Ha Hx) as [[Q1 Q2] VQ]. unfold qQ in Q1, Q2.
assert (P := bp_P (aM t)).
assert (VN : (aV t <= aN t)%Z).
{ assert (G := isval_bp _ _ VQ). unfold qQ in G.
  rewrite Rabs_pos_eq in G by (generalize (bp_pos (aN t)); lra).
  assert (aV t < aN t + 1)%Z by (apply (lt_bpow radix2); lra). lia. }
assert (NM : (aN t <= aM t - 1)%Z) by (apply (le_bpow radix2); lra).
destruct HC as [[E1 [E2 E3]]|[[E1 E2] [L1 L2]]].
- (* a power of two: q = 2^(M-1), so N = M - 1 *)
  assert (Ex := att_pow x t Ha Hx E1).
  assert (NM' : (aM t - 1 < aN t + 1)%Z) by (apply (lt_bpow radix2); lra).
  repeat split; intros; lia.
- (* not a power of two *)
  destruct (att_r x t Ha Hx) as [_ [_ HR]]. destruct (HR E1) as [_ VR].
  assert (Hl := bp_pos (aL t - 1)).
  assert (NM2 : (aN t < aM t - 1)%Z) by (apply (lt_bpow radix2); lra).
  assert (LM : (aL t - 1 < aM t - 1)%Z) by (apply (lt_bpow radix2); lra).
  assert (VL : (aV t < aL t)%Z).
  { assert (G := isval_bp _ _ VR). unfold qR in G. rewrite Rabs_pos_eq in G by lra.
    apply (lt_bpow radix2). lra. }
  assert (LN : (aL t <= aM t - 2 -> aN t >= aM t - 2)%Z).
  { intros Lle. assert (bp (aL t) <= bp (aM t - 2)) by (apply bpow_le; lia).
    assert (P2 := bp_P (aM t - 1)). replace (aM t - 1 - 1)%Z with (aM t - 2)%Z in P2 by ring.
    assert (aM t - 2 < aN t + 1)%Z by (apply (lt_bpow radix2); lra). lia. }
  repeat split; intros; lia.
Qed.

(* The quantities of a number. *)
(* |x| has magnitude M and valuation V (both invariant under |.|); q and r: att_q and att_r, with
   mag = the exponent above the binade (mag_unique_pos). *)
Lemma qA_ok : forall x t, att_ok x t -> qty_ok (qA x t) (aZ t = 1)%Z (aM t) (aV t).
Proof.
intros x t Ha. unfold qty_ok, qA. split; [apply Rabs_pos|]. split.
- split.
  + intros E. apply (att_x0 x t Ha). destruct (Req_dec x 0) as [E0|E0]; [exact E0|].
    exfalso. exact (Rabs_no_R0 x E0 E).
  + intros E. rewrite (att_Z1 x t Ha E). apply Rabs_R0.
- intros Hn. assert (Hx : x <> 0) by (intros E0; apply Hn; rewrite E0; apply Rabs_R0).
  destruct (att_nz x t Ha Hx) as [HM [HV _]].
  split; [rewrite mag_abs; exact HM | now apply isval_abs].
Qed.

Lemma qQ_ok : forall x t, att_ok x t -> x <> 0 -> qty_ok (qQ x t) False (aN t + 1) (aV t).
Proof.
intros x t Ha Hx. destruct (att_q x t Ha Hx) as [[Q1 Q2] VQ]. assert (P := bp_pos (aN t)).
split; [lra|]. split; [split; [intros E; lra | intros []]|].
intros _. split; [|exact VQ]. symmetry. apply mag_unique_pos.
replace (aN t + 1 - 1)%Z with (aN t) by ring. split; assumption.
Qed.

Lemma qR_ok : forall x t, att_ok x t -> x <> 0 -> qty_ok (qR x t) (aM t - aV t <= 1)%Z (aL t) (aV t).
Proof.
intros x t Ha Hx. destruct (att_r x t Ha Hx) as [R0 [RZ RN]].
destruct (att_bin x t Ha Hx) as [_ [VM _]].
split; [exact R0|]. split.
- split; intros E; [apply RZ in E; lia | apply RZ; lia].
- intros Hr. assert (Lt : (aV t < aM t - 1)%Z).
  { destruct (Z.eq_dec (aV t) (aM t - 1)) as [E|E]; [|lia]. exfalso. apply Hr. now apply RZ. }
  destruct (RN Lt) as [[B1 B2] VR]. split; [|exact VR]. symmetry. apply mag_unique_pos. split; assumption.
Qed.

(** * A sum X = Y + Z of three nonnegative quantities *)

(* A nonzero quantity lies in [2^(m-1), 2^m) and is at least 2^w; one with w >= m - 1 is the power of
   two 2^(m-1) (mult_pow). *)
Lemma qty_nz_iff : forall X z m w, qty_ok X z m w -> (~ z <-> X <> 0).
Proof. intros X z m w [_ [I _]]. split; intros H K; apply H; apply I; exact K. Qed.

Lemma qty_nz : forall X z m w, qty_ok X z m w -> X <> 0 ->
  0 < X /\ bp (m - 1) <= X /\ X < bp m /\ isval X w /\ bp w <= X.
Proof.
intros X z m w [H0 [_ H]] Hx. destruct (H Hx) as [Hm Hw].
assert (A1 := bpow_mag_le radix2 X Hx). assert (A2 := bpow_mag_gt radix2 X).
rewrite Rabs_pos_eq in A1, A2 by exact H0. rewrite <- Hm in A1, A2.
assert (A3 := isval_bp X w Hw). rewrite Rabs_pos_eq in A3 by exact H0.
assert (A0 : 0 < X) by (destruct (Rle_lt_or_eq_dec _ _ H0) as [L|L]; [exact L | now symmetry in L]).
exact (conj A0 (conj A1 (conj A2 (conj Hw A3)))).
Qed.

Lemma qty_pow : forall X z m w, qty_ok X z m w -> X <> 0 -> (w >= m - 1)%Z -> X = bp (m - 1).
Proof.
intros X z m w Q Hx Hw. destruct (qty_nz X z m w Q Hx) as [_ [A1 [A2 [[MW _] _]]]].
apply mult_pow; [apply (mult_le _ w); [lia | exact MW]|]. split; [exact A1|].
replace (m - 1 + 1)%Z with m by ring. exact A2.
Qed.

(* With X = Y + Z and Y, Z >= 0: a nonzero summand is at most X, so its magnitude is at most mX, and X
   is nonzero; X < 2^mY + 2^mZ, so mX <= max(mY, mZ) + 1; with one summand zero, X is the other. If
   Z < 2^(mX-2), then Y = X - Z > 2^(mX-1) - 2^(mX-2) = 2^(mX-2), so Y <> 0 and mY >= mX - 1. If X is
   the power of two 2^(mX-1) (wX >= mX - 1) and both summands are nonzero, both are below 2^(mX-1). *)
Lemma plus_facts : forall X Y Z (zX zY zZ : Prop) mX mY mZ wX wY wZ,
  X = Y + Z -> qty_ok X zX mX wX -> qty_ok Y zY mY wY -> qty_ok Z zZ mZ wZ ->
  (~ zY -> mY <= mX)%Z /\ (~ zZ -> mZ <= mX)%Z /\
  (~ zX -> mX <= mY + 1 \/ mX <= mZ + 1)%Z /\
  (zY -> ~ zZ -> mX <= mZ)%Z /\ (zZ -> ~ zY -> mX <= mY)%Z /\
  (~ zX -> mZ <= mX - 2 -> mY >= mX - 1 /\ ~ zY)%Z /\
  (~ zX -> mY <= mX - 2 -> mZ >= mX - 1 /\ ~ zZ)%Z /\
  (~ zY -> ~ zX) /\ (~ zZ -> ~ zX) /\ (~ zX -> ~ zY \/ ~ zZ) /\
  (* X a power of two: both summands below its binade *)
  (~ zX -> wX >= mX - 1 -> ~ zY -> ~ zZ -> mZ <= mX - 1 /\ mY <= mX - 1)%Z.
Proof.
intros X Y Zq zX zY zZ mX mY mZ wX wY wZ E QX QY QZ.
assert (NX := qty_nz_iff _ _ _ _ QX). assert (NY := qty_nz_iff _ _ _ _ QY).
assert (NZ := qty_nz_iff _ _ _ _ QZ).
assert (PY := proj1 QY). assert (PZ := proj1 QZ).
(* ~zY -> mY <= mX *)
split.
{ intros nY. assert (Hy := proj1 NY nY). destruct (qty_nz _ _ _ _ QY Hy) as [Y1 [Y2 [Y3 _]]].
  assert (Hx : X <> 0) by (intros K; lra). destruct (qty_nz _ _ _ _ QX Hx) as [X1 [X2 [X3 _]]].
  assert (mY - 1 < mX)%Z by (apply (lt_bpow radix2); lra). lia. }
(* ~zZ -> mZ <= mX *)
split.
{ intros nZ. assert (Hz := proj1 NZ nZ). destruct (qty_nz _ _ _ _ QZ Hz) as [T1 [T2 [T3 _]]].
  assert (Hx : X <> 0) by (intros K; lra). destruct (qty_nz _ _ _ _ QX Hx) as [X1 [X2 [X3 _]]].
  assert (mZ - 1 < mX)%Z by (apply (lt_bpow radix2); lra). lia. }
(* ~zX -> mX <= mY + 1 \/ mX <= mZ + 1 *)
split.
{ intros nX. assert (Hx := proj1 NX nX). destruct (qty_nz _ _ _ _ QX Hx) as [X1 [X2 [X3 _]]].
  destruct (Req_dec Y 0) as [Y0|Y0]; [|destruct (Req_dec Zq 0) as [Tz|Tz]].
  - assert (Hz : Zq <> 0) by (intros K; lra). destruct (qty_nz _ _ _ _ QZ Hz) as [T1 [T2 [T3 _]]].
    right. assert (mX - 1 < mZ)%Z by (apply (lt_bpow radix2); lra). lia.
  - destruct (qty_nz _ _ _ _ QY Y0) as [Y1 [Y2 [Y3 _]]].
    left. assert (mX - 1 < mY)%Z by (apply (lt_bpow radix2); lra). lia.
  - destruct (qty_nz _ _ _ _ QY Y0) as [Y1 [Y2 [Y3 _]]].
    destruct (qty_nz _ _ _ _ QZ Tz) as [T1 [T2 [T3 _]]].
    destruct (Z_le_gt_dec mX (mY + 1)) as [L1|L1]; [left; exact L1|].
    destruct (Z_le_gt_dec mX (mZ + 1)) as [L2|L2]; [right; exact L2|]. exfalso.
    assert (bp mY <= bp (mX - 2)) by (apply bpow_le; lia).
    assert (bp mZ <= bp (mX - 2)) by (apply bpow_le; lia).
    assert (P := bp_P (mX - 1)). replace (mX - 1 - 1)%Z with (mX - 2)%Z in P by ring. lra. }
(* zY -> ~zZ -> mX <= mZ *)
split.
{ intros zY' nZ. assert (Y0 : Y = 0) by exact (proj2 (proj1 (proj2 QY)) zY').
  assert (Hz := proj1 NZ nZ). destruct (qty_nz _ _ _ _ QZ Hz) as [T1 [T2 [T3 _]]].
  assert (Hx : X <> 0) by (intros K; lra). destruct (qty_nz _ _ _ _ QX Hx) as [X1 [X2 [X3 _]]].
  assert (mX - 1 < mZ)%Z by (apply (lt_bpow radix2); lra). lia. }
(* zZ -> ~zY -> mX <= mY *)
split.
{ intros zZ' nY. assert (Tz : Zq = 0) by exact (proj2 (proj1 (proj2 QZ)) zZ').
  assert (Hy := proj1 NY nY). destruct (qty_nz _ _ _ _ QY Hy) as [Y1 [Y2 [Y3 _]]].
  assert (Hx : X <> 0) by (intros K; lra). destruct (qty_nz _ _ _ _ QX Hx) as [X1 [X2 [X3 _]]].
  assert (mX - 1 < mY)%Z by (apply (lt_bpow radix2); lra). lia. }
(* ~zX -> mZ <= mX - 2 -> mY >= mX - 1 /\ ~zY *)
split.
{ intros nX Lz. assert (Hx := proj1 NX nX). destruct (qty_nz _ _ _ _ QX Hx) as [X1 [X2 [X3 _]]].
  assert (P := bp_P (mX - 1)). replace (mX - 1 - 1)%Z with (mX - 2)%Z in P by ring.
  assert (Q := bp_pos (mX - 2)).
  assert (Gz : Zq < bp (mX - 2)).
  { destruct (Req_dec Zq 0) as [Tz|Tz]; [lra|]. destruct (qty_nz _ _ _ _ QZ Tz) as [T1 [T2 [T3 _]]].
    assert (bp mZ <= bp (mX - 2)) by (apply bpow_le; lia). lra. }
  assert (Hy : Y <> 0) by (intros K; lra). destruct (qty_nz _ _ _ _ QY Hy) as [Y1 [Y2 [Y3 _]]].
  split; [|exact (proj2 NY Hy)]. assert (mX - 2 < mY)%Z by (apply (lt_bpow radix2); lra). lia. }
(* ~zX -> mY <= mX - 2 -> mZ >= mX - 1 /\ ~zZ *)
split.
{ intros nX Ly. assert (Hx := proj1 NX nX). destruct (qty_nz _ _ _ _ QX Hx) as [X1 [X2 [X3 _]]].
  assert (P := bp_P (mX - 1)). replace (mX - 1 - 1)%Z with (mX - 2)%Z in P by ring.
  assert (Q := bp_pos (mX - 2)).
  assert (Gy : Y < bp (mX - 2)).
  { destruct (Req_dec Y 0) as [Y0|Y0]; [lra|]. destruct (qty_nz _ _ _ _ QY Y0) as [Y1 [Y2 [Y3 _]]].
    assert (bp mY <= bp (mX - 2)) by (apply bpow_le; lia). lra. }
  assert (Hz : Zq <> 0) by (intros K; lra). destruct (qty_nz _ _ _ _ QZ Hz) as [T1 [T2 [T3 _]]].
  split; [|exact (proj2 NZ Hz)]. assert (mX - 2 < mZ)%Z by (apply (lt_bpow radix2); lra). lia. }
(* ~zY -> ~zX *)
split.
{ intros nY. assert (Hy := proj1 NY nY). destruct (qty_nz _ _ _ _ QY Hy) as [Y1 _].
  assert (Hx : X <> 0) by (intros K; lra). exact (proj2 NX Hx). }
(* ~zZ -> ~zX *)
split.
{ intros nZ. assert (Hz := proj1 NZ nZ). destruct (qty_nz _ _ _ _ QZ Hz) as [T1 _].
  assert (Hx : X <> 0) by (intros K; lra). exact (proj2 NX Hx). }
(* ~zX -> ~zY \/ ~zZ *)
split.
{ intros nX. assert (Hx := proj1 NX nX). destruct (Req_dec Y 0) as [Y0|Y0].
  - right. assert (Hz : Zq <> 0) by (intros K; apply Hx; lra). exact (proj2 NZ Hz).
  - left. exact (proj2 NY Y0). }
(* X a power of two *)
{ intros nX Hw nY nZ.
  assert (Hx := proj1 NX nX). assert (Hy := proj1 NY nY). assert (Hz := proj1 NZ nZ).
  assert (EX := qty_pow _ _ _ _ QX Hx Hw).
  destruct (qty_nz _ _ _ _ QY Hy) as [Y1 [Y2 [Y3 _]]]. destruct (qty_nz _ _ _ _ QZ Hz) as [T1 [T2 [T3 _]]].
  assert (mZ - 1 < mX - 1)%Z by (apply (lt_bpow radix2); lra).
  assert (mY - 1 < mX - 1)%Z by (apply (lt_bpow radix2); lra). lia. }
Qed.

(* X a power of two, the summand |z| in the binade just below: the other summand is q_z. *)
(* X = 2^(mX-1) = 2^(M_z), so Y = 2^(M_z) - |z| = q_z, of magnitude N_z + 1 (qQ_ok). *)
Lemma plus_powq : forall X Y z tz (zX zY : Prop) mX mY wX wY,
  X = Y + qA z tz -> qty_ok X zX mX wX -> qty_ok Y zY mY wY -> att_ok z tz ->
  ~ zX -> (wX >= mX - 1)%Z -> ~ zY -> (aZ tz = 0)%Z -> aM tz = (mX - 1)%Z ->
  mY = (aN tz + 1)%Z.
Proof.
intros X Y z tz zX zY mX mY wX wY E QX QY Hz nX HwX nY Zz Mz.
assert (Hx := proj1 (qty_nz_iff _ _ _ _ QX) nX). assert (Hy := proj1 (qty_nz_iff _ _ _ _ QY) nY).
assert (EX := qty_pow X zX mX wX QX Hx HwX).
assert (Hzx := att_Z0 z tz Hz Zz).
assert (EY : Y = qQ z tz) by (unfold qQ, qA in *; rewrite Mz; lra).
destruct (qQ_ok z tz Hz Hzx) as [_ [_ MQ]]. rewrite <- EY in MQ. destruct (MQ Hy) as [MQ' _].
destruct QY as [_ [_ MY]]. destruct (MY Hy) as [MY' _]. rewrite MY', MQ'. reflexivity.
Qed.

(** * Sums of two numbers: the facts used by sum_facts and by the identities below *)

(* Signs: Z = 0 and S give the strict sign; equal S means equal signs, different S opposite signs. *)
Lemma same_sign : forall a b ta tb, att_ok a ta -> att_ok b tb -> a <> 0 -> b <> 0 -> aS ta = aS tb ->
  (0 < a /\ 0 < b) \/ (a < 0 /\ b < 0).
Proof.
intros a b ta tb Ha Hb Ha0 Hb0 ES.
destruct (att_sign_nz a ta Ha Ha0) as [[A1 A2]|[A1 A2]];
  destruct (att_sign_nz b tb Hb Hb0) as [[B1 B2]|[B1 B2]];
  try (left; split; assumption); try (right; split; assumption); exfalso; lia.
Qed.

Lemma opp_sign : forall a b ta tb, att_ok a ta -> att_ok b tb -> a <> 0 -> b <> 0 -> aS ta <> aS tb ->
  (0 < a /\ b < 0) \/ (a < 0 /\ 0 < b).
Proof.
intros a b ta tb Ha Hb Ha0 Hb0 NS.
destruct (att_sign_nz a ta Ha Ha0) as [[A1 A2]|[A1 A2]];
  destruct (att_sign_nz b tb Hb Hb0) as [[B1 B2]|[B1 B2]];
  try (left; split; assumption); try (right; split; assumption); exfalso; lia.
Qed.

(* Same signs add the absolute values; opposite signs subtract them (the larger keeps its sign). *)
Lemma abs_same : forall a b, (0 < a /\ 0 < b) \/ (a < 0 /\ b < 0) -> Rabs (a + b) = Rabs a + Rabs b.
Proof.
intros a b [[A B]|[A B]]; unfold Rabs; destruct (Rcase_abs a), (Rcase_abs b), (Rcase_abs (a + b)); lra.
Qed.

(* The case c = 0: b = -a, so all attributes but S agree (att_mag_unique), and the signs are opposite. *)
Lemma sum_zero : forall a b c ta tb tc, c = a + b -> att_ok a ta -> att_ok b tb -> att_ok c tc ->
  aZ ta = 0%Z -> aZ tb = 0%Z -> aZ tc = 1%Z ->
  (aM ta = aM tb /\ aV ta = aV tb /\ aH ta = aH tb /\ aN ta = aN tb /\ aL ta = aL tb /\
   aS ta + aS tb = 1)%Z.
Proof.
intros a b c ta tb tc E Ha Hb Hc Za Zb Zc.
assert (Ha0 := att_Z0 a ta Ha Za).
assert (Eb : b = - a) by (generalize (att_Z1 c tc Hc Zc); lra).
assert (Eab : Rabs a = Rabs b) by (rewrite Eb, Rabs_Ropp; reflexivity).
destruct (att_mag_unique a b ta tb Ha Hb Ha0 Eab) as [EM [EV [EH [EN EL]]]].
assert (ES : (aS ta + aS tb = 1)%Z).
{ destruct (att_sign_nz a ta Ha Ha0) as [[Pa Sa]|[Pa Sa]].
  - rewrite Sa, (att_S_neg b tb Hb) by lra. reflexivity.
  - rewrite Sa, (att_S_pos b tb Hb) by lra. reflexivity. }
exact (conj EM (conj EV (conj EH (conj EN (conj EL ES))))).
Qed.

(* |c| <= |a| + |b| < 2^Ma + 2^Mb: if Mc >= Ma + 2 and Mc >= Mb + 2 that is at most 2^(Mc-1) <= |c|. *)
Lemma sum_mag_le : forall a b c ta tb tc, c = a + b -> att_ok a ta -> att_ok b tb -> att_ok c tc ->
  aZ ta = 0%Z -> aZ tb = 0%Z -> aZ tc = 0%Z -> (aM tc <= aM ta + 1 \/ aM tc <= aM tb + 1)%Z.
Proof.
intros a b c ta tb tc E Ha Hb Hc Za Zb Zc.
destruct (att_bin a ta Ha (att_Z0 a ta Ha Za)) as [[A1 A2] _].
destruct (att_bin b tb Hb (att_Z0 b tb Hb Zb)) as [[B1 B2] _].
destruct (att_bin c tc Hc (att_Z0 c tc Hc Zc)) as [[C1 C2] _].
assert (T := Rabs_triang a b). rewrite <- E in T.
destruct (Z_le_gt_dec (aM tc) (aM ta + 1)) as [L1|L1]; [left; exact L1|].
destruct (Z_le_gt_dec (aM tc) (aM tb + 1)) as [L2|L2]; [right; exact L2|]. exfalso.
assert (bp (aM ta) <= bp (aM tc - 2)) by (apply bpow_le; lia).
assert (bp (aM tb) <= bp (aM tc - 2)) by (apply bpow_le; lia).
assert (P := bp_P (aM tc - 1)). replace (aM tc - 1 - 1)%Z with (aM tc - 2)%Z in P by ring. lra.
Qed.

(* Valuations: c is a multiple of 2^min(Va, Vb), so Vc >= min(Va, Vb); Va < Vb gives Vc = Va
   (isval_add_lt), and Va = Vb gives Vc >= Va + 1 (isval_add_eq). *)
Lemma sum_val_min : forall a b c ta tb tc, c = a + b -> att_ok a ta -> att_ok b tb -> att_ok c tc ->
  aZ ta = 0%Z -> aZ tb = 0%Z -> aZ tc = 0%Z -> (aV ta <= aV tc \/ aV tb <= aV tc)%Z.
Proof.
intros a b c ta tb tc E Ha Hb Hc Za Zb Zc.
destruct (att_nz a ta Ha (att_Z0 a ta Ha Za)) as [_ [Va _]].
destruct (att_nz b tb Hb (att_Z0 b tb Hb Zb)) as [_ [Vb _]].
destruct (att_nz c tc Hc (att_Z0 c tc Hc Zc)) as [_ [Vc _]].
destruct (Z_le_gt_dec (aV ta) (aV tb)) as [L|L].
- left. apply (isval_ge c _ _ Vc). rewrite E.
  apply mult_plus; [exact (proj1 Va) | apply (mult_le _ (aV tb)); [lia | exact (proj1 Vb)]].
- right. apply (isval_ge c _ _ Vc). rewrite E.
  apply mult_plus; [apply (mult_le _ (aV ta)); [lia | exact (proj1 Va)] | exact (proj1 Vb)].
Qed.

Lemma sum_val_lt : forall a b c ta tb tc, c = a + b -> att_ok a ta -> att_ok b tb -> att_ok c tc ->
  aZ ta = 0%Z -> aZ tb = 0%Z -> (aV ta < aV tb)%Z -> aZ tc = 0%Z /\ aV tc = aV ta.
Proof.
intros a b c ta tb tc E Ha Hb Hc Za Zb L.
destruct (att_nz a ta Ha (att_Z0 a ta Ha Za)) as [_ [Va _]].
destruct (att_nz b tb Hb (att_Z0 b tb Hb Zb)) as [_ [Vb _]].
assert (Vc : isval c (aV ta)).
{ rewrite E. apply isval_add_lt; [exact Va|]. apply (mult_le _ (aV tb)); [lia | exact (proj1 Vb)]. }
assert (Hc0 := isval_ne0 c _ Vc). split; [exact (att_xnz c tc Hc Hc0)|].
destruct (att_nz c tc Hc Hc0) as [_ [Vc' _]]. exact (isval_unique c _ _ Vc' Vc).
Qed.

Lemma sum_val_eq : forall a b c ta tb tc, c = a + b -> att_ok a ta -> att_ok b tb -> att_ok c tc ->
  aZ ta = 0%Z -> aZ tb = 0%Z -> aV ta = aV tb -> aZ tc = 0%Z -> (aV tc >= aV ta + 1)%Z.
Proof.
intros a b c ta tb tc E Ha Hb Hc Za Zb EV Zc.
destruct (att_nz a ta Ha (att_Z0 a ta Ha Za)) as [_ [Va _]].
destruct (att_nz b tb Hb (att_Z0 b tb Hb Zb)) as [_ [Vb _]].
destruct (att_nz c tc Hc (att_Z0 c tc Hc Zc)) as [_ [Vc _]].
rewrite <- EV in Vb. assert (M := isval_add_eq a b _ Va Vb). rewrite <- E in M.
assert (K := isval_ge c _ _ Vc M). lia.
Qed.

(* Same signs: c is nonzero, of the same sign, and |c| = |a| + |b|; with Ma = Mb = M, |c| is in
   [2^M, 2^(M+1)), so Mc = M + 1. *)
Lemma sum_same_sign : forall a b c ta tb tc, c = a + b -> att_ok a ta -> att_ok b tb -> att_ok c tc ->
  aZ ta = 0%Z -> aZ tb = 0%Z -> aS ta = aS tb -> aZ tc = 0%Z /\ aS tc = aS ta.
Proof.
intros a b c ta tb tc E Ha Hb Hc Za Zb ES.
destruct (same_sign a b ta tb Ha Hb (att_Z0 a ta Ha Za) (att_Z0 b tb Hb Zb) ES) as [[A B]|[A B]].
- split; [apply (att_xnz c tc Hc); intros K; lra|].
  rewrite (att_S_pos c tc Hc), (att_S_pos a ta Ha) by lra. reflexivity.
- split; [apply (att_xnz c tc Hc); intros K; lra|].
  rewrite (att_S_neg c tc Hc), (att_S_neg a ta Ha) by lra. reflexivity.
Qed.

Lemma sum_same_eq : forall a b c ta tb tc, c = a + b -> att_ok a ta -> att_ok b tb -> att_ok c tc ->
  aZ ta = 0%Z -> aZ tb = 0%Z -> aS ta = aS tb -> aM ta = aM tb -> aM tc = (aM ta + 1)%Z.
Proof.
intros a b c ta tb tc E Ha Hb Hc Za Zb ES EM.
destruct (sum_same_sign a b c ta tb tc E Ha Hb Hc Za Zb ES) as [Zc _].
assert (Ac := abs_same a b (same_sign a b ta tb Ha Hb (att_Z0 a ta Ha Za) (att_Z0 b tb Hb Zb) ES)).
rewrite <- E in Ac.
destruct (att_bin a ta Ha (att_Z0 a ta Ha Za)) as [[A1 A2] _].
destruct (att_bin b tb Hb (att_Z0 b tb Hb Zb)) as [[B1 B2] _].
destruct (att_bin c tc Hc (att_Z0 c tc Hc Zc)) as [[C1 C2] _].
rewrite <- EM in B1, B2.
assert (P := bp_P (aM ta)). assert (PS := bp_S (aM ta)).
assert (aM ta < aM tc)%Z by (apply (lt_bpow radix2); lra).
assert (aM tc - 1 < aM ta + 1)%Z by (apply (lt_bpow radix2); lra).
lia.
Qed.

(* Opposite signs with Mb < Ma: |b| < 2^Mb <= 2^(Ma-1) <= |a|, so c = a + b is nonzero and has the
   sign of a. If Mb <= Ma - 2 (any signs), |c| >= |a| - |b| > 2^(Ma-1) - 2^(Ma-2) = 2^(Ma-2), so
   Mc >= Ma - 1. *)
Lemma sum_opp_lt : forall a b c ta tb tc, c = a + b -> att_ok a ta -> att_ok b tb -> att_ok c tc ->
  aZ ta = 0%Z -> aZ tb = 0%Z -> aS ta <> aS tb -> (aM tb < aM ta)%Z -> aZ tc = 0%Z /\ aS tc = aS ta.
Proof.
intros a b c ta tb tc E Ha Hb Hc Za Zb NS L.
assert (Ha0 := att_Z0 a ta Ha Za). assert (Hb0 := att_Z0 b tb Hb Zb).
destruct (att_bin a ta Ha Ha0) as [[A1 A2] _]. destruct (att_bin b tb Hb Hb0) as [[B1 B2] _].
assert (bp (aM tb) <= bp (aM ta - 1)) by (apply bpow_le; lia).
assert (AB : Rabs b < Rabs a) by lra.
destruct (opp_sign a b ta tb Ha Hb Ha0 Hb0 NS) as [[Pa Pb]|[Pa Pb]].
- rewrite (Rabs_pos_eq a), (Rabs_left b) in AB by lra.
  split; [apply (att_xnz c tc Hc); intros K; lra|].
  rewrite (att_S_pos c tc Hc), (att_S_pos a ta Ha) by lra. reflexivity.
- rewrite (Rabs_left a), (Rabs_pos_eq b) in AB by lra.
  split; [apply (att_xnz c tc Hc); intros K; lra|].
  rewrite (att_S_neg c tc Hc), (att_S_neg a ta Ha) by lra. reflexivity.
Qed.

Lemma sum_mag_ge : forall a b c ta tb tc, c = a + b -> att_ok a ta -> att_ok b tb -> att_ok c tc ->
  aZ ta = 0%Z -> aZ tb = 0%Z -> (aM tb <= aM ta - 2)%Z -> (aM tc >= aM ta - 1)%Z.
Proof.
intros a b c ta tb tc E Ha Hb Hc Za Zb L.
destruct (att_bin a ta Ha (att_Z0 a ta Ha Za)) as [[A1 A2] _].
destruct (att_bin b tb Hb (att_Z0 b tb Hb Zb)) as [[B1 B2] _].
assert (T := Rabs_triang c (- b)). rewrite Rabs_Ropp in T.
replace (c + - b) with a in T by (rewrite E; ring).
assert (bp (aM tb) <= bp (aM ta - 2)) by (apply bpow_le; lia).
assert (P := bp_P (aM ta - 1)). replace (aM ta - 1 - 1)%Z with (aM ta - 2)%Z in P by ring.
assert (Q := bp_pos (aM ta - 2)).
assert (Hc0 : c <> 0). { intros K. rewrite K, Rabs_R0 in T. lra. }
destruct (att_bin c tc Hc Hc0) as [[C1 C2] _].
assert (aM ta - 2 < aM tc)%Z by (apply (lt_bpow radix2); lra). lia.
Qed.

(* H: 2^(H-1) < |x| <= 2^H (att_H). |c| <= |a| + |b| <= 2^Ha + 2^Hb; if Hc >= Ha + 2 and Hc >= Hb + 2
   that is at most 2^(Hc-1) < |c|. If Ha < Hb, |c| <= 2^(Hb-1) + 2^Hb < 2^(Hb+1), so Mc <= Hb + 1. *)
Lemma sum_H_le : forall a b c ta tb tc, c = a + b -> att_ok a ta -> att_ok b tb -> att_ok c tc ->
  aZ ta = 0%Z -> aZ tb = 0%Z -> aZ tc = 0%Z -> (aH tc <= aH ta + 1 \/ aH tc <= aH tb + 1)%Z.
Proof.
intros a b c ta tb tc E Ha Hb Hc Za Zb Zc.
destruct (att_H a ta Ha (att_Z0 a ta Ha Za)) as [A1 A2].
destruct (att_H b tb Hb (att_Z0 b tb Hb Zb)) as [B1 B2].
destruct (att_H c tc Hc (att_Z0 c tc Hc Zc)) as [C1 C2].
assert (T := Rabs_triang a b). rewrite <- E in T.
destruct (Z_le_gt_dec (aH tc) (aH ta + 1)) as [L1|L1]; [left; exact L1|].
destruct (Z_le_gt_dec (aH tc) (aH tb + 1)) as [L2|L2]; [right; exact L2|]. exfalso.
assert (bp (aH ta) <= bp (aH tc - 2)) by (apply bpow_le; lia).
assert (bp (aH tb) <= bp (aH tc - 2)) by (apply bpow_le; lia).
assert (P := bp_P (aH tc - 1)). replace (aH tc - 1 - 1)%Z with (aH tc - 2)%Z in P by ring. lra.
Qed.

Lemma sum_H_lt : forall a b c ta tb tc, c = a + b -> att_ok a ta -> att_ok b tb -> att_ok c tc ->
  aZ ta = 0%Z -> aZ tb = 0%Z -> (aH ta < aH tb)%Z -> aZ tc = 0%Z -> (aM tc <= aH tb + 1)%Z.
Proof.
intros a b c ta tb tc E Ha Hb Hc Za Zb L Zc.
destruct (att_H a ta Ha (att_Z0 a ta Ha Za)) as [A1 A2].
destruct (att_H b tb Hb (att_Z0 b tb Hb Zb)) as [B1 B2].
destruct (att_bin c tc Hc (att_Z0 c tc Hc Zc)) as [[C1 C2] _].
assert (T := Rabs_triang a b). rewrite <- E in T.
assert (bp (aH ta) <= bp (aH tb - 1)) by (apply bpow_le; lia).
assert (P := bp_P (aH tb)). assert (PS := bp_S (aH tb)). assert (Q := bp_pos (aH tb - 1)).
assert (aM tc - 1 < aH tb + 1)%Z by (apply (lt_bpow radix2); lra). lia.
Qed.

(** * An exact sum c = a + b *)

Section Sum.
Variables a b c : R.
Variables ta tb tc : att.
Hypothesis Hc : c = a + b.
Hypothesis Ha : att_ok a ta.
Hypothesis Hb : att_ok b tb.
Hypothesis Hcc : att_ok c tc.
Hypothesis Ka : exists k, mult k a.
Hypothesis Kb : exists k, mult k b.

(* Each clause is one of the lemmas above, for (a, b) or for (b, a) (c = b + a). With a = 0 and b <> 0,
   c = b and the attributes are those of b (att_unique). *)
(* CORRECTED: the first two clauses get the hypothesis that the other summand is nonzero
   (`aZ ta = 1 -> aZ tb = 0 -> tc = tb`, `aZ tb = 1 -> aZ ta = 0 -> tc = ta`); the original
   `aZ ta = 1 -> tc = tb` is false when a = b = 0, as att_ok leaves M V H N L of 0 unconstrained:
   a = b = c = 0, ta = tb = mkAtt 1 0 0 0 0 0 0, tc = mkAtt 1 0 1 0 0 0 0. The case a = b = 0 is
   sum_facts_zero below. *)
Lemma sum_facts :
  (aZ ta = 1 -> aZ tb = 0 -> tc = tb)%Z /\ (aZ tb = 1 -> aZ ta = 0 -> tc = ta)%Z /\
  (aZ ta = 0 -> aZ tb = 0 -> aZ tc = 1 ->
     aM ta = aM tb /\ aV ta = aV tb /\ aH ta = aH tb /\ aN ta = aN tb /\ aL ta = aL tb /\
     aS ta + aS tb = 1)%Z /\
  (aZ ta = 0 -> aZ tb = 0 -> aZ tc = 0 -> aM tc <= aM ta + 1 \/ aM tc <= aM tb + 1)%Z /\
  (aZ ta = 0 -> aZ tb = 0 -> aZ tc = 0 -> aV ta <= aV tc \/ aV tb <= aV tc)%Z /\
  (aZ ta = 0 -> aZ tb = 0 -> aV ta < aV tb -> aZ tc = 0 /\ aV tc = aV ta)%Z /\
  (aZ ta = 0 -> aZ tb = 0 -> aV tb < aV ta -> aZ tc = 0 /\ aV tc = aV tb)%Z /\
  (aZ ta = 0 -> aZ tb = 0 -> aV ta = aV tb -> aZ tc = 0 -> aV tc >= aV ta + 1)%Z /\
  (aZ ta = 0 -> aZ tb = 0 -> aS ta = aS tb -> aZ tc = 0 /\ aS tc = aS ta)%Z /\
  (aZ ta = 0 -> aZ tb = 0 -> aS ta = aS tb -> aM ta = aM tb -> aM tc = aM ta + 1)%Z /\
  (aZ ta = 0 -> aZ tb = 0 -> aS ta <> aS tb -> aM tb < aM ta -> aZ tc = 0 /\ aS tc = aS ta)%Z /\
  (aZ ta = 0 -> aZ tb = 0 -> aS ta <> aS tb -> aM ta < aM tb -> aZ tc = 0 /\ aS tc = aS tb)%Z /\
  (aZ ta = 0 -> aZ tb = 0 -> aS ta <> aS tb -> aM tb <= aM ta - 2 -> aM tc >= aM ta - 1)%Z /\
  (aZ ta = 0 -> aZ tb = 0 -> aS ta <> aS tb -> aM ta <= aM tb - 2 -> aM tc >= aM tb - 1)%Z /\
  (aZ ta = 0 -> aZ tb = 0 -> aZ tc = 0 -> aH tc <= aH ta + 1 \/ aH tc <= aH tb + 1)%Z /\
  (aZ ta = 0 -> aZ tb = 0 -> aH ta < aH tb -> aZ tc = 0 -> aM tc <= aH tb + 1)%Z /\
  (aZ ta = 0 -> aZ tb = 0 -> aH tb < aH ta -> aZ tc = 0 -> aM tc <= aH ta + 1)%Z.
Proof using Hc Ha Hb Hcc Ka Kb.
assert (Hc' : c = b + a) by (rewrite Hc; ring).
split.
{ intros Za Zb. assert (Ec : c = b) by (rewrite Hc, (att_Z1 a ta Ha Za); ring).
  apply (att_unique b); [rewrite <- Ec; exact Hcc | exact Hb | exact (att_Z0 b tb Hb Zb)]. }
split.
{ intros Zb Za. assert (Ec : c = a) by (rewrite Hc, (att_Z1 b tb Hb Zb); ring).
  apply (att_unique a); [rewrite <- Ec; exact Hcc | exact Ha | exact (att_Z0 a ta Ha Za)]. }
split. { exact (sum_zero a b c ta tb tc Hc Ha Hb Hcc). }
split. { exact (sum_mag_le a b c ta tb tc Hc Ha Hb Hcc). }
split. { exact (sum_val_min a b c ta tb tc Hc Ha Hb Hcc). }
split. { exact (sum_val_lt a b c ta tb tc Hc Ha Hb Hcc). }
split. { intros Za Zb L. exact (sum_val_lt b a c tb ta tc Hc' Hb Ha Hcc Zb Za L). }
split. { exact (sum_val_eq a b c ta tb tc Hc Ha Hb Hcc). }
split. { exact (sum_same_sign a b c ta tb tc Hc Ha Hb Hcc). }
split. { exact (sum_same_eq a b c ta tb tc Hc Ha Hb Hcc). }
split. { exact (sum_opp_lt a b c ta tb tc Hc Ha Hb Hcc). }
split. { intros Za Zb NS L. exact (sum_opp_lt b a c tb ta tc Hc' Hb Ha Hcc Zb Za (not_eq_sym NS) L). }
split. { intros Za Zb _ L. exact (sum_mag_ge a b c ta tb tc Hc Ha Hb Hcc Za Zb L). }
split. { intros Za Zb _ L. exact (sum_mag_ge b a c tb ta tc Hc' Hb Ha Hcc Zb Za L). }
split. { exact (sum_H_le a b c ta tb tc Hc Ha Hb Hcc). }
split. { exact (sum_H_lt a b c ta tb tc Hc Ha Hb Hcc). }
intros Za Zb L Zc. exact (sum_H_lt b a c tb ta tc Hc' Hb Ha Hcc Zb Za L Zc).
Qed.

(* Added: both summands zero, then so is the sum (what remains true of the first two clauses of
   sum_facts in the case they no longer cover). *)
Lemma sum_facts_zero : (aZ ta = 1 -> aZ tb = 1 -> aZ tc = 1 /\ aS tc = 0)%Z.
Proof using Hc Ha Hb Hcc Ka Kb.
intros Za Zb. assert (E : c = 0) by (rewrite Hc, (att_Z1 a ta Ha Za), (att_Z1 b tb Hb Zb); ring).
split; [exact (att_x0 c tc Hcc E) | apply (att_S_neg c tc Hcc); lra].
Qed.

End Sum.

(* Added: the counterexample to the original first clause of sum_facts (aZ ta = 1 -> tc = tb), checked:
   a = b = c = 0 with tc differing from tb in M. *)
Lemma sum_facts_orig_false : ~ (forall a b c ta tb tc, c = a + b -> att_ok a ta -> att_ok b tb ->
  att_ok c tc -> (exists k, mult k a) -> (exists k, mult k b) -> aZ ta = 1%Z -> tc = tb).
Proof.
intros H. assert (K0 : exists k, mult k 0) by (exists 0%Z; apply mult_0).
assert (E := H 0 0 0 _ _ _ ltac:(ring) (att_ok_zero 0%Z) (att_ok_zero 0%Z) (att_ok_zero 1%Z) K0 K0 eq_refl).
discriminate E.
Qed.

(* The identities between the quantities of an exact sum c = u + w (u, w nonzero), case by case; the
   roles of the operands are given, so each lemma serves both orders. *)
Section Cases.
Variables u w c : R.
Variables tu tw tc : att.
Hypothesis Hc : c = u + w.
Hypothesis Hu : att_ok u tu.
Hypothesis Hw : att_ok w tw.
Hypothesis Hcc : att_ok c tc.
Hypothesis Ku : exists k, mult k u.
Hypothesis Kw : exists k, mult k w.
Hypothesis Zu : aZ tu = 0%Z.
Hypothesis Zw : aZ tw = 0%Z.

(* same signs *)
(* Same signs: |c| = |u| + |w|. With Mu = Mw = M, Mc = M + 1 (sum_same_eq), and 2^(M+1) = 2^M + 2^M,
   2^M = 2^(M-1) + 2^(M-1). With Mw < Mu, 2^(Mu-1) <= |u| <= |c| < 2^Mu + 2^(Mu-1) < 2^(Mu+1), so Mc is
   Mu (no carry) or Mu + 1 (carry). Each identity is |c| = |u| + |w| rearranged. *)
Lemma id_same : aS tu = aS tw -> qA c tc = qA u tu + qA w tw.
Proof using Hc Hu Hw Hcc Ku Kw Zu Zw.
intros ES. unfold qA. rewrite Hc. apply abs_same.
exact (same_sign u w tu tw Hu Hw (att_Z0 u tu Hu Zu) (att_Z0 w tw Hw Zw) ES).
Qed.
Lemma id_same_eq : aS tu = aS tw -> aM tu = aM tw ->
  qR c tc = qR u tu + qR w tw /\ qQ c tc = qQ u tu + qQ w tw.
Proof using Hc Hu Hw Hcc Ku Kw Zu Zw.
intros ES EM. assert (A := id_same ES). unfold qA in A.
assert (Mc := sum_same_eq u w c tu tw tc Hc Hu Hw Hcc Zu Zw ES EM).
assert (P := bp_P (aM tu)). assert (PS := bp_S (aM tu)).
unfold qR, qQ. rewrite Mc, <- EM. replace (aM tu + 1 - 1)%Z with (aM tu) by ring. split; lra.
Qed.
Lemma id_same_nocarry : aS tu = aS tw -> (aM tw < aM tu)%Z -> (aM tc <= aM tu)%Z ->
  qR c tc = qR u tu + qA w tw /\ qQ u tu = qQ c tc + qA w tw.
Proof using Hc Hu Hw Hcc Ku Kw Zu Zw.
intros ES Lt Le. assert (A := id_same ES). unfold qA in A.
destruct (sum_same_sign u w c tu tw tc Hc Hu Hw Hcc Zu Zw ES) as [Zc _].
destruct (att_bin u tu Hu (att_Z0 u tu Hu Zu)) as [[U1 U2] _].
destruct (att_bin c tc Hcc (att_Z0 c tc Hcc Zc)) as [[C1 C2] _].
assert (W := Rabs_pos w).
assert (aM tu - 1 < aM tc)%Z by (apply (lt_bpow radix2); lra).
assert (Ec : aM tc = aM tu) by lia.
unfold qR, qQ, qA. rewrite Ec. split; lra.
Qed.
Lemma id_same_carry : aS tu = aS tw -> (aM tw < aM tu)%Z -> (aM tc >= aM tu + 1)%Z ->
  qA w tw = qR c tc + qQ u tu.
Proof using Hc Hu Hw Hcc Ku Kw Zu Zw.
intros ES Lt Ge. assert (A := id_same ES). unfold qA in A.
destruct (sum_same_sign u w c tu tw tc Hc Hu Hw Hcc Zu Zw ES) as [Zc _].
destruct (att_bin u tu Hu (att_Z0 u tu Hu Zu)) as [[U1 U2] _].
destruct (att_bin w tw Hw (att_Z0 w tw Hw Zw)) as [[W1 W2] _].
destruct (att_bin c tc Hcc (att_Z0 c tc Hcc Zc)) as [[C1 C2] _].
assert (bp (aM tw) <= bp (aM tu - 1)) by (apply bpow_le; lia).
assert (P := bp_P (aM tu)). assert (PS := bp_S (aM tu)). assert (Q := bp_pos (aM tu - 1)).
assert (aM tc - 1 < aM tu + 1)%Z by (apply (lt_bpow radix2); lra).
assert (Ec : aM tc = (aM tu + 1)%Z) by lia.
unfold qR, qQ, qA. rewrite Ec. replace (aM tu + 1 - 1)%Z with (aM tu) by ring. lra.
Qed.

(* opposite signs; c of the sign of u, or zero *)
(* Opposite signs, c zero or of the sign of u: |u| = |c| + |w|. With Mw < Mu, c has the sign of u
   (sum_opp_lt) and |c| <= |u| < 2^Mu, so Mc <= Mu. With Mw <= Mu - 2, |c| > 2^(Mu-2), so Mc >= Mu - 1
   (borrow of one binade at most). Each identity is |u| = |c| + |w| rearranged. *)
Lemma id_opp : aS tu <> aS tw -> (aZ tc = 1 \/ aS tc = aS tu)%Z -> qA u tu = qA c tc + qA w tw.
Proof using Hc Hu Hw Hcc Ku Kw Zu Zw.
intros NS [Zc|Sc]; unfold qA.
- assert (Ec := att_Z1 c tc Hcc Zc). replace w with (- u) by lra.
  rewrite Ec, Rabs_R0, Rabs_Ropp. ring.
- destruct (opp_sign u w tu tw Hu Hw (att_Z0 u tu Hu Zu) (att_Z0 w tw Hw Zw) NS) as [[Pu Pw]|[Pu Pw]].
  + assert (Su := att_S_pos u tu Hu Pu).
    assert (Pc : 0 < c) by (destruct (att_S c tc Hcc) as [[K _]|[_ K]]; [exact K | exfalso; lia]).
    rewrite (Rabs_pos_eq u), (Rabs_pos_eq c), (Rabs_left w) by lra. lra.
  + assert (Su := att_S_neg u tu Hu (Rlt_le _ _ Pu)).
    assert (Pc : c <= 0) by (destruct (att_S c tc Hcc) as [[_ K]|[K _]]; [exfalso; lia | exact K]).
    rewrite (Rabs_left u), (Rabs_left1 c), (Rabs_pos_eq w) by lra. lra.
Qed.
Lemma id_opp_eq : aS tu <> aS tw -> aZ tc = 0%Z -> aS tc = aS tu -> aM tu = aM tw ->
  qR u tu = qA c tc + qR w tw /\ qQ w tw = qA c tc + qQ u tu.
Proof using Hc Hu Hw Hcc Ku Kw Zu Zw.
intros NS Zc Sc EM. assert (A := id_opp NS (or_intror Sc)). unfold qA in *.
unfold qR, qQ. rewrite <- EM. split; lra.
Qed.
Lemma id_opp_noborrow : aS tu <> aS tw -> (aM tw < aM tu)%Z -> (aM tc >= aM tu)%Z ->
  qR u tu = qR c tc + qA w tw /\ qQ c tc = qQ u tu + qA w tw.
Proof using Hc Hu Hw Hcc Ku Kw Zu Zw.
intros NS Lt Ge. destruct (sum_opp_lt u w c tu tw tc Hc Hu Hw Hcc Zu Zw NS Lt) as [Zc Sc].
assert (A := id_opp NS (or_intror Sc)). unfold qA in A.
destruct (att_bin u tu Hu (att_Z0 u tu Hu Zu)) as [[U1 U2] _].
destruct (att_bin c tc Hcc (att_Z0 c tc Hcc Zc)) as [[C1 C2] _].
assert (W := Rabs_pos w).
assert (aM tc - 1 < aM tu)%Z by (apply (lt_bpow radix2); lra).
assert (Ec : aM tc = aM tu) by lia.
unfold qR, qQ, qA. rewrite Ec. split; lra.
Qed.
Lemma id_opp_borrow1 : aS tu <> aS tw -> aM tw = (aM tu - 1)%Z -> (aM tc <= aM tu - 1)%Z ->
  qA c tc = qR u tu + qQ w tw.
Proof using Hc Hu Hw Hcc Ku Kw Zu Zw.
intros NS Ew Le.
destruct (sum_opp_lt u w c tu tw tc Hc Hu Hw Hcc Zu Zw NS ltac:(lia)) as [Zc Sc].
assert (A := id_opp NS (or_intror Sc)). unfold qA, qR, qQ in *. rewrite Ew. lra.
Qed.
Lemma id_opp_borrow2 : aS tu <> aS tw -> (aM tw <= aM tu - 2)%Z -> (aM tc <= aM tu - 1)%Z ->
  qA w tw = qQ c tc + qR u tu.
Proof using Hc Hu Hw Hcc Ku Kw Zu Zw.
intros NS Le Lc.
destruct (sum_opp_lt u w c tu tw tc Hc Hu Hw Hcc Zu Zw NS ltac:(lia)) as [Zc Sc].
assert (A := id_opp NS (or_intror Sc)). unfold qA in A.
destruct (att_bin u tu Hu (att_Z0 u tu Hu Zu)) as [[U1 U2] _].
destruct (att_bin w tw Hw (att_Z0 w tw Hw Zw)) as [[W1 W2] _].
destruct (att_bin c tc Hcc (att_Z0 c tc Hcc Zc)) as [[C1 C2] _].
assert (bp (aM tw) <= bp (aM tu - 2)) by (apply bpow_le; lia).
assert (P := bp_P (aM tu - 1)). replace (aM tu - 1 - 1)%Z with (aM tu - 2)%Z in P by ring.
assert (aM tu - 2 < aM tc)%Z by (apply (lt_bpow radix2); lra).
assert (Ec : aM tc = (aM tu - 1)%Z) by lia.
unfold qA, qQ, qR. rewrite Ec. lra.
Qed.

End Cases.

Print Assumptions att_exists.
Print Assumptions att_unique.
Print Assumptions plus_facts.
Print Assumptions sum_facts.
Print Assumptions id_opp_borrow2.
