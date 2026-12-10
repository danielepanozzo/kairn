(* The steps of the four-limb products of the round-up interval in the IEEE model: the operations
   and blocks of the products' listings (gen/kernels/upward_mul_4.kernel) that the sums' listings
   do not have, and the magnitudes of a lane (docs/developer/design/upward-k.md, "The IEEE layer
   at four limbs" and "The minimum precision of the products").

   The sums' steps (IeeeUpward4SumSteps.v) give one operation rounded upward on finite operands
   whose exact result t is at most Omega: finite, at least t, at most every number of the format
   that is at least t and at least -Omega (ustep). Here, the same for the products:
   - umul, ufma, ufms: mul_ru, fma_ru, fms_ru; uprod: a product and its error
     fms_ru(a, b, p), the error at most 0 and the two at least a b;
   - tsa_block: two_sum3_any as the renormalization computes it (the operands ordered by
     magnitude, the sum and two later errors), on all finite operands whose sum is at most
     Omega: the two errors at most 0 and the three at least the operands' sum, whichever
     operand is the larger;
   - fhead_block: fast_two_sum at the head, the same way;
   - lexmax4: the listings' lexicographic maximum of two candidates whose limbs are upper
     expansions is one of them, of the greater value (UpwardKRealInvariant.lexlt_value: for
     canonical lists the lexicographic order of the limbs is the order of the values).

   The magnitudes (section Magnitudes, from precision 4): a later limb of an upper expansion is
   at most 2^(1-p) times the limb before it in magnitude (pair_ratio: |l| < ulp(h) when
   RU(h + l) = h, and l = 0 when h is subnormal); a rounding upward of a number at most B >= 0
   is at most 9/8 B + eta (ru_up: the gap of the format is at most max(eta, 2^(1-p) B)); and
   a number of the format below Omega is at most Omega - U (below_Om), U = 2^(emax-p) the gap of
   the format at Omega. From them plus_products: in a lane whose operands have heads at least 0
   and later limbs at most 0 (plus_kind) and whose leading product p0 q0 is at most 2^emax, every
   product of two later limbs p_i q_j is at most 2^(1-p (i+j-1)) 2U <= U/4 8^(2-i-j). *)
From Stdlib Require Import Reals ZArith List Bool Lia Lra Psatz.
From Flocq Require Import Core Binary.
From Kairn Require Import IeeeVocabulary IeeeExt IeeeDirected IeeeInterval1.
From Kairn Require Import IeeeUpwardVocabulary IeeeUpwardVocabulary2 IeeeUpwardVocabularyK.
From Kairn Require Import IeeeUpwardMax IeeeUpwardOps.
From Kairn Require IeeeOperations IeeeUpwardOperations IeeeUpwardOps2 Upward2RealSum Upward2RealOrder.
From Kairn Require UpwardKReal UpwardKRealInvariant IeeeUpwardKFacts IeeeUpward2Facts.
From Kairn Require IeeeBridge IeeeUpward4Glue IeeeUpward4SumSteps.
From Kairn.Gen Require Statements.
Import ListNotations.
Open Scope R_scope.

(** * Magnitudes *)

Section Magnitudes.
Variable prec emax : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.
Context {prec_lt_emax_ : BinarySingleNaN.Prec_lt_emax prec emax}.

Notation emin := (3 - emax - prec)%Z.
Notation fexp := (FLT_exp emin prec).
Notation format := (generic_format radix2 fexp).
Notation RUf := (round radix2 fexp Zceil).
Notation Om := (omega prec emax).
Notation U := (bpow radix2 (emax - prec)).
Notation T := (bpow radix2 emax).
Notation eta := (bpow radix2 emin).
Notation r := (bpow radix2 (1 - prec)).

Lemma r_pos : 0 < r.
Proof. apply bpow_gt_0. Qed.

Lemma r_le : (4 <= prec)%Z -> r <= / 8.
Proof. intros H. change (/ 8) with (bpow radix2 (-3)). apply bpow_le. lia. Qed.

Lemma r_T : r * T = 2 * U.
Proof.
rewrite <- bpow_plus. replace (1 - prec + emax)%Z with (1 + (emax - prec))%Z by ring.
rewrite bpow_plus. reflexivity.
Qed.

Lemma eta_small : (4 <= prec)%Z -> eta * 128 <= U.
Proof.
intros H. assert (He : (prec < emax)%Z) by exact prec_lt_emax_.
change 128 with (bpow radix2 7). rewrite <- bpow_plus. apply bpow_le. lia.
Qed.

Lemma Om_U' : Om + U = T.
Proof. unfold omega. ring. Qed.

Lemma U_pos' : 0 < U.
Proof. apply bpow_gt_0. Qed.

Lemma U_le_Om : (2 <= prec)%Z -> 2 * U <= Om.
Proof.
intros H. assert (E := Om_U'). assert (P := U_pos').
assert (L : 4 * U <= T).
{ change 4 with (bpow radix2 2). rewrite <- bpow_plus. apply bpow_le. lia. }
lra.
Qed.

(* A rounding upward of a number at most B >= 0 is at most 9/8 B + eta. *)
Lemma ru_up : (4 <= prec)%Z -> forall t B, t <= B -> 0 <= B -> RUf t <= 9 / 8 * B + eta.
Proof.
intros H t B L P.
assert (M := Upward2RealSum.RU_le emin prec t B L).
assert (G := Upward2RealSum.gap_bound emin prec B).
assert (R8 := r_le H).
rewrite Rabs_pos_eq in G by exact P.
assert (E2 : 2 * bpow radix2 (- prec) = r).
{ replace (1 - prec)%Z with (1 + - prec)%Z by ring. rewrite bpow_plus. reflexivity. }
rewrite E2 in G.
assert (Q : r * B <= / 8 * B) by (apply Rmult_le_compat_r; lra).
lra.
Qed.

(* The later limb of an upper-normalized pair: |l| <= 2^(1-p) |h|. *)
Lemma pair_ratio : forall h l : R, format h -> format l -> RUf (h + l) = h -> Rabs l <= r * Rabs h.
Proof.
intros h l Fh Fl E.
destruct (proj1 (UpwardKRealInvariant.unorm_iff emin prec h l Fh) (eq_sym E)) as [Nl Pl].
assert (G : h - pred radix2 fexp h <= ulp radix2 fexp h).
{ destruct (Rlt_or_le 0 h) as [P|P].
  - assert (E1 := pred_plus_ulp radix2 fexp h P Fh).
    assert (L : ulp radix2 fexp (pred radix2 fexp h) <= ulp radix2 fexp h).
    { apply (ulp_le_pos radix2 fexp (pred radix2 fexp h) h).
      - apply (pred_ge_0 radix2 fexp); assumption.
      - apply (pred_le_id radix2 fexp). }
    lra.
  - assert (E1 : pred radix2 fexp h = h - ulp radix2 fexp (- h)).
    { replace h with (- - h) at 1 by ring. rewrite pred_opp, succ_eq_pos by lra. ring. }
    rewrite E1, ulp_opp. lra. }
assert (M := Upward2RealSum.ulp_le_max emin prec h).
assert (E2 : 2 * bpow radix2 (- prec) = r).
{ replace (1 - prec)%Z with (1 + - prec)%Z by ring. rewrite bpow_plus. reflexivity. }
rewrite E2 in M.
assert (A : Rabs l = - l) by (apply Rabs_left1; exact Nl).
assert (Hr : 0 <= r * Rabs h) by (apply Rmult_le_pos; [generalize r_pos; lra | apply Rabs_pos]).
destruct (Rle_or_lt eta (r * Rabs h)) as [C|C].
- rewrite Rmax_right in M by exact C. lra.
- rewrite Rmax_left in M by lra.
  assert (Z : l = 0).
  { apply (Upward2RealOrder.format_small_zero emin prec l Fl). unfold Statements.eta. lra. }
  rewrite Z, Rabs_R0. exact Hr.
Qed.

(* A number of the format in [0, Omega) is at most Omega - U. *)
Lemma below_Om : (2 <= prec)%Z -> forall f, format f -> 0 <= f -> f < Om -> f + U <= Om.
Proof.
intros H2 f F P L. assert (UT := Om_U'). assert (Up := U_pos').
assert (He : (prec < emax)%Z) by exact prec_lt_emax_.
assert (H1 : 2 * U <= bpow radix2 (emax - 1)).
{ change 2 with (bpow radix2 1). rewrite <- bpow_plus. apply bpow_le. lia. }
assert (Th : T = 2 * bpow radix2 (emax - 1)).
{ change 2 with (bpow radix2 1). rewrite <- bpow_plus. f_equal. ring. }
destruct (Rlt_or_le f (bpow radix2 (emax - 1))) as [C|C]; [lra|].
assert (FO : format Om) by exact (IeeeUpward2Facts.upward2_format_omega prec emax).
assert (S := succ_le_lt radix2 fexp f Om F FO L).
rewrite succ_eq_pos in S by exact P.
assert (Uf : ulp radix2 fexp f = U).
{ assert (B := bpow_gt_0 radix2 (emax - 1)).
  rewrite ulp_neq_0 by (apply Rgt_not_eq; lra). unfold cexp. rewrite (mag_unique_pos radix2 f emax).
  - unfold FLT_exp. rewrite Z.max_l by lia. reflexivity.
  - split; [exact C | lra]. }
lra.
Qed.

Definition plus_kind (p0 p1 p2 p3 q0 q1 q2 q3 : R) : Prop :=
  0 <= p0 /\ p1 <= 0 /\ p2 <= 0 /\ p3 <= 0 /\ 0 <= q0 /\ q1 <= 0 /\ q2 <= 0 /\ q3 <= 0 /\
  Rabs p1 <= r * p0 /\ Rabs p2 <= r * Rabs p1 /\ Rabs p3 <= r * Rabs p2 /\
  Rabs q1 <= r * q0 /\ Rabs q2 <= r * Rabs q1 /\ Rabs q3 <= r * Rabs q2.

Definition minus_kind (p0 p1 p2 p3 q0 q1 q2 q3 : R) : Prop :=
  p0 <= 0 /\ p1 <= 0 /\ p2 <= 0 /\ p3 <= 0 /\ 0 <= q0 /\ 0 <= q1 /\ 0 <= q2 /\ 0 <= q3.

Lemma pow_T : (4 <= prec)%Z -> forall k : nat, r ^ S k * T <= 2 * U * (/ 8) ^ k.
Proof.
intros H k. rewrite <- tech_pow_Rmult, Rmult_comm, <- Rmult_assoc.
rewrite (Rmult_comm T r), r_T.
apply Rmult_le_compat_l; [generalize U_pos'; lra|].
apply pow_incr. generalize r_pos (r_le H). lra.
Qed.

(* The products of the later limbs of a lane whose operands have heads >= 0 and later limbs
   <= 0, against U. *)
Lemma plus_products : (4 <= prec)%Z -> forall p0 p1 p2 p3 q0 q1 q2 q3 : R,
  plus_kind p0 p1 p2 p3 q0 q1 q2 q3 -> p0 * q0 <= T ->
  p1 * q1 <= U / 4 /\ p1 * q2 <= U / 32 /\ p2 * q1 <= U / 32 /\
  p2 * q2 <= U / 256 /\ p1 * q3 <= U / 256 /\ p3 * q1 <= U / 256 /\
  p2 * q3 <= U / 2048 /\ p3 * q2 <= U / 2048 /\ p3 * q3 <= U / 16384.
Proof.
intros H p0 p1 p2 p3 q0 q1 q2 q3 [P0 [N1 [N2 [N3 [Q0 [M1 [M2 [M3 [R1 [R2 [R3 [S1 [S2 S3]]]]]]]]]]]]] HT.
assert (Rp := r_pos). assert (Up := U_pos').
rewrite (Rabs_left1 p1) in R1, R2 by exact N1. rewrite (Rabs_left1 p2) in R2, R3 by exact N2.
rewrite (Rabs_left1 p3) in R3 by exact N3.
rewrite (Rabs_left1 q1) in S1, S2 by exact M1. rewrite (Rabs_left1 q2) in S2, S3 by exact M2.
rewrite (Rabs_left1 q3) in S3 by exact M3.
assert (A1 : - p1 <= r ^ 1 * p0) by (rewrite pow_1; exact R1).
assert (A2 : - p2 <= r ^ 2 * p0).
{ apply Rle_trans with (r * - p1); [exact R2|]. replace (r ^ 2 * p0) with (r * (r ^ 1 * p0)) by ring.
  apply Rmult_le_compat_l; lra. }
assert (A3 : - p3 <= r ^ 3 * p0).
{ apply Rle_trans with (r * - p2); [exact R3|]. replace (r ^ 3 * p0) with (r * (r ^ 2 * p0)) by ring.
  apply Rmult_le_compat_l; lra. }
assert (B1 : - q1 <= r ^ 1 * q0) by (rewrite pow_1; exact S1).
assert (B2 : - q2 <= r ^ 2 * q0).
{ apply Rle_trans with (r * - q1); [exact S2|]. replace (r ^ 2 * q0) with (r * (r ^ 1 * q0)) by ring.
  apply Rmult_le_compat_l; lra. }
assert (B3 : - q3 <= r ^ 3 * q0).
{ apply Rle_trans with (r * - q2); [exact S3|]. replace (r ^ 3 * q0) with (r * (r ^ 2 * q0)) by ring.
  apply Rmult_le_compat_l; lra. }
(* p_i q_j = (-p_i) (-q_j) <= r^(i+j) p0 q0 <= r^(i+j) T <= 2 U / 8^(i+j-1) *)
assert (K : forall (a b : R) (i j : nat), 0 <= - a -> - a <= r ^ i * p0 -> 0 <= - b ->
            - b <= r ^ j * q0 -> (1 <= i + j)%nat -> a * b <= 2 * U * (/ 8) ^ (i + j - 1)).
{ intros a b i j Ha Ai Hb Bj Hij.
  replace (a * b) with ((- a) * (- b)) by ring.
  apply Rle_trans with ((r ^ i * p0) * (r ^ j * q0)); [apply Rmult_le_compat; assumption|].
  replace ((r ^ i * p0) * (r ^ j * q0)) with (r ^ (i + j) * (p0 * q0)) by (rewrite pow_add; ring).
  apply Rle_trans with (r ^ (i + j) * T).
  - apply Rmult_le_compat_l; [apply pow_le; lra | exact HT].
  - remember (i + j - 1)%nat as k eqn:Hk. replace (i + j)%nat with (S k) by lia.
    apply pow_T. exact H. }
assert (E2 : 2 * U * (/ 8) ^ (1 + 1 - 1) = U / 4) by (cbn [Nat.add Nat.sub pow]; field).
assert (E3 : 2 * U * (/ 8) ^ (1 + 2 - 1) = U / 32) by (cbn [Nat.add Nat.sub pow]; field).
assert (E3' : 2 * U * (/ 8) ^ (2 + 1 - 1) = U / 32) by (cbn [Nat.add Nat.sub pow]; field).
assert (E4 : 2 * U * (/ 8) ^ (2 + 2 - 1) = U / 256) by (cbn [Nat.add Nat.sub pow]; field).
assert (E4' : 2 * U * (/ 8) ^ (1 + 3 - 1) = U / 256) by (cbn [Nat.add Nat.sub pow]; field).
assert (E4'' : 2 * U * (/ 8) ^ (3 + 1 - 1) = U / 256) by (cbn [Nat.add Nat.sub pow]; field).
assert (E5 : 2 * U * (/ 8) ^ (2 + 3 - 1) = U / 2048) by (cbn [Nat.add Nat.sub pow]; field).
assert (E5' : 2 * U * (/ 8) ^ (3 + 2 - 1) = U / 2048) by (cbn [Nat.add Nat.sub pow]; field).
assert (E6 : 2 * U * (/ 8) ^ (3 + 3 - 1) = U / 16384) by (cbn [Nat.add Nat.sub pow]; field).
split; [rewrite <- E2; apply (K p1 q1 1%nat 1%nat); first [lra | lia]|].
split; [rewrite <- E3; apply (K p1 q2 1%nat 2%nat); first [lra | lia]|].
split; [rewrite <- E3'; apply (K p2 q1 2%nat 1%nat); first [lra | lia]|].
split; [rewrite <- E4; apply (K p2 q2 2%nat 2%nat); first [lra | lia]|].
split; [rewrite <- E4'; apply (K p1 q3 1%nat 3%nat); first [lra | lia]|].
split; [rewrite <- E4''; apply (K p3 q1 3%nat 1%nat); first [lra | lia]|].
split; [rewrite <- E5; apply (K p2 q3 2%nat 3%nat); first [lra | lia]|].
split; [rewrite <- E5'; apply (K p3 q2 3%nat 2%nat); first [lra | lia]|].
rewrite <- E6; apply (K p3 q3 3%nat 3%nat); first [lra | lia].
Qed.

End Magnitudes.

(** * Operations and blocks *)

Section MulSteps.
Variable prec emax : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.
Context {prec_lt_emax_ : BinarySingleNaN.Prec_lt_emax prec emax}.

Notation float := (binary_float prec emax).
Notation nan_of := {x : float | is_nan prec emax x = true}.
Variable nan_plus nan_minus nan_mult : float -> float -> nan_of.
Variable nan_fma : float -> float -> float -> nan_of.
Variable nan_opp nan_abs : float -> nan_of.
Variable min_nl max_nl : float -> float -> float.
Hypothesis min_ok : IeeeUpwardOperations.min_nl_ok prec emax min_nl.
Hypothesis max_ok : IeeeUpwardOperations.max_nl_ok prec emax max_nl.
(* Every lemma takes all the variables above, in this order: one signature for the lanes. *)
Local Set Default Proof Using "All".

Notation emin := (3 - emax - prec)%Z.
Notation fexp := (FLT_exp emin prec).
Notation format := (generic_format radix2 fexp).
Notation RUf := (round radix2 fexp Zceil).
Notation Om := (omega prec emax).
Notation xv := (@xval prec emax).
Notation add_ru := (IeeeUpwardOperations.add_ru prec emax nan_plus).
Notation sub_ru := (IeeeUpwardOperations.sub_ru prec emax nan_minus).
Notation mul_ru := (IeeeUpwardOperations.mul_ru prec emax nan_mult).
Notation fma_ru := (IeeeUpwardOperations.fma_ru prec emax nan_fma).
Notation fms_ru := (IeeeUpwardOperations.fms_ru prec emax nan_opp nan_fma).
Notation flt := (IeeeOperations.lt prec emax).
Notation feq := (IeeeOperations.eq prec emax).
Notation fabs := (IeeeOperations.abs prec emax nan_abs).
Notation cmax := (IeeeUpwardOperations.cmax prec emax).
Notation U := (bpow radix2 (emax - prec)).
Notation T := (bpow radix2 emax).
Notation eta := (bpow radix2 emin).

Local Notation ustep := (IeeeUpward4SumSteps.ustep prec emax nan_plus nan_minus nan_abs min_nl max_nl min_ok max_ok).
Local Notation uadd := (IeeeUpward4SumSteps.uadd prec emax nan_plus nan_minus nan_abs min_nl max_nl min_ok max_ok).
Local Notation usub := (IeeeUpward4SumSteps.usub prec emax nan_plus nan_minus nan_abs min_nl max_nl min_ok max_ok).
Local Notation val_fmt := (IeeeUpward4SumSteps.val_fmt prec emax nan_plus nan_minus nan_abs min_nl max_nl min_ok max_ok).
Local Notation val_Om := (IeeeUpward4SumSteps.val_Om prec emax nan_plus nan_minus nan_abs min_nl max_nl min_ok max_ok).
Local Notation Om_pos := (IeeeUpward4SumSteps.Om_pos prec emax nan_plus nan_minus nan_abs min_nl max_nl min_ok max_ok).
Local Notation upper_exp_4 := (IeeeUpward4SumSteps.upper_exp_4 prec emax nan_plus nan_minus nan_abs min_nl max_nl min_ok max_ok).

Lemma umul : forall z a b : float, z = mul_ru a b -> finite a -> finite b -> val a * val b <= Om ->
  finite z /\ val a * val b <= val z /\
  (forall g : R, format g -> - Om <= g -> val a * val b <= g -> val z <= g).
Proof.
intros z a b -> Fa Fb K.
destruct (ustep (mul_ru a b) (val a * val b) (mul_ru_finite prec emax nan_mult a b Fa Fb) K)
  as [F [L [G _]]].
split; [exact F|]. split; [exact L|exact G].
Qed.

Lemma ufma : forall z a b c : float, z = fma_ru a b c -> finite a -> finite b -> finite c ->
  val a * val b + val c <= Om ->
  finite z /\ val a * val b + val c <= val z /\
  (forall g : R, format g -> - Om <= g -> val a * val b + val c <= g -> val z <= g).
Proof.
intros z a b c -> Fa Fb Fc K.
destruct (ustep (fma_ru a b c) (val a * val b + val c)
            (IeeeUpwardOps2.fma_ru_finite prec emax nan_fma a b c Fa Fb Fc) K) as [F [L [G _]]].
split; [exact F|]. split; [exact L|exact G].
Qed.

Lemma ufms : forall z a b c : float, z = fms_ru a b c -> finite a -> finite b -> finite c ->
  val a * val b - val c <= Om ->
  finite z /\ val a * val b - val c <= val z /\
  (forall g : R, format g -> - Om <= g -> val a * val b - val c <= g -> val z <= g).
Proof.
intros z a b c -> Fa Fb Fc K.
destruct (ustep (fms_ru a b c) (val a * val b - val c)
            (IeeeUpwardOps2.fms_ru_finite prec emax nan_opp nan_fma a b c Fa Fb Fc) K) as [F [L [G _]]].
split; [exact F|]. split; [exact L|exact G].
Qed.

(* A finite result of an operation rounded upward: its exact value is at most Omega. *)
Lemma ufin_le : forall (z : float) (t : R), xv z = xru prec emax (XFin t) -> finite z -> t <= Om.
Proof.
intros z t E F. rewrite (xru_real prec emax) in E. change (IeeeBridge.Omega prec emax) with Om in E.
destruct (Rlt_bool_spec Om t) as [C|C]; [|exact C].
rewrite (upward_xval_finite prec emax z F) in E. discriminate E.
Qed.

(* The test of a leading product, lt(abs(p), const max), passed: p is finite, below Omega in
   magnitude, and so is the exact product. *)
Lemma utest : forall p a b : float, p = mul_ru a b -> flt (fabs p) cmax = true -> finite a -> finite b ->
  finite p /\ Rabs (val p) < Om /\ val a * val b <= Om.
Proof.
intros p a b Ep K Fa Fb.
destruct (proj1 (IeeeUpwardOps2.lt_abs_cmax prec emax nan_abs p) K) as [Fp Lp].
split; [exact Fp|]. split; [exact Lp|].
apply (ufin_le p); [rewrite Ep; exact (mul_ru_finite prec emax nan_mult a b Fa Fb) | exact Fp].
Qed.

(* A product and its error: p = RU(a b), e = RU(a b - p) <= 0, p + e >= a b. *)
Lemma uprod : forall p e a b : float, p = mul_ru a b -> e = fms_ru a b p -> finite a -> finite b ->
  val a * val b <= Om ->
  finite p /\ finite e /\ val e <= 0 /\ val a * val b <= val p + val e /\
  (forall g : R, format g -> - Om <= g -> val a * val b <= g -> val p <= g).
Proof.
intros p e a b Ep Ee Fa Fb K.
destruct (umul p a b Ep Fa Fb K) as [Fp [Lp Gp]].
assert (Op := Om_pos).
destruct (ufms e a b p Ee Fa Fb Fp ltac:(lra)) as [Fe [Le Ge]].
assert (Ne : val e <= 0) by (apply Ge; [apply generic_format_0 | lra | lra]).
split; [exact Fp|]. split; [exact Fe|]. split; [exact Ne|]. split; [lra|exact Gp].
Qed.

(* The same with a value at most 0. *)
Lemma uprod_nonpos : forall p e a b : float, p = mul_ru a b -> e = fms_ru a b p -> finite a -> finite b ->
  val a * val b <= 0 ->
  finite p /\ finite e /\ val p <= 0 /\ val e <= 0 /\ val a * val b <= val p + val e.
Proof.
intros p e a b Ep Ee Fa Fb K. assert (Op := Om_pos).
destruct (uprod p e a b Ep Ee Fa Fb ltac:(lra)) as [Fp [Fe [Ne [L G]]]].
assert (Np : val p <= 0) by (apply G; [apply generic_format_0 | lra | lra]).
repeat split; assumption.
Qed.

(* One product or one step of the chain, at most a bound B in [0, U]: at most 9/8 B + eta. *)
Lemma umul_le : (4 <= prec)%Z -> forall z a b : float, z = mul_ru a b -> finite a -> finite b ->
  forall B, val a * val b <= B -> 0 <= B -> B <= U ->
  finite z /\ val a * val b <= val z /\ val z <= 9 / 8 * B + eta.
Proof.
intros H4 z a b Ez Fa Fb B L P BU.
assert (UO := U_le_Om prec emax ltac:(lia)). assert (Up := U_pos' prec emax).
destruct (umul z a b Ez Fa Fb ltac:(lra)) as [Fz [Lz Gz]].
split; [exact Fz|]. split; [exact Lz|].
assert (RG := Upward2RealSum.RU_ge emin prec B).
apply Rle_trans with (RUf B).
- apply Gz; [apply (Upward2RealSum.RU_fmt emin prec) | generalize Om_pos; lra | lra].
- apply (ru_up prec emax); [exact H4 | lra | exact P].
Qed.

Lemma ufma_le : (4 <= prec)%Z -> forall z a b c : float, z = fma_ru a b c -> finite a -> finite b ->
  finite c -> forall B, val a * val b + val c <= B -> 0 <= B -> B <= U ->
  finite z /\ val a * val b + val c <= val z /\ val z <= 9 / 8 * B + eta.
Proof.
intros H4 z a b c Ez Fa Fb Fc B L P BU.
assert (UO := U_le_Om prec emax ltac:(lia)). assert (Up := U_pos' prec emax).
destruct (ufma z a b c Ez Fa Fb Fc ltac:(lra)) as [Fz [Lz Gz]].
split; [exact Fz|]. split; [exact Lz|].
assert (RG := Upward2RealSum.RU_ge emin prec B).
apply Rle_trans with (RUf B).
- apply Gz; [apply (Upward2RealSum.RU_fmt emin prec) | generalize Om_pos; lra | lra].
- apply (ru_up prec emax); [exact H4 | lra | exact P].
Qed.

Lemma ufma_nonpos : forall z a b c : float, z = fma_ru a b c -> finite a -> finite b -> finite c ->
  val a * val b + val c <= 0 ->
  finite z /\ val z <= 0 /\ val a * val b + val c <= val z.
Proof.
intros z a b c Ez Fa Fb Fc K. assert (Op := Om_pos).
destruct (ufma z a b c Ez Fa Fb Fc ltac:(lra)) as [Fz [Lz Gz]].
split; [exact Fz|]. split; [apply Gz; [apply generic_format_0 | lra | lra]|exact Lz].
Qed.

(* two_sum3_any with the operands ordered by magnitude, big and small: s = RU(big + small),
   d = RU(big - s), y = RU(d + small), g = RU(d - y), k = RU(g + small). On finite big and small
   whose sum is at most Omega: y and k at most 0, s + y + k at least big + small. *)
Lemma tsa_core : forall big small s d y g k : float,
  s = add_ru big small -> d = sub_ru big s -> y = add_ru d small -> g = sub_ru d y ->
  k = add_ru g small -> finite big -> finite small -> val big + val small <= Om ->
  finite s /\ finite y /\ finite k /\ val y <= 0 /\ val k <= 0 /\
  val big + val small <= val s + val y + val k /\
  (forall h : R, format h -> - Om <= h -> val big + val small <= h -> val s <= h).
Proof.
intros big small s d y g k Es Ed Ey Eg Ek Fb Fs0 K.
assert (Op := Om_pos). assert (Kb := val_Om big). assert (Ks := val_Om small).
destruct (uadd s big small Es Fb Fs0 K) as [Fs [Ls [Gs _]]].
destruct (usub d big s Ed Fb Fs ltac:(lra)) as [Fd [Ld [Gd _]]].
assert (D : val d <= - val small).
{ apply Gd; [apply generic_format_opp, val_fmt | lra | lra]. }
destruct (uadd y d small Ey Fd Fs0 ltac:(lra)) as [Fy [Ly [Gy _]]].
assert (Y : val y <= 0) by (apply Gy; [apply generic_format_0 | lra | lra]).
destruct (usub g d y Eg Fd Fy ltac:(lra)) as [Fg [Lg [Gg _]]].
assert (G : val g <= - val small).
{ apply Gg; [apply generic_format_opp, val_fmt | lra | lra]. }
destruct (uadd k g small Ek Fg Fs0 ltac:(lra)) as [Fk [Lk [Gk _]]].
assert (Kk : val k <= 0) by (apply Gk; [apply generic_format_0 | lra | lra]).
split; [exact Fs|]. split; [exact Fy|]. split; [exact Fk|]. split; [exact Y|]. split; [exact Kk|].
split; [lra|exact Gs].
Qed.

Lemma tsa_block : forall (a b : float) (c : bool) (big small s d y g k : float),
  big = (if c then a else b) -> small = (if c then b else a) ->
  s = add_ru big small -> d = sub_ru big s -> y = add_ru d small -> g = sub_ru d y ->
  k = add_ru g small -> finite a -> finite b -> val a + val b <= Om ->
  finite s /\ finite y /\ finite k /\ val y <= 0 /\ val k <= 0 /\
  val a + val b <= val s + val y + val k /\
  (forall h : R, format h -> - Om <= h -> val a + val b <= h -> val s <= h).
Proof.
intros a b c big small s d y g k Eb Esm Es Ed Ey Eg Ek Fa Fb K.
destruct c; subst big small.
- exact (tsa_core a b s d y g k Es Ed Ey Eg Ek Fa Fb K).
- rewrite (Rplus_comm (val a) (val b)) in *.
  exact (tsa_core b a s d y g k Es Ed Ey Eg Ek Fb Fa K).
Qed.

(* fast_two_sum at the head: s = RU(a + b), d = RU(a - s), e = RU(d + b). *)
Lemma fhead_block : forall a b s d e : float,
  s = add_ru a b -> d = sub_ru a s -> e = add_ru d b -> finite a -> finite b -> val a + val b <= Om ->
  finite s /\ finite e /\ val e <= 0 /\ val a + val b <= val s + val e.
Proof.
intros a b s d e Es Ed Ee Fa Fb K.
assert (Op := Om_pos). assert (Ka := val_Om a). assert (Kb := val_Om b).
destruct (uadd s a b Es Fa Fb K) as [Fs [Ls _]].
destruct (usub d a s Ed Fa Fs ltac:(lra)) as [Fd [Ld [Gd _]]].
assert (D : val d <= - val b).
{ apply Gd; [apply generic_format_opp, val_fmt | lra | lra]. }
destruct (uadd e d b Ee Fd Fb ltac:(lra)) as [Fe [Le [Ge _]]].
assert (E : val e <= 0) by (apply Ge; [apply generic_format_0 | lra | lra]).
split; [exact Fs|]. split; [exact Fe|]. split; [exact E|lra].
Qed.

(* The lexicographic maximum of two candidates (k, h) of four limbs, as the listings compute it:
   k where h < k at the first limb where they differ, else h. *)
Lemma lexmax4 :
  forall (k0 k1 k2 k3 h0 h1 h2 h3 : float) (b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 : bool)
         (m0 m1 m2 m3 : float),
  b1 = flt h0 k0 -> b2 = flt h1 k1 -> b3 = flt h2 k2 -> b4 = flt h3 k3 ->
  b5 = feq k0 h0 -> b6 = feq k1 h1 -> b7 = feq k2 h2 ->
  b8 = andb b7 b4 -> b9 = orb b3 b8 -> b10 = andb b6 b9 -> b11 = orb b2 b10 -> b12 = andb b5 b11 ->
  b13 = orb b1 b12 ->
  m0 = (if b13 then k0 else h0) -> m1 = (if b13 then k1 else h1) ->
  m2 = (if b13 then k2 else h2) -> m3 = (if b13 then k3 else h3) ->
  upper_exp [k0; k1; k2; k3] -> upper_exp [h0; h1; h2; h3] ->
  ([m0; m1; m2; m3] = [k0; k1; k2; k3] \/ [m0; m1; m2; m3] = [h0; h1; h2; h3]) /\
  val_k [k0; k1; k2; k3] <= val_k [m0; m1; m2; m3] /\
  val_k [h0; h1; h2; h3] <= val_k [m0; m1; m2; m3].
Proof.
intros k0 k1 k2 k3 h0 h1 h2 h3 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 m0 m1 m2 m3
  E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 E13 Em0 Em1 Em2 Em3 Ck Ch.
destruct (upper_exp_4 _ _ _ _ Ck) as [Fk0 [Fk1 [Fk2 [Fk3 _]]]].
destruct (upper_exp_4 _ _ _ _ Ch) as [Fh0 [Fh1 [Fh2 [Fh3 _]]]].
rewrite (IeeeUpward4Glue.g_lt b1 h0 k0 E1 Fh0 Fk0) in E13.
rewrite (IeeeUpward4Glue.g_lt b2 h1 k1 E2 Fh1 Fk1) in E11.
rewrite (IeeeUpward4Glue.g_lt b3 h2 k2 E3 Fh2 Fk2) in E9.
rewrite (IeeeUpward4Glue.g_lt b4 h3 k3 E4 Fh3 Fk3) in E8.
rewrite (IeeeUpward4Glue.g_eq b5 k0 h0 E5 Fk0 Fh0) in E12.
rewrite (IeeeUpward4Glue.g_eq b6 k1 h1 E6 Fk1 Fh1) in E10.
rewrite (IeeeUpward4Glue.g_eq b7 k2 h2 E7 Fk2 Fh2) in E8.
subst b8 b9 b10 b11 b12.
assert (Lb : b13 = true <->
  UpwardKRealInvariant.lexlt [val h0; val h1; val h2; val h3] [val k0; val k1; val k2; val k3]).
{ rewrite E13. cbn [UpwardKRealInvariant.lexlt].
  destruct (Rlt_bool_spec (val h0) (val k0)); destruct (Rlt_bool_spec (val h1) (val k1));
  destruct (Rlt_bool_spec (val h2) (val k2)); destruct (Rlt_bool_spec (val h3) (val k3));
  destruct (Req_bool_spec (val k0) (val h0)); destruct (Req_bool_spec (val k1) (val h1));
  destruct (Req_bool_spec (val k2) (val h2)); cbn [orb andb];
  split; intros Hb; try discriminate Hb; try reflexivity; intuition lra. }
assert (Vk : val_k [k0; k1; k2; k3] = UpwardKReal.lsum [val k0; val k1; val k2; val k3])
  by apply IeeeUpwardKFacts.val_k_lsum.
assert (Vh : val_k [h0; h1; h2; h3] = UpwardKReal.lsum [val h0; val h1; val h2; val h3])
  by apply IeeeUpwardKFacts.val_k_lsum.
assert (Ck' := IeeeUpwardKFacts.upper_exp_canonical prec emax _ Ck).
assert (Ch' := IeeeUpwardKFacts.upper_exp_canonical prec emax _ Ch).
cbn [map] in Ck', Ch'.
subst m0 m1 m2 m3. destruct b13.
- assert (L := UpwardKRealInvariant.lexlt_value emin prec _ _ Ch' Ck' eq_refl (proj1 Lb eq_refl)).
  split; [left; reflexivity|]. rewrite Vk, Vh. lra.
- assert (N : ~ UpwardKRealInvariant.lexlt [val h0; val h1; val h2; val h3]
                                         [val k0; val k1; val k2; val k3])
    by (intros H; discriminate (proj2 Lb H)).
  split; [right; reflexivity|]. rewrite Vk, Vh.
  destruct (UpwardKRealInvariant.lex_total [val h0; val h1; val h2; val h3]
              [val k0; val k1; val k2; val k3] eq_refl) as [H|[H|H]].
  + elim (N H).
  + rewrite H. lra.
  + assert (L := UpwardKRealInvariant.lexlt_value emin prec _ _ Ck' Ch' eq_refl H). lra.
Qed.

End MulSteps.
