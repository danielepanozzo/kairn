(* The square root of an interval with bounds of one limb, in the IEEE model, on all values:
   interval_sqrt_1 (stage S3 of docs/developer/design/operation-list-plan.md; the design is
   docs/developer/design/enclosure-divsqrt.md).

   Notation: as IeeeInterval1.v. X = [a, b] is the operand, as extended real numbers; the exact
   range is the set of the sqrt x for x in X with x >= 0 (IEEE 1788: the range of a function is
   over its domain, so the part of X below 0 is ignored). It is rset a b below, the set of the
   generated statement. T is 2^(2 prec) eta, as in IeeeIntervalDiv1.v.

   What is proved (interval_sqrt_1_correct, the generated statement of
   proofs/gen/IeeeStatements.v), for a canonical operand, from precision 2, in every format:
     I1  the result Z is canonical;
     I2  Z is empty exactly when the exact range is: X empty, or X below 0;
     I3  sqrt x is a member of Z for every member x >= 0 of X, unbounded operands included;
     I4  when the exact range is not empty, with lo and hi its lower and upper bounds: the lower
         bound of Z is the rounding down of lo in the format with overflow or the number of the
         format before it, the upper bound the rounding up of hi or the number after it; and they
         are the two roundings when each finite bound of X is at most 0 or at least T
         (radicand_large);
     I5  Z is bounded exactly when the exact range is not empty and every member of it is at
         most Omega in magnitude (for every operand; the statement asks a bounded operand).

   The proofs. One bound (sqrt_low_finite, sqrt_high_finite): the kernel's s = RN(sqrt a) and
   r = RN(s s - a) by one fms, which does not overflow (s s - a is at most 1 in magnitude for
   a <= 1, and at most a for a > 1, where sqrt a is in the normal range and s is within a
   relative u of it); a nonzero r has the sign of s s - a, which is that of s - sqrt a; r = 0 with
   a >= T means s s = a (IeeeIntervalDiv1.exact_remainder with q = d = s), so s = sqrt a. The
   lower bound of the range is sqrt of the larger of a and 0 (the kernel takes +0 for a <= 0,
   whose root is exact), its upper bound sqrt b, or +infinity for b = +infinity (whose root is
   +infinity, with a NaN remainder that fails every test). IeeeIntervalDiv1.result_of_range
   gives I1 to I5. *)
From Stdlib Require Import Reals ZArith Bool Lia Lra Psatz.
From Flocq Require Import Core Relative Binary.
From Kairn.Gen Require Import Model Statements IeeeStatements.
From Kairn Require Import IeeeBridge IeeeVocabulary IeeeOps IeeeExt.
From Kairn Require Import IeeeDirected IeeeDirectedProd IeeeIntervalVocabulary IeeeInterval1.
From Kairn Require Import IeeeDivSqrtOps IeeeIntervalDiv1.
From Kairn Require IeeeOperations.
From Kairn.Gen Require IeeeModel.
Open Scope R_scope.

(** * The exact range of the square root *)

Definition rset (a b : xreal) : R -> Prop :=
  range_1 (fun x : R => sqrt x) (fun x : R => xmember a b x /\ 0 <= x).

(* X below or at 0 at its lower end, and at or above 0 at its upper end: the lower bound is 0,
   the root of the member 0. *)
Lemma rset_lower_0 :
  forall a b : xreal, xle a (XFin 0) = true -> xle (XFin 0) b = true ->
  range_lower (rset a b) (XFin 0).
Proof.
intros a b A B. split.
- intros z [x [[_ P] E]]. cbv beta in E. rewrite E. cbn [xle]. apply Rle_bool_true. apply sqrt_pos.
- intros t Ht. cbn [xlt] in Ht. apply Rlt_bool_inv in Ht. exists (sqrt 0). split.
  + exists 0. split; [split; [split; [exact A|exact B]|lra]|reflexivity].
  + rewrite sqrt_0. exact Ht.
Qed.

(* X with a lower bound ra > 0: the lower bound is sqrt ra. *)
Lemma rset_lower_pos :
  forall (ra : R) (b : xreal), 0 < ra -> xnonempty (XFin ra) b ->
  range_lower (rset (XFin ra) b) (XFin (sqrt ra)).
Proof.
intros ra b P N. split.
- intros z [x [[[X1 _] _] E]]. cbv beta in E. rewrite E. cbn [xle] in X1 |- *.
  apply Rle_bool_inv in X1. apply Rle_bool_true. apply sqrt_le_1_alt. exact X1.
- intros t Ht. cbn [xlt] in Ht. apply Rlt_bool_inv in Ht. exists (sqrt ra). split; [|exact Ht].
  exists ra. split; [split; [exact (xmember_lower ra b N)|lra]|reflexivity].
Qed.

(* X with a finite upper bound rb >= 0: the upper bound is sqrt rb. *)
Lemma rset_upper_fin :
  forall (a : xreal) (rb : R), 0 <= rb -> xnonempty a (XFin rb) ->
  range_upper (rset a (XFin rb)) (XFin (sqrt rb)).
Proof.
intros a rb P N. split.
- intros z [x [[[_ X2] _] E]]. cbv beta in E. rewrite E. cbn [xle] in X2 |- *.
  apply Rle_bool_inv in X2. apply Rle_bool_true. apply sqrt_le_1_alt. exact X2.
- intros t Ht. cbn [xlt] in Ht. apply Rlt_bool_inv in Ht. exists (sqrt rb). split; [|exact Ht].
  exists rb. split; [split; [exact (xmember_upper a rb N)|exact P]|reflexivity].
Qed.

(* X unbounded above: so is the range. *)
Lemma rset_upper_inf :
  forall a : xreal, xnonempty a (XInf false) -> range_upper (rset a (XInf false)) (XInf false).
Proof.
intros a N. split.
- intros z _. reflexivity.
- intros t _. destruct (xnonempty_member a (XInf false) N) as [m [M1 _]].
  set (k := Rabs t + 1).
  assert (K0 : 0 < k) by (unfold k; generalize (Rabs_pos t); lra).
  set (x := Rmax (Rmax m 0) (k * k)).
  assert (X1 : m <= x) by (unfold x; generalize (Rmax_l (Rmax m 0) (k * k)) (Rmax_l m 0); lra).
  assert (X2 : 0 <= x) by (unfold x; generalize (Rmax_l (Rmax m 0) (k * k)) (Rmax_r m 0); lra).
  assert (X3 : k * k <= x) by (unfold x; apply Rmax_r).
  exists (sqrt x). split.
  + exists x. split; [split; [split|exact X2]|reflexivity].
    * apply xle_trans with (XFin m); [exact M1|]. cbn [xle]. apply Rle_bool_true. exact X1.
    * reflexivity.
  + apply Rlt_le_trans with k.
    * unfold k. generalize (Rle_abs t). lra.
    * rewrite <- (sqrt_square k) by lra. apply sqrt_le_1_alt. exact X3.
Qed.

Section IeeeIntervalSqrt1.
Variable prec emax : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.
Context {prec_lt_emax_ : BinarySingleNaN.Prec_lt_emax prec emax}.

Notation float := (binary_float prec emax).
Notation nan_of := {x : float | is_nan prec emax x = true}.
Variable nan_opp : float -> nan_of.
Variable nan_fma : float -> float -> float -> nan_of.
Variable nan_sqrt : float -> nan_of.

Hypothesis prec_ge_2 : (2 <= prec)%Z.

Notation emin := (3 - emax - prec)%Z.
Notation fexp := (FLT_exp emin prec).
Notation format := (generic_format radix2 fexp).
Notation rnd := (round radix2 fexp (Znearest tie_even)).
Notation rdn := (round radix2 fexp Zfloor).
Notation rup := (round radix2 fexp Zceil).
Notation fin x := (is_finite prec emax x = true).
Notation b2r := (B2R prec emax).
Notation neg := (IeeeOperations.neg prec emax nan_opp).
Notation fms := (IeeeOperations.fms prec emax nan_opp nan_fma).
Notation fsqrt := (IeeeOperations.sqrt prec emax nan_sqrt).
Notation flt := (IeeeOperations.lt prec emax).
Notation fle := (IeeeOperations.le prec emax).
Notation feq := (IeeeOperations.eq prec emax).
Notation fsucc := (IeeeOperations.succ prec emax).
Notation fpred := (IeeeOperations.pred prec emax).
Notation pzero := (IeeeOperations.pzero prec emax).
Notation pinf := (IeeeOperations.pinf prec emax).
Notation ninf := (B754_infinity prec emax true).
Notation xv := (@xval prec emax).
Notation Om := (Omega prec emax).
Notation cT := (IeeeModel.up_interval_div_1_0 prec emax).
Notation T := (bpow radix2 (2 * prec + emin)).
Notation interval_sqrt_1 := (IeeeModel.interval_sqrt_1 prec emax nan_opp nan_fma nan_sqrt).

Let Hprec : (0 < prec)%Z.
Proof. exact prec_gt_0_. Qed.
Let Hemax : (prec < emax)%Z.
Proof. exact prec_lt_emax_. Qed.

(** * Real numbers *)

Lemma rnd_nonneg : forall v : R, 0 <= v -> 0 <= rnd v.
Proof.
intros v H. assert (K : rnd 0 <= rnd v) by (apply round_le; auto with typeclass_instances).
rewrite round_0 in K by auto with typeclass_instances. exact K.
Qed.

Lemma rpos : forall e : R, 0 < rnd e -> 0 < e.
Proof.
intros e H. apply Rnot_le_lt. intros K.
assert (A : rnd e <= rnd 0) by (apply round_le; auto with typeclass_instances).
rewrite round_0 in A by auto with typeclass_instances. lra.
Qed.

Lemma rneg : forall e : R, rnd e < 0 -> e < 0.
Proof.
intros e H. apply Rnot_le_lt. intros K.
assert (A : rnd 0 <= rnd e) by (apply round_le; auto with typeclass_instances).
rewrite round_0 in A by auto with typeclass_instances. lra.
Qed.

Lemma one_le_Omega : 1 <= Om.
Proof.
unfold Omega.
assert (E1 : bpow radix2 emax = 2 * bpow radix2 (emax - 1)).
{ replace emax with (emax - 1 + 1)%Z at 1 by ring. rewrite bpow_plus.
  change (bpow radix2 1) with 2. ring. }
assert (E2 : bpow radix2 (emax - prec) <= bpow radix2 (emax - 1)) by (apply bpow_le; lia).
assert (E3 : 1 <= bpow radix2 (emax - 1)) by (change 1 with (bpow radix2 0); apply bpow_le; lia).
lra.
Qed.

(* A root that is exact on the remainder: s s = a for s = RN(sqrt a) gives s = sqrt a. *)
Lemma sq_exact :
  forall aa : R, format aa -> 0 <= aa ->
  rnd (rnd (sqrt aa) * rnd (sqrt aa) + - aa) = 0 ->
  andb (Req_bool (rnd (rnd (sqrt aa) * rnd (sqrt aa) + - aa)) 0)
       (negb (orb (Req_bool aa 0) (Rle_bool T aa))) = false ->
  rnd (sqrt aa) = sqrt aa.
Proof.
intros aa Fa Pa A H.
rewrite A, Req_bool_true, andb_true_l in H by reflexivity.
apply negb_false_iff, orb_true_iff in H. destruct H as [H|H].
- apply Req_bool_true_inv in H. rewrite H, sqrt_0. apply round_0; auto with typeclass_instances.
- apply Rle_bool_inv in H.
  assert (Fs : format (rnd (sqrt aa))) by (apply generic_format_round; auto with typeclass_instances).
  assert (S0 : 0 <= rnd (sqrt aa)) by (apply rnd_nonneg; apply sqrt_pos).
  assert (X := exact_remainder prec emax prec_ge_2 _ _ _ Fs Fs Fa
                 ltac:(rewrite Rabs_pos_eq by exact Pa; exact H) A).
  rewrite <- (sqrt_square (rnd (sqrt aa))) by exact S0. f_equal. lra.
Qed.

(* The tests of the listing on real numbers: step down (slow_test) or up (shigh_test). *)
Definition slow_test (re aa : R) : bool :=
  orb (Rlt_bool 0 re) (andb (Req_bool re 0) (negb (orb (Req_bool aa 0) (Rle_bool T aa)))).

Definition shigh_test (re aa : R) : bool :=
  orb (Rlt_bool re 0) (andb (Req_bool re 0) (negb (orb (Req_bool aa 0) (Rle_bool T aa)))).

Lemma small_test :
  forall re aa : R,
  andb (Req_bool re 0) (negb (orb (Req_bool aa 0) (Rle_bool T aa))) = true ->
  aa <> 0 /\ aa < T.
Proof.
intros re aa H. apply andb_true_iff in H. destruct H as [_ H].
apply negb_true_iff, orb_false_iff in H. destruct H as [H1 H2].
split; [exact (Req_bool_false_inv _ _ H1)|exact (Rle_bool_false_inv _ _ H2)].
Qed.

Lemma slow_test_spec :
  forall aa : R, format aa -> 0 <= aa ->
  (slow_test (rnd (rnd (sqrt aa) * rnd (sqrt aa) + - aa)) aa = true ->
   sqrt aa < rnd (sqrt aa) \/ (aa <> 0 /\ aa < T)) /\
  (slow_test (rnd (rnd (sqrt aa) * rnd (sqrt aa) + - aa)) aa = false ->
   rnd (sqrt aa) <= sqrt aa).
Proof.
intros aa Fa Pa.
assert (Q0 : 0 <= sqrt aa) by apply sqrt_pos.
assert (QQ : sqrt aa * sqrt aa = aa) by (apply sqrt_sqrt; exact Pa).
assert (S0 : 0 <= rnd (sqrt aa)) by (apply rnd_nonneg; exact Q0).
unfold slow_test. split.
- intros H. apply orb_true_iff in H. destruct H as [H|H].
  + left. apply Rlt_bool_inv in H. apply rpos in H.
    apply Rnot_le_lt. intros K.
    assert (rnd (sqrt aa) * rnd (sqrt aa) <= sqrt aa * sqrt aa) by (apply Rmult_le_compat; lra).
    lra.
  + right. exact (small_test _ _ H).
- intros H. apply orb_false_iff in H. destruct H as [H1 H3]. apply Rlt_bool_false_inv in H1.
  destruct (Rle_lt_or_eq_dec _ 0 H1) as [A|A].
  + apply rneg in A. apply Rnot_lt_le. intros K.
    assert (sqrt aa * sqrt aa <= rnd (sqrt aa) * rnd (sqrt aa)) by (apply Rmult_le_compat; lra).
    lra.
  + assert (X := sq_exact aa Fa Pa A H3). lra.
Qed.

Lemma shigh_test_spec :
  forall aa : R, format aa -> 0 <= aa ->
  (shigh_test (rnd (rnd (sqrt aa) * rnd (sqrt aa) + - aa)) aa = true ->
   rnd (sqrt aa) < sqrt aa \/ (aa <> 0 /\ aa < T)) /\
  (shigh_test (rnd (rnd (sqrt aa) * rnd (sqrt aa) + - aa)) aa = false ->
   sqrt aa <= rnd (sqrt aa)).
Proof.
intros aa Fa Pa.
assert (Q0 : 0 <= sqrt aa) by apply sqrt_pos.
assert (QQ : sqrt aa * sqrt aa = aa) by (apply sqrt_sqrt; exact Pa).
assert (S0 : 0 <= rnd (sqrt aa)) by (apply rnd_nonneg; exact Q0).
unfold shigh_test. split.
- intros H. apply orb_true_iff in H. destruct H as [H|H].
  + left. apply Rlt_bool_inv in H. apply rneg in H.
    apply Rnot_le_lt. intros K.
    assert (sqrt aa * sqrt aa <= rnd (sqrt aa) * rnd (sqrt aa)) by (apply Rmult_le_compat; lra).
    lra.
  + right. exact (small_test _ _ H).
- intros H. apply orb_false_iff in H. destruct H as [H1 H3]. apply Rlt_bool_false_inv in H1.
  destruct (Rle_lt_or_eq_dec 0 _ H1) as [A|A].
  + apply rpos in A. apply Rnot_lt_le. intros K.
    assert (rnd (sqrt aa) * rnd (sqrt aa) <= sqrt aa * sqrt aa) by (apply Rmult_le_compat; lra).
    lra.
  + symmetry in A. assert (X := sq_exact aa Fa Pa A H3). lra.
Qed.

(** * The listing's lines *)

Definition stest_low (r a : float) : bool :=
  orb (flt pzero r) (andb (feq r pzero) (negb (orb (feq a pzero) (fle cT a)))).

Definition stest_high (r a : float) : bool :=
  orb (flt r pzero) (andb (feq r pzero) (negb (orb (feq a pzero) (fle cT a)))).

Definition sqrt_low (a : float) : float :=
  if stest_low (fms (fsqrt a) (fsqrt a) a) a then fpred (fsqrt a) else fsqrt a.

Definition sqrt_high (a : float) : float :=
  if stest_high (fms (fsqrt a) (fsqrt a) a) a then fsucc (fsqrt a) else fsqrt a.

Lemma interval_sqrt_1_eq :
  forall xl xu : float,
  interval_sqrt_1 xl xu =
  (if andb (flt xl pinf) (fle pzero xu) then sqrt_low (if flt pzero xl then xl else pzero) else pinf,
   if andb (flt xl pinf) (fle pzero xu) then sqrt_high xu else neg pinf).
Proof. intros xl xu. reflexivity. Qed.

Lemma stest_low_finite :
  forall r a : float, fin r -> fin a ->
  stest_low r a = slow_test (b2r r) (b2r a).
Proof.
intros r a Fr Fa. destruct (cT_spec prec emax prec_ge_2) as [Fc Vc].
unfold stest_low, slow_test.
rewrite (lt_finite prec emax pzero r eq_refl Fr), (eq_finite prec emax r pzero Fr eq_refl),
        (eq_finite prec emax a pzero Fa eq_refl), (le_finite prec emax cT a Fc Fa), Vc.
reflexivity.
Qed.

Lemma stest_high_finite :
  forall r a : float, fin r -> fin a ->
  stest_high r a = shigh_test (b2r r) (b2r a).
Proof.
intros r a Fr Fa. destruct (cT_spec prec emax prec_ge_2) as [Fc Vc].
unfold stest_high, shigh_test.
rewrite (lt_finite prec emax r pzero Fr eq_refl), (eq_finite prec emax r pzero Fr eq_refl),
        (eq_finite prec emax a pzero Fa eq_refl), (le_finite prec emax cT a Fc Fa), Vc.
reflexivity.
Qed.

(* The root of a finite number at least 0 is finite. *)
Lemma sqrt_fin :
  forall x : float, fin x -> 0 <= b2r x -> fin (fsqrt x) /\ b2r (fsqrt x) = rnd (sqrt (b2r x)).
Proof.
intros x Fx Px. destruct (sqrt_correct prec emax nan_sqrt x) as [E F]. split; [|exact E].
rewrite F. destruct x as [s|s|s p H|[|] m e H]; try discriminate Fx; trivial.
generalize (finite_sign_neg prec emax m e H). lra.
Qed.

(* The remainder s s - a does not overflow. *)
Lemma sqrt_remainder_finite :
  forall a : float, fin a -> 0 <= b2r a ->
  fin (fms (fsqrt a) (fsqrt a) a) /\
  b2r (fms (fsqrt a) (fsqrt a) a) = rnd (rnd (sqrt (b2r a)) * rnd (sqrt (b2r a)) + - b2r a).
Proof.
intros a Fa Pa. destruct (sqrt_fin a Fa Pa) as [Fs Vs].
destruct (fms_spec prec emax nan_opp nan_fma (fsqrt a) (fsqrt a) a Fs Fs Fa) as [Ir Vr].
rewrite Vs in Ir, Vr.
assert (B : Rabs (rnd (sqrt (b2r a)) * rnd (sqrt (b2r a)) + - b2r a) <= Om).
{ assert (Ba := b2r_Omega prec emax a). assert (O1 := one_le_Omega).
  assert (Q0 : 0 <= sqrt (b2r a)) by apply sqrt_pos.
  assert (QQ : sqrt (b2r a) * sqrt (b2r a) = b2r a) by (apply sqrt_sqrt; exact Pa).
  assert (S0 : 0 <= rnd (sqrt (b2r a))) by (apply rnd_nonneg; exact Q0).
  destruct (Rle_or_lt (b2r a) 1) as [A1|A1].
  - (* a <= 1: both s s and a are in [0, 1] *)
    assert (Q1 : sqrt (b2r a) <= 1) by (rewrite <- sqrt_1; apply sqrt_le_1_alt; exact A1).
    assert (F1 : format 1).
    { change 1 with (bpow radix2 0). apply generic_format_bpow. unfold FLT_exp. lia. }
    assert (S1 : rnd (sqrt (b2r a)) <= 1) by (apply round_le_generic; auto with typeclass_instances).
    assert (P1 : rnd (sqrt (b2r a)) * rnd (sqrt (b2r a)) <= 1) by nra.
    assert (P0 : 0 <= rnd (sqrt (b2r a)) * rnd (sqrt (b2r a))) by nra.
    apply Rabs_le. lra.
  - (* a > 1: sqrt a is in the normal range, and s is within a relative u of it *)
    assert (Q1 : 1 < sqrt (b2r a)) by (rewrite <- sqrt_1; apply sqrt_lt_1_alt; lra).
    assert (N : bpow radix2 (emin + prec - 1) <= Rabs (sqrt (b2r a))).
    { rewrite (Rabs_pos_eq (sqrt (b2r a))) by exact Q0.
      assert (bpow radix2 (emin + prec - 1) <= 1) by (change 1 with (bpow radix2 0); apply bpow_le; lia).
      lra. }
    generalize (relative_error_N_FLT radix2 emin prec prec_gt_0_ tie_even (sqrt (b2r a)) N).
    rewrite (Rabs_pos_eq (sqrt (b2r a))) by exact Q0.
    set (uu := / 2 * bpow radix2 (- prec + 1)).
    assert (U0 : 0 <= uu) by (unfold uu; generalize (bpow_ge_0 radix2 (- prec + 1)); lra).
    assert (U1 : uu <= / 4).
    { unfold uu. assert (bpow radix2 (- prec + 1) <= / 2)
        by (change (/ 2) with (bpow radix2 (-1)); apply bpow_le; lia). lra. }
    intros K.
    set (s := rnd (sqrt (b2r a))) in *. set (r := sqrt (b2r a)) in *.
    assert (E : s * s + - b2r a = (s - r) * (s + r)) by (rewrite <- QQ; ring).
    assert (K2 : Rabs (s + r) <= uu * r + 2 * r).
    { replace (s + r) with ((s - r) + 2 * r) by ring.
      apply Rle_trans with (1 := Rabs_triang _ _).
      rewrite (Rabs_pos_eq (2 * r)) by lra. lra. }
    rewrite E, Rabs_mult.
    apply Rle_trans with ((uu * r) * (uu * r + 2 * r)).
    + apply Rmult_le_compat; [apply Rabs_pos|apply Rabs_pos|exact K|exact K2].
    + replace ((uu * r) * (uu * r + 2 * r)) with ((uu * uu + 2 * uu) * (r * r)) by ring.
      rewrite QQ.
      assert (C : uu * uu + 2 * uu <= 1) by nra.
      apply Rle_trans with (1 * b2r a); [apply Rmult_le_compat_r; lra|lra]. }
assert (F : fin (fms (fsqrt a) (fsqrt a) a)) by (apply Ir; now apply (rnd_le_Omega prec emax)).
split; [exact F|exact (Vr F)].
Qed.

(* The lower output on a finite radicand at least 0: the rounding down of its root, or, for a
   radicand above 0 and below T, the number before it. *)
Lemma sqrt_low_finite :
  forall a : float, fin a -> 0 <= b2r a ->
  xv (sqrt_low a) = xrd prec emax (XFin (sqrt (b2r a))) \/
  (b2r a <> 0 /\ b2r a < T /\
   xv (sqrt_low a) = xpred prec emax (xrd prec emax (XFin (sqrt (b2r a))))).
Proof.
intros a Fa Pa.
assert (Fba := b2r_format prec emax a).
generalize (Omega_lt_top prec emax) (Omega_gt_0 prec emax). intros OT O0.
unfold sqrt_low.
destruct (sqrt_fin a Fa Pa) as [Fq Vq].
destruct (sqrt_remainder_finite a Fa Pa) as [Fr Vr].
rewrite (stest_low_finite _ _ Fr Fa), Vr.
assert (Fq' : format (b2r (fsqrt a))) by apply b2r_format.
assert (Bq := b2r_Omega prec emax (fsqrt a)).
assert (Cq : b2r (fsqrt a) = rdn (sqrt (b2r a)) \/ b2r (fsqrt a) = rup (sqrt (b2r a)))
  by (rewrite Vq; apply round_DN_or_UP; auto with typeclass_instances).
destruct (low_cases prec emax (sqrt (b2r a)) (b2r (fsqrt a)) Fq' Cq) as [Above Below].
destruct (slow_test_spec (b2r a) Fba Pa) as [Ltrue Lfalse].
assert (Step : sqrt (b2r a) < b2r (fsqrt a) ->
               xv (fpred (fsqrt a)) = xrd prec emax (XFin (sqrt (b2r a)))).
{ intros A. specialize (Above A).
  destruct (pred_finite prec emax (fsqrt a) Fq) as [[F [V L]]|[N L]].
  - rewrite (xval_fin prec emax _ F), V, Above. symmetry. apply (xrd_finite prec emax).
    rewrite <- Above. split; [exact L|].
    generalize (pred_le_id radix2 fexp (b2r (fsqrt a))). lra.
  - rewrite N, xval_inf. symmetry. apply (xrd_low prec emax). rewrite <- Above. exact L. }
assert (Keep : b2r (fsqrt a) <= sqrt (b2r a) ->
               XFin (b2r (fsqrt a)) = xrd prec emax (XFin (sqrt (b2r a)))).
{ intros A. specialize (Below A). rewrite (xrd_finite prec emax (sqrt (b2r a))).
  - now rewrite <- Below.
  - rewrite <- Below. split; lra. }
destruct (slow_test (rnd (rnd (sqrt (b2r a)) * rnd (sqrt (b2r a)) + - b2r a)) (b2r a)) eqn:Sd.
- destruct (Ltrue eq_refl) as [A|[Nz Sm]].
  + left. rewrite <- Vq in A. exact (Step A).
  + destruct (Rlt_le_dec (sqrt (b2r a)) (b2r (fsqrt a))) as [A|A].
    * left. exact (Step A).
    * right. split; [exact Nz|split; [exact Sm|]].
      rewrite (xv_fpred prec emax _ Fq). f_equal. exact (Keep A).
- left. rewrite (xval_fin prec emax _ Fq). apply Keep. rewrite Vq. exact (Lfalse eq_refl).
Qed.

Lemma sqrt_high_finite :
  forall a : float, fin a -> 0 <= b2r a ->
  xv (sqrt_high a) = xru prec emax (XFin (sqrt (b2r a))) \/
  (b2r a <> 0 /\ b2r a < T /\
   xv (sqrt_high a) = xsucc prec emax (xru prec emax (XFin (sqrt (b2r a))))).
Proof.
intros a Fa Pa.
assert (Fba := b2r_format prec emax a).
generalize (Omega_lt_top prec emax) (Omega_gt_0 prec emax). intros OT O0.
unfold sqrt_high.
destruct (sqrt_fin a Fa Pa) as [Fq Vq].
destruct (sqrt_remainder_finite a Fa Pa) as [Fr Vr].
rewrite (stest_high_finite _ _ Fr Fa), Vr.
assert (Fq' : format (b2r (fsqrt a))) by apply b2r_format.
assert (Bq := b2r_Omega prec emax (fsqrt a)).
assert (Cq : b2r (fsqrt a) = rdn (sqrt (b2r a)) \/ b2r (fsqrt a) = rup (sqrt (b2r a)))
  by (rewrite Vq; apply round_DN_or_UP; auto with typeclass_instances).
destruct (high_cases prec emax (sqrt (b2r a)) (b2r (fsqrt a)) Fq' Cq) as [Below Above].
destruct (shigh_test_spec (b2r a) Fba Pa) as [Htrue Hfalse].
assert (Step : b2r (fsqrt a) < sqrt (b2r a) ->
               xv (fsucc (fsqrt a)) = xru prec emax (XFin (sqrt (b2r a)))).
{ intros A. specialize (Below A).
  destruct (succ_finite prec emax (fsqrt a) Fq) as [[F [V L]]|[N L]].
  - rewrite (xval_fin prec emax _ F), V, Below. symmetry. apply (xru_finite prec emax).
    rewrite <- Below. split; [|exact L].
    generalize (succ_ge_id radix2 fexp (b2r (fsqrt a))). lra.
  - assert (Hp : xv pinf = XInf false) by reflexivity.
    rewrite N, Hp. symmetry. apply (xru_high prec emax). rewrite <- Below. exact L. }
assert (Keep : sqrt (b2r a) <= b2r (fsqrt a) ->
               XFin (b2r (fsqrt a)) = xru prec emax (XFin (sqrt (b2r a)))).
{ intros A. specialize (Above A). rewrite (xru_finite prec emax (sqrt (b2r a))).
  - now rewrite <- Above.
  - rewrite <- Above. split; lra. }
destruct (shigh_test (rnd (rnd (sqrt (b2r a)) * rnd (sqrt (b2r a)) + - b2r a)) (b2r a)) eqn:Sd.
- destruct (Htrue eq_refl) as [A|[Nz Sm]].
  + left. rewrite <- Vq in A. exact (Step A).
  + destruct (Rlt_le_dec (b2r (fsqrt a)) (sqrt (b2r a))) as [A|A].
    * left. exact (Step A).
    * right. split; [exact Nz|split; [exact Sm|]].
      rewrite (xv_fsucc prec emax _ Fq). f_equal. exact (Keep A).
- left. rewrite (xval_fin prec emax _ Fq). apply Keep. rewrite Vq. exact (Hfalse eq_refl).
Qed.

(* +infinity: its root is +infinity, with a NaN remainder. *)
Lemma sqrt_high_pinf : xv (sqrt_high (B754_infinity prec emax false)) = XInf false.
Proof. reflexivity. Qed.

(* The condition radicand_large of the claim, for one limb. *)
Definition sqrt_large (n : float) : Prop := fin n -> b2r n <= 0 \/ T <= b2r n.

(* A radicand below T has a root below 2^(emax - 1). *)
Lemma small_root :
  forall aa : R, 0 <= aa -> aa < T -> Rabs (sqrt aa) < bpow radix2 (emax - 1).
Proof.
intros aa P S. rewrite Rabs_pos_eq by apply sqrt_pos.
assert (T1 : T <= bpow radix2 (emax - 1)) by (apply bpow_le; lia).
assert (E1 : 1 <= bpow radix2 (emax - 1)) by (change 1 with (bpow radix2 0); apply bpow_le; lia).
destruct (Rle_or_lt aa 1) as [A|A].
- destruct (Rle_lt_or_eq_dec aa 1 A) as [B|B].
  + assert (sqrt aa < 1) by (rewrite <- sqrt_1; apply sqrt_lt_1_alt; lra). lra.
  + assert (K : 1 < T) by lra. rewrite B, sqrt_1.
    assert (1 < bpow radix2 (emax - 1)) by lra. lra.
- assert (sqrt aa <= aa).
  { rewrite <- (sqrt_square aa) at 2 by lra. apply sqrt_le_1_alt. nra. }
  lra.
Qed.

(** * The kernel *)

Lemma xlt_0_inf : forall a : xreal, xlt (XFin 0) a = true -> xlt a (XInf false) = true -> exists r, a = XFin r /\ 0 < r.
Proof.
intros [|[|]|r] A B; cbn [xlt negb andb] in A, B; try discriminate A; try discriminate B.
exists r. split; [reflexivity|now apply Rlt_bool_inv].
Qed.

Lemma interval_sqrt_1_all :
  forall xl xu : float, interval_1 xl xu ->
  let '(zl, zu) := interval_sqrt_1 xl xu in
  interval_1 zl zu /\
  (interval_empty_1 zl zu <-> forall z : R, ~ rset (xv xl) (xv xu) z) /\
  (forall z : R, rset (xv xl) (xv xu) z -> in_interval_1 zl zu z) /\
  ((exists z : R, rset (xv xl) (xv xu) z) -> forall lo hi : xreal,
     range_lower (rset (xv xl) (xv xu)) lo ->
     range_upper (rset (xv xl) (xv xu)) hi ->
     xle (xpred prec emax (xrd prec emax lo)) (xv zl) = true /\
     xle (xv zl) (xrd prec emax lo) = true /\
     xle (xru prec emax hi) (xv zu) = true /\
     xle (xv zu) (xsucc prec emax (xru prec emax hi)) = true /\
     (sqrt_large xl /\ sqrt_large xu -> xv zl = xrd prec emax lo /\ xv zu = xru prec emax hi)) /\
  (interval_bounded_1 zl zu <-> (exists z : R, rset (xv xl) (xv xu) z) /\
     (forall z : R, rset (xv xl) (xv xu) z -> Rabs z <= omega prec emax)).
Proof.
intros xl xu IX. rewrite interval_sqrt_1_eq. cbv beta iota.
apply (result_of_range prec emax prec_ge_2).
- intros E.
  assert (K : andb (flt xl pinf) (fle pzero xu) = false).
  { destruct (andb (flt xl pinf) (fle pzero xu)) eqn:K; [|reflexivity]. exfalso.
    apply andb_true_iff in K. destruct K as [Kx Ku].
    assert (NX : interval_nonempty_1 xl xu).
    { destruct IX as [[E1 _]|NX]; [|exact NX]. rewrite E1 in Kx. elim (diff_false_true Kx). }
    rewrite le_xval, xval_pzero in Ku.
    destruct (xnonempty_member _ _ NX) as [m [M1 M2]].
    apply (E (sqrt (Rmax m 0))). exists (Rmax m 0).
    split; [|reflexivity]. split; [split|apply Rmax_r].
    + apply xle_trans with (XFin m); [exact M1|]. cbn [xle]. apply Rle_bool_true. apply Rmax_l.
    + destruct (Rle_or_lt m 0) as [Mn|Mp].
      * rewrite Rmax_right by exact Mn. exact Ku.
      * rewrite Rmax_left by lra. exact M2. }
  rewrite K. split; reflexivity.
- intros [z [x [[Hx Px] Ez]]].
  assert (NX := xmember_nonempty _ _ _ Hx).
  destruct (xnonempty_not_nan prec emax xl xu NX) as [Nxl Nxu].
  destruct (nonempty_facts _ _ NX) as [Na [Nb [Lab [Ua Lb]]]].
  assert (U0 : xle (XFin 0) (xv xu) = true).
  { apply xle_trans with (XFin x); [cbn [xle]; apply Rle_bool_true; exact Px|exact (proj2 Hx)]. }
  assert (K : andb (flt xl pinf) (fle pzero xu) = true).
  { rewrite (lt_pinf_xval prec emax xl), Ua, le_xval, xval_pzero, U0. reflexivity. }
  rewrite K. cbv iota.
  assert (Low : exists lo : xreal, range_lower (rset (xv xl) (xv xu)) lo /\
                low_ok prec emax (sqrt_low (if flt pzero xl then xl else pzero)) lo
                  (sqrt_large xl /\ sqrt_large xu)).
  { destruct (flt pzero xl) eqn:P; cbv beta iota.
    - rewrite lt_xval, xval_pzero in P.
      destruct (xlt_0_inf _ P Ua) as [ra [Ea Pa]].
      assert (Fa : fin xl) by (apply (finite_xfin prec emax); rewrite Ea; exact I).
      rewrite (xval_fin prec emax xl Fa) in Ea. injection Ea. intros Ra.
      exists (XFin (sqrt (b2r xl))). split.
      + rewrite (xval_fin prec emax xl Fa). rewrite (xval_fin prec emax xl Fa) in NX.
        apply rset_lower_pos; [lra|exact NX].
      + destruct (sqrt_low_finite xl Fa ltac:(lra)) as [E|[Nz [Sm E]]]; [now left|right].
        split; [intros [L1 _]; destruct (L1 Fa); lra|].
        split; [|exact E].
        exists (sqrt (b2r xl)). split; [reflexivity|]. apply small_root; lra.
    - assert (A0 : xle (xv xl) (XFin 0) = true).
      { rewrite lt_xval, xval_pzero in P. exact (xlt_0_false _ Na P). }
      exists (XFin 0). split.
      + exact (rset_lower_0 _ _ A0 U0).
      + left. destruct (sqrt_low_finite pzero eq_refl (Rle_refl 0)) as [E|[Nz _]].
        * rewrite E. change (b2r pzero) with 0. rewrite sqrt_0. reflexivity.
        * elim Nz. reflexivity. }
  assert (High : exists hi : xreal, range_upper (rset (xv xl) (xv xu)) hi /\
                 high_ok prec emax (sqrt_high xu) hi (sqrt_large xl /\ sqrt_large xu)).
  { destruct (finite_dec prec emax xu) as [Fu|Fu].
    - assert (Pu : 0 <= b2r xu).
      { rewrite (xval_fin prec emax xu Fu) in U0. cbn [xle] in U0. now apply Rle_bool_inv. }
      exists (XFin (sqrt (b2r xu))). split.
      + rewrite (xval_fin prec emax xu Fu). rewrite (xval_fin prec emax xu Fu) in NX.
        exact (rset_upper_fin _ _ Pu NX).
      + destruct (sqrt_high_finite xu Fu Pu) as [E|[Nz [Sm E]]]; [now left|right].
        split; [intros [_ L2]; destruct (L2 Fu); lra|].
        split; [|exact E].
        exists (sqrt (b2r xu)). split; [reflexivity|]. apply small_root; lra.
    - destruct (not_finite_cases prec emax xu Fu) as [N|[s E]]; [rewrite N in Nxu; discriminate Nxu|].
      subst xu. destruct s.
      + rewrite xval_inf in U0. elim (diff_false_true U0).
      + exists (XInf false). split.
        * rewrite xval_inf. rewrite xval_inf in NX. exact (rset_upper_inf _ NX).
        * left. rewrite sqrt_high_pinf. reflexivity. }
  destruct Low as [lo [Lo Ol]]. destruct High as [hi [Hi Oh]].
  exists lo, hi. split; [exact Lo|split; [exact Hi|split; [exact Ol|exact Oh]]].
Qed.

End IeeeIntervalSqrt1.

(** * The generated statement *)

Theorem interval_sqrt_1_correct : interval_sqrt_1_spec.
Proof.
intros prec emax Hp0 He nan_opp nan_fma nan_sqrt Hp xl xu IX.
generalize (interval_sqrt_1_all prec emax nan_opp nan_fma nan_sqrt Hp xl xu IX).
destruct (IeeeModel.interval_sqrt_1 prec emax nan_opp nan_fma nan_sqrt xl xu) as [zl zu].
intros [I1 [I2 [I3 [I4 I5]]]].
split; [exact I1|split; [exact I2|split; [|split; [|intros _; exact I5]]]].
- intros x Hx Px. apply I3. exists x. split; [split; [exact Hx|exact Px]|reflexivity].
- intros Ne lo hi Lo Hi. destruct (I4 Ne lo hi Lo Hi) as [A [B [C [D E]]]].
  split; [exact A|split; [exact B|split; [exact C|split; [exact D|]]]].
  intros L1 L2. apply E.
  assert (ET : bpow radix2 (2 * prec) * eta (ieee_emin prec emax)
               = bpow radix2 (2 * prec + (3 - emax - prec))).
  { unfold eta, ieee_emin. rewrite <- bpow_plus. reflexivity. }
  split; intros F.
  + destruct (L1 F) as [K|K]; [now left|right]. rewrite <- ET. exact K.
  + destruct (L2 F) as [K|K]; [now left|right]. rewrite <- ET. exact K.
Qed.
