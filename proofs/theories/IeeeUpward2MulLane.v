(* One lane of the two-limb products of the round-up interval (pair_mul of
   docs/developer/design/upward-multi.md, "The product, two limbs") in the IEEE model, and the
   lemmas of magnitudes of the products' proofs.

   A lane of upward_mul_2 and upward_mul_sel2_2 multiplies two pairs (Ph, Pl) and (Qh, Ql): its
   leading product p = mul_ru(Ph, Qh), the error e = fms_ru(Ph, Qh, p), the cross term
   c = fma_ru(Ph, Ql, fma_ru(Pl, Qh, mul_ru(Pl, Ql))), w = add_ru(e, c) and fast_two_sum(p, w):
   h = add_ru(p, w), l = add_ru(sub_ru(p, h), w) (mul_lane here; the real model's pair_mul,
   Upward2RealDefs.v, has the same operations). The listings take a lane's result when its
   leading product is below Omega in magnitude (the test lt(abs(p), const max), notbig here).

   What is proved, for every precision and every emax (the in-range lemmas from precision 7):
   - the real model (section MulLaneHead): the head of a lane is at most a number M of the format,
     M >= 8, when the leading product rounded up is: for two upper pairs with heads >= 0
     (lane_plus_head: the cross term is <= 0 unless both heads are below 2, where the head is at
     most 8) and for an upper pair with a head <= 0 times a negated upper pair with a head >= 0
     (lane_minus_head: every term is <= 0, so the head is at most p <= 0); and the head of the
     first kind is >= 0 (lane_plus_nonneg). These are the two kinds of lanes of the products
     (lane_kind);
   - notbig_mul: a leading product that passes the test is the product of two finite limbs,
     without overflow: RU(Ph Qh), below Omega in magnitude;
   - mul_lane_real: a lane whose leading product passes the test and whose real head is within
     Omega in magnitude computes the real model's pair_mul exactly, operation by operation
     (IeeeBridgeUp.bu_mul_ru_in, bu_fms_ru_in, bu_fma_ru_in, bu_add_ru_in, bu_sub_ru_in): every
     other value it rounds is at most 2^(emax-1) in magnitude, by the magnitudes of
     Upward2RealPairMul.pair_mul_exact_step (the cross terms against u |Ph Qh|);
   - heads_product_not_big: the fast-path lemma's general part on two upper pairs: two upper
     pairs whose values' product is at most 2^(emax-1) in magnitude have heads whose product,
     rounded up, passes the test, and so does the product by the negated second head; from
     IeeeUpward2MulNumLane.heads_product_not_big, the lemma on any second limbs small against
     their heads;
   - lexmax_real: the listings' lexmax of two upper pairs with heads >= 0 (max_nl and the test
     same) has the real model's lexmax as its values: the greater head is one of the two
     (max_nl_ok); when it is not a zero, same answers as the equality of the values (same_ok);
     when it is a zero, both heads are zeros and so are the second limbs, whichever is chosen.
     (On a zero, same_ok lets same answer false even for the same datum; that is why the heads
     must be >= 0 here.) *)
From Stdlib Require Import Reals ZArith Bool Lia Lra Psatz.
From Flocq Require Import Core Binary.
From Kairn.Gen Require Import Statements.
From Kairn Require Import Format Directed2.
From Kairn Require Import Upward2RealDefs Upward2RealOrder Upward2RealPairMul.
From Kairn Require Import IeeeBridge IeeeVocabulary IeeeOps IeeeExt IeeeDirected.
From Kairn Require Import IeeeIntervalVocabulary IeeeUpwardVocabulary IeeeUpwardVocabulary2.
From Kairn Require Import IeeeUpwardOperations IeeeUpwardOps IeeeUpwardOps2 IeeeBridgeUp.
From Kairn Require Import IeeeUpward2Facts.
From Kairn Require IeeeOperations IeeeUpward2MulNumLane.
Open Scope R_scope.

(** * The head of a lane, in the real model *)

Section MulLaneHead.
Variable emin prec : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.

Notation fexp := (FLT_exp emin prec).
Notation format := (generic_format radix2 fexp).
Notation ru := (RU emin prec).

(* The two kinds of lanes of the products: two upper pairs with heads >= 0, or an upper pair with
   a head <= 0 times a negated upper pair (-qh, -ql upper-normalized) with a head qh >= 0. *)
Definition lane_kind (ph pl qh ql : R) : Prop :=
  (upper_normalized emin prec ph pl /\ upper_normalized emin prec qh ql /\ 0 <= ph /\ 0 <= qh) \/
  (upper_normalized emin prec ph pl /\ upper_normalized emin prec (- qh) (- ql) /\
   ph <= 0 /\ 0 <= qh).

Lemma ru_pos_arg : forall t, 0 < ru t -> 0 < t.
Proof.
intros t H. destruct (Rlt_or_le 0 t) as [K|K]; [exact K|].
generalize (ru_nonpos emin prec t K). lra.
Qed.

Lemma format_eta_le : forall a, format a -> a <> 0 -> eta emin <= Rabs a.
Proof.
intros a Fa Na. destruct (Rlt_or_le (Rabs a) (eta emin)) as [L|L]; [|exact L].
elim Na. exact (format_small_zero emin prec a Fa L).
Qed.

Lemma format_two_eta : format (2 * eta emin).
Proof.
unfold eta. replace (2 * bpow radix2 emin) with (bpow radix2 (emin + 1)).
- apply generic_format_bpow. unfold FLT_exp. generalize prec_gt_0_. unfold Prec_gt_0. lia.
- rewrite bpow_plus. change (bpow radix2 1) with 2. ring.
Qed.

Lemma format_four : (emin <= 0)%Z -> format 4.
Proof.
intros He. change 4 with (bpow radix2 2). apply generic_format_bpow.
unfold FLT_exp. generalize prec_gt_0_. unfold Prec_gt_0. lia.
Qed.

Lemma eta_le_one : (emin <= 0)%Z -> eta emin <= 1.
Proof. intros He. unfold eta. change 1 with (bpow radix2 0). apply bpow_le. exact He. Qed.

(* A lane of two upper pairs with heads >= 0: its head is at most M when p is. *)
Lemma lane_plus_head :
  (7 <= prec)%Z -> (emin <= 0)%Z ->
  forall ph pl qh ql Mx,
  upper_normalized emin prec ph pl -> upper_normalized emin prec qh ql ->
  0 <= ph -> 0 <= qh -> format Mx -> 8 <= Mx -> ru (ph * qh) <= Mx ->
  fst (snd (pair_mul emin prec ph pl qh ql)) <= Mx.
Proof.
intros H7 He ph pl qh ql Mx Np Nq Sp Sq FM M8 HM.
assert (Lp := upper_normalized_l_nonpos emin prec ph pl Np).
assert (Lq := upper_normalized_l_nonpos emin prec qh ql Nq).
destruct (small_tail_upper_normalized emin prec ph pl Np) as [Tp _].
destruct (small_tail_upper_normalized emin prec qh ql Nq) as [Tq _].
unfold small_tail in Tp, Tq.
destruct Np as [Fph [Fpl _]]. destruct Nq as [Fqh [Fql _]].
unfold pair_mul, fast_two_sum, mul_up, fma_up, add_up, sub_up, Upward2RealDefs.neg.
cbv zeta. cbn [fst snd].
set (p := ru (ph * qh)) in *.
set (c1 := ru (pl * ql)) in *. set (c2 := ru (pl * qh + c1)) in *. set (c := ru (ph * ql + c2)) in *.
set (e := ru (ph * qh + - p)) in *. set (w := ru (e + c)) in *.
assert (Fp : format p) by apply (ru_format emin prec).
assert (Ee : e <= 0) by (apply (ru_nonpos emin prec); generalize (ru_ge emin prec (ph * qh)); fold p; lra).
destruct (Rle_or_lt c 0) as [Cn|Cp].
- (* c <= 0: w <= 0 and h <= p *)
  assert (Wn : w <= 0) by (apply (ru_nonpos emin prec); lra).
  apply (ru_le_format emin prec); [exact FM|lra].
- (* c > 0: both heads are below 2, p <= 4 and w <= 2 eta *)
  assert (E0 : 0 < eta emin) by apply bpow_gt_0.
  assert (E1 := eta_le_one He).
  assert (U := u_le_128 prec H7).
  assert (U0 : 0 < u prec) by apply bpow_gt_0.
  assert (Fc1 : format c1) by apply (ru_format emin prec).
  assert (Fc2 : format c2) by apply (ru_format emin prec).
  assert (A1 : ph * ql <= 0) by nra.
  assert (A2 : pl * qh <= 0) by nra.
  assert (Pc : 0 < ph * ql + c2) by exact (ru_pos_arg _ Cp).
  assert (Pc2 : 0 < c2) by lra.
  assert (Pc2' : 0 < pl * qh + c1) by exact (ru_pos_arg _ Pc2).
  assert (Pc1 : 0 < c1) by lra.
  assert (Pc1' : 0 < pl * ql) by exact (ru_pos_arg _ Pc1).
  assert (Npl : pl < 0).
  { destruct (Rle_or_lt 0 pl) as [K|K]; [|exact K]. exfalso. nra. }
  assert (Nql : ql < 0).
  { destruct (Rle_or_lt 0 ql) as [K|K]; [|exact K]. exfalso. nra. }
  assert (Gpl : eta emin <= - pl).
  { rewrite <- (Rabs_left pl Npl). apply format_eta_le; [exact Fpl|lra]. }
  assert (Gql : eta emin <= - ql).
  { rewrite <- (Rabs_left ql Nql). apply format_eta_le; [exact Fql|lra]. }
  rewrite (Rabs_left pl Npl), (Rabs_pos_eq ph Sp) in Tp.
  rewrite (Rabs_left ql Nql), (Rabs_pos_eq qh Sq) in Tq.
  (* c1 against A = -pl qh *)
  set (A := - pl * qh).
  assert (A0 : 0 <= A) by (unfold A; nra).
  assert (PQl : pl * ql <= 2 * u prec * A).
  { unfold A. replace (pl * ql) with ((- pl) * (- ql)) by ring.
    replace (2 * u prec * (- pl * qh)) with ((- pl) * (2 * u prec * qh)) by ring.
    apply Rmult_le_compat_l; lra. }
  assert (G1 := ru_gap emin prec (pl * ql)). fold c1 in G1.
  rewrite (Rabs_pos_eq (pl * ql)) in G1 by lra.
  assert (Mx1 : Rmax (eta emin) (2 * u prec * (pl * ql)) <= eta emin + 2 * u prec * (pl * ql)).
  { unfold Rmax. destruct (Rle_dec (eta emin) (2 * u prec * (pl * ql))).
    - lra.
    - assert (0 <= 2 * u prec * (pl * ql)) by (apply Rmult_le_pos; lra). lra. }
  assert (UA : u prec * A <= / 128 * A) by (apply Rmult_le_compat_r; lra).
  assert (UPQ : u prec * (pl * ql) <= / 128 * (pl * ql)) by (apply Rmult_le_compat_r; lra).
  assert (C1A : A < c1) by (unfold A; lra).
  (* A < 2 eta, so qh < 2 *)
  assert (A2e : A < 2 * eta emin).
  { assert (K : c1 <= pl * ql + eta emin + 2 * u prec * (pl * ql)) by lra.
    assert (K2 : 2 * u prec * (pl * ql) <= / 64 * (pl * ql)) by lra.
    assert (K3 : u prec * A <= / 128 * A) by exact UA.
    lra. }
  assert (Qh2 : qh < 2).
  { destruct (Rlt_or_le qh 2) as [K|K]; [exact K|exfalso].
    assert (K2 : eta emin * 2 <= (- pl) * qh) by (apply Rmult_le_compat; lra).
    unfold A in A2e. lra. }
  (* c2 <= c1 < 2 eta, so ph < 2 *)
  assert (C2c1 : c2 <= c1) by (apply (ru_le_format emin prec); [exact Fc1|lra]).
  assert (C1e : c1 < 2 * eta emin).
  { assert (K : c1 <= pl * ql + eta emin + 2 * u prec * (pl * ql)) by lra.
    assert (K2 : pl * ql <= / 64 * A) by lra. lra. }
  assert (Ph2 : ph < 2).
  { destruct (Rlt_or_le ph 2) as [K|K]; [exact K|exfalso].
    assert (K2 : 2 * eta emin <= ph * (- ql)).
    { apply Rle_trans with (2 * (- ql)); [lra|]. apply Rmult_le_compat_r; lra. }
    lra. }
  (* p <= 4 and w <= 2 eta *)
  assert (P4 : p <= 4).
  { apply (ru_le_format emin prec); [exact (format_four He)|].
    assert (ph * qh <= 2 * 2) by (apply Rmult_le_compat; lra). lra. }
  assert (Cc2 : c <= c2) by (apply (ru_le_format emin prec); [exact Fc2|lra]).
  assert (W2 : w <= 2 * eta emin) by (apply (ru_le_format emin prec); [exact format_two_eta|lra]).
  apply (ru_le_format emin prec); [exact FM|lra].
Qed.

(* A lane of an upper pair with a head <= 0 and a negated upper pair with a head >= 0: every term
   is <= 0, and the head is at most p = RU(ph qh) <= 0. *)
Lemma lane_minus_head :
  forall ph pl qh ql,
  upper_normalized emin prec ph pl -> upper_normalized emin prec (- qh) (- ql) ->
  ph <= 0 -> 0 <= qh ->
  fst (snd (pair_mul emin prec ph pl qh ql)) <= ru (ph * qh) /\ ru (ph * qh) <= 0.
Proof.
intros ph pl qh ql Np Nq Sp Sq.
assert (Lp := upper_normalized_l_nonpos emin prec ph pl Np).
assert (Lq := upper_normalized_l_nonpos emin prec (- qh) (- ql) Nq).
unfold pair_mul, fast_two_sum, mul_up, fma_up, add_up, sub_up, Upward2RealDefs.neg.
cbv zeta. cbn [fst snd].
set (p := ru (ph * qh)) in *.
set (c1 := ru (pl * ql)) in *. set (c2 := ru (pl * qh + c1)) in *. set (c := ru (ph * ql + c2)) in *.
set (e := ru (ph * qh + - p)) in *. set (w := ru (e + c)) in *.
assert (Fp : format p) by apply (ru_format emin prec).
assert (Pn : p <= 0) by (apply (ru_nonpos emin prec); nra).
assert (Ee : e <= 0) by (apply (ru_nonpos emin prec); generalize (ru_ge emin prec (ph * qh)); fold p; lra).
assert (C1 : c1 <= 0) by (apply (ru_nonpos emin prec); nra).
assert (C2 : c2 <= 0) by (apply (ru_nonpos emin prec); nra).
assert (C : c <= 0) by (apply (ru_nonpos emin prec); nra).
assert (W : w <= 0) by (apply (ru_nonpos emin prec); lra).
split; [|exact Pn]. apply (ru_le_format emin prec); [exact Fp|lra].
Qed.

Lemma lane_head :
  (7 <= prec)%Z -> (emin <= 0)%Z ->
  forall ph pl qh ql Mx, lane_kind ph pl qh ql ->
  format Mx -> 8 <= Mx -> ru (ph * qh) <= Mx ->
  fst (snd (pair_mul emin prec ph pl qh ql)) <= Mx.
Proof.
intros H7 He ph pl qh ql Mx [[Np [Nq [Sp Sq]]]|[Np [Nq [Sp Sq]]]] FM M8 HM.
- exact (lane_plus_head H7 He ph pl qh ql Mx Np Nq Sp Sq FM M8 HM).
- destruct (lane_minus_head ph pl qh ql Np Nq Sp Sq) as [K1 K2]. lra.
Qed.

(* The head of a lane of two upper pairs with heads >= 0 is >= 0. *)
Lemma lane_plus_nonneg :
  forall ph pl qh ql,
  upper_normalized emin prec ph pl -> upper_normalized emin prec qh ql -> 0 <= ph -> 0 <= qh ->
  0 <= fst (snd (pair_mul emin prec ph pl qh ql)).
Proof.
intros ph pl qh ql Np Nq Sp Sq.
destruct (upper_normalized_sign emin prec ph pl Np) as [_ [[_ S1] _]].
destruct (upper_normalized_sign emin prec qh ql Nq) as [_ [[_ S2] _]].
assert (V1 : 0 <= ph + pl) by (destruct (Rlt_or_le (ph + pl) 0) as [K|K]; [generalize (S1 K)|]; lra).
assert (V2 : 0 <= qh + ql) by (destruct (Rlt_or_le (qh + ql) 0) as [K|K]; [generalize (S2 K)|]; lra).
destruct (pair_mul_correct emin prec ph pl qh ql) as [U N]. unfold Upward2RealDefs.upper_pair in U.
assert (L := upper_normalized_l_nonpos emin prec _ _ N).
assert (0 <= (ph + pl) * (qh + ql)) by (apply Rmult_le_pos; lra).
lra.
Qed.

(* Both kinds have operands of the format with small tails (pair_mul_excess's hypotheses). *)
Lemma lane_kind_up_or_neg :
  forall ph pl qh ql, lane_kind ph pl qh ql ->
  up_or_neg emin prec ph pl /\ up_or_neg emin prec qh ql.
Proof.
intros ph pl qh ql [[Np [Nq _]]|[Np [Nq _]]]; unfold up_or_neg; split; auto.
Qed.

End MulLaneHead.

(** * One lane in the IEEE model *)

Section MulLane.
Variable prec emax : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.
Context {prec_lt_emax_ : BinarySingleNaN.Prec_lt_emax prec emax}.

Notation float := (binary_float prec emax).
Notation nan_of := {x : float | is_nan prec emax x = true}.
Variable nan_plus nan_minus nan_mult : float -> float -> nan_of.
Variable nan_fma : float -> float -> float -> nan_of.
Variable nan_opp nan_abs : float -> nan_of.

Notation emin := (3 - emax - prec)%Z.
Notation fexp := (FLT_exp emin prec).
Notation format := (generic_format radix2 fexp).
Notation ru := (RU emin prec).
Notation xv := (@xval prec emax).
Notation Om := (omega prec emax).
Notation add_ru := (IeeeUpwardOperations.add_ru prec emax nan_plus).
Notation sub_ru := (IeeeUpwardOperations.sub_ru prec emax nan_minus).
Notation mul_ru := (IeeeUpwardOperations.mul_ru prec emax nan_mult).
Notation fma_ru := (IeeeUpwardOperations.fma_ru prec emax nan_fma).
Notation fms_ru := (IeeeUpwardOperations.fms_ru prec emax nan_opp nan_fma).
Notation fneg := (IeeeOperations.neg prec emax nan_opp).
Notation fabs := (IeeeOperations.abs prec emax nan_abs).
Notation flt := (IeeeOperations.lt prec emax).
Notation cmax := (IeeeUpwardOperations.cmax prec emax).

(* The test of the listings on a leading product: lt(abs(p), const max). *)
Definition notbig (p : float) : bool := flt (fabs p) cmax.

(* One lane: the leading product p, and the pair (h, l). *)
Definition mul_lane (ph pl qh ql : float) : float * (float * float) :=
  let p := mul_ru ph qh in
  let x := fms_ru ph qh p in
  let c1 := mul_ru pl ql in
  let c2 := fma_ru pl qh c1 in
  let c := fma_ru ph ql c2 in
  let w := add_ru x c in
  let h := add_ru p w in
  let r := sub_ru p h in
  let l := add_ru r w in
  (p, (h, l)).

(** ** Magnitudes *)

Lemma emax_ge_8 : (7 <= prec)%Z -> (8 <= emax)%Z.
Proof. intros H7. generalize prec_lt_emax_. unfold BinarySingleNaN.Prec_lt_emax. lia. Qed.

Lemma bpow_emax_half : bpow radix2 emax = 2 * bpow radix2 (emax - 1).
Proof.
replace emax with (1 + (emax - 1))%Z at 1 by ring. rewrite bpow_plus.
change (bpow radix2 1) with 2. reflexivity.
Qed.

Lemma omega_lt_emax : Om < bpow radix2 emax.
Proof. unfold omega. generalize (bpow_gt_0 radix2 (emax - prec)). lra. Qed.

(* Omega is above 2^emax (1 - 1/128) from precision 7. *)
Lemma omega_ge : (7 <= prec)%Z -> bpow radix2 emax * (1 - / 128) <= Om.
Proof.
intros H7. unfold omega.
assert (K : bpow radix2 (emax - prec) <= bpow radix2 emax * / 128).
{ replace (emax - prec)%Z with (emax + - prec)%Z by ring. rewrite bpow_plus.
  apply Rmult_le_compat_l; [apply bpow_ge_0|].
  change (/ 128) with (bpow radix2 (-7)). apply bpow_le. lia. }
lra.
Qed.

Lemma eta_small : (7 <= prec)%Z -> eta emin * 1024 <= bpow radix2 emax.
Proof.
intros H7. assert (E8 := emax_ge_8 H7). unfold eta.
change 1024 with (bpow radix2 10). rewrite <- bpow_plus. apply bpow_le. lia.
Qed.

Lemma emax_ge_256 : (7 <= prec)%Z -> 256 <= bpow radix2 emax.
Proof.
intros H7. assert (E8 := emax_ge_8 H7). change 256 with (bpow radix2 8). apply bpow_le. exact E8.
Qed.

Lemma emin_nonpos : (7 <= prec)%Z -> (emin <= 0)%Z.
Proof. intros H7. assert (E8 := emax_ge_8 H7). lia. Qed.

(* A value at most 2^(emax-1) in magnitude rounds up below 2^emax. *)
Lemma ru_small :
  (7 <= prec)%Z -> forall t, Rabs t <= bpow radix2 (emax - 1) -> Rabs (ru t) < bpow radix2 emax.
Proof.
intros H7 t Ht. assert (K := ru_abs_le emin prec H7 t).
assert (Es := eta_small H7). assert (B := bpow_emax_half).
assert (E0 : 0 < eta emin) by apply bpow_gt_0.
assert (B0 : 0 < bpow radix2 (emax - 1)) by apply bpow_gt_0.
assert (K2 : (1 + / 64) * Rabs t <= (1 + / 64) * bpow radix2 (emax - 1))
  by (apply Rmult_le_compat_l; lra).
lra.
Qed.

(** ** The leading product *)

Lemma xmul_nonreal :
  forall v w : xreal, (forall r, v <> XFin r) \/ (forall r, w <> XFin r) ->
  forall r, xmul v w <> XFin r.
Proof.
intros [|[|]|x] [|[|]|y] H r; cbn; try discriminate;
  try (destruct (Req_bool y 0); discriminate); try (destruct (Req_bool x 0); discriminate).
destruct H as [H|H]; [elim (H x)|elim (H y)]; reflexivity.
Qed.

(* A leading product that passes the test: two finite limbs, no overflow. *)
Lemma notbig_mul :
  forall a b : float, notbig (mul_ru a b) = true ->
  finite a /\ finite b /\ xv (mul_ru a b) = XFin (ru (val a * val b)) /\
  Rabs (ru (val a * val b)) < Om.
Proof.
intros a b K. unfold notbig in K. apply (lt_abs_cmax prec emax nan_abs) in K.
destruct K as [F L].
assert (XF : xv (mul_ru a b) = XFin (val (mul_ru a b))) by exact (upward_xval_finite prec emax _ F).
assert (Fab : finite a /\ finite b).
{ destruct (finite_dec prec emax a) as [Fa|Fa].
  - destruct (finite_dec prec emax b) as [Fb|Fb]; [split; assumption|exfalso].
    rewrite (mul_ru_xval prec emax nan_mult) in XF.
    rewrite (xru_nonreal prec emax) in XF.
    + exact (xmul_nonreal _ _ (or_intror (xval_nonreal prec emax b Fb)) _ XF).
    + exact (xmul_nonreal _ _ (or_intror (xval_nonreal prec emax b Fb))).
  - exfalso. rewrite (mul_ru_xval prec emax nan_mult) in XF.
    rewrite (xru_nonreal prec emax) in XF.
    + exact (xmul_nonreal _ _ (or_introl (xval_nonreal prec emax a Fa)) _ XF).
    + exact (xmul_nonreal _ _ (or_introl (xval_nonreal prec emax a Fa))). }
destruct Fab as [Fa Fb]. split; [exact Fa|split; [exact Fb|]].
assert (E := mul_ru_finite prec emax nan_mult a b Fa Fb).
rewrite (xru_real prec emax), XF in E.
assert (OO : Omega prec emax = Om) by reflexivity.
assert (O0 : 0 < Om) by (rewrite <- OO; exact (Omega_gt_0 prec emax)).
rewrite OO in E. fold (val a) (val b) in E. revert E.
destruct (Rlt_bool_spec Om (val a * val b)) as [K1|K1]; [intros E; discriminate E|].
destruct (Rlt_bool_spec (val a * val b) (- Om)) as [K2|K2]; intros E; injection E as E.
- rewrite E, Rabs_Ropp, Rabs_pos_eq in L by lra. lra.
- assert (E' : val (mul_ru a b) = ru (val a * val b)) by (first [exact E|symmetry; exact E]).
  rewrite XF, E'. split; [reflexivity|rewrite <- E'; exact L].
Qed.

(* The fast-path lemma's general part on two upper pairs: the heads of two upper pairs whose
   values' product is at most 2^(emax-1) in magnitude have a product, rounded up, that passes the
   test, and so has the head of the first by the negated head of the second. Both from
   IeeeUpward2MulNumLane.heads_product_not_big, the lemma on any two second limbs small against
   their heads, which upper pairs and their negations have (small_tail_upper_normalized). *)
Lemma heads_product_not_big :
  (7 <= prec)%Z ->
  forall ph pl qh ql : float, upper_pair ph pl -> upper_pair qh ql ->
  Rabs ((val ph + val pl) * (val qh + val ql)) <= bpow radix2 (emax - 1) ->
  notbig (mul_ru ph qh) = true /\ notbig (mul_ru ph (fneg qh)) = true.
Proof.
intros H7 ph pl qh ql HP HQ HV.
destruct (small_tail_upper_normalized emin prec (val ph) (val pl)
            (upper_pair_normalized prec emax ph pl HP)) as [Tp _].
destruct (small_tail_upper_normalized emin prec (val qh) (val ql)
            (upper_pair_normalized prec emax qh ql HQ)) as [Tq Tq'].
assert (Fph := proj1 HP). assert (Fqh := proj1 HQ).
assert (Vn : val (fneg qh) = - val qh).
{ unfold val. rewrite B2R_Bopp. reflexivity. }
split.
- exact (IeeeUpward2MulNumLane.heads_product_not_big prec emax nan_mult nan_abs H7
           ph qh (val pl) (val ql) Fph Fqh Tp Tq HV).
- apply (IeeeUpward2MulNumLane.heads_product_not_big prec emax nan_mult nan_abs H7
           ph (fneg qh) (val pl) (- val ql) Fph).
  + unfold finite. rewrite is_finite_Bopp. exact Fqh.
  + exact Tp.
  + rewrite Vn. exact Tq'.
  + rewrite Vn. replace (- val qh + - val ql) with (- (val qh + val ql)) by ring.
    rewrite Ropp_mult_distr_r_reverse, Rabs_Ropp. exact HV.
Qed.

(** ** A lane in range is the real model's pair_mul *)

Lemma mul_lane_real :
  (7 <= prec)%Z ->
  forall ph pl qh ql : float, finite ph -> finite pl -> finite qh -> finite ql ->
  up_or_neg emin prec (val ph) (val pl) -> up_or_neg emin prec (val qh) (val ql) ->
  notbig (fst (mul_lane ph pl qh ql)) = true ->
  - Om <= fst (snd (pair_mul emin prec (val ph) (val pl) (val qh) (val ql))) <= Om ->
  xv (fst (mul_lane ph pl qh ql)) = XFin (fst (pair_mul emin prec (val ph) (val pl) (val qh) (val ql))) /\
  xv (fst (snd (mul_lane ph pl qh ql)))
    = XFin (fst (snd (pair_mul emin prec (val ph) (val pl) (val qh) (val ql)))) /\
  xv (snd (snd (mul_lane ph pl qh ql)))
    = XFin (snd (snd (pair_mul emin prec (val ph) (val pl) (val qh) (val ql)))).
Proof.
intros H7 ph pl qh ql Fph Fpl Fqh Fql UP UQ NB Hh.
destruct (up_or_neg_facts emin prec _ _ UP) as [_ [_ Tp]].
destruct (up_or_neg_facts emin prec _ _ UQ) as [_ [_ Tq]].
unfold small_tail in Tp, Tq.
unfold pair_mul, fast_two_sum, mul_up, fma_up, add_up, sub_up, Upward2RealDefs.neg in Hh |- *.
cbv zeta in Hh |- *. cbn [fst snd] in Hh |- *.
cbv [mul_lane] in NB |- *. cbv zeta in NB |- *. cbn [fst snd] in NB |- *.
destruct (notbig_mul ph qh NB) as [_ [_ [Ep Bp]]].
unfold val in *.
(* the magnitudes, against Y = |Ph Qh| *)
assert (U := u_le_128 prec H7). assert (U0 : 0 < u prec) by apply bpow_gt_0.
assert (E0 : 0 < eta emin) by apply bpow_gt_0.
assert (Es := eta_small H7). assert (Bh := bpow_emax_half). assert (OB := omega_lt_emax).
assert (RS := ru_small H7).
set (Y := Rabs (B2R prec emax ph * B2R prec emax qh)).
assert (Y0 : 0 <= Y) by apply Rabs_pos.
assert (AX : Y = Rabs (B2R prec emax ph) * Rabs (B2R prec emax qh)) by apply Rabs_mult.
assert (Ah : 0 <= Rabs (B2R prec emax ph)) by apply Rabs_pos.
assert (Aq : 0 <= Rabs (B2R prec emax qh)) by apply Rabs_pos.
assert (UY : u prec * Y <= / 128 * Y) by (apply Rmult_le_compat_r; lra).
assert (UY0 : 0 <= u prec * Y) by (apply Rmult_le_pos; lra).
assert (C1 : Rabs (B2R prec emax pl * B2R prec emax qh) <= 2 * (u prec * Y)).
{ rewrite Rabs_mult, AX.
  apply Rle_trans with (2 * u prec * Rabs (B2R prec emax ph) * Rabs (B2R prec emax qh));
    [|right; ring].
  apply Rmult_le_compat_r; [exact Aq|exact Tp]. }
assert (C2 : Rabs (B2R prec emax ph * B2R prec emax ql) <= 2 * (u prec * Y)).
{ rewrite Rabs_mult, AX.
  apply Rle_trans with (Rabs (B2R prec emax ph) * (2 * u prec * Rabs (B2R prec emax qh)));
    [|right; ring].
  apply Rmult_le_compat_l; [exact Ah|exact Tq]. }
assert (C3 : Rabs (B2R prec emax pl * B2R prec emax ql) <= / 32 * (u prec * Y)).
{ rewrite Rabs_mult, AX.
  apply Rle_trans with ((2 * u prec * Rabs (B2R prec emax ph)) *
                        (2 * u prec * Rabs (B2R prec emax qh))).
  { apply Rmult_le_compat; trivial; apply Rabs_pos. }
  replace (2 * u prec * Rabs (B2R prec emax ph) * (2 * u prec * Rabs (B2R prec emax qh)))
    with ((4 * u prec) * (u prec * (Rabs (B2R prec emax ph) * Rabs (B2R prec emax qh))))
    by ring.
  apply Rmult_le_compat_r; [|lra].
  apply Rmult_le_pos; [lra|now apply Rmult_le_pos]. }
set (p := ru (B2R prec emax ph * B2R prec emax qh)) in *.
assert (Gp : 0 <= p - B2R prec emax ph * B2R prec emax qh <= eta emin + 2 * (u prec * Y)).
{ generalize (ru_gap emin prec (B2R prec emax ph * B2R prec emax qh)). fold p. fold Y.
  intros [G1 G2]. split; [exact G1|].
  apply Rle_trans with (1 := G2). unfold Rmax.
  destruct (Rle_dec (eta emin) (2 * u prec * Y)); lra. }
assert (YB : Y <= 2 * bpow radix2 emax).
{ assert (T : Y <= Rabs p + Rabs (B2R prec emax ph * B2R prec emax qh - p)).
  { generalize (Rabs_triang p (B2R prec emax ph * B2R prec emax qh - p)).
    replace (p + (B2R prec emax ph * B2R prec emax qh - p))
      with (B2R prec emax ph * B2R prec emax qh) by ring.
    fold Y. auto. }
  rewrite (Rabs_minus_sym _ p), (Rabs_pos_eq (p - _)) in T by lra. lra. }
assert (He : Rabs (B2R prec emax ph * B2R prec emax qh - p) <= eta emin + 2 * (u prec * Y))
  by (rewrite Rabs_minus_sym, Rabs_pos_eq by lra; lra).
(* each operation, in range *)
destruct (upward_xval_real prec emax _ _ Ep) as [Fp Vp]. unfold val in Vp.
set (fp := mul_ru ph qh) in *.
assert (Ee : xv (fms_ru ph qh fp) = XFin (ru (B2R prec emax ph * B2R prec emax qh + - p))).
{ rewrite <- Vp.
  replace (B2R prec emax ph * B2R prec emax qh + - B2R prec emax fp)
    with (B2R prec emax ph * B2R prec emax qh - B2R prec emax fp) by ring.
  apply (bu_fms_ru_in prec emax nan_opp nan_fma); try assumption.
  rewrite Vp. apply RS. lra. }
destruct (upward_xval_real prec emax _ _ Ee) as [Fe Ve]. unfold val in Ve.
set (fe := fms_ru ph qh fp) in *.
set (e := ru (B2R prec emax ph * B2R prec emax qh + - p)) in *.
assert (Ae : Rabs e <= eta emin + 2 * (u prec * Y)).
{ assert (L : B2R prec emax ph * B2R prec emax qh + - p <= e)
    by (unfold e; apply (ru_ge emin prec)).
  assert (R0 : e <= 0) by (unfold e; apply (ru_nonpos emin prec); lra).
  rewrite (Rabs_left1 e) by exact R0. lra. }
assert (E1 : xv (mul_ru pl ql) = XFin (ru (B2R prec emax pl * B2R prec emax ql))).
{ apply (bu_mul_ru_in prec emax nan_mult); try assumption. apply RS. lra. }
destruct (upward_xval_real prec emax _ _ E1) as [F1 V1]. unfold val in V1.
set (f1 := mul_ru pl ql) in *. set (c1 := ru (B2R prec emax pl * B2R prec emax ql)) in *.
assert (B1 := ru_abs_le emin prec H7 (B2R prec emax pl * B2R prec emax ql)). fold c1 in B1.
assert (T2 := Rabs_triang (B2R prec emax pl * B2R prec emax qh) c1).
assert (E2 : xv (fma_ru pl qh f1) = XFin (ru (B2R prec emax pl * B2R prec emax qh + c1))).
{ rewrite <- V1. apply (bu_fma_ru_in prec emax nan_fma); try assumption.
  rewrite V1. apply RS. lra. }
destruct (upward_xval_real prec emax _ _ E2) as [F2 V2]. unfold val in V2.
set (f2 := fma_ru pl qh f1) in *.
set (c2 := ru (B2R prec emax pl * B2R prec emax qh + c1)) in *.
assert (B2 := ru_abs_le emin prec H7 (B2R prec emax pl * B2R prec emax qh + c1)). fold c2 in B2.
assert (T3 := Rabs_triang (B2R prec emax ph * B2R prec emax ql) c2).
assert (E3 : xv (fma_ru ph ql f2) = XFin (ru (B2R prec emax ph * B2R prec emax ql + c2))).
{ rewrite <- V2. apply (bu_fma_ru_in prec emax nan_fma); try assumption.
  rewrite V2. apply RS. lra. }
destruct (upward_xval_real prec emax _ _ E3) as [F3 V3]. unfold val in V3.
set (f3 := fma_ru ph ql f2) in *.
set (c := ru (B2R prec emax ph * B2R prec emax ql + c2)) in *.
assert (B3 := ru_abs_le emin prec H7 (B2R prec emax ph * B2R prec emax ql + c2)). fold c in B3.
assert (T4 := Rabs_triang e c).
assert (Ew : xv (add_ru fe f3) = XFin (ru (e + c))).
{ rewrite <- Ve, <- V3. apply (bu_add_ru_in prec emax nan_plus); try assumption.
  rewrite Ve, V3. apply RS. lra. }
destruct (upward_xval_real prec emax _ _ Ew) as [Fw Vw]. unfold val in Vw.
set (fw := add_ru fe f3) in *. set (w := ru (e + c)) in *.
assert (Bw := ru_abs_le emin prec H7 (e + c)). fold w in Bw.
assert (Hw : Rabs w <= 7 * (u prec * Y) + 7 * eta emin) by lra.
assert (Hh' : Rabs (ru (p + w)) < bpow radix2 emax) by (apply Rabs_lt; lra).
assert (Eh : xv (add_ru fp fw) = XFin (ru (p + w))).
{ rewrite <- Vp, <- Vw. apply (bu_add_ru_in prec emax nan_plus); try assumption.
  rewrite Vp, Vw. exact Hh'. }
destruct (upward_xval_real prec emax _ _ Eh) as [Fh Vh]. unfold val in Vh.
set (fh := add_ru fp fw) in *. set (h := ru (p + w)) in *.
assert (Gh : 0 <= h - (p + w) <= eta emin + 2 * u prec * Rabs (p + w)).
{ generalize (ru_gap emin prec (p + w)). fold h. intros [G1 G2]. split; [exact G1|].
  apply Rle_trans with (1 := G2). unfold Rmax.
  destruct (Rle_dec (eta emin) (2 * u prec * Rabs (p + w))); [lra|].
  assert (0 <= 2 * u prec * Rabs (p + w)) by (apply Rmult_le_pos; [lra|apply Rabs_pos]). lra. }
assert (Tpw : Rabs (p + w) <= Rabs p + Rabs w) by apply Rabs_triang.
assert (Upw : u prec * Rabs (p + w) <= / 128 * Rabs (p + w))
  by (apply Rmult_le_compat_r; [apply Rabs_pos|lra]).
assert (Hph : Rabs (p - h) <= Rabs w + eta emin + 2 * u prec * Rabs (p + w)).
{ replace (p - h) with (- w + - (h - (p + w))) by ring.
  apply Rle_trans with (1 := Rabs_triang _ _). rewrite !Rabs_Ropp.
  rewrite (Rabs_pos_eq (h - (p + w))) by lra. lra. }
assert (Er : xv (sub_ru fp fh) = XFin (ru (p - h))).
{ rewrite <- Vp, <- Vh. apply (bu_sub_ru_in prec emax nan_minus); try assumption.
  rewrite Vp, Vh. apply RS. lra. }
destruct (upward_xval_real prec emax _ _ Er) as [Fr Vr]. unfold val in Vr.
set (fr := sub_ru fp fh) in *. set (r := ru (p - h)) in *.
assert (Br := ru_abs_le emin prec H7 (p - h)). fold r in Br.
assert (T5 := Rabs_triang r w).
assert (El : xv (add_ru fr fw) = XFin (ru (r + w))).
{ rewrite <- Vr, <- Vw. apply (bu_add_ru_in prec emax nan_plus); try assumption.
  rewrite Vr, Vw. apply RS. lra. }
split; [exact Ep|split; [exact Eh|exact El]].
Qed.

(** ** The listings' lexmax *)

Variable max_nl : float -> float -> float.
Variable same : float -> float -> bool.
Hypothesis max_nl_ok_ : max_nl_ok prec emax max_nl.
Hypothesis same_ok_ : same_ok prec emax same.

Definition lexmax_f (ah al bh bl : float) : float * float :=
  let mh := max_nl ah bh in
  let ea := same mh ah in
  let eb := same mh bh in
  let m1 := max_nl al bl in
  let m2 := if ea then al else bl in
  let ml := if andb ea eb then m1 else m2 in
  (mh, ml).

Lemma max_nl_real :
  forall a b : float, finite a -> finite b ->
  finite (max_nl a b) /\ val (max_nl a b) = Rmax (val a) (val b) /\
  (max_nl a b = a \/ max_nl a b = b).
Proof.
intros a b Fa Fb.
assert (Na : ~ nan a) by (intros N; exact (upward2_nan_not_finite prec emax a N Fa)).
assert (Nb : ~ nan b) by (intros N; exact (upward2_nan_not_finite prec emax b N Fb)).
destruct (proj2 (max_nl_ok_ a b Nb) Na) as [E [L1 L2]].
assert (Fm : finite (max_nl a b)) by (destruct E as [E|E]; rewrite E; assumption).
rewrite (upward_xval_finite prec emax a Fa), (upward_xval_finite prec emax _ Fm) in L1.
rewrite (upward_xval_finite prec emax b Fb), (upward_xval_finite prec emax _ Fm) in L2.
apply upward2_xle_fin in L1. apply upward2_xle_fin in L2.
split; [exact Fm|split; [|exact E]].
destruct E as [E|E]; rewrite E in L1, L2 |- *; unfold Rmax;
  destruct (Rle_dec (val a) (val b)); lra.
Qed.

Lemma same_real :
  forall a b : float, finite a -> finite b -> val a <> 0 ->
  same a b = Req_bool (val a) (val b).
Proof.
intros a b Fa Fb Z.
assert (Na : ~ nan a) by (intros N; exact (upward2_nan_not_finite prec emax a N Fa)).
assert (Nb : ~ nan b) by (intros N; exact (upward2_nan_not_finite prec emax b N Fb)).
destruct (same_ok_ a b Na Nb) as [S1 S2].
rewrite (upward_xval_finite prec emax a Fa), (upward_xval_finite prec emax b Fb) in S1, S2.
destruct (Req_bool_spec (val a) (val b)) as [E|E].
- apply S2; [now rewrite E|]. intros [s K]. rewrite K in Z. apply Z. reflexivity.
- destruct (same a b) eqn:K; [|reflexivity]. elim E. specialize (S1 eq_refl). now injection S1.
Qed.

Lemma lexmax_real :
  forall ah al bh bl : float, finite ah -> finite al -> finite bh -> finite bl ->
  0 <= val ah -> 0 <= val bh -> (val ah = 0 -> val al = 0) -> (val bh = 0 -> val bl = 0) ->
  let m := lexmax_f ah al bh bl in
  let r := lexmax (val ah) (val al) (val bh) (val bl) in
  finite (fst m) /\ finite (snd m) /\ val (fst m) = fst r /\ val (snd m) = snd r.
Proof.
intros ah al bh bl Fah Fal Fbh Fbl Sa Sb Za Zb. cbv zeta.
unfold lexmax_f, lexmax, vmax, eqb, blend. cbv zeta. cbn [fst snd].
destruct (max_nl_real ah bh Fah Fbh) as [Fm [Vm _]].
destruct (max_nl_real al bl Fal Fbl) as [F1 [V1 _]].
set (mh := max_nl ah bh) in *.
assert (Vr : val mh = (if Rlt_bool (val bh) (val ah) then val ah else val bh)).
{ rewrite Vm. unfold Rmax. destruct (Rlt_bool_spec (val bh) (val ah));
  destruct (Rle_dec (val ah) (val bh)); lra. }
split; [exact Fm|]. rewrite <- Vr.
destruct (Req_dec (val mh) 0) as [Z|Z].
- (* the greater head is a zero: both heads and both second limbs are zeros *)
  assert (A0 : val ah = 0) by (generalize (Rmax_l (val ah) (val bh)); rewrite <- Vm; lra).
  assert (B0 : val bh = 0) by (generalize (Rmax_r (val ah) (val bh)); rewrite <- Vm; lra).
  assert (A1 := Za A0). assert (B1 := Zb B0).
  rewrite Z, A0, B0. rewrite (Req_bool_true 0 0 eq_refl).
  destruct (same mh ah); destruct (same mh bh); cbn [andb];
    (split; [assumption|split; [reflexivity|]]); rewrite ?V1; rewrite ?A1, ?B1;
    unfold Rmax; try destruct (Rle_dec 0 0); try destruct (Rlt_bool 0 0); reflexivity.
- rewrite (same_real mh ah Fm Fah Z), (same_real mh bh Fm Fbh Z).
  destruct (Req_bool (val mh) (val ah)); destruct (Req_bool (val mh) (val bh)); cbn [andb];
    (split; [assumption|split; [reflexivity|]]); try reflexivity.
  rewrite V1. unfold Rmax. destruct (Rlt_bool_spec (val bl) (val al));
    destruct (Rle_dec (val al) (val bl)); lra.
Qed.

End MulLane.
