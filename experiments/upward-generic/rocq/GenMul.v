(* The product, the square and the product by a number of the round-up interval of k limbs, in
   the IEEE model, for every k >= 3 (experiments/upward-generic/README.md, steps G1 to G3): the
   statements, the precision condition, and the product lane (product_lane_ok), proved from the
   network of one lane (GenMulLane.v).

   upward_mul_k_spec, upward_sqr_k_spec and upward_mul_num_k_spec are the generated four-limb
   statements over lists, on GenDefs.upward_mul_k, upward_sqr_k and upward_mul_num_k (which
   GenCheckMul.v and GenCheckMulNum.v compare with the shipped four-limb kernels), with the
   precision condition prec_min_mul k (in place of 4 <= prec for the product and the square; the
   shipped product by a number needs none). GenMulKernel.v proves them.

   product_lane_ok is the generic mul4_lane_full (proofs/theories/IeeeUpward4MulLane.v): a lane
   whose operands are of the plus kind (heads >= 0, later limbs <= 0 and each at most
   r = 2^(1-prec) times the one before, as the limbs of upper expansions are) or of the minus kind
   (P <= 0 and Q >= 0 limb by limb), whose leading product passes the overflow test, is a bound
   above the product P Q. The kinds give the bounds that GenMulLane.mul_k_lead_ok takes
   (kind_bounds): a product of a head by a later limb is at most 0; a product of two later limbs
   is at most r p0 . r q0 <= r^2 2^emax = 2 w (w = 2^(1-prec) U); and the leading product, a
   number of the format below Omega, is at most Omega - U.

   The precision condition, prec_min_mul k = log2_up (4 (k - 1)^2): the lane's positive values,
   all at most 2 (k - 1)^2 w, must stay at most U, so 4 (k - 1)^2 <= 2^prec. It is 4 at k = 3,
   6 at k = 4, 7 at k = 6, 8 at k = 8, 10 at k = 16; float's 24 bits allow k up to 2049 (the
   owner's ruling: a minimum precision of at most 24 bits is acceptable, flagged and recorded).
   At k = 4 the shipped proof needs precision 4 (it bounds each product on its own, about U / 3
   in all); this one needs 6. A sufficient condition, not a necessary one: no test fails at
   precision 2 up to k = 8 (README).

   k = 2 is outside: at two limbs the network ends with a single fast_two_sum, not the two_sum
   chain that makes the last pair normalized (the shipped two-limb proof covers it). *)
From Stdlib Require Import Reals ZArith List Bool Lia Lra.
From Flocq Require Import Core Binary.
From Kairn Require Import IeeeVocabulary IeeeExt IeeeDirected IeeeInterval1 IeeeIntervalVocabulary.
From Kairn Require Import IeeeUpwardVocabulary IeeeUpwardVocabulary2 IeeeUpwardVocabularyK.
From Kairn Require Import IeeeUpwardMax IeeeUpwardOps IeeeUpwardOperations.
From Kairn Require IeeeOperations IeeeUpwardOps2.
From Kairn Require IeeeUpward4SumSteps IeeeUpward4MulSteps.
From UG Require GenDefs GenSum GenMulLane.
Import ListNotations.
Open Scope R_scope.

(* The minimum precision of the products at k limbs: 4 (k - 1)^2 <= 2^prec. *)
Definition prec_min_mul (k : nat) : Z := Z.log2_up (Z.of_nat (4 * (k - 1) * (k - 1))).

(* What the condition gives: the cap of GenMulLane (2 C <= 2^prec, C = 2 (k - 1)^2), and
   prec >= 4. *)
Lemma prec_min_mul_spec : forall (prec : Z) (k : nat), (3 <= k)%nat -> (prec_min_mul k <= prec)%Z ->
  2 * INR (2 * (k - 1) * (k - 1)) <= bpow radix2 prec /\ (4 <= prec)%Z.
Proof.
intros prec k Hk H. unfold prec_min_mul in H.
set (a := Z.of_nat (4 * (k - 1) * (k - 1))) in H.
assert (Ha : (16 <= a)%Z).
{ unfold a. assert (L : (16 <= 4 * (k - 1) * (k - 1))%nat) by nia. lia. }
assert (L16 := Z.log2_up_le_mono 16 a Ha). change (Z.log2_up 16) with 4%Z in L16.
assert (Hs := Z.log2_up_spec a ltac:(lia)).
assert (Hm : (2 ^ Z.log2_up a <= 2 ^ prec)%Z) by (apply Z.pow_le_mono_r; lia).
split; [|lia].
replace (2 * INR (2 * (k - 1) * (k - 1))) with (INR (4 * (k - 1) * (k - 1)))
  by (rewrite !mult_INR; change (INR 2) with (1 + 1); change (INR 4) with (1 + 1 + 1 + 1); ring).
rewrite INR_IZR_INZ. fold a. rewrite <- IZR_Zpower by lia. apply IZR_le.
change (Zpower radix2 prec) with (2 ^ prec)%Z. lia.
Qed.

(** * The statements of the interval kernels, for every k >= 3 *)

(* The shape of upward_mul_4_spec over lists of one length k >= 3, with the precision condition
   prec_min_mul k in place of 4 <= prec. *)
Definition upward_mul_k_spec : Prop :=
  forall (prec emax : Z) (prec_gt_0_ : Prec_gt_0 prec)
         (prec_lt_emax_ : BinarySingleNaN.Prec_lt_emax prec emax)
         (nan_plus nan_minus nan_mult : nan2 prec emax) (nan_fma : nan3 prec emax)
         (nan_opp nan_abs : nan1 prec emax)
         (nan_const : {x : binary_float prec emax | is_nan prec emax x = true})
         (min_nl max_nl : binary_float prec emax -> binary_float prec emax -> binary_float prec emax)
         (min_nl_ok_ : min_nl_ok prec emax min_nl) (max_nl_ok_ : max_nl_ok prec emax max_nl)
         (le0 : binary_float prec emax -> bool) (le0_ok_ : sign_ok prec emax le0),
  forall (k : nat) (XU XN YU YN : list (binary_float prec emax)),
  (3 <= k)%nat -> (prec_min_mul k <= prec)%Z ->
  length XU = k -> length XN = k -> length YU = k -> length YN = k ->
  upward_k XU XN -> upward_k YU YN ->
  let '(ZU, ZN) := GenDefs.upward_mul_k prec emax nan_plus nan_minus nan_mult nan_fma nan_opp
                     nan_abs nan_const min_nl max_nl le0 XU XN YU YN in
  let X := in_upward_k XU XN in
  let Y := in_upward_k YU YN in
  length ZU = k /\ length ZN = k /\
  upward_k ZU ZN /\
  (upward_empty_k ZU ZN <-> upward_empty_k XU XN \/ upward_empty_k YU YN) /\
  (forall x y : R, X x -> Y y -> in_upward_k ZU ZN (x * y)) /\
  (upward_bounded_k ZU ZN -> forall z : R, range_2 Rmult X Y z -> Rabs z <= omega prec emax).

Definition upward_sqr_k_spec : Prop :=
  forall (prec emax : Z) (prec_gt_0_ : Prec_gt_0 prec)
         (prec_lt_emax_ : BinarySingleNaN.Prec_lt_emax prec emax)
         (nan_plus nan_minus nan_mult : nan2 prec emax) (nan_fma : nan3 prec emax)
         (nan_opp nan_abs : nan1 prec emax)
         (nan_const : {x : binary_float prec emax | is_nan prec emax x = true})
         (min_nl max_nl : binary_float prec emax -> binary_float prec emax -> binary_float prec emax)
         (min_nl_ok_ : min_nl_ok prec emax min_nl) (max_nl_ok_ : max_nl_ok prec emax max_nl)
         (le0 : binary_float prec emax -> bool) (le0_ok_ : sign_ok prec emax le0),
  forall (k : nat) (XU XN : list (binary_float prec emax)),
  (3 <= k)%nat -> (prec_min_mul k <= prec)%Z ->
  length XU = k -> length XN = k -> upward_k XU XN ->
  let '(ZU, ZN) := GenDefs.upward_sqr_k prec emax nan_plus nan_minus nan_mult nan_fma nan_opp
                     nan_abs nan_const min_nl max_nl le0 XU XN in
  let X := in_upward_k XU XN in
  length ZU = k /\ length ZN = k /\
  upward_k ZU ZN /\
  (upward_empty_k ZU ZN <-> upward_empty_k XU XN) /\
  (forall x : R, X x -> in_upward_k ZU ZN (x * x)) /\
  (upward_bounded_k ZU ZN ->
   forall z : R, range_1 (fun x : R => x * x) X z -> Rabs z <= omega prec emax).

(* x * t, t a number: the shape of upward_mul_num_4_spec over lists of one length k >= 3, with the
   precision condition prec_min_mul k (the shipped four-limb theorem holds at every precision: its
   network leaves out the operations on the zero limbs of (|t|, 0, ..., 0), which this model
   computes on +0, GenDefs.v). *)
Definition upward_mul_num_k_spec : Prop :=
  forall (prec emax : Z) (prec_gt_0_ : Prec_gt_0 prec)
         (prec_lt_emax_ : BinarySingleNaN.Prec_lt_emax prec emax)
         (nan_plus nan_minus nan_mult : nan2 prec emax) (nan_fma : nan3 prec emax)
         (nan_opp nan_abs : nan1 prec emax)
         (nan_const : {x : binary_float prec emax | is_nan prec emax x = true})
         (min_nl max_nl : binary_float prec emax -> binary_float prec emax -> binary_float prec emax)
         (min_nl_ok_ : min_nl_ok prec emax min_nl) (max_nl_ok_ : max_nl_ok prec emax max_nl),
  forall (k : nat) (XU XN : list (binary_float prec emax)) (t : binary_float prec emax),
  (3 <= k)%nat -> (prec_min_mul k <= prec)%Z ->
  length XU = k -> length XN = k -> upward_k XU XN ->
  let '(ZU, ZN) := GenDefs.upward_mul_num_k prec emax nan_plus nan_minus nan_mult nan_fma nan_opp
                     nan_abs nan_const min_nl max_nl XU XN t in
  let X := in_upward_k XU XN in
  let T := in_number_1 t in
  length ZU = k /\ length ZN = k /\
  upward_k ZU ZN /\
  (upward_empty_k ZU ZN <-> upward_empty_k XU XN) /\
  (forall x t' : R, X x -> T t' -> in_upward_k ZU ZN (x * t')) /\
  (upward_bounded_k ZU ZN -> forall z : R, range_2 Rmult X T z -> Rabs z <= omega prec emax).

(** * The product lane *)

Section GenMul.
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
Local Set Default Proof Using "All".

Notation Om := (omega prec emax).
Notation U := (bpow radix2 (emax - prec)).
Notation T := (bpow radix2 emax).
Notation r := (bpow radix2 (1 - prec)).
Notation uw := (bpow radix2 (emax - prec + (1 - prec))).
Notation pzero := (IeeeOperations.pzero prec emax).
Notation fabs := (IeeeOperations.abs prec emax nan_abs).
Notation flt := (IeeeOperations.lt prec emax).
Notation cmax := (IeeeUpwardOperations.cmax prec emax).
Notation mul_ru := (IeeeUpwardOperations.mul_ru prec emax nan_mult).

Local Notation product_lane :=
  (GenDefs.product_lane prec emax nan_plus nan_minus nan_mult nan_fma nan_opp nan_abs min_nl max_nl).
Local Notation mul_k_lead :=
  (GenDefs.mul_k_lead prec emax nan_plus nan_minus nan_mult nan_fma nan_opp nan_abs min_nl max_nl).
Local Notation guard := (GenDefs.guard prec emax nan_plus nan_minus min_nl max_nl).
Local Notation clamp := (GenDefs.clamp prec emax nan_abs).
Local Notation G x := (x prec emax _ _ nan_plus nan_minus nan_abs min_nl max_nl min_ok max_ok)
  (only parsing).
Local Notation M x :=
  (x prec emax _ _ nan_plus nan_minus nan_mult nan_fma nan_opp nan_abs min_nl max_nl min_ok max_ok)
  (only parsing).

(* Later limbs at most 0, each at most r times the one before in magnitude. *)
Fixpoint ratio_tail (prev : R) (l : list float) : Prop :=
  match l with
  | [] => True
  | a :: l' => val a <= 0 /\ Rabs (val a) <= r * prev /\ ratio_tail (Rabs (val a)) l'
  end.

Definition plus_kind_k (P Q : list float) : Prop :=
  match P, Q with
  | p0 :: ps, q0 :: qs => 0 <= val p0 /\ 0 <= val q0 /\ ratio_tail (val p0) ps /\ ratio_tail (val q0) qs
  | _, _ => False
  end.

Definition minus_kind_k (P Q : list float) : Prop :=
  Forall (fun a => val a <= 0) P /\ Forall (fun a => 0 <= val a) Q.

(** * The bounds that the kinds give *)

Lemma nth_forall : forall (Pr : float -> Prop) (l : list float) i,
  Forall Pr l -> Pr pzero -> Pr (nth i l pzero).
Proof.
intros Pr l i H Z. destruct (Nat.lt_ge_cases i (length l)) as [L|L].
- rewrite Forall_forall in H. apply H. apply nth_In. exact L.
- rewrite nth_overflow by exact L. exact Z.
Qed.

Lemma r_le_1 : r <= 1.
Proof.
change 1 with (bpow radix2 0). apply bpow_le.
assert (H : (0 < prec)%Z) by exact prec_gt_0_. lia.
Qed.

(* Every later limb of a ratio tail is at most 0 and at most r times the head in magnitude. *)
Lemma ratio_nth : forall (l : list float) (prev : R), 0 <= prev -> ratio_tail prev l ->
  forall i, val (nth i l pzero) <= 0 /\ Rabs (val (nth i l pzero)) <= r * prev.
Proof.
assert (Rp := bpow_gt_0 radix2 (1 - prec)). assert (R1 := r_le_1).
induction l as [|a l IH]; intros prev Hp H i.
- assert (E : val (nth i [] pzero) = 0) by (destruct i; reflexivity).
  rewrite E, Rabs_R0. split; [lra|]. apply Rmult_le_pos; lra.
- destruct H as [Na [Ra Ht]]. destruct i as [|i']; cbn [nth]; [split; assumption|].
  destruct (IH (Rabs (val a)) (Rabs_pos _) Ht i') as [N R]. split; [exact N|].
  assert (A : r * Rabs (val a) <= 1 * Rabs (val a)) by (apply Rmult_le_compat_r; [apply Rabs_pos|exact R1]).
  lra.
Qed.

Lemma kind_bounds : (2 <= prec)%Z -> forall P Q : list float,
  Forall (fun a => finite a) P -> Forall (fun a => finite a) Q ->
  plus_kind_k P Q \/ minus_kind_k P Q ->
  flt (fabs (mul_ru (nth 0 P pzero) (nth 0 Q pzero))) cmax = true ->
  (forall i j : nat, (i = 0 \/ j = 0)%nat -> (i + j <> 0)%nat ->
     val (nth i P pzero) * val (nth j Q pzero) <= 0) /\
  (forall i j : nat, (1 <= i)%nat -> (1 <= j)%nat ->
     val (nth i P pzero) * val (nth j Q pzero) <= INR 2 * uw) /\
  val (nth 0 P pzero) * val (nth 0 Q pzero) <= Om /\
  val (mul_ru (nth 0 P pzero) (nth 0 Q pzero)) + U <= Om.
Proof.
intros Hp2 P Q FP FQ Kind Tst.
assert (Fp0 : finite (nth 0 P pzero)) by (apply (nth_forall (fun a => finite a)); [exact FP|reflexivity]).
assert (Fq0 : finite (nth 0 Q pzero)) by (apply (nth_forall (fun a => finite a)); [exact FQ|reflexivity]).
destruct (M IeeeUpward4MulSteps.utest _ _ _ eq_refl Tst Fp0 Fq0) as [Fp [Lp K00]].
destruct (M IeeeUpward4MulSteps.umul _ _ _ eq_refl Fp0 Fq0 K00) as [_ [Lm Gm]].
assert (Up := bpow_gt_0 radix2 (emax - prec)).
assert (UO := IeeeUpward4MulSteps.U_le_Om prec emax Hp2).
assert (Op := G IeeeUpward4SumSteps.Om_pos).
assert (Rp := bpow_gt_0 radix2 (1 - prec)).
destruct Kind as [Kp|[Np Nq]].
- destruct P as [|p0 ps]; [destruct Kp|]. destruct Q as [|q0 qs]; [destruct Kp|].
  destruct Kp as [Hp0 [Hq0 [Rp' Rq']]].
  cbn [nth] in Fp0, Fq0, Fp, Lp, K00, Lm, Gm |- *.
  assert (RP := ratio_nth ps (val p0) Hp0 Rp'). assert (RQ := ratio_nth qs (val q0) Hq0 Rq').
  split; [|split; [|split]].
  + intros i j Z N. destruct i as [|i']; destruct j as [|j']; try lia; cbn [nth].
    * destruct (RQ j') as [N2 _]. nra.
    * destruct (RP i') as [N1 _]. nra.
  + intros i j Hi Hj. destruct i as [|i']; [lia|]. destruct j as [|j']; [lia|]. cbn [nth].
    destruct (RP i') as [N1 R1]. destruct (RQ j') as [N2 R2].
    rewrite Rabs_left1 in R1, R2 by assumption.
    assert (EU : uw = r * U) by (rewrite <- bpow_plus; f_equal; ring).
    assert (rT := IeeeUpward4MulSteps.r_T prec emax).
    assert (OT := IeeeUpward4MulSteps.Om_U' prec emax).
    assert (A1 : val (nth i' ps pzero) * val (nth j' qs pzero) <= (r * val p0) * (r * val q0)).
    { replace (val (nth i' ps pzero) * val (nth j' qs pzero))
        with ((- val (nth i' ps pzero)) * (- val (nth j' qs pzero))) by ring.
      apply Rmult_le_compat; lra. }
    assert (A2 : r * r * (val p0 * val q0) <= r * r * T)
      by (apply Rmult_le_compat_l; [nra|lra]).
    change (INR 2) with (1 + 1). rewrite EU.
    assert (A3 : r * (r * T) = r * (2 * U)) by (rewrite rT; reflexivity).
    nra.
  + exact K00.
  + apply (IeeeUpward4MulSteps.below_Om prec emax Hp2).
    * apply (G IeeeUpward4SumSteps.val_fmt).
    * assert (P0 : 0 <= val p0 * val q0) by (apply Rmult_le_pos; assumption). lra.
    * apply Rle_lt_trans with (Rabs (val (mul_ru p0 q0))); [apply Rle_abs|exact Lp].
- assert (Z0 : val pzero = 0) by reflexivity.
  assert (NP : forall i, val (nth i P pzero) <= 0)
    by (intros i; apply (nth_forall (fun a => val a <= 0)); [exact Np|cbv beta; lra]).
  assert (PQ : forall j, 0 <= val (nth j Q pzero))
    by (intros j; apply (nth_forall (fun a => 0 <= val a)); [exact Nq|cbv beta; lra]).
  assert (Neg : forall i j, val (nth i P pzero) * val (nth j Q pzero) <= 0)
    by (intros i j; generalize (NP i) (PQ j); intros A B; nra).
  assert (P2 : 0 <= INR 2 * uw) by (apply Rmult_le_pos; [apply pos_INR|apply bpow_ge_0]).
  split; [intros i j _ _; apply Neg|].
  split; [intros i j _ _; generalize (Neg i j); lra|].
  split; [generalize (Neg 0%nat 0%nat); lra|].
  assert (Hm : val (mul_ru (nth 0 P pzero) (nth 0 Q pzero)) <= 0)
    by (apply Gm; [apply generic_format_0|lra|apply Neg]).
  lra.
Qed.

(** * The lane *)

Lemma mul_k_lead_fst : forall P Q : list float, (2 <= length P)%nat ->
  fst (mul_k_lead P Q) = mul_ru (nth 0 P pzero) (nth 0 Q pzero).
Proof.
intros P Q H. unfold GenDefs.mul_k_lead.
destruct (length P) as [|[|k2]]; [lia|lia|].
lazymatch goal with |- context [match ?X with pair _ _ => _ end] => destruct X end.
reflexivity.
Qed.

Lemma clamp_fin : forall (g0 : float) gt, finite g0 ->
  clamp (g0 :: gt) = g0 :: map (fun a => if negb (Rlt_bool (Rabs (val g0)) Om) then pzero else a) gt.
Proof.
intros g0 gt Fg. cbn [GenDefs.clamp]. cbv zeta.
assert (K : flt (fabs g0) cmax = Rlt_bool (Rabs (val g0)) Om).
{ destruct (flt (fabs g0) cmax) eqn:K.
  - apply (IeeeUpwardOps2.lt_abs_cmax prec emax nan_abs) in K. destruct K as [_ K].
    rewrite (Rlt_bool_true _ _ K). reflexivity.
  - destruct (Rlt_bool_spec (Rabs (val g0)) Om) as [Q|Q]; [|reflexivity].
    rewrite (proj2 (IeeeUpwardOps2.lt_abs_cmax prec emax nan_abs g0) (conj Fg Q)) in K.
    discriminate K. }
rewrite K. reflexivity.
Qed.

(* The magnitude of a plus lane: where the leading product passes the overflow test, every value
   of the network's result is finite and its head at most Omega. *)
Lemma plus_network_magnitude : forall P Q : list float,
  length P = length Q -> (3 <= length P)%nat -> (prec_min_mul (length P) <= prec)%Z ->
  Forall (fun a => finite a) P -> Forall (fun a => finite a) Q -> plus_kind_k P Q ->
  flt (fabs (mul_ru (nth 0 P pzero) (nth 0 Q pzero))) cmax = true ->
  let z := snd (mul_k_lead P Q) in
  Forall (fun a => finite a) z /\ val (hd pzero z) <= Om.
Proof.
intros P Q Len Hk Hp FP FQ Kind Tst z.
destruct (prec_min_mul_spec prec (length P) Hk Hp) as [HC Hp4].
destruct (kind_bounds ltac:(lia) P Q FP FQ (or_introl Kind) Tst) as [H0 [H2 [H00 Hh]]].
destruct (mul_k_lead P Q) as [p z'] eqn:E. unfold z. cbn [snd].
destruct (M GenMulLane.mul_k_lead_ok _ HC ltac:(lia) (length P) P Q Hk eq_refl (eq_sym Len) FP FQ
            H0 H2 H00 Hh eq_refl p z' E) as [_ [_ [Fz _]]].
split; [exact Fz|]. exact (proj2 (G IeeeUpward4SumSteps.val_Om _)).
Qed.

(* The generic mul4_lane_full. *)
Theorem product_lane_ok : forall P Q : list float,
  length P = length Q -> (3 <= length P)%nat -> (prec_min_mul (length P) <= prec)%Z ->
  Forall (fun a => finite a) P -> Forall (fun a => finite a) Q ->
  plus_kind_k P Q \/ minus_kind_k P Q ->
  fst (product_lane P Q) = false ->
  length (snd (product_lane P Q)) = length P /\ finite (hd pzero (snd (product_lane P Q))) /\
  upward_bound_k (snd (product_lane P Q)) /\
  xle (XFin (val_k P * val_k Q)) (xval_k (snd (product_lane P Q))) = true.
Proof.
intros P Q Len Hk Hp FP FQ Kind Tst.
destruct (prec_min_mul_spec prec (length P) Hk Hp) as [HC Hp4].
assert (Fst := mul_k_lead_fst P Q ltac:(lia)).
unfold GenDefs.product_lane in Tst |- *.
destruct (mul_k_lead P Q) as [p z] eqn:E. cbn [fst snd] in Tst, Fst |- *. subst p.
assert (Tst' : flt (fabs (mul_ru (nth 0 P pzero) (nth 0 Q pzero))) cmax = true)
  by (destruct (flt (fabs (mul_ru (nth 0 P pzero) (nth 0 Q pzero))) cmax); [reflexivity|discriminate Tst]).
destruct (kind_bounds ltac:(lia) P Q FP FQ Kind Tst') as [H0 [H2 [H00 Hh]]].
destruct (M GenMulLane.mul_k_lead_ok _ HC ltac:(lia) (length P) P Q Hk eq_refl (eq_sym Len) FP FQ
            H0 H2 H00 Hh eq_refl _ z E) as [_ [Lz [Fz [Nz [Sz Cz]]]]].
assert (Hz : (2 <= length z)%nat) by lia.
destruct (G GenSum.guard_ok (Nat.max 1 (length z - 2)) z _ Hz Fz Nz Sz Cz) as [Lg [Fg [Ng [Sg Pg]]]].
fold (guard z) in Lg, Fg, Ng, Sg, Pg.
destruct (guard z) as [|g0 gt] eqn:Eg; [cbn [length] in Lg; lia|].
inversion Fg as [|? ? Fg0 Fgt]; subst. cbn [tl hd] in Ng, Pg.
rewrite (clamp_fin g0 gt Fg0).
split; [cbn [length] in Lg |- *; rewrite length_map; lia|]. split; [exact Fg0|].
apply (G IeeeUpward4SumSteps.specials_k); try assumption. reflexivity.
Qed.

End GenMul.
