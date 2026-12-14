(* Probe S0 (experiments only; not part of the audited tree): containment of the residual division
   on the round-up interval of k limbs, by composition of the proved generic kernels
   (proofs/gen/UpwardKStatements.v, whose theorems are in proofs/theories/IeeeUpwardK*.v).

   The C++ prototype (experiments/t1-s0/cpp/upward_res.hpp, div_narrow) computes, for Y > 0:
       T_0 = X,  T_(i+1) = T_i - Y * q_i   (i < k: upward_mul_num_k, then upward_sub_k),
       Z_0 = T_k * R                         (upward_mul_k),
       Z   = (...(Z_0 + q_(k-1)) + ...) + q_0   (upward_add_num_k),
   with q_i doubles from heads (any values) and R = [RD(1/yu0), RU(1/yl0)], a state of one limb
   followed by zeros, from Y's heads and two divisions rounded upward. The identity
       x / y = Q + (x - Q y) / y,  Q = q_0 + ... + q_(k-1),
   holds for every Q and every y <> 0, so containment needs nothing about the q_i: the theorem below
   is stated for ANY list of floats qs, which also covers non-finite ones (a product with a
   non-finite number is the whole line in the kernels' statements, through in_number_1).

   What is proved here (no Admitted):
     - chain_ok:  every T_i contains x - (sum of the q's so far) y for all x in X, y in Y;
     - adds_ok:   adding the q's back;
     - div_res_contains: the composed result is canonical, has k limbs, and contains x / y for every
       x in X and y in Y, given a canonical R of k limbs containing 1 / y for every y in Y.
   What is Admitted (the probe's list):
     - recip_state_ok: the state R built from Y's heads with two divisions rounded upward (Flocq's
       Bdiv with mode_UP) is canonical and contains 1/y for y in Y, when Y's lower head is > 0.
   Not covered: the wide path (two chains on near points of the bounds, and the join of lanes), the
   sign cases (Y < 0 by negation, 0 in Y), the overflow guard; each is a further composition. *)
From Stdlib Require Import Reals ZArith List Lia Lra.
From Flocq Require Import Core Binary.
From Kairn Require Import IeeeVocabulary IeeeIntervalVocabulary IeeeUpwardOperations IeeeUpwardVocabulary
  IeeeUpwardVocabulary2 IeeeUpwardVocabularyK.
From Kairn.Gen Require Import UpwardKStatements.
From Kairn.Gen Require UpwardKModel.
From Kairn Require IeeeUpwardKSum IeeeUpwardKSumNum IeeeUpwardKMul.
Import ListNotations.
Open Scope R_scope.

Section DivResidual.

Variables prec emax : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.
Context {prec_lt_emax_ : BinarySingleNaN.Prec_lt_emax prec emax}.
Variables (nan_plus nan_minus nan_mult : nan2 prec emax) (nan_fma : nan3 prec emax)
          (nan_opp nan_abs : nan1 prec emax)
          (nan_const : {x : binary_float prec emax | is_nan prec emax x = true})
          (min_nl max_nl : binary_float prec emax -> binary_float prec emax -> binary_float prec emax)
          (min_nl_ok_ : min_nl_ok prec emax min_nl) (max_nl_ok_ : max_nl_ok prec emax max_nl)
          (le0 : binary_float prec emax -> bool) (le0_ok_ : sign_ok prec emax le0).
Notation float := (binary_float prec emax).
Notation state := (list float * list float)%type.

Definition sub_k (X Y : state) : state :=
  UpwardKModel.upward_sub_k prec emax nan_plus nan_minus nan_abs min_nl max_nl (fst X) (snd X) (fst Y) (snd Y).
Definition mul_k (X Y : state) : state :=
  UpwardKModel.upward_mul_k prec emax nan_plus nan_minus nan_mult nan_fma nan_opp nan_abs nan_const min_nl
    max_nl le0 (fst X) (snd X) (fst Y) (snd Y).
Definition mul_num_k (X : state) (t : float) : state :=
  UpwardKModel.upward_mul_num_k prec emax nan_plus nan_minus nan_mult nan_fma nan_opp nan_abs nan_const
    min_nl max_nl (fst X) (snd X) t.
Definition add_num_k (X : state) (t : float) : state :=
  UpwardKModel.upward_add_num_k prec emax nan_plus nan_minus nan_opp nan_abs min_nl max_nl (fst X) (snd X) t.

(* A canonical state of k limbs, and its members. *)
Definition ok_k (k : nat) (X : state) : Prop :=
  length (fst X) = k /\ length (snd X) = k /\ upward_k (fst X) (snd X).
Definition mem (X : state) (x : R) : Prop := in_upward_k (fst X) (snd X) x.

(* ---- the kernels' theorems, restated on states ---- *)

Lemma sub_ok k X Y : (2 <= k)%nat -> ok_k k X -> ok_k k Y ->
  ok_k k (sub_k X Y) /\ forall x y, mem X x -> mem Y y -> mem (sub_k X Y) (x - y).
Proof.
  intros Hk [HX1 [HX2 HX]] [HY1 [HY2 HY]].
  pose proof (IeeeUpwardKSum.upward_sub_k_correct prec emax prec_gt_0_ prec_lt_emax_ nan_plus nan_minus
                nan_abs min_nl max_nl min_nl_ok_ max_nl_ok_ k (fst X) (snd X) (fst Y) (snd Y)
                Hk HX1 HX2 HY1 HY2 HX HY) as S.
  unfold sub_k, ok_k, mem.
  destruct (UpwardKModel.upward_sub_k prec emax nan_plus nan_minus nan_abs min_nl max_nl
              (fst X) (snd X) (fst Y) (snd Y)) as [ZU ZN].
  simpl in *. tauto.
Qed.

Lemma mul_ok k X Y : (3 <= k)%nat -> (4 * (Z.of_nat k - 1) ^ 2 <= 2 ^ prec)%Z -> ok_k k X -> ok_k k Y ->
  ok_k k (mul_k X Y) /\ forall x y, mem X x -> mem Y y -> mem (mul_k X Y) (x * y).
Proof.
  intros Hk Hp [HX1 [HX2 HX]] [HY1 [HY2 HY]].
  pose proof (IeeeUpwardKMul.upward_mul_k_correct prec emax prec_gt_0_ prec_lt_emax_ nan_plus nan_minus
                nan_mult nan_fma nan_opp nan_abs nan_const min_nl max_nl min_nl_ok_ max_nl_ok_ le0 le0_ok_
                k (fst X) (snd X) (fst Y) (snd Y) Hk Hp HX1 HX2 HY1 HY2 HX HY) as S.
  unfold mul_k, ok_k, mem.
  destruct (UpwardKModel.upward_mul_k prec emax nan_plus nan_minus nan_mult nan_fma nan_opp nan_abs
              nan_const min_nl max_nl le0 (fst X) (snd X) (fst Y) (snd Y)) as [ZU ZN].
  simpl in *. tauto.
Qed.

Lemma mul_num_ok k X t : (3 <= k)%nat -> (4 * (Z.of_nat k - 1) ^ 2 <= 2 ^ prec)%Z -> ok_k k X ->
  ok_k k (mul_num_k X t) /\ forall x, mem X x -> mem (mul_num_k X t) (x * val t).
Proof.
  intros Hk Hp [HX1 [HX2 HX]].
  pose proof (IeeeUpwardKMul.upward_mul_num_k_correct prec emax prec_gt_0_ prec_lt_emax_ nan_plus
                nan_minus nan_mult nan_fma nan_opp nan_abs nan_const min_nl max_nl min_nl_ok_ max_nl_ok_
                k (fst X) (snd X) t Hk Hp HX1 HX2 HX) as S.
  unfold mul_num_k, ok_k, mem.
  destruct (UpwardKModel.upward_mul_num_k prec emax nan_plus nan_minus nan_mult nan_fma nan_opp nan_abs
              nan_const min_nl max_nl (fst X) (snd X) t) as [ZU ZN].
  simpl in *.
  destruct S as [S1 [S2 [S3 [_ [S5 _]]]]].
  split; [tauto |].
  intros x0 Hx0. apply S5; [exact Hx0 | intros _; reflexivity].
Qed.

Lemma add_num_ok k X t : (2 <= k)%nat -> ok_k k X ->
  ok_k k (add_num_k X t) /\ forall x, mem X x -> mem (add_num_k X t) (x + val t).
Proof.
  intros Hk [HX1 [HX2 HX]].
  pose proof (IeeeUpwardKSumNum.upward_add_num_k_correct prec emax prec_gt_0_ prec_lt_emax_ nan_plus
                nan_minus nan_opp nan_abs min_nl max_nl min_nl_ok_ max_nl_ok_
                k (fst X) (snd X) t Hk HX1 HX2 HX) as S.
  unfold add_num_k, ok_k, mem.
  destruct (UpwardKModel.upward_add_num_k prec emax nan_plus nan_minus nan_opp nan_abs min_nl max_nl
              (fst X) (snd X) t) as [ZU ZN].
  simpl in *.
  destruct S as [S1 [S2 [S3 [_ [S5 _]]]]].
  split; [tauto |].
  intros x0 Hx0. apply S5; [exact Hx0 | intros _; reflexivity].
Qed.

(* ---- the composition ---- *)

Fixpoint chain (T Y : state) (qs : list float) : state :=
  match qs with
  | [] => T
  | q :: qs' => chain (sub_k T (mul_num_k Y q)) Y qs'
  end.

Fixpoint add_nums (Z : state) (qs : list float) : state :=
  match qs with
  | [] => Z
  | q :: qs' => add_num_k (add_nums Z qs') q
  end.

Definition qsum (qs : list float) : R := fold_right (fun q r => val q + r) 0 qs.

Definition div_res (X Y R : state) (qs : list float) : state :=
  add_nums (mul_k (chain X Y qs) R) qs.

Section WithK.
Variable k : nat.
Hypothesis Hk : (3 <= k)%nat.
Hypothesis Hp : (4 * (Z.of_nat k - 1) ^ 2 <= 2 ^ prec)%Z.

Lemma chain_ok (X Y : state) (qs : list float) :
  ok_k k Y ->
  forall (T : state) (Q0 : R),
  ok_k k T ->
  (forall x y, mem X x -> mem Y y -> mem T (x - Q0 * y)) ->
  ok_k k (chain T Y qs) /\
  (forall x y, mem X x -> mem Y y -> mem (chain T Y qs) (x - (Q0 + qsum qs) * y)).
Proof.
  intros HY. induction qs as [| q qs IH]; intros T Q0 HT Hmem; simpl.
  - split; [exact HT |]. intros x y Hx Hy. rewrite Rplus_0_r. exact (Hmem x y Hx Hy).
  - destruct (mul_num_ok k Y q Hk Hp HY) as [HP HPm].
    destruct (sub_ok k T (mul_num_k Y q) ltac:(lia) HT HP) as [HS HSm].
    destruct (IH (sub_k T (mul_num_k Y q)) (Q0 + val q) HS) as [H1 H2].
    + intros x y Hx Hy.
      replace (x - (Q0 + val q) * y) with ((x - Q0 * y) - y * val q) by ring.
      apply HSm; [exact (Hmem x y Hx Hy) | exact (HPm y Hy)].
    + split; [exact H1 |].
      intros x y Hx Hy.
      replace (x - (Q0 + (val q + qsum qs)) * y) with (x - (Q0 + val q + qsum qs) * y) by ring.
      exact (H2 x y Hx Hy).
Qed.

Lemma adds_ok (Z : state) (qs : list float) :
  ok_k k Z -> ok_k k (add_nums Z qs) /\ forall z, mem Z z -> mem (add_nums Z qs) (z + qsum qs).
Proof.
  intros HZ. induction qs as [| q qs IH]; simpl.
  - split; [exact HZ |]. intros z Hz. rewrite Rplus_0_r. exact Hz.
  - destruct IH as [H1 H2].
    destruct (add_num_ok k (add_nums Z qs) q ltac:(lia) H1) as [H3 H4].
    split; [exact H3 |].
    intros z Hz. replace (z + (val q + qsum qs)) with ((z + qsum qs) + val q) by ring.
    exact (H4 _ (H2 z Hz)).
Qed.

(* The containment theorem of the composition: for every list of floats qs (the chosen partial
   quotients) and every canonical R containing the reciprocals of the members of Y. *)
Theorem div_res_contains (X Y R : state) (qs : list float) :
  ok_k k X -> ok_k k Y -> ok_k k R ->
  (forall y, mem Y y -> y <> 0 /\ mem R (/ y)) ->
  ok_k k (div_res X Y R qs) /\
  (forall x y, mem X x -> mem Y y -> mem (div_res X Y R qs) (x / y)).
Proof.
  intros HX HY HR HRm.
  destruct (chain_ok X Y qs HY X 0 HX) as [HC HCm].
  { intros x y Hx Hy. replace (x - 0 * y) with x by ring. exact Hx. }
  destruct (mul_ok k (chain X Y qs) R Hk Hp HC HR) as [HM HMm].
  destruct (adds_ok (mul_k (chain X Y qs) R) qs HM) as [HA HAm].
  unfold div_res. split; [exact HA |].
  intros x y Hx Hy.
  destruct (HRm y Hy) as [Hy0 Hry].
  replace (x / y) with ((x - (0 + qsum qs) * y) * / y + qsum qs) by (field; exact Hy0).
  apply HAm. apply HMm; [exact (HCm x y Hx Hy) | exact Hry].
Qed.

End WithK.

(* ---- the one-limb enclosure of the reciprocal (Admitted in the probe) ---- *)

(* R = [RD(1/b), RU(1/a)] for a = the lower head of Y (rounded down) > 0 and b = its upper head,
   as a state of k limbs: (RU(1/a), 0, ..., 0) and (RU(-1/b), 0, ..., 0) = (-RD(1/b), 0, ...).
   div_up is IEEE 754 division rounded toward +infinity (Flocq's Bdiv with mode_UP; the C++ is a
   division of doubles under the rounding mode upward), one and mone the floats 1 and -1. *)
Variable nan_div : nan2 prec emax.
Variables one mone : float.
Hypothesis one_ok : finite one /\ val one = 1.
Hypothesis mone_ok : finite mone /\ val mone = -1.
Definition div_up (a b : float) : float :=
  Bdiv prec emax prec_gt_0_ prec_lt_emax_ nan_div BinarySingleNaN.mode_UP a b.

Definition recip_state (k : nat) (a b : float) : state :=
  (div_up one a :: repeat (B754_zero prec emax false) (Nat.pred k),
   div_up mone b :: repeat (B754_zero prec emax false) (Nat.pred k)).

Lemma recip_state_ok (k : nat) (YU YN : list float) (a b : float) :
  (2 <= k)%nat -> ok_k k (YU, YN) ->
  (* a and b are the heads of Y's bounds: a = -(head of YN), b = head of YU, a > 0, both finite *)
  finite a -> finite b -> 0 < val a ->
  (forall y, mem (YU, YN) y -> val a <= y <= val b) ->
  ok_k k (recip_state k a b) /\ forall y, mem (YU, YN) y -> y <> 0 /\ mem (recip_state k a b) (/ y).
Proof.
  (* Outline: Bdiv_correct (BinarySingleNaN/Binary) with mode_UP: no overflow since |1/a| <= 1/eta
     < Omega... (needs eta * Omega >= 1, true in Flocq's formats with emax > prec), so
     val (div_up 1 a) = RU(1/a) >= 1/a >= 1/y; and RU(-1/b) >= -1/b >= -1/y; upper_exp of a head
     followed by zeros (upper_pair h 0: RU(h) = h for a float h); nonempty since RD(1/b) <= RU(1/a). *)
Admitted.

End DivResidual.
