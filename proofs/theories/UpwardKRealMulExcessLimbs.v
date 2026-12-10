(* Round-up expansions in the real model: the width bound of the guarded product of three and four
   limbs under a CONDITION ON THE LIMBS of the operands, with no threshold on the size of the
   result (docs/developer/design/upward-k.md, "The product"). The networks and their cores:
   UpwardKRealMulExcess3.v, UpwardKRealMulExcess4.v.

   The condition, read on the operands P = [a0; a1; ...] and Q = [b0; b1; ...] of one lane, with
   u = 2^-prec, rho = 2u, eta = 2^emin (limbs3, limbs4):
     eta <= rho^(k+1) |a0 b0|                                    (the heads' product)
     and (a1 b1 <= 0 or c eta <= |a0 b1| + |a1 b0|)              (the second limbs),
   c = 16 at k = 3, 64 at k = 4. The first part keeps the heads' product far above the
   subnormals: rho^(k+1) |a0 b0| >= eta, that is |a0 b0| >= 2^(emin + (k+1)(prec-1)). The second
   part is the one the core theorems need: the products of two tails all <= 0 (regime I), or the
   products of a head by a second limb at least c eta, so that they do not underflow against the
   eta's the roundings of the lower products add (regime II). In the two mirror lanes of the case
   table a1 b1 <= 0 always (limbs3_mirror, limbs3_oppl and the same at four limbs: there the
   condition is the heads' product alone); in the first lane (both operands of value >= 0, tails
   <= 0) a1 b1 >= 0, and a1 b1 <= 0 means a1 = 0 or b1 = 0: an operand whose second limb is 0
   (its later limbs are then 0 too) needs the heads' condition only.

   Proved here, for every guard depth n and prec >= 7, in each of the three shapes of lane3 and
   lane4 (mul3_limbs, mul4_limbs): the guarded product is CANONICAL (the guard returns the
   network's result unchanged) and
     0 <= lsum (gmul n P Q) - lsum P * lsum Q <= 768 u^3 |lsum P * lsum Q|      (k = 3),
     0 <= lsum (gmul n P Q) - lsum P * lsum Q <= 10752 u^4 |lsum P * lsum Q|    (k = 4),
   at every size of the result; the two-lane width (mul3_limbs_width, mul4_limbs_width) and the
   case where both operands contain zero (mul3_limbs_zero, mul4_limbs_zero) in the same form.
   Outside the condition the bound can fail: P = Q = [0.875; -2^-1074; 0] in binary64 has
   a1 b1 = eta^2 > 0 and |a0 b1| + |a1 b0| = 1.75 eta < 16 eta, and an excess of about 1.3 u^2 |v|
   (experiments/upward-k/py/w3/, README section 17). The theorems with a threshold on |v| of
   UpwardKRealMulExcess3.v and UpwardKRealMulExcess4.v are kept as they are. *)
From Stdlib Require Import Reals ZArith Lia Lra List Bool.
From Flocq Require Import Core.
From Kairn Require Import Format.
From Kairn Require Import UpwardKReal UpwardKRealInvariant UpwardKRealGuard.
From Kairn Require Import UpwardKRealMulExcess UpwardKRealMulExcess3 UpwardKRealMulExcess4.
Import ListNotations.
Open Scope R_scope.

Section MulExcessLimbs.
Variable emin prec : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.

Notation format := (generic_format radix2 (FLT_exp emin prec)).
Notation canonical_k := (UpwardKReal.canonical_k emin prec).
Notation mul_k := (UpwardKReal.mul_k emin prec).
Notation gmul := (UpwardKReal.gmul emin prec).
Notation rho := (bpow radix2 (1 - prec)).
Notation u := (bpow radix2 (- prec)).
Notation eta := (bpow radix2 emin).
Notation lane3 := (UpwardKRealMulExcess3.lane3 emin prec).
Notation lane4 := (UpwardKRealMulExcess4.lane4 emin prec).
Notation vbounds := (UpwardKRealMulExcess3.vbounds prec).
Notation mul_np := UpwardKRealMulExcess3.mul_np.
Notation mul_pn := UpwardKRealMulExcess3.mul_pn.

(** * The condition on the limbs *)

Definition limbs3 (P Q : list R) : Prop :=
  eta <= rho ^ 4 * Rabs (nth 0 P 0 * nth 0 Q 0) /\
  (nth 1 P 0 * nth 1 Q 0 <= 0 \/
   16 * eta <= Rabs (nth 0 P 0 * nth 1 Q 0) + Rabs (nth 1 P 0 * nth 0 Q 0)).

Definition limbs4 (P Q : list R) : Prop :=
  eta <= rho ^ 5 * Rabs (nth 0 P 0 * nth 0 Q 0) /\
  (nth 1 P 0 * nth 1 Q 0 <= 0 \/
   64 * eta <= Rabs (nth 0 P 0 * nth 1 Q 0) + Rabs (nth 1 P 0 * nth 0 Q 0)).

(* The second limb of a canonical list is <= 0. *)
Lemma nth1_np : forall z, canonical_k z -> nth 1 z 0 <= 0.
Proof.
intros [|a0 [|a1 z]] C; cbn [nth]; try lra.
destruct (UpwardKRealPasses.canon_cons2 emin prec a0 a1 z C) as [F0 [_ [N01 _]]].
exact (UpwardKRealPasses.unorm_np emin prec a0 a1 F0 N01).
Qed.

Lemma nth1_opp : forall z, nth 1 (map Ropp z) 0 = - nth 1 z 0.
Proof. intros [|a0 [|a1 z]]; cbn [map nth]; ring. Qed.

(* In the mirror lanes the products of two second limbs are <= 0: the condition is the heads'
   product alone. *)
Lemma limbs3_mirror : forall P Y, canonical_k P -> canonical_k Y ->
  eta <= rho ^ 4 * Rabs (nth 0 P 0 * nth 0 (map Ropp Y) 0) -> limbs3 P (map Ropp Y).
Proof.
intros P Y CP CY T. split; [exact T|]. left. rewrite nth1_opp.
apply mul_pn; [apply nth1_np; exact CP|]. generalize (nth1_np Y CY). lra.
Qed.

Lemma limbs3_oppl : forall X Q, canonical_k X -> canonical_k Q ->
  eta <= rho ^ 4 * Rabs (nth 0 (map Ropp X) 0 * nth 0 Q 0) -> limbs3 (map Ropp X) Q.
Proof.
intros X Q CX CQ T. split; [exact T|]. left. rewrite nth1_opp.
apply mul_np; [generalize (nth1_np X CX); lra | apply nth1_np; exact CQ].
Qed.

Lemma limbs4_mirror : forall P Y, canonical_k P -> canonical_k Y ->
  eta <= rho ^ 5 * Rabs (nth 0 P 0 * nth 0 (map Ropp Y) 0) -> limbs4 P (map Ropp Y).
Proof.
intros P Y CP CY T. split; [exact T|]. left. rewrite nth1_opp.
apply mul_pn; [apply nth1_np; exact CP|]. generalize (nth1_np Y CY). lra.
Qed.

Lemma limbs4_oppl : forall X Q, canonical_k X -> canonical_k Q ->
  eta <= rho ^ 5 * Rabs (nth 0 (map Ropp X) 0 * nth 0 Q 0) -> limbs4 (map Ropp X) Q.
Proof.
intros X Q CX CQ T. split; [exact T|]. left. rewrite nth1_opp.
apply mul_np; [generalize (nth1_np X CX); lra | apply nth1_np; exact CQ].
Qed.

(** * From the heads' product to the value *)

Lemma to_value3 : forall M V E, (7 <= prec)%Z -> (1 - rho) ^ 2 * M <= Rabs V -> 0 <= M ->
  E <= 88 * rho ^ 3 * M -> E <= 768 * u ^ 3 * Rabs V.
Proof.
intros M V E P7 L M0 B.
assert (R0 : 0 < rho) by apply bpow_gt_0.
assert (Hr := UpwardKRealMulExcess.rho_le64 prec P7).
assert (KM : M <= 32 / 31 * Rabs V).
{ assert (K64 : rho * M <= / 64 * M) by (apply Rmult_le_compat_r; lra).
  assert (0 <= rho * (rho * M)) by (apply Rmult_le_pos; [lra | apply Rmult_le_pos; lra]).
  lra. }
rewrite (UpwardKRealMulExcess.rho_eq prec) in B.
assert (U0 : 0 <= u ^ 3) by (apply pow_le; apply Rlt_le, bpow_gt_0).
replace (88 * (2 * u) ^ 3 * M) with (704 * (u ^ 3 * M)) in B by ring.
replace (768 * u ^ 3 * Rabs V) with (768 * (u ^ 3 * Rabs V)) by ring.
assert (u ^ 3 * M <= u ^ 3 * (32 / 31 * Rabs V)) by (apply Rmult_le_compat_l; assumption).
assert (0 <= u ^ 3 * Rabs V) by (apply Rmult_le_pos; [exact U0 | apply Rabs_pos]).
lra.
Qed.

Lemma to_value4 : forall M V E, (7 <= prec)%Z -> (1 - rho) ^ 2 * M <= Rabs V -> 0 <= M ->
  E <= 640 * rho ^ 4 * M -> E <= 10752 * u ^ 4 * Rabs V.
Proof.
intros M V E P7 L M0 B.
assert (R0 : 0 < rho) by apply bpow_gt_0.
assert (Hr := UpwardKRealMulExcess.rho_le64 prec P7).
assert (KM : M <= 32 / 31 * Rabs V).
{ assert (K64 : rho * M <= / 64 * M) by (apply Rmult_le_compat_r; lra).
  assert (0 <= rho * (rho * M)) by (apply Rmult_le_pos; [lra | apply Rmult_le_pos; lra]).
  lra. }
rewrite (UpwardKRealMulExcess.rho_eq prec) in B.
assert (U0 : 0 <= u ^ 4) by (apply pow_le; apply Rlt_le, bpow_gt_0).
replace (640 * (2 * u) ^ 4 * M) with (10240 * (u ^ 4 * M)) in B by ring.
replace (10752 * u ^ 4 * Rabs V) with (10752 * (u ^ 4 * Rabs V)) by ring.
assert (u ^ 4 * M <= u ^ 4 * (32 / 31 * Rabs V)) by (apply Rmult_le_compat_l; assumption).
assert (0 <= u ^ 4 * Rabs V) by (apply Rmult_le_pos; [exact U0 | apply Rabs_pos]).
lra.
Qed.

(** * Three limbs *)

(* The core, with the heads' condition and relative to the value. *)
Lemma mul3_eta : forall n a0 a1 a2 b0 b1 b2,
  format a0 -> format a1 -> format a2 -> format b0 -> format b1 -> format b2 ->
  Rabs a1 <= rho * Rabs a0 -> Rabs a2 <= rho * Rabs a1 ->
  Rabs b1 <= rho * Rabs b0 -> Rabs b2 <= rho * Rabs b1 ->
  a0 * b1 <= 0 -> a1 * b0 <= 0 -> a0 * b2 <= 0 -> a2 * b0 <= 0 ->
  ((a1 * b1 <= 0 /\ a1 * b2 <= 0 /\ a2 * b1 <= 0 /\ a2 * b2 <= 0) \/
   16 * eta <= Rabs (a0 * b1) + Rabs (a1 * b0)) ->
  eta <= rho ^ 4 * Rabs (a0 * b0) -> (7 <= prec)%Z ->
  (1 - rho) ^ 2 * Rabs (a0 * b0) <= Rabs (lsum [a0; a1; a2] * lsum [b0; b1; b2]) ->
  canonical_k (gmul n [a0; a1; a2] [b0; b1; b2]) /\
  0 <= lsum (gmul n [a0; a1; a2] [b0; b1; b2]) - lsum [a0; a1; a2] * lsum [b0; b1; b2] <=
    768 * u ^ 3 * Rabs (lsum [a0; a1; a2] * lsum [b0; b1; b2]).
Proof.
intros n a0 a1 a2 b0 b1 b2 Fa0 Fa1 Fa2 Fb0 Fb1 Fb2 Ga1 Ga2 Gb1 Gb2 S01 S10 S02 S20 Reg Teta P7 Vlo.
destruct (UpwardKRealMulExcess3.mul3_core emin prec a0 a1 a2 b0 b1 b2 Fa0 Fa1 Fa2 Fb0 Fb1 Fb2
            Ga1 Ga2 Gb1 Gb2 S01 S10 S02 S20 Reg Teta P7) as [C [B1 B2]].
unfold UpwardKReal.gmul. rewrite (UpwardKRealGuard.safe_n_canonical emin prec n _ C).
split; [exact C|]. split; [exact B1|].
exact (to_value3 _ _ _ P7 Vlo (Rabs_pos _) B2).
Qed.

(* Every lane of three limbs under the condition on the limbs, at every size of the result. *)
Theorem mul3_limbs : forall n P Q, lane3 P Q -> limbs3 P Q -> (7 <= prec)%Z ->
  canonical_k (gmul n P Q) /\
  0 <= lsum (gmul n P Q) - lsum P * lsum Q <= 768 * u ^ 3 * Rabs (lsum P * lsum Q).
Proof.
intros n P Q [LP [LQ [[CP [CQ [VP VQ]]] | [[Y [HQ [CP [CY [VP VY]]]]] | [X [HP [CX [CQ [VX VQ]]]]]]]]]
  [Teta Reg] P7.
all: assert (R0 : 0 < rho) by apply bpow_gt_0.
all: assert (E0 : 0 < eta) by apply bpow_gt_0.
all: assert (Hr := UpwardKRealMulExcess.rho_le64 prec P7).
- (* the first lane *)
  destruct (UpwardKRealMulExcess3.len3 P LP) as [a0 [a1 [a2 HP]]].
  destruct (UpwardKRealMulExcess3.len3 Q LQ) as [b0 [b1 [b2 HQ]]]. subst P Q.
  cbn [nth] in Teta, Reg.
  destruct (UpwardKRealMulExcess3.canon3 emin prec a0 a1 a2 CP)
    as [Fa0 [Fa1 [Fa2 [Na1 [Na2 [Ga1 [Ga2 [Ua [La Ha]]]]]]]]].
  destruct (UpwardKRealMulExcess3.canon3 emin prec b0 b1 b2 CQ)
    as [Fb0 [Fb1 [Fb2 [Nb1 [Nb2 [Gb1 [Gb2 [Ub [Lb Hb]]]]]]]]].
  assert (A0 : 0 <= a0) by lra. assert (B0 : 0 <= b0) by lra.
  destruct (vbounds (lsum [a0; a1; a2]) (lsum [b0; b1; b2]) a0 b0 Hr La Ha Lb Hb) as [Vlo _].
  apply mul3_eta; try assumption.
  + now apply mul_np.
  + now apply mul_pn.
  + now apply mul_np.
  + now apply mul_pn.
  + destruct Reg as [N|X16]; [left|right; exact X16].
    assert (Z : a1 = 0 \/ b1 = 0).
    { apply Rmult_integral.
      assert (0 <= (- a1) * (- b1)) by (apply Rmult_le_pos; lra).
      replace (- a1 * - b1) with (a1 * b1) in * by ring. lra. }
    destruct Z as [Z1|W1].
    * assert (Z2 : a2 = 0).
      { rewrite Z1, Rabs_R0, Rmult_0_r in Ga2.
        generalize (Rle_abs a2) (Rle_abs (- a2)). rewrite Rabs_Ropp. lra. }
      rewrite Z1, Z2. repeat split; lra.
    * assert (W2 : b2 = 0).
      { rewrite W1, Rabs_R0, Rmult_0_r in Gb2.
        generalize (Rle_abs b2) (Rle_abs (- b2)). rewrite Rabs_Ropp. lra. }
      rewrite W1, W2. repeat split; lra.
- (* the mirror lane *)
  subst Q. rewrite length_map in LQ.
  destruct (UpwardKRealMulExcess3.len3 P LP) as [a0 [a1 [a2 HP]]].
  destruct (UpwardKRealMulExcess3.len3 Y LQ) as [y0 [y1 [y2 HY]]]. subst P Y.
  cbn [map nth] in Teta |- *.
  destruct (UpwardKRealMulExcess3.canon3 emin prec a0 a1 a2 CP)
    as [Fa0 [Fa1 [Fa2 [Na1 [Na2 [Ga1 [Ga2 [_ [La Ha]]]]]]]]].
  destruct (UpwardKRealMulExcess3.canon3_opp emin prec y0 y1 y2 CY)
    as [Fb0 [Fb1 [Fb2 [Pb1 [Pb2 [Gb1 [Gb2 [Lb Hb]]]]]]]].
  assert (A0 : a0 <= 0) by
    (apply (proj2 (proj1 (UpwardKRealInvariant.head_sign emin prec a0 [a1; a2] CP))); exact VP).
  assert (B0 : 0 <= - y0).
  { assert (y0 <= 0) by
      (apply (proj2 (proj1 (UpwardKRealInvariant.head_sign emin prec y0 [y1; y2] CY))); exact VY).
    lra. }
  destruct (vbounds _ _ a0 (- y0) Hr La Ha Lb Hb) as [Vlo _].
  apply mul3_eta; try assumption; try (now apply mul_pn).
  left. repeat split; now apply mul_pn.
- (* the other mirror lane *)
  subst P. rewrite length_map in LP.
  destruct (UpwardKRealMulExcess3.len3 X LP) as [x0 [x1 [x2 HX]]].
  destruct (UpwardKRealMulExcess3.len3 Q LQ) as [b0 [b1 [b2 HQ]]]. subst X Q.
  cbn [map nth] in Teta |- *.
  destruct (UpwardKRealMulExcess3.canon3_opp emin prec x0 x1 x2 CX)
    as [Fa0 [Fa1 [Fa2 [Pa1 [Pa2 [Ga1 [Ga2 [La Ha]]]]]]]].
  destruct (UpwardKRealMulExcess3.canon3 emin prec b0 b1 b2 CQ)
    as [Fb0 [Fb1 [Fb2 [Nb1 [Nb2 [Gb1 [Gb2 [_ [Lb Hb]]]]]]]]].
  assert (B0 : b0 <= 0) by
    (apply (proj2 (proj1 (UpwardKRealInvariant.head_sign emin prec b0 [b1; b2] CQ))); exact VQ).
  assert (A0 : 0 <= - x0).
  { assert (x0 <= 0) by
      (apply (proj2 (proj1 (UpwardKRealInvariant.head_sign emin prec x0 [x1; x2] CX))); exact VX).
    lra. }
  destruct (vbounds _ _ (- x0) b0 Hr La Ha Lb Hb) as [Vlo _].
  apply mul3_eta; try assumption; try (now apply mul_np).
  left. repeat split; now apply mul_np.
Qed.

(* The interval's width, both bounds computed by a lane under the condition on the limbs. *)
Corollary mul3_limbs_width : forall n Ph Qh Pl Ql,
  lane3 Ph Qh -> limbs3 Ph Qh -> lane3 Pl Ql -> limbs3 Pl Ql -> (7 <= prec)%Z ->
  0 <= (lsum (gmul n Ph Qh) + lsum (gmul n Pl Ql)) - (lsum Ph * lsum Qh + lsum Pl * lsum Ql) <=
    768 * u ^ 3 * (Rabs (lsum Ph * lsum Qh) + Rabs (lsum Pl * lsum Ql)).
Proof.
intros n Ph Qh Pl Ql Lh Ch Ll Cl P7.
destruct (mul3_limbs n Ph Qh Lh Ch P7) as [_ [A1 A2]].
destruct (mul3_limbs n Pl Ql Ll Cl P7) as [_ [B1 B2]].
split; lra.
Qed.

(* Both operands contain zero: the greater of two guarded candidates, each a lane under the
   condition on the limbs. *)
Corollary mul3_limbs_zero : forall n P Q P' Q',
  lane3 P Q -> limbs3 P Q -> lane3 P' Q' -> limbs3 P' Q' -> (7 <= prec)%Z ->
  canonical_k (UpwardKReal.lexmax_sel (gmul n P Q) (gmul n P' Q')) /\
  0 <= lsum (UpwardKReal.lexmax_sel (gmul n P Q) (gmul n P' Q')) -
       Rmax (lsum P * lsum Q) (lsum P' * lsum Q') <=
    768 * u ^ 3 * Rmax (Rabs (lsum P * lsum Q)) (Rabs (lsum P' * lsum Q')).
Proof.
intros n P Q P' Q' L C L' C' P7.
destruct (mul3_limbs n P Q L C P7) as [C1 [A1 A2]].
destruct (mul3_limbs n P' Q' L' C' P7) as [C2 [B1 B2]].
destruct L as [LP [LQ _]]. destruct L' as [LP' [LQ' _]].
destruct (UpwardKRealGuard.gmul_correct emin prec n P Q ltac:(lia)) as [_ [_ N1]].
destruct (UpwardKRealGuard.gmul_correct emin prec n P' Q' ltac:(lia)) as [_ [_ N2]].
destruct (UpwardKRealInvariant.lexmax_sel_value emin prec _ _ C1 C2 ltac:(lia)) as [Cz [V _]].
split; [exact Cz|]. rewrite V.
assert (U0 : 0 <= u ^ 3) by (apply pow_le; apply Rlt_le, bpow_gt_0).
assert (M1 : u ^ 3 * Rabs (lsum P * lsum Q) <=
             u ^ 3 * Rmax (Rabs (lsum P * lsum Q)) (Rabs (lsum P' * lsum Q')))
  by (apply Rmult_le_compat_l; [exact U0 | apply Rmax_l]).
assert (M2 : u ^ 3 * Rabs (lsum P' * lsum Q') <=
             u ^ 3 * Rmax (Rabs (lsum P * lsum Q)) (Rabs (lsum P' * lsum Q')))
  by (apply Rmult_le_compat_l; [exact U0 | apply Rmax_r]).
assert (X1 := Rmax_l (lsum P * lsum Q) (lsum P' * lsum Q')).
assert (X2 := Rmax_r (lsum P * lsum Q) (lsum P' * lsum Q')).
assert (Y1 := Rmax_l (lsum (gmul n P Q)) (lsum (gmul n P' Q'))).
assert (Y2 := Rmax_r (lsum (gmul n P Q)) (lsum (gmul n P' Q'))).
split.
- destruct (Rmax_Rle (lsum (gmul n P Q)) (lsum (gmul n P' Q'))
                     (Rmax (lsum P * lsum Q) (lsum P' * lsum Q'))) as [_ K].
  unfold Rmax at 2. destruct (Rle_dec (lsum P * lsum Q) (lsum P' * lsum Q')); lra.
- unfold Rmax at 1. destruct (Rle_dec (lsum (gmul n P Q)) (lsum (gmul n P' Q'))); lra.
Qed.

(** * Four limbs *)

Lemma mul4_eta : forall n a0 a1 a2 a3 b0 b1 b2 b3,
  format a0 -> format a1 -> format a2 -> format a3 ->
  format b0 -> format b1 -> format b2 -> format b3 ->
  Rabs a1 <= rho * Rabs a0 -> Rabs a2 <= rho * Rabs a1 -> Rabs a3 <= rho * Rabs a2 ->
  Rabs b1 <= rho * Rabs b0 -> Rabs b2 <= rho * Rabs b1 -> Rabs b3 <= rho * Rabs b2 ->
  a0 * b1 <= 0 -> a1 * b0 <= 0 -> a0 * b2 <= 0 -> a2 * b0 <= 0 -> a0 * b3 <= 0 -> a3 * b0 <= 0 ->
  ((a1 * b1 <= 0 /\ a1 * b2 <= 0 /\ a2 * b1 <= 0 /\ a1 * b3 <= 0 /\ a3 * b1 <= 0 /\
    a2 * b2 <= 0 /\ a2 * b3 <= 0 /\ a3 * b2 <= 0 /\ a3 * b3 <= 0) \/
   64 * eta <= Rabs (a0 * b1) + Rabs (a1 * b0)) ->
  eta <= rho ^ 5 * Rabs (a0 * b0) -> (7 <= prec)%Z ->
  (1 - rho) ^ 2 * Rabs (a0 * b0) <= Rabs (lsum [a0; a1; a2; a3] * lsum [b0; b1; b2; b3]) ->
  canonical_k (gmul n [a0; a1; a2; a3] [b0; b1; b2; b3]) /\
  0 <= lsum (gmul n [a0; a1; a2; a3] [b0; b1; b2; b3]) -
       lsum [a0; a1; a2; a3] * lsum [b0; b1; b2; b3] <=
    10752 * u ^ 4 * Rabs (lsum [a0; a1; a2; a3] * lsum [b0; b1; b2; b3]).
Proof.
intros n a0 a1 a2 a3 b0 b1 b2 b3 Fa0 Fa1 Fa2 Fa3 Fb0 Fb1 Fb2 Fb3 Ga1 Ga2 Ga3 Gb1 Gb2 Gb3
  S01 S10 S02 S20 S03 S30 Reg Teta P7 Vlo.
destruct (UpwardKRealMulExcess4.mul4_core emin prec a0 a1 a2 a3 b0 b1 b2 b3 Fa0 Fa1 Fa2 Fa3
            Fb0 Fb1 Fb2 Fb3 Ga1 Ga2 Ga3 Gb1 Gb2 Gb3 S01 S10 S02 S20 S03 S30 Reg Teta P7)
  as [C [B1 B2]].
unfold UpwardKReal.gmul. rewrite (UpwardKRealGuard.safe_n_canonical emin prec n _ C).
split; [exact C|]. split; [exact B1|].
exact (to_value4 _ _ _ P7 Vlo (Rabs_pos _) B2).
Qed.

(* Every lane of four limbs under the condition on the limbs, at every size of the result. *)
Theorem mul4_limbs : forall n P Q, lane4 P Q -> limbs4 P Q -> (7 <= prec)%Z ->
  canonical_k (gmul n P Q) /\
  0 <= lsum (gmul n P Q) - lsum P * lsum Q <= 10752 * u ^ 4 * Rabs (lsum P * lsum Q).
Proof.
intros n P Q [LP [LQ [[CP [CQ [VP VQ]]] | [[Y [HQ [CP [CY [VP VY]]]]] | [X [HP [CX [CQ [VX VQ]]]]]]]]]
  [Teta Reg] P7.
all: assert (R0 : 0 < rho) by apply bpow_gt_0.
all: assert (E0 : 0 < eta) by apply bpow_gt_0.
all: assert (Hr := UpwardKRealMulExcess.rho_le64 prec P7).
- (* the first lane *)
  destruct (UpwardKRealMulExcess4.len4 P LP) as [a0 [a1 [a2 [a3 HP]]]].
  destruct (UpwardKRealMulExcess4.len4 Q LQ) as [b0 [b1 [b2 [b3 HQ]]]]. subst P Q.
  cbn [nth] in Teta, Reg.
  destruct (UpwardKRealMulExcess4.canon4 emin prec a0 a1 a2 a3 CP)
    as [Fa0 [Fa1 [Fa2 [Fa3 [Na1 [Na2 [Na3 [Ga1 [Ga2 [Ga3 [Ua [La Ha]]]]]]]]]]]].
  destruct (UpwardKRealMulExcess4.canon4 emin prec b0 b1 b2 b3 CQ)
    as [Fb0 [Fb1 [Fb2 [Fb3 [Nb1 [Nb2 [Nb3 [Gb1 [Gb2 [Gb3 [Ub [Lb Hb]]]]]]]]]]]].
  assert (A0 : 0 <= a0) by lra. assert (B0 : 0 <= b0) by lra.
  destruct (vbounds (lsum [a0; a1; a2; a3]) (lsum [b0; b1; b2; b3]) a0 b0 Hr La Ha Lb Hb)
    as [Vlo _].
  apply mul4_eta; try assumption.
  + now apply mul_np.
  + now apply mul_pn.
  + now apply mul_np.
  + now apply mul_pn.
  + now apply mul_np.
  + now apply mul_pn.
  + destruct Reg as [N|X64]; [left|right; exact X64].
    assert (Z : a1 = 0 \/ b1 = 0).
    { apply Rmult_integral.
      assert (0 <= (- a1) * (- b1)) by (apply Rmult_le_pos; lra).
      replace (- a1 * - b1) with (a1 * b1) in * by ring. lra. }
    destruct Z as [Z1|W1].
    * destruct (UpwardKRealMulExcess4.tail_zero prec a1 a2 a3 Ga2 Ga3 Z1) as [Z2 Z3].
      rewrite Z1, Z2, Z3. repeat split; lra.
    * destruct (UpwardKRealMulExcess4.tail_zero prec b1 b2 b3 Gb2 Gb3 W1) as [W2 W3].
      rewrite W1, W2, W3. repeat split; lra.
- (* the mirror lane *)
  subst Q. rewrite length_map in LQ.
  destruct (UpwardKRealMulExcess4.len4 P LP) as [a0 [a1 [a2 [a3 HP]]]].
  destruct (UpwardKRealMulExcess4.len4 Y LQ) as [y0 [y1 [y2 [y3 HY]]]]. subst P Y.
  cbn [map nth] in Teta |- *.
  destruct (UpwardKRealMulExcess4.canon4 emin prec a0 a1 a2 a3 CP)
    as [Fa0 [Fa1 [Fa2 [Fa3 [Na1 [Na2 [Na3 [Ga1 [Ga2 [Ga3 [_ [La Ha]]]]]]]]]]]].
  destruct (UpwardKRealMulExcess4.canon4_opp emin prec y0 y1 y2 y3 CY)
    as [Fb0 [Fb1 [Fb2 [Fb3 [Pb1 [Pb2 [Pb3 [Gb1 [Gb2 [Gb3 [Lb Hb]]]]]]]]]]].
  assert (A0 : a0 <= 0) by
    (apply (proj2 (proj1 (UpwardKRealInvariant.head_sign emin prec a0 [a1; a2; a3] CP)));
     exact VP).
  assert (B0 : 0 <= - y0).
  { assert (y0 <= 0) by
      (apply (proj2 (proj1 (UpwardKRealInvariant.head_sign emin prec y0 [y1; y2; y3] CY)));
       exact VY).
    lra. }
  destruct (vbounds _ _ a0 (- y0) Hr La Ha Lb Hb) as [Vlo _].
  apply mul4_eta; try assumption; try (now apply mul_pn).
  left. repeat split; now apply mul_pn.
- (* the other mirror lane *)
  subst P. rewrite length_map in LP.
  destruct (UpwardKRealMulExcess4.len4 X LP) as [x0 [x1 [x2 [x3 HX]]]].
  destruct (UpwardKRealMulExcess4.len4 Q LQ) as [b0 [b1 [b2 [b3 HQ]]]]. subst X Q.
  cbn [map nth] in Teta |- *.
  destruct (UpwardKRealMulExcess4.canon4_opp emin prec x0 x1 x2 x3 CX)
    as [Fa0 [Fa1 [Fa2 [Fa3 [Pa1 [Pa2 [Pa3 [Ga1 [Ga2 [Ga3 [La Ha]]]]]]]]]]].
  destruct (UpwardKRealMulExcess4.canon4 emin prec b0 b1 b2 b3 CQ)
    as [Fb0 [Fb1 [Fb2 [Fb3 [Nb1 [Nb2 [Nb3 [Gb1 [Gb2 [Gb3 [_ [Lb Hb]]]]]]]]]]]].
  assert (B0 : b0 <= 0) by
    (apply (proj2 (proj1 (UpwardKRealInvariant.head_sign emin prec b0 [b1; b2; b3] CQ)));
     exact VQ).
  assert (A0 : 0 <= - x0).
  { assert (x0 <= 0) by
      (apply (proj2 (proj1 (UpwardKRealInvariant.head_sign emin prec x0 [x1; x2; x3] CX)));
       exact VX).
    lra. }
  destruct (vbounds _ _ (- x0) b0 Hr La Ha Lb Hb) as [Vlo _].
  apply mul4_eta; try assumption; try (now apply mul_np).
  left. repeat split; now apply mul_np.
Qed.

Corollary mul4_limbs_width : forall n Ph Qh Pl Ql,
  lane4 Ph Qh -> limbs4 Ph Qh -> lane4 Pl Ql -> limbs4 Pl Ql -> (7 <= prec)%Z ->
  0 <= (lsum (gmul n Ph Qh) + lsum (gmul n Pl Ql)) - (lsum Ph * lsum Qh + lsum Pl * lsum Ql) <=
    10752 * u ^ 4 * (Rabs (lsum Ph * lsum Qh) + Rabs (lsum Pl * lsum Ql)).
Proof.
intros n Ph Qh Pl Ql Lh Ch Ll Cl P7.
destruct (mul4_limbs n Ph Qh Lh Ch P7) as [_ [A1 A2]].
destruct (mul4_limbs n Pl Ql Ll Cl P7) as [_ [B1 B2]].
split; lra.
Qed.

Corollary mul4_limbs_zero : forall n P Q P' Q',
  lane4 P Q -> limbs4 P Q -> lane4 P' Q' -> limbs4 P' Q' -> (7 <= prec)%Z ->
  canonical_k (UpwardKReal.lexmax_sel (gmul n P Q) (gmul n P' Q')) /\
  0 <= lsum (UpwardKReal.lexmax_sel (gmul n P Q) (gmul n P' Q')) -
       Rmax (lsum P * lsum Q) (lsum P' * lsum Q') <=
    10752 * u ^ 4 * Rmax (Rabs (lsum P * lsum Q)) (Rabs (lsum P' * lsum Q')).
Proof.
intros n P Q P' Q' L C L' C' P7.
destruct (mul4_limbs n P Q L C P7) as [C1 [A1 A2]].
destruct (mul4_limbs n P' Q' L' C' P7) as [C2 [B1 B2]].
destruct L as [LP [LQ _]]. destruct L' as [LP' [LQ' _]].
destruct (UpwardKRealGuard.gmul_correct emin prec n P Q ltac:(lia)) as [_ [_ N1]].
destruct (UpwardKRealGuard.gmul_correct emin prec n P' Q' ltac:(lia)) as [_ [_ N2]].
destruct (UpwardKRealInvariant.lexmax_sel_value emin prec _ _ C1 C2 ltac:(lia)) as [Cz [V _]].
split; [exact Cz|]. rewrite V.
assert (U0 : 0 <= u ^ 4) by (apply pow_le; apply Rlt_le, bpow_gt_0).
assert (M1 : u ^ 4 * Rabs (lsum P * lsum Q) <=
             u ^ 4 * Rmax (Rabs (lsum P * lsum Q)) (Rabs (lsum P' * lsum Q')))
  by (apply Rmult_le_compat_l; [exact U0 | apply Rmax_l]).
assert (M2 : u ^ 4 * Rabs (lsum P' * lsum Q') <=
             u ^ 4 * Rmax (Rabs (lsum P * lsum Q)) (Rabs (lsum P' * lsum Q')))
  by (apply Rmult_le_compat_l; [exact U0 | apply Rmax_r]).
assert (X1 := Rmax_l (lsum P * lsum Q) (lsum P' * lsum Q')).
assert (X2 := Rmax_r (lsum P * lsum Q) (lsum P' * lsum Q')).
assert (Y1 := Rmax_l (lsum (gmul n P Q)) (lsum (gmul n P' Q'))).
assert (Y2 := Rmax_r (lsum (gmul n P Q)) (lsum (gmul n P' Q'))).
split.
- destruct (Rmax_Rle (lsum (gmul n P Q)) (lsum (gmul n P' Q'))
                     (Rmax (lsum P * lsum Q) (lsum P' * lsum Q'))) as [_ K].
  unfold Rmax at 2. destruct (Rle_dec (lsum P * lsum Q) (lsum P' * lsum Q')); lra.
- unfold Rmax at 1. destruct (Rle_dec (lsum (gmul n P Q)) (lsum (gmul n P' Q'))); lra.
Qed.

End MulExcessLimbs.
