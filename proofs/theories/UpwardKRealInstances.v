(* Round-up expansions of k limbs, for every k, in the real model: the instances at two and four
   limbs (docs/developer/design/upward-k.md, "Proofs"). Model and definitions: UpwardKReal.v.

   At k = 2 the generic networks are the proved two-limb real model:
   - add_k_2_is_add_r: the sum with m = 0 IS Upward2RealSum.add_r (by computation: the
     definitions transcribe the same operations in the same order); with the default m = k - 1
     the generic sum gathers level 1 by two_sum_nonpos, a different network (no claim on its
     width is made here: these files prove containment, format and the invariant only);
   - mul_k_2_is_pair_mul: the repaired product IS Upward2RealDefs.pair_mul, up to the order of
     the operands of one sum: the generic last level is RU(chain + error), the two-limb listing's
     RU(error + chain), equal reals (Rplus_comm), the rest by computation;
   - lexmax_sel_2_is_lexmax: the listings' form of lexmax IS the two-limb Upward2RealDefs.lexmax,
     by computation;
   - gadd_2, gmul_2: at two limbs the test checks no pair, so the guarded forms are the networks;
   - add_r_from_generic, pair_mul_from_generic: the generic theorems give back, at k = 2, the
     facts of the two-limb sum and product for ALL real operands (an upper bound, both limbs
     in F, the pair upper-normalized; Upward2RealSum and Upward2RealPairMul prove them directly).
   At k = 4, guarded_add_4 and guarded_mul_4 are instances of gadd_correct and gmul_correct (the
   product with the k - 2 = 2 passes of the fallback), nothing proved per k. *)
From Stdlib Require Import Reals ZArith Lia Lra List Bool.
From Flocq Require Import Core.
From Kairn Require Import Format.
From Kairn Require Upward2RealSum Upward2RealDefs.
From Kairn Require Import UpwardKReal UpwardKRealSum UpwardKRealInvariant UpwardKRealMul.
From Kairn Require Import UpwardKRealGuard.
Import ListNotations.
Open Scope R_scope.

Section Instances.
Variable emin prec : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.

Notation format := (generic_format radix2 (FLT_exp emin prec)).
Notation RU := (round radix2 (FLT_exp emin prec) Zceil).
Notation unorm := (Upward2RealSum.upper_normalized emin prec).
Notation add_r := (Upward2RealSum.add_r emin prec).
Notation pair_mul := (Upward2RealDefs.pair_mul emin prec).
Notation add_k := (UpwardKReal.add_k emin prec).
Notation mul_k := (UpwardKReal.mul_k emin prec).
Notation gadd := (UpwardKReal.gadd emin prec).
Notation gmul := (UpwardKReal.gmul emin prec).
Notation canonical_k := (UpwardKReal.canonical_k emin prec).

(** * Two limbs *)

Theorem add_k_2_is_add_r : forall xh xl yh yl,
  add_k 0 [xh; xl] [yh; yl] = [fst (add_r xh xl yh yl); snd (add_r xh xl yh yl)].
Proof. intros. reflexivity. Qed.

Theorem mul_k_2_is_pair_mul : forall ph pl qh ql,
  mul_k [ph; pl] [qh; ql] =
  [fst (snd (pair_mul ph pl qh ql)); snd (snd (pair_mul ph pl qh ql))].
Proof.
intros ph pl qh ql.
set (p := RU (ph * qh)).
set (e := RU (ph * qh - p)).
set (c := RU (ph * ql + RU (pl * qh + RU (pl * ql)))).
transitivity [fst (Upward2RealSum.fast_two_sum emin prec p (RU (c + e)));
              snd (Upward2RealSum.fast_two_sum emin prec p (RU (c + e)))].
- reflexivity.
- rewrite (Rplus_comm c e). reflexivity.
Qed.

Theorem lexmax_sel_2_is_lexmax : forall ah al bh bl,
  lexmax_sel [ah; al] [bh; bl] =
  [fst (Upward2RealDefs.lexmax ah al bh bl); snd (Upward2RealDefs.lexmax ah al bh bl)].
Proof. intros. reflexivity. Qed.

Theorem gadd_2 : forall m x y, length x = 2%nat -> length y = 2%nat -> gadd m x y = add_k m x y.
Proof.
intros m x y Hx Hy. unfold UpwardKReal.gadd, UpwardKReal.safe.
assert (L : length (add_k m x y) = 2%nat)
  by (rewrite (add_k_length emin prec); [exact Hx | lia]).
destruct (add_k m x y) as [|a [|b [|c z]]]; simpl in L; try lia. reflexivity.
Qed.

Theorem gmul_2 : forall n P Q, length P = 2%nat -> gmul n P Q = mul_k P Q.
Proof.
intros n P Q H. unfold UpwardKReal.gmul.
assert (L : length (mul_k P Q) = 2%nat) by now rewrite (mul_k_length emin prec).
destruct (mul_k P Q) as [|a [|b [|c z]]]; simpl in L; try lia.
destruct n; reflexivity.
Qed.

Corollary add_r_from_generic : forall xh xl yh yl,
  (xh + xl) + (yh + yl) <= fst (add_r xh xl yh yl) + snd (add_r xh xl yh yl) /\
  format (fst (add_r xh xl yh yl)) /\ format (snd (add_r xh xl yh yl)) /\
  unorm (fst (add_r xh xl yh yl)) (snd (add_r xh xl yh yl)).
Proof.
intros xh xl yh yl.
generalize (add_k_upper emin prec 0 [xh; xl] [yh; yl] eq_refl)
  (add_k_format emin prec 0 [xh; xl] [yh; yl] eq_refl)
  (add_k_last emin prec 0 [xh; xl] [yh; yl] eq_refl (le_n 2)).
rewrite add_k_2_is_add_r. cbn [lsum last2_ok]. intros U F N.
inversion F as [|? ? Fh F']; subst. inversion F' as [|? ? Fl _]; subst.
repeat split; try assumption. lra.
Qed.

Corollary pair_mul_from_generic : forall ph pl qh ql,
  (ph + pl) * (qh + ql) <= fst (snd (pair_mul ph pl qh ql)) + snd (snd (pair_mul ph pl qh ql)) /\
  format (fst (snd (pair_mul ph pl qh ql))) /\ format (snd (snd (pair_mul ph pl qh ql))) /\
  unorm (fst (snd (pair_mul ph pl qh ql))) (snd (snd (pair_mul ph pl qh ql))).
Proof.
intros ph pl qh ql.
generalize (mul_k_upper emin prec [ph; pl] [qh; ql] eq_refl)
  (mul_k_format emin prec [ph; pl] [qh; ql])
  (mul_k_last emin prec [ph; pl] [qh; ql] (le_n 2)).
rewrite mul_k_2_is_pair_mul. cbn [lsum last2_ok]. intros U F N.
inversion F as [|? ? Fh F']; subst. inversion F' as [|? ? Fl _]; subst.
repeat split; try assumption. lra.
Qed.

(** * Four limbs *)

Corollary guarded_add_4 : forall m x0 x1 x2 x3 y0 y1 y2 y3,
  canonical_k (gadd m [x0; x1; x2; x3] [y0; y1; y2; y3]) /\
  lsum [x0; x1; x2; x3] + lsum [y0; y1; y2; y3] <= lsum (gadd m [x0; x1; x2; x3] [y0; y1; y2; y3]) /\
  length (gadd m [x0; x1; x2; x3] [y0; y1; y2; y3]) = 4%nat.
Proof. intros. now apply (gadd_correct emin prec). Qed.

Corollary guarded_mul_4 : forall p0 p1 p2 p3 q0 q1 q2 q3,
  canonical_k (gmul 2 [p0; p1; p2; p3] [q0; q1; q2; q3]) /\
  lsum [p0; p1; p2; p3] * lsum [q0; q1; q2; q3] <= lsum (gmul 2 [p0; p1; p2; p3] [q0; q1; q2; q3]) /\
  length (gmul 2 [p0; p1; p2; p3] [q0; q1; q2; q3]) = 4%nat.
Proof. intros. now apply (gmul_correct emin prec). Qed.

End Instances.
