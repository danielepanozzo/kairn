(* The negative control of the audit of the round-up interval of k limbs (proofs/gen/UpwardKAudit.v).
   The products' statements assume 4 (k - 1)^2 <= 2^prec; the generated audit applies each
   product's theorem at binary32 (prec 24, emax 128) at k = 2049, the largest k
   gen/claims_upward_k.json records for binary32, the condition discharged by computation. Here the
   same term, word for word but the number of limbs, at k = 2049 and at k = 2050: the first is
   accepted, the second refused (Fail: this file compiles only if the definition fails), so that
   the boundary the claims record is the one the theorem has, and the refusal is that of the
   condition and of nothing else. The generator's tests check that the first definition is the one
   the generated audit prints. *)
From Stdlib Require Import ZArith Arith.
From Kairn.Gen Require Import UpwardKStatements.
From Kairn Require IeeeUpwardKMul.

Definition upward_mul_k_binary32_2049 := fun nan_plus nan_minus nan_mult nan_fma nan_opp nan_abs
  nan_const min_nl max_nl min_nl_ok_ max_nl_ok_ le0 le0_ok_ XU XN YU YN =>
  IeeeUpwardKMul.upward_mul_k_correct 24%Z 128%Z eq_refl eq_refl nan_plus nan_minus nan_mult nan_fma
    nan_opp nan_abs nan_const min_nl max_nl min_nl_ok_ max_nl_ok_ le0 le0_ok_ 2049%nat XU XN YU YN
    (proj1 (Nat.leb_le 3 2049) eq_refl)
    (proj1 (Z.leb_le (4 * (Z.of_nat 2049 - 1) ^ 2) (2 ^ 24)) eq_refl).

Fail Definition upward_mul_k_binary32_2050 := fun nan_plus nan_minus nan_mult nan_fma nan_opp nan_abs
  nan_const min_nl max_nl min_nl_ok_ max_nl_ok_ le0 le0_ok_ XU XN YU YN =>
  IeeeUpwardKMul.upward_mul_k_correct 24%Z 128%Z eq_refl eq_refl nan_plus nan_minus nan_mult nan_fma
    nan_opp nan_abs nan_const min_nl max_nl min_nl_ok_ max_nl_ok_ le0 le0_ok_ 2050%nat XU XN YU YN
    (proj1 (Nat.leb_le 3 2050) eq_refl)
    (proj1 (Z.leb_le (4 * (Z.of_nat 2050 - 1) ^ 2) (2 ^ 24)) eq_refl).
