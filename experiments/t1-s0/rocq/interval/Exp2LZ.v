(* Probe S0 (experiments only): the same bound as Exp2L.v, with CoqInterval's tactic instantiated on
   the radix-2 floats of Interval.Float.Specific_stdz (Stdlib's Z, no primitive integers), so that the
   proof rests only on Kairn's four allowed axioms. *)
From Stdlib Require Import Reals List.
From Interval Require Import Tactic Specific_stdz Specific_ops.
Open Scope R_scope.
Module SFZ2 := SpecificFloat StdZRadix2.
Module ITZ := IntervalTactic SFZ2.

Definition P11 (r : R) : R := (1 + r * (1 + r * ((1/2) + r * ((1/6) + r * ((1/24) + r * ((1/120) + r * ((1/720) + r * ((1/5040) + r * ((1/40320) + r * ((1/362880) + r * ((1/3628800) + r * (1/39916800)))))))))))).

Theorem exp_taylor11_bound :
  forall r, -(45/8192) <= r <= 45/8192 -> Rabs (exp r - P11 r) <= 1 / 2 ^ 112.
Proof.
  intros r Hr. unfold P11.
  Time ITZ.Private.do_interval constr:((i_taylor r :: i_degree 14 :: i_prec 160 :: nil)%list).
Qed.

Print Assumptions exp_taylor11_bound.
