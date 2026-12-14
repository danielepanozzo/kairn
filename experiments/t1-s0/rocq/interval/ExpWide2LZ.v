(* Probe S0 (experiments only): the certificate without the table of 2^(j/64): |r| <= 7/20 (>= ln(2)/2),
   Taylor degree 23, bound 2^-112; CoqInterval on Specific_stdz floats (Kairn's four axioms only). *)
From Stdlib Require Import Reals List.
From Interval Require Import Tactic Specific_stdz Specific_ops.
Open Scope R_scope.
Module SFZ2 := SpecificFloat StdZRadix2.
Module ITZ := IntervalTactic SFZ2.

Definition P23 (r : R) : R := (1 + r * (1 + r * ((1/2) + r * ((1/6) + r * ((1/24) + r * ((1/120) + r * ((1/720) + r * ((1/5040) + r * ((1/40320) + r * ((1/362880) + r * ((1/3628800) + r * ((1/39916800) + r * ((1/479001600) + r * ((1/6227020800) + r * ((1/87178291200) + r * ((1/1307674368000) + r * ((1/20922789888000) + r * ((1/355687428096000) + r * ((1/6402373705728000) + r * ((1/121645100408832000) + r * ((1/2432902008176640000) + r * ((1/51090942171709440000) + r * ((1/1124000727777607680000) + r * (1/25852016738884976640000)))))))))))))))))))))))).

Theorem exp_taylor23_bound :
  forall r, -(7/20) <= r <= 7/20 -> Rabs (exp r - P23 r) <= 1 / 2 ^ 112.
Proof.
  intros r Hr. unfold P23.
  Time ITZ.Private.do_interval constr:((i_taylor r :: i_degree 27 :: i_prec 180 :: nil)%list).
Qed.

Print Assumptions exp_taylor23_bound.
