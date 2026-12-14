(* Probe S0 (experiments only): the approximation bound of exp's Taylor polynomial of degree 20 on
   the reduced range |r| <= rho = 45/8192 (rho >= ln(2)/128, the range of x - k ln(2)/64), proved by
   CoqInterval 4.11.5 (G. Melquiond et al.; Martin-Dorel, Melquiond, J. Autom. Reasoning 57(3),
   2016) with its default tactic (floats on Bignums, which rest on Rocq's primitive 63-bit integers). *)
From Stdlib Require Import Reals.
From Interval Require Import Tactic.
Open Scope R_scope.

Definition P20 (r : R) : R := (1 + r * (1 + r * ((1/2) + r * ((1/6) + r * ((1/24) + r * ((1/120) + r * ((1/720) + r * ((1/5040) + r * ((1/40320) + r * ((1/362880) + r * ((1/3628800) + r * ((1/39916800) + r * ((1/479001600) + r * ((1/6227020800) + r * ((1/87178291200) + r * ((1/1307674368000) + r * ((1/20922789888000) + r * ((1/355687428096000) + r * ((1/6402373705728000) + r * ((1/121645100408832000) + r * (1/2432902008176640000))))))))))))))))))))).

Theorem exp_taylor20_bound :
  forall r, -(45/8192) <= r <= 45/8192 -> Rabs (exp r - P20 r) <= 1 / 2 ^ 218.
Proof.
  intros r Hr. unfold P20.
  Time interval with (i_taylor r, i_degree 24, i_prec 280).
Qed.

Print Assumptions exp_taylor20_bound.
