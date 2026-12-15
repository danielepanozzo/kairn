(* Part of the proof of the four-limb sum add_4_4 (Add44.v), from step E3 of experiments/expansion4
   (README.md, where the method is described).

   The abstract attributes of a real number used by the abstraction of accumulation networks (AbsClauses.v).
   A nonzero real x that is a multiple of some power of two is described by integers:
     Z   1 if x = 0, else 0
     S   1 if x > 0, else 0
     M   mag x: 2^(M-1) <= |x| < 2^M
     V   its 2-adic valuation: x is a multiple of 2^V, not of 2^(V+1)
     H   the least H with |x| <= 2^H (M - 1 for a power of two, else M)
     N   the distance to the next power of two, q = 2^M - |x|, lies in [2^N, 2^(N+1))
     L   the excess over the power of two below, r = |x| - 2^(M-1), lies in [2^(L-1), 2^L);
         r = 0 for a power of two, and then L = V - 1 by convention.
   The idea of describing a number by its sign, exponent and the runs of leading and trailing bits is
   that of the SELTZO abstraction of Zhang and Aiken (FPANVerifier, MIT licence; "Automatic Verification
   of Floating-Point Accumulation Networks", CAV 2025); the attributes and rules here are this project's
   own, proved below for every precision and every emin. *)
From Stdlib Require Import Reals ZArith Lia Lra.
From Flocq Require Import Core.
Open Scope R_scope.

Notation bp := (bpow radix2).

Definition mult (k : Z) (x : R) : Prop := exists n : Z, x = IZR n * bp k.
Definition isval (x : R) (v : Z) : Prop := mult v x /\ ~ mult (v + 1) x.

Record att := mkAtt { aZ : Z; aS : Z; aM : Z; aV : Z; aH : Z; aN : Z; aL : Z }.

Definition att_ok (x : R) (t : att) : Prop :=
  ((x = 0 /\ aZ t = 1%Z) \/ (x <> 0 /\ aZ t = 0%Z)) /\
  ((0 < x /\ aS t = 1%Z) \/ (x <= 0 /\ aS t = 0%Z)) /\
  (x <> 0 ->
     aM t = mag radix2 x /\ isval x (aV t) /\
     bp (aN t) <= bp (aM t) - Rabs x < bp (aN t + 1) /\
     ((aV t = aM t - 1 /\ aH t = aM t - 1 /\ aL t = aV t - 1)%Z \/
      ((aV t < aM t - 1 /\ aH t = aM t)%Z /\
       bp (aL t - 1) <= Rabs x - bp (aM t - 1) < bp (aL t)))).

(* The three nonnegative quantities of a nonzero x: |x|, q = 2^M - |x| and r = |x| - 2^(M-1). *)
Definition qA (x : R) (t : att) : R := Rabs x.
Definition qQ (x : R) (t : att) : R := bp (aM t) - Rabs x.
Definition qR (x : R) (t : att) : R := Rabs x - bp (aM t - 1).

(* A nonnegative quantity X, zero exactly when the proposition z holds, of magnitude m and valuation w
   when nonzero. *)
Definition qty_ok (X : R) (z : Prop) (m w : Z) : Prop :=
  0 <= X /\ (X = 0 <-> z) /\ (X <> 0 -> m = mag radix2 X /\ isval X w).
