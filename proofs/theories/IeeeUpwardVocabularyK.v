(* The vocabulary of the statements about the round-up interval of k limbs, in the IEEE model
   (docs/developer/design/upward-k.md, "The invariant" and "The vocabulary"). Written by hand:
   definitions only, those of the design page; the generated statements of the four-limb kernels
   (proofs/gen/Upward4Statements.v) apply them to the lists of their arguments, [u0; u1; u2; u3].
   The four-limb statements are proved in the IEEE model (stage 1 of the design page: the theorems
   of IeeeUpward4*.v, checked in Upward4Audit.v); these definitions are their words.

   A state of kairn::upward::Interval<double, k> is two upper expansions: U = [u0; ...], of value b,
   the upper bound, and N = [n0; ...], of value -a, the lower bound negated; in registers
   R_i = (u_i, n_i), in memory u0, n0, u1, n1, ... The arguments here are bound-major, U then N, so
   that a bound is one list. It extends the vocabulary of IeeeUpwardVocabulary2.v (ru_real,
   upper_pair, upward_bound_2, xval_2 through IeeeVocabulary.v), of IeeeIntervalVocabulary.v (xmember,
   xnonempty, range_1, range_2, range_lower, range_upper) and of IeeeVocabulary.v (xopp, xle, nan,
   zero, finite, val, omega, infinity):

     val_k l                  the sum of the values of the limbs
     upper_pairs l            every adjacent pair of l an upper_pair (each z_i = RU(z_i + z_(i+1)))
     upper_exp l              an upper expansion: finite limbs, every adjacent pair an upper pair,
                              and zero later limbs after a head of magnitude Omega
     upward_bound_k l         one bound of a state: an upper expansion, or +infinity followed by
                              zeros
     xval_k l                 the extended real number a bound stands for: the sum of the limbs
                              for a finite head, a NaN or the infinity of the head otherwise
     upward_empty_k U N       the empty set: NaN heads, later limbs NaNs or zeros
     upward_nonempty_k U N    a nonempty interval [-xval_k N, xval_k U]
     upward_k U N             a canonical state: one or the other
     in_upward_k U N x        the real number x is a member
     upward_bounded_k U N     both heads are finite
     ru_bound_2 a h l         (h, l) is a rounded up to two limbs: the least value of a bound of two
                              limbs (upward_bound_2) at least a (the conversion to two limbs)

   A head that is a NaN makes xval_k a NaN, so in_upward_k of the empty set has no member by the
   same formula, as at one and two limbs. At k = 2 the words are those of IeeeUpwardVocabulary2.v
   on [uh; ul] and [nh; nl] (a lemma to prove, so that the two-limb statements stay as they are). *)
From Stdlib Require Import Reals ZArith List.
From Flocq Require Import Core Binary.
From Kairn Require Import IeeeVocabulary IeeeIntervalVocabulary IeeeUpwardVocabulary2.
Import ListNotations.
Open Scope R_scope.

Section UpwardVocabularyK.
Variable prec emax : Z.
Notation float := (binary_float prec emax).

Definition val_k (l : list float) : R := fold_right (fun a r => val a + r) 0 l.

Fixpoint upper_pairs (l : list float) : Prop :=
  match l with
  | h :: ((l1 :: _) as t) => upper_pair h l1 /\ upper_pairs t
  | _ => True
  end.

Definition upper_exp (l : list float) : Prop :=
  match l with
  | [] => False
  | h :: t => Forall (fun a => finite a) l /\ upper_pairs l /\
              (Rabs (val h) = omega prec emax -> Forall (fun a => zero a) t)
  end.

Definition upward_bound_k (l : list float) : Prop :=
  match l with
  | [] => False
  | h :: t => upper_exp l \/ (h = infinity prec emax false /\ Forall (fun a => zero a) t)
  end.

Definition xval_k (l : list float) : xreal :=
  match l with
  | [] => XFin 0
  | h :: _ => if is_finite prec emax h then XFin (val_k l)
              else if is_nan prec emax h then XNaN
              else XInf (Bsign prec emax h)
  end.

Definition upward_empty_k (U N : list float) : Prop :=
  match U, N with
  | u :: us, n :: ns => nan u /\ nan n /\ Forall (fun a => nan a \/ zero a) us /\
                        Forall (fun a => nan a \/ zero a) ns
  | _, _ => False
  end.
Definition upward_nonempty_k (U N : list float) : Prop :=
  upward_bound_k U /\ upward_bound_k N /\ xnonempty (xopp (xval_k N)) (xval_k U).
Definition upward_k (U N : list float) : Prop := upward_empty_k U N \/ upward_nonempty_k U N.
Definition in_upward_k (U N : list float) (x : R) : Prop := xmember (xopp (xval_k N)) (xval_k U) x.
Definition upward_bounded_k (U N : list float) : Prop :=
  match U, N with
  | u :: _, n :: _ => finite u /\ finite n
  | _, _ => False
  end.

Definition ru_bound_2 (a : xreal) (h l : float) : Prop :=
  upward_bound_2 h l /\ xle a (xval_2 h l) = true /\
  (forall h' l' : float, upward_bound_2 h' l' -> xle a (xval_2 h' l') = true ->
                         xle (xval_2 h l) (xval_2 h' l') = true).

End UpwardVocabularyK.

Arguments val_k {prec emax} l.
Arguments upper_pairs {prec emax} l.
Arguments upper_exp {prec emax} l.
Arguments upward_bound_k {prec emax} l.
Arguments xval_k {prec emax} l.
Arguments upward_empty_k {prec emax} U N.
Arguments upward_nonempty_k {prec emax} U N.
Arguments upward_k {prec emax} U N.
Arguments in_upward_k {prec emax} U N x.
Arguments upward_bounded_k {prec emax} U N.
Arguments ru_bound_2 {prec emax} a h l.
