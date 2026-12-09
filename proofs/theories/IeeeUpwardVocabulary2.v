(* The vocabulary of the statements about the two-limb round-up interval, in the IEEE model
   (docs/developer/design/upward-multi.md, "Values" and "The vocabulary"). Written by hand:
   definitions only, those of the design page; the generated statements of the two-limb kernels
   (proofs/gen/Upward2Statements.v) are written with them.

   A state of kairn::upward::Interval<double, 2> is two upper pairs: (uh, ul), of value b, the
   upper bound, and (nh, nl), of value -a, the lower bound negated. In registers H = (uh, nh) and
   L = (ul, nl); in memory uh, nh, ul, nl. The arguments here are bound-major, uh ul nh nl, so that
   a bound is one argument group. It extends the vocabulary of IeeeIntervalVocabulary.v (xmember,
   xnonempty, range_1, range_2, range_lower, range_upper) and of IeeeVocabulary.v (xval_2, xopp,
   nan, zero, finite, val, omega, ieee_emin, infinity):

     ru_real t                   t rounded up in the format with no largest number
     upper_pair h l              an upper-normalized pair: finite limbs, h = RU(h + l), and l = 0
                                 at a head of magnitude Omega
     upward_bound_2 h l          one bound of a state: an upper pair, or (+infinity, a zero)
     upward_empty_2 uh ul nh nl  the empty set: NaN heads, second limbs NaNs or zeros
     upward_nonempty_2 ...       a nonempty interval [-(nh + nl), uh + ul]
     upward_2 ...                a canonical state: one or the other
     in_upward_2 ... x           the real number x is a member
     upward_bounded_2 ...        both heads are finite

   A head that is a NaN makes xval_2 a NaN, so in_upward_2 of the empty set has no member by the
   same formula, as for one limb (IeeeUpwardVocabulary.v). upper_pair states the invariant on the
   real values with Flocq's round in the format with no largest number. *)
From Stdlib Require Import Reals ZArith.
From Flocq Require Import Core Binary.
From Kairn Require Import IeeeVocabulary IeeeIntervalVocabulary.
Open Scope R_scope.

Section UpwardVocabulary2.
Variable prec emax : Z.
Notation float := (binary_float prec emax).

(* RU of a real number in the format of the IEEE model with no overflow (FLT, emin = 3 - emax - prec). *)
Definition ru_real (t : R) : R := round radix2 (FLT_exp (ieee_emin prec emax) prec) Zceil t.

(* An upper-normalized pair: finite limbs, h = RU(h + l), and l = 0 at a head of magnitude Omega. *)
Definition upper_pair (h l : float) : Prop :=
  finite h /\ finite l /\ ru_real (val h + val l) = val h /\
  (Rabs (val h) = omega prec emax -> val l = 0).

(* One bound of a two-limb state: an upper pair, or +infinity followed by a zero. *)
Definition upward_bound_2 (h l : float) : Prop :=
  upper_pair h l \/ (h = infinity prec emax false /\ zero l).

Definition upward_empty_2 (uh ul nh nl : float) : Prop :=
  nan uh /\ nan nh /\ (nan ul \/ zero ul) /\ (nan nl \/ zero nl).
Definition upward_nonempty_2 (uh ul nh nl : float) : Prop :=
  upward_bound_2 uh ul /\ upward_bound_2 nh nl /\
  xnonempty (xopp (xval_2 nh nl)) (xval_2 uh ul).
Definition upward_2 (uh ul nh nl : float) : Prop :=
  upward_empty_2 uh ul nh nl \/ upward_nonempty_2 uh ul nh nl.
Definition in_upward_2 (uh ul nh nl : float) (x : R) : Prop :=
  xmember (xopp (xval_2 nh nl)) (xval_2 uh ul) x.
Definition upward_bounded_2 (uh ul nh nl : float) : Prop := finite uh /\ finite nh.

End UpwardVocabulary2.

Arguments upper_pair {prec emax} h l.
Arguments upward_bound_2 {prec emax} h l.
Arguments upward_empty_2 {prec emax} uh ul nh nl.
Arguments upward_nonempty_2 {prec emax} uh ul nh nl.
Arguments upward_2 {prec emax} uh ul nh nl.
Arguments in_upward_2 {prec emax} uh ul nh nl x.
Arguments upward_bounded_2 {prec emax} uh ul nh nl.
