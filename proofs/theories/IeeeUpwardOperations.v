(* The operations of the round-up interval in the IEEE model
   (docs/developer/design/upward.md, "The operations of the IR" and "The maximum", and
   docs/developer/design/upward-multi.md, "The operations of the IR" and "The minimum and the
   tests of bits"). Written by hand; nothing in this file is a proof. The kernels of the family
   are generated (proofs/gen/UpwardModel.v), each as a function of these operations and of those
   of IeeeOperations.v (neg, abs, lt, le, eq, pzero, pinf, cnan), which keep their meaning; the
   facts about the operations are in IeeeUpwardMax.v, IeeeUpwardOps.v, IeeeUpwardOps2.v and
   IeeeUpwardBits.v.

   The format is that of IeeeOperations.v: Flocq's binary_float prec emax, with signed zeros,
   the two infinities and NaN. The kernels of the family compute under the rounding mode
   upward: their sums, differences, products and fused operations are Flocq's Bplus, Bminus,
   Bmult and Bfma with mode_UP, overflow included, so a finite result above the largest number
   Omega is +infinity and one below -Omega is -Omega. As in IeeeOperations.v, which NaN an
   operation returns is a function of its operands given as a variable of the section
   (nan_plus, nan_mult, nan_minus, nan_opp, nan_fma), hence a parameter of every definition that
   uses it, and not an axiom. Closing the section abstracts each definition over the variables
   it uses, in the section's order: nan_plus, nan_mult, nan_minus, nan_opp, nan_fma (so fms_ru
   takes nan_opp before nan_fma, as IeeeOperations.fms does).

   Correspondence with the kernel descriptions (gen/kernels/upward_*.kernel), one operation
   each:
     add_ru a b     Bplus, mode_UP   IEEE 754's sum rounded toward +infinity
     mul_ru a b     Bmult, mode_UP   IEEE 754's product rounded toward +infinity
     sub_ru a b     Bminus, mode_UP  IEEE 754's difference a - b rounded toward +infinity
     fma_ru a b c   Bfma, mode_UP    IEEE 754's fusedMultiplyAdd a b + c, rounded once toward
                                     +infinity
     fms_ru a b c   Bfma, mode_UP,   a b - c rounded once toward +infinity: the fused operation
                    and Bopp         on the exact negation of c (x86's VFMSUB; arm64's FMLA on
                                     the negation, or FNMSUB)
     cmax           Bmax_float       `const max`: Omega, the largest finite number (Flocq's
                                     Bmax_float: mantissa 2^prec - 1, exponent emax - prec)
     unord a b                       a mask: a or b is a NaN
     max_nl a b                      the greater of a and b, b when a is a NaN: not one function
                                     but any function with the property max_nl_ok below; the
                                     generated model takes it as a variable of its section, and
                                     every statement that uses it quantifies over every such
                                     function with the hypothesis max_nl_ok.
     min_nl a b                      the smaller of a and b, b when a is a NaN: likewise, any
                                     function with the property min_nl_ok.
     le0 a, lt0 a                    a <= 0 and a < 0, either answer on a zero or a NaN: any
                                     function with the property sign_ok.
     same a b                        a = b, either answer on two zeros or a NaN: any function
                                     with the property same_ok.

   The maximum. The two machine instructions that compute max_nl in one instruction differ in
   the sign of a zero, and so the IR operation is specified by a property:
     - max_sel a b, if b < a then a else b: x86's MAXPD a, b (_mm_max_pd(a, b)), which returns
       its second operand when either operand is a NaN and when both are zeros; also the C++
       a > b ? a : b of the two-number form;
     - max_num a b: arm64's FMAXNM (vmaxnmq_f64(a, b)), the pseudocode FPMaxNum on operands
       whose NaNs are quiet: when exactly one operand is a NaN, the other; on two zeros, +0
       unless both are -0 (the sign is the "and" of the signs); otherwise the greater, the
       second operand when they are equal. When both are NaN, FPMaxNum returns a NaN (the
       first operand with the default-NaN mode off, which this definition takes); max_nl_ok
       says nothing of that case. Every NaN of this model is taken as quiet: the operands of a
       max_nl are results of mul_ru or lanes of canonical states (rule U5 of the design page),
       whose NaNs are quiet; that a signaling NaN never reaches FMAXNM is outside the proofs.
   The property max_nl_ok is exactly the design page's: for every b that is not a NaN, the
   result is b when a is a NaN; otherwise it is a or b, and it is at least both as an extended
   real number. IeeeUpwardMax.v proves it of max_sel and of max_num.
   A second property, max_nl_nan_ok, says what max_nl_ok leaves free: on two NaN operands the
   result is a NaN. Both machine forms have it (max_sel returns its second operand, max_num its
   first: IeeeUpwardMax.v, max_sel_nan_ok and max_num_nan_ok). Only the statements of the two-limb
   square (upward-multi.md, decision 10: its first maximum is of the two heads, both NaNs for the
   empty set) and of the one-limb magnitude (stage S1: the maximum of the two lanes) assume it.

   The minimum is the mirror image, min_nl_ok with "at most" for "at least" (upward-multi.md,
   "The minimum and the tests of bits"):
     - min_sel a b, if a < b then a else b: x86's MINPD a, b (_mm_min_pd(a, b)), which returns
       its second operand when either operand is a NaN and when both are zeros (Intel SDM,
       MINPD); also the C++ a < b ? a : b of the two-number form;
     - min_num a b: arm64's FMINNM (vminnmq_f64(a, b)), the pseudocode FPMinNum on quiet NaNs
       (Arm ARM, FMINNM): when exactly one operand is a NaN, the other; on two zeros, -0 unless
       both are +0 (the sign is the "or" of the signs); otherwise the smaller, the second
       operand when neither is smaller; on two NaNs the first (min_nl_ok says nothing of that
       case). The same remark on signaling NaNs as for the maximum.
   IeeeUpwardMax.v proves min_nl_ok of both.

   The tests of the sign and of equality. On arm64 the generated two-limb kernels
   (include/kairn/gen/upward2.hpp), as the experimental two-limb header of 0.5.0 they were taken
   from, write every comparison as an integer test of the 64 bits of a double, which differs
   from the IEEE comparison on the sign of a zero and on a NaN; elsewhere they write the IEEE
   comparison. So the IR operations le0, lt0 and same are
   specified by properties that both satisfy:
     - sign_ok s: for every a that is neither a NaN nor a zero, s a is the IEEE answer to a < 0,
       which is also the answer to a <= 0 (a is not zero); either answer on a zero and on a
       NaN. One property for le0 and lt0, since away from zeros and NaNs the two tests agree.
     - same_ok q: for two operands that are not NaNs, q a b = true means that their values are
       equal (as extended real numbers), and equal values that are not zeros give true; either
       answer on two zeros of different signs, and on a NaN operand. (The design page's table
       also says "true on equal NaN bits", which is what the test of bits does; the IEEE
       comparison is false on every NaN, so the property, which both must satisfy, says
       nothing of NaN operands, as the page's text has it.)
     - same_refl_ok q: q a a = true for every a that is not a NaN, zeros included, which
       same_ok leaves free (on a zero it allows false even for one datum twice). Both instances
       have it (IeeeUpwardBits.v, same_cmp_refl_ok and same_bits_refl_ok). Only the statement
       of the two-limb product of the functions on arrays assumes it (upward-multi.md, decision
       11): its last maximum compares the greater of two heads with each of them.
   The instances, functions on binary_float (IeeeUpwardBits.v proves the properties, and what
   each instance answers on zeros and NaNs):
     instance    machine form                          +0     -0     NaN
     le0_cmp a   a <= 0: x86 _mm_cmple_pd(a, 0) (CMPLEPD), true   true   false
                 the two-number form a <= 0
     lt0_cmp a   a < 0: x86 _mm_cmplt_pd(a, 0) (CMPLTPD),  false  false  false
                 the two-number form a < 0
     le0_bits a  arm64 vclezq_s64 of the bits (CMLE #0):   true   true   its sign bit
                 the 64 bits read as a signed integer are
                 <= 0, i.e. the sign bit is set or every
                 bit is zero
     lt0_bits a  arm64 vcltzq_s64 of the bits (CMLT #0):   false  true   its sign bit
                 the sign bit is set
   and for equality:
     same_cmp a b   a = b: x86 _mm_cmpeq_pd (CMPEQPD), the two-number form a == b: true on
                    two zeros whatever their signs, false when an operand is a NaN;
     same_bits a b  arm64 vceqq_u64 of the bits (CMEQ): the same 64 bits, which for Flocq's
                    binary_float, one object per datum, is the same sign and the same kind
                    with the same payload, or the same mantissa and exponent: false on +0 and
                    -0, true on two NaNs of the same sign and payload.
   Flocq's binary_float has no bits for a general format; for binary64 its Bits.v makes the
   encoding of a datum one-to-one (binary_float_of_bits_of_binary_float), and the sign of
   Bsign is the sign bit, which is what these definitions read. *)
From Stdlib Require Import Reals ZArith Bool.
From Flocq Require Import Core Binary.
From Kairn Require Import IeeeVocabulary.
From Kairn Require IeeeOperations.

Section IeeeUpwardOperations.
Variable prec emax : Z.
Context {prec_gt_0_ : Prec_gt_0 prec}.
Context {prec_lt_emax_ : BinarySingleNaN.Prec_lt_emax prec emax}.

Notation float := (binary_float prec emax).
Notation nan_of := {x : float | is_nan prec emax x = true}.

(* The NaN returned by each operation, as a function of its operands. *)
Variable nan_plus : float -> float -> nan_of.
Variable nan_mult : float -> float -> nan_of.

(** * The operations that round *)

Definition add_ru (a b : float) : float :=
  Bplus prec emax prec_gt_0_ prec_lt_emax_ nan_plus BinarySingleNaN.mode_UP a b.
Definition mul_ru (a b : float) : float :=
  Bmult prec emax prec_gt_0_ prec_lt_emax_ nan_mult BinarySingleNaN.mode_UP a b.

(** * The NaN test *)

Definition unord (a b : float) : bool := orb (is_nan prec emax a) (is_nan prec emax b).

(** * The maximum in which a NaN first operand loses *)

Definition max_nl_ok (m : float -> float -> float) : Prop :=
  forall a b : float, ~ nan b ->
  (nan a -> m a b = b) /\
  (~ nan a -> (m a b = a \/ m a b = b) /\
               xle (xval a) (xval (m a b)) = true /\ xle (xval b) (xval (m a b)) = true).

(* On two NaN operands, a NaN: what max_nl_ok leaves free (assumed by the two-limb square and the
   one-limb magnitude only). *)
Definition max_nl_nan_ok (m : float -> float -> float) : Prop :=
  forall a b : float, nan a -> nan b -> nan (m a b).

(* x86's MAXPD a, b: a when a > b, otherwise b. *)
Definition max_sel (a b : float) : float :=
  if IeeeOperations.lt prec emax b a then a else b.

(* arm64's FMAXNM a, b on quiet NaNs (FPMaxNum): a NaN operand loses to a number; two zeros
   give the zero whose sign is the "and" of the signs; otherwise the greater, b when neither
   is greater. *)
Definition max_num (a b : float) : float :=
  if is_nan prec emax a then (if is_nan prec emax b then a else b)
  else if is_nan prec emax b then a
  else match a, b with
       | B754_zero _ _ sa, B754_zero _ _ sb => B754_zero prec emax (andb sa sb)
       | _, _ => if IeeeOperations.lt prec emax b a then a else b
       end.

(** * The operations of the two-limb kernels (upward-multi.md, "The operations of the IR") *)

(* The NaN returned by the difference, the negation and the fused operation. *)
Variable nan_minus : float -> float -> nan_of.
Variable nan_opp : float -> nan_of.
Variable nan_fma : float -> float -> float -> nan_of.

Definition sub_ru (a b : float) : float :=
  Bminus prec emax prec_gt_0_ prec_lt_emax_ nan_minus BinarySingleNaN.mode_UP a b.
Definition fma_ru (a b c : float) : float :=
  Bfma prec emax prec_gt_0_ prec_lt_emax_ nan_fma BinarySingleNaN.mode_UP a b c.
Definition fms_ru (a b c : float) : float :=
  Bfma prec emax prec_gt_0_ prec_lt_emax_ nan_fma BinarySingleNaN.mode_UP a b
    (Bopp prec emax nan_opp c).

(* `const max`: Omega, Flocq's largest finite number. *)
Definition cmax : float := Bmax_float prec emax prec_gt_0_ prec_lt_emax_.

(** * The minimum in which a NaN first operand loses *)

Definition min_nl_ok (m : float -> float -> float) : Prop :=
  forall a b : float, ~ nan b ->
  (nan a -> m a b = b) /\
  (~ nan a -> (m a b = a \/ m a b = b) /\
               xle (xval (m a b)) (xval a) = true /\ xle (xval (m a b)) (xval b) = true).

(* x86's MINPD a, b: a when a < b, otherwise b. *)
Definition min_sel (a b : float) : float :=
  if IeeeOperations.lt prec emax a b then a else b.

(* arm64's FMINNM a, b on quiet NaNs (FPMinNum): a NaN operand loses to a number; two zeros
   give the zero whose sign is the "or" of the signs; otherwise the smaller, b when neither is
   smaller. *)
Definition min_num (a b : float) : float :=
  if is_nan prec emax a then (if is_nan prec emax b then a else b)
  else if is_nan prec emax b then a
  else match a, b with
       | B754_zero _ _ sa, B754_zero _ _ sb => B754_zero prec emax (orb sa sb)
       | _, _ => if IeeeOperations.lt prec emax a b then a else b
       end.

(** * The tests of the sign *)

Definition sign_ok (s : float -> bool) : Prop :=
  forall a : float, ~ nan a -> ~ zero a -> s a = xlt (xval a) (XFin 0).

(* The IEEE comparisons with +0. *)
Definition le0_cmp (a : float) : bool :=
  IeeeOperations.le prec emax a (IeeeOperations.pzero prec emax).
Definition lt0_cmp (a : float) : bool :=
  IeeeOperations.lt prec emax a (IeeeOperations.pzero prec emax).

(* The tests of the bits read as a signed integer: <= 0 (the sign bit is set, or the bits are
   those of +0, all zero) and < 0 (the sign bit is set). *)
Definition le0_bits (a : float) : bool :=
  match a with
  | B754_zero _ _ false => true
  | _ => Bsign prec emax a
  end.
Definition lt0_bits (a : float) : bool := Bsign prec emax a.

(** * The tests of equality *)

Definition same_ok (q : float -> float -> bool) : Prop :=
  forall a b : float, ~ nan a -> ~ nan b ->
  (q a b = true -> xval a = xval b) /\
  (xval a = xval b -> ~ zero a -> q a b = true).

(* One operand twice, a zero included, gives true: what same_ok leaves free on a zero (assumed
   by the product of the functions on arrays only). *)
Definition same_refl_ok (q : float -> float -> bool) : Prop :=
  forall a : float, ~ nan a -> q a a = true.

(* The IEEE comparison. *)
Definition same_cmp (a b : float) : bool := IeeeOperations.eq prec emax a b.

(* The same bits: the same datum. *)
Definition same_bits (a b : float) : bool :=
  match a, b with
  | B754_zero _ _ sa, B754_zero _ _ sb => Bool.eqb sa sb
  | B754_infinity _ _ sa, B754_infinity _ _ sb => Bool.eqb sa sb
  | B754_nan _ _ sa pa _, B754_nan _ _ sb pb _ => andb (Bool.eqb sa sb) (Pos.eqb pa pb)
  | B754_finite _ _ sa ma ea _, B754_finite _ _ sb mb eb _ =>
      andb (andb (Bool.eqb sa sb) (Pos.eqb ma mb)) (Z.eqb ea eb)
  | _, _ => false
  end.

End IeeeUpwardOperations.
