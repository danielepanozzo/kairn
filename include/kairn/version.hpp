/// @file
/// Kairn's version. The top-level CMakeLists.txt states the same version, and configuring fails
/// when the two differ, so they are changed together.
///
/// What each version has. Until 1.0 a minor version may change the interface, and a version names
/// what a tree has, not a release.
///
/// - 0.15.0: the division, the reciprocal and the square root of kairn::Interval<T, 2> and
///   kairn::Ball<T, 2>, and of the round-up intervals kairn::upward::Interval<T> and
///   kairn::upward::Interval<T, 2>, for T float or double (the second part of stage S3). Interval<T, 2>:
///   X / Y, X / a, a / Y, X /= Y, X /= a, recip(Y), sqrt(X) (and kairn::ieee1788::recip, sqrt) and
///   mul_rev_to_pair(B, C), with the cases of IEEE 1788 as for one limb, over two generated kernels,
///   interval_div_2 and interval_sqrt_2, proved in the IEEE model from precision 7: each finite bound
///   the two-limb quotient (div_2_2) or root (sqrt_2) to nearest moved outward by a proved bound of
///   its error (the owner's decision of 2026-12-17, "Widen by the proved bound"), on its side of the
///   exact bound v and, when each finite bound of the dividend (radicand) is zero or at least
///   2^(2p) eta and the result is bounded, within 36 u^2 |v| + 4 N (the root: 10.25 u^2 |v| + 4 N),
///   N the smallest normal number, where the tightest two-limb bound is within about
///   2 u^2 |v| + eta. Ball<T, 2>: X / Y, X /= Y, recip(Y), sqrt(X) through its interval. The
///   round-up intervals of one and two limbs: x / y, x / t, t / x, x /= y, x /= t, recip(y) and
///   sqrt(x) (the owner's decision "Straightforward, then measure"), the default type's quotient or
///   root to nearest inside a scope that sets the register's mode to nearest, between the
///   conversions; with one limb the bounds of Interval<T, 1>. The compositions of a ball
///   and of a round-up interval are one theorem each (proofs/theories/IeeeComposed.v). Measured: the
///   two-limb quotient 0.5 to 0.6 times the two-limb product, the root 0.2 to 0.4 times; the
///   round-up quotient 14 to 33 times the round-up product, the two writes of the control register
///   dominating (docs/developer/results/bench-enclosure-divsqrt.md). The round-up intervals of four and more
///   limbs still have no division or square root (a compile-time message).
/// - 0.14.0: the division, the reciprocal and the square root of kairn::Interval<T, 1> and
///   kairn::Ball<T, 1> for T float or double (the first part of stage S3): X / Y, X / a, a / Y,
///   X /= Y, X /= a, kairn::recip(Y), kairn::sqrt(X) (and kairn::ieee1788::recip, sqrt) and
///   kairn::mul_rev_to_pair(B, C) (kairn::ieee1788::mulRevToPair, returning IntervalPair<T, K>) of
///   Interval<T, 1>; X / Y, X /= Y, recip(Y) and sqrt(X) of Ball<T, 1>, through its interval. The
///   result contains the range over the function's domain, as IEEE 1788 says (a zero divisor and
///   negative radicands left out: X / [0, 0] and the root of a negative interval are empty, a
///   divisor around 0 gives half-lines or the whole line). Over two generated kernels,
///   interval_div_1 and interval_sqrt_1, proved in the IEEE model from precision 2 (the division in
///   a format with 2p < e_max): each bound the exact one rounded outward, or one number beyond it
///   when the dividend's or radicand's bound is nonzero and below 2^(2p) eta. recip, the forms with
///   a number and the ball's are compositions of proved kernels; mul_rev_to_pair is two proved
///   divisions, its union argued and tested. No division or square root of Interval<T, 2> (a
///   compile-time message), Ball<T, 2> or the round-up intervals yet (0.15.0 adds them).
/// - 0.13.0: the division, the reciprocal and the square root of kairn::Expansion<T, 2> for T float
///   or double: x / y, x / a and a / y (a a T or an Expansion<T, 1>), x /= y, x /= a,
///   kairn::recip(x) and kairn::sqrt(x), found by argument-dependent lookup (std::sqrt unchanged);
///   their finite:: forms; and the same on Packed<T, 2>. Over ten generated kernels, all proved in
///   the real model and, the full kernels, in the IEEE model: within (15 + 56u) u^2 |v| + eta +
///   2 eta / |y0| for a quotient by two limbs (JMP17's DWDivDW2 with DWTimesFP3, p >= 7),
///   3 u^2 |v| + eta + 2 eta / |a| by a limb (DWDivFP3, p >= 4), 25/8 u^2 |v| + eta/2 +
///   (eta/2) / sqrt(x0) for the square root (LLMPR23's SQRTDWtoDW, p >= 5). Special values are
///   IEEE 754's on the leading limbs, made canonical; a quotient is finite when |x| and |x / y| are
///   at most 2^(e_max - 1). kairn::traits gains div, div_limb, limb_div, recip and sqrt, and
///   Bound<T> the members tiny_den, tiny_den_computed and denominator (BoundDenominator). No
///   division or square root of one limb, Ball, Interval, the round-up intervals, the arrays or
///   four limbs. Measured: x / y 1.5 to 2.4 times x * y, sqrt(x) 0.9 to 1.8 times
///   (docs/developer/results/bench-divsqrt.md).
/// - 0.12.0: kairn/experimental/expansion4.hpp is EXPERIMENTAL and PARTLY VERIFIED: the sum and the
///   difference of Expansion<T, 4>, the kernels add_4_4 and sub_4_4, are proved (the owner's
///   decisions of 2026-12-15 and 2026-12-16); the product and the square, mul_4_4 and sqr_4, are
///   still unverified, and so are the exact operations written by hand in the header in 0.11.0
///   (floor, ceil, trunc, round, roundeven, min, max, <=>, sign, the classification, ldexp, half,
///   to_down, to_up, std::numeric_limits: argued and tested), so the header keeps its opt-in
///   KAIRN_EXPERIMENTAL_UNVERIFIED and kairn/kairn.hpp does not include it. Proved in Rocq for every
///   binary format of at least 18 bits of precision, rounding to nearest with gradual underflow: for
///   normalized operands the result is normalized and |z - (x +- y)| <= 16/(1 - 2u) u^4 |x +- y|,
///   relative to the exact x +- y (Zhang and Aiken's 8u^4, published without underflow, is still the
///   tested claim: the largest error seen is 2.0u^4); in the IEEE model, when the four limbs of the
///   result are finite, every operation of the kernel is finite and the bound holds; the result is
///   finite when the leading limbs of the operands are at most 2^1022 for double and 2^126 for
///   float, a quarter of the overflow threshold, and above that may be infinite or NaN, never a
///   wrong finite value. The sum and the difference now test the four limbs of the result, not only
///   the leading one, before they return it. The proof rests on 21 compressed certificates in
///   proofs/theories/certs/ that Rocq's virtual machine decodes and checks, with a checker proved
///   sound: for these two kernels alone, the trusted base now includes the virtual machine and
///   Rocq's built-in 63-bit integers, strings and arrays, which the decoder uses, and the axiom
///   audit allows those 18 primitives to their theorems alone, named one by one
///   (docs/getting-started/guarantees.md). No change to the interface.
/// - 0.11.0: the exact operations of stage S1 of the operation list of a reference interval
///   library (the owner's decision of 2026-12-14: the list on every type, float and double, without
///   decorations, exception flags or the exchange format; division and square root later).
///   Numbers of one and two limbs: floor, ceil, trunc, round (ties away from zero), roundeven
///   (ties to even), min and max (IEEE 754-2019's minimum and maximum, a NaN when an operand is
///   one), 14 kernels generated from descriptions and proved exact in the model of IEEE 754
///   (IeeeExactOne.v, IeeeExactTwo.v; the roundings of two limbs for formats with 2p < e_max, float
///   and double); sign of two limbs and <=> through the proved comparison kernels; the
///   classification functions isfinite, isnan, isinf, signbit, is_normalized and
///   std::numeric_limits<Expansion<T, k>>, written by hand (reads of the limbs, not
///   machine-checked); kairn::square of two limbs through a kernel of its own, sqr_2_full (4 FMAs
///   where x * x has 5), |w - x^2| <= 3u^2x^2 + eta proved in both models, the constant sharp.
///   Functions on arrays: sum_abs (folds sum_abs_1_entry, sum_abs_2_entry, proved, bounded by
///   traits<X>::sum(n)) and sum_square (dot(x, x)). Intervals of one and two limbs: abs, min, max,
///   the roundings, magnitude(), mignitude(), is_singleton(), is_common() (is_finite() now the
///   same) and IEEE 1788's less, strictLess, precedes, strictPrecedes, exact; sqr and width()
///   rounded outward; cancel_minus and cancel_plus of one limb; 37 kernels proved in the IEEE
///   model; the names of IEEE 1788 in kairn::ieee1788. Balls of one and two limbs: abs, min, max,
///   sqr and the roundings through the interval of the ball, a containment by composition of
///   three proved kernels. The round-up interval of one limb (float, double): abs, min, max, the
///   roundings, sqr and width as free functions, magnitude(), mignitude(), is_singleton(),
///   is_common() and IEEE 1788's less, strictLess, precedes and strictPrecedes in
///   kairn::upward::ieee1788, 18 kernels proved in the IEEE model (IeeeUpwardExtremes.v,
///   IeeeUpwardOrder.v, IeeeUpwardInteger.v), exact but for sqr (rounded outward, the tightest)
///   and width (rounded up); the roundings, sqr and width run only inside an upward Scope; the
///   magnitude's statement also assumes max_nl_nan_ok. The round-up intervals of two and four
///   limbs: abs, min, max, ieee1788::less and strictLess, and is_common(), 6 kernels each, exact in
///   every mode and proved (IeeeUpward2Order.v, IeeeUpward4Order.v; 27 kernels per family, all
///   proved); their other operations of stage S1 fail to compile with a message, and the type of
///   any number of limbs has none. The experimental Expansion<T, 4>
///   (NOT VERIFIED): the same exact operations, written by hand and tested. The two executions of
///   90 kernels proved (34 by the rule of the product). The plan of the later stages and their
///   state: docs/developer/design/operation-list-plan.md.
/// - 0.10.0: kairn/upward_k.hpp, opt-in, which includes kairn/upward4.hpp and which kairn/kairn.hpp
///   does not include: kairn::upward::Interval<T, K> and its views View<T, K> for T float or double
///   and any K from 2 to KAIRN_UPWARD_MAX_LIMBS (8 unless the program defines it larger, the same in
///   every file: the owner's decision of 2026-12-11), K chosen at compile time. K = 2 and K = 4 are
///   the types of kairn/upward2.hpp and kairn/upward4.hpp, unchanged; K = 3 and every K >= 5 run the
///   generic kernels of kairn/gen/upward_generic.hpp, one template printed from
///   gen/kairn_gen/upward_generic.desc, the description the Rocq model of their proofs is printed
///   from. Its 7 kernels are proved once for every number of limbs in the model of IEEE 754 rounded
///   upward on all values (docs/proofs/index.md): the sum, the difference, the negation and the sum
///   with a number for every K >= 2 at every precision, the product of two intervals, the square and
///   the product by a number for K >= 3 where 4 (K - 1)^2 <= 2^p (K <= 2049 for float); each result
///   contains the exact range, is a valid state and is empty exactly when an operand is. No
///   statement claims how wide a result is: the sum's width bound is proved in the real model only,
///   the product's not at all. The interface, options, scopes, checks and refusals are those of four
///   limbs, with the operators with a number, explicit conversions between limb counts (to more
///   limbs exact, to fewer the narrowest enclosure), from_interval<K> and to_interval, and the
///   functions on arrays add, sub and mul (loops of the scalar kernels, no SIMD form); the
///   conversions and the members on the heads are argued, not machine-checked. GCC and Clang only
///   (MSVC is refused). A K above the cap or outside the products' condition is refused at compile
///   time with a message. kairn::upward::self_test() also checks the generic kernels at three and
///   five limbs in a file that includes kairn/upward_k.hpp, which makes that file about 6 to 9 s
///   slower to compile at -O2 with Apple clang on an Apple M3 Max; a file that includes only
///   kairn/upward4.hpp compiles as before.
/// - 0.9.0: kairn/experimental/expansion4.hpp, opt-in, EXPERIMENTAL and NOT VERIFIED, which
///   kairn/kairn.hpp does not include and which compiles only in a file that defines
///   KAIRN_EXPERIMENTAL_UNVERIFIED first (the directory kairn/experimental/ and the macro, removed in
///   0.7.0, return for it; the macro stands for the marker kairn::unverified): kairn::Expansion<T, 4>,
///   a number of four limbs of float or double rounded to nearest, with +, - and * (a four-limb
///   number, a T, one or two limbs on either side), +=, -=, *=, unary -, kairn::square, kairn::abs,
///   the six comparisons (through the sign of the difference: a value has more than one normalized
///   form), the conversions from T and from one and two limbs (exact) and to two limbs and one
///   (explicit, rounding), and the special values and overflow of two limbs. Its four generated
///   kernels, add_4_4, sub_4_4, mul_4_4 and sqr_4, have the status unverified: no bound of it is
///   proved. 8u^4 |x +- y| (sum) and 256u^4 |x y| (product, published for another form of the
///   network) are the constants of Zhang and Aiken's automatic search; the square's 256u^4 x^2 and
///   the terms 5 eta (product) and 3 eta (square) are Kairn's; all are tested against exact
///   arithmetic (the largest errors seen 2.0u^4; 11.0u^4 and 3.50 eta; 10.1u^4 and 2.00 eta). With
///   float limbs the full accuracy holds only for results of at least about 2^-30. A finite result is
///   claimed for sums of operands up to 2^(emax-2) and products up to 2^(emax-1): above, a sum whose
///   operand is the largest finite number can overflow. No Ball, Interval, arrays, Packed, division
///   or square root of four limbs yet (docs/concepts/experimental.md).
/// - 0.8.0: float in kairn/upward2.hpp and kairn/upward4.hpp: kairn::upward::Interval<float, 2> and
///   Interval<float, 4>, their views View<float, 2> and View<float, 4> and their functions on arrays,
///   with exactly the interface, options, scopes, checks and refusals of the double types, over the
///   float forms of the same generated kernels (the same listings in float registers, with fmaf's
///   one rounding; on x86 the SSE2 register form keeps lanes 2 and 3 at zero). No operation takes
///   intervals of both formats and no conversion between the formats exists; a number operand
///   converts to the interval's T, as for one limb. The statements are
///   those of double: every one is for every binary format from its kernel's minimum precision on
///   (6 and 7 at two limbs, 4 for the product and the square at four limbs, 1 for the others), all
///   below binary32's 24, so no new proof was needed, and the audit now applies each theorem to
///   binary32 as to binary64. kairn::upward::self_test() also checks the float kernels, as it does
///   for one limb, which makes a file that calls it slower to compile (with kairn/upward4.hpp, about
///   7.4 s instead of 4.4 s in version 0.7.0, at -O2 with Apple clang on an Apple M3 Max); a file
///   that does not call it compiles as fast as before.
/// - 0.7.0: kairn/upward4.hpp, opt-in, which includes kairn/upward2.hpp and which kairn/kairn.hpp
///   does not include: the round-up interval of four limbs kairn::upward::Interval<double, 4> and
///   its functions on arrays on views kairn::upward::View<double, 4> (add, sub, mul), over the
///   generated kernels of kairn/gen/upward4.hpp, for double and GCC and Clang only (MSVC is
///   refused; on x86 it needs FMA), with the options and scopes of one limb. All 21 of its kernels
///   are proved in the model of IEEE 754 rounded upward on all values (docs/proofs/index.md): each
///   result contains the exact range, is a valid state and is empty exactly when an operand is;
///   the product of two intervals and the square from precision 4 (binary32 and binary64 have 24
///   and 53). No statement of a sum, a product, the width or the radius claims how wide its result
///   is: the width bound of the sum is proved in the real model, for every number of limbs, and
///   that of the product in the real model at three and four limbs under a condition on the
///   operands' limbs (10752 u^4 |v| at four limbs, at every size of v; false outside the
///   condition, and for the generic product from six limbs); neither is carried to these
///   statements yet.
///   kairn::upward::self_test() checks the four-limb kernels too in a file that includes it.
///   BREAKING: the experimental four-limb headers kairn/experimental/upward4.hpp and
///   upward4_arrays.hpp of 0.5.0 (unchanged in 0.6.0) are removed, with the directory
///   kairn/experimental/ and the macro KAIRN_EXPERIMENTAL_UNVERIFIED (both return in 0.9.0, for
///   another header), and with no alias: a program
///   that includes them moves to <kairn/upward4.hpp>, kairn::experimental::upward4::Interval being
///   kairn::upward::Interval<double, 4> now. The type does not compute what the removed header did:
///   after a deep cancellation a sum has no exact path, so its result can be wider than the
///   header's, and a product whose leading products are not finite and below DBL_MAX takes the
///   one-limb product, as two limbs does (docs/concepts/experimental.md).
/// - 0.6.0:kairn/upward2.hpp, opt-in, which includes kairn/upward.hpp and which kairn/kairn.hpp
///   does not include: the round-up interval of two limbs kairn::upward::Interval<double, 2> and
///   its functions on arrays on views kairn::upward::View<double, 2>, over the generated kernels of
///   kairn/gen/upward2.hpp, for GCC and Clang only (MSVC is refused; on x86 it needs FMA), with the
///   options and scopes of one limb. All 21 of its kernels are proved in the model of IEEE 754
///   rounded upward (docs/proofs/index.md), so no operation needs the marker kairn::unverified; the
///   statements of the square and of the product on arrays each assume one property more of an
///   operation, which every machine form has. kairn::upward::self_test() checks the two-limb
///   kernels too in a file that includes it. The one-limb type is now Interval<T, K = 1> (and
///   View<T, K = 1>), so code that names Interval<T> or View<T> compiles unchanged. The
///   experimental two-limb headers kairn/experimental/upward2.hpp and upward2_arrays.hpp of 0.5.0
///   are removed, with no alias: kairn::experimental::upward2::Interval is
///   kairn::upward::Interval<double, 2> now. A fault of 0.5.0's experimental product on arrays of
///   two limbs is repaired in the type's: near overflow, on operands whose bounds' products come
///   within about 2^-104 of the largest double below DBL_MAX, it could return a bound whose head is
///   +-DBL_MAX with a second limb that is not zero, a bound that is not canonical (the result still
///   contained the exact range); such elements now take the operator's product. The four-limb
///   experimental header is unaffected: its interface is unchanged, and its product on arrays
///   computes each element by the cases of the four-limb product, not by the form that had that
///   fault.
/// - 0.5.0: the experimental headers of kairn/experimental/, EXPERIMENTAL and NOT VERIFIED (no bound
///   in them is proved; a file defines KAIRN_EXPERIMENTAL_UNVERIFIED before it includes one; their
///   interface may change or disappear in any version; GCC and Clang only): intervals of two and
///   four limbs of double computed under the rounding mode upward,
///   kairn::experimental::upward2::Interval and kairn::experimental::upward4::Interval, and
///   functions on arrays of them. Nothing else of the library includes them, and nothing else of
///   it changes.
/// - 0.4.1: in the NEON forms of kairn/upward.hpp, the test that an operand is empty (a NaN in a
///   lane of either operand, detail::unord) is the NaN test of their maximum, FMAX, instead of two
///   NaN tests and their or: the same result for every input, in fewer instructions. The listings,
///   the statements, the claims and every other form are unchanged.
/// - 0.4.0: the opt-in round-up interval, kairn/upward.hpp, which kairn/kairn.hpp does not include
///   and which requires the rounding mode upward set by kairn::upward::Scope and the options of
///   docs/concepts/upward.md (GCC and Clang -frounding-math, MSVC /fp:strict), with the CMake target
///   kairn::upward that adds them: kairn::upward::Interval<T>, an interval of one limb kept in one
///   register and computed under the mode upward, its operations, comparisons and relations, its
///   functions on arrays on views kairn::upward::View<T>, the scopes kairn::upward::Scope and
///   kairn::upward::NearestScope, kairn::upward::pass() and kairn::upward::self_test(), whose
///   kairn::Status sets kernel for every failure and gives advice in limitation. The default types
///   are unchanged.
/// - 0.3.2: kairn::Status has a third member, limitation, with limited(): kairn::self_test()
///   reports there, without failing, that a square the program passes straight into an operation
///   is not rounded first in the translation unit that calls it (Clang under -ffp-contract=fast).
/// - 0.3.1, the changes decided at the owner's review of Milestone 2 (2026-11-23): the operators
///   +, -, * and their compound forms of Packed<T, 1>; the constructors of a Ball and of an
///   Interval from numbers of two limbs guard every limb they are given, and
///   Accumulator::from_state of two limbs guards its running sum (of the values given, a limb -0
///   comes back +0, but with MSVC, where it may stay -0: the compiler removes the addition of
///   zero where it packs two guards; 0.3.0 kept those limbs bit for bit); the check of the
///   environment at a batch entry reports through one function that is never inlined, so
///   KAIRN_ENVIRONMENT_FAILURE is defined the same way in every translation unit of a program,
///   or in none.
/// - 0.3.0, the development line of Milestone 2 with the whole interface of its statements:
///   everything of 0.2.0 below, the interval and the enclosure interface whole (Interval of
///   interval.hpp, with Interval::is_finite(); the types of enclosure.hpp; the predicates, member
///   and subset tests, three-valued comparisons and relations of IEEE 1788 of both types), Packed
///   and the containers of packed.hpp and soa.hpp, the functions on arrays of batch.hpp (sum,
///   sum_fast, dot, the maps, conv, norm_upper, with kairn::sequential as their first argument),
///   the accumulator of accumulator.hpp, BallVector and its views of ball_vector.hpp, and:
///   X::from_bounds(lo, hi) of Interval and Ball, one spelling of a set from two bounds;
///   Interval::from_limbs and Ball::from_limbs, the constructors from limbs; ldexp and half of two
///   limbs in constant expressions; and the check of the floating-point environment at every batch
///   entry (the functions on arrays and the operations on whole ball vectors), in every build. 0.2.0
///   was not changed while Interval, the enclosure interface, Packed, the containers, the arrays and
///   the ball vectors were added, so KAIRN_VERSION_AT_LEAST(0, 2, 0) cannot tell whether a tree has
///   them; KAIRN_VERSION_AT_LEAST(0, 3, 0) can.
/// - 0.2.0, the first development line of Milestone 2: KAIRN_ENCLOSURE_CODE, the building blocks
///   on T of blocks.hpp, the constants of rational.hpp (kairn::rational, kairn::integer), the exact
///   scaling of a Ball by a power of two (ldexp, half) and a Ball from such a constant; a tree of
///   0.2.0 may or may not have the rest of the list above.
#pragma once

/// The major version.
#define KAIRN_VERSION_MAJOR 0
/// The minor version.
#define KAIRN_VERSION_MINOR 15
/// The patch version.
#define KAIRN_VERSION_PATCH 0

/// "MAJOR.MINOR.PATCH", as a string literal.
#define KAIRN_VERSION_STRING "0.15.0"

/// MAJOR * 10000 + MINOR * 100 + PATCH, for comparisons in `#if`.
#define KAIRN_VERSION (KAIRN_VERSION_MAJOR * 10000 + KAIRN_VERSION_MINOR * 100 + KAIRN_VERSION_PATCH)

/// 1 when this version of Kairn is MAJOR.MINOR.PATCH or later, 0 otherwise; usable in `#if`, with
/// a minor and a patch number below 100. A program that needs what 0.3.0 has (the functions on
/// arrays, BallVector, from_bounds, from_limbs of a set) writes
///
///     #include <kairn/version.hpp>
///     #if !defined(KAIRN_VERSION_AT_LEAST)
///     #error "this program needs Kairn 0.3.0 or later"
///     #elif !KAIRN_VERSION_AT_LEAST(0, 3, 0)
///     #error "this program needs Kairn 0.3.0 or later"
///     #endif
///
/// The test of defined() first, in a group of its own: a version older than 0.2.0 does not define
/// the macro, and an undefined function-like macro in an `#if` does not compile. KAIRN_VERSION,
/// which every version defines, can be compared directly: `#if KAIRN_VERSION >= 300`.
#define KAIRN_VERSION_AT_LEAST(major, minor, patch) \
    (KAIRN_VERSION >= ((major) * 10000 + (minor) * 100 + (patch)))
