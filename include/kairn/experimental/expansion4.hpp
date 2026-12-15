// EXPERIMENTAL, PARTLY VERIFIED: the sum and the difference are proved; the product, the square and
// the operations written by hand in this file (floor, ceil, trunc, round, roundeven, min, max, <=>,
// sign, isfinite, isnan, isinf, signbit, ldexp, half, to_down, to_up, std::numeric_limits) are not.
// Kairn's rule is that every bound it ships is machine-checked; by the owner's decision recorded on
// 2026-12-11 (the decisions log, docs/developer/design/phase0/decisions.md) this header is an
// exception, shipped before all its proofs so that programs can use four limbs while the proofs are
// worked on. PROVED
// (proofs/theories/Add44.v and IeeeAdd44.v, from precision 18, which float's 24 and double's 53
// meet): the sum and the difference, the kernels add_4_4 and sub_4_4, |z - (x + y)| <= 16/(1 - 2u)
// u^4 |x + y| with z normalized, for normalized operands, gradual underflow included; in the IEEE
// model, a result whose four limbs are finite is that result. The constant is Kairn's (Zhang and
// Aiken's automatic search published 8u^4 for this network, SC'25, FPANVerifier, without
// underflow). The proofs rest on certificates checked by Rocq's virtual machine, which is therefore
// in their trusted base (the owner's decision of 2026-12-15; docs/getting-started/guarantees.md).
// NOT VERIFIED, TESTED: the product, mul_4_4, 256u^4 |x y| + 5 eta (the published constant, for
// another form of its network), and the square, sqr_4, 256u^4 x^2 + 3 eta (Kairn's; no published
// bound), on 1.2e11 cases of formats of 2 to 6 bits and 1.3e8 of float and double
// (experiments/expansion4), by the tests of the label experimental (every operation against the
// exact result in integer arithmetic) and by the oracle; the largest errors seen: 11.0u^4 and 3.50
// eta (product), 10.1u^4 and 2.00 eta (square). NOT VERIFIED, ARGUED AND TESTED: the operations
// written by hand (detail::e4 below), checked exhaustively in formats of 2 to 4 bits
// (experiments/expansion4/py/exact_ops.py) and against exact arithmetic in float and double. What
// protects a user of what is not proved meanwhile: this banner, the opt-in below and those tests,
// which are tests, not proofs. Its interface may change in any version, and the header goes away
// when the type moves into kairn/expansion.hpp with all its proofs. A file that includes it defines
// KAIRN_EXPERIMENTAL_UNVERIFIED first, so that the choice is written in the program's code
// (docs/concepts/experimental.md).
#if !defined(KAIRN_EXPERIMENTAL_UNVERIFIED)
#error "kairn/experimental/expansion4.hpp is EXPERIMENTAL and PARTLY VERIFIED (its product, its square and its operations written by hand are not proved): define KAIRN_EXPERIMENTAL_UNVERIFIED before including it to accept that (docs/concepts/experimental.md)"
#endif

/// @file
/// EXPERIMENTAL, PARTLY VERIFIED, opt-in: the sum and the difference are proved; the product, the
/// square and the operations written by hand are not (the banner above).
/// Expansion<T, 4>: a value stored as the unevaluated sum of four limbs of type T (float or double),
/// rounding to nearest, and its arithmetic, comparisons and conversions
/// (docs/concepts/experimental.md).
///
/// Every arithmetic operation forwards to one generated kernel (include/kairn/gen/scalar.hpp),
/// add_4_4, sub_4_4, mul_4_4 or sqr_4, whose claims are in gen/claims.json (add_4_4 and sub_4_4 with
/// the status proved, mul_4_4 and sqr_4 unverified), and then to the fix-up of the two-limb full
/// kernels with three later limbs. The
/// marker kairn::unverified does not apply: the opt-in macro stands for it for the whole header, and
/// a marked four-limb operand does not compile. kairn::traits has nothing for four limbs, and the
/// other types of Kairn (Ball, Interval, the arrays, Packed) take one or two limbs only.
///
/// The exact operations of one and two limbs, with the same names and meanings (floor, ceil,
/// trunc, round, roundeven, min, max, <=>, sign, isfinite, isnan, isinf, signbit, ldexp, half,
/// to_down, to_up, std::numeric_limits), are written by hand here, not generated (detail::e4 says
/// why): argued, and tested, not proved.
#pragma once

#include "../expansion.hpp"

#include <compare>
#include <limits>
#include <type_traits>

KAIRN_GEN_PUSH_WARNINGS
namespace kairn {

namespace detail::e4 {

// Whether a four-limb number is canonical: finite and normalized (each limb plus the next one,
// rounded to nearest, is the limb), an infinity followed by three zeros, or four NaN. Comparisons
// are written b > a, never a < b: see canonical of two limbs (expansion.hpp).
template <class T>
KAIRN_FORCEINLINE constexpr bool canonical(const Expansion<T, 4>& x) noexcept {
    const T x0 = x.limb[0], x1 = x.limb[1], x2 = x.limb[2], x3 = x.limb[3];
    if (finite(x0))
        return finite(x1) && finite(x2) && finite(x3) && x0 + x1 == x0 && x1 + x2 == x1 && x2 + x3 == x2;
    if (x0 == x0) return x1 == 0 && x2 == 0 && x3 == 0;  // an infinity, then zeros of either sign
    return x1 != x1 && x2 != x2 && x3 != x3;             // four NaN
}

// The checks of KAIRN_CHECKS, once per operation, as for two limbs (expansion.hpp, check): the
// environment, then canonical operands.
template <class... X>
KAIRN_FORCEINLINE constexpr void check([[maybe_unused]] const X&... x) noexcept {
#if KAIRN_CHECKS
    if (check_environment() && !(canonical(x) && ...))
        fail("an operand", "is not a canonical four-limb number (finite and normalized, (+-inf, 0, 0, 0) or "
                           "four NaN), so no guarantee applies to the result");
#endif
}

// The number with the given limbs, as they are.
template <class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 4> of(T x0, T x1, T x2, T x3) noexcept {
    Expansion<T, 4> z;
    z.limb[0] = x0;
    z.limb[1] = x1;
    z.limb[2] = x2;
    z.limb[3] = x3;
    return z;
}

// a, exactly: (a, 0, 0, 0) with a guarded (the kernel make_2 of two limbs, whose second limb is 0,
// or a NaN for a NaN), so that a value the program computed as a product cannot be fused into the
// sums of the kernel that receives it (rule R3).
template <class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 4> make(T a) noexcept {
    T h = 0, l = 0;
    gen::make_2(a, h, l);
    return of(h, l, l, l);
}

// Whether the core's leading limb is finite: the test of the fix-up of the product and the square,
// as add_2_2_full's.
template <class T>
KAIRN_FORCEINLINE constexpr bool lead_finite(const Expansion<T, 4>& z) noexcept {
    return std::numeric_limits<T>::infinity() > gen::abs_bits(z.limb[0]);
}
// Whether the core's four limbs are finite: the test of the fix-up of the sum and the difference.
// Their IEEE-model theorems (proofs/theories/IeeeAdd44.v) say that a result whose four limbs are
// finite is the result of the real model, so within the proved bound; a finite leading limb alone
// does not say it (an overflow in an error term can leave z0 finite and make a later limb infinite).
template <class T>
KAIRN_FORCEINLINE constexpr bool all_finite(const Expansion<T, 4>& z) noexcept {
    constexpr T inf = std::numeric_limits<T>::infinity();
    return inf > gen::abs_bits(z.limb[0]) && inf > gen::abs_bits(z.limb[1]) && inf > gen::abs_bits(z.limb[2]) &&
           inf > gen::abs_bits(z.limb[3]);
}
// The fix-up of IEEE-like results (milestone1.md), with three later limbs, where the core's leading
// limb is not finite: t, the operation of T on the leading limbs, times +inf (+-inf with the sign
// of t, or a NaN when t is zero or a NaN), followed by zeros (NaN after a NaN). The selection of
// add_2_2_full, whose r0 = times_inf(t) is exact.
template <class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 4> fixup(T t) noexcept {
    const T r0 = std::is_constant_evaluated() ? gen::times_inf_ce(t) : t * std::numeric_limits<T>::infinity();
    const T r1 = r0 == r0 ? T(0) : r0;
    return of(r0, r1, r1, r1);
}

template <class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 4> add(const Expansion<T, 4>& x, const Expansion<T, 4>& y) noexcept {
    check(x, y);
    Expansion<T, 4> z;
    gen::add_4_4(x.limb[0], x.limb[1], x.limb[2], x.limb[3], y.limb[0], y.limb[1], y.limb[2], y.limb[3],
                 z.limb[0], z.limb[1], z.limb[2], z.limb[3]);
    if (all_finite(z)) [[likely]]
        return z;
    return fixup(T(x.limb[0] + y.limb[0]));
}
template <class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 4> sub(const Expansion<T, 4>& x, const Expansion<T, 4>& y) noexcept {
    check(x, y);
    Expansion<T, 4> z;
    gen::sub_4_4(x.limb[0], x.limb[1], x.limb[2], x.limb[3], y.limb[0], y.limb[1], y.limb[2], y.limb[3],
                 z.limb[0], z.limb[1], z.limb[2], z.limb[3]);
    if (all_finite(z)) [[likely]]
        return z;
    return fixup(T(x.limb[0] - y.limb[0]));
}
template <class T>
KAIRN_FORCEINLINE Expansion<T, 4> mul(const Expansion<T, 4>& x, const Expansion<T, 4>& y) noexcept {
    check(x, y);
    Expansion<T, 4> z;
    gen::mul_4_4(x.limb[0], x.limb[1], x.limb[2], x.limb[3], y.limb[0], y.limb[1], y.limb[2], y.limb[3],
                 z.limb[0], z.limb[1], z.limb[2], z.limb[3]);
    if (lead_finite(z)) [[likely]]
        return z;
    // The product of the leading limbs as the kernels compute one, prod(a, b) = fma(a, b, 0) (rule
    // R1).
    return fixup(gen::fma_rn(x.limb[0], y.limb[0], T(0)));
}
template <class T>
KAIRN_FORCEINLINE Expansion<T, 4> sqr(const Expansion<T, 4>& x) noexcept {
    check(x);
    Expansion<T, 4> z;
    gen::sqr_4(x.limb[0], x.limb[1], x.limb[2], x.limb[3], z.limb[0], z.limb[1], z.limb[2], z.limb[3]);
    if (lead_finite(z)) [[likely]]
        return z;
    return fixup(gen::fma_rn(x.limb[0], x.limb[0], T(0)));
}

// The leading limb of x - y, for the comparisons of finite operands: of the same sign as x - y, and
// zero exactly when x == y (from the claim of sub_4_4, whose bound is below |x - y|, and the
// invariant); +-inf when x - y overflows.
template <class T>
KAIRN_FORCEINLINE constexpr T difference_lead(const Expansion<T, 4>& x, const Expansion<T, 4>& y) noexcept {
    return sub(x, y).limb[0];
}
// x < y, x <= y and x == y: the comparisons of T on the leading limbs when one is not finite (an
// infinity compares as T's does, a NaN is unordered), otherwise the sign of the difference.
template <class T>
KAIRN_FORCEINLINE constexpr bool lt(const Expansion<T, 4>& x, const Expansion<T, 4>& y) noexcept {
    if (!(finite(x.limb[0]) && finite(y.limb[0]))) return y.limb[0] > x.limb[0];
    return T(0) > difference_lead(x, y);
}
template <class T>
KAIRN_FORCEINLINE constexpr bool le(const Expansion<T, 4>& x, const Expansion<T, 4>& y) noexcept {
    if (!(finite(x.limb[0]) && finite(y.limb[0]))) return y.limb[0] >= x.limb[0];
    return T(0) >= difference_lead(x, y);
}
template <class T>
KAIRN_FORCEINLINE constexpr bool eq(const Expansion<T, 4>& x, const Expansion<T, 4>& y) noexcept {
    if (!(finite(x.limb[0]) && finite(y.limb[0]))) return x.limb[0] == y.limb[0];
    return difference_lead(x, y) == T(0);
}

// The exact operations, EXPERIMENTAL, NOT VERIFIED: written by hand, argued here and tested
// (tests/experimental/check.cpp), not proved. None is a generated kernel: the claims language
// states the value of a result (represents, canonical) for one and two limbs only (the IEEE
// vocabulary has canonical_2 and xval_2, nothing for four limbs), so an exact four-limb result
// cannot be claimed there.

// The checks of KAIRN_CHECKS for an operation that does not round, as check_exact of two limbs
// (expansion.hpp): the environment without the rounding mode, then canonical operands when the
// mode is to nearest, since the test of canonical rounds.
template <class... X>
KAIRN_FORCEINLINE constexpr void check_exact([[maybe_unused]] const X&... x) noexcept {
#if KAIRN_CHECKS
    if (check_environment_except_rounding() && rounding_to_nearest() && !(canonical(x) && ...))
        fail("an operand", "is not a canonical four-limb number (finite and normalized, (+-inf, 0, 0, 0) or "
                           "four NaN), so no guarantee applies to the result");
#endif
}

// The renormalization of quad-double arithmetic (Hida, Li and Bailey, "Algorithms for quad-double
// precision floating point arithmetic", ARITH 15, 2001, the renormalization of four terms; after
// Priest, "Algorithms for arbitrary precision floating point arithmetic", ARITH 10, 1991): a pass
// from the last limb up, then one from the leading limb down that skips the zeros. Each step is
// TwoSum (Knuth), where the paper has Fast2Sum, so that each step is exact whatever the order of
// its operands' magnitudes: the result's value is c0 + c1 + c2 + c3 exactly, unless a sum
// overflows. That it is normalized is not proved: it was checked, for the inputs of this header
// (a normalized number with one limb rounded to an integer and the later limbs zero, and the limbs
// of a normalized number each scaled by a power of two and rounded), on every normalized number of
// formats of 2 to 4 bits (experiments/expansion4/py/exact_ops.py), and is tested in float and
// double.
template <class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 4> renormalize(T c0, T c1, T c2, T c3) noexcept {
    T s = T(0), e = T(0);
    gen::two_sum(c2, c3, s, e);
    c3 = e;
    gen::two_sum(c1, s, s, e);
    c2 = e;
    gen::two_sum(c0, s, s, e);
    c0 = s;
    c1 = e;
    T z0 = c0, z1 = c1, z2 = T(0), z3 = T(0);
    if (z1 != T(0)) {
        gen::two_sum(z1, c2, s, e);
        z1 = s;
        z2 = e;
        if (z2 != T(0)) {
            gen::two_sum(z2, c3, s, e);
            z2 = s;
            z3 = e;
        } else {
            gen::two_sum(z1, c3, s, e);
            z1 = s;
            z2 = e;
        }
    } else {
        gen::two_sum(z0, c2, s, e);
        z0 = s;
        z1 = e;
        if (z1 != T(0)) {
            gen::two_sum(z1, c3, s, e);
            z1 = s;
            z2 = e;
        } else {
            gen::two_sum(z0, c3, s, e);
            z0 = s;
            z1 = e;
        }
    }
    return of(z0, z1, z2, z3);
}

// The one-limb roundings to an integer of expansion.hpp, on a limb (each exact for every number of
// T).
template <class T>
KAIRN_FORCEINLINE constexpr T floor_limb(T a) noexcept {
    return detail::floor(Expansion<T, 1>(a)).limb[0];
}
template <class T>
KAIRN_FORCEINLINE constexpr T ceil_limb(T a) noexcept {
    return detail::ceil(Expansion<T, 1>(a)).limb[0];
}
template <class T>
KAIRN_FORCEINLINE constexpr T round_even_limb(T a) noexcept {
    return detail::round_even(Expansion<T, 1>(a)).limb[0];
}
template <class T>
KAIRN_FORCEINLINE constexpr bool integer_limb(T a) noexcept {
    return floor_limb(a) == a;
}

enum class Rounding { floor, ceil, trunc, even, away };

// x rounded to an integer, exactly: the method of the two-limb kernels (floor_2 and the others),
// limb by limb from the leading one. Let x_i be the first limb that is not an integer (if none, x
// is one). The tail after it, x_(i+1) + ..., is below a gap of x_i in magnitude, and x_i is at
// least a gap from every integer (and, when it is not a half-integer, from every half-integer), so
// the integer the rounding gives is x_0 + ... + x_(i-1) plus the rounding of x_i, except at a
// half-integer x_i, which the sign of the tail decides: the sign of x_(i+1), since a normalized
// number whose limb is zero has every later limb zero. A tail of zero leaves a tie: away from zero
// takes the sign of x, which is that of x_0; to even takes the even of the two integers, which is
// the rounding to even of x_i, since every limb before a half-integer limb is an even integer (its
// gap is at least 2, or it is 1 and x_(i-1) + x_i is a tie, which rounds to the even limb). The
// limbs (x_0, ..., x_(i-1), r, 0, ...) then hold the result exactly and the renormalization above
// makes them normalized. Argued, and checked on every normalized number of formats of 2 to 4 bits
// (experiments/expansion4/py/exact_ops.py); not proved.
//
// It cannot overflow for float and double: r differs from x_i by less than 1 and |x_i| < 2^(p-1),
// so a carry into x_(i-1) needs |x_(i-1)| below about 2^(2p), into x_(i-2) below about 2^(3p+1),
// and into x_0 below about 2^(4p+2), far below the largest number of T when e_max > 4p + 3
// (checked below). In formats with e_max <= 4p + 3 (none of float and double) the integer next to
// the largest four-limb number can be out of range.
template <Rounding R, class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 4> to_integer(const Expansion<T, 4>& x) noexcept {
    static_assert(std::numeric_limits<T>::max_exponent > 4 * std::numeric_limits<T>::digits + 3,
                  "the roundings to an integer of four limbs are argued for formats with e_max > 4p + 3");
    check(x);
    const T x0 = x.limb[0];
    if (!finite(x0)) return x;  // an infinity or a NaN, as it is
    T c[4] = {x.limb[0], x.limb[1], x.limb[2], x.limb[3]};
    int i = 0;
    while (i < 4 && integer_limb(c[i])) ++i;
    if (i == 4) return x;  // every limb an integer: x is one
    const T a = c[i];
    const T next = i < 3 ? c[i + 1] : T(0);
    T r = a;
    if constexpr (R == Rounding::floor) {
        r = floor_limb(a);
    } else if constexpr (R == Rounding::ceil) {
        r = ceil_limb(a);
    } else if constexpr (R == Rounding::trunc) {
        r = x0 > T(0) ? floor_limb(a) : ceil_limb(a);  // x0 is not zero: a limb is not
    } else {
        // a + a is exact (|a| < 2^(p - 1)); a half-integer is a non-integer a with a + a an integer,
        // and then a + 1/2 and a - 1/2 are integers of at most 2^(p - 1) in magnitude, exact.
        if (!integer_limb(T(a + a))) {
            r = round_even_limb(a);
        } else if (next > T(0)) {
            r = T(a + T(0.5));
        } else if (T(0) > next) {
            r = T(a - T(0.5));
        } else if constexpr (R == Rounding::even) {
            r = round_even_limb(a);
        } else {
            r = x0 > T(0) ? T(a + T(0.5)) : T(a - T(0.5));
        }
    }
    c[i] = r;
    for (int j = i + 1; j < 4; ++j) c[j] = T(0);
    return renormalize(c[0], c[1], c[2], c[3]);
}

// IEEE 754's minimum and maximum: a NaN when either operand is one, otherwise the smaller (larger)
// operand as it is, x when they are equal; the comparison is lt above.
template <class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 4>(min)(const Expansion<T, 4>& x, const Expansion<T, 4>& y) noexcept {
    check(x, y);
    if (x.limb[0] != x.limb[0]) return x;
    if (y.limb[0] != y.limb[0]) return y;
    return lt(y, x) ? y : x;
}
template <class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 4>(max)(const Expansion<T, 4>& x, const Expansion<T, 4>& y) noexcept {
    check(x, y);
    if (x.limb[0] != x.limb[0]) return x;
    if (y.limb[0] != y.limb[0]) return y;
    return lt(x, y) ? y : x;
}

// The order of x and y from one difference, as lt and eq read it: the leading limbs when one is not
// finite, otherwise the leading limb of x - y against zero.
template <class T>
KAIRN_FORCEINLINE constexpr std::partial_ordering order(const Expansion<T, 4>& x, const Expansion<T, 4>& y) noexcept {
    T a = x.limb[0], b = y.limb[0];
    if (finite(a) && finite(b)) {
        a = difference_lead(x, y);
        b = T(0);
    }
    if (b > a) return std::partial_ordering::less;
    if (a > b) return std::partial_ordering::greater;
    if (a == b) return std::partial_ordering::equivalent;
    return std::partial_ordering::unordered;
}

// The sign of the value from the leading limb: a normalized number is zero exactly when its
// leading limb is (x0 = RN(x0 + x1) = 0 forces x1 = 0, and so on), and otherwise the later limbs
// sum to less than |x0| in magnitude; (+-inf, 0, 0, 0) has the sign of its infinity, and a NaN
// compares false both ways.
template <class T>
KAIRN_FORCEINLINE constexpr int sign(const Expansion<T, 4>& x) noexcept {
    check_exact(x);
    return int(x.limb[0] > T(0)) - int(T(0) > x.limb[0]);
}

// The leading pair (x0, x1): a canonical two-limb number when x is a canonical four-limb one.
template <class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 2> lead_pair(const Expansion<T, 4>& x) noexcept {
    Expansion<T, 2> z;
    z.limb[0] = x.limb[0];
    z.limb[1] = x.limb[1];
    return z;
}
// The largest (smallest) T not below (above) x: that of the leading pair, by the two-limb
// to_down (to_up) of expansion.hpp. x lies strictly between x0 and its neighbour on the side of
// x1, or is x0 when x1 is zero, as (x0, x1) does: |x2 + x3| is below |x1| 2^(1 - p), while x0 + x1
// is at most half a gap from x0 (argued, and checked on every normalized number of formats of 2 to
// 4 bits).
template <class T>
KAIRN_FORCEINLINE constexpr T to_down(const Expansion<T, 4>& x) noexcept {
    check_exact(x);
    return detail::to_down(lead_pair(x));
}
template <class T>
KAIRN_FORCEINLINE constexpr T to_up(const Expansion<T, 4>& x) noexcept {
    check_exact(x);
    return detail::to_up(lead_pair(x));
}

// x 2^n: each limb scaled by the one-limb ldexp of expansion.hpp (RN(x_k 2^n), in steps beyond the
// powers of two of T), then renormalized. Scaling up, each product is exact until the leading one
// overflows, and the limbs stay normalized (the renormalization leaves a normalized number as it
// is). Scaling down, a limb that falls below the normal range is rounded (by at most eta/2), and
// then the next limb is at most eta/4 and is rounded to zero or by less; the error is below
// (3/4 + 2^-p) eta, and a rounded limb can make a tie with an odd limb before it, which the
// renormalization repairs (argued, and checked on every normalized number of formats of 2 to 4 bits
// for every n down to below the range).
//
// Each scaled limb is guarded (make, the guard of the constructors, rule R3) before the
// renormalization uses it: the one-limb ldexp is a plain product, which the compiler may fuse into
// the first sum that reads it (GCC does at -O3 with FMA), and TwoSum on an operand it never rounded
// is no longer exact. The tests found it so: a subnormal limb halved at a tie, unguarded, gave a
// result that was not normalized.
template <class T>
KAIRN_FORCEINLINE constexpr T scaled_limb(T a, int n) noexcept {
    return make(detail::ldexp(Expansion<T, 1>(a), n).limb[0]).limb[0];
}
template <class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 4> ldexp(const Expansion<T, 4>& x, int n) noexcept {
    check(x);
    if (!finite(x.limb[0])) return x;  // an infinity or a NaN, as it is
    const T z0 = scaled_limb(x.limb[0], n);
    if (!finite(z0)) return of(z0, T(0), T(0), T(0));  // the leading limb overflows
    return renormalize(z0, scaled_limb(x.limb[1], n), scaled_limb(x.limb[2], n), scaled_limb(x.limb[3], n));
}

}  // namespace detail::e4

/// EXPERIMENTAL, PARTLY VERIFIED: the sum and the difference are proved, the product and the square
/// are not (the banner of kairn/experimental/expansion4.hpp). Four limbs (a
/// "quad-double" number): the value is limb[0] + limb[1] + limb[2] + limb[3], exactly, and each limb
/// is at most half a unit in the last place of the limb before it. With double limbs that is about
/// 212 bits of precision for values above about 2^-810, and with float limbs 96 bits above about
/// 2^-30, fewer below (the later limbs fall into the subnormal range).
///
/// The invariant (normalized): x_i == x_i + x_{i+1} in floating point, for i = 0, 1, 2. A number is
/// canonical when it is finite and normalized, or (+inf, 0, 0, 0), (-inf, 0, 0, 0), or four NaN.
/// Constructors and operators return canonical numbers; operators require canonical operands
/// (checked when KAIRN_CHECKS is 1). Unlike one or two limbs, a value can have more than one
/// normalized form (1 + u + u^2 is (1, u, u^2, 0) and (1 + 2u, -u + u^2, 0, 0), with u = 2^-p), so
/// the limbs of equal values may differ: the comparisons compare values, never limbs.
///
/// Arithmetic (+, -, *, kairn::square) is IEEE-like, as two limbs' is: each operator calls the
/// finite core of its operation, then the fix-up of the two-limb full kernels. With w the result
/// (u = 2^-p is the unit roundoff of T, 2^-53 for double and 2^-24 for float; eta its smallest
/// subnormal number, 2^-1074 and 2^-149):
/// - the sum and the difference, PROVED (proofs/theories/Add44.v, IeeeAdd44.v): if every operand is
///   finite and the four limbs of the core's result are finite, w is that result, normalized and
///   within 16/(1 - 2u) u^4 |x + y| of x + y (of x - y for the difference), gradual underflow
///   included; otherwise w is the fix-up below (the test is on the four limbs, see all_finite);
/// - the product and the square, TESTED, NOT PROVED: if w0 is finite and every operand is finite, w
///   is normalized and within 256u^4 |x y| + 5 eta (product), 256u^4 x^2 + 3 eta (square);
/// - w is canonical (for the product and the square: tested);
/// - if every operand is finite and the core's result is not (an overflow), w is (+-inf, 0, 0, 0),
///   with the sign of T's operation on the leading limbs;
/// - if an operand is not finite, w is the canonical form of T's operation on the leading limbs.
///
/// The constant 16/(1 - 2u) of the sum is Kairn's, with its proof (Zhang and Aiken's automatic search
/// published 8 for the same network, SC'25, FPANVerifier, without underflow; the tests saw at most
/// 2.0u^4). The constant 256 of the product is theirs; the terms in eta (eta/2 for each rounding of
/// a product, as the proved two-limb product has), and the square's constant, are Kairn's; what the
/// tests saw is on docs/concepts/experimental.md. With float limbs the bounds of the product and the
/// square relative to the result hold only where it is at least about 2^-30 (2^-810 for double):
/// below, the later limbs are subnormal and the term eta dominates.
///
/// A value of type T that the program passes in (to a constructor, to from_limbs, or as an operand
/// of an operator with a four-limb number, which converts it) passes through a guard, as for two
/// limbs. Limbs written directly into `limb` are not guarded.
template <class T>
struct Expansion<T, 4> {
    static_assert(detail::limb<T>, "Expansion<T, k>: the limb type T is float or double");

    /// The limbs, most significant first. Written directly, a limb must not be a product the
    /// compiler can see being computed (see Expansion<T, 2>), and the four must be canonical.
    // Zeros written out, not empty braces: see Expansion<T, 1>.
    T limb[4] = {T(0), T(0), T(0), T(0)};

    /// Zero.
    constexpr Expansion() noexcept = default;
    /// a, exactly: (a, 0, 0, 0), with a guarded and a -0 made +0; for an infinite a, (a, 0, 0, 0);
    /// for a NaN, four NaN. Implicit, so that T operands convert in the operators.
    constexpr Expansion(T a) noexcept : Expansion(detail::e4::make<T>(a)) {}
    /// a, exactly, from the limb of a one-limb number (as from T).
    constexpr Expansion(const Expansion<T, 1>& a) noexcept : Expansion(detail::e4::make<T>(a.limb[0])) {}
    /// x, exactly: (x0, x1, 0, 0); (+-inf, 0) gives (+-inf, 0, 0, 0) and (NaN, NaN) four NaN. x must
    /// be canonical; its limbs are not guarded again.
    constexpr Expansion(const Expansion<T, 2>& x) noexcept
        : Expansion(detail::e4::of<T>(x.limb[0], x.limb[1], x.limb[1] == x.limb[1] ? T(0) : x.limb[1],
                                      x.limb[1] == x.limb[1] ? T(0) : x.limb[1])) {}

    /// The number with the limbs limbs[0] to limbs[3], each guarded. They must form a canonical
    /// number; the result has the same limbs (a zero may change sign). Checked when KAIRN_CHECKS is
    /// 1, after the environment as for an operation; then limbs that are not canonical fail a
    /// constant expression, or print a message and call std::abort(). Not checked otherwise.
    static constexpr Expansion from_limbs(const T* limbs) noexcept {
        const Expansion z = from_limbs_unchecked(limbs);
#if KAIRN_CHECKS
        if (detail::check_environment() && !detail::e4::canonical(z))
            detail::fail("from_limbs", "the limbs are not a canonical four-limb number (finite and normalized, "
                                       "an infinity and three zeros, or four NaN)");
#endif
        return z;
    }
    /// The number with these four limbs, each guarded, without the check.
    static constexpr Expansion from_limbs_unchecked(const T* limbs) noexcept {
        return detail::e4::of<T>(detail::e4::make<T>(limbs[0]).limb[0], detail::e4::make<T>(limbs[1]).limb[0],
                                 detail::e4::make<T>(limbs[2]).limb[0], detail::e4::make<T>(limbs[3]).limb[0]);
    }

    /// x as two limbs: the two-limb sum (x0, x1) + (x2, x3), by the proved add_2_2_full (each pair of
    /// a normalized four-limb number is a normalized pair), within 3u^2/(1 - 4u) |x| of x. An
    /// infinity or a NaN gives the canonical two-limb one. Explicit: it rounds.
    explicit constexpr operator Expansion<T, 2>() const noexcept {
        detail::e4::check(*this);
        Expansion<T, 2> z;
        gen::add_2_2_full(limb[0], limb[1], limb[2], limb[3], z.limb[0], z.limb[1]);
        return z;
    }
    /// x as one limb: the leading limb, a faithful rounding of x. It is x rounded to nearest except
    /// when limb[0] + limb[1] is exactly halfway between two numbers of T and limb[2] lies on the far
    /// side of limb[1] from limb[0] (then it is the other of the two). Explicit: it rounds.
    explicit constexpr operator Expansion<T, 1>() const noexcept { return Expansion<T, 1>(limb[0]); }

    /// x + y (kernel add_4_4 and the fix-up). Core: normalized, |z - (x + y)| <= 16/(1 - 2u) u^4
    /// |x + y| (PROVED, when its four limbs are finite). Finite when the leading limbs x0 and y0 are
    /// at most 2^(e_max - 1) in magnitude, a quarter of the overflow threshold, 2^1022 for double
    /// (PROVED); above, an intermediate step can overflow although x + y is finite, and the result
    /// is then infinite, never a wrong finite value.
    friend KAIRN_FORCEINLINE constexpr Expansion operator+(const Expansion& x, const Expansion& y) noexcept {
        return detail::e4::add(x, y);
    }
    /// x - y (kernel sub_4_4, the sum with -y, and the fix-up): the bound of the sum (PROVED).
    friend KAIRN_FORCEINLINE constexpr Expansion operator-(const Expansion& x, const Expansion& y) noexcept {
        return detail::e4::sub(x, y);
    }
    /// x * y (kernel mul_4_4 and the fix-up). Core: normalized, |z - x y| <= 256u^4 |x y| + 5 eta
    /// (TESTED, NOT PROVED). Finite when |x y| is at most 2^(e_max - 1) (tested).
    friend KAIRN_FORCEINLINE Expansion operator*(const Expansion& x, const Expansion& y) noexcept {
        return detail::e4::mul(x, y);
    }
    /// x = x + y.
    friend KAIRN_FORCEINLINE constexpr Expansion& operator+=(Expansion& x, const Expansion& y) noexcept {
        return x = detail::e4::add(x, y);
    }
    /// x = x - y.
    friend KAIRN_FORCEINLINE constexpr Expansion& operator-=(Expansion& x, const Expansion& y) noexcept {
        return x = detail::e4::sub(x, y);
    }
    /// x = x * y.
    friend KAIRN_FORCEINLINE Expansion& operator*=(Expansion& x, const Expansion& y) noexcept {
        return x = detail::e4::mul(x, y);
    }
    /// -x, exactly: each limb negated.
    /// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
    friend KAIRN_FORCEINLINE constexpr Expansion operator-(const Expansion& x) noexcept {
        return detail::e4::of<T>(-x.limb[0], -x.limb[1], -x.limb[2], -x.limb[3]);
    }
    /// Whether x < y: the sign of x - y (the leading limb of sub_4_4's result, after the fix-up),
    /// exact when the four limbs of that result are finite, by sub_4_4's proved bound; the
    /// comparison of T on the leading limbs when one is infinite or a NaN (false if either is a NaN).
    friend KAIRN_FORCEINLINE constexpr bool operator<(const Expansion& x, const Expansion& y) noexcept {
        return detail::e4::lt(x, y);
    }
    /// Whether x > y, as x < y.
    friend KAIRN_FORCEINLINE constexpr bool operator>(const Expansion& x, const Expansion& y) noexcept {
        return detail::e4::lt(y, x);
    }
    /// Whether x <= y, as x < y.
    friend KAIRN_FORCEINLINE constexpr bool operator<=(const Expansion& x, const Expansion& y) noexcept {
        return detail::e4::le(x, y);
    }
    /// Whether x >= y, as x < y.
    friend KAIRN_FORCEINLINE constexpr bool operator>=(const Expansion& x, const Expansion& y) noexcept {
        return detail::e4::le(y, x);
    }
    /// Whether x == y in value, as x < y: two forms of the same value are equal (+0 equals -0).
    /// False if either is a NaN.
    friend KAIRN_FORCEINLINE constexpr bool operator==(const Expansion& x, const Expansion& y) noexcept {
        return detail::e4::eq(x, y);
    }
    /// Whether x != y in value. True if either is a NaN.
    friend KAIRN_FORCEINLINE constexpr bool operator!=(const Expansion& x, const Expansion& y) noexcept {
        return !detail::e4::eq(x, y);
    }
    /// EXPERIMENTAL, NOT VERIFIED. The order of x and y in value: less, greater or equivalent from
    /// the sign of the leading limb of x - y, as x < y reads it (exact if the difference's bound
    /// holds: TESTED, NOT PROVED), and unordered when either is a NaN. On an infinity, the order of
    /// T on the leading limbs. One subtraction; the tests check that it agrees with <, > and ==.
    /// Rounds inside (the subtraction): preceded by the debug build's check of the rounding mode.
    friend KAIRN_FORCEINLINE constexpr std::partial_ordering operator<=>(const Expansion& x,
                                                                         const Expansion& y) noexcept {
        return detail::e4::order(x, y);
    }
};

/// x * x (kernel sqr_4 and the fix-up), EXPERIMENTAL. Core: normalized, |z - x^2| <= 256u^4 x^2 +
/// 3 eta (TESTED, NOT PROVED, and with no published bound: Kairn claims the product's constant).
/// Finite when x^2 is at most 2^(e_max - 1) (tested). About three quarters of the operations of
/// x * x.
template <class T>
KAIRN_FORCEINLINE Expansion<T, 4> square(const Expansion<T, 4>& x) noexcept {
    return detail::e4::sqr(x);
}

/// |x|, exactly: -x when the leading limb is negative, which for a normalized number is when the
/// number is; x otherwise (a NaN stays a NaN).
/// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
template <class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 4> abs(const Expansion<T, 4>& x) noexcept {
    return T(0) > x.limb[0] ? -x : x;
}

/// Whether x is normalized: every limb finite and each limb plus the next one, rounded to nearest,
/// equal to the limb. Three additions, so it assumes the default floating-point environment.
template <class T>
KAIRN_FORCEINLINE constexpr bool is_normalized(const Expansion<T, 4>& x) noexcept {
    detail::check_environment();
    return detail::finite(x.limb[0]) && detail::finite(x.limb[1]) && detail::finite(x.limb[2]) &&
           detail::finite(x.limb[3]) && x.limb[0] + x.limb[1] == x.limb[0] && x.limb[1] + x.limb[2] == x.limb[1] &&
           x.limb[2] + x.limb[3] == x.limb[2];
}

// The exact operations of one and two limbs (expansion.hpp), for four limbs. EXPERIMENTAL, NOT
// VERIFIED: each is written by hand in this header (detail::e4 says why no generated kernel can
// state their results), argued there and tested against exact arithmetic in float and double
// (tests/experimental/check.cpp); none is proved. Each requires a canonical operand, as the
// operators do (checked when KAIRN_CHECKS is 1).

/// EXPERIMENTAL, NOT VERIFIED. Whether x is finite: its leading limb is (a canonical number is
/// finite exactly when its leading limb is). A test of the bit pattern; does not round.
template <class T>
KAIRN_FORCEINLINE constexpr bool isfinite(const Expansion<T, 4>& x) noexcept {
    return detail::finite(x.limb[0]);
}
/// EXPERIMENTAL, NOT VERIFIED. Whether x is a NaN: its leading limb is one, which for a canonical
/// number means four NaN. Does not round.
template <class T>
KAIRN_FORCEINLINE constexpr bool isnan(const Expansion<T, 4>& x) noexcept {
    return x.limb[0] != x.limb[0];
}
/// EXPERIMENTAL, NOT VERIFIED. Whether x is an infinity: its leading limb is one, which for a
/// canonical number means (+-inf, 0, 0, 0). Does not round.
template <class T>
KAIRN_FORCEINLINE constexpr bool isinf(const Expansion<T, 4>& x) noexcept {
    return !detail::finite(x.limb[0]) && x.limb[0] == x.limb[0];
}
/// EXPERIMENTAL, NOT VERIFIED. The sign bit of the leading limb: for a canonical number that is
/// not a zero or a NaN, whether the value is negative. The sign of a zero or a NaN is not specified
/// (an operation may return either), as for two limbs. A test of the bit pattern; does not round.
template <class T>
KAIRN_FORCEINLINE constexpr bool signbit(const Expansion<T, 4>& x) noexcept {
    return detail::sign_bit(x.limb[0]);
}
/// EXPERIMENTAL, NOT VERIFIED. -1, 0 or +1: the sign of the value, 0 for a zero and for a NaN,
/// from the leading limb (a normalized number is zero exactly when its leading limb is, and
/// otherwise has its sign). The sign of a zero is not reported. Does not round.
template <class T>
KAIRN_FORCEINLINE constexpr int sign(const Expansion<T, 4>& x) noexcept {
    return detail::e4::sign(x);
}

/// EXPERIMENTAL, NOT VERIFIED. The largest integer not above x, exactly, as a canonical four-limb
/// number: the limbs up to the first that is not an integer, that limb rounded, the rest zero,
/// then renormalized (the method of the two-limb roundings; the renormalization of Hida, Li and
/// Bailey, ARITH 15, 2001). An infinity, and a NaN, come out as they are; the sign of a zero
/// result is not specified. Argued for formats with e_max > 4p + 3 (float and double) and tested,
/// not proved. Rounds inside: preceded by the debug build's check of the rounding mode.
template <class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 4> floor(const Expansion<T, 4>& x) noexcept {
    return detail::e4::to_integer<detail::e4::Rounding::floor>(x);
}
/// EXPERIMENTAL, NOT VERIFIED. The smallest integer not below x, exactly, as floor.
template <class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 4> ceil(const Expansion<T, 4>& x) noexcept {
    return detail::e4::to_integer<detail::e4::Rounding::ceil>(x);
}
/// EXPERIMENTAL, NOT VERIFIED. x rounded to an integer toward zero, exactly, as floor.
template <class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 4> trunc(const Expansion<T, 4>& x) noexcept {
    return detail::e4::to_integer<detail::e4::Rounding::trunc>(x);
}
/// EXPERIMENTAL, NOT VERIFIED. The integer nearest x, ties away from zero (as std::round),
/// exactly, as floor: at a half-integer limb the sign of the next limb decides, and a tie of the
/// whole value goes away from zero.
template <class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 4> round(const Expansion<T, 4>& x) noexcept {
    return detail::e4::to_integer<detail::e4::Rounding::away>(x);
}
/// EXPERIMENTAL, NOT VERIFIED. The integer nearest x, ties to even (as C23 roundeven), exactly, as
/// floor: a tie of the whole value goes to the even integer.
template <class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 4> roundeven(const Expansion<T, 4>& x) noexcept {
    return detail::e4::to_integer<detail::e4::Rounding::even>(x);
}

/// EXPERIMENTAL, NOT VERIFIED. The smaller of x and y, IEEE 754's minimum: a NaN when either is a
/// NaN, otherwise the smaller operand as it is, x when they are equal in value (so either form of
/// a value with two forms, and either zero). Exact: no limb is computed. The choice is the
/// comparison y < x, the sign of a difference (TESTED, NOT PROVED). Rounds inside (the
/// subtraction): preceded by the debug build's check of the rounding mode. Declared in parentheses,
/// as those of one and two limbs, so that a platform's macros min and max leave the header alone; a
/// program that has them calls (kairn::min)(x, y).
template <class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 4>(min)(const Expansion<T, 4>& x, const Expansion<T, 4>& y) noexcept {
    return (detail::e4::min)(x, y);
}
/// EXPERIMENTAL, NOT VERIFIED. The larger of x and y, IEEE 754's maximum, as min.
template <class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 4>(max)(const Expansion<T, 4>& x, const Expansion<T, 4>& y) noexcept {
    return (detail::e4::max)(x, y);
}

/// EXPERIMENTAL, NOT VERIFIED. x times 2^n, for every n: each limb times 2^n rounded to nearest
/// (the steps of the one-limb ldexp beyond the powers of two of T), then renormalized as floor's
/// result. Normalized, with |z - 2^n x| < eta (exactly 2^n x when no limb's product falls below
/// the normal range, for instance for every n >= 0 while the result is finite); finite when
/// |2^n x| is at most Omega, the largest finite T. Above Omega the leading limb overflows and the
/// result is (+-inf, 0, 0, 0), although a value up to std::numeric_limits<Expansion<T, 4>>::max()
/// has a four-limb form. An infinity, and a NaN, come out as they are. Argued and tested, not
/// proved. Rounds inside: preceded by the debug build's check of the rounding mode.
template <class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 4> ldexp(const Expansion<T, 4>& x, int n) noexcept {
    return detail::e4::ldexp(x, n);
}
/// EXPERIMENTAL, NOT VERIFIED. x / 2: ldexp(x, -1).
template <class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 4> half(const Expansion<T, 4>& x) noexcept {
    return detail::e4::ldexp(x, -1);
}

/// EXPERIMENTAL, NOT VERIFIED. The largest T not above x: that of the leading pair (x0, x1), by
/// the two-limb to_down (x0, or the number of T below it when x1 < 0); -inf when x is below -Omega.
/// The infinity itself for (+-inf, 0, 0, 0), a NaN for four NaN. Argued and tested, not proved.
/// Does not round.
template <class T>
KAIRN_FORCEINLINE constexpr T to_down(const Expansion<T, 4>& x) noexcept {
    return detail::e4::to_down(x);
}
/// EXPERIMENTAL, NOT VERIFIED. The smallest T not below x, as to_down: +inf when x is above Omega.
template <class T>
KAIRN_FORCEINLINE constexpr T to_up(const Expansion<T, 4>& x) noexcept {
    return detail::e4::to_up(x);
}

}  // namespace kairn

/// EXPERIMENTAL, NOT VERIFIED. The properties of a four-limb number, a canonical (x0, x1, x2, x3),
/// for T float or double (p = 24 or 53, e_max = 128 or 1024), as those of two limbs at the end of
/// kairn/expansion.hpp. Written by hand, from the definition of a normalized four-limb number (each
/// limb x_i = RN(x_i + x_(i+1))): no kernel, and no statement is about them.
///
/// - digits: 4p (212 for double, 96 for float). Every integer m with 2^(4p-1) <= |m| < 2^(4p),
///   times a power of two 2^e >= eta, up to max(), is the value of a normalized four-limb number:
///   checked exhaustively in formats of 2 to 5 bits, up to max() in those of 2 to 4
///   (experiments/expansion4/py/exact_ops.py), argued and not proved for 24 and 53. The plain
///   greedy split (x0 = RN(m 2^e), then the same on the remainder) can fail: a later limb can round
///   up to a tie with an odd limb before it; another split then works. Precision depends on
///   magnitude: below min(), fewer bits.
/// - min_exponent: that of T plus 3p, so that min() = 2^(min_exponent - 1) is 2^-863 for double
///   and 2^-54 for float, the smallest power of two at whose magnitude every 4p-bit number has its
///   last bit at least eta. The arithmetic's relative bounds hold only from about 2^-810 (2^-30 for
///   float) up (the banner): min() is about the representation, not the operations.
/// - min_exponent10: the least n with 10^n >= min(): -259 for double, -16 for float.
/// - max(): the largest finite four-limb number, (Omega, h1, h2, h3) with h1 = 2^(e_max - p - 1) -
///   2^(e_max - 2p - 1), h2 = 2^(e_max - 2p - 2) - 2^(e_max - 3p - 2), h3 = 2^(e_max - 3p - 3) -
///   2^(e_max - 4p - 3): each limb the largest number of T below half a gap of the limb before
///   (half a gap would be a tie, and each limb is odd). (Omega, 2^970 - 2^917, 2^916 - 2^863,
///   2^862 - 2^809) for double; (Omega, 2^103 - 2^79, 2^78 - 2^54, 2^53 - 2^29) for float. Checked
///   to be the largest normalized number by exhaustive search in formats of 2 to 5 bits; argued for
///   24 and 53. max() exceeds Omega: ldexp and the operators may overflow on values between them.
/// - max_exponent and max_exponent10: those of T (max() < 2^e_max).
/// - epsilon(): 2^(1 - digits), 2u^4, the gap above 1 at 4p bits. The four-limb numbers have no
///   fixed gap: the next one above 1 is (1, eta, 0, 0).
/// - round_error(): 128, in units of epsilon(): the largest relative bound of the operators, 256u^4
///   for the product and the square, which is TESTED, NOT PROVED (the banner); round_style is
///   round_indeterminate. This constant cannot be stated with the confidence of the two-limb one,
///   whose bounds are proved.
/// - has_denorm and has_denorm_loss, deprecated in C++23, are not given.
template <class T>
class std::numeric_limits<kairn::Expansion<T, 4>> {
    using L = std::numeric_limits<T>;
    using E = kairn::Expansion<T, 4>;
    static constexpr int p = L::digits;
    static constexpr int e_max = L::max_exponent;
    static constexpr T pow2(int n) noexcept { return kairn::detail::pow2<T>(n); }

public:
    static constexpr bool is_specialized = true;  ///< true.
    static constexpr int digits = 4 * L::digits;  ///< 4p: 212 for double, 96 for float.
    static constexpr int digits10 = (digits - 1) * 30103 / 100000;  ///< floor((digits - 1) log10 2): 63, 28.
    static constexpr int max_digits10 = 2 + digits * 30103 / 100000;  ///< ceil(1 + digits log10 2): 65, 30.
    static constexpr bool is_signed = true;  ///< true.
    static constexpr bool is_integer = false;  ///< false.
    static constexpr bool is_exact = false;  ///< false.
    static constexpr int radix = 2;  ///< 2.
    static constexpr int min_exponent = L::min_exponent + 3 * L::digits;  ///< -862 for double, -53 for float.
    static constexpr int min_exponent10 = sizeof(T) == 8 ? -259 : -16;  ///< The least n with 10^n >= min(): -259, -16.
    static constexpr int max_exponent = L::max_exponent;  ///< That of T: 1024, 128.
    static constexpr int max_exponent10 = L::max_exponent10;  ///< That of T: 308, 38.
    static constexpr bool has_infinity = true;  ///< true: (+inf, 0, 0, 0).
    static constexpr bool has_quiet_NaN = true;  ///< true: four NaN.
    static constexpr bool has_signaling_NaN = false;  ///< false: no operation is said to keep one.
    static constexpr bool is_iec559 = false;  ///< false.
    static constexpr bool is_bounded = true;  ///< true.
    static constexpr bool is_modulo = false;  ///< false.
    static constexpr bool traps = false;  ///< false.
    static constexpr bool tinyness_before = L::tinyness_before;  ///< That of T.
    static constexpr std::float_round_style round_style = std::round_indeterminate;  ///< Not one rounding.
    /// 2^(min_exponent - 1): 2^-863 for double, 2^-54 for float.
    static constexpr E(min)() noexcept { return kairn::detail::e4::of(pow2(min_exponent - 1), T(0), T(0), T(0)); }
    /// (Omega, h1, h2, h3), above.
    static constexpr E(max)() noexcept {
        return kairn::detail::e4::of((L::max)(), T(pow2(e_max - p - 1) - pow2(e_max - 2 * p - 1)),
                                     T(pow2(e_max - 2 * p - 2) - pow2(e_max - 3 * p - 2)),
                                     T(pow2(e_max - 3 * p - 3) - pow2(e_max - 4 * p - 3)));
    }
    /// -max().
    static constexpr E lowest() noexcept {
        const E m = (max)();
        return kairn::detail::e4::of(-m.limb[0], -m.limb[1], -m.limb[2], -m.limb[3]);
    }
    /// 2^(1 - digits) = 2u^4.
    static constexpr E epsilon() noexcept { return kairn::detail::e4::of(pow2(1 - digits), T(0), T(0), T(0)); }
    /// 128, in units of epsilon() (from a bound that is TESTED, NOT PROVED).
    static constexpr E round_error() noexcept { return kairn::detail::e4::of(T(128), T(0), T(0), T(0)); }
    /// (+inf, 0, 0, 0).
    static constexpr E infinity() noexcept { return kairn::detail::e4::of(L::infinity(), T(0), T(0), T(0)); }
    /// Four NaN.
    static constexpr E quiet_NaN() noexcept {
        return kairn::detail::e4::of(L::quiet_NaN(), L::quiet_NaN(), L::quiet_NaN(), L::quiet_NaN());
    }
    /// Four NaN, quiet (has_signaling_NaN is false).
    static constexpr E signaling_NaN() noexcept { return quiet_NaN(); }
    /// (eta, 0, 0, 0).
    static constexpr E denorm_min() noexcept { return kairn::detail::e4::of(L::denorm_min(), T(0), T(0), T(0)); }
};
KAIRN_GEN_POP_WARNINGS
