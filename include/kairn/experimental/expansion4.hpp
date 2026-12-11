// EXPERIMENTAL, NOT VERIFIED: no bound stated in this file is proved. Kairn's rule is that every
// bound it ships is machine-checked; by the owner's decision recorded on 2026-12-11 (the decisions
// log, docs/developer/design/phase0/decisions.md) this header is an exception, shipped without
// proofs so that programs can use four limbs while the proofs are worked on. Its bounds: 8u^4 |x + y|
// for the sum and the difference and 256u^4 |x y| for the product are the constants that Zhang and
// Aiken's automatic search published for these networks (SC'25, FPANVerifier; without underflow,
// and for the product for another form of its network); the square has no published bound (Kairn
// claims the product's); the terms 5 eta (product) and 3 eta (square) are Kairn's. All are TESTED,
// NOT PROVED: the networks on 1.2e11 cases of formats of 2 to 6 bits and 1.3e8 of float and double
// (experiments/expansion4); the type by the tests of the label experimental, every operation
// against the exact result in integer arithmetic (2.2 million results in the quick tier, 21.6
// million in each of the full tier's four builds), and its kernels by the oracle. The largest errors
// seen: 2.0u^4 (sum), 11.0u^4 and 3.50 eta (product), 10.1u^4 and 2.00 eta (square). What protects
// a user meanwhile: this banner, the opt-in below and those tests, which are tests, not proofs. Its
// interface may change in any version, and the header goes away when the type moves into
// kairn/expansion.hpp with its proofs. A file that includes it defines KAIRN_EXPERIMENTAL_UNVERIFIED
// first, so that the choice is written in the program's code (docs/concepts/experimental.md).
#if !defined(KAIRN_EXPERIMENTAL_UNVERIFIED)
#error "kairn/experimental/expansion4.hpp is EXPERIMENTAL and NOT VERIFIED (no bound in it is proved): define KAIRN_EXPERIMENTAL_UNVERIFIED before including it to accept that (docs/concepts/experimental.md)"
#endif

/// @file
/// EXPERIMENTAL, NOT VERIFIED, opt-in: no bound stated here is proved (the banner above).
/// Expansion<T, 4>: a value stored as the unevaluated sum of four limbs of type T (float or double),
/// rounding to nearest, and its arithmetic, comparisons and conversions
/// (docs/concepts/experimental.md).
///
/// Every arithmetic operation forwards to one generated kernel (include/kairn/gen/scalar.hpp),
/// add_4_4, sub_4_4, mul_4_4 or sqr_4, whose claims are in gen/claims.json with the status
/// unverified, and then to the fix-up of the two-limb full kernels with three later limbs. The
/// marker kairn::unverified does not apply: the opt-in macro stands for it for the whole header, and
/// a marked four-limb operand does not compile. kairn::traits has nothing for four limbs, and the
/// other types of Kairn (Ball, Interval, the arrays, Packed) take one or two limbs only.
#pragma once

#include "../expansion.hpp"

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

// Whether the core's leading limb is finite: the test of the fix-up, as add_2_2_full's.
template <class T>
KAIRN_FORCEINLINE constexpr bool lead_finite(const Expansion<T, 4>& z) noexcept {
    return std::numeric_limits<T>::infinity() > gen::abs_bits(z.limb[0]);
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
    if (lead_finite(z)) [[likely]]
        return z;
    return fixup(T(x.limb[0] + y.limb[0]));
}
template <class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 4> sub(const Expansion<T, 4>& x, const Expansion<T, 4>& y) noexcept {
    check(x, y);
    Expansion<T, 4> z;
    gen::sub_4_4(x.limb[0], x.limb[1], x.limb[2], x.limb[3], y.limb[0], y.limb[1], y.limb[2], y.limb[3],
                 z.limb[0], z.limb[1], z.limb[2], z.limb[3]);
    if (lead_finite(z)) [[likely]]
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

}  // namespace detail::e4

/// EXPERIMENTAL, NOT VERIFIED (the banner of kairn/experimental/expansion4.hpp). Four limbs (a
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
/// finite core of its operation, then the fix-up of the two-limb full kernels. With w the result,
/// TESTED, NOT PROVED (u = 2^-p is the unit roundoff of T, 2^-53 for double and 2^-24 for float; eta
/// its smallest subnormal number, 2^-1074 and 2^-149):
/// - w is canonical;
/// - if w0 is finite and every operand is finite, w is normalized and within the bound quoted on
///   the operator: 8u^4 |x + y| for the sum and the difference, 256u^4 |x y| + 5 eta for the
///   product, 256u^4 x^2 + 3 eta for the square;
/// - if every operand is finite and w0 is not (an overflow), w is (+-inf, 0, 0, 0), with the sign of
///   T's operation on the leading limbs;
/// - if an operand is not finite, w is the canonical form of T's operation on the leading limbs.
///
/// The constants 8 and 256 are those Zhang and Aiken's automatic search published (SC'25,
/// FPANVerifier), without underflow; the terms in eta (eta/2 for each rounding of a product, as the
/// proved two-limb product has), and the square's constant, are Kairn's; what the tests saw is on
/// docs/concepts/experimental.md. With float limbs the bounds relative to the
/// result hold only where it is at least about 2^-30 (2^-810 for double): below, the later limbs
/// are subnormal and the term eta dominates.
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

    /// x + y (kernel add_4_4 and the fix-up). Core: normalized, |z - (x + y)| <= 8u^4 |x + y|
    /// (TESTED, NOT PROVED). Finite when |x| and |y| are at most 2^(e_max - 2) (tested); above,
    /// an intermediate step can overflow although x + y is finite, and the result is then infinite.
    friend KAIRN_FORCEINLINE constexpr Expansion operator+(const Expansion& x, const Expansion& y) noexcept {
        return detail::e4::add(x, y);
    }
    /// x - y (kernel sub_4_4, the sum with -y, and the fix-up): the bound of the sum.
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
    /// exact if sub_4_4's bound holds (TESTED, NOT PROVED); the comparison of T on the leading limbs
    /// when one is infinite or a NaN (false if either is a NaN).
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

}  // namespace kairn
KAIRN_GEN_POP_WARNINGS
