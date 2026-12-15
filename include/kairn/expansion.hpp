/// @file
/// Expansion<T, 1> and Expansion<T, 2>: a value stored as the unevaluated sum of one or two limbs
/// of type T (float or double), and their operations.
///
/// Every operation forwards to one generated kernel (include/kairn/gen/scalar.hpp) whose claims
/// are in gen/claims.json; the comment of each operation names it. An operation whose kernel is
/// proved compiles as written; any other needs the kairn::unverified marker on one operand
/// (config.hpp). Which kernels are proved is read from include/kairn/gen/bounds.hpp, never written
/// here, so an operation loses the need for the marker when its proof is checked and the
/// generator is rerun. Each operation is gated on the kernel it calls, and the mixed forms (a
/// two-limb number with a limb or a one-limb number) are exact matches, so that an operation
/// whose kernel is not proved can never compile through a conversion to another kernel.
///
/// The arithmetic of two limbs returns IEEE-like results (decision D5): the operators call the
/// full kernels of docs/developer/design/milestone1.md ("IEEE-like results"), each a finite core
/// followed by a fix-up, so that every result is canonical, as T's results are. kairn::finite::
/// has the same operations on the cores alone, for code that knows its values stay finite.
#pragma once

#include "config.hpp"
#include "environment.hpp"
#include "gen/bounds.hpp"
#include "gen/scalar.hpp"

#include <bit>
#include <compare>
#include <cstdint>
#include <limits>
#include <type_traits>

KAIRN_GEN_PUSH_WARNINGS
namespace kairn {

/// A k-number: the value limb[0] + ... + limb[K - 1], exactly, with limbs of type T (float or
/// double), most significant first. Defined for K = 1 and K = 2; K = 4 is the experimental,
/// unproved specialization of kairn/experimental/expansion4.hpp, which this header does not include.
///
/// A one-limb number is any value of T. A two-limb number is *canonical* when it is finite and
/// normalized (each limb equal to the sum of itself and the next one rounded to nearest:
/// x0 + x1 == x0 in floating point), or (+inf, 0), (-inf, 0), or (NaN, NaN). Every constructor
/// and every operator returns canonical numbers, and requires canonical operands. See
/// docs/developer/design/phase0/numbers.md and docs/developer/design/milestone1.md.
template <class T, int K>
struct Expansion;

template <class T, int K>
class Ball;

template <class T, int K>
class Interval;

namespace detail {

template <class X>
struct is_ball_t : std::false_type {};
template <class T, int K>
struct is_ball_t<Ball<T, K>> : std::true_type {};
template <class X>
struct is_ball_t<Unverified<X>> : is_ball_t<X> {};
/// Whether X is a Ball, marked or not.
template <class X>
concept ball = is_ball_t<std::remove_cvref_t<X>>::value;

template <class X>
struct is_interval_t : std::false_type {};
template <class T, int K>
struct is_interval_t<Interval<T, K>> : std::true_type {};
template <class X>
struct is_interval_t<Unverified<X>> : is_interval_t<X> {};
/// Whether X is an Interval, marked or not.
template <class X>
concept interval = is_interval_t<std::remove_cvref_t<X>>::value;
/// Whether X is a set, a Ball or an Interval, marked or not: the operators of numbers with a marked
/// operand leave these to the operators of their own headers.
template <class X>
concept enclosure = ball<X> || interval<X>;

/// Whether the limb x is finite, from its bit pattern (std::isfinite is not constexpr in C++20).
template <limb T>
KAIRN_FORCEINLINE constexpr bool finite(T x) noexcept {
    if constexpr (sizeof(T) == 8) {
        return (std::bit_cast<std::uint64_t>(x) & 0x7ff0000000000000u) != 0x7ff0000000000000u;
    } else {
        return (std::bit_cast<std::uint32_t>(x) & 0x7f800000u) != 0x7f800000u;
    }
}

// The exponents of the powers of two that are numbers of T: from that of the smallest subnormal
// (-1074 for double, -149 for float) to that of the largest power (1023, 127).
template <limb T>
inline constexpr int pow2_min = std::numeric_limits<T>::min_exponent - std::numeric_limits<T>::digits;
template <limb T>
inline constexpr int pow2_max = std::numeric_limits<T>::max_exponent - 1;

/// 2^n, for n from pow2_min<T> to pow2_max<T>, built from its bit pattern.
template <limb T>
KAIRN_FORCEINLINE constexpr T pow2(int n) noexcept {
    if constexpr (sizeof(T) == 8) {
        if (n >= -1022) return std::bit_cast<T>(std::uint64_t(n + 1023) << 52);
        return std::bit_cast<T>(std::uint64_t{1} << (n + 1074));
    } else {
        if (n >= -126) return std::bit_cast<T>(std::uint32_t(n + 127) << 23);
        return std::bit_cast<T>(std::uint32_t{1} << (n + 149));
    }
}

// Whether a two-limb number is canonical: finite and normalized, an infinity followed by a zero,
// or two NaN. Comparisons are written b > a and b >= a, never a < b or a <= b: one compiler's
// constant evaluator takes a < b for true when an operand is a NaN.
template <class T>
KAIRN_FORCEINLINE constexpr bool canonical(const Expansion<T, 2>& x) noexcept {
    const T x0 = x.limb[0], x1 = x.limb[1];
    if (finite(x0)) return finite(x1) && x0 + x1 == x0;
    if (x0 == x0) return x1 == 0;  // an infinity, then a zero of either sign
    return x1 != x1;               // two NaN
}
// Whether a two-limb number is admissible for the finite cores (kairn::finite::): normalized, or
// with a leading limb that is not finite (what a core may return after an overflow).
template <class T>
KAIRN_FORCEINLINE constexpr bool core_admissible(const Expansion<T, 2>& x) noexcept {
    return !finite(x.limb[0]) || (finite(x.limb[1]) && x.limb[0] + x.limb[1] == x.limb[0]);
}

template <limb T>
KAIRN_FORCEINLINE constexpr bool admissible(T) noexcept {
    return true;
}
template <class T>
KAIRN_FORCEINLINE constexpr bool admissible(const Expansion<T, 1>&) noexcept {
    return true;
}
template <class T>
KAIRN_FORCEINLINE constexpr bool admissible(const Expansion<T, 2>& x) noexcept {
    return canonical(x);
}

// The checks of KAIRN_CHECKS, once per operation: the environment, then canonical operands, which
// are not checked when the environment is not the default one and KAIRN_ENVIRONMENT_FAILURE
// returned (check_environment).
template <class... X>
KAIRN_FORCEINLINE constexpr void check([[maybe_unused]] const X&... x) noexcept {
#if KAIRN_CHECKS
    if (check_environment() && !(admissible(x) && ...))
        fail("an operand", "is not canonical (finite with x0 + x1 == x0, (+-inf, 0) or (NaN, NaN)), so no "
                           "guarantee applies to the result");
#endif
}
// The same for the finite cores, which accept what they may return themselves.
template <class T>
KAIRN_FORCEINLINE constexpr void check_core([[maybe_unused]] const Expansion<T, 2>& x) noexcept {
#if KAIRN_CHECKS
    if (check_environment() && !core_admissible(x))
        fail("an operand", "is not normalized (x0 + x1 is not x0), so no guarantee applies to the result");
#endif
}
template <class T>
KAIRN_FORCEINLINE constexpr void check_core(const Expansion<T, 2>& x, const Expansion<T, 2>& y) noexcept {
    check_core(x);
    check_core(y);
}
// The same for a function that does not round (config.hpp, KAIRN_CHECKS): the environment without
// the rounding mode, which cannot change its result; then canonical operands, when the rounding
// mode is to nearest only, since that test rounds.
template <class... X>
KAIRN_FORCEINLINE constexpr void check_exact([[maybe_unused]] const X&... x) noexcept {
#if KAIRN_CHECKS
    if (check_environment_except_rounding() && rounding_to_nearest() && !(admissible(x) && ...))
        fail("an operand", "is not canonical (finite with x0 + x1 == x0, (+-inf, 0) or (NaN, NaN)), so no "
                           "guarantee applies to the result");
#endif
}

// The operations, without their markers and constraints. Each calls one kernel; the public
// operators and functions below choose which may be called without kairn::unverified.

// k = 1: one IEEE 754 operation each. Under KAIRN_K1_CONTRACT Clang may fuse a product with a sum
// that uses it, as it does for plain T (config.hpp).
template <class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 1> add(Expansion<T, 1> x, Expansion<T, 1> y) noexcept {
    KAIRN_DETAIL_K1_CONTRACT
    check(x, y);
    return Expansion<T, 1>(x.limb[0] + y.limb[0]);
}
template <class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 1> add(Expansion<T, 1> x, std::type_identity_t<T> a) noexcept {
    return add(x, Expansion<T, 1>(a));
}
template <class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 1> add(std::type_identity_t<T> a, Expansion<T, 1> y) noexcept {
    return add(Expansion<T, 1>(a), y);
}
template <class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 1> sub(Expansion<T, 1> x, Expansion<T, 1> y) noexcept {
    KAIRN_DETAIL_K1_CONTRACT
    check(x, y);
    return Expansion<T, 1>(x.limb[0] - y.limb[0]);
}
template <class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 1> sub(Expansion<T, 1> x, std::type_identity_t<T> a) noexcept {
    return sub(x, Expansion<T, 1>(a));
}
template <class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 1> sub(std::type_identity_t<T> a, Expansion<T, 1> y) noexcept {
    return sub(Expansion<T, 1>(a), y);
}
template <class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 1> mul(Expansion<T, 1> x, Expansion<T, 1> y) noexcept {
    KAIRN_DETAIL_K1_CONTRACT
    check(x, y);
    return Expansion<T, 1>(x.limb[0] * y.limb[0]);
}
template <class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 1> mul(Expansion<T, 1> x, std::type_identity_t<T> a) noexcept {
    return mul(x, Expansion<T, 1>(a));
}
template <class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 1> mul(std::type_identity_t<T> a, Expansion<T, 1> y) noexcept {
    return mul(Expansion<T, 1>(a), y);
}
template <class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 1> neg(Expansion<T, 1> x) noexcept {
    check_exact(x);
    return Expansion<T, 1>(-x.limb[0]);
}
template <class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 1> abs(Expansion<T, 1> x) noexcept {
    check_exact(x);
    return Expansion<T, 1>(gen::abs_bits(x.limb[0]));
}
template <class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 1> add_fast(Expansion<T, 1> x, Expansion<T, 1> y) noexcept {
    return add(x, y);
}
// a 2^n, rounded once. Beyond the powers of two of T, in steps: up, by 2^pow2_max as often as
// needed, then the rest (three steps above 2 pow2_max), each exact until one overflows; down, by
// 2^(n - pow2_min) and then by 2^pow2_min, where the first step is exact unless its result is
// subnormal, and then the second rounds it to zero, as one step would. Beyond the clamps every
// nonzero finite a overflows, or rounds to zero. This composition is written by hand: argued here
// and tested through the oracle, not machine-checked (deviation 17 of
// docs/developer/design/phase0/decisions.md).
template <class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 1> ldexp(Expansion<T, 1> x, int n) noexcept {
    KAIRN_DETAIL_K1_CONTRACT
    check(x);
    constexpr int lo = pow2_min<T>, hi = pow2_max<T>;
    constexpr int up = hi + 1 - lo, down = lo - hi - 2;
    T a = x.limb[0];
    if (n > up) n = up;
    if (down > n) n = down;
    if (lo > n) {
        a = a * pow2<T>(n - lo);
        n = lo;
    }
    while (n > hi) {
        a = a * pow2<T>(hi);
        n -= hi;
    }
    return Expansion<T, 1>(a * pow2<T>(n));
}
template <class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 1> half(Expansion<T, 1> x) noexcept {
    KAIRN_DETAIL_K1_CONTRACT
    check(x);
    return Expansion<T, 1>(x.limb[0] * T(0.5));
}
// b > a and b >= a, not a < b and a <= b: see canonical().
template <class T>
KAIRN_FORCEINLINE constexpr bool lt(Expansion<T, 1> x, Expansion<T, 1> y) noexcept {
    check_exact(x, y);
    return y.limb[0] > x.limb[0];
}
template <class T>
KAIRN_FORCEINLINE constexpr bool le(Expansion<T, 1> x, Expansion<T, 1> y) noexcept {
    check_exact(x, y);
    return y.limb[0] >= x.limb[0];
}
template <class T>
KAIRN_FORCEINLINE constexpr bool eq(Expansion<T, 1> x, Expansion<T, 1> y) noexcept {
    check_exact(x, y);
    return x.limb[0] == y.limb[0];
}
template <class T>
KAIRN_FORCEINLINE constexpr T to_nearest(Expansion<T, 1> x) noexcept {
    check_exact(x);
    return x.limb[0];
}
template <class T>
KAIRN_FORCEINLINE constexpr T to_down(Expansion<T, 1> x) noexcept {
    check_exact(x);
    return x.limb[0];
}
template <class T>
KAIRN_FORCEINLINE constexpr T to_up(Expansion<T, 1> x) noexcept {
    check_exact(x);
    return x.limb[0];
}
template <class T>
KAIRN_FORCEINLINE constexpr T abs_upper(Expansion<T, 1> x) noexcept {
    check_exact(x);
    return gen::abs_bits(x.limb[0]);
}

// k = 2, construction: the constructor kernels guard the limbs they are given (rule R3), so that
// no limb of a number is a product the compiler can still fuse into the next operation.
template <class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 2> make(std::type_identity_t<T> a) noexcept {
    Expansion<T, 2> x;
    gen::make_2(a, x.limb[0], x.limb[1]);
    return x;
}
template <class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 2> make_limbs(std::type_identity_t<T> h, std::type_identity_t<T> l) noexcept {
    Expansion<T, 2> x;
    gen::make_2_limbs(h, l, x.limb[0], x.limb[1]);
    return x;
}

// k = 2, arithmetic: the full kernels. The one-limb operand of a sum or a difference is guarded
// by the kernel (add_2_1 guards it in its first line; sub_2_1 and sub_1_2 pass it to add_2_1);
// that of a product too (mul_2_1_full_entry guards it in mul_2_1_entry): it is a factor of fused
// operations, and a compiler that sees x0 to be 1 would fuse a product of the program into one.
template <class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 2> add(Expansion<T, 2> x, Expansion<T, 2> y) noexcept {
    check(x, y);
    Expansion<T, 2> w;
    gen::add_2_2_full(x.limb[0], x.limb[1], y.limb[0], y.limb[1], w.limb[0], w.limb[1]);
    return w;
}
template <class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 2> add(Expansion<T, 2> x, std::type_identity_t<T> a) noexcept {
    check(x);
    Expansion<T, 2> w;
    gen::add_2_1_full(x.limb[0], x.limb[1], a, w.limb[0], w.limb[1]);
    return w;
}
template <class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 2> add(std::type_identity_t<T> a, Expansion<T, 2> y) noexcept {
    return add(y, a);
}
template <class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 2> add(Expansion<T, 2> x, Expansion<T, 1> y) noexcept {
    return add(x, y.limb[0]);
}
template <class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 2> add(Expansion<T, 1> x, Expansion<T, 2> y) noexcept {
    return add(y, x.limb[0]);
}
template <class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 2> sub(Expansion<T, 2> x, Expansion<T, 2> y) noexcept {
    check(x, y);
    Expansion<T, 2> w;
    gen::sub_2_2_full(x.limb[0], x.limb[1], y.limb[0], y.limb[1], w.limb[0], w.limb[1]);
    return w;
}
template <class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 2> sub(Expansion<T, 2> x, std::type_identity_t<T> a) noexcept {
    check(x);
    Expansion<T, 2> w;
    gen::sub_2_1_full(x.limb[0], x.limb[1], a, w.limb[0], w.limb[1]);
    return w;
}
template <class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 2> sub(std::type_identity_t<T> a, Expansion<T, 2> y) noexcept {
    check(y);
    Expansion<T, 2> w;
    gen::sub_1_2_full(a, y.limb[0], y.limb[1], w.limb[0], w.limb[1]);
    return w;
}
template <class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 2> sub(Expansion<T, 2> x, Expansion<T, 1> y) noexcept {
    return sub(x, y.limb[0]);
}
template <class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 2> sub(Expansion<T, 1> x, Expansion<T, 2> y) noexcept {
    return sub(x.limb[0], y);
}
// Not constexpr: the products have fused operations and no constant-evaluation variant yet.
template <class T>
KAIRN_FORCEINLINE Expansion<T, 2> mul(Expansion<T, 2> x, Expansion<T, 2> y) noexcept {
    check(x, y);
    Expansion<T, 2> w;
    gen::mul_2_2_full(x.limb[0], x.limb[1], y.limb[0], y.limb[1], w.limb[0], w.limb[1]);
    return w;
}
// The square: of one limb the product x * x (mul_1_1), of two the kernel sqr_2_full.
template <class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 1> square(Expansion<T, 1> x) noexcept {
    return mul(x, x);
}
template <class T>
KAIRN_FORCEINLINE Expansion<T, 2> square(Expansion<T, 2> x) noexcept {
    check(x);
    Expansion<T, 2> w;
    gen::sqr_2_full(x.limb[0], x.limb[1], w.limb[0], w.limb[1]);
    return w;
}
template <class T>
KAIRN_FORCEINLINE Expansion<T, 2> mul(Expansion<T, 2> x, std::type_identity_t<T> a) noexcept {
    check(x);
    Expansion<T, 2> w;
    gen::mul_2_1_full_entry(x.limb[0], x.limb[1], a, w.limb[0], w.limb[1]);
    return w;
}
template <class T>
KAIRN_FORCEINLINE Expansion<T, 2> mul(std::type_identity_t<T> a, Expansion<T, 2> y) noexcept {
    return mul(y, a);
}
template <class T>
KAIRN_FORCEINLINE Expansion<T, 2> mul(Expansion<T, 2> x, Expansion<T, 1> y) noexcept {
    return mul(x, y.limb[0]);
}
template <class T>
KAIRN_FORCEINLINE Expansion<T, 2> mul(Expansion<T, 1> x, Expansion<T, 2> y) noexcept {
    return mul(y, x.limb[0]);
}
// The quotients and the square root (docs/developer/design/divsqrt.md). Not constexpr: the kernels
// divide, take a square root and have fused operations, with no constant-evaluation variant. The
// divisor a of x / a needs no guard where it divides (no operation fuses a quotient), but it is a
// factor of the product inside the kernel: div_2_1_full_entry guards it, in div_2_1_entry; the
// numerator a of a / y is subtracted from, and div_1_2_full guards it, in div_1_2.
template <class T>
KAIRN_FORCEINLINE Expansion<T, 2> div(Expansion<T, 2> x, Expansion<T, 2> y) noexcept {
    check(x, y);
    Expansion<T, 2> w;
    gen::div_2_2_full(x.limb[0], x.limb[1], y.limb[0], y.limb[1], w.limb[0], w.limb[1]);
    return w;
}
template <class T>
KAIRN_FORCEINLINE Expansion<T, 2> div(Expansion<T, 2> x, std::type_identity_t<T> a) noexcept {
    check(x);
    Expansion<T, 2> w;
    gen::div_2_1_full_entry(x.limb[0], x.limb[1], a, w.limb[0], w.limb[1]);
    return w;
}
template <class T>
KAIRN_FORCEINLINE Expansion<T, 2> div(std::type_identity_t<T> a, Expansion<T, 2> y) noexcept {
    check(y);
    Expansion<T, 2> w;
    gen::div_1_2_full(a, y.limb[0], y.limb[1], w.limb[0], w.limb[1]);
    return w;
}
template <class T>
KAIRN_FORCEINLINE Expansion<T, 2> div(Expansion<T, 2> x, Expansion<T, 1> y) noexcept {
    return div(x, y.limb[0]);
}
template <class T>
KAIRN_FORCEINLINE Expansion<T, 2> div(Expansion<T, 1> x, Expansion<T, 2> y) noexcept {
    return div(x.limb[0], y);
}
// 1 / x: a / x with a = 1 (div_1_2_full).
template <class T>
KAIRN_FORCEINLINE Expansion<T, 2> recip(Expansion<T, 2> x) noexcept {
    return div(T(1), x);
}
template <class T>
KAIRN_FORCEINLINE Expansion<T, 2> sqrt(Expansion<T, 2> x) noexcept {
    check(x);
    Expansion<T, 2> w;
    gen::sqrt_2_full(x.limb[0], x.limb[1], w.limb[0], w.limb[1]);
    return w;
}
template <class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 2> neg(Expansion<T, 2> x) noexcept {
    check_exact(x);
    Expansion<T, 2> z;
    gen::neg_2(x.limb[0], x.limb[1], z.limb[0], z.limb[1]);
    return z;
}
template <class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 2> abs(Expansion<T, 2> x) noexcept {
    check_exact(x);
    Expansion<T, 2> z;
    gen::abs_2(x.limb[0], x.limb[1], z.limb[0], z.limb[1]);
    return z;
}
template <class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 2> add_fast(Expansion<T, 2> x, Expansion<T, 2> y) noexcept {
    check(x, y);
    Expansion<T, 2> w;
    gen::add_fast_2_2_full(x.limb[0], x.limb[1], y.limb[0], y.limb[1], w.limb[0], w.limb[1]);
    return w;
}

// x 2^n through mul_pow2_2_full (Full) or the core mul_pow2_2, whose scalar must be a power of two
// of T. Beyond the powers of T, in steps. This composition is written by hand, so no generated
// statement is about it: what it returns is argued in milestone1.md, "Scaling beyond the powers
// of two of the format", and tested through the oracle, not machine-checked.
// - up: by 2^pow2_max as often as needed, then the rest. Scaling up is exact until it overflows,
//   and an infinity stays one, so only the last step decides, as one step would. Above
//   n = pow2_max + 1 - pow2_min (2098 for double) every nonzero finite x overflows, so n stops
//   there; up to it, three steps may be needed (two reach only 2^(2 pow2_max)).
// - down: by 2^(n - pow2_min), then by 2^pow2_min. A limb that the first step leaves normal is
//   scaled exactly; one it makes subnormal (it may lose bits there) is then below 2^pow2_min times
//   the smallest normal number, and the second step rounds it to zero. So the second step rounds
//   each limb at most once, by at most half a subnormal step, and the bound of one step, eta,
//   still holds. Below
//   n = pow2_min - pow2_max - 2 (-2099 for double) every finite x rounds to zero, so n stops there.
// constexpr: both kernels compute only opaque products (the rule of the product) and the fix-up's
// times_inf, which constant evaluation computes otherwise with the same values
// (architecture.md, "The rule of the product"), and the steps are integer bookkeeping.
template <bool Full, class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 2> scale2(Expansion<T, 2> x, T c) noexcept {
    Expansion<T, 2> z;
    if constexpr (Full) {
        gen::mul_pow2_2_full(x.limb[0], x.limb[1], c, z.limb[0], z.limb[1]);
    } else {
        gen::mul_pow2_2(x.limb[0], x.limb[1], c, z.limb[0], z.limb[1]);
    }
    return z;
}
template <bool Full, class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 2> ldexp_steps(Expansion<T, 2> x, int n) noexcept {
    constexpr int lo = pow2_min<T>, hi = pow2_max<T>;
    constexpr int up = hi + 1 - lo, down = lo - hi - 2;
    if (n > up) n = up;
    if (down > n) n = down;
    if (lo > n) {
        x = scale2<Full>(x, pow2<T>(n - lo));
        n = lo;
    }
    while (n > hi) {
        x = scale2<Full>(x, pow2<T>(hi));
        n -= hi;
    }
    return scale2<Full>(x, pow2<T>(n));
}
template <class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 2> ldexp(Expansion<T, 2> x, int n) noexcept {
    check(x);
    return ldexp_steps<true>(x, n);
}
template <class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 2> half(Expansion<T, 2> x) noexcept {
    check(x);
    return scale2<true>(x, T(0.5));
}

// k = 2, comparisons and conversions: kernels that need no fix-up.
#define KAIRN_DETAIL_K2_COMPARE(NAME)                                                                    \
    template <class T>                                                                                   \
    KAIRN_FORCEINLINE constexpr bool NAME(Expansion<T, 2> x, Expansion<T, 2> y) noexcept {               \
        check_exact(x, y);                                                                               \
        bool m = false;                                                                                  \
        gen::NAME##_2_2(x.limb[0], x.limb[1], y.limb[0], y.limb[1], m);                                  \
        return m;                                                                                        \
    }                                                                                                    \
    template <class T>                                                                                   \
    KAIRN_FORCEINLINE constexpr bool NAME(Expansion<T, 2> x, std::type_identity_t<T> a) noexcept {       \
        check_exact(x);                                                                                  \
        bool m = false; /* a is only compared: no guard */                                               \
        gen::NAME##_2_1(x.limb[0], x.limb[1], a, m);                                                     \
        return m;                                                                                        \
    }                                                                                                    \
    template <class T>                                                                                   \
    KAIRN_FORCEINLINE constexpr bool NAME(Expansion<T, 2> x, Expansion<T, 1> y) noexcept {               \
        return NAME(x, y.limb[0]);                                                                       \
    }
KAIRN_DETAIL_K2_COMPARE(lt)
KAIRN_DETAIL_K2_COMPARE(le)
KAIRN_DETAIL_K2_COMPARE(eq)
#undef KAIRN_DETAIL_K2_COMPARE
template <class T>
KAIRN_FORCEINLINE constexpr bool lt(std::type_identity_t<T> a, Expansion<T, 2> y) noexcept {
    check_exact(y);
    bool m = false;
    gen::lt_1_2(a, y.limb[0], y.limb[1], m);
    return m;
}
template <class T>
KAIRN_FORCEINLINE constexpr bool le(std::type_identity_t<T> a, Expansion<T, 2> y) noexcept {
    check_exact(y);
    bool m = false;
    gen::le_1_2(a, y.limb[0], y.limb[1], m);
    return m;
}
template <class T>
KAIRN_FORCEINLINE constexpr bool eq(std::type_identity_t<T> a, Expansion<T, 2> y) noexcept {
    return eq(y, a);
}
template <class T>
KAIRN_FORCEINLINE constexpr bool lt(Expansion<T, 1> x, Expansion<T, 2> y) noexcept {
    return lt(x.limb[0], y);
}
template <class T>
KAIRN_FORCEINLINE constexpr bool le(Expansion<T, 1> x, Expansion<T, 2> y) noexcept {
    return le(x.limb[0], y);
}
template <class T>
KAIRN_FORCEINLINE constexpr bool eq(Expansion<T, 1> x, Expansion<T, 2> y) noexcept {
    return eq(y, x.limb[0]);
}
template <class T>
KAIRN_FORCEINLINE constexpr T to_nearest(Expansion<T, 2> x) noexcept {
    check_exact(x);
    T t = T(0);
    gen::to_nearest_2(x.limb[0], x.limb[1], t);
    return t;
}
template <class T>
KAIRN_FORCEINLINE constexpr T to_down(Expansion<T, 2> x) noexcept {
    check_exact(x);
    T t = T(0);
    gen::to_down_2(x.limb[0], x.limb[1], t);
    return t;
}
template <class T>
KAIRN_FORCEINLINE constexpr T to_up(Expansion<T, 2> x) noexcept {
    check_exact(x);
    T t = T(0);
    gen::to_up_2(x.limb[0], x.limb[1], t);
    return t;
}
template <class T>
KAIRN_FORCEINLINE constexpr T abs_upper(Expansion<T, 2> x) noexcept {
    check_exact(x);
    T t = T(0);
    gen::abs_upper_2(x.limb[0], x.limb[1], t);
    return t;
}

// The exact operations (kernels floor_1 ... max_2_2): the roundings to an integer, which round
// inside (a sum with 2^(p-1) rounded to nearest, so the debug build checks the rounding mode
// first), and IEEE 754's minimum and maximum, which only compare and select.
#define KAIRN_DETAIL_INTEGER_ROUNDING(NAME)                                                              \
    template <class T>                                                                                   \
    KAIRN_FORCEINLINE constexpr Expansion<T, 1> NAME(Expansion<T, 1> x) noexcept {                       \
        check(x);                                                                                        \
        T t = T(0);                                                                                      \
        gen::NAME##_1(x.limb[0], t);                                                                     \
        return Expansion<T, 1>(t);                                                                       \
    }                                                                                                    \
    template <class T>                                                                                   \
    KAIRN_FORCEINLINE constexpr Expansion<T, 2> NAME(Expansion<T, 2> x) noexcept {                       \
        check(x);                                                                                        \
        Expansion<T, 2> z;                                                                               \
        gen::NAME##_2(x.limb[0], x.limb[1], z.limb[0], z.limb[1]);                                       \
        return z;                                                                                        \
    }
KAIRN_DETAIL_INTEGER_ROUNDING(floor)
KAIRN_DETAIL_INTEGER_ROUNDING(ceil)
KAIRN_DETAIL_INTEGER_ROUNDING(trunc)
KAIRN_DETAIL_INTEGER_ROUNDING(round_even)
KAIRN_DETAIL_INTEGER_ROUNDING(round_away)
#undef KAIRN_DETAIL_INTEGER_ROUNDING
#define KAIRN_DETAIL_EXTREME(NAME)                                                                       \
    template <class T>                                                                                   \
    KAIRN_FORCEINLINE constexpr Expansion<T, 1>(NAME)(Expansion<T, 1> x, Expansion<T, 1> y) noexcept {  \
        check_exact(x, y);                                                                               \
        T t = T(0);                                                                                      \
        gen::NAME##_1_1(x.limb[0], y.limb[0], t);                                                        \
        return Expansion<T, 1>(t);                                                                       \
    }                                                                                                    \
    template <class T>                                                                                   \
    KAIRN_FORCEINLINE constexpr Expansion<T, 2>(NAME)(Expansion<T, 2> x, Expansion<T, 2> y) noexcept {  \
        check_exact(x, y);                                                                               \
        Expansion<T, 2> z;                                                                               \
        gen::NAME##_2_2(x.limb[0], x.limb[1], y.limb[0], y.limb[1], z.limb[0], z.limb[1]);               \
        return z;                                                                                        \
    }
KAIRN_DETAIL_EXTREME(min)
KAIRN_DETAIL_EXTREME(max)
#undef KAIRN_DETAIL_EXTREME
// The sign of the value from two proved comparisons with zero (kernels lt_1_2 and lt_2_1): +1, -1,
// or 0 for a zero and for a NaN, which compares false. One limb: the comparisons of T.
template <class T>
KAIRN_FORCEINLINE constexpr int sign(Expansion<T, 1> x) noexcept {
    return int(lt(Expansion<T, 1>(T(0)), x)) - int(lt(x, Expansion<T, 1>(T(0))));
}
template <class T>
KAIRN_FORCEINLINE constexpr int sign(Expansion<T, 2> x) noexcept {
    return int(lt(T(0), x)) - int(lt(x, T(0)));
}
// The order of two values as std::partial_ordering, from the proved comparisons: unordered when
// either is a NaN.
template <class X>
KAIRN_FORCEINLINE constexpr std::partial_ordering order(const X& x, const X& y) noexcept {
    if (lt(x, y)) return std::partial_ordering::less;
    if (lt(y, x)) return std::partial_ordering::greater;
    if (eq(x, y)) return std::partial_ordering::equivalent;
    return std::partial_ordering::unordered;
}
// The sign bit of a limb, from its bit pattern (std::signbit is not constexpr in C++20).
template <limb T>
KAIRN_FORCEINLINE constexpr bool sign_bit(T x) noexcept {
    if constexpr (sizeof(T) == 8) {
        return (std::bit_cast<std::uint64_t>(x) >> 63) != 0;
    } else {
        return (std::bit_cast<std::uint32_t>(x) >> 31) != 0;
    }
}

// k = 2, the finite cores (kairn::finite::), without the fix-up.
template <class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 2> core_add(Expansion<T, 2> x, Expansion<T, 2> y) noexcept {
    check_core(x, y);
    Expansion<T, 2> z;
    gen::add_2_2(x.limb[0], x.limb[1], y.limb[0], y.limb[1], z.limb[0], z.limb[1]);
    return z;
}
template <class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 2> core_add(Expansion<T, 2> x, std::type_identity_t<T> a) noexcept {
    check_core(x);
    Expansion<T, 2> z;
    gen::add_2_1(x.limb[0], x.limb[1], a, z.limb[0], z.limb[1]);
    return z;
}
template <class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 2> core_sub(Expansion<T, 2> x, Expansion<T, 2> y) noexcept {
    check_core(x, y);
    Expansion<T, 2> z;
    gen::sub_2_2(x.limb[0], x.limb[1], y.limb[0], y.limb[1], z.limb[0], z.limb[1]);
    return z;
}
template <class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 2> core_sub(Expansion<T, 2> x, std::type_identity_t<T> a) noexcept {
    check_core(x);
    Expansion<T, 2> z;
    gen::sub_2_1(x.limb[0], x.limb[1], a, z.limb[0], z.limb[1]);
    return z;
}
template <class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 2> core_sub(std::type_identity_t<T> a, Expansion<T, 2> y) noexcept {
    check_core(y);
    Expansion<T, 2> z;
    gen::sub_1_2(a, y.limb[0], y.limb[1], z.limb[0], z.limb[1]);
    return z;
}
template <class T>
KAIRN_FORCEINLINE Expansion<T, 2> core_mul(Expansion<T, 2> x, Expansion<T, 2> y) noexcept {
    check_core(x, y);
    Expansion<T, 2> z;
    gen::mul_2_2(x.limb[0], x.limb[1], y.limb[0], y.limb[1], z.limb[0], z.limb[1]);
    return z;
}
template <class T>
KAIRN_FORCEINLINE Expansion<T, 2> core_mul(Expansion<T, 2> x, std::type_identity_t<T> a) noexcept {
    check_core(x);
    Expansion<T, 2> z;
    gen::mul_2_1_entry(x.limb[0], x.limb[1], a, z.limb[0], z.limb[1]);
    return z;
}
template <class T>
KAIRN_FORCEINLINE Expansion<T, 2> core_div(Expansion<T, 2> x, Expansion<T, 2> y) noexcept {
    check_core(x, y);
    Expansion<T, 2> z;
    gen::div_2_2(x.limb[0], x.limb[1], y.limb[0], y.limb[1], z.limb[0], z.limb[1]);
    return z;
}
template <class T>
KAIRN_FORCEINLINE Expansion<T, 2> core_div(Expansion<T, 2> x, std::type_identity_t<T> a) noexcept {
    check_core(x);
    Expansion<T, 2> z;
    gen::div_2_1_entry(x.limb[0], x.limb[1], a, z.limb[0], z.limb[1]);
    return z;
}
template <class T>
KAIRN_FORCEINLINE Expansion<T, 2> core_div(std::type_identity_t<T> a, Expansion<T, 2> y) noexcept {
    check_core(y);
    Expansion<T, 2> z;
    gen::div_1_2(a, y.limb[0], y.limb[1], z.limb[0], z.limb[1]);
    return z;
}
template <class T>
KAIRN_FORCEINLINE Expansion<T, 2> core_recip(Expansion<T, 2> x) noexcept {
    return core_div(T(1), x);
}
template <class T>
KAIRN_FORCEINLINE Expansion<T, 2> core_sqrt(Expansion<T, 2> x) noexcept {
    check_core(x);
    Expansion<T, 2> z;
    gen::sqrt_2(x.limb[0], x.limb[1], z.limb[0], z.limb[1]);
    return z;
}
template <class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 2> core_add_fast(Expansion<T, 2> x, Expansion<T, 2> y) noexcept {
    check_core(x, y);
    Expansion<T, 2> z;
    gen::add_fast_2_2(x.limb[0], x.limb[1], y.limb[0], y.limb[1], z.limb[0], z.limb[1]);
    return z;
}
template <class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 2> core_ldexp(Expansion<T, 2> x, int n) noexcept {
    check_core(x);
    return ldexp_steps<false>(x, n);
}
// The other operand orders and types, as the operators have them.
template <class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 2> core_add(std::type_identity_t<T> a, Expansion<T, 2> y) noexcept {
    return core_add(y, a);
}
template <class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 2> core_add(Expansion<T, 2> x, Expansion<T, 1> y) noexcept {
    return core_add(x, y.limb[0]);
}
template <class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 2> core_add(Expansion<T, 1> x, Expansion<T, 2> y) noexcept {
    return core_add(y, x.limb[0]);
}
template <class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 2> core_sub(Expansion<T, 2> x, Expansion<T, 1> y) noexcept {
    return core_sub(x, y.limb[0]);
}
template <class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 2> core_sub(Expansion<T, 1> x, Expansion<T, 2> y) noexcept {
    return core_sub(x.limb[0], y);
}
template <class T>
KAIRN_FORCEINLINE Expansion<T, 2> core_mul(std::type_identity_t<T> a, Expansion<T, 2> y) noexcept {
    return core_mul(y, a);
}
template <class T>
KAIRN_FORCEINLINE Expansion<T, 2> core_mul(Expansion<T, 2> x, Expansion<T, 1> y) noexcept {
    return core_mul(x, y.limb[0]);
}
template <class T>
KAIRN_FORCEINLINE Expansion<T, 2> core_mul(Expansion<T, 1> x, Expansion<T, 2> y) noexcept {
    return core_mul(y, x.limb[0]);
}
template <class T>
KAIRN_FORCEINLINE Expansion<T, 2> core_div(Expansion<T, 2> x, Expansion<T, 1> y) noexcept {
    return core_div(x, y.limb[0]);
}
template <class T>
KAIRN_FORCEINLINE Expansion<T, 2> core_div(Expansion<T, 1> x, Expansion<T, 2> y) noexcept {
    return core_div(x.limb[0], y);
}
// One limb: the operations themselves.
template <class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 1> core_add(Expansion<T, 1> x, Expansion<T, 1> y) noexcept {
    return add(x, y);
}
template <class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 1> core_add(Expansion<T, 1> x, std::type_identity_t<T> a) noexcept {
    return add(x, a);
}
template <class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 1> core_add(std::type_identity_t<T> a, Expansion<T, 1> y) noexcept {
    return add(a, y);
}
template <class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 1> core_sub(Expansion<T, 1> x, Expansion<T, 1> y) noexcept {
    return sub(x, y);
}
template <class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 1> core_sub(Expansion<T, 1> x, std::type_identity_t<T> a) noexcept {
    return sub(x, a);
}
template <class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 1> core_sub(std::type_identity_t<T> a, Expansion<T, 1> y) noexcept {
    return sub(a, y);
}
template <class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 1> core_mul(Expansion<T, 1> x, Expansion<T, 1> y) noexcept {
    return mul(x, y);
}
template <class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 1> core_mul(Expansion<T, 1> x, std::type_identity_t<T> a) noexcept {
    return mul(x, a);
}
template <class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 1> core_mul(std::type_identity_t<T> a, Expansion<T, 1> y) noexcept {
    return mul(a, y);
}
template <class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 1> core_add_fast(Expansion<T, 1> x, Expansion<T, 1> y) noexcept {
    return add(x, y);
}
// detail::ldexp, not ldexp: argument-dependent lookup also finds kairn::ldexp, and the call would
// be ambiguous.
template <class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 1> core_ldexp(Expansion<T, 1> x, int n) noexcept {
    return detail::ldexp(x, n);
}

}  // namespace detail

/// One limb: the value is limb[0], and every operation is the IEEE 754 operation of T, which is
/// already IEEE-like: an infinity or a NaN comes out as T gives it.
///
/// It is meant to cost exactly what T costs (docs/developer/design/phase0/library.md, "One limb"):
/// operations are force-inlined and compute one operation of T each. Under Clang's default
/// contraction (-ffp-contract=on) a * b + c on T is one fused operation and on Expansion<T, 1> two
/// rounded ones, unless KAIRN_K1_CONTRACT is defined (config.hpp). A loop over Expansion<T, 1> is
/// not auto-vectorized by MSVC where the same loop over T is.
///
/// +, - and * have kernels, add_1_1 and mul_1_1, whose claim is one rounding to nearest:
/// |z - v| <= u/(1 + u) |v|, plus eta/2 for a product (v the exact result, u = 2^-p, eta the
/// smallest subnormal of T); as for every operation, they need kairn::unverified only while
/// gen/claims.json does not mark their kernel proved. Negation, abs, comparisons and the
/// conversions to T have no kernel: they are exact IEEE 754 operations and never need it.
///
/// One-limb values are not guarded: they behave like T, contraction included, so p * q + r may
/// be computed with one rounding where the compiler contracts, as for T (decision D6). They are
/// guarded where they enter a two-limb operation or a ball, by the kernel that receives them.
template <class T>
struct Expansion<T, 1> {
    static_assert(detail::limb<T>, "Expansion<T, k>: the limb type T is float or double");

    /// The limb, which is the value.
    // Initialized with its zero written out, not with empty braces: MSVC 19.52 cannot bit_cast,
    // in constant evaluation, an element of a float array member whose initializer is {}, and the
    // kernels that work on the bit pattern (abs, next_up, the guards of a Ball) are constexpr.
    T limb[1] = {T(0)};

    /// Zero.
    constexpr Expansion() noexcept = default;
    /// x, exactly. Implicit, as T converts to T.
    constexpr Expansion(T x) noexcept : limb{x} {}
    /// x rounded to nearest: its leading limb (kernel to_nearest_2), which for (+-inf, 0) is the
    /// infinity and for (NaN, NaN) a NaN. Explicit, because it loses the second limb.
    /// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
    explicit constexpr Expansion(const Expansion<T, 2>& x) noexcept
        requires detail::proof_checked<gen::bounds::to_nearest_2<T>>
        : limb{detail::to_nearest(x)} {}
    /// The same with a marked operand: see kairn::Unverified.
    /// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
    explicit constexpr Expansion(const Unverified<Expansion<T, 2>>& x) noexcept : limb{detail::to_nearest(x.value)} {}
    /// limbs[0]: every value of T is a one-limb number.
    static constexpr Expansion from_limbs(const T* limbs) noexcept { return Expansion(limbs[0]); }
    /// limbs[0].
    static constexpr Expansion from_limbs_unchecked(const T* limbs) noexcept { return Expansion(limbs[0]); }

    /// x + y, rounded to nearest (kernel add_1_1).
    friend KAIRN_FORCEINLINE constexpr Expansion operator+(const Expansion& x, const Expansion& y) noexcept
        requires detail::proof_checked<gen::bounds::add_1_1<T>>
    {
        return detail::add(x, y);
    }
    /// x - y, rounded to nearest (kernel add_1_1 on x and -y).
    friend KAIRN_FORCEINLINE constexpr Expansion operator-(const Expansion& x, const Expansion& y) noexcept
        requires detail::proof_checked<gen::bounds::add_1_1<T>>
    {
        return detail::sub(x, y);
    }
    /// x * y, rounded to nearest (kernel mul_1_1).
    friend KAIRN_FORCEINLINE constexpr Expansion operator*(const Expansion& x, const Expansion& y) noexcept
        requires detail::proof_checked<gen::bounds::mul_1_1<T>>
    {
        return detail::mul(x, y);
    }
    /// x = x + y (kernel add_1_1).
    friend KAIRN_FORCEINLINE constexpr Expansion& operator+=(Expansion& x, const Expansion& y) noexcept
        requires detail::proof_checked<gen::bounds::add_1_1<T>>
    {
        return x = detail::add(x, y);
    }
    /// x = x - y (kernel add_1_1).
    friend KAIRN_FORCEINLINE constexpr Expansion& operator-=(Expansion& x, const Expansion& y) noexcept
        requires detail::proof_checked<gen::bounds::add_1_1<T>>
    {
        return x = detail::sub(x, y);
    }
    /// x = x * y (kernel mul_1_1).
    friend KAIRN_FORCEINLINE constexpr Expansion& operator*=(Expansion& x, const Expansion& y) noexcept
        requires detail::proof_checked<gen::bounds::mul_1_1<T>>
    {
        return x = detail::mul(x, y);
    }
    /// -x, exactly.
    /// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
    friend KAIRN_FORCEINLINE constexpr Expansion operator-(const Expansion& x) noexcept { return detail::neg(x); }
    /// Whether x < y, exactly: the comparison of T. False if either is NaN.
    /// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
    friend KAIRN_FORCEINLINE constexpr bool operator<(const Expansion& x, const Expansion& y) noexcept {
        return detail::lt(x, y);
    }
    /// Whether x > y, exactly. False if either is NaN.
    /// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
    friend KAIRN_FORCEINLINE constexpr bool operator>(const Expansion& x, const Expansion& y) noexcept {
        return detail::lt(y, x);
    }
    /// Whether x <= y, exactly. False if either is NaN.
    /// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
    friend KAIRN_FORCEINLINE constexpr bool operator<=(const Expansion& x, const Expansion& y) noexcept {
        return detail::le(x, y);
    }
    /// Whether x >= y, exactly. False if either is NaN.
    /// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
    friend KAIRN_FORCEINLINE constexpr bool operator>=(const Expansion& x, const Expansion& y) noexcept {
        return detail::le(y, x);
    }
    /// Whether x == y, exactly (+0 equals -0). False if either is NaN.
    /// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
    friend KAIRN_FORCEINLINE constexpr bool operator==(const Expansion& x, const Expansion& y) noexcept {
        return detail::eq(x, y);
    }
    /// Whether x != y, exactly. True if either is NaN.
    /// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
    friend KAIRN_FORCEINLINE constexpr bool operator!=(const Expansion& x, const Expansion& y) noexcept {
        return !detail::eq(x, y);
    }
    /// The order of x and y, exactly: that of T, unordered if either is NaN.
    /// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
    friend KAIRN_FORCEINLINE constexpr std::partial_ordering operator<=>(const Expansion& x, const Expansion& y) noexcept {
        return detail::order(x, y);
    }
};

/// Two limbs (a double-word number): the value is limb[0] + limb[1], exactly, and limb[1] is at
/// most half a unit in the last place of limb[0], so that limb[0] is the value rounded to nearest.
/// With double limbs that is 106 bits of precision for values above about 2^-969, fewer below
/// (docs/developer/design/phase0/numbers.md, "Precision depends on magnitude").
///
/// Values: a number is canonical (see Expansion) when it is finite and normalized, or
/// (+inf, 0), (-inf, 0), or (NaN, NaN). Constructors and operators return canonical numbers;
/// operators require canonical operands (checked when KAIRN_CHECKS is 1).
///
/// Arithmetic (+, -, *, /, add_fast, ldexp, half, recip, sqrt) is IEEE-like (decision D5): each
/// operator calls a full kernel, the finite core of the operation followed by a fix-up. Proved in
/// Flocq's model of IEEE 754, for canonical operands (statements F1 to F5 of
/// docs/developer/design/milestone1.md, "IEEE-like results"), with w the result:
/// - w is canonical;
/// - if w0 is finite, every operand is finite and w satisfies the claim of the core, as quoted
///   on each operator: normalized, and within its bound;
/// - if every operand is finite and the condition quoted on the operator holds, w0 is finite;
/// - if every operand is finite and w0 is not (an overflow), w is (+-inf, 0) with the sign of the
///   exact result;
/// - if an operand is not finite, w is the canonical form of T's operation on the leading limbs:
///   inf + 1 = inf, inf - inf = NaN, 0 * inf = NaN; which NaN is not specified.
/// For a quotient and a square root, the variant of docs/developer/design/divsqrt.md, "IEEE-like
/// results": "every operand finite" reads "the operands ordinary", that is their leading limbs
/// finite, the divisor's nonzero and the radicand's positive; otherwise w is the canonical form of
/// T's quotient or square root of the leading limbs, (t, +0) for a zero t (x / inf, sqrt(-0)).
/// u = 2^-p is the unit roundoff of T (2^-53 for double), eta its smallest subnormal number
/// (2^-1074), and 2^e_max its overflow threshold (2^1024 for double, 2^128 for float).
/// kairn::finite:: has the same operations without the fix-up.
///
/// Comparisons, negation, abs and the conversions to T call kernels that need no fix-up; what
/// they return for infinite and NaN operands is said on each.
///
/// A value of type T that the program passes in (to a constructor, to from_limbs, or as the limb
/// operand of x + a, x - a, a - x) passes through a guard, one addition of +0, inside the kernel
/// that receives it, before anything adds it (rule R3): otherwise a product the program computed,
/// as in x + a * b, could be fused into the kernel's error-free sums under contraction across
/// statements (GCC's default for C++, -ffp-contract=fast, MSVC's /fp:contract). The guard turns a
/// -0 into +0, whose sign Kairn leaves unspecified anyway. Limbs written directly into `limb` are
/// not guarded (see there).
template <class T>
struct Expansion<T, 2> {
    static_assert(detail::limb<T>, "Expansion<T, k>: the limb type T is float or double");

    /// The limbs, most significant first. Written directly, a limb must not be a product the
    /// compiler can see being computed (in the same function, even through a variable): under
    /// contraction it could be fused into the next operation's sums. from_limbs and the
    /// constructors guard what they are given; use them to build a number from computed values.
    /// The pair written must be canonical.
    // Zeros written out, not empty braces: see Expansion<T, 1>.
    T limb[2] = {T(0), T(0)};

    /// Zero.
    constexpr Expansion() noexcept = default;
    /// a, exactly (kernel make_2): (a, 0), with a -0 made +0; for an infinite a, (a, 0); for a
    /// NaN, (NaN, NaN).
    /// Its only rounded operation is the guard, a + 0, whose value is a under every rounding mode
    /// (only the sign of a zero depends on the mode): not preceded by the debug build's check of
    /// the rounding mode (config.hpp).
    constexpr Expansion(T a) noexcept
        requires detail::proof_checked<gen::bounds::make_2<T>>
        : Expansion(detail::make<T>(a)) {}
    /// The same with a marked operand: see kairn::Unverified.
    /// Its only rounded operation is the guard, a + 0, whose value is a under every rounding mode
    /// (only the sign of a zero depends on the mode): not preceded by the debug build's check of
    /// the rounding mode (config.hpp).
    explicit constexpr Expansion(Unverified<T> a) noexcept : Expansion(detail::make<T>(a.value)) {}
    /// a, exactly: the constructor from the limb of the one-limb number (kernel make_2).
    /// Its only rounded operation is the guard, a + 0, whose value is a under every rounding mode
    /// (only the sign of a zero depends on the mode): not preceded by the debug build's check of
    /// the rounding mode (config.hpp).
    constexpr Expansion(const Expansion<T, 1>& a) noexcept
        requires detail::proof_checked<gen::bounds::make_2<T>>
        : Expansion(detail::make<T>(a.limb[0])) {}
    /// The same with a marked operand.
    /// Its only rounded operation is the guard, a + 0, whose value is a under every rounding mode
    /// (only the sign of a zero depends on the mode): not preceded by the debug build's check of
    /// the rounding mode (config.hpp).
    explicit constexpr Expansion(const Unverified<Expansion<T, 1>>& a) noexcept
        : Expansion(detail::make<T>(a.value.limb[0])) {}
    /// The number with the limbs limbs[0], limbs[1] (kernel make_2_limbs), each guarded. They must
    /// form a canonical pair: finite and normalized (limbs[0] + limbs[1] rounded to nearest is
    /// limbs[0]), or an infinity and a zero, or two NaN; the result has the same limbs (a zero may
    /// change sign). Checked when KAIRN_CHECKS is 1, after the environment as for an operation
    /// (config.hpp); then a pair that is not canonical fails a constant expression, or prints a
    /// message and calls std::abort(). Not checked otherwise.
    static constexpr Expansion from_limbs(const T* limbs) noexcept
        requires detail::proof_checked<gen::bounds::make_2_limbs<T>>
    {
#if KAIRN_CHECKS
        if (detail::check_environment() && !detail::canonical(Expansion(limbs[0], limbs[1])))
            detail::fail("from_limbs", "the limbs are not a canonical pair (finite with x0 + x1 == x0, an "
                                       "infinity and a zero, or two NaN)");
#endif
        return detail::make_limbs<T>(limbs[0], limbs[1]);
    }
    /// The number with these two limbs (kernel make_2_limbs), each guarded, without the check. If
    /// they do not form a canonical pair, operations on it have no undefined behavior but give
    /// results with no guarantee.
    /// Its only rounded operation is the guard, a + 0, whose value is a under every rounding mode
    /// (only the sign of a zero depends on the mode): not preceded by the debug build's check of
    /// the rounding mode (config.hpp).
    static constexpr Expansion from_limbs_unchecked(const T* limbs) noexcept
        requires detail::proof_checked<gen::bounds::make_2_limbs<T>>
    {
        return detail::make_limbs<T>(limbs[0], limbs[1]);
    }

private:
    // The two limbs as they are, for the check of from_limbs.
    constexpr Expansion(T h, T l) noexcept : limb{h, l} {}
};

/// The marked form of an Expansion operand: see kairn::Unverified.
template <class T, int K>
struct Unverified<Expansion<T, K>> {
    Expansion<T, K> value;  ///< The operand.
};

/// Marks x as an operand of an operation whose proof is not checked yet; see kairn::Unverified.
template <class T, int K>
KAIRN_FORCEINLINE constexpr Unverified<Expansion<T, K>> unverified(const Expansion<T, K>& x) noexcept {
    return {x};
}

// The operators of two limbs. They are function templates, not hidden friends, so that no operand
// converts: a T or a one-limb operand matches only the form written for it, and each form is
// gated on the kernel it calls, never compiled through another kernel.

/// x + y (kernel add_2_2_full: the core add_2_2, JMP17 Algorithm 6, and the fix-up).
///
/// Core: z normalized, |z - (x + y)| <= 3u^2/(1 - 4u) |x + y|, with no underflow term. Finite
/// when |x| and |y| are at most 2^(e_max - 2) (2^1022 for double, 2^126 for float).
template <class T>
    requires detail::proof_checked<gen::bounds::add_2_2_full<T>>
KAIRN_FORCEINLINE constexpr Expansion<T, 2> operator+(const Expansion<T, 2>& x, const Expansion<T, 2>& y) noexcept {
    return detail::add(x, y);
}
/// x + a (kernel add_2_1_full: the core add_2_1, JMP17 Algorithm 4, and the fix-up).
///
/// Core: z normalized, |z - (x + a)| <= 2u^2 |x + a|. Finite when |x| and |a| are at most
/// 2^(e_max - 2).
template <class T>
    requires detail::proof_checked<gen::bounds::add_2_1_full<T>>
KAIRN_FORCEINLINE constexpr Expansion<T, 2> operator+(const Expansion<T, 2>& x, std::type_identity_t<T> a) noexcept {
    return detail::add(x, a);
}
/// a + x: the same operation and claim as x + a (kernel add_2_1_full).
template <class T>
    requires detail::proof_checked<gen::bounds::add_2_1_full<T>>
KAIRN_FORCEINLINE constexpr Expansion<T, 2> operator+(std::type_identity_t<T> a, const Expansion<T, 2>& x) noexcept {
    return detail::add(a, x);
}
/// x + y for a one-limb y: x + a with a its limb (kernel add_2_1_full).
template <class T>
    requires detail::proof_checked<gen::bounds::add_2_1_full<T>>
KAIRN_FORCEINLINE constexpr Expansion<T, 2> operator+(const Expansion<T, 2>& x, const Expansion<T, 1>& y) noexcept {
    return detail::add(x, y);
}
/// x + y for a one-limb x: a + y with a its limb (kernel add_2_1_full).
template <class T>
    requires detail::proof_checked<gen::bounds::add_2_1_full<T>>
KAIRN_FORCEINLINE constexpr Expansion<T, 2> operator+(const Expansion<T, 1>& x, const Expansion<T, 2>& y) noexcept {
    return detail::add(x, y);
}
/// x - y (kernel sub_2_2_full: the core sub_2_2, which is add_2_2 on x and -y, and the fix-up).
/// Core: as x + y, for x - y. Finite when |x| and |y| are at most 2^(e_max - 2).
template <class T>
    requires detail::proof_checked<gen::bounds::sub_2_2_full<T>>
KAIRN_FORCEINLINE constexpr Expansion<T, 2> operator-(const Expansion<T, 2>& x, const Expansion<T, 2>& y) noexcept {
    return detail::sub(x, y);
}
/// x - a (kernel sub_2_1_full: the core sub_2_1, add_2_1 on x and -a, and the fix-up). Core: as
/// x + a, for x - a. Finite when |x| and |a| are at most 2^(e_max - 2).
template <class T>
    requires detail::proof_checked<gen::bounds::sub_2_1_full<T>>
KAIRN_FORCEINLINE constexpr Expansion<T, 2> operator-(const Expansion<T, 2>& x, std::type_identity_t<T> a) noexcept {
    return detail::sub(x, a);
}
/// a - x (kernel sub_1_2_full: the core sub_1_2, add_2_1 on -x and a, and the fix-up). Core: as
/// x + a, for a - x. Finite when |a| and |x| are at most 2^(e_max - 2).
template <class T>
    requires detail::proof_checked<gen::bounds::sub_1_2_full<T>>
KAIRN_FORCEINLINE constexpr Expansion<T, 2> operator-(std::type_identity_t<T> a, const Expansion<T, 2>& x) noexcept {
    return detail::sub(a, x);
}
/// x - y for a one-limb y: x - a with a its limb (kernel sub_2_1_full).
template <class T>
    requires detail::proof_checked<gen::bounds::sub_2_1_full<T>>
KAIRN_FORCEINLINE constexpr Expansion<T, 2> operator-(const Expansion<T, 2>& x, const Expansion<T, 1>& y) noexcept {
    return detail::sub(x, y);
}
/// x - y for a one-limb x: a - y with a its limb (kernel sub_1_2_full).
template <class T>
    requires detail::proof_checked<gen::bounds::sub_1_2_full<T>>
KAIRN_FORCEINLINE constexpr Expansion<T, 2> operator-(const Expansion<T, 1>& x, const Expansion<T, 2>& y) noexcept {
    return detail::sub(x, y);
}
/// x * y (kernel mul_2_2_full: the core mul_2_2, JMP17 Algorithm 12, and the fix-up). Not usable
/// in constant evaluation yet.
///
/// Core: z normalized, |z - xy| <= 4u^2 |xy| + (3/2) eta. Finite when |xy| is at most
/// 2^(e_max - 1) (2^1023 for double, 2^127 for float).
template <class T>
    requires detail::proof_checked<gen::bounds::mul_2_2_full<T>>
KAIRN_FORCEINLINE Expansion<T, 2> operator*(const Expansion<T, 2>& x, const Expansion<T, 2>& y) noexcept {
    return detail::mul(x, y);
}
/// x * a (kernel mul_2_1_full_entry: the core mul_2_1_entry, which is JMP17 Algorithm 9 on the
/// guarded a, and the fix-up). Not usable in constant evaluation yet.
///
/// Core: z normalized, |z - xa| <= 2u^2 |xa| + eta. Finite when |xa| is at most 2^(e_max - 1).
template <class T>
    requires detail::proof_checked<gen::bounds::mul_2_1_full_entry<T>>
KAIRN_FORCEINLINE Expansion<T, 2> operator*(const Expansion<T, 2>& x, std::type_identity_t<T> a) noexcept {
    return detail::mul(x, a);
}
/// a * x: the same operation and claim as x * a (kernel mul_2_1_full_entry).
template <class T>
    requires detail::proof_checked<gen::bounds::mul_2_1_full_entry<T>>
KAIRN_FORCEINLINE Expansion<T, 2> operator*(std::type_identity_t<T> a, const Expansion<T, 2>& x) noexcept {
    return detail::mul(a, x);
}
/// x * y for a one-limb y: x * a with a its limb (kernel mul_2_1_full_entry).
template <class T>
    requires detail::proof_checked<gen::bounds::mul_2_1_full_entry<T>>
KAIRN_FORCEINLINE Expansion<T, 2> operator*(const Expansion<T, 2>& x, const Expansion<T, 1>& y) noexcept {
    return detail::mul(x, y);
}
/// x * y for a one-limb x: a * y with a its limb (kernel mul_2_1_full_entry).
template <class T>
    requires detail::proof_checked<gen::bounds::mul_2_1_full_entry<T>>
KAIRN_FORCEINLINE Expansion<T, 2> operator*(const Expansion<T, 1>& x, const Expansion<T, 2>& y) noexcept {
    return detail::mul(x, y);
}
/// x = x + y (kernel add_2_2_full).
template <class T>
    requires detail::proof_checked<gen::bounds::add_2_2_full<T>>
KAIRN_FORCEINLINE constexpr Expansion<T, 2>& operator+=(Expansion<T, 2>& x, const Expansion<T, 2>& y) noexcept {
    return x = detail::add(x, y);
}
/// x = x + a (kernel add_2_1_full).
template <class T>
    requires detail::proof_checked<gen::bounds::add_2_1_full<T>>
KAIRN_FORCEINLINE constexpr Expansion<T, 2>& operator+=(Expansion<T, 2>& x, std::type_identity_t<T> a) noexcept {
    return x = detail::add(x, a);
}
/// x = x + y for a one-limb y (kernel add_2_1_full).
template <class T>
    requires detail::proof_checked<gen::bounds::add_2_1_full<T>>
KAIRN_FORCEINLINE constexpr Expansion<T, 2>& operator+=(Expansion<T, 2>& x, const Expansion<T, 1>& y) noexcept {
    return x = detail::add(x, y);
}
/// x = x - y (kernel sub_2_2_full).
template <class T>
    requires detail::proof_checked<gen::bounds::sub_2_2_full<T>>
KAIRN_FORCEINLINE constexpr Expansion<T, 2>& operator-=(Expansion<T, 2>& x, const Expansion<T, 2>& y) noexcept {
    return x = detail::sub(x, y);
}
/// x = x - a (kernel sub_2_1_full).
template <class T>
    requires detail::proof_checked<gen::bounds::sub_2_1_full<T>>
KAIRN_FORCEINLINE constexpr Expansion<T, 2>& operator-=(Expansion<T, 2>& x, std::type_identity_t<T> a) noexcept {
    return x = detail::sub(x, a);
}
/// x = x - y for a one-limb y (kernel sub_2_1_full).
template <class T>
    requires detail::proof_checked<gen::bounds::sub_2_1_full<T>>
KAIRN_FORCEINLINE constexpr Expansion<T, 2>& operator-=(Expansion<T, 2>& x, const Expansion<T, 1>& y) noexcept {
    return x = detail::sub(x, y);
}
/// x = x * y (kernel mul_2_2_full).
template <class T>
    requires detail::proof_checked<gen::bounds::mul_2_2_full<T>>
KAIRN_FORCEINLINE Expansion<T, 2>& operator*=(Expansion<T, 2>& x, const Expansion<T, 2>& y) noexcept {
    return x = detail::mul(x, y);
}
/// x = x * a (kernel mul_2_1_full_entry).
template <class T>
    requires detail::proof_checked<gen::bounds::mul_2_1_full_entry<T>>
KAIRN_FORCEINLINE Expansion<T, 2>& operator*=(Expansion<T, 2>& x, std::type_identity_t<T> a) noexcept {
    return x = detail::mul(x, a);
}
/// x = x * y for a one-limb y (kernel mul_2_1_full_entry).
template <class T>
    requires detail::proof_checked<gen::bounds::mul_2_1_full_entry<T>>
KAIRN_FORCEINLINE Expansion<T, 2>& operator*=(Expansion<T, 2>& x, const Expansion<T, 1>& y) noexcept {
    return x = detail::mul(x, y);
}
/// x / y (kernel div_2_2_full: the core div_2_2, JMP17 Algorithm 17 with Algorithm 9 for its
/// product, and the fix-up of a quotient). Not usable in constant evaluation.
///
/// Core, for y nonzero: z normalized, |z - x/y| <= (15 + 56u) u^2 |x/y| + eta + 2 eta / |y0|. The
/// last term exceeds the first only when |x| is below about 2^(q_min + 2p) (2^-968 for double,
/// 2^-101 for float, q_min the exponent of eta). Finite when |x| and |x/y| are at most
/// 2^(e_max - 1) (2^1023 for double, 2^127 for float): above, the result may be (+-inf, 0), with
/// the sign of x/y, for a finite quotient. A zero divisor, an infinity or a NaN gives the canonical
/// form of T's x0 / y0: x / +-0 an infinity for a nonzero x, 0 / 0 and inf / inf a NaN, x / inf a
/// zero (docs/developer/design/divsqrt.md, "IEEE-like results").
template <class T>
    requires detail::proof_checked<gen::bounds::div_2_2_full<T>>
KAIRN_FORCEINLINE Expansion<T, 2> operator/(const Expansion<T, 2>& x, const Expansion<T, 2>& y) noexcept {
    return detail::div(x, y);
}
/// x / a (kernel div_2_1_full_entry: the core div_2_1_entry, which is JMP17 Algorithm 15 on the
/// guarded a, and the fix-up of a quotient). Not usable in constant evaluation.
///
/// Core, for a nonzero: z normalized, |z - x/a| <= 3u^2 |x/a| + eta + 2 eta / |a|. Finite when |x|
/// and |x/a| are at most 2^(e_max - 1). Otherwise as x / y.
template <class T>
    requires detail::proof_checked<gen::bounds::div_2_1_full_entry<T>>
KAIRN_FORCEINLINE Expansion<T, 2> operator/(const Expansion<T, 2>& x, std::type_identity_t<T> a) noexcept {
    return detail::div(x, a);
}
/// a / y (kernel div_1_2_full: the core div_1_2, which is div_2_2 on the guarded a and 0, and the
/// fix-up of a quotient). Not usable in constant evaluation.
///
/// Core, for y nonzero: z normalized, |z - a/y| <= (15 + 56u) u^2 |a/y| + eta + 2 eta / |y0|.
/// Finite when |a| and |a/y| are at most 2^(e_max - 1). Otherwise as x / y.
template <class T>
    requires detail::proof_checked<gen::bounds::div_1_2_full<T>>
KAIRN_FORCEINLINE Expansion<T, 2> operator/(std::type_identity_t<T> a, const Expansion<T, 2>& y) noexcept {
    return detail::div(a, y);
}
/// x / y for a one-limb y: x / a with a its limb (kernel div_2_1_full_entry).
template <class T>
    requires detail::proof_checked<gen::bounds::div_2_1_full_entry<T>>
KAIRN_FORCEINLINE Expansion<T, 2> operator/(const Expansion<T, 2>& x, const Expansion<T, 1>& y) noexcept {
    return detail::div(x, y);
}
/// x / y for a one-limb x: a / y with a its limb (kernel div_1_2_full).
template <class T>
    requires detail::proof_checked<gen::bounds::div_1_2_full<T>>
KAIRN_FORCEINLINE Expansion<T, 2> operator/(const Expansion<T, 1>& x, const Expansion<T, 2>& y) noexcept {
    return detail::div(x, y);
}
/// x = x / y (kernel div_2_2_full).
template <class T>
    requires detail::proof_checked<gen::bounds::div_2_2_full<T>>
KAIRN_FORCEINLINE Expansion<T, 2>& operator/=(Expansion<T, 2>& x, const Expansion<T, 2>& y) noexcept {
    return x = detail::div(x, y);
}
/// x = x / a (kernel div_2_1_full_entry).
template <class T>
    requires detail::proof_checked<gen::bounds::div_2_1_full_entry<T>>
KAIRN_FORCEINLINE Expansion<T, 2>& operator/=(Expansion<T, 2>& x, std::type_identity_t<T> a) noexcept {
    return x = detail::div(x, a);
}
/// x = x / y for a one-limb y (kernel div_2_1_full_entry).
template <class T>
    requires detail::proof_checked<gen::bounds::div_2_1_full_entry<T>>
KAIRN_FORCEINLINE Expansion<T, 2>& operator/=(Expansion<T, 2>& x, const Expansion<T, 1>& y) noexcept {
    return x = detail::div(x, y);
}
/// -x, limb by limb (kernel neg_2): exactly -x, normalized; for (+-inf, 0) the opposite
/// infinity, and a NaN for (NaN, NaN). No fix-up is needed.
/// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
template <class T>
    requires detail::proof_checked<gen::bounds::neg_2<T>>
KAIRN_FORCEINLINE constexpr Expansion<T, 2> operator-(const Expansion<T, 2>& x) noexcept {
    return detail::neg(x);
}

// Comparisons: the kernels lt, le and eq compare limbs in order. Proved for canonical operands,
// in the IEEE model: the truth about the two values as extended real numbers (-inf < every finite
// value < +inf), and false when an operand is a NaN, as for T; != is the negation of ==, so true
// with a NaN.

/// Whether x < y (kernel lt_2_2).
/// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
template <class T>
    requires detail::proof_checked<gen::bounds::lt_2_2<T>>
KAIRN_FORCEINLINE constexpr bool operator<(const Expansion<T, 2>& x, const Expansion<T, 2>& y) noexcept {
    return detail::lt(x, y);
}
/// Whether x > y (kernel lt_2_2 on y, x).
/// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
template <class T>
    requires detail::proof_checked<gen::bounds::lt_2_2<T>>
KAIRN_FORCEINLINE constexpr bool operator>(const Expansion<T, 2>& x, const Expansion<T, 2>& y) noexcept {
    return detail::lt(y, x);
}
/// Whether x <= y (kernel le_2_2).
/// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
template <class T>
    requires detail::proof_checked<gen::bounds::le_2_2<T>>
KAIRN_FORCEINLINE constexpr bool operator<=(const Expansion<T, 2>& x, const Expansion<T, 2>& y) noexcept {
    return detail::le(x, y);
}
/// Whether x >= y (kernel le_2_2 on y, x).
/// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
template <class T>
    requires detail::proof_checked<gen::bounds::le_2_2<T>>
KAIRN_FORCEINLINE constexpr bool operator>=(const Expansion<T, 2>& x, const Expansion<T, 2>& y) noexcept {
    return detail::le(y, x);
}
/// Whether x == y (kernel eq_2_2).
/// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
template <class T>
    requires detail::proof_checked<gen::bounds::eq_2_2<T>>
KAIRN_FORCEINLINE constexpr bool operator==(const Expansion<T, 2>& x, const Expansion<T, 2>& y) noexcept {
    return detail::eq(x, y);
}
/// Whether x != y: not x == y (kernel eq_2_2).
/// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
template <class T>
    requires detail::proof_checked<gen::bounds::eq_2_2<T>>
KAIRN_FORCEINLINE constexpr bool operator!=(const Expansion<T, 2>& x, const Expansion<T, 2>& y) noexcept {
    return !detail::eq(x, y);
}
/// Whether x < a (kernel lt_2_1).
/// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
template <class T>
    requires detail::proof_checked<gen::bounds::lt_2_1<T>>
KAIRN_FORCEINLINE constexpr bool operator<(const Expansion<T, 2>& x, std::type_identity_t<T> a) noexcept {
    return detail::lt(x, a);
}
/// Whether x > a: a < x (kernel lt_1_2).
/// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
template <class T>
    requires detail::proof_checked<gen::bounds::lt_1_2<T>>
KAIRN_FORCEINLINE constexpr bool operator>(const Expansion<T, 2>& x, std::type_identity_t<T> a) noexcept {
    return detail::lt(a, x);
}
/// Whether x <= a (kernel le_2_1).
/// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
template <class T>
    requires detail::proof_checked<gen::bounds::le_2_1<T>>
KAIRN_FORCEINLINE constexpr bool operator<=(const Expansion<T, 2>& x, std::type_identity_t<T> a) noexcept {
    return detail::le(x, a);
}
/// Whether x >= a: a <= x (kernel le_1_2).
/// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
template <class T>
    requires detail::proof_checked<gen::bounds::le_1_2<T>>
KAIRN_FORCEINLINE constexpr bool operator>=(const Expansion<T, 2>& x, std::type_identity_t<T> a) noexcept {
    return detail::le(a, x);
}
/// Whether x == a (kernel eq_2_1).
/// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
template <class T>
    requires detail::proof_checked<gen::bounds::eq_2_1<T>>
KAIRN_FORCEINLINE constexpr bool operator==(const Expansion<T, 2>& x, std::type_identity_t<T> a) noexcept {
    return detail::eq(x, a);
}
/// Whether x != a (kernel eq_2_1).
/// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
template <class T>
    requires detail::proof_checked<gen::bounds::eq_2_1<T>>
KAIRN_FORCEINLINE constexpr bool operator!=(const Expansion<T, 2>& x, std::type_identity_t<T> a) noexcept {
    return !detail::eq(x, a);
}
/// Whether a < x (kernel lt_1_2).
/// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
template <class T>
    requires detail::proof_checked<gen::bounds::lt_1_2<T>>
KAIRN_FORCEINLINE constexpr bool operator<(std::type_identity_t<T> a, const Expansion<T, 2>& x) noexcept {
    return detail::lt(a, x);
}
/// Whether a > x: x < a (kernel lt_2_1).
/// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
template <class T>
    requires detail::proof_checked<gen::bounds::lt_2_1<T>>
KAIRN_FORCEINLINE constexpr bool operator>(std::type_identity_t<T> a, const Expansion<T, 2>& x) noexcept {
    return detail::lt(x, a);
}
/// Whether a <= x (kernel le_1_2).
/// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
template <class T>
    requires detail::proof_checked<gen::bounds::le_1_2<T>>
KAIRN_FORCEINLINE constexpr bool operator<=(std::type_identity_t<T> a, const Expansion<T, 2>& x) noexcept {
    return detail::le(a, x);
}
/// Whether a >= x: x <= a (kernel le_2_1).
/// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
template <class T>
    requires detail::proof_checked<gen::bounds::le_2_1<T>>
KAIRN_FORCEINLINE constexpr bool operator>=(std::type_identity_t<T> a, const Expansion<T, 2>& x) noexcept {
    return detail::le(x, a);
}
/// Whether a == x (kernel eq_2_1).
/// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
template <class T>
    requires detail::proof_checked<gen::bounds::eq_2_1<T>>
KAIRN_FORCEINLINE constexpr bool operator==(std::type_identity_t<T> a, const Expansion<T, 2>& x) noexcept {
    return detail::eq(x, a);
}
/// Whether a != x (kernel eq_2_1).
/// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
template <class T>
    requires detail::proof_checked<gen::bounds::eq_2_1<T>>
KAIRN_FORCEINLINE constexpr bool operator!=(std::type_identity_t<T> a, const Expansion<T, 2>& x) noexcept {
    return !detail::eq(x, a);
}
/// Whether x < y for a one-limb y: x < a with a its limb (kernel lt_2_1).
/// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
template <class T>
    requires detail::proof_checked<gen::bounds::lt_2_1<T>>
KAIRN_FORCEINLINE constexpr bool operator<(const Expansion<T, 2>& x, const Expansion<T, 1>& y) noexcept {
    return detail::lt(x, y);
}
/// Whether x > y for a one-limb y (kernel lt_1_2).
/// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
template <class T>
    requires detail::proof_checked<gen::bounds::lt_1_2<T>>
KAIRN_FORCEINLINE constexpr bool operator>(const Expansion<T, 2>& x, const Expansion<T, 1>& y) noexcept {
    return detail::lt(y, x);
}
/// Whether x <= y for a one-limb y (kernel le_2_1).
/// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
template <class T>
    requires detail::proof_checked<gen::bounds::le_2_1<T>>
KAIRN_FORCEINLINE constexpr bool operator<=(const Expansion<T, 2>& x, const Expansion<T, 1>& y) noexcept {
    return detail::le(x, y);
}
/// Whether x >= y for a one-limb y (kernel le_1_2).
/// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
template <class T>
    requires detail::proof_checked<gen::bounds::le_1_2<T>>
KAIRN_FORCEINLINE constexpr bool operator>=(const Expansion<T, 2>& x, const Expansion<T, 1>& y) noexcept {
    return detail::le(y, x);
}
/// Whether x == y for a one-limb y (kernel eq_2_1).
/// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
template <class T>
    requires detail::proof_checked<gen::bounds::eq_2_1<T>>
KAIRN_FORCEINLINE constexpr bool operator==(const Expansion<T, 2>& x, const Expansion<T, 1>& y) noexcept {
    return detail::eq(x, y);
}
/// Whether x != y for a one-limb y (kernel eq_2_1).
/// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
template <class T>
    requires detail::proof_checked<gen::bounds::eq_2_1<T>>
KAIRN_FORCEINLINE constexpr bool operator!=(const Expansion<T, 2>& x, const Expansion<T, 1>& y) noexcept {
    return !detail::eq(x, y);
}
/// Whether x < y for a one-limb x: a < y with a its limb (kernel lt_1_2).
/// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
template <class T>
    requires detail::proof_checked<gen::bounds::lt_1_2<T>>
KAIRN_FORCEINLINE constexpr bool operator<(const Expansion<T, 1>& x, const Expansion<T, 2>& y) noexcept {
    return detail::lt(x, y);
}
/// Whether x > y for a one-limb x (kernel lt_2_1).
/// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
template <class T>
    requires detail::proof_checked<gen::bounds::lt_2_1<T>>
KAIRN_FORCEINLINE constexpr bool operator>(const Expansion<T, 1>& x, const Expansion<T, 2>& y) noexcept {
    return detail::lt(y, x);
}
/// Whether x <= y for a one-limb x (kernel le_1_2).
/// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
template <class T>
    requires detail::proof_checked<gen::bounds::le_1_2<T>>
KAIRN_FORCEINLINE constexpr bool operator<=(const Expansion<T, 1>& x, const Expansion<T, 2>& y) noexcept {
    return detail::le(x, y);
}
/// Whether x >= y for a one-limb x (kernel le_2_1).
/// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
template <class T>
    requires detail::proof_checked<gen::bounds::le_2_1<T>>
KAIRN_FORCEINLINE constexpr bool operator>=(const Expansion<T, 1>& x, const Expansion<T, 2>& y) noexcept {
    return detail::le(y, x);
}
/// Whether x == y for a one-limb x (kernel eq_2_1).
/// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
template <class T>
    requires detail::proof_checked<gen::bounds::eq_2_1<T>>
KAIRN_FORCEINLINE constexpr bool operator==(const Expansion<T, 1>& x, const Expansion<T, 2>& y) noexcept {
    return detail::eq(x, y);
}
/// Whether x != y for a one-limb x (kernel eq_2_1).
/// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
template <class T>
    requires detail::proof_checked<gen::bounds::eq_2_1<T>>
KAIRN_FORCEINLINE constexpr bool operator!=(const Expansion<T, 1>& x, const Expansion<T, 2>& y) noexcept {
    return !detail::eq(x, y);
}

// The operations with a marked operand. One template per operator covers every combination of a
// marked and an unmarked operand; it exists only where the operation does (the return type names
// it), and it is the only exact match for a marked operand, so it never competes with the
// operators above.
namespace detail {
template <class X, class Y>
concept marked_expansion_pair = (marked<X> || marked<Y>) && !enclosure<X> && !enclosure<Y>;
template <class X, class Y>
concept marked_expansion_rhs = marked<Y> && !marked<X> && !enclosure<X> && !enclosure<Y>;
}  // namespace detail

/// x + y with a marked operand: the same operation as without the marker, for any combination of
/// Expansion and T operands.
template <class X, class Y>
    requires detail::marked_expansion_pair<X, Y>
KAIRN_FORCEINLINE constexpr auto operator+(const X& x, const Y& y) noexcept
    -> decltype(detail::add(detail::unmark(x), detail::unmark(y))) {
    return detail::add(detail::unmark(x), detail::unmark(y));
}
/// x - y with a marked operand.
template <class X, class Y>
    requires detail::marked_expansion_pair<X, Y>
KAIRN_FORCEINLINE constexpr auto operator-(const X& x, const Y& y) noexcept
    -> decltype(detail::sub(detail::unmark(x), detail::unmark(y))) {
    return detail::sub(detail::unmark(x), detail::unmark(y));
}
/// x * y with a marked operand.
template <class X, class Y>
    requires detail::marked_expansion_pair<X, Y>
KAIRN_FORCEINLINE constexpr auto operator*(const X& x, const Y& y) noexcept
    -> decltype(detail::mul(detail::unmark(x), detail::unmark(y))) {
    return detail::mul(detail::unmark(x), detail::unmark(y));
}
/// -x with a marked operand.
/// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
template <class X>
    requires detail::marked<X> && (!detail::enclosure<X>)
KAIRN_FORCEINLINE constexpr auto operator-(const X& x) noexcept -> decltype(detail::neg(detail::unmark(x))) {
    return detail::neg(detail::unmark(x));
}
/// x = x + y with a marked right operand. (A marked left operand would be a copy: not allowed.)
template <class X, class Y>
    requires detail::marked_expansion_rhs<X, Y>
KAIRN_FORCEINLINE constexpr auto operator+=(X& x, const Y& y) noexcept
    -> decltype(x = detail::add(x, detail::unmark(y))) {
    return x = detail::add(x, detail::unmark(y));
}
/// x = x - y with a marked right operand.
template <class X, class Y>
    requires detail::marked_expansion_rhs<X, Y>
KAIRN_FORCEINLINE constexpr auto operator-=(X& x, const Y& y) noexcept
    -> decltype(x = detail::sub(x, detail::unmark(y))) {
    return x = detail::sub(x, detail::unmark(y));
}
/// x = x * y with a marked right operand.
template <class X, class Y>
    requires detail::marked_expansion_rhs<X, Y>
KAIRN_FORCEINLINE constexpr auto operator*=(X& x, const Y& y) noexcept
    -> decltype(x = detail::mul(x, detail::unmark(y))) {
    return x = detail::mul(x, detail::unmark(y));
}
/// x / y with a marked operand.
template <class X, class Y>
    requires detail::marked_expansion_pair<X, Y>
KAIRN_FORCEINLINE auto operator/(const X& x, const Y& y) noexcept
    -> decltype(detail::div(detail::unmark(x), detail::unmark(y))) {
    return detail::div(detail::unmark(x), detail::unmark(y));
}
/// x = x / y with a marked right operand.
template <class X, class Y>
    requires detail::marked_expansion_rhs<X, Y>
KAIRN_FORCEINLINE auto operator/=(X& x, const Y& y) noexcept -> decltype(x = detail::div(x, detail::unmark(y))) {
    return x = detail::div(x, detail::unmark(y));
}
/// Whether x < y, with a marked operand.
/// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
template <class X, class Y>
    requires detail::marked_expansion_pair<X, Y>
KAIRN_FORCEINLINE constexpr auto operator<(const X& x, const Y& y) noexcept
    -> decltype(detail::lt(detail::unmark(x), detail::unmark(y))) {
    return detail::lt(detail::unmark(x), detail::unmark(y));
}
/// The order of x and y, with a marked operand; both operands have the same number of limbs.
/// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
template <class X, class Y>
    requires detail::marked_expansion_pair<X, Y>
KAIRN_FORCEINLINE constexpr auto operator<=>(const X& x, const Y& y) noexcept
    -> decltype(detail::order(detail::unmark(x), detail::unmark(y))) {
    return detail::order(detail::unmark(x), detail::unmark(y));
}
/// Whether x > y, with a marked operand.
/// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
template <class X, class Y>
    requires detail::marked_expansion_pair<X, Y>
KAIRN_FORCEINLINE constexpr auto operator>(const X& x, const Y& y) noexcept
    -> decltype(detail::lt(detail::unmark(y), detail::unmark(x))) {
    return detail::lt(detail::unmark(y), detail::unmark(x));
}
/// Whether x <= y, with a marked operand.
/// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
template <class X, class Y>
    requires detail::marked_expansion_pair<X, Y>
KAIRN_FORCEINLINE constexpr auto operator<=(const X& x, const Y& y) noexcept
    -> decltype(detail::le(detail::unmark(x), detail::unmark(y))) {
    return detail::le(detail::unmark(x), detail::unmark(y));
}
/// Whether x >= y, with a marked operand.
/// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
template <class X, class Y>
    requires detail::marked_expansion_pair<X, Y>
KAIRN_FORCEINLINE constexpr auto operator>=(const X& x, const Y& y) noexcept
    -> decltype(detail::le(detail::unmark(y), detail::unmark(x))) {
    return detail::le(detail::unmark(y), detail::unmark(x));
}
/// Whether x == y, with a marked operand.
/// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
template <class X, class Y>
    requires detail::marked_expansion_pair<X, Y>
KAIRN_FORCEINLINE constexpr auto operator==(const X& x, const Y& y) noexcept
    -> decltype(detail::eq(detail::unmark(x), detail::unmark(y))) {
    return detail::eq(detail::unmark(x), detail::unmark(y));
}
/// Whether x != y, with a marked operand.
/// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
template <class X, class Y>
    requires detail::marked_expansion_pair<X, Y>
KAIRN_FORCEINLINE constexpr auto operator!=(const X& x, const Y& y) noexcept
    -> decltype(!detail::eq(detail::unmark(x), detail::unmark(y))) {
    return !detail::eq(detail::unmark(x), detail::unmark(y));
}

// The named operations: a form for each number of limbs, constrained like the operators, and a
// form that takes a marked operand.

/// |x|, exactly. One limb: the IEEE 754 absolute value; no marker needed.
/// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
template <class T>
KAIRN_FORCEINLINE constexpr Expansion<T, 1> abs(const Expansion<T, 1>& x) noexcept {
    return detail::abs(x);
}
/// |x| (kernel abs_2): exactly |x|, normalized; +inf for (+-inf, 0), and a NaN for (NaN, NaN).
/// No fix-up is needed.
/// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
template <class T>
    requires detail::proof_checked<gen::bounds::abs_2<T>>
KAIRN_FORCEINLINE constexpr Expansion<T, 2> abs(const Expansion<T, 2>& x) noexcept {
    return detail::abs(x);
}
/// |x| with a marked operand.
/// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
template <class X>
    requires detail::marked<X>
KAIRN_FORCEINLINE constexpr auto abs(const X& x) noexcept -> decltype(detail::abs(detail::unmark(x))) {
    return detail::abs(detail::unmark(x));
}

/// The fast addition, for one limb: x + y (kernel add_1_1).
template <class T>
    requires detail::proof_checked<gen::bounds::add_1_1<T>>
KAIRN_FORCEINLINE constexpr Expansion<T, 1> add_fast(const Expansion<T, 1>& x, const Expansion<T, 1>& y) noexcept {
    return detail::add_fast(x, y);
}
/// The fast addition (kernel add_fast_2_2_full: the core add_fast_2_2, JMP17 Algorithm 5, and the
/// fix-up): about half the operations of x + y, with a weaker bound, relative to the operands
/// rather than to the result. Core: z normalized, |z - (x + y)| <= 3u^2 (|x| + |y|). It has no
/// relative bound when x and y nearly cancel, which is why x + y does not use it. Finite when |x|
/// and |y| are at most 2^(e_max - 2).
template <class T>
    requires detail::proof_checked<gen::bounds::add_fast_2_2_full<T>>
KAIRN_FORCEINLINE constexpr Expansion<T, 2> add_fast(const Expansion<T, 2>& x, const Expansion<T, 2>& y) noexcept {
    return detail::add_fast(x, y);
}
/// The fast addition with a marked operand; both operands have the same number of limbs.
template <class X, class Y>
    requires detail::marked_expansion_pair<X, Y>
KAIRN_FORCEINLINE constexpr auto add_fast(const X& x, const Y& y) noexcept
    -> decltype(detail::add_fast(detail::unmark(x), detail::unmark(y))) {
    return detail::add_fast(detail::unmark(x), detail::unmark(y));
}

/// x times 2^n, rounded once, for every n: RN(x 2^n), the result of std::ldexp. One limb (kernel
/// mul_1_1, with b = 2^n): one product when 2^n is a number of T. Otherwise two or three products
/// by powers of two of T, of which only one rounds: scaling up, each is exact until one overflows;
/// scaling down, the first is exact, or makes a value that the second rounds to zero either way.
/// That this composition returns RN(x 2^n) is argued and tested through the oracle, not
/// machine-checked.
template <class T>
    requires detail::proof_checked<gen::bounds::mul_1_1<T>>
KAIRN_FORCEINLINE constexpr Expansion<T, 1> ldexp(const Expansion<T, 1>& x, int n) noexcept {
    return detail::ldexp(x, n);
}
/// x times 2^n, for every n (kernel mul_pow2_2_full: the core mul_pow2_2 and the fix-up, with
/// c = 2^n).
///
/// Core: z normalized, |z - 2^n x| <= eta (and, proved as a hand-written statement, exactly 2^n x
/// when each limb's product is zero or at least 2^(p-1) eta in magnitude). Finite when |2^n x| is
/// at most 2^(e_max - 1). When 2^n is not a number of T (n above 1023 or below -1074 for double),
/// the kernel is called two or three times (detail::ldexp_steps). The result is then canonical, and
/// normalized when finite, by the proved statements of each call. Argued in the design and tested
/// through the oracle, but not machine-checked: up, every step is exact until one overflows, so
/// the result is 2^n x exactly or (+-inf, 0); down, |z - 2^n x| <= eta still holds.
///
/// constexpr, the steps included: the kernel's only fused operations are opaque products, which
/// constant evaluation computes as plain products with the same values, proved for both
/// executions in the IEEE model (architecture.md, "The rule of the product"), and the steps are
/// integer bookkeeping. A scaling that overflows, or of an infinity, is not a constant expression
/// with GCC or Clang (GCC refuses an operation that produces an infinity; both refuse the NaN that
/// the kernel computes before it selects its result), nor is one of a NaN with Clang: it is
/// evaluated at run time, as such a sum of two limbs is.
template <class T>
    requires detail::proof_checked<gen::bounds::mul_pow2_2_full<T>>
KAIRN_FORCEINLINE constexpr Expansion<T, 2> ldexp(const Expansion<T, 2>& x, int n) noexcept {
    return detail::ldexp(x, n);
}
/// x times 2^n with a marked operand (a ball has its own, in ball.hpp).
template <class X>
    requires detail::marked<X> && (!detail::ball<X>)
KAIRN_FORCEINLINE constexpr auto ldexp(const X& x, int n) noexcept -> decltype(detail::ldexp(detail::unmark(x), n)) {
    return detail::ldexp(detail::unmark(x), n);
}
/// x / 2, rounded once (kernel mul_1_1, with b = 1/2).
template <class T>
    requires detail::proof_checked<gen::bounds::mul_1_1<T>>
KAIRN_FORCEINLINE constexpr Expansion<T, 1> half(const Expansion<T, 1>& x) noexcept {
    return detail::half(x);
}
/// x / 2 (kernel mul_pow2_2_full, with c = 1/2): as ldexp(x, -1), one call. constexpr, as ldexp.
template <class T>
    requires detail::proof_checked<gen::bounds::mul_pow2_2_full<T>>
KAIRN_FORCEINLINE constexpr Expansion<T, 2> half(const Expansion<T, 2>& x) noexcept {
    return detail::half(x);
}
/// x / 2 with a marked operand (a ball has its own, in ball.hpp).
template <class X>
    requires detail::marked<X> && (!detail::ball<X>)
KAIRN_FORCEINLINE constexpr auto half(const X& x) noexcept -> decltype(detail::half(detail::unmark(x))) {
    return detail::half(detail::unmark(x));
}

/// 1 / x (kernel div_1_2_full, with a = 1: the core div_1_2 and the fix-up of a quotient), as
/// 1 / x is written with a limb. Not usable in constant evaluation.
///
/// Core, for x nonzero: z normalized, |z - 1/x| <= (15 + 56u) u^2 |1/x| + eta + 2 eta / |x0|.
/// Finite when |1/x| is at most 2^(e_max - 1). recip(+-0) is (+-inf, 0), recip(+-inf) a zero, and a
/// NaN gives (NaN, NaN).
template <class T>
    requires detail::proof_checked<gen::bounds::div_1_2_full<T>>
KAIRN_FORCEINLINE Expansion<T, 2> recip(const Expansion<T, 2>& x) noexcept {
    return detail::recip(x);
}
/// 1 / x with a marked operand.
template <class X>
    requires detail::marked<X> && (!detail::enclosure<X>)
KAIRN_FORCEINLINE auto recip(const X& x) noexcept -> decltype(detail::recip(detail::unmark(x))) {
    return detail::recip(detail::unmark(x));
}
/// The square root of x (kernel sqrt_2_full: the core sqrt_2, LLMPR23 Algorithm 8, and the fix-up
/// of a square root), found by argument-dependent lookup: sqrt(x) for a number of two limbs, while
/// sqrt of a float or a double stays std::sqrt. Not usable in constant evaluation.
///
/// Core, for x positive: z normalized, |z - sqrt(x)| <= (25/8) u^2 sqrt(x) + eta/2 +
/// (eta/2) / sqrt(x0). The last term exceeds the first only when x is below about 2^(q_min + 2p).
/// Always finite for a finite positive x. sqrt(+0) is (+0, +0) and sqrt(-0) is (-0, +0), as T
/// gives; a negative x, -inf and a NaN give (NaN, NaN), and +inf gives (+inf, 0).
template <class T>
    requires detail::proof_checked<gen::bounds::sqrt_2_full<T>>
KAIRN_FORCEINLINE Expansion<T, 2> sqrt(const Expansion<T, 2>& x) noexcept {
    return detail::sqrt(x);
}
/// The square root of x with a marked operand.
template <class X>
    requires detail::marked<X> && (!detail::enclosure<X>)
KAIRN_FORCEINLINE auto sqrt(const X& x) noexcept -> decltype(detail::sqrt(detail::unmark(x))) {
    return detail::sqrt(detail::unmark(x));
}

/// x rounded to nearest, ties to even. One limb: x itself.
/// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
template <class T>
KAIRN_FORCEINLINE constexpr T to_nearest(const Expansion<T, 1>& x) noexcept {
    return detail::to_nearest(x);
}
/// x rounded to nearest, ties to even: the leading limb (kernel to_nearest_2). Proved for
/// canonical x: exactly that rounding for a finite x; the infinity for (+-inf, 0); a NaN for
/// (NaN, NaN).
/// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
template <class T>
    requires detail::proof_checked<gen::bounds::to_nearest_2<T>>
KAIRN_FORCEINLINE constexpr T to_nearest(const Expansion<T, 2>& x) noexcept {
    return detail::to_nearest(x);
}
/// to_nearest with a marked operand.
/// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
template <class X>
    requires detail::marked<X>
KAIRN_FORCEINLINE constexpr auto to_nearest(const X& x) noexcept -> decltype(detail::to_nearest(detail::unmark(x))) {
    return detail::to_nearest(detail::unmark(x));
}
/// The largest T not above x. One limb: x itself.
/// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
template <class T>
KAIRN_FORCEINLINE constexpr T to_down(const Expansion<T, 1>& x) noexcept {
    return detail::to_down(x);
}
/// The largest T not above x (kernel to_down_2). Proved for canonical x: exactly that number for a
/// finite x, which is -inf when x is below -Omega (the largest finite T) by less than its gap;
/// the infinity itself for (+-inf, 0); a NaN for (NaN, NaN).
/// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
template <class T>
    requires detail::proof_checked<gen::bounds::to_down_2<T>>
KAIRN_FORCEINLINE constexpr T to_down(const Expansion<T, 2>& x) noexcept {
    return detail::to_down(x);
}
/// to_down with a marked operand.
/// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
template <class X>
    requires detail::marked<X>
KAIRN_FORCEINLINE constexpr auto to_down(const X& x) noexcept -> decltype(detail::to_down(detail::unmark(x))) {
    return detail::to_down(detail::unmark(x));
}
/// The smallest T not below x. One limb: x itself.
/// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
template <class T>
KAIRN_FORCEINLINE constexpr T to_up(const Expansion<T, 1>& x) noexcept {
    return detail::to_up(x);
}
/// The smallest T not below x (kernel to_up_2). Proved for canonical x: exactly that number for a
/// finite x, which is +inf when x is above Omega; the infinity itself for (+-inf, 0); a NaN for
/// (NaN, NaN).
/// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
template <class T>
    requires detail::proof_checked<gen::bounds::to_up_2<T>>
KAIRN_FORCEINLINE constexpr T to_up(const Expansion<T, 2>& x) noexcept {
    return detail::to_up(x);
}
/// to_up with a marked operand.
/// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
template <class X>
    requires detail::marked<X>
KAIRN_FORCEINLINE constexpr auto to_up(const X& x) noexcept -> decltype(detail::to_up(detail::unmark(x))) {
    return detail::to_up(detail::unmark(x));
}
/// The smallest T not below |x|. One limb: |x| exactly.
/// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
template <class T>
KAIRN_FORCEINLINE constexpr T abs_upper(const Expansion<T, 1>& x) noexcept {
    return detail::abs_upper(x);
}
/// The smallest T not below |x| (kernel abs_upper_2). Proved for canonical x: exactly that number
/// for a finite x, which is +inf when |x| is above Omega; +inf for (+-inf, 0); a NaN for
/// (NaN, NaN).
/// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
template <class T>
    requires detail::proof_checked<gen::bounds::abs_upper_2<T>>
KAIRN_FORCEINLINE constexpr T abs_upper(const Expansion<T, 2>& x) noexcept {
    return detail::abs_upper(x);
}
/// abs_upper with a marked operand.
/// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
template <class X>
    requires detail::marked<X>
KAIRN_FORCEINLINE constexpr auto abs_upper(const X& x) noexcept -> decltype(detail::abs_upper(detail::unmark(x))) {
    return detail::abs_upper(detail::unmark(x));
}

/// -1, 0 or +1: the sign of the value, 0 for a zero and for a NaN. One limb: the comparisons of T
/// with zero, exact IEEE 754 operations.
/// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
template <class T>
KAIRN_FORCEINLINE constexpr int sign(const Expansion<T, 1>& x) noexcept {
    return detail::sign(x);
}
/// -1, 0 or +1: the sign of the value, 0 for a zero and for a NaN (kernels lt_1_2 and lt_2_1: 0 < x
/// and x < 0, each proved exact for a canonical x, in the IEEE model; a NaN compares false). The
/// sign of a zero is not reported.
/// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
template <class T>
    requires detail::proof_checked<gen::bounds::lt_1_2<T>> && detail::proof_checked<gen::bounds::lt_2_1<T>>
KAIRN_FORCEINLINE constexpr int sign(const Expansion<T, 2>& x) noexcept {
    return detail::sign(x);
}
/// sign(x) with a marked operand.
/// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
template <class X>
    requires detail::marked<X> && (!detail::enclosure<X>)
KAIRN_FORCEINLINE constexpr auto sign(const X& x) noexcept -> decltype(detail::sign(detail::unmark(x))) {
    return detail::sign(detail::unmark(x));
}
/// Whether x is finite, from its leading limb alone: a canonical number is finite exactly when its
/// leading limb is (the definition of canonical: a finite pair, an infinity and a zero, or two NaN;
/// the value the IEEE-model statements give a pair, xval_2 of proofs/theories/IeeeVocabulary.v, is
/// finite exactly when its leading limb is). The test is of the bit pattern of the leading limb, the
/// definition of a finite number in IEEE 754: no arithmetic, so no kernel.
/// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
template <class T, int K>
KAIRN_FORCEINLINE constexpr bool isfinite(const Expansion<T, K>& x) noexcept {
    return detail::finite(x.limb[0]);
}
/// Whether x is a NaN: its leading limb is one, which for a canonical number is (NaN, NaN). A
/// comparison of the leading limb with itself, as isfinite tests its bit pattern: no kernel.
/// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
template <class T, int K>
KAIRN_FORCEINLINE constexpr bool isnan(const Expansion<T, K>& x) noexcept {
    return x.limb[0] != x.limb[0];
}
/// Whether x is an infinity: its leading limb is one, which for a canonical number is (+-inf, 0).
/// No kernel, as isfinite.
/// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
template <class T, int K>
KAIRN_FORCEINLINE constexpr bool isinf(const Expansion<T, K>& x) noexcept {
    return !detail::finite(x.limb[0]) && x.limb[0] == x.limb[0];
}
/// The sign bit of the leading limb: for a canonical number that is not a zero or a NaN, whether
/// the value is negative. The sign of a zero, and of a NaN, is not specified by Kairn (an operation
/// may return either), so signbit of a zero or a NaN says nothing about the value. A test of the
/// bit pattern, as std::signbit: no kernel.
/// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
template <class T, int K>
KAIRN_FORCEINLINE constexpr bool signbit(const Expansion<T, K>& x) noexcept {
    return detail::sign_bit(x.limb[0]);
}
/// Whether x is normalized: every limb finite and, for two limbs, x0 + x1 rounded to nearest is
/// x0. Exact. For two limbs it is computed with one addition, so it assumes the default
/// floating-point environment: under another rounding mode it accepts and refuses other pairs.
/// It rounds, and when KAIRN_CHECKS is 1 the environment is checked first, as for an operation
/// (config.hpp). For one limb it is a test of the bit pattern, which does not round: not preceded
/// by the debug build's check of the rounding mode.
template <class T, int K>
KAIRN_FORCEINLINE constexpr bool is_normalized(const Expansion<T, K>& x) noexcept {
    if constexpr (K == 1) {
        return detail::finite(x.limb[0]);
    } else {
        detail::check_environment();
        return detail::finite(x.limb[0]) && detail::finite(x.limb[1]) && x.limb[0] + x.limb[1] == x.limb[0];
    }
}

// The exact operations: the roundings to an integer, the minimum and the maximum, the order as
// std::partial_ordering, the square.

/// The largest integer not above x (kernel floor_1), exactly: the result is an integer of T, as every such rounding of a
/// number of T is. An infinity, and a NaN, come out as they are; the sign of a zero result is not
/// specified. Rounds inside (a sum with 2^(p-1)): preceded by the debug build's check of the
/// rounding mode (config.hpp). A constant expression for a finite x (of an infinity or a NaN a step
/// may compute a NaN, which compilers refuse in constant evaluation).
template <class T>
    requires detail::proof_checked<gen::bounds::floor_1<T>>
KAIRN_FORCEINLINE constexpr Expansion<T, 1> floor(const Expansion<T, 1>& x) noexcept {
    return detail::floor(x);
}
/// The largest integer not above x (kernel floor_2), exactly, as a canonical number of two limbs.
/// An infinity, and a NaN, come out canonical; the sign of a zero result is not specified.
/// The statement is for the formats with 2 p < e_max, binary32 and binary64: in a narrower one
/// (binary16) a pair next to -Omega or Omega whose second limb is just inside half a gap of Omega,
/// and not an integer, rounds to Omega plus half a gap in magnitude, which no canonical pair has.
/// Rounds inside: preceded by the debug build's check of the rounding mode (config.hpp). A
/// constant expression for a finite x, as of one limb.
template <class T>
    requires detail::proof_checked<gen::bounds::floor_2<T>>
KAIRN_FORCEINLINE constexpr Expansion<T, 2> floor(const Expansion<T, 2>& x) noexcept {
    return detail::floor(x);
}
/// floor with a marked operand: see kairn::Unverified (a set has its own).
template <class X>
    requires detail::marked<X> && (!detail::enclosure<X>)
KAIRN_FORCEINLINE constexpr auto floor(const X& x) noexcept -> decltype(detail::floor(detail::unmark(x))) {
    return detail::floor(detail::unmark(x));
}
/// The smallest integer not below x (kernel ceil_1), exactly: the result is an integer of T, as every such rounding of a
/// number of T is. An infinity, and a NaN, come out as they are; the sign of a zero result is not
/// specified. Rounds inside (a sum with 2^(p-1)): preceded by the debug build's check of the
/// rounding mode (config.hpp). A constant expression for a finite x (of an infinity or a NaN a step
/// may compute a NaN, which compilers refuse in constant evaluation).
template <class T>
    requires detail::proof_checked<gen::bounds::ceil_1<T>>
KAIRN_FORCEINLINE constexpr Expansion<T, 1> ceil(const Expansion<T, 1>& x) noexcept {
    return detail::ceil(x);
}
/// The smallest integer not below x (kernel ceil_2), exactly, as a canonical number of two limbs. An infinity, and a NaN,
/// come out canonical; the sign of a zero result is not specified.
/// The statement is for the formats with 2 p < e_max, binary32 and binary64: in a narrower one
/// (binary16) a pair next to -Omega or Omega whose second limb is just inside half a gap of Omega,
/// and not an integer, rounds to Omega plus half a gap in magnitude, which no canonical pair has.
/// Rounds inside: preceded by the debug build's check of the rounding mode (config.hpp). A
/// constant expression for a finite x, as of one limb.
template <class T>
    requires detail::proof_checked<gen::bounds::ceil_2<T>>
KAIRN_FORCEINLINE constexpr Expansion<T, 2> ceil(const Expansion<T, 2>& x) noexcept {
    return detail::ceil(x);
}
/// ceil with a marked operand: see kairn::Unverified (a set has its own).
template <class X>
    requires detail::marked<X> && (!detail::enclosure<X>)
KAIRN_FORCEINLINE constexpr auto ceil(const X& x) noexcept -> decltype(detail::ceil(detail::unmark(x))) {
    return detail::ceil(detail::unmark(x));
}
/// x rounded to an integer toward zero (kernel trunc_1), exactly: the result is an integer of T, as every such rounding of a
/// number of T is. An infinity, and a NaN, come out as they are; the sign of a zero result is not
/// specified. Rounds inside (a sum with 2^(p-1)): preceded by the debug build's check of the
/// rounding mode (config.hpp). A constant expression for a finite x (of an infinity or a NaN a step
/// may compute a NaN, which compilers refuse in constant evaluation).
template <class T>
    requires detail::proof_checked<gen::bounds::trunc_1<T>>
KAIRN_FORCEINLINE constexpr Expansion<T, 1> trunc(const Expansion<T, 1>& x) noexcept {
    return detail::trunc(x);
}
/// x rounded to an integer toward zero (kernel trunc_2), exactly, as a canonical number of two limbs. An infinity, and a NaN,
/// come out canonical; the sign of a zero result is not specified.
/// Rounds inside: preceded by the debug build's check of the rounding mode (config.hpp). A
/// constant expression for a finite x, as of one limb.
template <class T>
    requires detail::proof_checked<gen::bounds::trunc_2<T>>
KAIRN_FORCEINLINE constexpr Expansion<T, 2> trunc(const Expansion<T, 2>& x) noexcept {
    return detail::trunc(x);
}
/// trunc with a marked operand: see kairn::Unverified (a set has its own).
template <class X>
    requires detail::marked<X> && (!detail::enclosure<X>)
KAIRN_FORCEINLINE constexpr auto trunc(const X& x) noexcept -> decltype(detail::trunc(detail::unmark(x))) {
    return detail::trunc(detail::unmark(x));
}
/// The integer nearest x, ties away from zero (as std::round) (kernel round_away_1), exactly: the result is an integer of T, as every such rounding of a
/// number of T is. An infinity, and a NaN, come out as they are; the sign of a zero result is not
/// specified. Rounds inside (a sum with 2^(p-1)): preceded by the debug build's check of the
/// rounding mode (config.hpp). A constant expression for a finite x (of an infinity or a NaN a step
/// may compute a NaN, which compilers refuse in constant evaluation).
template <class T>
    requires detail::proof_checked<gen::bounds::round_away_1<T>>
KAIRN_FORCEINLINE constexpr Expansion<T, 1> round(const Expansion<T, 1>& x) noexcept {
    return detail::round_away(x);
}
/// The integer nearest x, ties away from zero (as std::round) (kernel round_away_2), exactly, as a canonical number of two limbs. An infinity, and a NaN,
/// come out canonical; the sign of a zero result is not specified.
/// The statement is for the formats with 2 p < e_max, binary32 and binary64: in a narrower one
/// (binary16) a pair next to -Omega or Omega whose second limb is just inside half a gap of Omega,
/// and not an integer, rounds to Omega plus half a gap in magnitude, which no canonical pair has.
/// Rounds inside: preceded by the debug build's check of the rounding mode (config.hpp). A
/// constant expression for a finite x, as of one limb.
template <class T>
    requires detail::proof_checked<gen::bounds::round_away_2<T>>
KAIRN_FORCEINLINE constexpr Expansion<T, 2> round(const Expansion<T, 2>& x) noexcept {
    return detail::round_away(x);
}
/// round with a marked operand: see kairn::Unverified (a set has its own).
template <class X>
    requires detail::marked<X> && (!detail::enclosure<X>)
KAIRN_FORCEINLINE constexpr auto round(const X& x) noexcept -> decltype(detail::round_away(detail::unmark(x))) {
    return detail::round_away(detail::unmark(x));
}
/// The integer nearest x, ties to even (as C23 roundeven) (kernel round_even_1), exactly: the result is an integer of T, as every such rounding of a
/// number of T is. An infinity, and a NaN, come out as they are; the sign of a zero result is not
/// specified. Rounds inside (a sum with 2^(p-1)): preceded by the debug build's check of the
/// rounding mode (config.hpp). A constant expression for a finite x (of an infinity or a NaN a step
/// may compute a NaN, which compilers refuse in constant evaluation).
template <class T>
    requires detail::proof_checked<gen::bounds::round_even_1<T>>
KAIRN_FORCEINLINE constexpr Expansion<T, 1> roundeven(const Expansion<T, 1>& x) noexcept {
    return detail::round_even(x);
}
/// The integer nearest x, ties to even (as C23 roundeven) (kernel round_even_2), exactly, as a canonical number of two limbs. An infinity, and a NaN,
/// come out canonical; the sign of a zero result is not specified.
/// The statement is for the formats with 2 p < e_max, binary32 and binary64: in a narrower one
/// (binary16) a pair next to -Omega or Omega whose second limb is just inside half a gap of Omega,
/// and not an integer, rounds to Omega plus half a gap in magnitude, which no canonical pair has.
/// Rounds inside: preceded by the debug build's check of the rounding mode (config.hpp). A
/// constant expression for a finite x, as of one limb.
template <class T>
    requires detail::proof_checked<gen::bounds::round_even_2<T>>
KAIRN_FORCEINLINE constexpr Expansion<T, 2> roundeven(const Expansion<T, 2>& x) noexcept {
    return detail::round_even(x);
}
/// roundeven with a marked operand: see kairn::Unverified (a set has its own).
template <class X>
    requires detail::marked<X> && (!detail::enclosure<X>)
KAIRN_FORCEINLINE constexpr auto roundeven(const X& x) noexcept -> decltype(detail::round_even(detail::unmark(x))) {
    return detail::round_even(detail::unmark(x));
}

/// The smaller of x and y, IEEE 754's minimum (kernel min_1_1): a NaN when either is a NaN (unlike
/// std::fmin, which returns the other operand), otherwise the smaller, either one when they are
/// equal (so either zero for +0 and -0). Exact. Its only rounded operation is the guard, a + 0,
/// whose value is a under every rounding mode (only the sign of a zero depends on the mode): not
/// preceded by the debug build's check of the rounding mode (config.hpp).
template <class T>
    requires detail::proof_checked<gen::bounds::min_1_1<T>>
KAIRN_FORCEINLINE constexpr auto(min)(const Expansion<T, 1>& x, const Expansion<T, 1>& y) noexcept
    -> Expansion<T, 1> {
    return (detail::min)(x, y);
}
/// The smaller of x and y, IEEE 754's minimum (kernel min_2_2): a NaN when either is a NaN,
/// otherwise the smaller operand as it is, either one when they are equal. Exact: no limb is
/// computed, the result is one of the operands.
/// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
template <class T>
    requires detail::proof_checked<gen::bounds::min_2_2<T>>
KAIRN_FORCEINLINE constexpr auto(min)(const Expansion<T, 2>& x, const Expansion<T, 2>& y) noexcept
    -> Expansion<T, 2> {
    return (detail::min)(x, y);
}
/// min(x, y) with a marked operand; both operands have the same number of limbs.
/// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
template <class X, class Y>
    requires detail::marked_expansion_pair<X, Y>
KAIRN_FORCEINLINE constexpr auto(min)(const X& x, const Y& y) noexcept
    -> decltype((detail::min)(detail::unmark(x), detail::unmark(y))) {
    return (detail::min)(detail::unmark(x), detail::unmark(y));
}
/// The larger of x and y, IEEE 754's maximum (kernel max_1_1): a NaN when either is a NaN (unlike
/// std::fmax), otherwise the larger, either one when they are equal. Exact. Its only rounded
/// operation is the guard, a + 0, whose value is a under every rounding mode (only the sign of a
/// zero depends on the mode): not preceded by the debug build's check of the rounding mode
/// (config.hpp).
template <class T>
    requires detail::proof_checked<gen::bounds::max_1_1<T>>
KAIRN_FORCEINLINE constexpr auto(max)(const Expansion<T, 1>& x, const Expansion<T, 1>& y) noexcept
    -> Expansion<T, 1> {
    return (detail::max)(x, y);
}
/// The larger of x and y, IEEE 754's maximum (kernel max_2_2): a NaN when either is a NaN,
/// otherwise the larger operand as it is, either one when they are equal. Exact.
/// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
template <class T>
    requires detail::proof_checked<gen::bounds::max_2_2<T>>
KAIRN_FORCEINLINE constexpr auto(max)(const Expansion<T, 2>& x, const Expansion<T, 2>& y) noexcept
    -> Expansion<T, 2> {
    return (detail::max)(x, y);
}
/// max(x, y) with a marked operand; both operands have the same number of limbs.
/// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
template <class X, class Y>
    requires detail::marked_expansion_pair<X, Y>
KAIRN_FORCEINLINE constexpr auto(max)(const X& x, const Y& y) noexcept
    -> decltype((detail::max)(detail::unmark(x), detail::unmark(y))) {
    return (detail::max)(detail::unmark(x), detail::unmark(y));
}

/// The order of x and y (kernels lt_2_2 and eq_2_2): less, greater or equivalent, each proved exact
/// for canonical operands, and unordered when either is a NaN, as for T.
/// Does not round: not preceded by the debug build's check of the rounding mode (config.hpp).
template <class T>
    requires detail::proof_checked<gen::bounds::lt_2_2<T>> && detail::proof_checked<gen::bounds::eq_2_2<T>>
KAIRN_FORCEINLINE constexpr std::partial_ordering operator<=>(const Expansion<T, 2>& x, const Expansion<T, 2>& y) noexcept {
    return detail::order(x, y);
}

/// x times x, rounded once (kernel mul_1_1), as the product x * x: the name of the square of four
/// limbs (kairn/experimental/expansion4.hpp).
template <class T>
    requires detail::proof_checked<gen::bounds::mul_1_1<T>>
KAIRN_FORCEINLINE constexpr Expansion<T, 1> square(const Expansion<T, 1>& x) noexcept {
    return detail::square(x);
}
/// x times x (kernel sqr_2_full): the product's listing with its two cross products one FMA of
/// 2 x1, exact, and x1 x1 left out, so one rounding below the leading product where x * x has
/// four, and 4 FMAs where x * x has 5 (5 and 6 with the fix-up's product). When finite the
/// result is normalized with |w - x^2| <= 3u^2 x^2 + eta (x * x: 4u^2 x^2 + 3/2 eta); it is
/// finite when x^2 <= 2^(emax-1) (as x * x), and the fix-up of x * x makes infinities and NaN
/// canonical. Not constexpr: the kernel has fused operations and no constant-evaluation variant.
template <class T>
    requires detail::proof_checked<gen::bounds::sqr_2_full<T>>
KAIRN_FORCEINLINE Expansion<T, 2> square(const Expansion<T, 2>& x) noexcept {
    return detail::square(x);
}
/// square(x) with a marked operand: the same kernel as square(x), mul_1_1 or sqr_2_full.
template <class X>
    requires detail::marked<X> && (!detail::enclosure<X>)
KAIRN_FORCEINLINE constexpr auto square(const X& x) noexcept -> decltype(detail::square(detail::unmark(x))) {
    return detail::square(detail::unmark(x));
}

/// The finite cores (decision D5): the arithmetic of the operators without the fix-up that makes
/// infinities and NaN canonical, for code that knows its values stay finite and wants the last
/// few operations back.
///
/// Contract, for each function, that of its core, proved in Flocq's model of IEEE 754 for
/// normalized operands (and a nonzero divisor for div and recip, a positive operand for sqrt):
/// either the leading limb of the result is not finite, or the result is normalized and within the
/// bound quoted on the corresponding operator. Which non-finite pattern
/// comes out (it may be (inf, NaN)) is not specified, and such a result is not canonical: test it
/// with isfinite() before passing it to an operator, which requires canonical operands (checked
/// when KAIRN_CHECKS is 1). The functions themselves accept it and return a non-finite leading
/// limb again. For one limb, each function is the operator itself: there is no fix-up to skip.
namespace finite {

/// x + y, the core alone (kernel add_2_2): see operator+ for the bound.
template <class T>
    requires detail::proof_checked<gen::bounds::add_2_2<T>>
KAIRN_FORCEINLINE constexpr Expansion<T, 2> add(const Expansion<T, 2>& x, const Expansion<T, 2>& y) noexcept {
    return detail::core_add(x, y);
}
/// x + a, the core alone (kernel add_2_1), which guards a.
template <class T>
    requires detail::proof_checked<gen::bounds::add_2_1<T>>
KAIRN_FORCEINLINE constexpr Expansion<T, 2> add(const Expansion<T, 2>& x, std::type_identity_t<T> a) noexcept {
    return detail::core_add(x, a);
}
/// a + x, the core alone (kernel add_2_1).
template <class T>
    requires detail::proof_checked<gen::bounds::add_2_1<T>>
KAIRN_FORCEINLINE constexpr Expansion<T, 2> add(std::type_identity_t<T> a, const Expansion<T, 2>& x) noexcept {
    return detail::core_add(x, a);
}
/// x + y for a one-limb y, the core alone (kernel add_2_1).
template <class T>
    requires detail::proof_checked<gen::bounds::add_2_1<T>>
KAIRN_FORCEINLINE constexpr Expansion<T, 2> add(const Expansion<T, 2>& x, const Expansion<T, 1>& y) noexcept {
    return detail::core_add(x, y.limb[0]);
}
/// x + y for a one-limb x, the core alone (kernel add_2_1).
template <class T>
    requires detail::proof_checked<gen::bounds::add_2_1<T>>
KAIRN_FORCEINLINE constexpr Expansion<T, 2> add(const Expansion<T, 1>& x, const Expansion<T, 2>& y) noexcept {
    return detail::core_add(y, x.limb[0]);
}
/// x - y, the core alone (kernel sub_2_2).
template <class T>
    requires detail::proof_checked<gen::bounds::sub_2_2<T>>
KAIRN_FORCEINLINE constexpr Expansion<T, 2> sub(const Expansion<T, 2>& x, const Expansion<T, 2>& y) noexcept {
    return detail::core_sub(x, y);
}
/// x - a, the core alone (kernel sub_2_1).
template <class T>
    requires detail::proof_checked<gen::bounds::sub_2_1<T>>
KAIRN_FORCEINLINE constexpr Expansion<T, 2> sub(const Expansion<T, 2>& x, std::type_identity_t<T> a) noexcept {
    return detail::core_sub(x, a);
}
/// a - x, the core alone (kernel sub_1_2).
template <class T>
    requires detail::proof_checked<gen::bounds::sub_1_2<T>>
KAIRN_FORCEINLINE constexpr Expansion<T, 2> sub(std::type_identity_t<T> a, const Expansion<T, 2>& x) noexcept {
    return detail::core_sub(a, x);
}
/// x - y for a one-limb y, the core alone (kernel sub_2_1).
template <class T>
    requires detail::proof_checked<gen::bounds::sub_2_1<T>>
KAIRN_FORCEINLINE constexpr Expansion<T, 2> sub(const Expansion<T, 2>& x, const Expansion<T, 1>& y) noexcept {
    return detail::core_sub(x, y.limb[0]);
}
/// x - y for a one-limb x, the core alone (kernel sub_1_2).
template <class T>
    requires detail::proof_checked<gen::bounds::sub_1_2<T>>
KAIRN_FORCEINLINE constexpr Expansion<T, 2> sub(const Expansion<T, 1>& x, const Expansion<T, 2>& y) noexcept {
    return detail::core_sub(x.limb[0], y);
}
/// x * y, the core alone (kernel mul_2_2). Not usable in constant evaluation yet.
template <class T>
    requires detail::proof_checked<gen::bounds::mul_2_2<T>>
KAIRN_FORCEINLINE Expansion<T, 2> mul(const Expansion<T, 2>& x, const Expansion<T, 2>& y) noexcept {
    return detail::core_mul(x, y);
}
/// x * a, the core alone (kernel mul_2_1_entry). Not usable in constant evaluation yet.
template <class T>
    requires detail::proof_checked<gen::bounds::mul_2_1_entry<T>>
KAIRN_FORCEINLINE Expansion<T, 2> mul(const Expansion<T, 2>& x, std::type_identity_t<T> a) noexcept {
    return detail::core_mul(x, a);
}
/// a * x, the core alone (kernel mul_2_1_entry).
template <class T>
    requires detail::proof_checked<gen::bounds::mul_2_1_entry<T>>
KAIRN_FORCEINLINE Expansion<T, 2> mul(std::type_identity_t<T> a, const Expansion<T, 2>& x) noexcept {
    return detail::core_mul(x, a);
}
/// x * y for a one-limb y, the core alone (kernel mul_2_1_entry).
template <class T>
    requires detail::proof_checked<gen::bounds::mul_2_1_entry<T>>
KAIRN_FORCEINLINE Expansion<T, 2> mul(const Expansion<T, 2>& x, const Expansion<T, 1>& y) noexcept {
    return detail::core_mul(x, y.limb[0]);
}
/// x * y for a one-limb x, the core alone (kernel mul_2_1_entry).
template <class T>
    requires detail::proof_checked<gen::bounds::mul_2_1_entry<T>>
KAIRN_FORCEINLINE Expansion<T, 2> mul(const Expansion<T, 1>& x, const Expansion<T, 2>& y) noexcept {
    return detail::core_mul(y, x.limb[0]);
}
/// x / y, the core alone (kernel div_2_2): see operator/ for the bound. Requires y nonzero besides
/// normalized operands: the claim says nothing of a zero divisor (the listing then computes a NaN
/// leading limb, x0 / 0 times 0 inside its product, which is argued here, not machine-checked).
/// Not usable in constant evaluation.
template <class T>
    requires detail::proof_checked<gen::bounds::div_2_2<T>>
KAIRN_FORCEINLINE Expansion<T, 2> div(const Expansion<T, 2>& x, const Expansion<T, 2>& y) noexcept {
    return detail::core_div(x, y);
}
/// x / a, the core alone (kernel div_2_1_entry), which guards a. Requires a nonzero, as div(x, y).
template <class T>
    requires detail::proof_checked<gen::bounds::div_2_1_entry<T>>
KAIRN_FORCEINLINE Expansion<T, 2> div(const Expansion<T, 2>& x, std::type_identity_t<T> a) noexcept {
    return detail::core_div(x, a);
}
/// a / y, the core alone (kernel div_1_2), which guards a. Requires y nonzero, as div(x, y).
template <class T>
    requires detail::proof_checked<gen::bounds::div_1_2<T>>
KAIRN_FORCEINLINE Expansion<T, 2> div(std::type_identity_t<T> a, const Expansion<T, 2>& y) noexcept {
    return detail::core_div(a, y);
}
/// x / y for a one-limb y, the core alone (kernel div_2_1_entry).
template <class T>
    requires detail::proof_checked<gen::bounds::div_2_1_entry<T>>
KAIRN_FORCEINLINE Expansion<T, 2> div(const Expansion<T, 2>& x, const Expansion<T, 1>& y) noexcept {
    return detail::core_div(x, y.limb[0]);
}
/// x / y for a one-limb x, the core alone (kernel div_1_2).
template <class T>
    requires detail::proof_checked<gen::bounds::div_1_2<T>>
KAIRN_FORCEINLINE Expansion<T, 2> div(const Expansion<T, 1>& x, const Expansion<T, 2>& y) noexcept {
    return detail::core_div(x.limb[0], y);
}
/// 1 / x, the core alone (kernel div_1_2, with a = 1). Requires x nonzero, as div(x, y).
template <class T>
    requires detail::proof_checked<gen::bounds::div_1_2<T>>
KAIRN_FORCEINLINE Expansion<T, 2> recip(const Expansion<T, 2>& x) noexcept {
    return detail::core_recip(x);
}
/// The square root of x, the core alone (kernel sqrt_2): see kairn::sqrt for the bound. Requires x
/// positive besides normalized: the claim says nothing of a zero or a negative x (the listing then
/// computes a NaN leading limb, 0 / 0 or the square root of a negative x0, which is argued here,
/// not machine-checked). Not usable in constant evaluation.
template <class T>
    requires detail::proof_checked<gen::bounds::sqrt_2<T>>
KAIRN_FORCEINLINE Expansion<T, 2> sqrt(const Expansion<T, 2>& x) noexcept {
    return detail::core_sqrt(x);
}
/// The fast addition, the core alone (kernel add_fast_2_2).
template <class T>
    requires detail::proof_checked<gen::bounds::add_fast_2_2<T>>
KAIRN_FORCEINLINE constexpr Expansion<T, 2> add_fast(const Expansion<T, 2>& x, const Expansion<T, 2>& y) noexcept {
    return detail::core_add_fast(x, y);
}
/// x times 2^n, the core alone (kernel mul_pow2_2), in the same steps as kairn::ldexp when 2^n is
/// not a number of T. constexpr, as kairn::ldexp: its only fused operations are opaque products.
template <class T>
    requires detail::proof_checked<gen::bounds::mul_pow2_2<T>>
KAIRN_FORCEINLINE constexpr Expansion<T, 2> ldexp(const Expansion<T, 2>& x, int n) noexcept {
    return detail::core_ldexp(x, n);
}

/// x + y for one limb: the operator (kernel add_1_1).
template <class T>
    requires detail::proof_checked<gen::bounds::add_1_1<T>>
KAIRN_FORCEINLINE constexpr Expansion<T, 1> add(const Expansion<T, 1>& x, const Expansion<T, 1>& y) noexcept {
    return detail::add(x, y);
}
/// x + a for one limb (kernel add_1_1).
template <class T>
    requires detail::proof_checked<gen::bounds::add_1_1<T>>
KAIRN_FORCEINLINE constexpr Expansion<T, 1> add(const Expansion<T, 1>& x, std::type_identity_t<T> a) noexcept {
    return detail::add(x, a);
}
/// a + x for one limb (kernel add_1_1).
template <class T>
    requires detail::proof_checked<gen::bounds::add_1_1<T>>
KAIRN_FORCEINLINE constexpr Expansion<T, 1> add(std::type_identity_t<T> a, const Expansion<T, 1>& x) noexcept {
    return detail::add(a, x);
}
/// x - y for one limb (kernel add_1_1 on x and -y).
template <class T>
    requires detail::proof_checked<gen::bounds::add_1_1<T>>
KAIRN_FORCEINLINE constexpr Expansion<T, 1> sub(const Expansion<T, 1>& x, const Expansion<T, 1>& y) noexcept {
    return detail::sub(x, y);
}
/// x - a for one limb (kernel add_1_1).
template <class T>
    requires detail::proof_checked<gen::bounds::add_1_1<T>>
KAIRN_FORCEINLINE constexpr Expansion<T, 1> sub(const Expansion<T, 1>& x, std::type_identity_t<T> a) noexcept {
    return detail::sub(x, a);
}
/// a - x for one limb (kernel add_1_1).
template <class T>
    requires detail::proof_checked<gen::bounds::add_1_1<T>>
KAIRN_FORCEINLINE constexpr Expansion<T, 1> sub(std::type_identity_t<T> a, const Expansion<T, 1>& x) noexcept {
    return detail::sub(a, x);
}
/// x * y for one limb (kernel mul_1_1).
template <class T>
    requires detail::proof_checked<gen::bounds::mul_1_1<T>>
KAIRN_FORCEINLINE constexpr Expansion<T, 1> mul(const Expansion<T, 1>& x, const Expansion<T, 1>& y) noexcept {
    return detail::mul(x, y);
}
/// x * a for one limb (kernel mul_1_1).
template <class T>
    requires detail::proof_checked<gen::bounds::mul_1_1<T>>
KAIRN_FORCEINLINE constexpr Expansion<T, 1> mul(const Expansion<T, 1>& x, std::type_identity_t<T> a) noexcept {
    return detail::mul(x, a);
}
/// a * x for one limb (kernel mul_1_1).
template <class T>
    requires detail::proof_checked<gen::bounds::mul_1_1<T>>
KAIRN_FORCEINLINE constexpr Expansion<T, 1> mul(std::type_identity_t<T> a, const Expansion<T, 1>& x) noexcept {
    return detail::mul(a, x);
}
/// The fast addition for one limb: x + y (kernel add_1_1).
template <class T>
    requires detail::proof_checked<gen::bounds::add_1_1<T>>
KAIRN_FORCEINLINE constexpr Expansion<T, 1> add_fast(const Expansion<T, 1>& x, const Expansion<T, 1>& y) noexcept {
    return detail::add(x, y);
}
/// x times 2^n for one limb: kairn::ldexp (kernel mul_1_1).
template <class T>
    requires detail::proof_checked<gen::bounds::mul_1_1<T>>
KAIRN_FORCEINLINE constexpr Expansion<T, 1> ldexp(const Expansion<T, 1>& x, int n) noexcept {
    return detail::ldexp(x, n);
}

/// x + y with a marked operand, for every combination above.
template <class X, class Y>
    requires kairn::detail::marked_expansion_pair<X, Y>
KAIRN_FORCEINLINE constexpr auto add(const X& x, const Y& y) noexcept
    -> decltype(kairn::detail::core_add(kairn::detail::unmark(x), kairn::detail::unmark(y))) {
    return kairn::detail::core_add(kairn::detail::unmark(x), kairn::detail::unmark(y));
}
/// x - y with a marked operand.
template <class X, class Y>
    requires kairn::detail::marked_expansion_pair<X, Y>
KAIRN_FORCEINLINE constexpr auto sub(const X& x, const Y& y) noexcept
    -> decltype(kairn::detail::core_sub(kairn::detail::unmark(x), kairn::detail::unmark(y))) {
    return kairn::detail::core_sub(kairn::detail::unmark(x), kairn::detail::unmark(y));
}
/// x * y with a marked operand.
template <class X, class Y>
    requires kairn::detail::marked_expansion_pair<X, Y>
KAIRN_FORCEINLINE constexpr auto mul(const X& x, const Y& y) noexcept
    -> decltype(kairn::detail::core_mul(kairn::detail::unmark(x), kairn::detail::unmark(y))) {
    return kairn::detail::core_mul(kairn::detail::unmark(x), kairn::detail::unmark(y));
}
/// x / y with a marked operand, for every combination above.
template <class X, class Y>
    requires kairn::detail::marked_expansion_pair<X, Y>
KAIRN_FORCEINLINE auto div(const X& x, const Y& y) noexcept
    -> decltype(kairn::detail::core_div(kairn::detail::unmark(x), kairn::detail::unmark(y))) {
    return kairn::detail::core_div(kairn::detail::unmark(x), kairn::detail::unmark(y));
}
/// 1 / x with a marked operand.
template <class X>
    requires kairn::detail::marked<X>
KAIRN_FORCEINLINE auto recip(const X& x) noexcept -> decltype(kairn::detail::core_recip(kairn::detail::unmark(x))) {
    return kairn::detail::core_recip(kairn::detail::unmark(x));
}
/// The square root of x with a marked operand.
template <class X>
    requires kairn::detail::marked<X>
KAIRN_FORCEINLINE auto sqrt(const X& x) noexcept -> decltype(kairn::detail::core_sqrt(kairn::detail::unmark(x))) {
    return kairn::detail::core_sqrt(kairn::detail::unmark(x));
}
/// The fast addition with a marked operand.
template <class X, class Y>
    requires kairn::detail::marked_expansion_pair<X, Y>
KAIRN_FORCEINLINE constexpr auto add_fast(const X& x, const Y& y) noexcept
    -> decltype(kairn::detail::core_add_fast(kairn::detail::unmark(x), kairn::detail::unmark(y))) {
    return kairn::detail::core_add_fast(kairn::detail::unmark(x), kairn::detail::unmark(y));
}
/// x times 2^n with a marked operand.
template <class X>
    requires kairn::detail::marked<X>
KAIRN_FORCEINLINE constexpr auto ldexp(const X& x, int n) noexcept
    -> decltype(kairn::detail::core_ldexp(kairn::detail::unmark(x), n)) {
    return kairn::detail::core_ldexp(kairn::detail::unmark(x), n);
}

}  // namespace finite

namespace detail {
// A two-limb number from its limbs as they are, for the constants of std::numeric_limits.
template <class T>
constexpr Expansion<T, 2> limbs2(T x0, T x1) noexcept {
    Expansion<T, 2> z;
    z.limb[0] = x0;
    z.limb[1] = x1;
    return z;
}
}  // namespace detail

}  // namespace kairn

/// The properties of a one-limb number: those of T, each value as a one-limb number.
template <class T>
class std::numeric_limits<kairn::Expansion<T, 1>> {
    using L = std::numeric_limits<T>;
    using E = kairn::Expansion<T, 1>;

public:
    static constexpr bool is_specialized = true;  ///< true.
    static constexpr int digits = L::digits;  ///< That of T.
    static constexpr int digits10 = L::digits10;  ///< That of T.
    static constexpr int max_digits10 = L::max_digits10;  ///< That of T.
    static constexpr bool is_signed = true;  ///< true.
    static constexpr bool is_integer = false;  ///< false.
    static constexpr bool is_exact = false;  ///< false.
    static constexpr int radix = 2;  ///< 2.
    static constexpr int min_exponent = L::min_exponent;  ///< That of T.
    static constexpr int min_exponent10 = L::min_exponent10;  ///< That of T.
    static constexpr int max_exponent = L::max_exponent;  ///< That of T.
    static constexpr int max_exponent10 = L::max_exponent10;  ///< That of T.
    static constexpr bool has_infinity = true;  ///< true.
    static constexpr bool has_quiet_NaN = true;  ///< true.
    static constexpr bool has_signaling_NaN = false;  ///< false: no operation is said to keep one.
    static constexpr bool is_iec559 = false;  ///< false: the operations are Kairn's kernels.
    static constexpr bool is_bounded = true;  ///< true.
    static constexpr bool is_modulo = false;  ///< false.
    static constexpr bool traps = false;  ///< false.
    static constexpr bool tinyness_before = L::tinyness_before;  ///< That of T.
    static constexpr std::float_round_style round_style = std::round_to_nearest;  ///< To nearest, as T.
    static constexpr E(min)() noexcept { return E((L::min)()); }  ///< The smallest positive normal number of T.
    static constexpr E(max)() noexcept { return E((L::max)()); }  ///< The largest finite number of T, Omega.
    static constexpr E lowest() noexcept { return E(L::lowest()); }  ///< -Omega.
    static constexpr E epsilon() noexcept { return E(L::epsilon()); }  ///< That of T, 2u.
    static constexpr E round_error() noexcept { return E(L::round_error()); }  ///< 1/2, as T.
    static constexpr E infinity() noexcept { return E(L::infinity()); }  ///< +inf.
    static constexpr E quiet_NaN() noexcept { return E(L::quiet_NaN()); }  ///< A quiet NaN.
    static constexpr E signaling_NaN() noexcept { return E(L::quiet_NaN()); }  ///< A quiet NaN (has_signaling_NaN is false).
    static constexpr E denorm_min() noexcept { return E(L::denorm_min()); }  ///< The smallest positive subnormal number, eta.
};

/// The properties of a two-limb number, a canonical pair (x0, x1), for T float or double. Written by
/// hand, from the definition of canonical: no kernel, and no statement is about them.
///
/// - digits: 2 p (106 for double, 48 for float). Every number m 2^e with an integer |m| < 2^(2p) is a
///   canonical pair where its leading limb is a normal number of T at least 2^p times the smallest
///   one: x0 = RN(m 2^e) and x1 = m 2^e - x0, which is at most half a gap of x0 and a multiple of 2^e.
///   Precision depends on magnitude (docs/developer/design/phase0/numbers.md): below that, fewer
///   bits, and min() is where full precision starts.
/// - min_exponent: that of T plus p, so that min() = 2^(min_exponent - 1) is 2^-969 for double and
///   2^-102 for float, the smallest power of two with every 2p-bit number at its magnitude a pair.
/// - max(): (Omega, the largest number of T below half a gap of Omega), the largest canonical pair:
///   (Omega, 2^970 - 2^917) for double; a second limb of half a gap would round x0 + x1 to 2^e_max.
/// - epsilon(): 2^(1 - digits), 2u^2, the gap above 1 at 2p bits. The next pair above 1 is
///   (1, eta), much closer: the numbers of two limbs have no fixed gap.
/// - round_error(): 2, in units of epsilon(): the largest relative bound of the operators +, - and
///   * of two limbs is about 4u^2 (that of x * y; x + y has 3u^2/(1 - 4u)), not a rounding to
///   nearest; round_style is round_indeterminate.
/// - has_denorm and has_denorm_loss, deprecated in C++23, are not given.
template <class T>
class std::numeric_limits<kairn::Expansion<T, 2>> {
    using L = std::numeric_limits<T>;
    using E = kairn::Expansion<T, 2>;

public:
    static constexpr bool is_specialized = true;  ///< true.
    static constexpr int digits = 2 * L::digits;  ///< 2p: 106 for double, 48 for float.
    static constexpr int digits10 = (digits - 1) * 30103 / 100000;  ///< floor((digits - 1) log10 2): 31, 14.
    static constexpr int max_digits10 = 2 + digits * 30103 / 100000;  ///< ceil(1 + digits log10 2): 33, 16.
    static constexpr bool is_signed = true;  ///< true.
    static constexpr bool is_integer = false;  ///< false.
    static constexpr bool is_exact = false;  ///< false.
    static constexpr int radix = 2;  ///< 2.
    static constexpr int min_exponent = L::min_exponent + L::digits;  ///< -968 for double, -101 for float.
    static constexpr int min_exponent10 = sizeof(T) == 8 ? -291 : -30;  ///< The least n with 10^n >= min(): -291, -30.
    static constexpr int max_exponent = L::max_exponent;  ///< That of T: 1024, 128.
    static constexpr int max_exponent10 = L::max_exponent10;  ///< That of T: 308, 38.
    static constexpr bool has_infinity = true;  ///< true: (+inf, 0).
    static constexpr bool has_quiet_NaN = true;  ///< true: (NaN, NaN).
    static constexpr bool has_signaling_NaN = false;  ///< false: no operation is said to keep one.
    static constexpr bool is_iec559 = false;  ///< false.
    static constexpr bool is_bounded = true;  ///< true.
    static constexpr bool is_modulo = false;  ///< false.
    static constexpr bool traps = false;  ///< false.
    static constexpr bool tinyness_before = L::tinyness_before;  ///< That of T.
    static constexpr std::float_round_style round_style = std::round_indeterminate;  ///< Not one rounding.
    /// 2^(min_exponent - 1): 2^-969 for double, 2^-102 for float.
    static constexpr E(min)() noexcept { return kairn::detail::limbs2(kairn::detail::pow2<T>(min_exponent - 1), T(0)); }
    /// (Omega, 2^(e_max - p - 1) - 2^(e_max - 2p - 1)): (Omega, 2^970 - 2^917) for double.
    static constexpr E(max)() noexcept {
        return kairn::detail::limbs2((L::max)(), T(kairn::detail::pow2<T>(L::max_exponent - L::digits - 1) -
                                                 kairn::detail::pow2<T>(L::max_exponent - 2 * L::digits - 1)));
    }
    static constexpr E lowest() noexcept { return kairn::detail::limbs2(-(max)().limb[0], -(max)().limb[1]); }  ///< -max().
    static constexpr E epsilon() noexcept { return kairn::detail::limbs2(kairn::detail::pow2<T>(1 - digits), T(0)); }  ///< 2^(1 - digits) = 2u^2.
    static constexpr E round_error() noexcept { return kairn::detail::limbs2(T(2), T(0)); }  ///< 2, in units of epsilon().
    static constexpr E infinity() noexcept { return kairn::detail::limbs2(L::infinity(), T(0)); }  ///< (+inf, 0).
    static constexpr E quiet_NaN() noexcept { return kairn::detail::limbs2(L::quiet_NaN(), L::quiet_NaN()); }  ///< (NaN, NaN).
    static constexpr E signaling_NaN() noexcept { return quiet_NaN(); }  ///< (NaN, NaN), quiet (has_signaling_NaN is false).
    static constexpr E denorm_min() noexcept { return kairn::detail::limbs2(L::denorm_min(), T(0)); }  ///< (eta, 0).
};
KAIRN_GEN_POP_WARNINGS
