/// @file
/// The round-up interval of four limbs: kairn::upward::Interval<T, 4>, T float or double, an interval
/// of bounds of four limbs of T (quad-double, quad-float) computed under the rounding mode upward
/// (docs/developer/design/upward-k.md, "Interface, tests, CI, documentation, benchmarks";
/// docs/concepts/upward.md). Requires the rounding mode upward set by kairn::upward::Scope and the
/// options of docs/concepts/upward.md (GCC and Clang -frounding-math), which the CMake target
/// kairn::upward adds, for every operation that rounds, as kairn/upward.hpp does; this header includes
/// kairn/upward2.hpp and, through it, kairn/upward.hpp, whose scopes, pass(), checks and self-check
/// serve the three types.
///
/// Proved: the 21 kernels of four limbs are machine-checked in the IEEE model (each struct of
/// namespace bounds of include/kairn/gen/upward4.hpp says so, for double and for float; the proofs
/// page lists their theorems), so no operation needs the kairn::unverified marker. What is proved is
/// the soundness of stage 1 of the design page ("Claims"): each result is a canonical state, empty
/// exactly when an operand is, containing every exact result on members of the operands, and bounded
/// only where the exact range is within MAX, on all values (zeros, infinities, NaN, overflow). Its
/// limits: the product of two intervals and the square (upward_mul_4, upward_sqr_4) are proved from
/// precision 4, which binary64 and binary32 meet, the other kernels at every precision (at precision
/// 1 those two statements are false: gen/tests/test_upward4.py pins the counterexamples); and no
/// statement of an arithmetic operation (the sums, the products, the width, the radius) claims how
/// close its result is to the exact one, only the conversions do. The width bound of the sum is
/// proved in the real model, for every number of limbs; that of the product is proved in the real
/// model at three and four limbs (at most 10752 u^4 |v| above the exact bound v at four limbs, from
/// precision 7), only under a condition on the operands' limbs (the heads' product at least 2^-814 in
/// binary64, 2^-34 in binary32, and the products of a head by a second limb at least 64 eta when both
/// second limbs are nonzero with a positive product), and is false outside it; neither is carried to
/// these kernels' statements yet.
///
/// Every operation runs one kernel of include/kairn/gen/upward4.hpp, generated from the listings
/// gen/kernels/upward_*_4.kernel, for double and for float (overloads of the same names), whose
/// statements are those of gen/claims_upward4.json; whether each is machine-checked is on the proofs
/// page (docs/proofs/index.md), and an operation whose kernel is not proved compiles only with the
/// kairn::unverified marker on an operand, as for one limb. No arithmetic is written here: the
/// members compute exact operations only (moves, sign changes, comparisons), and every operation that
/// rounds, upward or to nearest, is a static function of kairn::upward or is in an unnamed namespace,
/// of internal linkage, as for one and two limbs (the one-limb design page, "Linkage").
///
/// GCC and Clang only, on x86-64 with FMA (-mfma, or -march with it: the generated header refuses
/// the register form without it) and on arm64, or any target in the form of two numbers
/// (KAIRN_UPWARD_FORM_NUMBERS, with a correctly rounded std::fma and std::fmaf). MSVC is refused
/// below: the barriers of the four-limb kernels are those of GCC and Clang, as at two limbs. float
/// and double, as for one and two limbs; no operation mixes the two types.
///
/// What is not here, because no four-limb kernel computes it: division, square root, the hull and
/// the intersection, membership and inclusion, is_whole() and certainly_zero(), the comparisons,
/// the relations other than ieee1788::less and ieee1788::strictLess, is_singleton(), magnitude(),
/// mignitude() and the integer roundings, the conversion to the default type as a member, and the
/// functions on arrays of a negation or with a number. Each fails to compile with a message that
/// says so.
#pragma once

#if defined(_MSC_VER) && !defined(__clang__)
#error "kairn/upward4.hpp: the round-up interval of four limbs is for GCC and Clang: MSVC is not supported (docs/concepts/upward.md)"
#endif

#include "upward2.hpp"

// The kernels of four limbs, after the barriers of kairn/upward.hpp that they name (and the helpers
// of the two-limb kernels, which they include).
#include "gen/upward4.hpp"

#include <bit>
#include <cstddef>
#include <cstdint>
#include <limits>
#include <type_traits>

KAIRN_GEN_PUSH_WARNINGS
namespace kairn::upward {

// The four-limb types, partial specializations for float and double (a view read of const T).
// Hidden from Doxygen, which reads these declarations as undocumented variables; the definitions
// below carry the documentation.
/// @cond
template <class T>
    requires ::kairn::detail::limb<T>
class Interval<T, 4>;
template <class T>
    requires ::kairn::detail::limb<std::remove_const_t<T>>
struct View<T, 4>;
/// @endcond

namespace detail {

// The interval of four limbs, which only the functions of this header read and write: its four
// registers R_i = (u_i, n_i), i = 0 to 3, lane 0 the upper bound's limb and lane 1 the negated lower
// bound's.
struct access4 {
    template <class T>
    static KAIRN_FORCEINLINE pair<T> r0(const Interval<T, 4>& x) noexcept;
    template <class T>
    static KAIRN_FORCEINLINE pair<T> r1(const Interval<T, 4>& x) noexcept;
    template <class T>
    static KAIRN_FORCEINLINE pair<T> r2(const Interval<T, 4>& x) noexcept;
    template <class T>
    static KAIRN_FORCEINLINE pair<T> r3(const Interval<T, 4>& x) noexcept;
    template <class T>
    static KAIRN_FORCEINLINE Interval<T, 4> make(const pair<T>& z0, const pair<T>& z1, const pair<T>& z2,
                                                 const pair<T>& z3) noexcept;
};
// The four registers of X, as the arguments of a kernel.
#define KAIRN_DETAIL_UPWARD4_REGS(X) \
    access4::r0(X), access4::r1(X), access4::r2(X), access4::r3(X)

// Whether X is the round-up interval of four limbs, marked or not.
template <class X>
struct is_upward4_t : std::false_type {};
template <class T>
struct is_upward4_t<Interval<T, 4>> : std::true_type {};
template <class X>
struct is_upward4_t<::kairn::Unverified<X>> : is_upward4_t<X> {};
template <class X>
concept upward4_interval = is_upward4_t<std::remove_cvref_t<X>>::value;
template <class X, class Y>
concept marked_pair4 = (::kairn::detail::marked<X> || ::kairn::detail::marked<Y>) && (upward4_interval<X> || upward4_interval<Y>);
template <class X, class Y>
concept marked_rhs4 = ::kairn::detail::marked<Y> && !::kairn::detail::marked<X> && upward4_interval<X>;
// An operand list that holds an interval of four limbs: the operations it does not have.
template <class... X>
concept any_upward4 = (upward4_interval<X> || ...);

// --- Canonical states -----------------------------------------------------------------------------
//
// The states of four limbs (the design page, "Values"): the empty set, u_0 and n_0 quiet NaNs and the
// later limbs NaNs or zeros; otherwise two upper expansions (u_0, ..., u_3) of value b and
// (n_0, ..., n_3) of value -a, each adjacent pair an upper pair of kairn/upward2.hpp (h = RU(h + l):
// upper_pair), a head +inf or +-MAX with zero later limbs, and a <= b. The pairs are tested exactly
// as at two limbs (comparisons, the neighbours of a number by its bits, the difference of two
// neighbours), so a comparison reads a subnormal limb as zero under flush to zero, which the callers
// check first (check_exact, check_upward); the order of the bounds is the sign of the sum of the
// eight limbs, computed exactly in integers.

// The sign of the exact sum of the n finite numbers v[0..n), -1, 0 or 1: each number m 2^e (an integer
// significand m below 2^p, p = 53 in binary64 and 24 in binary32) added to or subtracted from a two's
// complement integer of words of 64 bits in units of the smallest subnormal number, eta: 34 words in
// units of 2^-1074 in binary64 (its bits 0 to 2097 hold any finite number), 5 words in units of 2^-149
// in binary32 (its bits 0 to 276), and a sum of up to eight stays far below its sign bit. Integers
// only: exact in every rounding mode and under flush to zero. For the checks of a checked build (the
// order of the bounds below).
template <class T>
inline int exact_sum_sign(const T* v, int n) noexcept {
    using bits = typename format2<T>::bits;
    constexpr int width = static_cast<int>(sizeof(T)) * 8;            // 64 or 32
    constexpr int fraction = std::numeric_limits<T>::digits - 1;      // 52 or 23
    constexpr bits exponent_mask = (bits(1) << (width - 1 - fraction)) - 1;  // 0x7ff or 0xff
    constexpr int words = sizeof(T) == 8 ? 34 : 5;
    std::uint64_t w[words] = {};
    for (int k = 0; k < n; ++k) {
        const bits b = std::bit_cast<bits>(v[k]);
        const int be = static_cast<int>((b >> fraction) & exponent_mask);
        std::uint64_t m = static_cast<std::uint64_t>(b & ((bits(1) << fraction) - 1));
        int e = 0;   // the weight of m's lowest bit, in units of eta
        if (be != 0) {
            m |= std::uint64_t(1) << fraction;
            e = be - 1;
        }
        if (m == 0) continue;
        const int q = e / 64, r = e % 64;
        const std::uint64_t parts[2] = {m << r, r ? m >> (64 - r) : 0};
        const bool negative = (b >> (width - 1)) != 0;
        for (int j = 0; j < 2; ++j) {
            std::uint64_t c = parts[j];
            for (int i = q + j; i < words && c != 0; ++i) {
                const std::uint64_t old = w[i];
                if (negative) {
                    w[i] = old - c;
                    c = old < c ? 1 : 0;
                } else {
                    w[i] = old + c;
                    c = w[i] < old ? 1 : 0;
                }
            }
        }
    }
    if ((w[words - 1] >> 63) != 0) return -1;
    for (int i = 0; i < words; ++i)
        if (w[i] != 0) return 1;
    return 0;
}

// Whether the limbs u[0..3] of the upper bound and n[0..3] of the negated lower bound are a canonical
// state of four limbs.
template <class T>
inline bool canonical4(const T* u, const T* n) noexcept {
    if (u[0] != u[0] || n[0] != n[0]) {
        if (!quiet_nan(u[0]) || !quiet_nan(n[0])) return false;
        for (int i = 1; i < 4; ++i)
            if (!(u[i] != u[i] || u[i] == 0) || !(n[i] != n[i] || n[i] == 0)) return false;
        return true;
    }
    // Each adjacent pair an upper pair: with a head +inf, +-MAX or zero, the later limbs zero.
    for (int i = 0; i < 3; ++i)
        if (!upper_pair(u[i], u[i + 1]) || !upper_pair(n[i], n[i + 1])) return false;
    constexpr T inf = std::numeric_limits<T>::infinity();
    if (u[0] == inf || n[0] == inf) return true;
    // Not crossed: b + (-a) >= 0, the sum of the eight limbs.
    const T all[8] = {u[0], u[1], u[2], u[3], n[0], n[1], n[2], n[3]};
    return exact_sum_sign(all, 8) >= 0;
}
// The same of the limbs in memory order, (u0, n0, u1, n1, u2, n2, u3, n3).
template <class T>
inline bool canonical4(const T* p) noexcept {
    const T u[4] = {p[0], p[2], p[4], p[6]}, n[4] = {p[1], p[3], p[5], p[7]};
    return canonical4(u, n);
}
template <class T>
inline bool canonical4(const Interval<T, 4>& x) noexcept;

// --- The checks of a checked build (KAIRN_CHECKS), as for one and two limbs ------------------------

KAIRN_DETAIL_COLD inline void report_operand4() noexcept {
    report("an interval given to an operation of kairn/upward4.hpp is not canonical: its limbs (u0, n0, u1, n1, u2, "
           "n2, u3, n3) are neither the empty set (u0 and n0 quiet NaNs, the later limbs NaNs or zeros) nor two "
           "upper expansions, each adjacent pair (h, l) with h = RU(h + l), of the bounds of an interval, so no "
           "guarantee applies to the result");
}
KAIRN_DETAIL_COLD inline void report_limbs4() noexcept {
    report("kairn::upward::Interval<T, 4>::from_limbs: the limbs (u0, n0, u1, n1, u2, n2, u3, n3) are not those "
           "of a canonical state (the empty set: u0 and n0 quiet NaNs, the later limbs NaNs or zeros; or two upper "
           "expansions, each adjacent pair (h, l) with h = RU(h + l), of the bounds of an interval)");
}
KAIRN_DETAIL_COLD inline void report_default4() noexcept {
    report("kairn::upward::from_interval<4>(kairn::Interval<T, 2>): the interval converted is not canonical (the "
           "empty set (+inf, -inf), or bounds lo <= hi, neither a NaN, with lo < +inf, hi > -inf and each canonical)");
}
KAIRN_DETAIL_COLD inline void report_element4() noexcept {
    report("a function on arrays of kairn/upward4.hpp: an element (u0[i], ..., u3[i], n0[i], ..., n3[i]) of a view "
           "read is not a canonical state, so no guarantee applies to the result");
}

template <class T>
KAIRN_FORCEINLINE void check_rounding([[maybe_unused]] const Interval<T, 4>& x) noexcept {
#if KAIRN_CHECKS
    if (check_upward() && !canonical4(x)) report_operand4();
#endif
}
template <class T>
KAIRN_FORCEINLINE void check_rounding([[maybe_unused]] const Interval<T, 4>& x,
                                      [[maybe_unused]] const Interval<T, 4>& y) noexcept {
#if KAIRN_CHECKS
    if (check_upward() && !(canonical4(x) && canonical4(y))) report_operand4();
#endif
}
template <class T>
KAIRN_FORCEINLINE void check_operand([[maybe_unused]] const Interval<T, 4>& x) noexcept {
#if KAIRN_CHECKS
    if (check_exact() && !canonical4(x)) report_operand4();
#endif
}

// --- The exact operations, one kernel each (external linkage: the same in every file) -------------

// Declared here for the members of the type, defined after it.
// The interval of two numbers (upward_make_4): every pair of values is accepted.
template <class T>
KAIRN_FORCEINLINE Interval<T, 4> make4(T lo, T hi) noexcept;
// The state of a one-limb interval (upward_from_upward1_4): the same set, later limbs zero.
template <class T>
KAIRN_FORCEINLINE Interval<T, 4> from_upward1_4(const Interval<T, 1>& x) noexcept;
// The state of a two-limb interval (upward_from_upward2_4): the same set, third and fourth limbs zero.
template <class T>
KAIRN_FORCEINLINE Interval<T, 4> from_upward2_4(const Interval<T, 2>& x) noexcept;
template <class T>
KAIRN_FORCEINLINE T lower(const Interval<T, 4>& x) noexcept;
template <class T>
KAIRN_FORCEINLINE T upper(const Interval<T, 4>& x) noexcept;
template <class T>
KAIRN_FORCEINLINE bool is_empty(const Interval<T, 4>& x) noexcept;
template <class T>
KAIRN_FORCEINLINE bool positive(const Interval<T, 4>& x) noexcept;
template <class T>
KAIRN_FORCEINLINE bool negative(const Interval<T, 4>& x) noexcept;
template <class T>
KAIRN_FORCEINLINE bool contains_zero(const Interval<T, 4>& x) noexcept;
template <class T>
KAIRN_FORCEINLINE bool is_common(const Interval<T, 4>& x) noexcept;

}  // namespace detail

// --- The type -------------------------------------------------------------------------------------

/// An interval of T, float or double, kept as two upper expansions of four limbs of T and computed
/// under the rounding mode upward: the round-up interval of four limbs, an opt-in alternative to the
/// default intervals used only for speed (docs/developer/design/upward-k.md, docs/concepts/upward.md).
/// Requires the rounding mode upward set by kairn::upward::Scope and the options of
/// docs/concepts/upward.md (GCC and Clang -frounding-math) for every operation that rounds.
///
/// A value is the interval [a, b] kept as two upper expansions, (u_0, u_1, u_2, u_3) of value b and
/// (n_0, n_1, n_2, n_3) of value -a, the stored values being the bounds exactly; an expansion is
/// upper-normalized pair by pair, z_i = RU(z_i + z_{i+1}), that is each later limb at most zero and
/// smaller in magnitude than the gap below the limb before (the design page, "Values"). In
/// registers, R_i = (u_i, n_i), lane 0 the upper bound, as Interval<T> holds (u, n); in memory
/// u0, n0, u1, n1, u2, n2, u3, n3. The canonical states: the empty set, u_0 and n_0 quiet NaNs, the
/// later limbs NaNs or zeros; a nonempty interval, each expansion upper-normalized with finite limbs,
/// or (+inf, 0, 0, 0) for an unbounded side, a head +-MAX with zero later limbs, and a <= b; the
/// whole line (+inf, 0, 0, 0), (+inf, 0, 0, 0). A head is never -inf, a later limb never infinite. As
/// for the default interval, the members are real numbers. Every operation returns a canonical state
/// and requires canonical operands (checked when KAIRN_CHECKS is 1).
///
/// What an operation guarantees is its kernel's statement (gen/claims_upward4.json; the design page,
/// "Claims", stage 1), the same for both formats, machine-checked for every kernel (the proofs page,
/// docs/proofs/index.md; the product and the square from precision 4): the result is canonical, empty
/// exactly when an operand is, and contains every value of the operation on members of the operands
/// (0 times infinity being 0, as the members are real numbers), and a bound is finite only where the
/// exact one is within MAX. No bound of the width is stated (stage 2 of the design page): near MAX a
/// bound may become infinite where the exact one is finite, and a result may be wider than four limbs
/// could hold.
///
/// No conversion between this type and another interval is implicit, nor between the two formats:
/// Interval<T, 4>(x) of a one-limb or two-limb x of the same T, Interval<T>(y) and Interval<T, 2>(y)
/// of a four-limb y are exact (the narrower ones the first limbs, the tightest narrower states around
/// y); from the default kairn::Interval<T, 2>, kairn::upward::from_interval<4>(x) rounds upward
/// (inside a Scope), and to it kairn::upward::to_interval(y) rounds to nearest (outside every upward
/// scope). Copyable; external linkage, so that files pass intervals to one another; every member
/// computes only exact operations. A partial specialization for T float or double, so that any other
/// T refuses to compile.
template <class T>
    requires ::kairn::detail::limb<T>
class Interval<T, 4> {
    using pair_type = detail::pair<T>;
    pair_type r0_, r1_, r2_, r3_;

    friend struct detail::access4;
    Interval(detail::raw_t, const pair_type& z0, const pair_type& z1, const pair_type& z2, const pair_type& z3) noexcept
        : r0_(z0), r1_(z1), r2_(z2), r3_(z3) {}

public:
    /// The point 0: [0, 0], every limb +0. Exact; checks nothing.
    Interval() noexcept
        : r0_(detail::kernels::pair_make(T(0), T(0))), r1_(detail::kernels::pair_make(T(0), T(0))),
          r2_(detail::kernels::pair_make(T(0), T(0))), r3_(detail::kernels::pair_make(T(0), T(0))) {}
    /// [a, a] (kernel upward_make_4 on (a, a)): the whole line for a NaN or an infinite a, as
    /// kairn::Interval<T, 2>(a). Exact.
    Interval(T a) noexcept
        requires detail::proved<detail::status::upward_make_4, T>
        : Interval(detail::make4(a, a)) {}
    /// The same with a marked operand: see kairn::Unverified.
    explicit Interval(::kairn::Unverified<T> a) noexcept : Interval(detail::make4(a.value, a.value)) {}
    /// The interval of two bounds (kernel upward_make_4), with the cases of Interval<T>(lo, hi):
    /// the whole line when a bound is a NaN and when both are the same infinity, the empty set when
    /// lo > hi, otherwise [lo, hi] with later limbs zero, the half-lines and the whole line included.
    /// Every pair of values is accepted. Exact.
    Interval(T lo, T hi) noexcept
        requires detail::proved<detail::status::upward_make_4, T>
        : Interval(detail::make4(lo, hi)) {}
    /// The same with a marked lower bound.
    Interval(::kairn::Unverified<T> lo, T hi) noexcept : Interval(detail::make4(lo.value, hi)) {}
    /// The same set as Interval(lo, hi), under the name of kairn::Interval<T, 2>::from_bounds.
    [[nodiscard]] static Interval from_bounds(T lo, T hi) noexcept
        requires detail::proved<detail::status::upward_make_4, T>
    {
        return detail::make4(lo, hi);
    }
    /// The same with a marked lower bound.
    [[nodiscard]] static Interval from_bounds(::kairn::Unverified<T> lo, T hi) noexcept {
        return detail::make4(lo.value, hi);
    }
    /// The one-limb round-up interval X of the same T as four limbs (kernel upward_from_upward1_4):
    /// the same set, its expansions (u, 0, 0, 0) and (n, 0, 0, 0). X must be canonical (checked when
    /// KAIRN_CHECKS is 1). Exact. Explicit: a conversion by name. The conversion back is the explicit
    /// constructor of Interval<T>.
    explicit Interval(const Interval<T, 1>& x) noexcept
        requires detail::proved<detail::status::upward_from_upward1_4, T>
        : Interval(detail::from_upward1_4(x)) {}
    /// The same with a marked operand.
    explicit Interval(const ::kairn::Unverified<Interval<T, 1>>& x) noexcept
        : Interval(detail::from_upward1_4(x.value)) {}
    /// The round-up interval of two limbs X of the same T as four limbs (kernel
    /// upward_from_upward2_4): the same set, each upper pair (h, l) the expansion (h, l, 0, 0). X must
    /// be canonical (checked when KAIRN_CHECKS is 1). Exact. Explicit: a conversion by name. The
    /// conversion back is the explicit constructor of Interval<T, 2>.
    explicit Interval(const Interval<T, 2>& x) noexcept
        requires detail::proved<detail::status::upward_from_upward2_4, T>
        : Interval(detail::from_upward2_4(x)) {}
    /// The same with a marked operand.
    explicit Interval(const ::kairn::Unverified<Interval<T, 2>>& x) noexcept
        : Interval(detail::from_upward2_4(x.value)) {}
    /// The default kairn::Interval<T, 2> is not converted by a constructor: the conversion rounds
    /// upward, so it is kairn::upward::from_interval<4>(x), a function of internal linkage, inside a
    /// kairn::upward::Scope.
    template <class U>
        requires std::is_same_v<U, ::kairn::Interval<T, 2>>
    explicit Interval(const U&) noexcept {
        static_assert(detail::no_kernel<U>,
                      "kairn::upward::Interval<T, 4> has no constructor from kairn::Interval<T, 2>: the conversion "
                      "rounds upward, so it is kairn::upward::from_interval<4>(x), inside a kairn::upward::Scope");
    }

    /// The empty set: every limb a quiet NaN. Checks nothing.
    [[nodiscard]] static Interval empty() noexcept {
        constexpr T nan = std::numeric_limits<T>::quiet_NaN();
        const pair_type z = detail::kernels::pair_make(nan, nan);
        return Interval(detail::raw, z, z, z, z);
    }
    /// The whole line, (+inf, 0, 0, 0), (+inf, 0, 0, 0). Checks nothing.
    [[nodiscard]] static Interval whole() noexcept {
        constexpr T inf = std::numeric_limits<T>::infinity();
        const pair_type zero = detail::kernels::pair_make(T(0), T(0));
        return Interval(detail::raw, detail::kernels::pair_make(inf, inf), zero, zero, zero);
    }
    /// The interval whose limbs are (p[0], ..., p[7]) = (u0, n0, u1, n1, u2, n2, u3, n3), four loads
    /// of the registers: how a program moves an interval through its own storage. Precondition: a
    /// canonical state, as an operation returns it (checked when KAIRN_CHECKS is 1, after flush to
    /// zero; not otherwise, and then no guarantee applies to the results, with no undefined
    /// behavior). The round trip to_limbs of from_limbs gives every bit back.
    [[nodiscard]] static Interval from_limbs(const T* p) noexcept {
#if KAIRN_CHECKS
        if (detail::check_exact() && !detail::canonical4(p)) detail::report_limbs4();
#endif
        return Interval(detail::raw, detail::kernels::pair_load(p), detail::kernels::pair_load(p + 2),
                        detail::kernels::pair_load(p + 4), detail::kernels::pair_load(p + 6));
    }
    /// Writes the limbs (u0, n0, u1, n1, u2, n2, u3, n3) to p[0] to p[7], four stores of the
    /// registers. Checks nothing.
    void to_limbs(T* p) const noexcept {
        detail::kernels::pair_store(p, r0_);
        detail::kernels::pair_store(p + 2, r1_);
        detail::kernels::pair_store(p + 4, r2_);
        detail::kernels::pair_store(p + 6, r3_);
    }

    /// The lower bound rounded down to a number (kernel upward_bounds_4): -n_0, -inf when unbounded
    /// below, +inf for the empty set, as kairn::Interval<T, 1>::lower(). Exact.
    T lower() const noexcept
        requires detail::proved<detail::status::upward_bounds_4, T>
    {
        return detail::lower(*this);
    }
    /// The upper bound rounded up to a number (kernel upward_bounds_4): u_0, +inf when unbounded
    /// above, -inf for the empty set. Exact.
    T upper() const noexcept
        requires detail::proved<detail::status::upward_bounds_4, T>
    {
        return detail::upper(*this);
    }
    /// Whether this is the empty set (kernel upward_empty_4): NaN heads. Exact.
    bool is_empty() const noexcept
        requires detail::proved<detail::status::upward_empty_4, T>
    {
        return detail::is_empty(*this);
    }
    /// Whether this is a nonempty bounded interval: both heads finite, from their bit patterns, so
    /// false for the empty set, the whole line and the half-lines. A test written here, as the
    /// one-limb type's, with no kernel, and not machine-checked; is_common() gives the same answer
    /// from a kernel. Checks nothing.
    bool is_finite() const noexcept {
        return ::kairn::detail::finite(detail::kernels::pair_upper(r0_)) &&
               ::kairn::detail::finite(detail::kernels::pair_nlower(r0_));
    }
    /// Whether this is a common interval of IEEE 1788 (isCommonInterval): nonempty and bounded,
    /// both heads below +inf (kernel upward_common_4; the later limbs are not read). The answer of
    /// is_finite(), proved. Exact.
    bool is_common() const noexcept
        requires detail::proved<detail::status::upward_common_4, T>
    {
        return detail::is_common(*this);
    }
    /// Whether every member is positive and the interval is not empty (kernel upward_positive_4):
    /// n_0 < 0. Exact; false for the empty set.
    bool certainly_positive() const noexcept
        requires detail::proved<detail::status::upward_positive_4, T>
    {
        return detail::positive(*this);
    }
    /// Whether every member is negative and the interval is not empty (kernel upward_negative_4):
    /// u_0 < 0. Exact; false for the empty set.
    bool certainly_negative() const noexcept
        requires detail::proved<detail::status::upward_negative_4, T>
    {
        return detail::negative(*this);
    }
    /// Whether 0 is a member (kernel upward_zero_4): n_0 >= 0 and u_0 >= 0. Exact; false for the
    /// empty set.
    bool contains_zero() const noexcept
        requires detail::proved<detail::status::upward_zero_4, T>
    {
        return detail::contains_zero(*this);
    }

    /// Not here: the conversion to the default type rounds to nearest, so it is
    /// kairn::upward::to_interval(x), of internal linkage, outside every upward scope.
    template <class... A>
    void to_interval(const A&...) const noexcept {
        static_assert(detail::no_kernel<A...>,
                      "kairn::upward::Interval<T, 4>::to_interval() does not exist: the conversion rounds to "
                      "nearest, so it is kairn::upward::to_interval(x), outside every kairn::upward::Scope");
    }
    /// Not here: no four-limb kernel computes it (docs/concepts/upward.md).
    template <class... A>
    void is_whole(const A&...) const noexcept {
        static_assert(detail::no_kernel<A...>, "kairn::upward::Interval<T, 4> has no is_whole(): no four-limb "
                                               "kernel computes it (docs/concepts/upward.md)");
    }
    /// Not here: no four-limb kernel computes it; contains_zero() is the test of 0.
    template <class... A>
    void certainly_zero(const A&...) const noexcept {
        static_assert(detail::no_kernel<A...>, "kairn::upward::Interval<T, 4> has no certainly_zero(): no "
                                               "four-limb kernel computes it (docs/concepts/upward.md)");
    }
    /// Not here: no four-limb kernel computes it; contains_zero() is the test of 0.
    template <class... A>
    void contains(const A&...) const noexcept {
        static_assert(detail::no_kernel<A...>, "kairn::upward::Interval<T, 4> has no contains(): no four-limb "
                                               "kernel computes it (docs/concepts/upward.md)");
    }
    /// Not here: no four-limb kernel computes it.
    template <class... A>
    void hull(const A&...) const noexcept {
        static_assert(detail::no_kernel<A...>, "kairn::upward::Interval<T, 4> has no hull(): no four-limb "
                                               "kernel computes it (docs/concepts/upward.md)");
    }
    /// Not here: no four-limb kernel computes it.
    template <class... A>
    void intersection(const A&...) const noexcept {
        static_assert(detail::no_kernel<A...>, "kairn::upward::Interval<T, 4> has no intersection(): no "
                                               "four-limb kernel computes it (docs/concepts/upward.md)");
    }    /// Not here (stage S1): no four-limb kernel computes it; a singleton needs the exact sum of the
    /// limbs of both bounds (docs/concepts/upward.md).
    template <class... A>
    void is_singleton(const A&...) const noexcept {
        static_assert(detail::no_kernel<A...>, "kairn::upward::Interval<T, 4> has no is_singleton(): no "
                                               "four-limb kernel computes it (docs/concepts/upward.md)");
    }
    /// Not here (stage S1): no four-limb kernel computes it; kairn::upward::abs(x).upper() bounds it.
    template <class... A>
    void magnitude(const A&...) const noexcept {
        static_assert(detail::no_kernel<A...>, "kairn::upward::Interval<T, 4> has no magnitude(): no "
                                               "four-limb kernel computes it (docs/concepts/upward.md)");
    }
    /// Not here (stage S1): no four-limb kernel computes it; kairn::upward::abs(x).lower() bounds it.
    template <class... A>
    void mignitude(const A&...) const noexcept {
        static_assert(detail::no_kernel<A...>, "kairn::upward::Interval<T, 4> has no mignitude(): no "
                                               "four-limb kernel computes it (docs/concepts/upward.md)");
    }
};

/// A view of n states of four limbs in eight plain arrays, owning nothing: u[0][k] to u[3][k] the
/// upper expansion and n[0][k] to n[3][k] the expansion of the negated lower bound of element k (the
/// design page, "Interface, tests, CI, documentation, benchmarks"). T is float or double for a view
/// written, const float or const double for a view read; a view of T converts to a view of const T.
/// External linkage.
template <class T>
    requires ::kairn::detail::limb<std::remove_const_t<T>>
struct View<T, 4> {
    T* u[4];              ///< The limbs of the upper bounds, u[i] limb i of every element.
    T* n[4];              ///< The limbs of the negated lower bounds.
    std::size_t size;     ///< The number of elements.
    /// The view of n elements of the eight arrays.
    View(T* u0, T* u1, T* u2, T* u3, T* n0, T* n1, T* n2, T* n3, std::size_t count) noexcept
        : u{u0, u1, u2, u3}, n{n0, n1, n2, n3}, size(count) {}
    /// A view read of the arrays of a view written.
    template <class U>
        requires(std::is_same_v<const U, T> && !std::is_same_v<U, T>)
    View(const View<U, 4>& v) noexcept
        : u{v.u[0], v.u[1], v.u[2], v.u[3]}, n{v.n[0], v.n[1], v.n[2], v.n[3]}, size(v.size) {}
};

}  // namespace kairn::upward

namespace kairn {

/// The marked form of a round-up interval of four limbs: see kairn::Unverified. The members without
/// an operand, reached on the marked interval itself: kairn::unverified(x).lower(), ...
template <class T>
struct Unverified<upward::Interval<T, 4>> {
    upward::Interval<T, 4> value;  ///< The operand.
    /// x.lower() of the operand, in every state of its kernel.
    T lower() const noexcept { return upward::detail::lower(value); }
    /// x.upper() of the operand.
    T upper() const noexcept { return upward::detail::upper(value); }
    /// x.is_empty() of the operand.
    bool is_empty() const noexcept { return upward::detail::is_empty(value); }
    /// x.certainly_positive() of the operand.
    bool certainly_positive() const noexcept { return upward::detail::positive(value); }
    /// x.certainly_negative() of the operand.
    bool certainly_negative() const noexcept { return upward::detail::negative(value); }
    /// x.contains_zero() of the operand.
    bool contains_zero() const noexcept { return upward::detail::contains_zero(value); }
    /// x.is_common() of the operand.
    bool is_common() const noexcept { return upward::detail::is_common(value); }
};
/// Marks x as an operand of an operation whose proof is not checked yet; see kairn::Unverified.
template <class T>
KAIRN_FORCEINLINE Unverified<upward::Interval<T, 4>> unverified(const upward::Interval<T, 4>& x) noexcept {
    return {x};
}

/// The marked form of a view of four limbs read by a function on arrays of kairn/upward4.hpp.
template <class T>
struct Unverified<upward::View<T, 4>> {
    upward::View<T, 4> value;  ///< The operand.
};
/// Marks the view x of four limbs, read by a function on arrays (as its first input), as an operand
/// of an operation whose proof is not checked yet; a view of T becomes a view of const T.
template <class T>
KAIRN_FORCEINLINE Unverified<upward::View<const std::remove_const_t<T>, 4>> unverified(const upward::View<T, 4>& x) noexcept {
    return {x};
}

}  // namespace kairn

namespace kairn::upward {

namespace detail {

template <class T>
KAIRN_FORCEINLINE pair<T> access4::r0(const Interval<T, 4>& x) noexcept {
    return x.r0_;
}
template <class T>
KAIRN_FORCEINLINE pair<T> access4::r1(const Interval<T, 4>& x) noexcept {
    return x.r1_;
}
template <class T>
KAIRN_FORCEINLINE pair<T> access4::r2(const Interval<T, 4>& x) noexcept {
    return x.r2_;
}
template <class T>
KAIRN_FORCEINLINE pair<T> access4::r3(const Interval<T, 4>& x) noexcept {
    return x.r3_;
}
template <class T>
KAIRN_FORCEINLINE Interval<T, 4> access4::make(const pair<T>& z0, const pair<T>& z1, const pair<T>& z2,
                                               const pair<T>& z3) noexcept {
    return Interval<T, 4>(raw, z0, z1, z2, z3);
}

template <class T>
inline bool canonical4(const Interval<T, 4>& x) noexcept {
    T p[8];
    x.to_limbs(p);
    return canonical4(static_cast<const T*>(p));
}

template <class T>
KAIRN_FORCEINLINE Interval<T, 4> make4(T lo, T hi) noexcept {
    check_exact();
    pair<T> z0{}, z1{}, z2{}, z3{};
    kernels::upward_make_4(lo, hi, z0, z1, z2, z3);
    return access4::make<T>(z0, z1, z2, z3);
}
template <class T>
KAIRN_FORCEINLINE Interval<T, 4> from_upward1_4(const Interval<T, 1>& x) noexcept {
    check_operand(x);
    pair<T> z0{}, z1{}, z2{}, z3{};
    kernels::upward_from_upward1_4(access::get(x), z0, z1, z2, z3);
    return access4::make<T>(z0, z1, z2, z3);
}
template <class T>
KAIRN_FORCEINLINE Interval<T, 4> from_upward2_4(const Interval<T, 2>& x) noexcept {
    check_operand(x);
    pair<T> z0{}, z1{}, z2{}, z3{};
    kernels::upward_from_upward2_4(access2::heads(x), access2::tails(x), z0, z1, z2, z3);
    return access4::make<T>(z0, z1, z2, z3);
}
// The heads as one limb (upward_to_upward1_4): the narrowest one-limb interval around X.
template <class T>
KAIRN_FORCEINLINE Interval<T, 1> to_upward1_4(const Interval<T, 4>& x) noexcept {
    check_operand(x);
    pair<T> z{};
    kernels::upward_to_upward1_4(KAIRN_DETAIL_UPWARD4_REGS(x), z);
    return access::make<T>(z);
}
template <class T>
    requires ::kairn::detail::limb<T>
struct narrowing<T, 4> {
    static constexpr bool proved = status::upward_to_upward1_4<T>::proved;
    static KAIRN_FORCEINLINE Interval<T, 1> run(const Interval<T, 4>& x) noexcept { return to_upward1_4(x); }
};
// The first two limbs (upward_to_upward2_4): the narrowest two-limb interval around X.
template <class T>
KAIRN_FORCEINLINE Interval<T, 2> to_upward2_4(const Interval<T, 4>& x) noexcept {
    check_operand(x);
    pair<T> h{}, l{};
    kernels::upward_to_upward2_4(KAIRN_DETAIL_UPWARD4_REGS(x), h, l);
    return access2::make<T>(h, l);
}
template <class T>
    requires ::kairn::detail::limb<T>
struct narrowing2<T, 4> {
    static constexpr bool proved = status::upward_to_upward2_4<T>::proved;
    static KAIRN_FORCEINLINE Interval<T, 2> run(const Interval<T, 4>& x) noexcept { return to_upward2_4(x); }
};
// The bounds of one limb (upward_bounds_4): -n_0 and u_0, +inf and -inf for the empty set.
template <class T>
KAIRN_FORCEINLINE void bounds(const Interval<T, 4>& x, T& lo, T& hi) noexcept {
    check_operand(x);
    kernels::upward_bounds_4(KAIRN_DETAIL_UPWARD4_REGS(x), lo, hi);
}
template <class T>
KAIRN_FORCEINLINE T lower(const Interval<T, 4>& x) noexcept {
    T lo = 0, hi = 0;
    bounds(x, lo, hi);
    return lo;
}
template <class T>
KAIRN_FORCEINLINE T upper(const Interval<T, 4>& x) noexcept {
    T lo = 0, hi = 0;
    bounds(x, lo, hi);
    return hi;
}
// -X (upward_neg_4): the two expansions exchanged.
template <class T>
KAIRN_FORCEINLINE Interval<T, 4> neg(const Interval<T, 4>& x) noexcept {
    check_operand(x);
    pair<T> z0{}, z1{}, z2{}, z3{};
    kernels::upward_neg_4(KAIRN_DETAIL_UPWARD4_REGS(x), z0, z1, z2, z3);
    return access4::make<T>(z0, z1, z2, z3);
}
// The predicates, each one kernel with one mask.
#define KAIRN_DETAIL_UPWARD4_PREDICATE(NAME, KERNEL)                         \
    template <class T>                                                       \
    KAIRN_FORCEINLINE bool NAME(const Interval<T, 4>& x) noexcept {         \
        check_operand(x);                                                    \
        bool m = false;                                                      \
        kernels::KERNEL(KAIRN_DETAIL_UPWARD4_REGS(x), m);                    \
        return m;                                                            \
    }
KAIRN_DETAIL_UPWARD4_PREDICATE(is_empty, upward_empty_4)
KAIRN_DETAIL_UPWARD4_PREDICATE(positive, upward_positive_4)
KAIRN_DETAIL_UPWARD4_PREDICATE(negative, upward_negative_4)
KAIRN_DETAIL_UPWARD4_PREDICATE(contains_zero, upward_zero_4)
KAIRN_DETAIL_UPWARD4_PREDICATE(is_common, upward_common_4)
#undef KAIRN_DETAIL_UPWARD4_PREDICATE
// The exact operations of stage S1 (docs/developer/design/upward-multi.md, "The exact operations of
// stage S1"), each one kernel of comparisons and selections, the same result in every mode: |X|, the
// minimum and the maximum of two intervals (is_common above), and the relations less and strictLess
// of IEEE 1788.
template <class T>
KAIRN_FORCEINLINE Interval<T, 4> abs(const Interval<T, 4>& x) noexcept {
    check_operand(x);
    pair<T> z0{}, z1{}, z2{}, z3{};
    kernels::upward_abs_4(KAIRN_DETAIL_UPWARD4_REGS(x), z0, z1, z2, z3);
    return access4::make<T>(z0, z1, z2, z3);
}
#define KAIRN_DETAIL_UPWARD4_SELECTION(NAME, KERNEL)                                                     \
    template <class T>                                                                                  \
    KAIRN_FORCEINLINE Interval<T, 4> NAME(const Interval<T, 4>& x, const Interval<T, 4>& y) noexcept {  \
        check_operand(x);                                                                               \
        check_operand(y);                                                                               \
        pair<T> z0{}, z1{}, z2{}, z3{};                                                                 \
        kernels::KERNEL(KAIRN_DETAIL_UPWARD4_REGS(x), KAIRN_DETAIL_UPWARD4_REGS(y), z0, z1, z2, z3);   \
        return access4::make<T>(z0, z1, z2, z3);                                                        \
    }
KAIRN_DETAIL_UPWARD4_SELECTION(minimum, upward_min_4)
KAIRN_DETAIL_UPWARD4_SELECTION(maximum, upward_max_4)
#undef KAIRN_DETAIL_UPWARD4_SELECTION
#define KAIRN_DETAIL_UPWARD4_RELATION(NAME, KERNEL)                                             \
    template <class T>                                                                         \
    KAIRN_FORCEINLINE bool NAME(const Interval<T, 4>& x, const Interval<T, 4>& y) noexcept {   \
        check_operand(x);                                                                      \
        check_operand(y);                                                                      \
        bool m = false;                                                                        \
        kernels::KERNEL(KAIRN_DETAIL_UPWARD4_REGS(x), KAIRN_DETAIL_UPWARD4_REGS(y), m);        \
        return m;                                                                              \
    }
KAIRN_DETAIL_UPWARD4_RELATION(rel_less, upward_rel_less_4)
KAIRN_DETAIL_UPWARD4_RELATION(rel_strict_less, upward_rel_strict_less_4)
#undef KAIRN_DETAIL_UPWARD4_RELATION

// --- The operations that round (internal linkage: each file compiles its own) ----------------------
//
// The compositions, as for one and two limbs: x - t is x + (-t), t - x is -(x + (-t)), each a kernel
// and an exact negation, argued and not machine-checked as one statement; t + x and t x are the
// kernels with the operands exchanged. The number t passes through a barrier before it is negated.
// The width and the radius round upward, the conversion from the default type upward, the conversion
// to it to nearest (the kernel upward_to_upward2_4, exact, then upward_to_interval_2 of two limbs).
/// @cond
namespace {
#define KAIRN_DETAIL_UPWARD4_ROUNDED(NAME, KERNEL)                                                                 \
    template <class T>                                                                                           \
    KAIRN_FORCEINLINE Interval<T, 4> NAME(const Interval<T, 4>& x, const Interval<T, 4>& y) noexcept {           \
        check_rounding(x, y);                                                                                    \
        pair<T> z0{}, z1{}, z2{}, z3{};                                                                          \
        kernels::KERNEL(KAIRN_DETAIL_UPWARD4_REGS(x), KAIRN_DETAIL_UPWARD4_REGS(y), z0, z1, z2, z3);            \
        return access4::make<T>(z0, z1, z2, z3);                                                                 \
    }
KAIRN_DETAIL_UPWARD4_ROUNDED(add, upward_add_4)
KAIRN_DETAIL_UPWARD4_ROUNDED(sub, upward_sub_4)
KAIRN_DETAIL_UPWARD4_ROUNDED(mul, upward_mul_4)
#undef KAIRN_DETAIL_UPWARD4_ROUNDED
template <class T>
KAIRN_FORCEINLINE Interval<T, 4> add(const Interval<T, 4>& x, std::type_identity_t<T> t) noexcept {
    check_rounding(x);
    pair<T> z0{}, z1{}, z2{}, z3{};
    kernels::upward_add_num_4(KAIRN_DETAIL_UPWARD4_REGS(x), t, z0, z1, z2, z3);
    return access4::make<T>(z0, z1, z2, z3);
}
template <class T>
KAIRN_FORCEINLINE Interval<T, 4> add(std::type_identity_t<T> t, const Interval<T, 4>& x) noexcept {
    return detail::add<T>(x, t);
}
template <class T>
KAIRN_FORCEINLINE Interval<T, 4> sub(const Interval<T, 4>& x, std::type_identity_t<T> t) noexcept {
    T nt = t;
    KAIRN_DETAIL_UPWARD_BARRIER(nt);
    nt = -nt;
    return detail::add<T>(x, nt);
}
template <class T>
KAIRN_FORCEINLINE Interval<T, 4> sub(std::type_identity_t<T> t, const Interval<T, 4>& x) noexcept {
    return detail::neg(detail::sub<T>(x, t));
}
template <class T>
KAIRN_FORCEINLINE Interval<T, 4> mul(const Interval<T, 4>& x, std::type_identity_t<T> t) noexcept {
    check_rounding(x);
    pair<T> z0{}, z1{}, z2{}, z3{};
    kernels::upward_mul_num_4(KAIRN_DETAIL_UPWARD4_REGS(x), t, z0, z1, z2, z3);
    return access4::make<T>(z0, z1, z2, z3);
}
template <class T>
KAIRN_FORCEINLINE Interval<T, 4> mul(std::type_identity_t<T> t, const Interval<T, 4>& x) noexcept {
    return detail::mul<T>(x, t);
}
template <class T>
KAIRN_FORCEINLINE Interval<T, 4> sqr(const Interval<T, 4>& x) noexcept {
    check_rounding(x);
    pair<T> z0{}, z1{}, z2{}, z3{};
    kernels::upward_sqr_4(KAIRN_DETAIL_UPWARD4_REGS(x), z0, z1, z2, z3);
    return access4::make<T>(z0, z1, z2, z3);
}
template <class T>
KAIRN_FORCEINLINE T width(const Interval<T, 4>& x) noexcept {
    check_rounding(x);
    T w = 0;
    kernels::upward_width_4(KAIRN_DETAIL_UPWARD4_REGS(x), w);
    return w;
}
template <class T>
KAIRN_FORCEINLINE T radius(const Interval<T, 4>& x) noexcept {
    check_rounding(x);
    T r = 0;
    kernels::upward_radius_4(KAIRN_DETAIL_UPWARD4_REGS(x), r);
    return r;
}
template <class T>
KAIRN_FORCEINLINE Interval<T, 4> from_interval4(const ::kairn::Interval<T, 2>& x) noexcept {
#if KAIRN_CHECKS
    if (check_upward() && !canonical_default2(x)) report_default4();
#endif
    pair<T> z0{}, z1{}, z2{}, z3{};
    kernels::upward_from_interval_4(x.lower().limb[0], x.lower().limb[1], x.upper().limb[0], x.upper().limb[1], z0, z1, z2,
                                    z3);
    return access4::make<T>(z0, z1, z2, z3);
}
// The default interval of two limbs: the first two limbs of each bound (upward_to_upward2_4, exact),
// then each upper pair as the default type's two limbs, rounded to nearest (upward_to_interval_2, as
// two limbs convert), its bounds after a barrier (as Interval<T>::to_interval()), so that a
// computation of the default types on the result happens after the most recent boundary of a scope.
template <class T>
KAIRN_FORCEINLINE ::kairn::Interval<T, 2> to_interval4(const Interval<T, 4>& x) noexcept {
#if KAIRN_CHECKS
    // The environment of the default types (the mode to nearest, flush to zero off), as their
    // operations check it.
    if (::kairn::detail::check_environment() && !canonical4(x)) report_operand4();
#endif
    pair<T> h{}, l{};
    kernels::upward_to_upward2_4(KAIRN_DETAIL_UPWARD4_REGS(x), h, l);
    T l0 = 0, l1 = 0, u0 = 0, u1 = 0;
    kernels::upward_to_interval_2(h, l, l0, l1, u0, u1);
    KAIRN_DETAIL_UPWARD_PIN(l0);
    KAIRN_DETAIL_UPWARD_PIN(l1);
    KAIRN_DETAIL_UPWARD_PIN(u0);
    KAIRN_DETAIL_UPWARD_PIN(u1);
    ::kairn::Expansion<T, 2> lo, hi;
    lo.limb[0] = l0;
    lo.limb[1] = l1;
    hi.limb[0] = u0;
    hi.limb[1] = u1;
    return ::kairn::Interval<T, 2>(::kairn::detail::kernel_result, lo, hi);
}
}  // namespace
/// @endcond

}  // namespace detail

// --- The operators and the functions that round ---------------------------------------------------
//
// Function templates on T, deduced float or double from Interval<T, 4>, so that no interval operand
// converts (and no operation mixes the two formats) and so that each compiles without
// kairn::unverified only when its kernel is proved; a number is any value that converts to T
// (std::type_identity_t). Every one that rounds upward needs an upward scope (kairn::upward::Scope,
// or the scope of a function on arrays) and is static, of internal linkage. The statements are those
// of the kernels' claims (gen/claims_upward4.json; the class's comment says what they guarantee).

/// X + Y (kernel upward_add_4): the generic sum of the design page on each bound, its result tested
/// and, where the test fails, normalized again by the cold fallback. Rounds.
template <class T>
    requires detail::proved<detail::status::upward_add_4, T>
static KAIRN_FORCEINLINE Interval<T, 4> operator+(const Interval<T, 4>& x, const Interval<T, 4>& y) noexcept {
    return detail::add(x, y);
}
/// X - Y (kernel upward_sub_4): X + (-Y), Y's expansions exchanged. Rounds.
template <class T>
    requires detail::proved<detail::status::upward_sub_4, T>
static KAIRN_FORCEINLINE Interval<T, 4> operator-(const Interval<T, 4>& x, const Interval<T, 4>& y) noexcept {
    return detail::sub(x, y);
}
/// X * Y (kernel upward_mul_4): the candidates of the sign table's case, generic products of
/// expansions on a fast path, the test and the fallback; where a leading product is not finite and
/// below MAX in magnitude (an operand empty or unbounded, 0 times infinity, overflow), the one-limb
/// product on the heads (kernel upward_mul_special_4, the design page's slow path); [0, 0] times
/// every nonempty interval [0, 0]. Rounds.
template <class T>
    requires detail::proved<detail::status::upward_mul_4, T>
static KAIRN_FORCEINLINE Interval<T, 4> operator*(const Interval<T, 4>& x, const Interval<T, 4>& y) noexcept {
    return detail::mul(x, y);
}
/// X + t (kernel upward_add_num_4): the whole line for a t that is not finite (the empty set for an
/// empty X). Rounds.
template <class T>
    requires detail::proved<detail::status::upward_add_num_4, T>
static KAIRN_FORCEINLINE Interval<T, 4> operator+(const Interval<T, 4>& x, std::type_identity_t<T> t) noexcept {
    return detail::add(x, t);
}
/// t + X (kernel upward_add_num_4, the operands exchanged): X + t. Rounds.
template <class T>
    requires detail::proved<detail::status::upward_add_num_4, T>
static KAIRN_FORCEINLINE Interval<T, 4> operator+(std::type_identity_t<T> t, const Interval<T, 4>& x) noexcept {
    return detail::add(t, x);
}
/// X - t: X + (-t) (kernel upward_add_num_4 and an exact negation). Rounds.
template <class T>
    requires detail::proved<detail::status::upward_add_num_4, T>
static KAIRN_FORCEINLINE Interval<T, 4> operator-(const Interval<T, 4>& x, std::type_identity_t<T> t) noexcept {
    return detail::sub(x, t);
}
/// t - X: -(X + (-t)) (kernels upward_add_num_4 and upward_neg_4, and an exact negation). Rounds.
template <class T>
    requires(detail::proved<detail::status::upward_add_num_4, T> && detail::proved<detail::status::upward_neg_4, T>)
static KAIRN_FORCEINLINE Interval<T, 4> operator-(std::type_identity_t<T> t, const Interval<T, 4>& x) noexcept {
    return detail::sub(t, x);
}
/// X * t (kernel upward_mul_num_4): for a t that is not finite, [0, 0] for X = [0, 0], the empty
/// set for an empty X, the whole line otherwise. Rounds.
template <class T>
    requires detail::proved<detail::status::upward_mul_num_4, T>
static KAIRN_FORCEINLINE Interval<T, 4> operator*(const Interval<T, 4>& x, std::type_identity_t<T> t) noexcept {
    return detail::mul(x, t);
}
/// t * X (kernel upward_mul_num_4, the operands exchanged): X * t. Rounds.
template <class T>
    requires detail::proved<detail::status::upward_mul_num_4, T>
static KAIRN_FORCEINLINE Interval<T, 4> operator*(std::type_identity_t<T> t, const Interval<T, 4>& x) noexcept {
    return detail::mul(t, x);
}
/// -X (kernel upward_neg_4): the two expansions exchanged. Exact.
template <class T>
    requires detail::proved<detail::status::upward_neg_4, T>
static KAIRN_FORCEINLINE Interval<T, 4> operator-(const Interval<T, 4>& x) noexcept {
    return detail::neg(x);
}
/// X = X + Y (kernel upward_add_4). Rounds.
template <class T>
    requires detail::proved<detail::status::upward_add_4, T>
static KAIRN_FORCEINLINE Interval<T, 4>& operator+=(Interval<T, 4>& x, const Interval<T, 4>& y) noexcept {
    return x = detail::add(x, y);
}
/// X = X - Y (kernel upward_sub_4). Rounds.
template <class T>
    requires detail::proved<detail::status::upward_sub_4, T>
static KAIRN_FORCEINLINE Interval<T, 4>& operator-=(Interval<T, 4>& x, const Interval<T, 4>& y) noexcept {
    return x = detail::sub(x, y);
}
/// X = X * Y (kernel upward_mul_4). Rounds.
template <class T>
    requires detail::proved<detail::status::upward_mul_4, T>
static KAIRN_FORCEINLINE Interval<T, 4>& operator*=(Interval<T, 4>& x, const Interval<T, 4>& y) noexcept {
    return x = detail::mul(x, y);
}
/// X = X + t (kernel upward_add_num_4). Rounds.
template <class T>
    requires detail::proved<detail::status::upward_add_num_4, T>
static KAIRN_FORCEINLINE Interval<T, 4>& operator+=(Interval<T, 4>& x, std::type_identity_t<T> t) noexcept {
    return x = detail::add(x, t);
}
/// X = X - t: X + (-t). Rounds.
template <class T>
    requires detail::proved<detail::status::upward_add_num_4, T>
static KAIRN_FORCEINLINE Interval<T, 4>& operator-=(Interval<T, 4>& x, std::type_identity_t<T> t) noexcept {
    return x = detail::sub(x, t);
}
/// X = X * t (kernel upward_mul_num_4). Rounds.
template <class T>
    requires detail::proved<detail::status::upward_mul_num_4, T>
static KAIRN_FORCEINLINE Interval<T, 4>& operator*=(Interval<T, 4>& x, std::type_identity_t<T> t) noexcept {
    return x = detail::mul(x, t);
}

/// X + Y, X + t and t + X with a marked operand: the same operation as without the marker.
template <class X, class Y>
    requires detail::marked_pair4<X, Y>
static KAIRN_FORCEINLINE auto operator+(const X& x, const Y& y) noexcept
    -> decltype(detail::add(::kairn::detail::unmark(x), ::kairn::detail::unmark(y))) {
    return detail::add(::kairn::detail::unmark(x), ::kairn::detail::unmark(y));
}
/// X - Y, X - t and t - X with a marked operand.
template <class X, class Y>
    requires detail::marked_pair4<X, Y>
static KAIRN_FORCEINLINE auto operator-(const X& x, const Y& y) noexcept
    -> decltype(detail::sub(::kairn::detail::unmark(x), ::kairn::detail::unmark(y))) {
    return detail::sub(::kairn::detail::unmark(x), ::kairn::detail::unmark(y));
}
/// X * Y, X * t and t * X with a marked operand.
template <class X, class Y>
    requires detail::marked_pair4<X, Y>
static KAIRN_FORCEINLINE auto operator*(const X& x, const Y& y) noexcept
    -> decltype(detail::mul(::kairn::detail::unmark(x), ::kairn::detail::unmark(y))) {
    return detail::mul(::kairn::detail::unmark(x), ::kairn::detail::unmark(y));
}
/// -X with a marked operand. Exact.
template <class X>
    requires(::kairn::detail::marked<X> && detail::upward4_interval<X>)
static KAIRN_FORCEINLINE auto operator-(const X& x) noexcept -> decltype(detail::neg(::kairn::detail::unmark(x))) {
    return detail::neg(::kairn::detail::unmark(x));
}
/// X = X + Y, or X + t, with a marked right operand.
template <class X, class Y>
    requires detail::marked_rhs4<X, Y>
static KAIRN_FORCEINLINE auto operator+=(X& x, const Y& y) noexcept -> decltype(x = detail::add(x, ::kairn::detail::unmark(y))) {
    return x = detail::add(x, ::kairn::detail::unmark(y));
}
/// X = X - Y, or X - t, with a marked right operand.
template <class X, class Y>
    requires detail::marked_rhs4<X, Y>
static KAIRN_FORCEINLINE auto operator-=(X& x, const Y& y) noexcept -> decltype(x = detail::sub(x, ::kairn::detail::unmark(y))) {
    return x = detail::sub(x, ::kairn::detail::unmark(y));
}
/// X = X * Y, or X * t, with a marked right operand.
template <class X, class Y>
    requires detail::marked_rhs4<X, Y>
static KAIRN_FORCEINLINE auto operator*=(X& x, const Y& y) noexcept -> decltype(x = detail::mul(x, ::kairn::detail::unmark(y))) {
    return x = detail::mul(x, ::kairn::detail::unmark(y));
}

/// X^2 (kernel upward_sqr_4): {x^2 : x in X}, tighter than X * X where X contains zero in its
/// interior (its lower bound 0). Rounds.
template <class T>
    requires detail::proved<detail::status::upward_sqr_4, T>
static KAIRN_FORCEINLINE Interval<T, 4> sqr(const Interval<T, 4>& x) noexcept {
    return detail::sqr(x);
}
/// The same with a marked operand.
template <class T>
static KAIRN_FORCEINLINE Interval<T, 4> sqr(const ::kairn::Unverified<Interval<T, 4>>& x) noexcept {
    return detail::sqr(x.value);
}
/// The width hi - lo rounded up to a number (kernel upward_width_4): NaN for the empty set, +inf for
/// a nonempty unbounded interval; for a bounded one at least the width (the head of the sum of the
/// two expansions, after its test and fallback). Rounds.
template <class T>
    requires detail::proved<detail::status::upward_width_4, T>
static KAIRN_FORCEINLINE T width(const Interval<T, 4>& x) noexcept {
    return detail::width(x);
}
/// The same with a marked operand.
template <class T>
static KAIRN_FORCEINLINE T width(const ::kairn::Unverified<Interval<T, 4>>& x) noexcept {
    return detail::width(x.value);
}
/// The radius (hi - lo) / 2 rounded up to a number (kernel upward_radius_4): half the width's bound,
/// rounded up, with the width's cases. Rounds.
template <class T>
    requires detail::proved<detail::status::upward_radius_4, T>
static KAIRN_FORCEINLINE T radius(const Interval<T, 4>& x) noexcept {
    return detail::radius(x);
}
/// The same with a marked operand.
template <class T>
static KAIRN_FORCEINLINE T radius(const ::kairn::Unverified<Interval<T, 4>>& x) noexcept {
    return detail::radius(x.value);
}
/// The round-up interval of four limbs of the default kairn::Interval<T, 2> X, T float or double
/// (kernel upward_from_interval_4), under the mode upward (inside a Scope), called with the limb
/// count: kairn::upward::from_interval<4>(x) (kairn::upward::from_interval(x) is the conversion to
/// two limbs). The same set but where a bound does not fit four limbs: each bound peeled into an
/// upper expansion, its head the bound rounded outward and each later limb the rest rounded outward
/// (within 16 u^4 of the bound under half the overflow threshold); a bound beyond MAX becomes
/// infinite, and a head +-MAX loses its later limbs; the empty set (+inf, -inf) the empty set. X
/// must be canonical (checked when KAIRN_CHECKS is 1). No other type converts. Rounds.
template <int K, class U>
    requires(K == 4 && detail::default2<U> &&
             detail::proved<detail::status::upward_from_interval_4, typename detail::default2_of<U>::type>)
static KAIRN_FORCEINLINE Interval<typename detail::default2_of<U>::type, 4> from_interval(const U& x) noexcept {
    return detail::from_interval4(x);
}
/// The same with a marked operand: kairn::upward::from_interval<4>(kairn::unverified(x)).
template <int K, class T>
    requires(K == 4)
static KAIRN_FORCEINLINE Interval<T, 4> from_interval(const ::kairn::Unverified<::kairn::Interval<T, 2>>& x) noexcept {
    return detail::from_interval4(x.value);
}
/// The default kairn::Interval<T, 2> around X (kernels upward_to_upward2_4, exact, and
/// upward_to_interval_2), UNDER ROUNDING TO NEAREST: outside every upward scope (or inside a
/// kairn::upward::NearestScope); the bounds of X's first two limbs exactly (each an upper pair, the
/// tightest two-limb bound outside X's), the empty set (+inf, -inf) for the empty set. Its limbs pass
/// through a barrier, so that a computation of the default types on the result happens after the
/// most recent boundary of a scope. Rounds to nearest.
template <class T>
    requires(detail::proved<detail::status::upward_to_upward2_4, T> && detail::proved<detail::status::upward_to_interval_2, T>)
static KAIRN_FORCEINLINE ::kairn::Interval<T, 2> to_interval(const Interval<T, 4>& x) noexcept {
    return detail::to_interval4(x);
}
/// The same with a marked operand.
template <class T>
static KAIRN_FORCEINLINE ::kairn::Interval<T, 2> to_interval(const ::kairn::Unverified<Interval<T, 4>>& x) noexcept {
    return detail::to_interval4(x.value);
}

// --- The exact operations of stage S1 --------------------------------------------------------------
//
// abs, min and max (declared (min) and (max), so that a function-like macro min or max does not
// expand), the member is_common() and the relations less and strictLess of IEEE 1788, each one
// kernel that compares the bounds lexicographically (limb by limb from the head; the lower bounds
// through their negations) and selects whole bounds: exact, the same result in every rounding mode,
// and of external linkage, as for one and two limbs (docs/developer/design/upward-k.md, "The exact
// operations of stage S1").

/// |X| (kernel upward_abs_4): [mig X, mag X], the hull of {|x| : x in X}; the greater of the two
/// bounds, and the lesser raised to 0, each selected whole. Exact.
template <class T>
    requires detail::proved<detail::status::upward_abs_4, T>
KAIRN_FORCEINLINE Interval<T, 4> abs(const Interval<T, 4>& x) noexcept {
    return detail::abs(x);
}
/// abs(X) with a marked operand.
template <class X>
    requires(::kairn::detail::marked<X> && detail::upward4_interval<X>)
KAIRN_FORCEINLINE auto abs(const X& x) noexcept -> decltype(detail::abs(::kairn::detail::unmark(x))) {
    return detail::abs(::kairn::detail::unmark(x));
}
/// min(X, Y) (kernel upward_min_4): [min(a, c), min(b, d)] for X = [a, b] and Y = [c, d], the hull
/// of {min(x, y) : x in X, y in Y}; the empty set when an operand is empty. Exact.
template <class T>
    requires detail::proved<detail::status::upward_min_4, T>
KAIRN_FORCEINLINE auto(min)(const Interval<T, 4>& x, const Interval<T, 4>& y) noexcept -> Interval<T, 4> {
    return detail::minimum(x, y);
}
/// max(X, Y) (kernel upward_max_4): [max(a, c), max(b, d)], the hull of {max(x, y)}. Exact.
template <class T>
    requires detail::proved<detail::status::upward_max_4, T>
KAIRN_FORCEINLINE auto(max)(const Interval<T, 4>& x, const Interval<T, 4>& y) noexcept -> Interval<T, 4> {
    return detail::maximum(x, y);
}
/// min(X, Y) with a marked operand.
template <class X, class Y>
    requires detail::marked_pair4<X, Y>
KAIRN_FORCEINLINE auto(min)(const X& x, const Y& y) noexcept
    -> decltype(detail::minimum(::kairn::detail::unmark(x), ::kairn::detail::unmark(y))) {
    return detail::minimum(::kairn::detail::unmark(x), ::kairn::detail::unmark(y));
}
/// max(X, Y) with a marked operand.
template <class X, class Y>
    requires detail::marked_pair4<X, Y>
KAIRN_FORCEINLINE auto(max)(const X& x, const Y& y) noexcept
    -> decltype(detail::maximum(::kairn::detail::unmark(x), ::kairn::detail::unmark(y))) {
    return detail::maximum(::kairn::detail::unmark(x), ::kairn::detail::unmark(y));
}

namespace ieee1788 {
/// The relation less of IEEE 1788: every member of X is at most some member of Y, and every member
/// of Y at least some member of X (kernel upward_rel_less_4): for nonempty operands a <= c and
/// b <= d, each read on the stored expansions lexicographically. Exact; true for two empty sets,
/// false when one operand is empty.
template <class T>
    requires detail::proved<detail::status::upward_rel_less_4, T>
KAIRN_FORCEINLINE bool less(const Interval<T, 4>& x, const Interval<T, 4>& y) noexcept {
    return detail::rel_less(x, y);
}
/// The relation strictLess of IEEE 1788: every member of X is below some member of Y, and every
/// member of Y above some member of X (kernel upward_rel_strict_less_4): for nonempty operands
/// a < c or both are -inf, and b < d or both are +inf. Exact; true for two empty sets, false when
/// one operand is empty.
template <class T>
    requires detail::proved<detail::status::upward_rel_strict_less_4, T>
KAIRN_FORCEINLINE bool strictLess(const Interval<T, 4>& x, const Interval<T, 4>& y) noexcept {
    return detail::rel_strict_less(x, y);
}
/// ieee1788::less(X, Y) with a marked operand.
template <class X, class Y>
    requires detail::marked_pair4<X, Y>
KAIRN_FORCEINLINE auto less(const X& x, const Y& y) noexcept
    -> decltype(detail::rel_less(::kairn::detail::unmark(x), ::kairn::detail::unmark(y))) {
    return detail::rel_less(::kairn::detail::unmark(x), ::kairn::detail::unmark(y));
}
/// ieee1788::strictLess(X, Y) with a marked operand.
template <class X, class Y>
    requires detail::marked_pair4<X, Y>
KAIRN_FORCEINLINE auto strictLess(const X& x, const Y& y) noexcept
    -> decltype(detail::rel_strict_less(::kairn::detail::unmark(x), ::kairn::detail::unmark(y))) {
    return detail::rel_strict_less(::kairn::detail::unmark(x), ::kairn::detail::unmark(y));
}
}  // namespace ieee1788

// --- What four limbs do not have ------------------------------------------------------------------
//
// The operations of the one-limb type, and of the default type, that no four-limb kernel computes:
// each fails to compile on an interval of four limbs with a message that says so.

/// Not here: no four-limb kernel divides.
template <class X, class Y>
    requires detail::any_upward4<X, Y>
void operator/(const X&, const Y&) noexcept {
    static_assert(detail::no_kernel<X, Y>, "kairn::upward::Interval<T, 4> has no division: no four-limb kernel "
                                           "computes it (docs/concepts/upward.md)");
}
/// Not here: no four-limb kernel divides.
template <class X, class Y>
    requires detail::any_upward4<X, Y>
void operator/=(X&, const Y&) noexcept {
    static_assert(detail::no_kernel<X, Y>, "kairn::upward::Interval<T, 4> has no division: no four-limb kernel "
                                           "computes it (docs/concepts/upward.md)");
}
/// Not here: no four-limb kernel computes a square root.
template <class X>
    requires detail::any_upward4<X>
void sqrt(const X&) noexcept {
    static_assert(detail::no_kernel<X>, "kairn::upward::Interval<T, 4> has no square root: no four-limb kernel "
                                        "computes it (docs/concepts/upward.md)");
}
#define KAIRN_DETAIL_UPWARD4_MISSING(NAME, WHAT)                                                              \
    template <class... X>                                                                                     \
        requires detail::any_upward4<X...>                                                                    \
    void NAME(const X&...) noexcept {                                                                         \
        static_assert(detail::no_kernel<X...>, "kairn::upward::Interval<T, 4> has no " WHAT ": no four-limb " \
                                               "kernel computes it (docs/concepts/upward.md)");               \
    }
KAIRN_DETAIL_UPWARD4_MISSING(less, "comparison less()")
KAIRN_DETAIL_UPWARD4_MISSING(less_equal, "comparison less_equal()")
KAIRN_DETAIL_UPWARD4_MISSING(greater, "comparison greater()")
KAIRN_DETAIL_UPWARD4_MISSING(greater_equal, "comparison greater_equal()")
KAIRN_DETAIL_UPWARD4_MISSING(equal, "comparison equal()")
KAIRN_DETAIL_UPWARD4_MISSING(not_equal, "comparison not_equal()")
KAIRN_DETAIL_UPWARD4_MISSING(member, "membership member()")
// Stage S1: the integer roundings, which need the exact sign of a sum of the limbs of a bound.
KAIRN_DETAIL_UPWARD4_MISSING(floor, "integer rounding floor()")
KAIRN_DETAIL_UPWARD4_MISSING(ceil, "integer rounding ceil()")
KAIRN_DETAIL_UPWARD4_MISSING(trunc, "integer rounding trunc()")
KAIRN_DETAIL_UPWARD4_MISSING(round, "integer rounding round()")
KAIRN_DETAIL_UPWARD4_MISSING(roundeven, "integer rounding roundeven()")
namespace ieee1788 {
KAIRN_DETAIL_UPWARD4_MISSING(equal, "relation ieee1788::equal()")
KAIRN_DETAIL_UPWARD4_MISSING(subset, "relation ieee1788::subset()")
KAIRN_DETAIL_UPWARD4_MISSING(interior, "relation ieee1788::interior()")
KAIRN_DETAIL_UPWARD4_MISSING(disjoint, "relation ieee1788::disjoint()")
// Stage S1: precedes compares an upper bound with a lower one, the exact sign of a sum of limbs.
KAIRN_DETAIL_UPWARD4_MISSING(precedes, "relation ieee1788::precedes()")
KAIRN_DETAIL_UPWARD4_MISSING(strictPrecedes, "relation ieee1788::strictPrecedes()")
}  // namespace ieee1788
#undef KAIRN_DETAIL_UPWARD4_MISSING

// --- Values that cross a scope's boundary, the functions on arrays ---------------------------------

namespace detail {
// The sixteen arrays of a view, the limbs of the upper bounds then those of the negated lower ones.
template <class T>
KAIRN_FORCEINLINE void arrays_of(const View<T, 4>& v, T** p) noexcept {
    for (int i = 0; i < 4; ++i) {
        p[i] = v.u[i];
        p[4 + i] = v.n[i];
    }
}
// Whether the view written z and the view read x are the same view (in place) or apart.
template <class T>
KAIRN_FORCEINLINE bool apart_or_same(const View<T, 4>& z, const View<const T, 4>& x, std::size_t n) noexcept {
    T* zs[8];
    const T* xs[8];
    arrays_of(z, zs);
    arrays_of(x, xs);
    bool same = true;
    for (int i = 0; i < 8; ++i) same = same && zs[i] == xs[i];
    if (same) return true;
    const std::size_t b = n * sizeof(T);
    for (const T* p : zs)
        for (const T* q : xs)
            if (overlap(p, q, b)) return false;
    return true;
}
// Whether the eight arrays written are apart from each other.
template <class T>
KAIRN_FORCEINLINE bool written_apart(const View<T, 4>& z, std::size_t n) noexcept {
    const std::size_t b = n * sizeof(T);
    T* zs[8];
    arrays_of(z, zs);
    for (int i = 0; i < 8; ++i)
        for (int j = i + 1; j < 8; ++j)
            if (overlap(zs[i], zs[j], b)) return false;
    return true;
}
template <class T>
KAIRN_FORCEINLINE bool elements_canonical(const View<const T, 4>& x, std::size_t n) noexcept {
    bool ok = true;
    for (std::size_t k = 0; k < n; ++k) {
        const T u[4] = {x.u[0][k], x.u[1][k], x.u[2][k], x.u[3][k]}, v[4] = {x.n[0][k], x.n[1][k], x.n[2][k], x.n[3][k]};
        ok = ok && canonical4(static_cast<const T*>(u), static_cast<const T*>(v));
    }
    return ok;
}
// The checks of a function on arrays, in a checked build, inside its scope, as for one and two limbs.
template <class T>
KAIRN_FORCEINLINE std::size_t checked_length(const View<T, 4>& z, const View<const T, 4>& x,
                                             const View<const T, 4>& y) noexcept {
    std::size_t n = z.size;
#if KAIRN_CHECKS
    if (x.size != n || y.size != n) {
        n = x.size < n ? x.size : n;
        if (y.size < n) n = y.size;
        report_lengths();
    }
    if (!written_apart(z, n) || !apart_or_same(z, x, n) || !apart_or_same(z, y, n)) report_overlap();
    if (!elements_canonical(x, n) || !elements_canonical(y, n)) report_element4();
#else
    (void)x;
    (void)y;
#endif
    return n;
}

/// @cond
namespace {
// The functions on arrays without their markers and constraints: each holds the register-only
// scope for its call, as for one and two limbs, and runs the kernel's array form (the arrays in the
// kernels' order, u_0, n_0, u_1, n_1, ...).
#define KAIRN_DETAIL_UPWARD4_ARRAYS(NAME, KERNEL)                                                          \
    template <class T>                                                                                   \
    inline void NAME(View<T, 4> z, View<const T, 4> x, View<const T, 4> y) noexcept {                    \
        RegisterScope scope;                                                                             \
        const std::size_t n = checked_length(z, x, y);                                                   \
        kernels::KERNEL(x.u[0], x.n[0], x.u[1], x.n[1], x.u[2], x.n[2], x.u[3], x.n[3], y.u[0], y.n[0], y.u[1], \
                        y.n[1], y.u[2], y.n[2], y.u[3], y.n[3], z.u[0], z.n[0], z.u[1], z.n[1], z.u[2], z.n[2], \
                        z.u[3], z.n[3], n);                                                               \
    }
KAIRN_DETAIL_UPWARD4_ARRAYS(arrays_add4, upward_add_4_arrays)
KAIRN_DETAIL_UPWARD4_ARRAYS(arrays_sub4, upward_sub_4_arrays)
KAIRN_DETAIL_UPWARD4_ARRAYS(arrays_mul4, upward_mul_4_arrays)
#undef KAIRN_DETAIL_UPWARD4_ARRAYS
}  // namespace
/// @endcond
}  // namespace detail

namespace {

/// X after a barrier on its registers (the pin of the most recent scope), for a value that crosses a
/// scope's boundary into code that has no barrier; the same bits. Internal linkage.
template <class T>
KAIRN_FORCEINLINE Interval<T, 4> pass(const Interval<T, 4>& x) noexcept {
    detail::pair<T> z0 = detail::access4::r0(x), z1 = detail::access4::r1(x), z2 = detail::access4::r2(x),
                    z3 = detail::access4::r3(x);
    detail::pin_pair<T>(z0);
    detail::pin_pair<T>(z1);
    detail::pin_pair<T>(z2);
    detail::pin_pair<T>(z3);
    return detail::access4::make<T>(z0, z1, z2, z3);
}

/// z = x + y, element by element (kernel upward_add_4, its form on arrays): the functions on arrays
/// of four limbs, z = x + y, x - y, x * y, element by element, on views of eight plain arrays, as for
/// one and two limbs (kairn::upward::add of kairn/upward.hpp): each holds its own scope for the call
/// (upward, the register only), so a program may call it from code that rounds to nearest; the views
/// have the same length; for each view read, z has the same eight arrays (in place) or arrays that
/// overlap none of them, and the eight arrays of z do not overlap each other; every element read is
/// canonical (each checked when KAIRN_CHECKS is 1). Each element is the set that the operator of
/// Interval<T, 4> gives on it (the product on arrays runs the operator's kernel, upward_mul_4,
/// element by element; the bits of the NaNs of an empty set may differ). Internal linkage; called by
/// their qualified names (kairn::upward::add(z, x, y)). With a marked first input when the kernel is
/// not proved: kairn::upward::add(z, kairn::unverified(x), y). No negation and no operation with a
/// number on arrays: no four-limb kernel has a form on arrays for them.
template <class T>
    requires detail::proved<detail::status::upward_add_4, T>
inline void add(View<T, 4> z, std::type_identity_t<View<const T, 4>> x, std::type_identity_t<View<const T, 4>> y) noexcept {
    static_assert(!std::is_const_v<T>, "kairn::upward: the view written is a View<T, 4>, not View<const T, 4>");
    detail::arrays_add4(z, x, y);
}
/// The same with a marked first input.
template <class T>
inline void add(View<T, 4> z, const ::kairn::Unverified<View<const T, 4>>& x, std::type_identity_t<View<const T, 4>> y) noexcept {
    static_assert(!std::is_const_v<T>, "kairn::upward: the view written is a View<T, 4>, not View<const T, 4>");
    detail::arrays_add4(z, x.value, y);
}
/// z = x - y, element by element (kernel upward_sub_4, its form on arrays), as kairn::upward::add.
template <class T>
    requires detail::proved<detail::status::upward_sub_4, T>
inline void sub(View<T, 4> z, std::type_identity_t<View<const T, 4>> x, std::type_identity_t<View<const T, 4>> y) noexcept {
    static_assert(!std::is_const_v<T>, "kairn::upward: the view written is a View<T, 4>, not View<const T, 4>");
    detail::arrays_sub4(z, x, y);
}
/// The same with a marked first input.
template <class T>
inline void sub(View<T, 4> z, const ::kairn::Unverified<View<const T, 4>>& x, std::type_identity_t<View<const T, 4>> y) noexcept {
    static_assert(!std::is_const_v<T>, "kairn::upward: the view written is a View<T, 4>, not View<const T, 4>");
    detail::arrays_sub4(z, x.value, y);
}
/// z = x * y, element by element (kernel upward_mul_4, its form on arrays), as kairn::upward::add.
template <class T>
    requires detail::proved<detail::status::upward_mul_4, T>
inline void mul(View<T, 4> z, std::type_identity_t<View<const T, 4>> x, std::type_identity_t<View<const T, 4>> y) noexcept {
    static_assert(!std::is_const_v<T>, "kairn::upward: the view written is a View<T, 4>, not View<const T, 4>");
    detail::arrays_mul4(z, x, y);
}
/// The same with a marked first input.
template <class T>
inline void mul(View<T, 4> z, const ::kairn::Unverified<View<const T, 4>>& x, std::type_identity_t<View<const T, 4>> y) noexcept {
    static_assert(!std::is_const_v<T>, "kairn::upward: the view written is a View<T, 4>, not View<const T, 4>");
    detail::arrays_mul4(z, x.value, y);
}
/// Not here: no four-limb kernel has a form on arrays of the negation.
template <class T, class X>
inline void neg(View<T, 4>, const X&) noexcept {
    static_assert(detail::no_kernel<X>, "kairn::upward: no function on arrays negates intervals of four limbs: no "
                                        "four-limb kernel has a form on arrays of it (docs/concepts/upward.md)");
}
/// Not here: no four-limb kernel has a form on arrays of the operations with a number.
template <class T, class X>
inline void add(View<T, 4>, const X&, std::type_identity_t<T>) noexcept {
    static_assert(detail::no_kernel<X>, "kairn::upward: no function on arrays adds a number to intervals of four "
                                        "limbs: no four-limb kernel has a form on arrays of it (docs/concepts/upward.md)");
}
/// Not here: no four-limb kernel has a form on arrays of the operations with a number.
template <class T, class X>
inline void mul(View<T, 4>, const X&, std::type_identity_t<T>) noexcept {
    static_assert(detail::no_kernel<X>, "kairn::upward: no function on arrays multiplies intervals of four limbs by "
                                        "a number: no four-limb kernel has a form on arrays of it (docs/concepts/upward.md)");
}

}  // namespace

// --- The self-check -------------------------------------------------------------------------------
//
// The probes of four limbs, which self_test() of kairn/upward.hpp runs after those of one and two
// limbs in a file that includes this header (its partial specialization of detail::selftest_limbs, in
// the same unnamed namespace): (1) each kernel, for double then float, against the generator's
// interpreter on fixed operands read through volatile objects, then written as literals
// (include/kairn/gen/upward4.hpp, its section of the self-check), inside an upward scope (no
// four-limb kernel rounds to nearest); (2) a sum and a product before a scope and inside it, and a
// product used only after its scope, in this function and in a function of its own, against the same
// operation in a function of its own on operands read through volatile objects; (3) each function on
// arrays, on a short array (the registers of the array form and the elements after them), against the
// operator on each element. (2) and (3) for double, then for float, as the one-limb probes.

namespace detail {
/// @cond
namespace {

// The limbs of X, for the comparisons of the self-check.
template <class T>
KAIRN_FORCEINLINE void limbs4(const Interval<T, 4>& x, T* p) noexcept {
    x.to_limbs(p);
}
template <class T>
KAIRN_FORCEINLINE bool same_limbs4(const T* a, const T* b) noexcept {
    for (int i = 0; i < 8; ++i)
        if (!same_value(a[i], b[i])) return false;
    return true;
}
// The probes' operations on two points a and b by the kernel itself, in the caller's mode: 0 the
// sum [a, a] + [b, b] (upward_add_4), 1 the product (upward_mul_4); the limbs in memory order. Before
// a scope the kernels are called directly, as the type's operators may not be outside one (a checked
// build reports them); inside, the type's operators, as for one and two limbs.
template <class T>
KAIRN_FORCEINLINE void kernel_op4(int op, T a, T b, T* r) noexcept {
    const pair<T> x = kernels::pair_make(a, -a), y = kernels::pair_make(b, -b), zero = kernels::pair_make(T(0), T(0));
    pair<T> z0{}, z1{}, z2{}, z3{};
    if (op == 0)
        kernels::upward_add_4(x, zero, zero, zero, y, zero, zero, zero, z0, z1, z2, z3);
    else
        kernels::upward_mul_4(x, zero, zero, zero, y, zero, zero, zero, z0, z1, z2, z3);
    kernels::pair_store(r, z0);
    kernels::pair_store(r + 2, z1);
    kernels::pair_store(r + 4, z2);
    kernels::pair_store(r + 6, z3);
}
// The same on operands read through volatile objects, in a function of its own: the references of
// the shapes below, upward in a scope of its own, and to nearest in the caller's mode. The probes,
// [1, 1] + [tiny, tiny] and [p, p] [p, p], are exact in four limbs, and their limbs differ by mode
// (upper expansions upward, the heads rounded to nearest otherwise), which the check requires.
template <class T>
KAIRN_DETAIL_NOINLINE inline void reference4(int op, bool upward, T* r) noexcept {
    volatile T va = op == 0 ? T(1) : probe<T>::p, vb = op == 0 ? probe<T>::tiny : probe<T>::p;
    const T a = va, b = vb;
    if (!upward) return kernel_op4(op, a, b, r);
    Scope up;
    const Interval<T, 4> x(::kairn::unverified(a)), y(::kairn::unverified(b));
    limbs4(op == 0 ? ::kairn::unverified(x) + y : ::kairn::unverified(x) * y, r);
}
template <class T>
KAIRN_DETAIL_NOINLINE inline void merge_function4(T a, T b, T* before, T* inside) noexcept {
    kernel_op4(1, a, b, before);
    Scope up;
    kernel_op4(1, a, b, inside);
}
template <class T>
KAIRN_DETAIL_NOINLINE inline void sink_function4(T a, T b, T* r) noexcept {
    Interval<T, 4> z;
    {
        Scope up;
        z = ::kairn::unverified(Interval<T, 4>(::kairn::unverified(a))) * Interval<T, 4>(::kairn::unverified(b));
    }
    limbs4(z, r);
}

template <class Tag>
struct selftest_limbs<4, Tag> {
    static bool run(::kairn::Status& s) noexcept {
        return kernels_ok(s) && moves_ok<double>(s) && moves_ok<float>(s) && arrays_ok<double>(s) &&
               arrays_ok<float>(s);
    }

    // (1) The kernels against the interpreter, for double then float (the generated entry points).
    static bool kernels_ok(::kairn::Status& s) noexcept {
        const char* label = nullptr;
        {
            Scope up;
            label = kernels::selftest::run_volatile_4();
        }
        if (label)
            return fail(s, "a kernel of the round-up interval of four limbs differs from the generator's interpreter, "
                           "on operands read from volatile objects", label);
        {
            Scope up;
            label = kernels::selftest::run_literal_4();
        }
        if (label)
            return fail(s, "a kernel of the round-up interval of four limbs differs from the generator's interpreter on "
                           "literal operands: the build computes them while it compiles, to nearest", label);
        return true;
    }

    // (2) The moves: the caller holds a NearestScope, so the mode is nearest outside the scopes here.
    template <class T>
    static bool moves_ok(::kairn::Status& s) noexcept {
        volatile T vp = probe<T>::p, vone = 1, vtiny = probe<T>::tiny;
        const T p = vp, one = vone, tiny = vtiny;
        T sum_up[8] = {}, product_up[8] = {}, sum_near[8] = {}, product_near[8] = {};
        reference4<T>(0, true, sum_up);
        reference4<T>(1, true, product_up);
        reference4<T>(0, false, sum_near);
        reference4<T>(1, false, product_near);
        if (same_limbs4(sum_up, sum_near) || same_limbs4(product_up, product_near))
            return fail(s, "the probes of four limbs give the same limbs upward and to nearest: this build does not "
                           "honor the rounding mode",
                        name_of<T>("upward_add_4 and upward_mul_4 (double)", "upward_add_4 and upward_mul_4 (float)"));
        const char* above = "an operation was merged with one before its scope, or moved above the scope's change of mode";
        const char* below = "an operation was moved below the end of its scope (computed after the restoring write)";
        // Before a scope and inside it, in this function: a sum and a product.
        {
            T sum_before[8] = {}, sum_inside[8] = {}, product_before[8] = {}, product_inside[8] = {};
            kernel_op4(0, one, tiny, sum_before);
            kernel_op4(1, p, p, product_before);
            {
                Scope up;
                const Interval<T, 4> x(::kairn::unverified(one)), y(::kairn::unverified(tiny)), q(::kairn::unverified(p));
                limbs4(::kairn::unverified(x) + y, sum_inside);
                limbs4(::kairn::unverified(q) * q, product_inside);
            }
            if (!same_limbs4(sum_before, sum_near) || !same_limbs4(sum_inside, sum_up))
                return fail(s, above,
                            name_of<T>("upward_add_4 (double): operands in registers, before a scope and inside it",
                                       "upward_add_4 (float): operands in registers, before a scope and inside it"));
            if (!same_limbs4(product_before, product_near) || !same_limbs4(product_inside, product_up))
                return fail(s, above,
                            name_of<T>("upward_mul_4 (double): operands in registers, before a scope and inside it",
                                       "upward_mul_4 (float): operands in registers, before a scope and inside it"));
        }
        // The same in a function of its own.
        {
            T before[8] = {}, inside[8] = {};
            merge_function4(p, p, before, inside);
            if (!same_limbs4(before, product_near) || !same_limbs4(inside, product_up))
                return fail(s, above,
                            name_of<T>("upward_mul_4 (double): before a scope and inside it, in a function of its own",
                                       "upward_mul_4 (float): before a scope and inside it, in a function of its own"));
        }
        // Used only after the scope: in this function, and in a function of its own.
        {
            Interval<T, 4> z;
            {
                Scope up;
                z = ::kairn::unverified(Interval<T, 4>(::kairn::unverified(p))) * Interval<T, 4>(::kairn::unverified(p));
            }
            T r[8] = {};
            limbs4(z, r);
            if (!same_limbs4(r, product_up))
                return fail(s, below,
                            name_of<T>("upward_mul_4 (double): a product used only after its scope",
                                       "upward_mul_4 (float): a product used only after its scope"));
            sink_function4(p, p, r);
            if (!same_limbs4(r, product_up))
                return fail(s, below,
                            name_of<T>("upward_mul_4 (double): used only after its scope, in a function of its own",
                                       "upward_mul_4 (float): used only after its scope, in a function of its own"));
        }
        return true;
    }

    // (3) Each function on arrays, called where the mode is nearest so that its own scope sets it,
    // against the operator on each element in a Scope (the product on arrays runs the operator's
    // kernel). Elements with later limbs (sums of a bound and a tiny number) and without, special
    // ones among them.
    template <class T>
    static bool arrays_ok(::kairn::Status& s) noexcept {
        constexpr T inf = std::numeric_limits<T>::infinity();
        constexpr std::size_t n = 9;
        volatile T vtiny = probe<T>::tiny, vp = probe<T>::p;
        const T tiny = vtiny, p = vp;
        static constexpr T lo[n] = {1, -2, 0, 1, -inf, 1, -inf, -1, T(0.25)};
        static constexpr T hi[n] = {3, 3, 0, inf, inf, 0, -1, -1, T(0.5)};
        // x[k], y[k]: the limbs in memory order, k = 0 u0, 1 n0, 2 u1, 3 n1, ...
        T x[8][n], y[8][n];
        {
            Scope up;
            for (std::size_t i = 0; i < n; ++i) {
                T a[8], b[8];
                limbs4(::kairn::unverified(Interval<T, 4>(::kairn::unverified(lo[i]), hi[i])) + (i % 2 ? tiny : T(0)), a);
                limbs4(::kairn::unverified(Interval<T, 4>(::kairn::unverified(lo[n - 1 - i]), hi[n - 1 - i])) * p, b);
                for (int k = 0; k < 8; ++k) {
                    x[k][i] = a[k];
                    y[k][i] = b[k];
                }
            }
        }
        // A view is (u0, u1, u2, u3, n0, n1, n2, n3).
        const View<const T, 4> vx(x[0], x[2], x[4], x[6], x[1], x[3], x[5], x[7], n);
        const View<const T, 4> vy(y[0], y[2], y[4], y[6], y[1], y[3], y[5], y[7], n);
        T z[3][8][n];
        for (int f = 0; f < 3; ++f) {
            const View<T, 4> vz(z[f][0], z[f][2], z[f][4], z[f][6], z[f][1], z[f][3], z[f][5], z[f][7], n);
            if (f == 0) ::kairn::upward::add(vz, ::kairn::unverified(vx), vy);
            else if (f == 1) ::kairn::upward::sub(vz, ::kairn::unverified(vx), vy);
            else ::kairn::upward::mul(vz, ::kairn::unverified(vx), vy);
        }
        T want[3][n][8];
        {
            Scope up;
            for (std::size_t i = 0; i < n; ++i) {
                T a[8], b[8];
                for (int k = 0; k < 8; ++k) {
                    a[k] = x[k][i];
                    b[k] = y[k][i];
                }
                const Interval<T, 4> xi = Interval<T, 4>::from_limbs(a), yi = Interval<T, 4>::from_limbs(b);
                limbs4(::kairn::unverified(xi) + yi, want[0][i]);
                limbs4(::kairn::unverified(xi) - yi, want[1][i]);
                limbs4(::kairn::unverified(xi) * yi, want[2][i]);
            }
        }
        const char* const names[3] = {
            name_of<T>("kairn::upward::add (four limbs, double)", "kairn::upward::add (four limbs, float)"),
            name_of<T>("kairn::upward::sub (four limbs, double)", "kairn::upward::sub (four limbs, float)"),
            name_of<T>("kairn::upward::mul (four limbs, double)", "kairn::upward::mul (four limbs, float)")};
        for (int f = 0; f < 3; ++f)
            for (std::size_t i = 0; i < n; ++i) {
                T got[8];
                for (int k = 0; k < 8; ++k) got[k] = z[f][k][i];
                if (!same_limbs4(got, want[f][i]))
                    return fail(s, "a function on arrays of four limbs differs from the same operation on each element",
                                names[f]);
            }
        return true;
    }
};

}  // namespace
/// @endcond
}  // namespace detail

}  // namespace kairn::upward
#undef KAIRN_DETAIL_UPWARD4_REGS
KAIRN_GEN_POP_WARNINGS
