/// @file
/// The round-up interval of two limbs: kairn::upward::Interval<T, 2>, T float or double, an interval
/// of bounds of two limbs of T (double-double, float-float) computed under the rounding mode upward
/// (docs/developer/design/upward-multi.md, "The interface"; docs/concepts/upward.md). Requires the
/// rounding mode upward set by kairn::upward::Scope and the options of docs/concepts/upward.md (GCC
/// and Clang -frounding-math), which the CMake target kairn::upward adds, for every operation that
/// rounds, as kairn/upward.hpp does; this header includes it, and its scopes, pass(), checks and
/// self-check serve both types.
///
/// Every operation runs one kernel of include/kairn/gen/upward2.hpp, generated from the listings
/// gen/kernels/upward_*_2.kernel, for double and for float (overloads of the same names), whose
/// statements are those of gen/claims_upward2.json; whether each is machine-checked is on the proofs
/// page (docs/proofs/index.md), and an operation whose kernel is not proved compiles only with the
/// kairn::unverified marker on an operand, as for one limb. No arithmetic is written here: the
/// members compute exact operations only (moves, sign changes, comparisons), and every operation
/// that rounds, upward or to nearest, is a static function of kairn::upward or is in an unnamed
/// namespace, of internal linkage, as for one limb (the one-limb design page, "Linkage").
///
/// GCC and Clang only, on x86-64 with FMA (-mfma, or -march with it: the generated header refuses
/// the register form without it) and on arm64, or any target in the form of two numbers
/// (KAIRN_UPWARD_FORM_NUMBERS, with a correctly rounded std::fma and std::fmaf). MSVC is refused
/// below: the barriers of the two-limb kernels are those of GCC and Clang (rule U6 of the design
/// page). float and double, as for one limb; no operation mixes the two types.
///
/// What is not here, because no two-limb kernel computes it: division, square root, the hull and
/// the intersection, membership and inclusion, is_whole() and certainly_zero(), the comparisons,
/// the relations other than ieee1788::less and ieee1788::strictLess, is_singleton(), magnitude(),
/// mignitude() and the integer roundings, the conversion to the default type as a member, and the
/// functions on arrays of a negation or with a number. Each fails to compile with a message that
/// says so.
#pragma once

#if defined(_MSC_VER) && !defined(__clang__)
#error "kairn/upward2.hpp: the round-up interval of two limbs is for GCC and Clang: MSVC is not supported (docs/concepts/upward.md)"
#endif

#include "upward.hpp"

// The kernels of two limbs, after the barriers of kairn/upward.hpp that they name.
#include "gen/upward2.hpp"

#include <bit>
#include <cstddef>
#include <cstdint>
#include <limits>
#include <type_traits>

KAIRN_GEN_PUSH_WARNINGS
namespace kairn::upward {

// The two-limb types, partial specializations for float and double (a view read of const T).
// Hidden from Doxygen, which reads these declarations as undocumented variables; the definitions
// below carry the documentation.
/// @cond
template <class T>
    requires ::kairn::detail::limb<T>
class Interval<T, 2>;
template <class T>
    requires ::kairn::detail::limb<std::remove_const_t<T>>
struct View<T, 2>;
/// @endcond

namespace detail {

// The interval of two limbs, which only the functions of this header read and write: its two
// registers, the heads H = (uh, nh) and the second limbs L = (ul, nl).
struct access2 {
    template <class T>
    static KAIRN_FORCEINLINE pair<T> heads(const Interval<T, 2>& x) noexcept;
    template <class T>
    static KAIRN_FORCEINLINE pair<T> tails(const Interval<T, 2>& x) noexcept;
    template <class T>
    static KAIRN_FORCEINLINE Interval<T, 2> make(const pair<T>& h, const pair<T>& l) noexcept;
};

// Whether X is the round-up interval of two limbs, marked or not.
template <class X>
struct is_upward2_t : std::false_type {};
template <class T>
struct is_upward2_t<Interval<T, 2>> : std::true_type {};
template <class X>
struct is_upward2_t<::kairn::Unverified<X>> : is_upward2_t<X> {};
template <class X>
concept upward2_interval = is_upward2_t<std::remove_cvref_t<X>>::value;
template <class X, class Y>
concept marked_pair2 = (::kairn::detail::marked<X> || ::kairn::detail::marked<Y>) && (upward2_interval<X> || upward2_interval<Y>);
template <class X, class Y>
concept marked_rhs2 = ::kairn::detail::marked<Y> && !::kairn::detail::marked<X> && upward2_interval<X>;
// An operand list that holds an interval of two limbs: the operations it does not have.
template <class... X>
concept any_upward2 = (upward2_interval<X> || ...);
// Always false, and dependent: the message of an operation that two limbs do not have.
template <class... X>
inline constexpr bool no_kernel = false;
// The limb type T of the default kairn::Interval<T, 2>, T float or double, and no other type: the
// operand of kairn::upward::from_interval, which converts no other type.
template <class U>
struct default2_of {};
template <class T>
    requires ::kairn::detail::limb<T>
struct default2_of<::kairn::Interval<T, 2>> {
    using type = T;
};
template <class U>
concept default2 = requires { typename default2_of<U>::type; };
// The conversion of an interval of K limbs, K > 2, to two limbs, for the explicit constructor of
// Interval<T, 2> below: declared here, defined for float and double by the header of K limbs
// (kairn/upward4.hpp for K = 4), with `proved`, whether its kernel is proved, and run(x), the
// interval of two limbs.
template <class T, int K>
struct narrowing2;

// The constants of each format that the checks name: `bits`, the unsigned integer of T's width (its
// bit pattern), and max_gap, the gap between +-MAX and the next power of two, the ulp of MAX
// (2^971 in binary64, 2^104 in binary32).
template <class T>
struct format2;
template <>
struct format2<double> {
    using bits = std::uint64_t;
    static constexpr double max_gap = 0x1p971;
};
template <>
struct format2<float> {
    using bits = std::uint32_t;
    static constexpr float max_gap = 0x1p104f;
};

// --- Canonical states -----------------------------------------------------------------------------
//
// The states of two limbs (the design page, "Values"): the empty set, uh and nh quiet NaNs and ul,
// nl NaNs or zeros; otherwise two upper pairs (uh, ul) and (nh, nl), neither crossing the other.
// Comparisons, sign changes, the neighbours of a number by its bit pattern (kairn::gen::next_up_bits and
// next_down_bits: no <cmath>, whose global names a program may use) and subtractions that are exact in
// every mode (the difference of two neighbouring numbers, and d - y below), all exact; a comparison reads a subnormal limb as
// zero under flush to zero, which the callers check first (check_exact, check_upward).

// Whether (h, l) is an upper pair of a nonempty state: h = RU(h + l), that is h neither a NaN nor
// -inf, l a number, l zero when h is +inf, +-MAX or zero, and otherwise -gap(h) < l <= 0 for the
// gap h - pred(h) below h.
template <class T>
KAIRN_FORCEINLINE bool upper_pair(T h, T l) noexcept {
    constexpr T inf = std::numeric_limits<T>::infinity(), max = std::numeric_limits<T>::max();
    if (h != h || l != l || h == -inf || l == inf || l == -inf) return false;
    if (h == inf || h == max || h == -max || h == 0) return l == 0;
    return l <= 0 && -l < h - ::kairn::gen::next_down_bits(h);
}

// Whether (uh, nh, ul, nl), in memory order, is a canonical state of two limbs.
template <class T>
inline bool canonical2(T uh, T nh, T ul, T nl) noexcept {
    if (uh != uh || nh != nh) return quiet_nan(uh) && quiet_nan(nh) && (ul != ul || ul == 0) && (nl != nl || nl == 0);
    if (!upper_pair(uh, ul) || !upper_pair(nh, nl)) return false;
    // Not crossed: uh + ul >= -(nh + nl), with a = -nh. Each pair's value is in (pred(head), head].
    constexpr T inf = std::numeric_limits<T>::infinity();
    if (uh == inf || nh == inf) return true;
    const T a = -nh;
    if (uh < a) return false;
    if (uh == a) return ul == 0 && nl == 0;
    if (::kairn::gen::next_up_bits(a) != uh) return true;
    // uh the number after a: the values cross when |ul| + |nl| > d = uh - a, a power of two, each of
    // the two below d. Without a sum that rounds: both below d / 2, or the larger y at least d / 2 and
    // then d - y exact (Sterbenz).
    const T d = uh - a, x = -ul, y = -nl;
    if (x + x < d && y + y < d) return true;
    return y + y >= d ? x <= d - y : y <= d - x;
}
template <class T>
inline bool canonical2(const Interval<T, 2>& x) noexcept;

// Whether the default two-limb number (x0, x1) is canonical, x0 = RN(x0 + x1), tested exactly in every
// rounding mode (kairn::detail::canonical tests it with a sum that rounds, so only to nearest): x1 is
// at most half the gap between x0 and its neighbour on x1's side, the half a tie that goes to x0 when
// x0's last bit is even. The gap is the difference of two neighbours, exact, or the ulp of MAX beyond
// +-MAX (2^971 in binary64, 2^104 in binary32; MAX's last bit is odd); a doubling is exact here.
template <class T>
KAIRN_FORCEINLINE bool nearest_pair(T x0, T x1) noexcept {
    constexpr T inf = std::numeric_limits<T>::infinity();
    if (x1 == 0) return true;
    if (x0 == 0) return false;
    const T next = x1 > 0 ? ::kairn::gen::next_up_bits(x0) : ::kairn::gen::next_down_bits(x0);
    const T gap = next == inf || next == -inf ? format2<T>::max_gap : (x1 > 0 ? next - x0 : x0 - next);
    const T twice = x1 > 0 ? x1 + x1 : -x1 - x1;
    return twice < gap || (twice == gap && (std::bit_cast<typename format2<T>::bits>(x0) & 1) == 0);
}
// Whether the default kairn::Interval<T, 2> X is canonical (kairn::detail::canonical_interval),
// tested exactly in every rounding mode: the empty set (+inf, -inf), or two canonical bounds, neither
// a NaN, lo < +inf, hi > -inf, lo <= hi.
template <class T>
inline bool canonical_default2(const ::kairn::Interval<T, 2>& x) noexcept {
    constexpr T inf = std::numeric_limits<T>::infinity();
    const T l0 = x.lower().limb[0], l1 = x.lower().limb[1], h0 = x.upper().limb[0], h1 = x.upper().limb[1];
    const auto bound = [](T a0, T a1) noexcept {
        if (::kairn::detail::finite(a0)) return ::kairn::detail::finite(a1) && nearest_pair(a0, a1);
        if (a0 == a0) return a1 == 0;
        return a1 != a1;
    };
    if (!bound(l0, l1) || !bound(h0, h1) || l0 != l0 || h0 != h0) return false;
    if (l0 == inf) return h0 == -inf;
    if (!(inf > l0 && h0 > -inf)) return false;
    return h0 > l0 || (h0 == l0 && h1 >= l1);
}

// --- The checks of a checked build (KAIRN_CHECKS), as for one limb ---------------------------------

KAIRN_DETAIL_COLD inline void report_operand2() noexcept {
    report("an interval given to an operation of kairn/upward2.hpp is not canonical: its limbs (uh, nh, ul, nl) "
           "are neither the empty set (uh and nh quiet NaNs, ul and nl NaNs or zeros) nor two upper pairs (h, l), "
           "h = RU(h + l), of the bounds of an interval, so no guarantee applies to the result");
}
KAIRN_DETAIL_COLD inline void report_limbs2() noexcept {
    report("kairn::upward::Interval<T, 2>::from_limbs: the limbs (uh, nh, ul, nl) are not those of a canonical "
           "state (the empty set: uh and nh quiet NaNs, ul and nl NaNs or zeros; or two upper pairs (h, l), h = "
           "RU(h + l), of the bounds of an interval)");
}
KAIRN_DETAIL_COLD inline void report_default2() noexcept {
    report("kairn::upward::from_interval(kairn::Interval<T, 2>): the interval converted is not canonical (the "
           "empty set (+inf, -inf), or bounds lo <= hi, neither a NaN, with lo < +inf, hi > -inf and each canonical)");
}
KAIRN_DETAIL_COLD inline void report_element2() noexcept {
    report("a function on arrays of kairn/upward2.hpp: an element (uh[i], nh[i], ul[i], nl[i]) of a view read is "
           "not a canonical state, so no guarantee applies to the result");
}

template <class T>
KAIRN_FORCEINLINE void check_rounding([[maybe_unused]] const Interval<T, 2>& x) noexcept {
#if KAIRN_CHECKS
    if (check_upward() && !canonical2(x)) report_operand2();
#endif
}
template <class T>
KAIRN_FORCEINLINE void check_rounding([[maybe_unused]] const Interval<T, 2>& x,
                                      [[maybe_unused]] const Interval<T, 2>& y) noexcept {
#if KAIRN_CHECKS
    if (check_upward() && !(canonical2(x) && canonical2(y))) report_operand2();
#endif
}
template <class T>
KAIRN_FORCEINLINE void check_operand([[maybe_unused]] const Interval<T, 2>& x) noexcept {
#if KAIRN_CHECKS
    if (check_exact() && !canonical2(x)) report_operand2();
#endif
}

// --- The exact operations, one kernel each (external linkage: the same in every file) -------------

// Declared here for the members of the type, defined after it.
// The interval of two numbers (upward_make_2): every pair of values is accepted.
template <class T>
KAIRN_FORCEINLINE Interval<T, 2> make2(T lo, T hi) noexcept;
// The state of a one-limb interval (upward_from_upward1_2): the same set, second limbs zero.
template <class T>
KAIRN_FORCEINLINE Interval<T, 2> from_upward1(const Interval<T, 1>& x) noexcept;
template <class T>
KAIRN_FORCEINLINE T lower(const Interval<T, 2>& x) noexcept;
template <class T>
KAIRN_FORCEINLINE T upper(const Interval<T, 2>& x) noexcept;
template <class T>
KAIRN_FORCEINLINE bool is_empty(const Interval<T, 2>& x) noexcept;
template <class T>
KAIRN_FORCEINLINE bool positive(const Interval<T, 2>& x) noexcept;
template <class T>
KAIRN_FORCEINLINE bool negative(const Interval<T, 2>& x) noexcept;
template <class T>
KAIRN_FORCEINLINE bool contains_zero(const Interval<T, 2>& x) noexcept;
template <class T>
KAIRN_FORCEINLINE bool is_common(const Interval<T, 2>& x) noexcept;

}  // namespace detail

// --- The type -------------------------------------------------------------------------------------

/// An interval of T, float or double, kept as two upper pairs of T and computed under the rounding
/// mode upward: the round-up interval of two limbs, an opt-in alternative to kairn::Interval<T, 2>
/// used only for speed (docs/developer/design/upward-multi.md, docs/concepts/upward.md). Requires the
/// rounding mode upward set by kairn::upward::Scope and the options of docs/concepts/upward.md (GCC
/// and Clang -frounding-math) for every operation that rounds.
///
/// A value is the interval [a, b] kept as two upper pairs, (uh, ul) of value b and (nh, nl) of value
/// -a, the stored values being the bounds exactly; a pair (h, l) is upper-normalized, h = RU(h + l),
/// that is l <= 0 and h + l > pred(h) (the design page, "Values"). In registers, the heads (uh, nh)
/// and the second limbs (ul, nl), lane 0 the upper bound, as Interval<T> holds (u, n); in
/// memory uh, nh, ul, nl. The canonical states: the empty set, uh and nh quiet NaNs, ul and nl NaNs
/// or zeros; a nonempty interval, each pair upper-normalized with finite limbs, or (+inf, 0) for an
/// unbounded side, a head +-MAX with a second limb zero, and a <= b; the whole line (+inf, 0),
/// (+inf, 0). A head is never -inf, a second limb never infinite. As for the default interval, the
/// members are real numbers. Every operation returns a canonical state and requires canonical
/// operands (checked when KAIRN_CHECKS is 1).
///
/// What an operation guarantees is its kernel's statement (gen/claims_upward2.json; the design page,
/// "Statements"), the same for both formats: the result is canonical, empty exactly when an operand
/// is, and contains every value of the operation on members of the operands (0 times infinity being
/// 0, as the members are real numbers); for bounded operands whose exact range is within half the
/// overflow threshold, the result is bounded and each of its bounds is outside the exact one by at
/// most A |v| + B, v that bound: A = 64 u^2 and B = 16 eta for a sum or a difference, A = 40 u^2 and
/// B = 8 eta for a product, a square and a product by a number, with u = 2^-53 and eta = 2^-1074 for
/// double, u = 2^-24 and eta = 2^-149 for float (not the tightest pair: the one-limb type is exactly
/// rounded, this one is not); a bounded result means a range within MAX. Near MAX a bound may become
/// infinite where the exact one is finite. Whether each statement is machine-checked yet is on the
/// proofs page (docs/proofs/index.md).
///
/// No conversion between this type and another interval is implicit, nor between the two formats:
/// Interval<T, 2>(x) of a one-limb x of the same T and Interval<T>(y) of a two-limb y are exact;
/// from the default kairn::Interval<T, 2>, kairn::upward::from_interval(x) rounds upward (inside a
/// Scope), and to it kairn::upward::to_interval(y) rounds to nearest (outside every upward scope).
/// Copyable; external linkage, so that files pass intervals to one another; every member computes
/// only exact operations. A partial specialization for T float or double, so that any other T
/// refuses to compile.
template <class T>
    requires ::kairn::detail::limb<T>
class Interval<T, 2> {
    using pair_type = detail::pair<T>;
    pair_type h_, l_;

    friend struct detail::access2;
    Interval(detail::raw_t, const pair_type& h, const pair_type& l) noexcept : h_(h), l_(l) {}

public:
    /// The point 0: [0, 0], every limb +0. Exact; checks nothing.
    Interval() noexcept
        : h_(detail::kernels::pair_make(T(0), T(0))), l_(detail::kernels::pair_make(T(0), T(0))) {}
    /// [a, a] (kernel upward_make_2 on (a, a)): the whole line for a NaN or an infinite a, as
    /// kairn::Interval<T, 2>(a). Exact.
    Interval(T a) noexcept
        requires detail::proved<detail::status::upward_make_2, T>
        : Interval(detail::make2(a, a)) {}
    /// The same with a marked operand: see kairn::Unverified.
    explicit Interval(::kairn::Unverified<T> a) noexcept : Interval(detail::make2(a.value, a.value)) {}
    /// The interval of two bounds (kernel upward_make_2), with the cases of Interval<T>(lo, hi):
    /// the whole line when a bound is a NaN and when both are the same infinity, the empty set when
    /// lo > hi, otherwise [lo, hi] with second limbs zero, the half-lines and the whole line
    /// included. Every pair of values is accepted. Exact.
    Interval(T lo, T hi) noexcept
        requires detail::proved<detail::status::upward_make_2, T>
        : Interval(detail::make2(lo, hi)) {}
    /// The same with a marked lower bound.
    Interval(::kairn::Unverified<T> lo, T hi) noexcept : Interval(detail::make2(lo.value, hi)) {}
    /// The same set as Interval(lo, hi), under the name of kairn::Interval<T, 2>::from_bounds.
    [[nodiscard]] static Interval from_bounds(T lo, T hi) noexcept
        requires detail::proved<detail::status::upward_make_2, T>
    {
        return detail::make2(lo, hi);
    }
    /// The same with a marked lower bound.
    [[nodiscard]] static Interval from_bounds(::kairn::Unverified<T> lo, T hi) noexcept {
        return detail::make2(lo.value, hi);
    }
    /// The one-limb round-up interval X of the same T as two limbs (kernel upward_from_upward1_2):
    /// the same set, its pairs (u, 0) and (n, 0). X must be canonical (checked when KAIRN_CHECKS is
    /// 1). Exact. Explicit: a conversion by name. The conversion back is the explicit constructor of
    /// Interval<T>.
    explicit Interval(const Interval<T, 1>& x) noexcept
        requires detail::proved<detail::status::upward_from_upward1_2, T>
        : Interval(detail::from_upward1(x)) {}
    /// The same with a marked operand.
    explicit Interval(const ::kairn::Unverified<Interval<T, 1>>& x) noexcept
        : Interval(detail::from_upward1(x.value)) {}
    /// The round-up interval of four limbs X of the same T (kairn/upward4.hpp, Interval<T, 4>) as
    /// two limbs, by the kernel that header names for it: the first two limbs of each expansion, the
    /// tightest upper pairs above the upper bound and the negated lower bound, so the narrowest
    /// two-limb interval that contains X. Exact. Explicit: a conversion by name.
    template <class U, int J>
        requires(std::is_same_v<U, T> && J > 2 && detail::narrowing2<U, J>::proved)
    explicit Interval(const Interval<U, J>& x) noexcept : Interval(detail::narrowing2<U, J>::run(x)) {}
    /// The same with a marked operand.
    template <class U, int J>
        requires(std::is_same_v<U, T> && J > 2)
    explicit Interval(const ::kairn::Unverified<Interval<U, J>>& x) noexcept
        : Interval(detail::narrowing2<U, J>::run(x.value)) {}
    /// The default kairn::Interval<T, 2> is not converted by a constructor: the conversion rounds
    /// upward, so it is kairn::upward::from_interval(x), a function of internal linkage, inside a
    /// kairn::upward::Scope.
    template <class U>
        requires std::is_same_v<U, ::kairn::Interval<T, 2>>
    explicit Interval(const U&) noexcept {
        static_assert(detail::no_kernel<U>,
                      "kairn::upward::Interval<T, 2> has no constructor from kairn::Interval<T, 2>: the conversion "
                      "rounds upward, so it is kairn::upward::from_interval(x), inside a kairn::upward::Scope");
    }

    /// The empty set: every limb a quiet NaN. Checks nothing.
    [[nodiscard]] static Interval empty() noexcept {
        constexpr T nan = std::numeric_limits<T>::quiet_NaN();
        return Interval(detail::raw, detail::kernels::pair_make(nan, nan), detail::kernels::pair_make(nan, nan));
    }
    /// The whole line, (+inf, 0), (+inf, 0). Checks nothing.
    [[nodiscard]] static Interval whole() noexcept {
        constexpr T inf = std::numeric_limits<T>::infinity();
        return Interval(detail::raw, detail::kernels::pair_make(inf, inf), detail::kernels::pair_make(T(0), T(0)));
    }
    /// The interval whose limbs are (p[0], p[1], p[2], p[3]) = (uh, nh, ul, nl), two loads of the
    /// registers: how a program moves an interval through its own storage. Precondition: a
    /// canonical state, as an operation returns it (checked when KAIRN_CHECKS is 1, after flush to
    /// zero; not otherwise, and then no guarantee applies to the results, with no undefined
    /// behavior). The round trip to_limbs of from_limbs gives every bit back.
    [[nodiscard]] static Interval from_limbs(const T* p) noexcept {
#if KAIRN_CHECKS
        if (detail::check_exact() && !detail::canonical2(p[0], p[1], p[2], p[3])) detail::report_limbs2();
#endif
        return Interval(detail::raw, detail::kernels::pair_load(p), detail::kernels::pair_load(p + 2));
    }
    /// Writes the limbs (uh, nh, ul, nl) to p[0] to p[3], two stores of the registers. Checks
    /// nothing.
    void to_limbs(T* p) const noexcept {
        detail::kernels::pair_store(p, h_);
        detail::kernels::pair_store(p + 2, l_);
    }

    /// The lower bound rounded down to a number (kernel upward_bounds_2): -nh, -inf when unbounded
    /// below, +inf for the empty set, as kairn::Interval<T, 1>::lower(). Exact.
    T lower() const noexcept
        requires detail::proved<detail::status::upward_bounds_2, T>
    {
        return detail::lower(*this);
    }
    /// The upper bound rounded up to a number (kernel upward_bounds_2): uh, +inf when unbounded
    /// above, -inf for the empty set. Exact.
    T upper() const noexcept
        requires detail::proved<detail::status::upward_bounds_2, T>
    {
        return detail::upper(*this);
    }
    /// Whether this is the empty set (kernel upward_empty_2): NaN heads. Exact.
    bool is_empty() const noexcept
        requires detail::proved<detail::status::upward_empty_2, T>
    {
        return detail::is_empty(*this);
    }
    /// Whether this is a nonempty bounded interval: both heads finite, from their bit patterns, so
    /// false for the empty set, the whole line and the half-lines. A test written here, as the
    /// one-limb type's, with no kernel, and not machine-checked; is_common() gives the same answer
    /// from a kernel. Checks nothing.
    bool is_finite() const noexcept {
        return ::kairn::detail::finite(detail::kernels::pair_upper(h_)) &&
               ::kairn::detail::finite(detail::kernels::pair_nlower(h_));
    }
    /// Whether this is a common interval of IEEE 1788 (isCommonInterval): nonempty and bounded,
    /// both heads below +inf (kernel upward_common_2; the second limbs are not read). The answer of
    /// is_finite(), proved. Exact.
    bool is_common() const noexcept
        requires detail::proved<detail::status::upward_common_2, T>
    {
        return detail::is_common(*this);
    }
    /// Whether every member is positive and the interval is not empty (kernel upward_positive_2):
    /// nh < 0. Exact; false for the empty set.
    bool certainly_positive() const noexcept
        requires detail::proved<detail::status::upward_positive_2, T>
    {
        return detail::positive(*this);
    }
    /// Whether every member is negative and the interval is not empty (kernel upward_negative_2):
    /// uh < 0. Exact; false for the empty set.
    bool certainly_negative() const noexcept
        requires detail::proved<detail::status::upward_negative_2, T>
    {
        return detail::negative(*this);
    }
    /// Whether 0 is a member (kernel upward_zero_2): nh >= 0 and uh >= 0. Exact; false for the
    /// empty set.
    bool contains_zero() const noexcept
        requires detail::proved<detail::status::upward_zero_2, T>
    {
        return detail::contains_zero(*this);
    }

    /// Not here: the conversion to the default type rounds to nearest, so it is
    /// kairn::upward::to_interval(x), of internal linkage, outside every upward scope.
    template <class... A>
    void to_interval(const A&...) const noexcept {
        static_assert(detail::no_kernel<A...>,
                      "kairn::upward::Interval<T, 2>::to_interval() does not exist: the conversion rounds to "
                      "nearest, so it is kairn::upward::to_interval(x), outside every kairn::upward::Scope");
    }
    /// Not here: no two-limb kernel computes it (docs/concepts/upward.md).
    template <class... A>
    void is_whole(const A&...) const noexcept {
        static_assert(detail::no_kernel<A...>, "kairn::upward::Interval<T, 2> has no is_whole(): no two-limb "
                                               "kernel computes it (docs/concepts/upward.md)");
    }
    /// Not here: no two-limb kernel computes it; contains_zero() is the test of 0.
    template <class... A>
    void certainly_zero(const A&...) const noexcept {
        static_assert(detail::no_kernel<A...>, "kairn::upward::Interval<T, 2> has no certainly_zero(): no "
                                               "two-limb kernel computes it (docs/concepts/upward.md)");
    }
    /// Not here: no two-limb kernel computes it; contains_zero() is the test of 0.
    template <class... A>
    void contains(const A&...) const noexcept {
        static_assert(detail::no_kernel<A...>, "kairn::upward::Interval<T, 2> has no contains(): no two-limb "
                                               "kernel computes it (docs/concepts/upward.md)");
    }
    /// Not here: no two-limb kernel computes it.
    template <class... A>
    void hull(const A&...) const noexcept {
        static_assert(detail::no_kernel<A...>, "kairn::upward::Interval<T, 2> has no hull(): no two-limb kernel "
                                               "computes it (docs/concepts/upward.md)");
    }
    /// Not here: no two-limb kernel computes it.
    template <class... A>
    void intersection(const A&...) const noexcept {
        static_assert(detail::no_kernel<A...>, "kairn::upward::Interval<T, 2> has no intersection(): no "
                                               "two-limb kernel computes it (docs/concepts/upward.md)");
    }    /// Not here (stage S1): no two-limb kernel computes it; a singleton needs the exact sum of the
    /// limbs of both bounds (docs/concepts/upward.md).
    template <class... A>
    void is_singleton(const A&...) const noexcept {
        static_assert(detail::no_kernel<A...>, "kairn::upward::Interval<T, 2> has no is_singleton(): no "
                                               "two-limb kernel computes it (docs/concepts/upward.md)");
    }
    /// Not here (stage S1): no two-limb kernel computes it; kairn::upward::abs(x).upper() bounds it.
    template <class... A>
    void magnitude(const A&...) const noexcept {
        static_assert(detail::no_kernel<A...>, "kairn::upward::Interval<T, 2> has no magnitude(): no "
                                               "two-limb kernel computes it (docs/concepts/upward.md)");
    }
    /// Not here (stage S1): no two-limb kernel computes it; kairn::upward::abs(x).lower() bounds it.
    template <class... A>
    void mignitude(const A&...) const noexcept {
        static_assert(detail::no_kernel<A...>, "kairn::upward::Interval<T, 2> has no mignitude(): no "
                                               "two-limb kernel computes it (docs/concepts/upward.md)");
    }
};

/// A view of n states of two limbs in four plain arrays, owning nothing: uh[i], ul[i] the upper pair
/// and nh[i], nl[i] the pair of the negated lower bound of element i (the design page, "The
/// interface"). T is float or double for a view written, const float or const double for a view
/// read; a view of T converts to a view of const T. External linkage.
template <class T>
    requires ::kairn::detail::limb<std::remove_const_t<T>>
struct View<T, 2> {
    T* uh;                ///< The heads of the upper bounds.
    T* ul;                ///< The second limbs of the upper bounds.
    T* nh;                ///< The heads of the negated lower bounds.
    T* nl;                ///< The second limbs of the negated lower bounds.
    std::size_t size;     ///< The number of elements.
    /// The view of n elements of the four arrays.
    View(T* upper_heads, T* upper_tails, T* nlower_heads, T* nlower_tails, std::size_t n) noexcept
        : uh(upper_heads), ul(upper_tails), nh(nlower_heads), nl(nlower_tails), size(n) {}
    /// A view read of the arrays of a view written.
    template <class U>
        requires(std::is_same_v<const U, T> && !std::is_same_v<U, T>)
    View(const View<U, 2>& v) noexcept : uh(v.uh), ul(v.ul), nh(v.nh), nl(v.nl), size(v.size) {}
};

}  // namespace kairn::upward

namespace kairn {

/// The marked form of a round-up interval of two limbs: see kairn::Unverified. The members without
/// an operand, reached on the marked interval itself: kairn::unverified(x).lower(), ...
template <class T>
struct Unverified<upward::Interval<T, 2>> {
    upward::Interval<T, 2> value;  ///< The operand.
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
KAIRN_FORCEINLINE Unverified<upward::Interval<T, 2>> unverified(const upward::Interval<T, 2>& x) noexcept {
    return {x};
}

/// The marked form of a view of two limbs read by a function on arrays of kairn/upward2.hpp.
template <class T>
struct Unverified<upward::View<T, 2>> {
    upward::View<T, 2> value;  ///< The operand.
};
/// Marks the view x of two limbs, read by a function on arrays (as its first input), as an operand
/// of an operation whose proof is not checked yet; a view of T becomes a view of const T.
template <class T>
KAIRN_FORCEINLINE Unverified<upward::View<const std::remove_const_t<T>, 2>> unverified(const upward::View<T, 2>& x) noexcept {
    return {x};
}

}  // namespace kairn

namespace kairn::upward {

namespace detail {

template <class T>
KAIRN_FORCEINLINE pair<T> access2::heads(const Interval<T, 2>& x) noexcept {
    return x.h_;
}
template <class T>
KAIRN_FORCEINLINE pair<T> access2::tails(const Interval<T, 2>& x) noexcept {
    return x.l_;
}
template <class T>
KAIRN_FORCEINLINE Interval<T, 2> access2::make(const pair<T>& h, const pair<T>& l) noexcept {
    return Interval<T, 2>(raw, h, l);
}

template <class T>
inline bool canonical2(const Interval<T, 2>& x) noexcept {
    const pair<T> h = access2::heads(x), l = access2::tails(x);
    return canonical2(kernels::pair_upper(h), kernels::pair_nlower(h), kernels::pair_upper(l), kernels::pair_nlower(l));
}

template <class T>
KAIRN_FORCEINLINE Interval<T, 2> make2(T lo, T hi) noexcept {
    check_exact();
    pair<T> h{}, l{};
    kernels::upward_make_2(lo, hi, h, l);
    return access2::make<T>(h, l);
}
template <class T>
KAIRN_FORCEINLINE Interval<T, 2> from_upward1(const Interval<T, 1>& x) noexcept {
    check_operand(x);
    pair<T> h{}, l{};
    kernels::upward_from_upward1_2(access::get(x), h, l);
    return access2::make<T>(h, l);
}
// The heads as one limb (upward_to_upward1_2): the narrowest one-limb interval around X.
template <class T>
KAIRN_FORCEINLINE Interval<T, 1> to_upward1(const Interval<T, 2>& x) noexcept {
    check_operand(x);
    pair<T> z{};
    kernels::upward_to_upward1_2(access2::heads(x), access2::tails(x), z);
    return access::make<T>(z);
}
template <class T>
    requires ::kairn::detail::limb<T>
struct narrowing<T, 2> {
    static constexpr bool proved = status::upward_to_upward1_2<T>::proved;
    static KAIRN_FORCEINLINE Interval<T, 1> run(const Interval<T, 2>& x) noexcept { return to_upward1(x); }
};
// The bounds of one limb (upward_bounds_2): -nh and uh, +inf and -inf for the empty set.
template <class T>
KAIRN_FORCEINLINE void bounds(const Interval<T, 2>& x, T& lo, T& hi) noexcept {
    check_operand(x);
    kernels::upward_bounds_2(access2::heads(x), access2::tails(x), lo, hi);
}
template <class T>
KAIRN_FORCEINLINE T lower(const Interval<T, 2>& x) noexcept {
    T lo = 0, hi = 0;
    bounds(x, lo, hi);
    return lo;
}
template <class T>
KAIRN_FORCEINLINE T upper(const Interval<T, 2>& x) noexcept {
    T lo = 0, hi = 0;
    bounds(x, lo, hi);
    return hi;
}
// -X (upward_neg_2): the two pairs exchanged.
template <class T>
KAIRN_FORCEINLINE Interval<T, 2> neg(const Interval<T, 2>& x) noexcept {
    check_operand(x);
    pair<T> h{}, l{};
    kernels::upward_neg_2(access2::heads(x), access2::tails(x), h, l);
    return access2::make<T>(h, l);
}
// The predicates, each one kernel with one mask.
#define KAIRN_DETAIL_UPWARD2_PREDICATE(NAME, KERNEL)                         \
    template <class T>                                                       \
    KAIRN_FORCEINLINE bool NAME(const Interval<T, 2>& x) noexcept {         \
        check_operand(x);                                                    \
        bool m = false;                                                      \
        kernels::KERNEL(access2::heads(x), access2::tails(x), m);            \
        return m;                                                            \
    }
KAIRN_DETAIL_UPWARD2_PREDICATE(is_empty, upward_empty_2)
KAIRN_DETAIL_UPWARD2_PREDICATE(positive, upward_positive_2)
KAIRN_DETAIL_UPWARD2_PREDICATE(negative, upward_negative_2)
KAIRN_DETAIL_UPWARD2_PREDICATE(contains_zero, upward_zero_2)
KAIRN_DETAIL_UPWARD2_PREDICATE(is_common, upward_common_2)
#undef KAIRN_DETAIL_UPWARD2_PREDICATE
// The exact operations of stage S1 (the design page, "The exact operations of stage S1"), each one
// kernel of comparisons and selections, the same result in every mode: |X|, the minimum and the
// maximum of two intervals (is_common above), and the relations less and strictLess of IEEE 1788.
template <class T>
KAIRN_FORCEINLINE Interval<T, 2> abs(const Interval<T, 2>& x) noexcept {
    check_operand(x);
    pair<T> h{}, l{};
    kernels::upward_abs_2(access2::heads(x), access2::tails(x), h, l);
    return access2::make<T>(h, l);
}
#define KAIRN_DETAIL_UPWARD2_SELECTION(NAME, KERNEL)                                                     \
    template <class T>                                                                                  \
    KAIRN_FORCEINLINE Interval<T, 2> NAME(const Interval<T, 2>& x, const Interval<T, 2>& y) noexcept {  \
        check_operand(x);                                                                               \
        check_operand(y);                                                                               \
        pair<T> h{}, l{};                                                                               \
        kernels::KERNEL(access2::heads(x), access2::tails(x), access2::heads(y), access2::tails(y), h, l); \
        return access2::make<T>(h, l);                                                                  \
    }
KAIRN_DETAIL_UPWARD2_SELECTION(minimum, upward_min_2)
KAIRN_DETAIL_UPWARD2_SELECTION(maximum, upward_max_2)
#undef KAIRN_DETAIL_UPWARD2_SELECTION
#define KAIRN_DETAIL_UPWARD2_RELATION(NAME, KERNEL)                                                     \
    template <class T>                                                                                 \
    KAIRN_FORCEINLINE bool NAME(const Interval<T, 2>& x, const Interval<T, 2>& y) noexcept {           \
        check_operand(x);                                                                              \
        check_operand(y);                                                                              \
        bool m = false;                                                                                \
        kernels::KERNEL(access2::heads(x), access2::tails(x), access2::heads(y), access2::tails(y), m); \
        return m;                                                                                      \
    }
KAIRN_DETAIL_UPWARD2_RELATION(rel_less, upward_rel_less_2)
KAIRN_DETAIL_UPWARD2_RELATION(rel_strict_less, upward_rel_strict_less_2)
#undef KAIRN_DETAIL_UPWARD2_RELATION

// --- The operations that round (internal linkage: each file compiles its own) ----------------------
//
// The compositions, as for one limb: x - t is x + (-t), t - x is -(x + (-t)), each a kernel and an
// exact negation, argued and not machine-checked as one statement; t + x and t x are the kernels with
// the operands exchanged. The number t passes through a barrier before it is negated. The width and
// the radius round upward, the conversion from the default type upward, the conversion to it to
// nearest.
/// @cond
namespace {
#define KAIRN_DETAIL_UPWARD2_ROUNDED(NAME, KERNEL)                                                                 \
    template <class T>                                                                                           \
    KAIRN_FORCEINLINE Interval<T, 2> NAME(const Interval<T, 2>& x, const Interval<T, 2>& y) noexcept {           \
        check_rounding(x, y);                                                                                    \
        pair<T> h{}, l{};                                                                                        \
        kernels::KERNEL(access2::heads(x), access2::tails(x), access2::heads(y), access2::tails(y), h, l);       \
        return access2::make<T>(h, l);                                                                           \
    }
KAIRN_DETAIL_UPWARD2_ROUNDED(add, upward_add_2)
KAIRN_DETAIL_UPWARD2_ROUNDED(sub, upward_sub_2)
KAIRN_DETAIL_UPWARD2_ROUNDED(mul, upward_mul_2)
#undef KAIRN_DETAIL_UPWARD2_ROUNDED
template <class T>
KAIRN_FORCEINLINE Interval<T, 2> add(const Interval<T, 2>& x, std::type_identity_t<T> t) noexcept {
    check_rounding(x);
    pair<T> h{}, l{};
    kernels::upward_add_num_2(access2::heads(x), access2::tails(x), t, h, l);
    return access2::make<T>(h, l);
}
template <class T>
KAIRN_FORCEINLINE Interval<T, 2> add(std::type_identity_t<T> t, const Interval<T, 2>& x) noexcept {
    return detail::add<T>(x, t);
}
template <class T>
KAIRN_FORCEINLINE Interval<T, 2> sub(const Interval<T, 2>& x, std::type_identity_t<T> t) noexcept {
    T nt = t;
    KAIRN_DETAIL_UPWARD_BARRIER(nt);
    nt = -nt;
    return detail::add<T>(x, nt);
}
template <class T>
KAIRN_FORCEINLINE Interval<T, 2> sub(std::type_identity_t<T> t, const Interval<T, 2>& x) noexcept {
    return detail::neg(detail::sub<T>(x, t));
}
template <class T>
KAIRN_FORCEINLINE Interval<T, 2> mul(const Interval<T, 2>& x, std::type_identity_t<T> t) noexcept {
    check_rounding(x);
    pair<T> h{}, l{};
    kernels::upward_mul_num_2(access2::heads(x), access2::tails(x), t, h, l);
    return access2::make<T>(h, l);
}
template <class T>
KAIRN_FORCEINLINE Interval<T, 2> mul(std::type_identity_t<T> t, const Interval<T, 2>& x) noexcept {
    return detail::mul<T>(x, t);
}
template <class T>
KAIRN_FORCEINLINE Interval<T, 2> sqr(const Interval<T, 2>& x) noexcept {
    check_rounding(x);
    pair<T> h{}, l{};
    kernels::upward_sqr_2(access2::heads(x), access2::tails(x), h, l);
    return access2::make<T>(h, l);
}
template <class T>
KAIRN_FORCEINLINE T width(const Interval<T, 2>& x) noexcept {
    check_rounding(x);
    T w = 0;
    kernels::upward_width_2(access2::heads(x), access2::tails(x), w);
    return w;
}
template <class T>
KAIRN_FORCEINLINE T radius(const Interval<T, 2>& x) noexcept {
    check_rounding(x);
    T r = 0;
    kernels::upward_radius_2(access2::heads(x), access2::tails(x), r);
    return r;
}
template <class T>
KAIRN_FORCEINLINE Interval<T, 2> from_interval2(const ::kairn::Interval<T, 2>& x) noexcept {
#if KAIRN_CHECKS
    if (check_upward() && !canonical_default2(x)) report_default2();
#endif
    pair<T> h{}, l{};
    kernels::upward_from_interval_2(x.lower().limb[0], x.lower().limb[1], x.upper().limb[0], x.upper().limb[1], h, l);
    return access2::make<T>(h, l);
}
// The default interval, its bounds after a barrier (as Interval<T>::to_interval()), so that a
// computation of the default types on the result happens after the most recent boundary of a scope.
template <class T>
KAIRN_FORCEINLINE ::kairn::Interval<T, 2> to_interval2(const Interval<T, 2>& x) noexcept {
#if KAIRN_CHECKS
    // The environment of the default types (the mode to nearest, flush to zero off), as their
    // operations check it.
    if (::kairn::detail::check_environment() && !canonical2(x)) report_operand2();
#endif
    T l0 = 0, l1 = 0, u0 = 0, u1 = 0;
    kernels::upward_to_interval_2(access2::heads(x), access2::tails(x), l0, l1, u0, u1);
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
// The quotient and the root of stage S3, as those of one limb (kairn/upward.hpp; the owner's
// decision of 2026-12-17, "Straightforward, then measure"): the default interval's kernel
// (interval_div_2, interval_sqrt_2) between the conversions, upward_to_interval_2 and the kernel to
// nearest inside a scope of its own that writes the register only, upward_from_interval_2 upward
// after it, in the caller's scope; each value crosses a boundary through a barrier (the kernels of
// this header have their own on their inputs and outputs, the default kernel's result gets one
// inside the scope and one after it). One theorem for each (proofs/theories/IeeeComposed.v,
// upward_div_2_contains and upward_sqrt_2_contains).
template <class T, class Kernel>
concept through_default2 = proved<status::upward_to_interval_2, T> && proved<status::upward_from_interval_2, T> &&
                           ::kairn::detail::proof_checked<Kernel>;
// A default interval of two limbs, each limb after a barrier.
template <class T>
KAIRN_FORCEINLINE ::kairn::Interval<T, 2> pinned2(const ::kairn::Interval<T, 2>& z) noexcept {
    T l0 = z.lower().limb[0], l1 = z.lower().limb[1], u0 = z.upper().limb[0], u1 = z.upper().limb[1];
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
// An operand of the default kernel, made inside the scope to nearest: the default interval of a
// round-up one (upward_to_interval_2, which rounds to nearest), or Interval(t) of a number t.
template <class T>
KAIRN_FORCEINLINE ::kairn::Interval<T, 2> nearest_operand2(const Interval<T, 2>& x) noexcept {
    return to_interval2(x);
}
template <class T>
KAIRN_FORCEINLINE ::kairn::Interval<T, 2> nearest_operand2(T t) noexcept {
    return ::kairn::Interval<T, 2>(::kairn::upward::pass(t));
}
template <class T, class A, class B>
KAIRN_FORCEINLINE Interval<T, 2> div2(const A& a, const B& b) noexcept {
    ::kairn::Interval<T, 2> z;
    {
        BasicScope<Direction::nearest, false> nearest;
        z = pinned2(::kairn::detail::interval_div(nearest_operand2<T>(a), nearest_operand2<T>(b)));
    }
    return from_interval2(pinned2(z));
}
template <class T>
KAIRN_FORCEINLINE Interval<T, 2> div(const Interval<T, 2>& x, const Interval<T, 2>& y) noexcept {
    check_rounding(x, y);
    return div2<T>(x, y);
}
template <class T>
KAIRN_FORCEINLINE Interval<T, 2> div(const Interval<T, 2>& x, std::type_identity_t<T> t) noexcept {
    check_rounding(x);
    return div2<T>(x, t);
}
template <class T>
KAIRN_FORCEINLINE Interval<T, 2> div(std::type_identity_t<T> t, const Interval<T, 2>& y) noexcept {
    check_rounding(y);
    return div2<T>(t, y);
}
template <class T>
KAIRN_FORCEINLINE Interval<T, 2> recip(const Interval<T, 2>& y) noexcept {
    check_rounding(y);
    return div2<T>(T(1), y);
}
template <class T>
KAIRN_FORCEINLINE Interval<T, 2> sqrt(const Interval<T, 2>& x) noexcept {
    check_rounding(x);
    ::kairn::Interval<T, 2> z;
    {
        BasicScope<Direction::nearest, false> nearest;
        z = pinned2(::kairn::detail::interval_sqrt(to_interval2(x)));
    }
    return from_interval2(pinned2(z));
}
}  // namespace
/// @endcond

}  // namespace detail

// --- The operators and the functions that round ---------------------------------------------------
//
// Function templates on T, deduced float or double from Interval<T, 2>, so that no interval operand
// converts (and no operation mixes the two formats) and so that each compiles without
// kairn::unverified only when its kernel is proved; a number is any value that converts to T
// (std::type_identity_t). Every one that rounds upward needs an upward scope (kairn::upward::Scope,
// or the scope of a function on arrays) and is static, of internal linkage. The statements are those
// of the kernels' claims (gen/claims_upward2.json; the class's comment says what they guarantee).

/// X + Y (kernel upward_add_2): the sum of the two upper pairs of each side. Rounds.
template <class T>
    requires detail::proved<detail::status::upward_add_2, T>
static KAIRN_FORCEINLINE Interval<T, 2> operator+(const Interval<T, 2>& x, const Interval<T, 2>& y) noexcept {
    return detail::add(x, y);
}
/// X - Y (kernel upward_sub_2): X + (-Y), Y's pairs exchanged. Rounds.
template <class T>
    requires detail::proved<detail::status::upward_sub_2, T>
static KAIRN_FORCEINLINE Interval<T, 2> operator-(const Interval<T, 2>& x, const Interval<T, 2>& y) noexcept {
    return detail::sub(x, y);
}
/// X * Y (kernel upward_mul_2): the candidates of the sign table's case, products of pairs on a
/// fast path; where a leading product is not finite and below MAX in magnitude (an operand empty or
/// unbounded, 0 times infinity, overflow), the one-limb product on the heads (kernel
/// upward_mul_special_2, the design page's decision 9); [0, 0] times every nonempty interval
/// [0, 0]. Rounds.
template <class T>
    requires detail::proved<detail::status::upward_mul_2, T>
static KAIRN_FORCEINLINE Interval<T, 2> operator*(const Interval<T, 2>& x, const Interval<T, 2>& y) noexcept {
    return detail::mul(x, y);
}
/// X + t (kernel upward_add_num_2): the whole line for a t that is not finite (the empty set for an
/// empty X). Rounds.
template <class T>
    requires detail::proved<detail::status::upward_add_num_2, T>
static KAIRN_FORCEINLINE Interval<T, 2> operator+(const Interval<T, 2>& x, std::type_identity_t<T> t) noexcept {
    return detail::add(x, t);
}
/// t + X (kernel upward_add_num_2, the operands exchanged): X + t. Rounds.
template <class T>
    requires detail::proved<detail::status::upward_add_num_2, T>
static KAIRN_FORCEINLINE Interval<T, 2> operator+(std::type_identity_t<T> t, const Interval<T, 2>& x) noexcept {
    return detail::add(t, x);
}
/// X - t: X + (-t) (kernel upward_add_num_2 and an exact negation). Rounds.
template <class T>
    requires detail::proved<detail::status::upward_add_num_2, T>
static KAIRN_FORCEINLINE Interval<T, 2> operator-(const Interval<T, 2>& x, std::type_identity_t<T> t) noexcept {
    return detail::sub(x, t);
}
/// t - X: -(X + (-t)) (kernels upward_add_num_2 and upward_neg_2, and an exact negation). Rounds.
template <class T>
    requires(detail::proved<detail::status::upward_add_num_2, T> && detail::proved<detail::status::upward_neg_2, T>)
static KAIRN_FORCEINLINE Interval<T, 2> operator-(std::type_identity_t<T> t, const Interval<T, 2>& x) noexcept {
    return detail::sub(t, x);
}
/// X * t (kernel upward_mul_num_2): for a t that is not finite, [0, 0] for X = [0, 0], the empty
/// set for an empty X, the whole line otherwise. Rounds.
template <class T>
    requires detail::proved<detail::status::upward_mul_num_2, T>
static KAIRN_FORCEINLINE Interval<T, 2> operator*(const Interval<T, 2>& x, std::type_identity_t<T> t) noexcept {
    return detail::mul(x, t);
}
/// t * X (kernel upward_mul_num_2, the operands exchanged): X * t. Rounds.
template <class T>
    requires detail::proved<detail::status::upward_mul_num_2, T>
static KAIRN_FORCEINLINE Interval<T, 2> operator*(std::type_identity_t<T> t, const Interval<T, 2>& x) noexcept {
    return detail::mul(t, x);
}
/// -X (kernel upward_neg_2): the two pairs exchanged. Exact.
template <class T>
    requires detail::proved<detail::status::upward_neg_2, T>
static KAIRN_FORCEINLINE Interval<T, 2> operator-(const Interval<T, 2>& x) noexcept {
    return detail::neg(x);
}
/// X = X + Y (kernel upward_add_2). Rounds.
template <class T>
    requires detail::proved<detail::status::upward_add_2, T>
static KAIRN_FORCEINLINE Interval<T, 2>& operator+=(Interval<T, 2>& x, const Interval<T, 2>& y) noexcept {
    return x = detail::add(x, y);
}
/// X = X - Y (kernel upward_sub_2). Rounds.
template <class T>
    requires detail::proved<detail::status::upward_sub_2, T>
static KAIRN_FORCEINLINE Interval<T, 2>& operator-=(Interval<T, 2>& x, const Interval<T, 2>& y) noexcept {
    return x = detail::sub(x, y);
}
/// X = X * Y (kernel upward_mul_2). Rounds.
template <class T>
    requires detail::proved<detail::status::upward_mul_2, T>
static KAIRN_FORCEINLINE Interval<T, 2>& operator*=(Interval<T, 2>& x, const Interval<T, 2>& y) noexcept {
    return x = detail::mul(x, y);
}
/// X = X + t (kernel upward_add_num_2). Rounds.
template <class T>
    requires detail::proved<detail::status::upward_add_num_2, T>
static KAIRN_FORCEINLINE Interval<T, 2>& operator+=(Interval<T, 2>& x, std::type_identity_t<T> t) noexcept {
    return x = detail::add(x, t);
}
/// X = X - t: X + (-t). Rounds.
template <class T>
    requires detail::proved<detail::status::upward_add_num_2, T>
static KAIRN_FORCEINLINE Interval<T, 2>& operator-=(Interval<T, 2>& x, std::type_identity_t<T> t) noexcept {
    return x = detail::sub(x, t);
}
/// X = X * t (kernel upward_mul_num_2). Rounds.
template <class T>
    requires detail::proved<detail::status::upward_mul_num_2, T>
static KAIRN_FORCEINLINE Interval<T, 2>& operator*=(Interval<T, 2>& x, std::type_identity_t<T> t) noexcept {
    return x = detail::mul(x, t);
}

/// X + Y, X + t and t + X with a marked operand: the same operation as without the marker.
template <class X, class Y>
    requires detail::marked_pair2<X, Y>
static KAIRN_FORCEINLINE auto operator+(const X& x, const Y& y) noexcept
    -> decltype(detail::add(::kairn::detail::unmark(x), ::kairn::detail::unmark(y))) {
    return detail::add(::kairn::detail::unmark(x), ::kairn::detail::unmark(y));
}
/// X - Y, X - t and t - X with a marked operand.
template <class X, class Y>
    requires detail::marked_pair2<X, Y>
static KAIRN_FORCEINLINE auto operator-(const X& x, const Y& y) noexcept
    -> decltype(detail::sub(::kairn::detail::unmark(x), ::kairn::detail::unmark(y))) {
    return detail::sub(::kairn::detail::unmark(x), ::kairn::detail::unmark(y));
}
/// X * Y, X * t and t * X with a marked operand.
template <class X, class Y>
    requires detail::marked_pair2<X, Y>
static KAIRN_FORCEINLINE auto operator*(const X& x, const Y& y) noexcept
    -> decltype(detail::mul(::kairn::detail::unmark(x), ::kairn::detail::unmark(y))) {
    return detail::mul(::kairn::detail::unmark(x), ::kairn::detail::unmark(y));
}
/// -X with a marked operand. Exact.
template <class X>
    requires(::kairn::detail::marked<X> && detail::upward2_interval<X>)
static KAIRN_FORCEINLINE auto operator-(const X& x) noexcept -> decltype(detail::neg(::kairn::detail::unmark(x))) {
    return detail::neg(::kairn::detail::unmark(x));
}
/// X = X + Y, or X + t, with a marked right operand.
template <class X, class Y>
    requires detail::marked_rhs2<X, Y>
static KAIRN_FORCEINLINE auto operator+=(X& x, const Y& y) noexcept -> decltype(x = detail::add(x, ::kairn::detail::unmark(y))) {
    return x = detail::add(x, ::kairn::detail::unmark(y));
}
/// X = X - Y, or X - t, with a marked right operand.
template <class X, class Y>
    requires detail::marked_rhs2<X, Y>
static KAIRN_FORCEINLINE auto operator-=(X& x, const Y& y) noexcept -> decltype(x = detail::sub(x, ::kairn::detail::unmark(y))) {
    return x = detail::sub(x, ::kairn::detail::unmark(y));
}
/// X = X * Y, or X * t, with a marked right operand.
template <class X, class Y>
    requires detail::marked_rhs2<X, Y>
static KAIRN_FORCEINLINE auto operator*=(X& x, const Y& y) noexcept -> decltype(x = detail::mul(x, ::kairn::detail::unmark(y))) {
    return x = detail::mul(x, ::kairn::detail::unmark(y));
}

/// X^2 (kernel upward_sqr_2): {x^2 : x in X}, tighter than X * X where X contains zero in its
/// interior (its lower bound 0). Rounds.
template <class T>
    requires detail::proved<detail::status::upward_sqr_2, T>
static KAIRN_FORCEINLINE Interval<T, 2> sqr(const Interval<T, 2>& x) noexcept {
    return detail::sqr(x);
}
/// The same with a marked operand.
template <class T>
static KAIRN_FORCEINLINE Interval<T, 2> sqr(const ::kairn::Unverified<Interval<T, 2>>& x) noexcept {
    return detail::sqr(x.value);
}
/// The width hi - lo rounded up to a number (kernel upward_width_2): NaN for the empty set, +inf for
/// a nonempty unbounded interval; for a bounded one at least the width, and within the sum's
/// A W + B of it (then rounded up) where the width W is within half the overflow threshold. Rounds.
template <class T>
    requires detail::proved<detail::status::upward_width_2, T>
static KAIRN_FORCEINLINE T width(const Interval<T, 2>& x) noexcept {
    return detail::width(x);
}
/// The same with a marked operand.
template <class T>
static KAIRN_FORCEINLINE T width(const ::kairn::Unverified<Interval<T, 2>>& x) noexcept {
    return detail::width(x.value);
}
/// The radius (hi - lo) / 2 rounded up to a number (kernel upward_radius_2): half the width's
/// bound, rounded up, with the width's cases. Rounds.
template <class T>
    requires detail::proved<detail::status::upward_radius_2, T>
static KAIRN_FORCEINLINE T radius(const Interval<T, 2>& x) noexcept {
    return detail::radius(x);
}
/// The same with a marked operand.
template <class T>
static KAIRN_FORCEINLINE T radius(const ::kairn::Unverified<Interval<T, 2>>& x) noexcept {
    return detail::radius(x.value);
}
/// The round-up interval of two limbs of the default kairn::Interval<T, 2> X, T float or double
/// (kernel upward_from_interval_2), under the mode upward (inside a Scope): the same set but where
/// a bound's rest is not a number, each bound the least upper pair at or above it (its head the
/// bound rounded outward, its second limb the rest rounded outward: within 4 u^2 of the bound under
/// half the overflow threshold); a bound beyond MAX becomes infinite, and a head +-MAX loses its
/// second limb; the empty set (+inf, -inf) the empty set. X must be canonical (checked when
/// KAIRN_CHECKS is 1). No other type converts. Rounds.
template <class U>
    requires(detail::default2<U> &&
             detail::proved<detail::status::upward_from_interval_2, typename detail::default2_of<U>::type>)
static KAIRN_FORCEINLINE Interval<typename detail::default2_of<U>::type, 2> from_interval(const U& x) noexcept {
    return detail::from_interval2(x);
}
/// The same with a marked operand.
template <class T>
static KAIRN_FORCEINLINE Interval<T, 2> from_interval(const ::kairn::Unverified<::kairn::Interval<T, 2>>& x) noexcept {
    return detail::from_interval2(x.value);
}
/// The default kairn::Interval<T, 2> of the same set (kernel upward_to_interval_2), UNDER
/// ROUNDING TO NEAREST: outside every upward scope (or inside a kairn::upward::NearestScope); the
/// same bounds exactly, the empty set (+inf, -inf) for the empty set. Its limbs pass through a
/// barrier, so that a computation of the default types on the result happens after the most recent
/// boundary of a scope. Rounds to nearest.
template <class T>
    requires detail::proved<detail::status::upward_to_interval_2, T>
static KAIRN_FORCEINLINE ::kairn::Interval<T, 2> to_interval(const Interval<T, 2>& x) noexcept {
    return detail::to_interval2(x);
}
/// The same with a marked operand.
template <class T>
static KAIRN_FORCEINLINE ::kairn::Interval<T, 2> to_interval(const ::kairn::Unverified<Interval<T, 2>>& x) noexcept {
    return detail::to_interval2(x.value);
}

/// X / Y, the image {x / y : x in X, y in Y, y != 0} (IEEE 1788, div; stage S3, the owner's decision
/// of 2026-12-17, "Straightforward, then measure"): the round-up interval (kernel
/// upward_from_interval_2, rounding upward) of the default interval's quotient (interval_div_2, of
/// the default type) of the default intervals of X and Y (kernel upward_to_interval_2), the last two
/// computed to nearest inside a scope of its own that writes the control register on entry and on
/// exit (the register only), so that its cost is that of two writes of the mode beside the
/// quotient's (docs/developer/results/bench-enclosure-divsqrt.md). The default quotient's cases
/// (the empty set exactly when the image is, half-lines and the whole line when Y contains 0) and
/// its bounds, moved outward by the conversion at most 4 u^2 of each where it is within 2^(e_max -
/// 1) in magnitude. Containment by composition, one theorem (proofs/theories/IeeeComposed.v,
/// upward_div_2_contains). Rounds; inside an upward scope.
template <class T>
    requires detail::through_default2<T, typename ::kairn::detail::interval_kernels<T, 2>::div>
static KAIRN_FORCEINLINE Interval<T, 2> operator/(const Interval<T, 2>& x, const Interval<T, 2>& y) noexcept {
    return detail::div(x, y);
}
/// X / t: X / Interval(t) of the default type (a NaN or an infinite t the whole line, t = 0 the
/// empty set). Rounds.
template <class T>
    requires detail::through_default2<T, typename ::kairn::detail::interval_kernels<T, 2>::div>
static KAIRN_FORCEINLINE Interval<T, 2> operator/(const Interval<T, 2>& x, std::type_identity_t<T> t) noexcept {
    return detail::div<T>(x, t);
}
/// t / Y: Interval(t) / Y of the default type. Rounds.
template <class T>
    requires detail::through_default2<T, typename ::kairn::detail::interval_kernels<T, 2>::div>
static KAIRN_FORCEINLINE Interval<T, 2> operator/(std::type_identity_t<T> t, const Interval<T, 2>& y) noexcept {
    return detail::div<T>(t, y);
}
/// X = X / Y. Rounds.
template <class T>
    requires detail::through_default2<T, typename ::kairn::detail::interval_kernels<T, 2>::div>
static KAIRN_FORCEINLINE Interval<T, 2>& operator/=(Interval<T, 2>& x, const Interval<T, 2>& y) noexcept {
    return x = detail::div(x, y);
}
/// X = X / t. Rounds.
template <class T>
    requires detail::through_default2<T, typename ::kairn::detail::interval_kernels<T, 2>::div>
static KAIRN_FORCEINLINE Interval<T, 2>& operator/=(Interval<T, 2>& x, std::type_identity_t<T> t) noexcept {
    return x = detail::div<T>(x, t);
}
/// X / Y, X / t and t / Y with a marked operand.
template <class X, class Y>
    requires detail::marked_pair2<X, Y>
static KAIRN_FORCEINLINE auto operator/(const X& x, const Y& y) noexcept
    -> decltype(detail::div(::kairn::detail::unmark(x), ::kairn::detail::unmark(y))) {
    return detail::div(::kairn::detail::unmark(x), ::kairn::detail::unmark(y));
}
/// recip(Y), the image {1 / y : y in Y, y != 0} (IEEE 1788, recip): 1 / Y. Rounds.
template <class T>
    requires detail::through_default2<T, typename ::kairn::detail::interval_kernels<T, 2>::div>
static KAIRN_FORCEINLINE Interval<T, 2> recip(const Interval<T, 2>& y) noexcept {
    return detail::recip(y);
}
/// The same with a marked operand.
template <class T>
static KAIRN_FORCEINLINE Interval<T, 2> recip(const ::kairn::Unverified<Interval<T, 2>>& y) noexcept {
    return detail::recip(y.value);
}
/// sqrt(X), the image {sqrt(x) : x in X, x >= 0} (IEEE 1788, sqrt: the root of an interval below 0
/// is empty): the default interval's root (interval_sqrt_2, of the default type) between the
/// conversions (kernels upward_to_interval_2 and upward_from_interval_2), as X / Y. Containment by
/// composition, one theorem (proofs/theories/IeeeComposed.v,
/// upward_sqrt_2_contains). Rounds; inside an upward scope.
template <class T>
    requires detail::through_default2<T, typename ::kairn::detail::interval_kernels<T, 2>::sqrt>
static KAIRN_FORCEINLINE Interval<T, 2> sqrt(const Interval<T, 2>& x) noexcept {
    return detail::sqrt(x);
}
/// The same with a marked operand.
template <class T>
static KAIRN_FORCEINLINE Interval<T, 2> sqrt(const ::kairn::Unverified<Interval<T, 2>>& x) noexcept {
    return detail::sqrt(x.value);
}

// --- The exact operations of stage S1 --------------------------------------------------------------
//
// abs, min and max (declared (min) and (max), so that a function-like macro min or max does not
// expand), the member is_common() and the relations less and strictLess of IEEE 1788, each one
// kernel that compares the bounds lexicographically (head first, then the second limb; the lower
// bounds through their negations) and selects whole bounds: exact, the same result in every
// rounding mode, and of external linkage, as for one limb (the design page, "The exact operations
// of stage S1").

/// |X| (kernel upward_abs_2): [mig X, mag X], the hull of {|x| : x in X}; the greater of the two
/// bounds, and the lesser raised to 0, each selected whole. Exact.
template <class T>
    requires detail::proved<detail::status::upward_abs_2, T>
KAIRN_FORCEINLINE Interval<T, 2> abs(const Interval<T, 2>& x) noexcept {
    return detail::abs(x);
}
/// abs(X) with a marked operand.
template <class X>
    requires(::kairn::detail::marked<X> && detail::upward2_interval<X>)
KAIRN_FORCEINLINE auto abs(const X& x) noexcept -> decltype(detail::abs(::kairn::detail::unmark(x))) {
    return detail::abs(::kairn::detail::unmark(x));
}
/// min(X, Y) (kernel upward_min_2): [min(a, c), min(b, d)] for X = [a, b] and Y = [c, d], the hull
/// of {min(x, y) : x in X, y in Y}; the empty set when an operand is empty. Exact.
template <class T>
    requires detail::proved<detail::status::upward_min_2, T>
KAIRN_FORCEINLINE auto(min)(const Interval<T, 2>& x, const Interval<T, 2>& y) noexcept -> Interval<T, 2> {
    return detail::minimum(x, y);
}
/// max(X, Y) (kernel upward_max_2): [max(a, c), max(b, d)], the hull of {max(x, y)}. Exact.
template <class T>
    requires detail::proved<detail::status::upward_max_2, T>
KAIRN_FORCEINLINE auto(max)(const Interval<T, 2>& x, const Interval<T, 2>& y) noexcept -> Interval<T, 2> {
    return detail::maximum(x, y);
}
/// min(X, Y) with a marked operand.
template <class X, class Y>
    requires detail::marked_pair2<X, Y>
KAIRN_FORCEINLINE auto(min)(const X& x, const Y& y) noexcept
    -> decltype(detail::minimum(::kairn::detail::unmark(x), ::kairn::detail::unmark(y))) {
    return detail::minimum(::kairn::detail::unmark(x), ::kairn::detail::unmark(y));
}
/// max(X, Y) with a marked operand.
template <class X, class Y>
    requires detail::marked_pair2<X, Y>
KAIRN_FORCEINLINE auto(max)(const X& x, const Y& y) noexcept
    -> decltype(detail::maximum(::kairn::detail::unmark(x), ::kairn::detail::unmark(y))) {
    return detail::maximum(::kairn::detail::unmark(x), ::kairn::detail::unmark(y));
}

namespace ieee1788 {
/// The relation less of IEEE 1788: every member of X is at most some member of Y, and every member
/// of Y at least some member of X (kernel upward_rel_less_2): for nonempty operands a <= c and
/// b <= d, each read on the stored pairs lexicographically. Exact; true for two empty sets, false
/// when one operand is empty.
template <class T>
    requires detail::proved<detail::status::upward_rel_less_2, T>
KAIRN_FORCEINLINE bool less(const Interval<T, 2>& x, const Interval<T, 2>& y) noexcept {
    return detail::rel_less(x, y);
}
/// The relation strictLess of IEEE 1788: every member of X is below some member of Y, and every
/// member of Y above some member of X (kernel upward_rel_strict_less_2): for nonempty operands
/// a < c or both are -inf, and b < d or both are +inf. Exact; true for two empty sets, false when
/// one operand is empty.
template <class T>
    requires detail::proved<detail::status::upward_rel_strict_less_2, T>
KAIRN_FORCEINLINE bool strictLess(const Interval<T, 2>& x, const Interval<T, 2>& y) noexcept {
    return detail::rel_strict_less(x, y);
}
/// ieee1788::less(X, Y) with a marked operand.
template <class X, class Y>
    requires detail::marked_pair2<X, Y>
KAIRN_FORCEINLINE auto less(const X& x, const Y& y) noexcept
    -> decltype(detail::rel_less(::kairn::detail::unmark(x), ::kairn::detail::unmark(y))) {
    return detail::rel_less(::kairn::detail::unmark(x), ::kairn::detail::unmark(y));
}
/// ieee1788::strictLess(X, Y) with a marked operand.
template <class X, class Y>
    requires detail::marked_pair2<X, Y>
KAIRN_FORCEINLINE auto strictLess(const X& x, const Y& y) noexcept
    -> decltype(detail::rel_strict_less(::kairn::detail::unmark(x), ::kairn::detail::unmark(y))) {
    return detail::rel_strict_less(::kairn::detail::unmark(x), ::kairn::detail::unmark(y));
}
}  // namespace ieee1788

// --- What two limbs do not have -------------------------------------------------------------------
//
// The operations of the one-limb type, and of the default type, that no two-limb kernel computes:
// each fails to compile on an interval of two limbs with a message that says so.

#define KAIRN_DETAIL_UPWARD2_MISSING(NAME, WHAT)                                                              \
    template <class... X>                                                                                     \
        requires detail::any_upward2<X...>                                                                    \
    void NAME(const X&...) noexcept {                                                                         \
        static_assert(detail::no_kernel<X...>, "kairn::upward::Interval<T, 2> has no " WHAT ": no two-limb "  \
                                               "kernel computes it (docs/concepts/upward.md)");               \
    }
KAIRN_DETAIL_UPWARD2_MISSING(less, "comparison less()")
KAIRN_DETAIL_UPWARD2_MISSING(less_equal, "comparison less_equal()")
KAIRN_DETAIL_UPWARD2_MISSING(greater, "comparison greater()")
KAIRN_DETAIL_UPWARD2_MISSING(greater_equal, "comparison greater_equal()")
KAIRN_DETAIL_UPWARD2_MISSING(equal, "comparison equal()")
KAIRN_DETAIL_UPWARD2_MISSING(not_equal, "comparison not_equal()")
KAIRN_DETAIL_UPWARD2_MISSING(member, "membership member()")
// Stage S1: the integer roundings, which need the exact sign of a sum of the limbs of a bound.
KAIRN_DETAIL_UPWARD2_MISSING(floor, "integer rounding floor()")
KAIRN_DETAIL_UPWARD2_MISSING(ceil, "integer rounding ceil()")
KAIRN_DETAIL_UPWARD2_MISSING(trunc, "integer rounding trunc()")
KAIRN_DETAIL_UPWARD2_MISSING(round, "integer rounding round()")
KAIRN_DETAIL_UPWARD2_MISSING(roundeven, "integer rounding roundeven()")
namespace ieee1788 {
KAIRN_DETAIL_UPWARD2_MISSING(equal, "relation ieee1788::equal()")
KAIRN_DETAIL_UPWARD2_MISSING(subset, "relation ieee1788::subset()")
KAIRN_DETAIL_UPWARD2_MISSING(interior, "relation ieee1788::interior()")
KAIRN_DETAIL_UPWARD2_MISSING(disjoint, "relation ieee1788::disjoint()")
// Stage S1: precedes compares an upper bound with a lower one, the exact sign of a sum of limbs.
KAIRN_DETAIL_UPWARD2_MISSING(precedes, "relation ieee1788::precedes()")
KAIRN_DETAIL_UPWARD2_MISSING(strictPrecedes, "relation ieee1788::strictPrecedes()")
}  // namespace ieee1788
#undef KAIRN_DETAIL_UPWARD2_MISSING

// --- Values that cross a scope's boundary, the functions on arrays ---------------------------------

namespace detail {
// Whether the view written z and the view read x are the same view (in place) or apart.
template <class T>
KAIRN_FORCEINLINE bool apart_or_same(const View<T, 2>& z, const View<const T, 2>& x, std::size_t n) noexcept {
    if (z.uh == x.uh && z.ul == x.ul && z.nh == x.nh && z.nl == x.nl) return true;
    const std::size_t b = n * sizeof(T);
    const T* const zs[4] = {z.uh, z.ul, z.nh, z.nl};
    const T* const xs[4] = {x.uh, x.ul, x.nh, x.nl};
    for (const T* p : zs)
        for (const T* q : xs)
            if (overlap(p, q, b)) return false;
    return true;
}
// Whether the four arrays written are apart from each other.
template <class T>
KAIRN_FORCEINLINE bool written_apart(const View<T, 2>& z, std::size_t n) noexcept {
    const std::size_t b = n * sizeof(T);
    const T* const zs[4] = {z.uh, z.ul, z.nh, z.nl};
    for (int i = 0; i < 4; ++i)
        for (int j = i + 1; j < 4; ++j)
            if (overlap(zs[i], zs[j], b)) return false;
    return true;
}
template <class T>
KAIRN_FORCEINLINE bool elements_canonical(const View<const T, 2>& x, std::size_t n) noexcept {
    bool ok = true;
    for (std::size_t i = 0; i < n; ++i) ok = ok && canonical2(x.uh[i], x.nh[i], x.ul[i], x.nl[i]);
    return ok;
}
// The checks of a function on arrays, in a checked build, inside its scope, as for one limb.
template <class T>
KAIRN_FORCEINLINE std::size_t checked_length(const View<T, 2>& z, const View<const T, 2>& x,
                                             const View<const T, 2>& y) noexcept {
    std::size_t n = z.size;
#if KAIRN_CHECKS
    if (x.size != n || y.size != n) {
        n = x.size < n ? x.size : n;
        if (y.size < n) n = y.size;
        report_lengths();
    }
    if (!written_apart(z, n) || !apart_or_same(z, x, n) || !apart_or_same(z, y, n)) report_overlap();
    if (!elements_canonical(x, n) || !elements_canonical(y, n)) report_element2();
#else
    (void)x;
    (void)y;
#endif
    return n;
}

/// @cond
namespace {
// The functions on arrays without their markers and constraints: each holds the register-only
// scope for its call, as for one limb, and runs the kernel's array form.
#define KAIRN_DETAIL_UPWARD2_ARRAYS(NAME, KERNEL)                                                         \
    template <class T>                                                                                  \
    inline void NAME(View<T, 2> z, View<const T, 2> x, View<const T, 2> y) noexcept {                   \
        RegisterScope scope;                                                                            \
        const std::size_t n = checked_length(z, x, y);                                                  \
        kernels::KERNEL(x.uh, x.nh, x.ul, x.nl, y.uh, y.nh, y.ul, y.nl, z.uh, z.nh, z.ul, z.nl, n);     \
    }
KAIRN_DETAIL_UPWARD2_ARRAYS(arrays_add, upward_add_2_arrays)
KAIRN_DETAIL_UPWARD2_ARRAYS(arrays_sub, upward_sub_2_arrays)
KAIRN_DETAIL_UPWARD2_ARRAYS(arrays_mul, upward_mul_sel2_2_arrays)
#undef KAIRN_DETAIL_UPWARD2_ARRAYS
}  // namespace
/// @endcond
}  // namespace detail

namespace {

/// X after a barrier on its registers (the pin of the most recent scope), for a value that crosses a
/// scope's boundary into code that has no barrier; the same bits. Internal linkage.
template <class T>
KAIRN_FORCEINLINE Interval<T, 2> pass(const Interval<T, 2>& x) noexcept {
    detail::pair<T> h = detail::access2::heads(x), l = detail::access2::tails(x);
    detail::pin_pair<T>(h);
    detail::pin_pair<T>(l);
    return detail::access2::make<T>(h, l);
}

/// z = x + y, element by element (kernel upward_add_2, its form on arrays): the functions on arrays
/// of two limbs, z = x + y, x - y, x * y, element by element, on views of four plain arrays, as for
/// one limb (kairn::upward::add of kairn/upward.hpp): each holds its own scope for the call (upward,
/// the register only), so a program may call it from code that rounds to nearest; the views have
/// the same length; for each view read, z has the same four arrays (in place) or arrays that
/// overlap none of them, and the four arrays of z do not overlap each other; every element read is
/// canonical (each checked when KAIRN_CHECKS is 1). Each element of a sum or a difference is the set
/// that the operator of Interval<T, 2> gives on it (the bits of the NaNs of an empty set may
/// differ); the product on arrays has a kernel of its own, upward_mul_sel2_2 (the candidates chosen
/// by selects in place of the operator's branches), with the same statement as the operator's
/// upward_mul_2, whose result may differ from the operator's in the last bits. Internal linkage;
/// called by their qualified names (kairn::upward::add(z, x,
/// y)). With a marked first input when the kernel is not proved: kairn::upward::add(z,
/// kairn::unverified(x), y). No negation and no operation with a number on arrays: no two-limb
/// kernel has a form on arrays for them.
template <class T>
    requires detail::proved<detail::status::upward_add_2, T>
inline void add(View<T, 2> z, std::type_identity_t<View<const T, 2>> x, std::type_identity_t<View<const T, 2>> y) noexcept {
    static_assert(!std::is_const_v<T>, "kairn::upward: the view written is a View<T, 2>, not View<const T, 2>");
    detail::arrays_add(z, x, y);
}
/// The same with a marked first input.
template <class T>
inline void add(View<T, 2> z, const ::kairn::Unverified<View<const T, 2>>& x, std::type_identity_t<View<const T, 2>> y) noexcept {
    static_assert(!std::is_const_v<T>, "kairn::upward: the view written is a View<T, 2>, not View<const T, 2>");
    detail::arrays_add(z, x.value, y);
}
/// z = x - y, element by element (kernel upward_sub_2, its form on arrays), as kairn::upward::add.
template <class T>
    requires detail::proved<detail::status::upward_sub_2, T>
inline void sub(View<T, 2> z, std::type_identity_t<View<const T, 2>> x, std::type_identity_t<View<const T, 2>> y) noexcept {
    static_assert(!std::is_const_v<T>, "kairn::upward: the view written is a View<T, 2>, not View<const T, 2>");
    detail::arrays_sub(z, x, y);
}
/// The same with a marked first input.
template <class T>
inline void sub(View<T, 2> z, const ::kairn::Unverified<View<const T, 2>>& x, std::type_identity_t<View<const T, 2>> y) noexcept {
    static_assert(!std::is_const_v<T>, "kairn::upward: the view written is a View<T, 2>, not View<const T, 2>");
    detail::arrays_sub(z, x.value, y);
}
/// z = x * y, element by element (kernel upward_mul_sel2_2, its form on arrays), as
/// kairn::upward::add.
template <class T>
    requires detail::proved<detail::status::upward_mul_sel2_2, T>
inline void mul(View<T, 2> z, std::type_identity_t<View<const T, 2>> x, std::type_identity_t<View<const T, 2>> y) noexcept {
    static_assert(!std::is_const_v<T>, "kairn::upward: the view written is a View<T, 2>, not View<const T, 2>");
    detail::arrays_mul(z, x, y);
}
/// The same with a marked first input.
template <class T>
inline void mul(View<T, 2> z, const ::kairn::Unverified<View<const T, 2>>& x, std::type_identity_t<View<const T, 2>> y) noexcept {
    static_assert(!std::is_const_v<T>, "kairn::upward: the view written is a View<T, 2>, not View<const T, 2>");
    detail::arrays_mul(z, x.value, y);
}
/// Not here: no two-limb kernel has a form on arrays of the negation.
template <class T, class X>
inline void neg(View<T, 2>, const X&) noexcept {
    static_assert(detail::no_kernel<X>, "kairn::upward: no function on arrays negates intervals of two limbs: no "
                                        "two-limb kernel has a form on arrays of it (docs/concepts/upward.md)");
}
/// Not here: no two-limb kernel has a form on arrays of the operations with a number.
template <class T, class X>
inline void add(View<T, 2>, const X&, std::type_identity_t<T>) noexcept {
    static_assert(detail::no_kernel<X>, "kairn::upward: no function on arrays adds a number to intervals of two "
                                        "limbs: no two-limb kernel has a form on arrays of it (docs/concepts/upward.md)");
}
/// Not here: no two-limb kernel has a form on arrays of the operations with a number.
template <class T, class X>
inline void mul(View<T, 2>, const X&, std::type_identity_t<T>) noexcept {
    static_assert(detail::no_kernel<X>, "kairn::upward: no function on arrays multiplies intervals of two limbs by a "
                                        "number: no two-limb kernel has a form on arrays of it (docs/concepts/upward.md)");
}

}  // namespace

// --- The self-check -------------------------------------------------------------------------------
//
// The probes of two limbs, which self_test() of kairn/upward.hpp runs after its own in a file that
// includes this header (its partial specialization of detail::selftest_limbs, in the same unnamed
// namespace): (1) each kernel, for double then float, against the generator's interpreter on fixed
// operands read through volatile objects, then written as literals (include/kairn/gen/upward2.hpp,
// its section of the self-check), those that round upward or are exact inside an upward scope and
// the conversion to the default type, which rounds to nearest, under the NearestScope of
// self_test(); (2) a sum and a product before a scope and inside it, and a product used only after
// its scope, in this function and in a function of its own, against the same operation in a
// function of its own on operands read through volatile objects; (3) each function on arrays, on a
// short array (the registers of the array form and the elements after them), against the same
// operation on each element. (2) and (3) for double, then for float, as the one-limb probes.

namespace detail {
/// @cond
namespace {

// The limbs of X, for the comparisons of the self-check.
template <class T>
KAIRN_FORCEINLINE void limbs2(const Interval<T, 2>& x, T* p) noexcept {
    x.to_limbs(p);
}
template <class T>
KAIRN_FORCEINLINE bool same_limbs2(const T* a, const T* b) noexcept {
    for (int i = 0; i < 4; ++i)
        if (!same_value(a[i], b[i])) return false;
    return true;
}
// The probes' operations on two points a and b by the kernel itself, in the caller's mode: 0 the
// sum [a, a] + [b, b] (upward_add_2), 1 the product (upward_mul_2); the limbs in memory order. Before
// a scope the kernels are called directly, as the type's operators may not be outside one (a checked
// build reports them); inside, the type's operators, as for one limb.
template <class T>
KAIRN_FORCEINLINE void kernel_op2(int op, T a, T b, T* r) noexcept {
    const pair<T> x = kernels::pair_make(a, -a), y = kernels::pair_make(b, -b), zero = kernels::pair_make(T(0), T(0));
    pair<T> h{}, l{};
    if (op == 0)
        kernels::upward_add_2(x, zero, y, zero, h, l);
    else
        kernels::upward_mul_2(x, zero, y, zero, h, l);
    kernels::pair_store(r, h);
    kernels::pair_store(r + 2, l);
}
// The same on operands read through volatile objects, in a function of its own: the references of
// the shapes below, upward in a scope of its own, and to nearest in the caller's mode. The probes,
// [1, 1] + [tiny, tiny] and [p, p] [p, p], are exact in two limbs, and their limbs differ by mode
// (upper pairs upward, the heads rounded to nearest otherwise), which the check requires.
template <class T>
KAIRN_DETAIL_NOINLINE inline void reference2(int op, bool upward, T* r) noexcept {
    volatile T va = op == 0 ? T(1) : probe<T>::p, vb = op == 0 ? probe<T>::tiny : probe<T>::p;
    const T a = va, b = vb;
    if (!upward) return kernel_op2(op, a, b, r);
    Scope up;
    const Interval<T, 2> x(::kairn::unverified(a)), y(::kairn::unverified(b));
    limbs2(op == 0 ? ::kairn::unverified(x) + y : ::kairn::unverified(x) * y, r);
}
template <class T>
KAIRN_DETAIL_NOINLINE inline void merge_function2(T a, T b, T* before, T* inside) noexcept {
    kernel_op2(1, a, b, before);
    Scope up;
    kernel_op2(1, a, b, inside);
}
template <class T>
KAIRN_DETAIL_NOINLINE inline void sink_function2(T a, T b, T* r) noexcept {
    Interval<T, 2> z;
    {
        Scope up;
        z = ::kairn::unverified(Interval<T, 2>(::kairn::unverified(a))) * Interval<T, 2>(::kairn::unverified(b));
    }
    limbs2(z, r);
}

template <class Tag>
struct selftest_limbs<2, Tag> {
    static bool run(::kairn::Status& s) noexcept {
        return kernels_ok(s) && moves_ok<double>(s) && moves_ok<float>(s) && arrays_ok<double>(s) &&
               arrays_ok<float>(s);
    }

    // (1) The kernels against the interpreter, for double then float (the generated entry points).
    static bool kernels_ok(::kairn::Status& s) noexcept {
        const char* label = nullptr;
        {
            Scope up;
            label = kernels::selftest::run_volatile_2();
        }
        if (label)
            return fail(s, "a kernel of the round-up interval of two limbs differs from the generator's interpreter, "
                           "on operands read from volatile objects", label);
        {
            Scope up;
            label = kernels::selftest::run_literal_2();
        }
        if (label)
            return fail(s, "a kernel of the round-up interval of two limbs differs from the generator's interpreter on "
                           "literal operands: the build computes them while it compiles, to nearest", label);
        label = kernels::selftest::run_nearest_volatile_2();
        if (label)
            return fail(s, "a kernel of the round-up interval of two limbs that rounds to nearest differs from the "
                           "generator's interpreter, on operands read from volatile objects", label);
        label = kernels::selftest::run_nearest_literal_2();
        if (label)
            return fail(s, "a kernel of the round-up interval of two limbs that rounds to nearest differs from the "
                           "generator's interpreter on literal operands", label);
        return true;
    }

    // (2) The moves: the caller holds a NearestScope, so the mode is nearest outside the scopes here.
    template <class T>
    static bool moves_ok(::kairn::Status& s) noexcept {
        volatile T vp = probe<T>::p, vone = 1, vtiny = probe<T>::tiny;
        const T p = vp, one = vone, tiny = vtiny;
        T sum_up[4] = {}, product_up[4] = {}, sum_near[4] = {}, product_near[4] = {};
        reference2<T>(0, true, sum_up);
        reference2<T>(1, true, product_up);
        reference2<T>(0, false, sum_near);
        reference2<T>(1, false, product_near);
        if (same_limbs2(sum_up, sum_near) || same_limbs2(product_up, product_near))
            return fail(s, "the probes of two limbs give the same limbs upward and to nearest: this build does not "
                           "honor the rounding mode",
                        name_of<T>("upward_add_2 and upward_mul_2 (double)", "upward_add_2 and upward_mul_2 (float)"));
        const char* above = "an operation was merged with one before its scope, or moved above the scope's change of mode";
        const char* below = "an operation was moved below the end of its scope (computed after the restoring write)";
        // Before a scope and inside it, in this function: a sum and a product.
        {
            T sum_before[4] = {}, sum_inside[4] = {}, product_before[4] = {}, product_inside[4] = {};
            kernel_op2(0, one, tiny, sum_before);
            kernel_op2(1, p, p, product_before);
            {
                Scope up;
                const Interval<T, 2> x(::kairn::unverified(one)), y(::kairn::unverified(tiny)), q(::kairn::unverified(p));
                limbs2(::kairn::unverified(x) + y, sum_inside);
                limbs2(::kairn::unverified(q) * q, product_inside);
            }
            if (!same_limbs2(sum_before, sum_near) || !same_limbs2(sum_inside, sum_up))
                return fail(s, above,
                            name_of<T>("upward_add_2 (double): operands in registers, before a scope and inside it",
                                       "upward_add_2 (float): operands in registers, before a scope and inside it"));
            if (!same_limbs2(product_before, product_near) || !same_limbs2(product_inside, product_up))
                return fail(s, above,
                            name_of<T>("upward_mul_2 (double): operands in registers, before a scope and inside it",
                                       "upward_mul_2 (float): operands in registers, before a scope and inside it"));
        }
        // The same in a function of its own.
        {
            T before[4] = {}, inside[4] = {};
            merge_function2(p, p, before, inside);
            if (!same_limbs2(before, product_near) || !same_limbs2(inside, product_up))
                return fail(s, above,
                            name_of<T>("upward_mul_2 (double): before a scope and inside it, in a function of its own",
                                       "upward_mul_2 (float): before a scope and inside it, in a function of its own"));
        }
        // Used only after the scope: in this function, and in a function of its own.
        {
            Interval<T, 2> z;
            {
                Scope up;
                z = ::kairn::unverified(Interval<T, 2>(::kairn::unverified(p))) * Interval<T, 2>(::kairn::unverified(p));
            }
            T r[4] = {};
            limbs2(z, r);
            if (!same_limbs2(r, product_up))
                return fail(s, below,
                            name_of<T>("upward_mul_2 (double): a product used only after its scope",
                                       "upward_mul_2 (float): a product used only after its scope"));
            sink_function2(p, p, r);
            if (!same_limbs2(r, product_up))
                return fail(s, below,
                            name_of<T>("upward_mul_2 (double): used only after its scope, in a function of its own",
                                       "upward_mul_2 (float): used only after its scope, in a function of its own"));
        }
        return true;
    }

    // (3) Each function on arrays, called where the mode is nearest so that its own scope sets it,
    // against the same operation in a Scope: the sum and the difference against the operators, the
    // product against its own kernel upward_mul_sel2_2 on each element (it may differ from the
    // operator's upward_mul_2 in the last bits). Elements with second limbs (sums of a bound and a
    // tiny number) and without, special ones among them.
    template <class T>
    static bool arrays_ok(::kairn::Status& s) noexcept {
        constexpr T inf = std::numeric_limits<T>::infinity();
        constexpr std::size_t n = 9;
        volatile T vtiny = probe<T>::tiny, vp = probe<T>::p;
        const T tiny = vtiny, p = vp;
        static constexpr T lo[n] = {1, -2, 0, 1, -inf, 1, -inf, -1, T(0.25)};
        static constexpr T hi[n] = {3, 3, 0, inf, inf, 0, -1, -1, T(0.5)};
        T x[4][n], y[4][n];
        {
            Scope up;
            for (std::size_t i = 0; i < n; ++i) {
                T a[4], b[4];
                limbs2(::kairn::unverified(Interval<T, 2>(::kairn::unverified(lo[i]), hi[i])) + (i % 2 ? tiny : T(0)), a);
                limbs2(::kairn::unverified(Interval<T, 2>(::kairn::unverified(lo[n - 1 - i]), hi[n - 1 - i])) * p, b);
                for (int k = 0; k < 4; ++k) {
                    x[k][i] = a[k];
                    y[k][i] = b[k];
                }
            }
        }
        // x[k], y[k]: k = 0 uh, 1 nh, 2 ul, 3 nl (memory order); a view is (uh, ul, nh, nl).
        const View<const T, 2> vx(x[0], x[2], x[1], x[3], n), vy(y[0], y[2], y[1], y[3], n);
        T z[3][4][n];
        ::kairn::upward::add(View<T, 2>(z[0][0], z[0][2], z[0][1], z[0][3], n), ::kairn::unverified(vx), vy);
        ::kairn::upward::sub(View<T, 2>(z[1][0], z[1][2], z[1][1], z[1][3], n), ::kairn::unverified(vx), vy);
        ::kairn::upward::mul(View<T, 2>(z[2][0], z[2][2], z[2][1], z[2][3], n), ::kairn::unverified(vx), vy);
        T want[3][n][4];
        {
            Scope up;
            for (std::size_t i = 0; i < n; ++i) {
                const T a[4] = {x[0][i], x[1][i], x[2][i], x[3][i]}, b[4] = {y[0][i], y[1][i], y[2][i], y[3][i]};
                const Interval<T, 2> xi = Interval<T, 2>::from_limbs(a), yi = Interval<T, 2>::from_limbs(b);
                limbs2(::kairn::unverified(xi) + yi, want[0][i]);
                limbs2(::kairn::unverified(xi) - yi, want[1][i]);
                pair<T> h{}, l{};
                kernels::upward_mul_sel2_2(kernels::pair_make(a[0], a[1]), kernels::pair_make(a[2], a[3]),
                                           kernels::pair_make(b[0], b[1]), kernels::pair_make(b[2], b[3]), h, l);
                kernels::pair_store(want[2][i], h);
                kernels::pair_store(want[2][i] + 2, l);
            }
        }
        const char* const names[3] = {
            name_of<T>("kairn::upward::add (two limbs, double)", "kairn::upward::add (two limbs, float)"),
            name_of<T>("kairn::upward::sub (two limbs, double)", "kairn::upward::sub (two limbs, float)"),
            name_of<T>("kairn::upward::mul (two limbs, double)", "kairn::upward::mul (two limbs, float)")};
        for (int f = 0; f < 3; ++f)
            for (std::size_t i = 0; i < n; ++i) {
                const T got[4] = {z[f][0][i], z[f][1][i], z[f][2][i], z[f][3][i]};
                if (!same_limbs2(got, want[f][i]))
                    return fail(s, "a function on arrays of two limbs differs from the same operation on each element",
                                names[f]);
            }
        return true;
    }
};

}  // namespace
/// @endcond
}  // namespace detail

}  // namespace kairn::upward
KAIRN_GEN_POP_WARNINGS
