/// @file
/// The round-up interval of K limbs for any K: kairn::upward::Interval<T, K>, T float or double and
/// K = 3 or K >= 5, an interval of bounds of K limbs of T computed under the rounding mode upward
/// (docs/developer/design/upward-k.md, "Any number of limbs"; docs/concepts/upward.md). Opt-in: this
/// header includes kairn/upward4.hpp (and through it kairn/upward2.hpp and kairn/upward.hpp, whose
/// scopes, pass(), checks and self-check serve every K); K = 2 and K = 4 stay the types of those
/// headers, with their own kernels. Requires the rounding mode upward set by kairn::upward::Scope and
/// the options of docs/concepts/upward.md (GCC and Clang -frounding-math), which the CMake target
/// kairn::upward adds, for every operation that rounds.
///
/// Proved: the kernels of K limbs (include/kairn/gen/upward_generic.hpp, printed from the
/// description gen/kairn_gen/upward_generic.desc, the description the Rocq model of the generic
/// proofs is printed from) are machine-checked in the IEEE model for every K: the sum, the
/// difference, the negation and the sum with a number for every K >= 2 at every precision, the
/// product of two intervals, the square and the product by a number for K >= 3 under
/// 4 (K - 1)^2 <= 2^p (p = 24 for float, 53 for double: K <= 2049 for float, K <= 47 453 133 for
/// double). Each struct of namespace bounds of that header says so for each T and K; a K at which
/// the products are not proved for T does not compile. What is proved is the soundness of stage 1
/// of the design page ("Claims"), as at four limbs: each result is a canonical state, empty exactly
/// when an operand is, containing every exact result on members of the operands, and bounded only
/// where the exact range is within MAX, on all values. No statement claims how close a result is to
/// the exact one: the width bound of the sum is proved in the real model only, for every number of
/// limbs, and nothing bounds the width of the product of K limbs.
///
/// What is not a generic kernel, written here: the members other than the arithmetic run the
/// one-limb kernels of kairn/upward.hpp on the heads (the bounds, the predicates, the constructors
/// from numbers, padded with zero limbs), the width and the radius run the generic difference (and
/// the product by 1/2) on the interval and itself, and the conversions between limb counts move
/// limbs: a wider state is the narrower one with zero limbs after it (the same set), a narrower one
/// its first limbs (an enclosure: every later limb of a canonical state is at most zero). The
/// conversions to and from the default type go through four and two limbs. These reductions are
/// argued on the design page, not machine-checked.
///
/// No arithmetic is written here: the members compute exact operations only (moves, sign changes,
/// comparisons), and every operation that rounds is a static function of kairn::upward or is in an
/// unnamed namespace, of internal linkage, as for one, two and four limbs. GCC and Clang only, on
/// x86-64 with FMA and on arm64, or any target in the form of two numbers
/// (KAIRN_UPWARD_FORM_NUMBERS); MSVC is refused below. float and double; no operation mixes the two
/// types or two limb counts.
///
/// The limb count is capped at compile time by KAIRN_UPWARD_MAX_LIMBS (8 by default, the owner's
/// decision of 2026-12-11; a program may define it larger, the same in every file): the kernels are
/// expanded at compile time, the product's code grows with K^3 and its compile time faster, and
/// under their default limits of instantiation Clang 18 refuses K >= 23 and GCC 13 K >= 27
/// (docs/developer/design/upward-k.md, "Any number of limbs", the table of compile times and sizes).
///
/// What is not here, as at four limbs, because no kernel of K limbs computes it: division, square
/// root, the hull and the intersection, membership and inclusion, is_whole() and certainly_zero(),
/// the comparisons and the relations, the conversion to the default type as a member, and the
/// functions on arrays of a negation or with a number. Each fails to compile with a message that
/// says so.
#pragma once

#if defined(_MSC_VER) && !defined(__clang__)
#error "kairn/upward_k.hpp: the round-up interval of K limbs is for GCC and Clang: MSVC is not supported (docs/concepts/upward.md)"
#endif

#include "upward4.hpp"

// The kernels of K limbs, after the barriers of kairn/upward.hpp that they name.
#include "gen/upward_generic.hpp"

#include <array>
#include <cstddef>
#include <cstdint>
#include <limits>
#include <type_traits>

/// The largest limb count K of kairn::upward::Interval<T, K>, at compile time: 8 unless the program
/// defines it, the same in every file, before it includes kairn/upward_k.hpp (the owner's decision of
/// 2026-12-11). A K above it is refused with a message: the kernels are expanded at compile time, and
/// the time, memory and code of a file with every operation grow fast with K
/// (docs/developer/design/upward-k.md, "The cap on K"). Past 22 limbs a compiler's own limits of
/// instantiation may need raising too.
#ifndef KAIRN_UPWARD_MAX_LIMBS
#define KAIRN_UPWARD_MAX_LIMBS 8
#endif

KAIRN_GEN_PUSH_WARNINGS
// GCC warns (-Wignored-attributes) that std::array<__m128d, K> drops the type's attribute may_alias
// in the template argument; no array here is read through another type.
#if defined(__GNUC__) && !defined(__clang__)
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wignored-attributes"
#endif
namespace kairn::upward {

namespace detail {
// The limb counts of this header: every K >= 3 but 4.
template <int K>
inline constexpr bool generic_k = K == 3 || K >= 5;
}  // namespace detail

// The types of K limbs, partial specializations for float and double (a view read of const T).
// Hidden from Doxygen, which may read these declarations as undocumented variables; the definitions
// below carry the documentation.
/// @cond
template <class T, int K>
    requires(::kairn::detail::limb<T> && detail::generic_k<K>)
class Interval<T, K>;
template <class T, int K>
    requires(::kairn::detail::limb<std::remove_const_t<T>> && detail::generic_k<K>)
struct View<T, K>;
/// @endcond

namespace detail {

namespace gk = ::kairn::gen::upward_generic;
// The statuses of the generic kernels: status_k::KERNEL<T, K>::proved.
namespace status_k = ::kairn::gen::upward_generic::bounds;
// Whether the generic kernel KERNEL is proved for T at K limbs.
template <template <class, int> class KERNEL, class T, int K>
concept proved_k = KERNEL<T, K>::proved;

// A pair of the generic kernels (gpair<T>: the one-limb pair in the register forms, two numbers in
// the form of two numbers), and the moves between it and the pair of the other kernels.
template <class T>
using gpair = gk::pair<T>;
template <class T, int K>
using gstate = std::array<gpair<T>, K>;
template <class T>
KAIRN_FORCEINLINE gpair<T> gmake(T u, T n) noexcept {
#if KAIRN_UPWARD_FORM == KAIRN_UPWARD_FORM_NUMBERS
    return gpair<T>{u, n};
#else
    return kernels::pair_make(u, n);
#endif
}
template <class T>
KAIRN_FORCEINLINE T gupper(const gpair<T>& p) noexcept {
#if KAIRN_UPWARD_FORM == KAIRN_UPWARD_FORM_NUMBERS
    return p.u;
#else
    return kernels::pair_upper(p);
#endif
}
template <class T>
KAIRN_FORCEINLINE T gnlower(const gpair<T>& p) noexcept {
#if KAIRN_UPWARD_FORM == KAIRN_UPWARD_FORM_NUMBERS
    return p.n;
#else
    return kernels::pair_nlower(p);
#endif
}
template <class T>
KAIRN_FORCEINLINE pair<T> to_pair(const gpair<T>& p) noexcept {
#if KAIRN_UPWARD_FORM == KAIRN_UPWARD_FORM_NUMBERS
    return kernels::pair_make(p.u, p.n);
#else
    return p;
#endif
}
template <class T>
KAIRN_FORCEINLINE gpair<T> of_pair(const pair<T>& p) noexcept {
#if KAIRN_UPWARD_FORM == KAIRN_UPWARD_FORM_NUMBERS
    return gpair<T>{kernels::pair_upper(p), kernels::pair_nlower(p)};
#else
    return p;
#endif
}
template <class T>
KAIRN_FORCEINLINE void pin_gpair(gpair<T>& p) noexcept {
#if KAIRN_UPWARD_FORM == KAIRN_UPWARD_FORM_NUMBERS
    KAIRN_DETAIL_UPWARD_PIN(p.u);
    KAIRN_DETAIL_UPWARD_PIN(p.n);
#else
    pin_pair<T>(p);
#endif
}

// The interval of K limbs, which only the functions of this header read and write: its K registers
// R_i = (u_i, n_i), lane 0 the upper bound's limb and lane 1 the negated lower bound's.
struct access_k {
    template <class T, int K>
    static KAIRN_FORCEINLINE gstate<T, K> get(const Interval<T, K>& x) noexcept;
    template <class T, int K>
    static KAIRN_FORCEINLINE Interval<T, K> make(const gstate<T, K>& z) noexcept;
};

// Whether X is a round-up interval of K limbs of this header, marked or not.
template <class X>
struct is_upward_k_t : std::false_type {};
template <class T, int K>
    requires generic_k<K>
struct is_upward_k_t<Interval<T, K>> : std::true_type {};
template <class X>
struct is_upward_k_t<::kairn::Unverified<X>> : is_upward_k_t<X> {};
template <class X>
concept upward_k_interval = is_upward_k_t<std::remove_cvref_t<X>>::value;
template <class X, class Y>
concept marked_pair_k = (::kairn::detail::marked<X> || ::kairn::detail::marked<Y>) && (upward_k_interval<X> || upward_k_interval<Y>);
template <class X, class Y>
concept marked_rhs_k = ::kairn::detail::marked<Y> && !::kairn::detail::marked<X> && upward_k_interval<X>;
// An operand list that holds an interval of K limbs: the operations it does not have.
template <class... X>
concept any_upward_k = (upward_k_interval<X> || ...);

// --- Canonical states -----------------------------------------------------------------------------
//
// The states of K limbs, those of four limbs for K (kairn/upward4.hpp, "Canonical states"): the
// empty set, u_0 and n_0 quiet NaNs and the later limbs NaNs or zeros; otherwise two upper
// expansions (u_0, ..., u_{K-1}) of value b and (n_0, ..., n_{K-1}) of value -a, each adjacent pair
// an upper pair (h = RU(h + l)), a head +inf or +-MAX with zero later limbs, and a <= b, the sign of
// the sum of the 2K limbs computed exactly in integers (exact_sum_sign of kairn/upward4.hpp).
template <int K, class T>
inline bool canonical_k(const T* u, const T* n) noexcept {
    if (u[0] != u[0] || n[0] != n[0]) {
        if (!quiet_nan(u[0]) || !quiet_nan(n[0])) return false;
        for (int i = 1; i < K; ++i)
            if (!(u[i] != u[i] || u[i] == 0) || !(n[i] != n[i] || n[i] == 0)) return false;
        return true;
    }
    for (int i = 0; i + 1 < K; ++i)
        if (!upper_pair(u[i], u[i + 1]) || !upper_pair(n[i], n[i + 1])) return false;
    constexpr T inf = std::numeric_limits<T>::infinity();
    if (u[0] == inf || n[0] == inf) return true;
    T all[2 * K];
    for (int i = 0; i < K; ++i) {
        all[i] = u[i];
        all[K + i] = n[i];
    }
    return exact_sum_sign(static_cast<const T*>(all), 2 * K) >= 0;
}
// The same of the limbs in memory order, (u0, n0, u1, n1, ...).
template <int K, class T>
inline bool canonical_k(const T* p) noexcept {
    T u[K], n[K];
    for (int i = 0; i < K; ++i) {
        u[i] = p[2 * i];
        n[i] = p[2 * i + 1];
    }
    return canonical_k<K>(static_cast<const T*>(u), static_cast<const T*>(n));
}
template <class T, int K>
    requires generic_k<K>
inline bool canonical_k(const Interval<T, K>& x) noexcept;

// --- The checks of a checked build (KAIRN_CHECKS), as for one, two and four limbs ----------------

KAIRN_DETAIL_COLD inline void report_operand_k() noexcept {
    report("an interval given to an operation of kairn/upward_k.hpp is not canonical: its limbs (u0, n0, u1, n1, "
           "...) are neither the empty set (u0 and n0 quiet NaNs, the later limbs NaNs or zeros) nor two upper "
           "expansions, each adjacent pair (h, l) with h = RU(h + l), of the bounds of an interval, so no guarantee "
           "applies to the result");
}
KAIRN_DETAIL_COLD inline void report_limbs_k() noexcept {
    report("kairn::upward::Interval<T, K>::from_limbs: the limbs (u0, n0, u1, n1, ...) are not those of a "
           "canonical state (the empty set: u0 and n0 quiet NaNs, the later limbs NaNs or zeros; or two upper "
           "expansions, each adjacent pair (h, l) with h = RU(h + l), of the bounds of an interval)");
}
KAIRN_DETAIL_COLD inline void report_element_k() noexcept {
    report("a function on arrays of kairn/upward_k.hpp: an element (u0[i], ..., n0[i], ...) of a view read is not "
           "a canonical state, so no guarantee applies to the result");
}

template <class T, int K>
    requires generic_k<K>
KAIRN_FORCEINLINE void check_rounding([[maybe_unused]] const Interval<T, K>& x) noexcept {
#if KAIRN_CHECKS
    if (check_upward() && !canonical_k(x)) report_operand_k();
#endif
}
template <class T, int K>
    requires generic_k<K>
KAIRN_FORCEINLINE void check_rounding([[maybe_unused]] const Interval<T, K>& x,
                                      [[maybe_unused]] const Interval<T, K>& y) noexcept {
#if KAIRN_CHECKS
    if (check_upward() && !(canonical_k(x) && canonical_k(y))) report_operand_k();
#endif
}
template <class T, int K>
    requires generic_k<K>
KAIRN_FORCEINLINE void check_operand([[maybe_unused]] const Interval<T, K>& x) noexcept {
#if KAIRN_CHECKS
    if (check_exact() && !canonical_k(x)) report_operand_k();
#endif
}

// --- The moves between limb counts (exact; external linkage) -------------------------------------
//
// The registers of an interval of any limb count of this T, as pairs of the generic kernels.
template <class T>
KAIRN_FORCEINLINE gstate<T, 1> registers(const Interval<T, 1>& x) noexcept {
    return {of_pair<T>(access::get(x))};
}
template <class T>
KAIRN_FORCEINLINE gstate<T, 2> registers(const Interval<T, 2>& x) noexcept {
    return {of_pair<T>(access2::heads(x)), of_pair<T>(access2::tails(x))};
}
template <class T>
KAIRN_FORCEINLINE gstate<T, 4> registers(const Interval<T, 4>& x) noexcept {
    return {of_pair<T>(access4::r0(x)), of_pair<T>(access4::r1(x)), of_pair<T>(access4::r2(x)),
            of_pair<T>(access4::r3(x))};
}
template <class T, int K>
    requires generic_k<K>
KAIRN_FORCEINLINE gstate<T, K> registers(const Interval<T, K>& x) noexcept {
    return access_k::get(x);
}
// The state of J limbs as K limbs: zero limbs after it (K > J: the same set), or its first K limbs
// (K < J: each bound's expansion cut, an enclosure, since every later limb of a canonical state is
// at most zero). A canonical state stays canonical either way: each adjacent pair kept is an upper
// pair, a limb followed by a zero is one, and the bounds only move outward.
template <int K, class T, int J>
KAIRN_FORCEINLINE gstate<T, K> resize(const gstate<T, J>& x) noexcept {
    gstate<T, K> z;
    for (std::size_t i = 0; i < std::size_t(K); ++i) z[i] = i < std::size_t(J) ? x[i] : gmake<T>(T(0), T(0));
    return z;
}
// An interval of J limbs as K limbs, J any limb count of this T (1, 2, 4, or a generic one).
template <int K, class T, int J>
KAIRN_FORCEINLINE gstate<T, K> resized(const Interval<T, J>& x) noexcept {
    check_operand(x);
    return resize<K, T, J>(registers(x));
}
// The intervals of one, two and four limbs of a state of K limbs, K > the target: its first limbs.
template <class T, int K>
KAIRN_FORCEINLINE Interval<T, 1> to_one(const gstate<T, K>& r) noexcept {
    return access::make<T>(to_pair<T>(r[0]));
}
template <class T, int K>
KAIRN_FORCEINLINE Interval<T, 2> to_two(const gstate<T, K>& r) noexcept {
    return access2::make<T>(to_pair<T>(r[0]), to_pair<T>(r[1]));
}
template <class T, int K>
KAIRN_FORCEINLINE Interval<T, 4> to_four(const gstate<T, K>& r) noexcept {
    const gstate<T, 4> z = resize<4, T, K>(r);
    return access4::make<T>(to_pair<T>(z[0]), to_pair<T>(z[1]), to_pair<T>(z[2]), to_pair<T>(z[3]));
}

// The heads as an interval of one limb: the narrowest one-limb interval around X (each head is the
// rounding upward of its expansion's value: the design page, "Any number of limbs").
template <class T, int K>
KAIRN_FORCEINLINE Interval<T, 1> heads_k(const Interval<T, K>& x) noexcept {
    check_operand(x);
    return to_one<T, K>(access_k::get(x));
}
// The members on the heads: the one-limb kernels on the pair of heads, X checked once as K limbs.
template <class T, int K>
KAIRN_FORCEINLINE T head_bound_k(const Interval<T, K>& x, bool upper) noexcept {
    T lo = T(0), hi = T(0);
    kernels::upward_to_interval_1(access::get(heads_k(x)), lo, hi);
    return upper ? hi : lo;
}
#define KAIRN_DETAIL_UPWARD_K_PREDICATE(NAME, KERNEL)                     \
    template <class T, int K>                                             \
    KAIRN_FORCEINLINE bool NAME(const Interval<T, K>& x) noexcept {       \
        bool m = false;                                                   \
        kernels::KERNEL(access::get(heads_k(x)), m);                      \
        return m;                                                         \
    }
KAIRN_DETAIL_UPWARD_K_PREDICATE(is_empty_k, upward_empty_1)
KAIRN_DETAIL_UPWARD_K_PREDICATE(positive_k, upward_positive_1)
KAIRN_DETAIL_UPWARD_K_PREDICATE(negative_k, upward_negative_1)
#undef KAIRN_DETAIL_UPWARD_K_PREDICATE
template <class T, int K>
KAIRN_FORCEINLINE bool contains_zero_k(const Interval<T, K>& x) noexcept {
    bool m = false;
    kernels::upward_contains_1(access::get(heads_k(x)), T(0), m);
    return m;
}
// The conversion of K limbs to one limb, for the explicit constructor of Interval<T>: the heads,
// moves only (no kernel: argued on the design page, not machine-checked).
template <class T, int K>
    requires(::kairn::detail::limb<T> && generic_k<K>)
struct narrowing<T, K> {
    static constexpr bool proved = true;
    static KAIRN_FORCEINLINE Interval<T, 1> run(const Interval<T, K>& x) noexcept { return heads_k(x); }
};
// The conversion of K limbs to two limbs, for the explicit constructor of Interval<T, 2>: the first
// two limbs of each expansion, moves only.
template <class T, int K>
    requires(::kairn::detail::limb<T> && generic_k<K>)
struct narrowing2<T, K> {
    static constexpr bool proved = true;
    static KAIRN_FORCEINLINE Interval<T, 2> run(const Interval<T, K>& x) noexcept {
        check_operand(x);
        return to_two<T, K>(access_k::get(x));
    }
};

// The exact members, on the heads by the one-limb kernels (declared here, defined after the type).
template <class T, int K>
KAIRN_FORCEINLINE Interval<T, K> make_k(T lo, T hi) noexcept;

}  // namespace detail

// --- The type -------------------------------------------------------------------------------------

/// An interval of T, float or double, kept as two upper expansions of K limbs of T, K = 3 or
/// K >= 5, and computed under the rounding mode upward: the round-up interval of K limbs, an opt-in
/// alternative to the default intervals used only for speed (docs/developer/design/upward-k.md,
/// "Any number of limbs"; docs/concepts/upward.md). Requires the rounding mode upward set by
/// kairn::upward::Scope and the options of docs/concepts/upward.md (GCC and Clang -frounding-math)
/// for every operation that rounds.
///
/// A value is the interval [a, b] kept as two upper expansions, (u_0, ..., u_{K-1}) of value b and
/// (n_0, ..., n_{K-1}) of value -a, each upper-normalized pair by pair as at four limbs. In registers,
/// R_i = (u_i, n_i), lane 0 the upper bound; in memory u0, n0, u1, n1, ... The canonical states are
/// those of four limbs with K limbs (kairn::upward::Interval<T, 4>). Every operation returns a
/// canonical state and requires canonical operands (checked when KAIRN_CHECKS is 1).
///
/// What an arithmetic operation guarantees is its generic kernel's statement (the class comment of
/// Interval<T, 4>, for K limbs): canonical, empty exactly when an operand is, containing every value
/// of the operation on members of the operands, bounded only where the exact one is within MAX;
/// machine-checked for every K this type accepts. No bound of the width is stated.
///
/// No conversion between this type and another interval is implicit, nor between the two formats.
/// Interval<T, K>(x) of an x of J limbs of the same T (J = 1, 2, 4 or another K of this header) is
/// exact when J < K (zero limbs after x's) and an enclosure when J > K (x's first K limbs);
/// Interval<T>(y), Interval<T, 2>(y) and Interval<T, 4>(y) of a y of K limbs likewise. From the
/// default kairn::Interval<T, 2>, kairn::upward::from_interval<K>(x) rounds upward (inside a Scope),
/// and to it kairn::upward::to_interval(y) rounds to nearest (outside every upward scope). Copyable;
/// external linkage; every member computes only exact operations. A partial specialization for T
/// float or double, so that any other T refuses to compile.
template <class T, int K>
    requires(::kairn::detail::limb<T> && detail::generic_k<K>)
class Interval<T, K> {
    static_assert(K <= KAIRN_UPWARD_MAX_LIMBS,
                  "kairn::upward::Interval<T, K>: K is above KAIRN_UPWARD_MAX_LIMBS (8 by default): the kernels are "
                  "expanded at compile time and the product's code grows with K^3; define KAIRN_UPWARD_MAX_LIMBS, the "
                  "same in every file, to allow more (docs/developer/design/upward-k.md, \"The cap on K\")");
    static_assert(K <= ::kairn::gen::upward_generic::bounds::max_limbs<T>,
                  "kairn::upward::Interval<T, K>: K is too large for T: the product of K limbs is proved only under "
                  "4 (K - 1)^2 <= 2^p, p = 24 for float (K <= 2049) and 53 for double (K <= 47453133)");

    using pair_type = detail::gpair<T>;
    std::array<pair_type, K> r_;

    friend struct detail::access_k;
    Interval(detail::raw_t, const std::array<pair_type, K>& r) noexcept : r_(r) {}

public:
    /// The point 0: [0, 0], every limb +0. Exact; checks nothing.
    Interval() noexcept : r_(detail::resize<K, T, 1>({detail::gmake<T>(T(0), T(0))})) {}
    /// [a, a] (kernel upward_make_1 on (a, a), later limbs zero): the whole line for a NaN or an
    /// infinite a, as kairn::Interval<T, 2>(a). Exact.
    Interval(T a) noexcept
        requires detail::proved<detail::status::upward_make_1, T>
        : Interval(detail::make_k<T, K>(a, a)) {}
    /// The same with a marked operand: see kairn::Unverified.
    explicit Interval(::kairn::Unverified<T> a) noexcept : Interval(detail::make_k<T, K>(a.value, a.value)) {}
    /// The interval of two bounds (kernel upward_make_1, later limbs zero), with the cases of
    /// Interval<T>(lo, hi): the whole line when a bound is a NaN and when both are the same
    /// infinity, the empty set when lo > hi, otherwise [lo, hi]. Every pair of values is accepted.
    /// Exact.
    Interval(T lo, T hi) noexcept
        requires detail::proved<detail::status::upward_make_1, T>
        : Interval(detail::make_k<T, K>(lo, hi)) {}
    /// The same with a marked lower bound.
    Interval(::kairn::Unverified<T> lo, T hi) noexcept : Interval(detail::make_k<T, K>(lo.value, hi)) {}
    /// The same set as Interval(lo, hi), under the name of kairn::Interval<T, 2>::from_bounds.
    [[nodiscard]] static Interval from_bounds(T lo, T hi) noexcept
        requires detail::proved<detail::status::upward_make_1, T>
    {
        return detail::make_k<T, K>(lo, hi);
    }
    /// The same with a marked lower bound.
    [[nodiscard]] static Interval from_bounds(::kairn::Unverified<T> lo, T hi) noexcept {
        return detail::make_k<T, K>(lo.value, hi);
    }
    /// The round-up interval X of J limbs of the same T (J = 1, 2, 4, or another K of this header) as
    /// K limbs: for J < K the same set, X's limbs followed by zero limbs (exact); for J > K X's first
    /// K limbs of each bound, an enclosure of X (every later limb is at most zero). Moves only, no
    /// kernel (argued on the design page, not machine-checked). X must be canonical (checked when
    /// KAIRN_CHECKS is 1). Explicit: a conversion by name.
    template <class U, int J>
        requires(std::is_same_v<U, T> && J != K && (J == 1 || J == 2 || J == 4 || detail::generic_k<J>))
    explicit Interval(const Interval<U, J>& x) noexcept : Interval(detail::raw, detail::resized<K>(x)) {}
    /// The same with a marked operand.
    template <class U, int J>
        requires(std::is_same_v<U, T> && J != K && (J == 1 || J == 2 || J == 4 || detail::generic_k<J>))
    explicit Interval(const ::kairn::Unverified<Interval<U, J>>& x) noexcept
        : Interval(detail::raw, detail::resized<K>(x.value)) {}
    /// The default kairn::Interval<T, 2> is not converted by a constructor: the conversion rounds
    /// upward, so it is kairn::upward::from_interval<K>(x), a function of internal linkage, inside a
    /// kairn::upward::Scope.
    template <class U>
        requires std::is_same_v<U, ::kairn::Interval<T, 2>>
    explicit Interval(const U&) noexcept {
        static_assert(detail::no_kernel<U>,
                      "kairn::upward::Interval<T, K> has no constructor from kairn::Interval<T, 2>: the conversion "
                      "rounds upward, so it is kairn::upward::from_interval<K>(x), inside a kairn::upward::Scope");
    }
    /// The interval of four limbs of the same T around this one (Interval<T, 4>(x)): for K < 4 the
    /// same set, for K > 4 the first four limbs of each bound, an enclosure. Moves only, as the
    /// constructors above. Explicit: a conversion by name.
    explicit operator Interval<T, 4>() const noexcept {
        detail::check_operand(*this);
        return detail::to_four<T, K>(r_);
    }

    /// The empty set: every limb a quiet NaN. Checks nothing.
    [[nodiscard]] static Interval empty() noexcept {
        constexpr T nan = std::numeric_limits<T>::quiet_NaN();
        std::array<pair_type, K> z;
        for (std::size_t i = 0; i < std::size_t(K); ++i) z[i] = detail::gmake<T>(nan, nan);
        return Interval(detail::raw, z);
    }
    /// The whole line, (+inf, 0, ..., 0), (+inf, 0, ..., 0). Checks nothing.
    [[nodiscard]] static Interval whole() noexcept {
        constexpr T inf = std::numeric_limits<T>::infinity();
        return Interval(detail::raw, detail::resize<K, T, 1>({detail::gmake<T>(inf, inf)}));
    }
    /// The interval whose limbs are (p[0], ..., p[2K - 1]) = (u0, n0, u1, n1, ...), K loads of the
    /// registers: how a program moves an interval through its own storage. Precondition: a canonical
    /// state, as an operation returns it (checked when KAIRN_CHECKS is 1, after flush to zero; not
    /// otherwise, and then no guarantee applies to the results, with no undefined behavior). The round
    /// trip to_limbs of from_limbs gives every bit back.
    [[nodiscard]] static Interval from_limbs(const T* p) noexcept {
#if KAIRN_CHECKS
        if (detail::check_exact() && !detail::canonical_k<K>(p)) detail::report_limbs_k();
#endif
        std::array<pair_type, K> z;
        for (std::size_t i = 0; i < std::size_t(K); ++i) z[i] = detail::gmake<T>(p[2 * i], p[2 * i + 1]);
        return Interval(detail::raw, z);
    }
    /// Writes the limbs (u0, n0, u1, n1, ...) to p[0] to p[2K - 1]. Checks nothing.
    void to_limbs(T* p) const noexcept {
        for (std::size_t i = 0; i < std::size_t(K); ++i) {
            p[2 * i] = detail::gupper<T>(r_[i]);
            p[2 * i + 1] = detail::gnlower<T>(r_[i]);
        }
    }

    /// The lower bound rounded down to a number (kernel upward_to_interval_1 on the heads): -n_0, -inf
    /// when unbounded below, +inf for the empty set, as kairn::Interval<T, 1>::lower(). Exact.
    T lower() const noexcept
        requires detail::proved<detail::status::upward_to_interval_1, T>
    {
        return detail::head_bound_k(*this, false);
    }
    /// The upper bound rounded up to a number (kernel upward_to_interval_1 on the heads): u_0, +inf
    /// when unbounded above, -inf for the empty set. Exact.
    T upper() const noexcept
        requires detail::proved<detail::status::upward_to_interval_1, T>
    {
        return detail::head_bound_k(*this, true);
    }
    /// Whether this is the empty set (kernel upward_empty_1 on the heads): NaN heads. Exact.
    bool is_empty() const noexcept
        requires detail::proved<detail::status::upward_empty_1, T>
    {
        return detail::is_empty_k(*this);
    }
    /// Whether this is a nonempty bounded interval: both heads finite, from their bit patterns, so
    /// false for the empty set, the whole line and the half-lines. A test written here, as the
    /// one-limb type's, with no kernel, and not machine-checked. Checks nothing.
    bool is_finite() const noexcept {
        return ::kairn::detail::finite(detail::gupper<T>(r_[0])) && ::kairn::detail::finite(detail::gnlower<T>(r_[0]));
    }
    /// Whether every member is positive and the interval is not empty (kernel upward_positive_1 on
    /// the heads): n_0 < 0. Exact; false for the empty set.
    bool certainly_positive() const noexcept
        requires detail::proved<detail::status::upward_positive_1, T>
    {
        return detail::positive_k(*this);
    }
    /// Whether every member is negative and the interval is not empty (kernel upward_negative_1 on
    /// the heads): u_0 < 0. Exact; false for the empty set.
    bool certainly_negative() const noexcept
        requires detail::proved<detail::status::upward_negative_1, T>
    {
        return detail::negative_k(*this);
    }
    /// Whether 0 is a member (kernel upward_contains_1 on the heads, with 0): n_0 >= 0 and u_0 >= 0.
    /// Exact; false for the empty set.
    bool contains_zero() const noexcept
        requires detail::proved<detail::status::upward_contains_1, T>
    {
        return detail::contains_zero_k(*this);
    }

    /// Not here: the conversion to the default type rounds to nearest, so it is
    /// kairn::upward::to_interval(x), of internal linkage, outside every upward scope.
    template <class... A>
    void to_interval(const A&...) const noexcept {
        static_assert(detail::no_kernel<A...>,
                      "kairn::upward::Interval<T, K>::to_interval() does not exist: the conversion rounds to "
                      "nearest, so it is kairn::upward::to_interval(x), outside every kairn::upward::Scope");
    }
    /// Not here: no kernel of K limbs computes it (docs/concepts/upward.md).
    template <class... A>
    void is_whole(const A&...) const noexcept {
        static_assert(detail::no_kernel<A...>, "kairn::upward::Interval<T, K> has no is_whole(): no kernel of K "
                                               "limbs computes it (docs/concepts/upward.md)");
    }
    /// Not here: no kernel of K limbs computes it; contains_zero() is the test of 0.
    template <class... A>
    void certainly_zero(const A&...) const noexcept {
        static_assert(detail::no_kernel<A...>, "kairn::upward::Interval<T, K> has no certainly_zero(): no kernel "
                                               "of K limbs computes it (docs/concepts/upward.md)");
    }
    /// Not here: no kernel of K limbs computes it; contains_zero() is the test of 0.
    template <class... A>
    void contains(const A&...) const noexcept {
        static_assert(detail::no_kernel<A...>, "kairn::upward::Interval<T, K> has no contains(): no kernel of K "
                                               "limbs computes it (docs/concepts/upward.md)");
    }
    /// Not here: no kernel of K limbs computes it.
    template <class... A>
    void hull(const A&...) const noexcept {
        static_assert(detail::no_kernel<A...>, "kairn::upward::Interval<T, K> has no hull(): no kernel of K limbs "
                                               "computes it (docs/concepts/upward.md)");
    }
    /// Not here: no kernel of K limbs computes it.
    template <class... A>
    void intersection(const A&...) const noexcept {
        static_assert(detail::no_kernel<A...>, "kairn::upward::Interval<T, K> has no intersection(): no kernel of "
                                               "K limbs computes it (docs/concepts/upward.md)");
    }
};

/// A view of n states of K limbs in 2K plain arrays, owning nothing: u[0][k] to u[K - 1][k] the upper
/// expansion and n[0][k] to n[K - 1][k] the expansion of the negated lower bound of element k, as
/// View<T, 4> for K limbs. T is float or double for a view written, const float or const double for a
/// view read; a view of T converts to a view of const T. External linkage.
template <class T, int K>
    requires(::kairn::detail::limb<std::remove_const_t<T>> && detail::generic_k<K>)
struct View<T, K> {
    T* u[K];              ///< The limbs of the upper bounds, u[i] limb i of every element.
    T* n[K];              ///< The limbs of the negated lower bounds.
    std::size_t size;     ///< The number of elements.
    /// The view of count elements of the 2K arrays, u the arrays of the upper bounds' limbs and n
    /// those of the negated lower bounds'.
    View(const std::array<T*, K>& upper, const std::array<T*, K>& nlower, std::size_t count) noexcept : size(count) {
        for (std::size_t i = 0; i < std::size_t(K); ++i) {
            u[i] = upper[i];
            n[i] = nlower[i];
        }
    }
    /// A view read of the arrays of a view written.
    template <class U>
        requires(std::is_same_v<const U, T> && !std::is_same_v<U, T>)
    View(const View<U, K>& v) noexcept : size(v.size) {
        for (std::size_t i = 0; i < std::size_t(K); ++i) {
            u[i] = v.u[i];
            n[i] = v.n[i];
        }
    }
};

}  // namespace kairn::upward

namespace kairn {

/// The marked form of a round-up interval of K limbs: see kairn::Unverified. The members without an
/// operand, reached on the marked interval itself: kairn::unverified(x).lower(), ...
template <class T, int K>
    requires upward::detail::generic_k<K>
struct Unverified<upward::Interval<T, K>> {
    upward::Interval<T, K> value;  ///< The operand.
    /// x.lower() of the operand.
    T lower() const noexcept { return upward::detail::head_bound_k(value, false); }
    /// x.upper() of the operand.
    T upper() const noexcept { return upward::detail::head_bound_k(value, true); }
    /// x.is_empty() of the operand.
    bool is_empty() const noexcept { return upward::detail::is_empty_k(value); }
    /// x.certainly_positive() of the operand.
    bool certainly_positive() const noexcept { return upward::detail::positive_k(value); }
    /// x.certainly_negative() of the operand.
    bool certainly_negative() const noexcept { return upward::detail::negative_k(value); }
    /// x.contains_zero() of the operand.
    bool contains_zero() const noexcept { return upward::detail::contains_zero_k(value); }
};
/// Marks x as an operand of an operation whose proof is not checked yet; see kairn::Unverified.
template <class T, int K>
    requires upward::detail::generic_k<K>
KAIRN_FORCEINLINE Unverified<upward::Interval<T, K>> unverified(const upward::Interval<T, K>& x) noexcept {
    return {x};
}

/// The marked form of a view of K limbs read by a function on arrays of kairn/upward_k.hpp.
template <class T, int K>
    requires upward::detail::generic_k<K>
struct Unverified<upward::View<T, K>> {
    upward::View<T, K> value;  ///< The operand.
};
/// Marks the view x of K limbs, read by a function on arrays (as its first input), as an operand of
/// an operation whose proof is not checked yet; a view of T becomes a view of const T.
template <class T, int K>
    requires upward::detail::generic_k<K>
KAIRN_FORCEINLINE Unverified<upward::View<const std::remove_const_t<T>, K>> unverified(const upward::View<T, K>& x) noexcept {
    return {x};
}

}  // namespace kairn

namespace kairn::upward {

namespace detail {

template <class T, int K>
KAIRN_FORCEINLINE gstate<T, K> access_k::get(const Interval<T, K>& x) noexcept {
    return x.r_;
}
template <class T, int K>
KAIRN_FORCEINLINE Interval<T, K> access_k::make(const gstate<T, K>& z) noexcept {
    return Interval<T, K>(raw, z);
}

template <class T, int K>
    requires generic_k<K>
inline bool canonical_k(const Interval<T, K>& x) noexcept {
    T p[2 * K];
    x.to_limbs(p);
    return canonical_k<K>(static_cast<const T*>(p));
}

template <class T, int K>
KAIRN_FORCEINLINE Interval<T, K> make_k(T lo, T hi) noexcept {
    return access_k::make<T, K>(resize<K, T, 1>(registers(make(lo, hi))));
}
// -X (the generic negation, upward_neg_k): the two expansions exchanged. Exact, and of internal
// linkage only because the generic kernels are.

// --- The operations that round (internal linkage: each file compiles its own) ----------------------
//
// Each a generic kernel, Kernels<ops<T>, K> of include/kairn/gen/upward_generic.hpp; the compositions
// as for one, two and four limbs: x - t is x + (-t), t - x is -(x + (-t)), each a kernel and an exact
// negation, argued and not machine-checked as one statement; t + x and t x are the kernels with the
// operands exchanged. The width is the head of the upper bound of X - X, the radius that of
// (X - X) times 1/2; the conversion from the default type is the four-limb one, cut or padded; the
// conversion to it, to nearest, the two-limb one of the first two limbs.
/// @cond
namespace {
template <class T, int K>
using kernels_k = gk::Kernels<gk::ops<T>, K>;

#define KAIRN_DETAIL_UPWARD_K_ROUNDED(NAME, KERNEL)                                                          \
    template <class T, int K>                                                                              \
        requires generic_k<K>                                                                              \
    KAIRN_FORCEINLINE Interval<T, K> NAME(const Interval<T, K>& x, const Interval<T, K>& y) noexcept {     \
        check_rounding(x, y);                                                                              \
        return access_k::make<T, K>(kernels_k<T, K>::KERNEL(access_k::get(x), access_k::get(y)));          \
    }
KAIRN_DETAIL_UPWARD_K_ROUNDED(add, add)
KAIRN_DETAIL_UPWARD_K_ROUNDED(sub, sub)
KAIRN_DETAIL_UPWARD_K_ROUNDED(mul, mul)
#undef KAIRN_DETAIL_UPWARD_K_ROUNDED
template <class T, int K>
    requires generic_k<K>
KAIRN_FORCEINLINE Interval<T, K> neg_k(const Interval<T, K>& x) noexcept {
    check_operand(x);
    return access_k::make<T, K>(kernels_k<T, K>::neg(access_k::get(x)));
}
template <class T, int K>
    requires generic_k<K>
KAIRN_FORCEINLINE Interval<T, K> add(const Interval<T, K>& x, std::type_identity_t<T> t) noexcept {
    check_rounding(x);
    return access_k::make<T, K>(kernels_k<T, K>::add_num(access_k::get(x), t));
}
template <class T, int K>
    requires generic_k<K>
KAIRN_FORCEINLINE Interval<T, K> add(std::type_identity_t<T> t, const Interval<T, K>& x) noexcept {
    return detail::add<T, K>(x, t);
}
template <class T, int K>
    requires generic_k<K>
KAIRN_FORCEINLINE Interval<T, K> sub(const Interval<T, K>& x, std::type_identity_t<T> t) noexcept {
    T nt = t;
    KAIRN_DETAIL_UPWARD_BARRIER(nt);
    nt = -nt;
    return detail::add<T, K>(x, nt);
}
template <class T, int K>
    requires generic_k<K>
KAIRN_FORCEINLINE Interval<T, K> sub(std::type_identity_t<T> t, const Interval<T, K>& x) noexcept {
    return detail::neg_k(detail::sub<T, K>(x, t));
}
template <class T, int K>
    requires generic_k<K>
KAIRN_FORCEINLINE Interval<T, K> mul(const Interval<T, K>& x, std::type_identity_t<T> t) noexcept {
    check_rounding(x);
    return access_k::make<T, K>(kernels_k<T, K>::mul_num(access_k::get(x), t));
}
template <class T, int K>
    requires generic_k<K>
KAIRN_FORCEINLINE Interval<T, K> mul(std::type_identity_t<T> t, const Interval<T, K>& x) noexcept {
    return detail::mul<T, K>(x, t);
}
template <class T, int K>
    requires generic_k<K>
KAIRN_FORCEINLINE Interval<T, K> sqr(const Interval<T, K>& x) noexcept {
    check_rounding(x);
    return access_k::make<T, K>(kernels_k<T, K>::sqr(access_k::get(x)));
}
// The width: the head of the upper bound of X - X, which contains [a - b, b - a] (the generic
// difference's statement), so at least b - a; NaN for the empty set (its heads), +inf for a nonempty
// unbounded X (the whole line).
template <class T, int K>
    requires generic_k<K>
KAIRN_FORCEINLINE T width(const Interval<T, K>& x) noexcept {
    check_rounding(x);
    const gstate<T, K> r = access_k::get(x);
    return gupper<T>(kernels_k<T, K>::sub(r, r)[0]);
}
// The radius: the head of the upper bound of (X - X) times 1/2, at least (b - a) / 2, with the
// width's cases.
template <class T, int K>
    requires generic_k<K>
KAIRN_FORCEINLINE T radius(const Interval<T, K>& x) noexcept {
    check_rounding(x);
    const gstate<T, K> r = access_k::get(x);
    return gupper<T>(kernels_k<T, K>::mul_num(kernels_k<T, K>::sub(r, r), T(0.5))[0]);
}
template <int K, class T>
KAIRN_FORCEINLINE Interval<T, K> from_interval_k(const ::kairn::Interval<T, 2>& x) noexcept {
    return access_k::make<T, K>(resize<K, T, 4>(registers(from_interval4(x))));
}
template <class T, int K>
    requires generic_k<K>
KAIRN_FORCEINLINE ::kairn::Interval<T, 2> to_interval_k(const Interval<T, K>& x) noexcept {
#if KAIRN_CHECKS
    // The environment of the default types (the mode to nearest, flush to zero off), as their
    // operations check it; X checked once, as K limbs (to_interval2 would check again).
    if (::kairn::detail::check_environment() && !canonical_k(x)) report_operand_k();
#endif
    const Interval<T, 2> w = to_two<T, K>(access_k::get(x));
    T l0 = 0, l1 = 0, u0 = 0, u1 = 0;
    kernels::upward_to_interval_2(access2::heads(w), access2::tails(w), l0, l1, u0, u1);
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
// Function templates on T and K, deduced from Interval<T, K>, so that no interval operand converts
// (and no operation mixes two formats or two limb counts) and so that each compiles without
// kairn::unverified only when its kernel is proved for T at K; a number is any value that converts to
// T (std::type_identity_t). Every one that rounds upward needs an upward scope
// (kairn::upward::Scope, or the scope of a function on arrays) and is static, of internal linkage.

/// X + Y (the generic sum, upward_add_k): the sum of the design page on each bound, its result tested
/// and, where the test fails, normalized again by the cold fallback. Rounds.
template <class T, int K>
    requires detail::proved_k<detail::status_k::upward_add_k, T, K>
static KAIRN_FORCEINLINE Interval<T, K> operator+(const Interval<T, K>& x, const Interval<T, K>& y) noexcept {
    return detail::add(x, y);
}
/// X - Y (upward_sub_k): X + (-Y). Rounds.
template <class T, int K>
    requires detail::proved_k<detail::status_k::upward_sub_k, T, K>
static KAIRN_FORCEINLINE Interval<T, K> operator-(const Interval<T, K>& x, const Interval<T, K>& y) noexcept {
    return detail::sub(x, y);
}
/// X * Y (the generic product, upward_mul_k): the candidates of the sign table's case, generic
/// products of expansions on a fast path, the test and the fallback; the one-limb product on the
/// heads where a leading product is not finite and below MAX in magnitude. Rounds.
template <class T, int K>
    requires detail::proved_k<detail::status_k::upward_mul_k, T, K>
static KAIRN_FORCEINLINE Interval<T, K> operator*(const Interval<T, K>& x, const Interval<T, K>& y) noexcept {
    return detail::mul(x, y);
}
/// X + t (upward_add_num_k): the whole line for a t that is not finite (the empty set for an empty
/// X). Rounds.
template <class T, int K>
    requires detail::proved_k<detail::status_k::upward_add_num_k, T, K>
static KAIRN_FORCEINLINE Interval<T, K> operator+(const Interval<T, K>& x, std::type_identity_t<T> t) noexcept {
    return detail::add(x, t);
}
/// t + X (upward_add_num_k, the operands exchanged). Rounds.
template <class T, int K>
    requires detail::proved_k<detail::status_k::upward_add_num_k, T, K>
static KAIRN_FORCEINLINE Interval<T, K> operator+(std::type_identity_t<T> t, const Interval<T, K>& x) noexcept {
    return detail::add(t, x);
}
/// X - t: X + (-t) (upward_add_num_k and an exact negation). Rounds.
template <class T, int K>
    requires detail::proved_k<detail::status_k::upward_add_num_k, T, K>
static KAIRN_FORCEINLINE Interval<T, K> operator-(const Interval<T, K>& x, std::type_identity_t<T> t) noexcept {
    return detail::sub(x, t);
}
/// t - X: -(X + (-t)) (upward_add_num_k and upward_neg_k, and an exact negation). Rounds.
template <class T, int K>
    requires(detail::proved_k<detail::status_k::upward_add_num_k, T, K> && detail::proved_k<detail::status_k::upward_neg_k, T, K>)
static KAIRN_FORCEINLINE Interval<T, K> operator-(std::type_identity_t<T> t, const Interval<T, K>& x) noexcept {
    return detail::sub(t, x);
}
/// X * t (upward_mul_num_k): for a t that is not finite, [0, 0] for X = [0, 0], the empty set for an
/// empty X, the whole line otherwise. Rounds.
template <class T, int K>
    requires detail::proved_k<detail::status_k::upward_mul_num_k, T, K>
static KAIRN_FORCEINLINE Interval<T, K> operator*(const Interval<T, K>& x, std::type_identity_t<T> t) noexcept {
    return detail::mul(x, t);
}
/// t * X (upward_mul_num_k, the operands exchanged). Rounds.
template <class T, int K>
    requires detail::proved_k<detail::status_k::upward_mul_num_k, T, K>
static KAIRN_FORCEINLINE Interval<T, K> operator*(std::type_identity_t<T> t, const Interval<T, K>& x) noexcept {
    return detail::mul(t, x);
}
/// -X (upward_neg_k): the two expansions exchanged. Exact.
template <class T, int K>
    requires detail::proved_k<detail::status_k::upward_neg_k, T, K>
static KAIRN_FORCEINLINE Interval<T, K> operator-(const Interval<T, K>& x) noexcept {
    return detail::neg_k(x);
}
/// X = X + Y. Rounds.
template <class T, int K>
    requires detail::proved_k<detail::status_k::upward_add_k, T, K>
static KAIRN_FORCEINLINE Interval<T, K>& operator+=(Interval<T, K>& x, const Interval<T, K>& y) noexcept {
    return x = detail::add(x, y);
}
/// X = X - Y. Rounds.
template <class T, int K>
    requires detail::proved_k<detail::status_k::upward_sub_k, T, K>
static KAIRN_FORCEINLINE Interval<T, K>& operator-=(Interval<T, K>& x, const Interval<T, K>& y) noexcept {
    return x = detail::sub(x, y);
}
/// X = X * Y. Rounds.
template <class T, int K>
    requires detail::proved_k<detail::status_k::upward_mul_k, T, K>
static KAIRN_FORCEINLINE Interval<T, K>& operator*=(Interval<T, K>& x, const Interval<T, K>& y) noexcept {
    return x = detail::mul(x, y);
}
/// X = X + t. Rounds.
template <class T, int K>
    requires detail::proved_k<detail::status_k::upward_add_num_k, T, K>
static KAIRN_FORCEINLINE Interval<T, K>& operator+=(Interval<T, K>& x, std::type_identity_t<T> t) noexcept {
    return x = detail::add(x, t);
}
/// X = X - t: X + (-t). Rounds.
template <class T, int K>
    requires detail::proved_k<detail::status_k::upward_add_num_k, T, K>
static KAIRN_FORCEINLINE Interval<T, K>& operator-=(Interval<T, K>& x, std::type_identity_t<T> t) noexcept {
    return x = detail::sub(x, t);
}
/// X = X * t. Rounds.
template <class T, int K>
    requires detail::proved_k<detail::status_k::upward_mul_num_k, T, K>
static KAIRN_FORCEINLINE Interval<T, K>& operator*=(Interval<T, K>& x, std::type_identity_t<T> t) noexcept {
    return x = detail::mul(x, t);
}

/// X + Y, X + t and t + X with a marked operand: the same operation as without the marker.
template <class X, class Y>
    requires detail::marked_pair_k<X, Y>
static KAIRN_FORCEINLINE auto operator+(const X& x, const Y& y) noexcept
    -> decltype(detail::add(::kairn::detail::unmark(x), ::kairn::detail::unmark(y))) {
    return detail::add(::kairn::detail::unmark(x), ::kairn::detail::unmark(y));
}
/// X - Y, X - t and t - X with a marked operand.
template <class X, class Y>
    requires detail::marked_pair_k<X, Y>
static KAIRN_FORCEINLINE auto operator-(const X& x, const Y& y) noexcept
    -> decltype(detail::sub(::kairn::detail::unmark(x), ::kairn::detail::unmark(y))) {
    return detail::sub(::kairn::detail::unmark(x), ::kairn::detail::unmark(y));
}
/// X * Y, X * t and t * X with a marked operand.
template <class X, class Y>
    requires detail::marked_pair_k<X, Y>
static KAIRN_FORCEINLINE auto operator*(const X& x, const Y& y) noexcept
    -> decltype(detail::mul(::kairn::detail::unmark(x), ::kairn::detail::unmark(y))) {
    return detail::mul(::kairn::detail::unmark(x), ::kairn::detail::unmark(y));
}
/// -X with a marked operand. Exact.
template <class X>
    requires(::kairn::detail::marked<X> && detail::upward_k_interval<X>)
static KAIRN_FORCEINLINE auto operator-(const X& x) noexcept -> decltype(detail::neg_k(::kairn::detail::unmark(x))) {
    return detail::neg_k(::kairn::detail::unmark(x));
}
/// X = X + Y, or X + t, with a marked right operand.
template <class X, class Y>
    requires detail::marked_rhs_k<X, Y>
static KAIRN_FORCEINLINE auto operator+=(X& x, const Y& y) noexcept -> decltype(x = detail::add(x, ::kairn::detail::unmark(y))) {
    return x = detail::add(x, ::kairn::detail::unmark(y));
}
/// X = X - Y, or X - t, with a marked right operand.
template <class X, class Y>
    requires detail::marked_rhs_k<X, Y>
static KAIRN_FORCEINLINE auto operator-=(X& x, const Y& y) noexcept -> decltype(x = detail::sub(x, ::kairn::detail::unmark(y))) {
    return x = detail::sub(x, ::kairn::detail::unmark(y));
}
/// X = X * Y, or X * t, with a marked right operand.
template <class X, class Y>
    requires detail::marked_rhs_k<X, Y>
static KAIRN_FORCEINLINE auto operator*=(X& x, const Y& y) noexcept -> decltype(x = detail::mul(x, ::kairn::detail::unmark(y))) {
    return x = detail::mul(x, ::kairn::detail::unmark(y));
}

/// X^2 (upward_sqr_k): {x^2 : x in X}, tighter than X * X where X contains zero in its interior.
/// Rounds.
template <class T, int K>
    requires detail::proved_k<detail::status_k::upward_sqr_k, T, K>
static KAIRN_FORCEINLINE Interval<T, K> sqr(const Interval<T, K>& x) noexcept {
    return detail::sqr(x);
}
/// The same with a marked operand.
template <class T, int K>
    requires detail::generic_k<K>
static KAIRN_FORCEINLINE Interval<T, K> sqr(const ::kairn::Unverified<Interval<T, K>>& x) noexcept {
    return detail::sqr(x.value);
}
/// The width hi - lo rounded up to a number: the head of the upper bound of X - X (upward_sub_k),
/// at least the width; NaN for the empty set, +inf for a nonempty unbounded interval. Rounds.
template <class T, int K>
    requires detail::proved_k<detail::status_k::upward_sub_k, T, K>
static KAIRN_FORCEINLINE T width(const Interval<T, K>& x) noexcept {
    return detail::width(x);
}
/// The same with a marked operand.
template <class T, int K>
    requires detail::generic_k<K>
static KAIRN_FORCEINLINE T width(const ::kairn::Unverified<Interval<T, K>>& x) noexcept {
    return detail::width(x.value);
}
/// The radius (hi - lo) / 2 rounded up to a number: the head of the upper bound of (X - X) times 1/2
/// (upward_sub_k, upward_mul_num_k), at least the radius, with the width's cases. Rounds.
template <class T, int K>
    requires(detail::proved_k<detail::status_k::upward_sub_k, T, K> && detail::proved_k<detail::status_k::upward_mul_num_k, T, K>)
static KAIRN_FORCEINLINE T radius(const Interval<T, K>& x) noexcept {
    return detail::radius(x);
}
/// The same with a marked operand.
template <class T, int K>
    requires detail::generic_k<K>
static KAIRN_FORCEINLINE T radius(const ::kairn::Unverified<Interval<T, K>>& x) noexcept {
    return detail::radius(x.value);
}
/// The round-up interval of K limbs of the default kairn::Interval<T, 2> X, T float or double, K = 3
/// or K >= 5, under the mode upward (inside a Scope), called with the limb count:
/// kairn::upward::from_interval<K>(x). The four-limb conversion (kernel upward_from_interval_4: each
/// bound peeled into an upper expansion, its head the bound rounded outward and each later limb the
/// rest rounded outward, within 16 u^4 of the bound under half the overflow threshold; a bound beyond
/// MAX infinite; the empty set the empty set), its first three limbs for K = 3 (the peeling of three
/// limbs) and zero limbs after it for K > 4. X must be canonical (checked when KAIRN_CHECKS is 1).
/// Rounds.
template <int K, class U>
    requires(detail::generic_k<K> && detail::default2<U> &&
             detail::proved<detail::status::upward_from_interval_4, typename detail::default2_of<U>::type>)
static KAIRN_FORCEINLINE Interval<typename detail::default2_of<U>::type, K> from_interval(const U& x) noexcept {
    return detail::from_interval_k<K>(x);
}
/// The same with a marked operand: kairn::upward::from_interval<K>(kairn::unverified(x)).
template <int K, class T>
    requires detail::generic_k<K>
static KAIRN_FORCEINLINE Interval<T, K> from_interval(const ::kairn::Unverified<::kairn::Interval<T, 2>>& x) noexcept {
    return detail::from_interval_k<K>(x.value);
}
/// The default kairn::Interval<T, 2> around X, UNDER ROUNDING TO NEAREST: outside every upward scope
/// (or inside a kairn::upward::NearestScope); X's first two limbs (an enclosure), then the two-limb
/// conversion (kernel upward_to_interval_2), the empty set (+inf, -inf) for the empty set. Its limbs
/// pass through a barrier, as at two and four limbs. Rounds to nearest.
template <class T, int K>
    requires(detail::generic_k<K> && detail::proved<detail::status::upward_to_interval_2, T>)
static KAIRN_FORCEINLINE ::kairn::Interval<T, 2> to_interval(const Interval<T, K>& x) noexcept {
    return detail::to_interval_k(x);
}
/// The same with a marked operand.
template <class T, int K>
    requires detail::generic_k<K>
static KAIRN_FORCEINLINE ::kairn::Interval<T, 2> to_interval(const ::kairn::Unverified<Interval<T, K>>& x) noexcept {
    return detail::to_interval_k(x.value);
}

// --- What K limbs do not have -----------------------------------------------------------------------

/// Not here: no kernel of K limbs divides.
template <class X, class Y>
    requires detail::any_upward_k<X, Y>
void operator/(const X&, const Y&) noexcept {
    static_assert(detail::no_kernel<X, Y>, "kairn::upward::Interval<T, K> has no division: no kernel of K limbs "
                                           "computes it (docs/concepts/upward.md)");
}
/// Not here: no kernel of K limbs divides.
template <class X, class Y>
    requires detail::any_upward_k<X, Y>
void operator/=(X&, const Y&) noexcept {
    static_assert(detail::no_kernel<X, Y>, "kairn::upward::Interval<T, K> has no division: no kernel of K limbs "
                                           "computes it (docs/concepts/upward.md)");
}
/// Not here: no kernel of K limbs computes a square root.
template <class X>
    requires detail::any_upward_k<X>
void sqrt(const X&) noexcept {
    static_assert(detail::no_kernel<X>, "kairn::upward::Interval<T, K> has no square root: no kernel of K limbs "
                                        "computes it (docs/concepts/upward.md)");
}
#define KAIRN_DETAIL_UPWARD_K_MISSING(NAME, WHAT)                                                              \
    template <class... X>                                                                                      \
        requires detail::any_upward_k<X...>                                                                    \
    void NAME(const X&...) noexcept {                                                                          \
        static_assert(detail::no_kernel<X...>, "kairn::upward::Interval<T, K> has no " WHAT ": no kernel of K " \
                                               "limbs computes it (docs/concepts/upward.md)");                 \
    }
KAIRN_DETAIL_UPWARD_K_MISSING(less, "comparison less()")
KAIRN_DETAIL_UPWARD_K_MISSING(less_equal, "comparison less_equal()")
KAIRN_DETAIL_UPWARD_K_MISSING(greater, "comparison greater()")
KAIRN_DETAIL_UPWARD_K_MISSING(greater_equal, "comparison greater_equal()")
KAIRN_DETAIL_UPWARD_K_MISSING(equal, "comparison equal()")
KAIRN_DETAIL_UPWARD_K_MISSING(not_equal, "comparison not_equal()")
KAIRN_DETAIL_UPWARD_K_MISSING(member, "membership member()")
namespace ieee1788 {
KAIRN_DETAIL_UPWARD_K_MISSING(equal, "relation ieee1788::equal()")
KAIRN_DETAIL_UPWARD_K_MISSING(subset, "relation ieee1788::subset()")
KAIRN_DETAIL_UPWARD_K_MISSING(interior, "relation ieee1788::interior()")
KAIRN_DETAIL_UPWARD_K_MISSING(disjoint, "relation ieee1788::disjoint()")
}  // namespace ieee1788
#undef KAIRN_DETAIL_UPWARD_K_MISSING

// --- Values that cross a scope's boundary, the functions on arrays ---------------------------------

namespace detail {
// Whether the view written z and the view read x are the same view (in place) or apart.
template <class T, int K>
    requires generic_k<K>
KAIRN_FORCEINLINE bool apart_or_same(const View<T, K>& z, const View<const T, K>& x, std::size_t n) noexcept {
    bool same = true;
    for (int i = 0; i < K; ++i) same = same && z.u[i] == x.u[i] && z.n[i] == x.n[i];
    if (same) return true;
    const std::size_t b = n * sizeof(T);
    for (int i = 0; i < K; ++i)
        for (int j = 0; j < K; ++j)
            if (overlap(z.u[i], x.u[j], b) || overlap(z.u[i], x.n[j], b) || overlap(z.n[i], x.u[j], b) ||
                overlap(z.n[i], x.n[j], b))
                return false;
    return true;
}
// Whether the 2K arrays written are apart from each other.
template <class T, int K>
    requires generic_k<K>
KAIRN_FORCEINLINE bool written_apart(const View<T, K>& z, std::size_t n) noexcept {
    const std::size_t b = n * sizeof(T);
    T* zs[2 * K];
    for (int i = 0; i < K; ++i) {
        zs[i] = z.u[i];
        zs[K + i] = z.n[i];
    }
    for (int i = 0; i < 2 * K; ++i)
        for (int j = i + 1; j < 2 * K; ++j)
            if (overlap(zs[i], zs[j], b)) return false;
    return true;
}
template <class T, int K>
    requires generic_k<K>
KAIRN_FORCEINLINE bool elements_canonical(const View<const T, K>& x, std::size_t n) noexcept {
    bool ok = true;
    for (std::size_t k = 0; k < n; ++k) {
        T u[K], v[K];
        for (int i = 0; i < K; ++i) {
            u[i] = x.u[i][k];
            v[i] = x.n[i][k];
        }
        ok = ok && canonical_k<K>(static_cast<const T*>(u), static_cast<const T*>(v));
    }
    return ok;
}
// The checks of a function on arrays, in a checked build, inside its scope, as for one, two and four
// limbs.
template <class T, int K>
    requires generic_k<K>
KAIRN_FORCEINLINE std::size_t checked_length(const View<T, K>& z, const View<const T, K>& x,
                                             const View<const T, K>& y) noexcept {
    std::size_t n = z.size;
#if KAIRN_CHECKS
    if (x.size != n || y.size != n) {
        n = x.size < n ? x.size : n;
        if (y.size < n) n = y.size;
        report_lengths();
    }
    if (!written_apart(z, n) || !apart_or_same(z, x, n) || !apart_or_same(z, y, n)) report_overlap();
    if (!elements_canonical(x, n) || !elements_canonical(y, n)) report_element_k();
#else
    (void)x;
    (void)y;
#endif
    return n;
}

/// @cond
namespace {
// The functions on arrays without their markers and constraints: each holds the register-only scope
// for its call, as for one, two and four limbs, and runs the operator's generic kernel on each
// element in turn (no array form: the per-element loop).
template <class T, int K>
KAIRN_FORCEINLINE gstate<T, K> element_k(const View<const T, K>& x, std::size_t k) noexcept {
    gstate<T, K> r;
    for (std::size_t i = 0; i < std::size_t(K); ++i) r[i] = gmake<T>(x.u[i][k], x.n[i][k]);
    return r;
}
template <class T, int K>
KAIRN_FORCEINLINE void store_k(const View<T, K>& z, std::size_t k, const std::type_identity_t<gstate<T, K>>& r) noexcept {
    for (std::size_t i = 0; i < std::size_t(K); ++i) {
        z.u[i][k] = gupper<T>(r[i]);
        z.n[i][k] = gnlower<T>(r[i]);
    }
}
#define KAIRN_DETAIL_UPWARD_K_ARRAYS(NAME, KERNEL)                                                     \
    template <class T, int K>                                                                        \
    inline void NAME(View<T, K> z, View<const T, K> x, View<const T, K> y) noexcept {                \
        RegisterScope scope;                                                                         \
        const std::size_t n = checked_length(z, x, y);                                               \
        for (std::size_t k = 0; k < n; ++k)                                                          \
            store_k(z, k, kernels_k<T, K>::KERNEL(element_k(x, k), element_k(y, k)));                 \
    }
KAIRN_DETAIL_UPWARD_K_ARRAYS(arrays_add_k, add)
KAIRN_DETAIL_UPWARD_K_ARRAYS(arrays_sub_k, sub)
KAIRN_DETAIL_UPWARD_K_ARRAYS(arrays_mul_k, mul)
#undef KAIRN_DETAIL_UPWARD_K_ARRAYS
}  // namespace
/// @endcond
}  // namespace detail

namespace {

/// X after a barrier on its registers (the pin of the most recent scope), for a value that crosses a
/// scope's boundary into code that has no barrier; the same bits. Internal linkage.
template <class T, int K>
    requires detail::generic_k<K>
KAIRN_FORCEINLINE Interval<T, K> pass(const Interval<T, K>& x) noexcept {
    detail::gstate<T, K> z = detail::access_k::get(x);
    for (std::size_t i = 0; i < std::size_t(K); ++i) detail::pin_gpair<T>(z[i]);
    return detail::access_k::make<T, K>(z);
}

/// z = x + y, element by element (upward_add_k): the functions on arrays of K limbs, z = x + y,
/// x - y, x * y, element by element, on views of 2K plain arrays, as for one, two and four limbs
/// (kairn::upward::add of kairn/upward.hpp): each holds its own scope for the call (upward, the
/// register only), so a program may call it from code that rounds to nearest; the views have the
/// same length; for each view read, z has the same 2K arrays (in place) or arrays that overlap none
/// of them, and the 2K arrays of z do not overlap each other; every element read is canonical (each
/// checked when KAIRN_CHECKS is 1). Each element is the operator's result on it, bit for bit: the
/// same generic kernel, run on each element in turn (no form on arrays of its own). Internal
/// linkage; called by their qualified names (kairn::upward::add(z, x, y)). With a marked first input:
/// kairn::upward::add(z, kairn::unverified(x), y). No negation and no operation with a number on
/// arrays, as at four limbs.
template <class T, int K>
    requires(detail::generic_k<K> && detail::proved_k<detail::status_k::upward_add_k, std::remove_const_t<T>, K>)
inline void add(View<T, K> z, std::type_identity_t<View<const T, K>> x, std::type_identity_t<View<const T, K>> y) noexcept {
    static_assert(!std::is_const_v<T>, "kairn::upward: the view written is a View<T, K>, not View<const T, K>");
    detail::arrays_add_k(z, x, y);
}
/// The same with a marked first input.
template <class T, int K>
    requires detail::generic_k<K>
inline void add(View<T, K> z, const ::kairn::Unverified<View<const T, K>>& x, std::type_identity_t<View<const T, K>> y) noexcept {
    static_assert(!std::is_const_v<T>, "kairn::upward: the view written is a View<T, K>, not View<const T, K>");
    detail::arrays_add_k(z, x.value, y);
}
/// z = x - y, element by element (upward_sub_k), as kairn::upward::add.
template <class T, int K>
    requires(detail::generic_k<K> && detail::proved_k<detail::status_k::upward_sub_k, std::remove_const_t<T>, K>)
inline void sub(View<T, K> z, std::type_identity_t<View<const T, K>> x, std::type_identity_t<View<const T, K>> y) noexcept {
    static_assert(!std::is_const_v<T>, "kairn::upward: the view written is a View<T, K>, not View<const T, K>");
    detail::arrays_sub_k(z, x, y);
}
/// The same with a marked first input.
template <class T, int K>
    requires detail::generic_k<K>
inline void sub(View<T, K> z, const ::kairn::Unverified<View<const T, K>>& x, std::type_identity_t<View<const T, K>> y) noexcept {
    static_assert(!std::is_const_v<T>, "kairn::upward: the view written is a View<T, K>, not View<const T, K>");
    detail::arrays_sub_k(z, x.value, y);
}
/// z = x * y, element by element (upward_mul_k), as kairn::upward::add.
template <class T, int K>
    requires(detail::generic_k<K> && detail::proved_k<detail::status_k::upward_mul_k, std::remove_const_t<T>, K>)
inline void mul(View<T, K> z, std::type_identity_t<View<const T, K>> x, std::type_identity_t<View<const T, K>> y) noexcept {
    static_assert(!std::is_const_v<T>, "kairn::upward: the view written is a View<T, K>, not View<const T, K>");
    detail::arrays_mul_k(z, x, y);
}
/// The same with a marked first input.
template <class T, int K>
    requires detail::generic_k<K>
inline void mul(View<T, K> z, const ::kairn::Unverified<View<const T, K>>& x, std::type_identity_t<View<const T, K>> y) noexcept {
    static_assert(!std::is_const_v<T>, "kairn::upward: the view written is a View<T, K>, not View<const T, K>");
    detail::arrays_mul_k(z, x.value, y);
}
/// Not here: no function on arrays negates intervals of K limbs, as at four limbs.
template <class T, int K, class X>
    requires detail::generic_k<K>
inline void neg(View<T, K>, const X&) noexcept {
    static_assert(detail::no_kernel<X>, "kairn::upward: no function on arrays negates intervals of K limbs "
                                        "(docs/concepts/upward.md)");
}
/// Not here: no function on arrays adds a number to intervals of K limbs, as at four limbs.
template <class T, int K, class X>
    requires detail::generic_k<K>
inline void add(View<T, K>, const X&, std::type_identity_t<T>) noexcept {
    static_assert(detail::no_kernel<X>, "kairn::upward: no function on arrays adds a number to intervals of K limbs "
                                        "(docs/concepts/upward.md)");
}
/// Not here: no function on arrays multiplies intervals of K limbs by a number, as at four limbs.
template <class T, int K, class X>
    requires detail::generic_k<K>
inline void mul(View<T, K>, const X&, std::type_identity_t<T>) noexcept {
    static_assert(detail::no_kernel<X>, "kairn::upward: no function on arrays multiplies intervals of K limbs by a "
                                        "number (docs/concepts/upward.md)");
}

}  // namespace

// --- The self-check -------------------------------------------------------------------------------
//
// The probes of the generic kernels, which self_test() of kairn/upward.hpp runs after those of one,
// two and four limbs in a file that includes this header (its partial specialization of
// detail::selftest_limbs, under K = 3, in the same unnamed namespace): (1) each kernel at K = 3 and
// K = 5, for double then float, against the generator's interpreter on fixed operands read through
// volatile objects, then written as literals (include/kairn/gen/upward_generic.hpp, its section of the
// self-check), inside an upward scope; (2) at K = 3 and K = 5, a sum and a product before a scope and
// inside it, and a product used only after its scope, in this function and in a function of its own,
// against the same operation in a function of its own on operands read through volatile objects;
// (3) each function on arrays at K = 3 and K = 5, on a short array, against the operator on each
// element. (2) and (3) for double, then for float. K = 5 is the flattened copy of the kernels with GCC
// (KAIRN_UPWARD_FLATTEN_FROM).

namespace detail {
/// @cond
namespace {

template <class T, int K>
KAIRN_FORCEINLINE bool same_limbs_k(const T* a, const T* b) noexcept {
    for (int i = 0; i < 2 * K; ++i)
        if (!same_value(a[i], b[i])) return false;
    return true;
}
// The probes' operations on two points a and b by the generic kernel itself, in the caller's mode: 0
// the sum [a, a] + [b, b], 1 the product; the limbs in memory order.
template <class T, int K>
KAIRN_FORCEINLINE void kernel_op_k(int op, T a, T b, T* r) noexcept {
    const gstate<T, K> x = resize<K, T, 1>({gmake<T>(a, -a)}), y = resize<K, T, 1>({gmake<T>(b, -b)});
    const gstate<T, K> z = op == 0 ? kernels_k<T, K>::add(x, y) : kernels_k<T, K>::mul(x, y);
    for (int i = 0; i < K; ++i) {
        r[2 * i] = gupper<T>(z[i]);
        r[2 * i + 1] = gnlower<T>(z[i]);
    }
}
template <class T, int K>
KAIRN_DETAIL_NOINLINE inline void reference_k(int op, bool upward, T* r) noexcept {
    volatile T va = op == 0 ? T(1) : probe<T>::p, vb = op == 0 ? probe<T>::tiny : probe<T>::p;
    const T a = va, b = vb;
    if (!upward) return kernel_op_k<T, K>(op, a, b, r);
    Scope up;
    const Interval<T, K> x(::kairn::unverified(a)), y(::kairn::unverified(b));
    (op == 0 ? ::kairn::unverified(x) + y : ::kairn::unverified(x) * y).to_limbs(r);
}
template <class T, int K>
KAIRN_DETAIL_NOINLINE inline void merge_function_k(T a, T b, T* before, T* inside) noexcept {
    kernel_op_k<T, K>(1, a, b, before);
    Scope up;
    kernel_op_k<T, K>(1, a, b, inside);
}
template <class T, int K>
KAIRN_DETAIL_NOINLINE inline void sink_function_k(T a, T b, T* r) noexcept {
    Interval<T, K> z;
    {
        Scope up;
        z = ::kairn::unverified(Interval<T, K>(::kairn::unverified(a))) * Interval<T, K>(::kairn::unverified(b));
    }
    z.to_limbs(r);
}

template <class Tag>
struct selftest_limbs<3, Tag> {
    static bool run(::kairn::Status& s) noexcept {
        return kernels_ok(s) && moves_ok<double, 3>(s) && moves_ok<float, 3>(s) && moves_ok<double, 5>(s) &&
               moves_ok<float, 5>(s) && arrays_ok<double, 3>(s) && arrays_ok<float, 3>(s) && arrays_ok<double, 5>(s) &&
               arrays_ok<float, 5>(s);
    }

    // (1) The kernels against the interpreter, at K = 3 and 5, for double then float.
    static bool kernels_ok(::kairn::Status& s) noexcept {
        const char* label = nullptr;
        {
            Scope up;
            label = gk::selftest::run_volatile_k();
        }
        if (label)
            return fail(s, "a generic kernel of the round-up interval differs from the generator's interpreter, on "
                           "operands read from volatile objects", label);
        {
            Scope up;
            label = gk::selftest::run_literal_k();
        }
        if (label)
            return fail(s, "a generic kernel of the round-up interval differs from the generator's interpreter on "
                           "literal operands: the build computes them while it compiles, to nearest", label);
        return true;
    }

    // (2) The moves: the caller holds a NearestScope, so the mode is nearest outside the scopes here.
    template <class T, int K>
    static bool moves_ok(::kairn::Status& s) noexcept {
        volatile T vp = probe<T>::p, vone = 1, vtiny = probe<T>::tiny;
        const T p = vp, one = vone, tiny = vtiny;
        T sum_up[2 * K] = {}, product_up[2 * K] = {}, sum_near[2 * K] = {}, product_near[2 * K] = {};
        reference_k<T, K>(0, true, sum_up);
        reference_k<T, K>(1, true, product_up);
        reference_k<T, K>(0, false, sum_near);
        reference_k<T, K>(1, false, product_near);
        const bool five = K == 5;
        if (same_limbs_k<T, K>(sum_up, sum_near) || same_limbs_k<T, K>(product_up, product_near))
            return fail(s, "the probes of K limbs give the same limbs upward and to nearest: this build does not "
                           "honor the rounding mode",
                        name_of<T>(five ? "upward_add_k and upward_mul_k at K = 5 (double)"
                                        : "upward_add_k and upward_mul_k at K = 3 (double)",
                                   five ? "upward_add_k and upward_mul_k at K = 5 (float)"
                                        : "upward_add_k and upward_mul_k at K = 3 (float)"));
        const char* above = "an operation was merged with one before its scope, or moved above the scope's change of mode";
        const char* below = "an operation was moved below the end of its scope (computed after the restoring write)";
        {
            T sum_before[2 * K] = {}, sum_inside[2 * K] = {}, product_before[2 * K] = {}, product_inside[2 * K] = {};
            kernel_op_k<T, K>(0, one, tiny, sum_before);
            kernel_op_k<T, K>(1, p, p, product_before);
            {
                Scope up;
                const Interval<T, K> x(::kairn::unverified(one)), y(::kairn::unverified(tiny)), q(::kairn::unverified(p));
                (::kairn::unverified(x) + y).to_limbs(sum_inside);
                (::kairn::unverified(q) * q).to_limbs(product_inside);
            }
            if (!same_limbs_k<T, K>(sum_before, sum_near) || !same_limbs_k<T, K>(sum_inside, sum_up))
                return fail(s, above, name_of<T>("upward_add_k (double): operands in registers, before a scope and inside it",
                                                 "upward_add_k (float): operands in registers, before a scope and inside it"));
            if (!same_limbs_k<T, K>(product_before, product_near) || !same_limbs_k<T, K>(product_inside, product_up))
                return fail(s, above, name_of<T>("upward_mul_k (double): operands in registers, before a scope and inside it",
                                                 "upward_mul_k (float): operands in registers, before a scope and inside it"));
        }
        {
            T before[2 * K] = {}, inside[2 * K] = {};
            merge_function_k<T, K>(p, p, before, inside);
            if (!same_limbs_k<T, K>(before, product_near) || !same_limbs_k<T, K>(inside, product_up))
                return fail(s, above, name_of<T>("upward_mul_k (double): before a scope and inside it, in a function of its own",
                                                 "upward_mul_k (float): before a scope and inside it, in a function of its own"));
        }
        {
            Interval<T, K> z;
            {
                Scope up;
                z = ::kairn::unverified(Interval<T, K>(::kairn::unverified(p))) * Interval<T, K>(::kairn::unverified(p));
            }
            T r[2 * K] = {};
            z.to_limbs(r);
            if (!same_limbs_k<T, K>(r, product_up))
                return fail(s, below, name_of<T>("upward_mul_k (double): a product used only after its scope",
                                                 "upward_mul_k (float): a product used only after its scope"));
            sink_function_k<T, K>(p, p, r);
            if (!same_limbs_k<T, K>(r, product_up))
                return fail(s, below, name_of<T>("upward_mul_k (double): used only after its scope, in a function of its own",
                                                 "upward_mul_k (float): used only after its scope, in a function of its own"));
        }
        return true;
    }

    // (3) Each function on arrays, called where the mode is nearest so that its own scope sets it,
    // against the operator on each element in a Scope.
    template <class T, int K>
    static bool arrays_ok(::kairn::Status& s) noexcept {
        constexpr T inf = std::numeric_limits<T>::infinity();
        constexpr std::size_t n = 9;
        volatile T vtiny = probe<T>::tiny, vp = probe<T>::p;
        const T tiny = vtiny, p = vp;
        static constexpr T lo[n] = {1, -2, 0, 1, -inf, 1, -inf, -1, T(0.25)};
        static constexpr T hi[n] = {3, 3, 0, inf, inf, 0, -1, -1, T(0.5)};
        // x[k], y[k]: the limbs in memory order, k = 0 u0, 1 n0, 2 u1, 3 n1, ...
        T x[2 * K][n], y[2 * K][n];
        {
            Scope up;
            for (std::size_t i = 0; i < n; ++i) {
                T a[2 * K], b[2 * K];
                (::kairn::unverified(Interval<T, K>(::kairn::unverified(lo[i]), hi[i])) + (i % 2 ? tiny : T(0))).to_limbs(a);
                (::kairn::unverified(Interval<T, K>(::kairn::unverified(lo[n - 1 - i]), hi[n - 1 - i])) * p).to_limbs(b);
                for (int k = 0; k < 2 * K; ++k) {
                    x[k][i] = a[k];
                    y[k][i] = b[k];
                }
            }
        }
        std::array<const T*, K> xu, xn, yu, yn;
        for (std::size_t i = 0; i < std::size_t(K); ++i) {
            xu[i] = x[2 * i];
            xn[i] = x[2 * i + 1];
            yu[i] = y[2 * i];
            yn[i] = y[2 * i + 1];
        }
        const View<const T, K> vx(xu, xn, n), vy(yu, yn, n);
        T z[3][2 * K][n];
        for (int f = 0; f < 3; ++f) {
            std::array<T*, K> zu, zn;
            for (std::size_t i = 0; i < std::size_t(K); ++i) {
                zu[i] = z[f][2 * i];
                zn[i] = z[f][2 * i + 1];
            }
            const View<T, K> vz(zu, zn, n);
            if (f == 0) ::kairn::upward::add(vz, ::kairn::unverified(vx), vy);
            else if (f == 1) ::kairn::upward::sub(vz, ::kairn::unverified(vx), vy);
            else ::kairn::upward::mul(vz, ::kairn::unverified(vx), vy);
        }
        T want[3][n][2 * K];
        {
            Scope up;
            for (std::size_t i = 0; i < n; ++i) {
                T a[2 * K], b[2 * K];
                for (int k = 0; k < 2 * K; ++k) {
                    a[k] = x[k][i];
                    b[k] = y[k][i];
                }
                const Interval<T, K> xi = Interval<T, K>::from_limbs(a), yi = Interval<T, K>::from_limbs(b);
                (::kairn::unverified(xi) + yi).to_limbs(want[0][i]);
                (::kairn::unverified(xi) - yi).to_limbs(want[1][i]);
                (::kairn::unverified(xi) * yi).to_limbs(want[2][i]);
            }
        }
        const char* const names[3] = {
            name_of<T>("kairn::upward::add (K limbs, double)", "kairn::upward::add (K limbs, float)"),
            name_of<T>("kairn::upward::sub (K limbs, double)", "kairn::upward::sub (K limbs, float)"),
            name_of<T>("kairn::upward::mul (K limbs, double)", "kairn::upward::mul (K limbs, float)")};
        for (int f = 0; f < 3; ++f)
            for (std::size_t i = 0; i < n; ++i) {
                T got[2 * K];
                for (int k = 0; k < 2 * K; ++k) got[k] = z[f][k][i];
                if (!same_limbs_k<T, K>(got, want[f][i]))
                    return fail(s, "a function on arrays of K limbs differs from the same operation on each element",
                                names[f]);
            }
        return true;
    }
};

}  // namespace
/// @endcond
}  // namespace detail

}  // namespace kairn::upward
#if defined(__GNUC__) && !defined(__clang__)
#pragma GCC diagnostic pop
#endif
KAIRN_GEN_POP_WARNINGS
