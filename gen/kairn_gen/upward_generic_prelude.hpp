// The fixed part of the printed template: the policies of operations and the compile-time helpers
// of the description language (gen/kairn_gen/glang.py; the meaning of each construct in C++,
// experiments/upward-generic/GENERATOR.md). Copied verbatim by kairn-gen generic before the printed
// networks; not edited by hand in the printed file.
#pragma once

#include <array>
#include <bit>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <limits>
#include <tuple>
#include <type_traits>
#include <utility>

#if defined(__x86_64__)
#include <immintrin.h>
#elif defined(__aarch64__)
#include <arm_neon.h>
#endif

// GCC warns (-Wignored-attributes) that std::array<__m128d, N> drops the type's attribute
// may_alias in the template argument; no array here is read through another type, so the
// attribute is not needed. Popped at the end of the printed file.
#if defined(__GNUC__) && !defined(__clang__)
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wignored-attributes"
#endif

#define UGP_INLINE inline __attribute__((always_inline))
#define UGP_COLD __attribute__((noinline, cold))
#define UGP_LAMBDA __attribute__((always_inline))
// The value of a static (a nat, a static boolean): its type's, so that no object is read.
#define UGP_V(x) (std::remove_cvref_t<decltype(x)>::value)
// The length of a list (an array of values or a static list), from its type.
#define UGP_LEN(x) (::ugp::len_v<std::remove_cvref_t<decltype(x)>>)
// A function of the networks as a value (an argument of renorm, zipw).
#define UGP_FN(f) ([](auto&&... a) UGP_LAMBDA { return f(a...); })

// The barrier: an empty asm statement on a register, volatile (never removed, never merged, an
// order with the change of the rounding mode); on the inputs and outputs of the kernels and of the
// cold functions, and on each sign change that may reach a rounded operation: every neg, and every
// absolute value but those only compared (abs_bar; rule U4' of docs/developer/design/upward-k.md).
#if defined(__x86_64__)
#define UGP_BARRIER(v) __asm__ __volatile__("" : "+x"(v))
#define UGP_OPAQUE(v) __asm__("" : "+x"(v))
#elif defined(__aarch64__)
#define UGP_BARRIER(v) __asm__ __volatile__("" : "+w"(v))
#define UGP_OPAQUE(v) __asm__("" : "+w"(v))
#else
#define UGP_BARRIER(v) __asm__ __volatile__("" : "+m"(v))
#define UGP_OPAQUE(v) __asm__("" : "+m"(v))
#endif
// UGP_OPAQUE, on every product (mul_ru): an asm statement that is not volatile, so that the
// compiler cannot contract the product into a sum (rule U8) but may still merge two equal products
// and drop an unused one (the model computes some products twice: mterm in level and in eterm).

namespace ugp {

// --------------------------------------------------------------------------------------------
// The policies of operations on a pair V of the two lanes (lane 0 the upper bound's limb, lane 1
// the negated lower bound's) and its mask M; S the scalar. Each function is one operation of the
// IEEE model (the table of GENERATOR.md); every operation that rounds runs under the rounding mode
// upward (hardware) or rounds upward (emulated).

template <class S>
struct Two {
    S u, n;
};
struct Mask2 {
    bool u, n;
};

template <class T>
struct HardArith {
    using S = T;
    static UGP_INLINE T add(T a, T b) { return a + b; }
    static UGP_INLINE T sub(T a, T b) { return a - b; }
    static UGP_INLINE T mul(T a, T b) { return a * b; }
    static UGP_INLINE T fma(T a, T b, T c) { return __builtin_fma(a, b, c); }
    static UGP_INLINE T fms(T a, T b, T c) { return __builtin_fma(a, b, -c); }
    static UGP_INLINE T omega() { return std::numeric_limits<T>::max(); }
    static UGP_INLINE void barrier(T& v) { UGP_BARRIER(v); }
    static UGP_INLINE void opaque(T& v) { UGP_OPAQUE(v); }
};
template <>
UGP_INLINE float HardArith<float>::fma(float a, float b, float c) { return __builtin_fmaf(a, b, c); }
template <>
UGP_INLINE float HardArith<float>::fms(float a, float b, float c) { return __builtin_fmaf(a, b, -c); }

// Two numbers over a scalar arithmetic A (HardArith<T>, or an emulated format with the same
// functions): min_nl a < b ? a : b, max_nl a > b ? a : b, le0 a <= 0 (interp.py's forms sel, sel,
// cmp).
template <class A>
struct NumbersOps {
    using S = typename A::S;
    using V = Two<S>;
    using M = Mask2;
    static constexpr S inf_s = std::numeric_limits<S>::infinity();

    static UGP_INLINE V add(V a, V b) { return {A::add(a.u, b.u), A::add(a.n, b.n)}; }
    static UGP_INLINE V sub(V a, V b) { return {A::sub(a.u, b.u), A::sub(a.n, b.n)}; }
    static UGP_INLINE V mulo(V a, V b) {
        V r{A::mul(a.u, b.u), A::mul(a.n, b.n)};
        opaque(r);
        return r;
    }
    static UGP_INLINE V fma(V a, V b, V c) { return {A::fma(a.u, b.u, c.u), A::fma(a.n, b.n, c.n)}; }
    static UGP_INLINE V fms(V a, V b, V c) { return {A::fms(a.u, b.u, c.u), A::fms(a.n, b.n, c.n)}; }
    static UGP_INLINE S min1(S a, S b) { return a < b ? a : b; }
    static UGP_INLINE S max1(S a, S b) { return a > b ? a : b; }
    static UGP_INLINE V min(V a, V b) { return {min1(a.u, b.u), min1(a.n, b.n)}; }
    static UGP_INLINE V max(V a, V b) { return {max1(a.u, b.u), max1(a.n, b.n)}; }
    static UGP_INLINE S abs1(S a) { return std::bit_cast<S>(std::bit_cast<bits_t>(a) & ~sign_bit); }
    static UGP_INLINE V abs(V a) { return {abs1(a.u), abs1(a.n)}; }
    static UGP_INLINE V abs_bar(V a) {
        V r = abs(a);
        barrier(r);
        return r;
    }
    static UGP_INLINE V neg(V a) {
        V r{-a.u, -a.n};
        barrier(r);
        return r;
    }
    static UGP_INLINE M lt(V a, V b) { return {a.u < b.u, a.n < b.n}; }
    static UGP_INLINE M le(V a, V b) { return {a.u <= b.u, a.n <= b.n}; }
    static UGP_INLINE M eq(V a, V b) { return {a.u == b.u, a.n == b.n}; }
    static UGP_INLINE M le0(V a) { return {a.u <= S(0), a.n <= S(0)}; }
    static UGP_INLINE M unord(V a, V b) { return {a.u != a.u || b.u != b.u, a.n != a.n || b.n != b.n}; }
    static UGP_INLINE M and_(M a, M b) { return {a.u && b.u, a.n && b.n}; }
    static UGP_INLINE M or_(M a, M b) { return {a.u || b.u, a.n || b.n}; }
    static UGP_INLINE M not_(M a) { return {!a.u, !a.n}; }
    static UGP_INLINE M mtrue() { return {true, true}; }
    static UGP_INLINE M mfalse() { return {false, false}; }
    static UGP_INLINE V sel(M m, V a, V b) { return {m.u ? a.u : b.u, m.n ? a.n : b.n}; }
    static UGP_INLINE V swap(V a) { return {a.n, a.u}; }
    static UGP_INLINE V bcast0(V a) { return {a.u, a.u}; }
    static UGP_INLINE V bcast1(V a) { return {a.n, a.n}; }
    static UGP_INLINE V lanes01(V a, V b) { return {a.u, b.n}; }   // lane 0 of a, lane 1 of b
    static UGP_INLINE bool lane0(M m) { return m.u; }
    static UGP_INLINE bool all(M m) { return m.u & m.n; }
    static UGP_INLINE bool any(M m) { return m.u | m.n; }
    static UGP_INLINE V zero() { return {S(0), S(0)}; }
    static UGP_INLINE V inf() { return {inf_s, inf_s}; }
    static UGP_INLINE V cmax() { return {A::omega(), A::omega()}; }
    static UGP_INLINE V nan() { return {std::numeric_limits<S>::quiet_NaN(), std::numeric_limits<S>::quiet_NaN()}; }
    static UGP_INLINE V make(S u, S n) { return {u, n}; }
    static UGP_INLINE V splat(S s) { return {s, s}; }
    static UGP_INLINE void barrier(V& v) {
        A::barrier(v.u);
        A::barrier(v.n);
    }
    static UGP_INLINE void opaque(V& v) {
        if constexpr (requires(S& s) { A::opaque(s); }) {
            A::opaque(v.u);
            A::opaque(v.n);
        }
    }
    static UGP_INLINE void barrier_s(S& v) { A::barrier(v); }
    static UGP_INLINE S upper(V v) { return v.u; }
    static UGP_INLINE S nlower(V v) { return v.n; }

  private:
    using bits_t = std::conditional_t<sizeof(S) == 8, std::uint64_t, std::uint32_t>;
    static constexpr bits_t sign_bit = bits_t(1) << (8 * sizeof(S) - 1);
};

#if defined(__x86_64__) && defined(__FMA__)
// One SSE2 register of two doubles, with FMA: each operation as include/kairn/gen/upward4.hpp prints
// it in its form SSE2 (min_nl MINPD, max_nl MAXPD, le0 CMPLEPD with zero).
struct RegOps {
    using S = double;
    using V = __m128d;
    using M = __m128d;
    static UGP_INLINE V add(V a, V b) { return _mm_add_pd(a, b); }
    static UGP_INLINE V sub(V a, V b) { return _mm_sub_pd(a, b); }
    static UGP_INLINE V mulo(V a, V b) {
        V r = _mm_mul_pd(a, b);
        UGP_OPAQUE(r);
        return r;
    }
    static UGP_INLINE V fma(V a, V b, V c) { return _mm_fmadd_pd(a, b, c); }
    static UGP_INLINE V fms(V a, V b, V c) { return _mm_fmsub_pd(a, b, c); }
    static UGP_INLINE V min(V a, V b) { return _mm_min_pd(a, b); }
    static UGP_INLINE V max(V a, V b) { return _mm_max_pd(a, b); }
    static UGP_INLINE V abs(V a) { return _mm_andnot_pd(_mm_set1_pd(-0.0), a); }
    static UGP_INLINE V abs_bar(V a) {
        V r = abs(a);
        UGP_BARRIER(r);
        return r;
    }
    static UGP_INLINE V neg(V a) {
        V r = _mm_xor_pd(a, _mm_set1_pd(-0.0));
        UGP_BARRIER(r);
        return r;
    }
    static UGP_INLINE M lt(V a, V b) { return _mm_cmplt_pd(a, b); }
    static UGP_INLINE M le(V a, V b) { return _mm_cmple_pd(a, b); }
    static UGP_INLINE M eq(V a, V b) { return _mm_cmpeq_pd(a, b); }
    static UGP_INLINE M le0(V a) { return _mm_cmple_pd(a, _mm_setzero_pd()); }
    static UGP_INLINE M unord(V a, V b) { return _mm_cmpunord_pd(a, b); }
    static UGP_INLINE M and_(M a, M b) { return _mm_and_pd(a, b); }
    static UGP_INLINE M or_(M a, M b) { return _mm_or_pd(a, b); }
    static UGP_INLINE M not_(M a) { return _mm_xor_pd(a, _mm_castsi128_pd(_mm_set1_epi32(-1))); }
    static UGP_INLINE M mtrue() { return _mm_castsi128_pd(_mm_set1_epi32(-1)); }
    static UGP_INLINE M mfalse() { return _mm_setzero_pd(); }
    static UGP_INLINE V sel(M m, V a, V b) {
#if defined(__SSE4_1__) || defined(__AVX__)
        return _mm_blendv_pd(b, a, m);
#else
        return _mm_or_pd(_mm_and_pd(m, a), _mm_andnot_pd(m, b));
#endif
    }
    static UGP_INLINE V swap(V a) { return _mm_shuffle_pd(a, a, 1); }
    static UGP_INLINE V bcast0(V a) { return _mm_unpacklo_pd(a, a); }
    static UGP_INLINE V bcast1(V a) { return _mm_unpackhi_pd(a, a); }
    static UGP_INLINE V lanes01(V a, V b) { return _mm_move_sd(b, a); }
    static UGP_INLINE bool lane0(M m) { return (_mm_movemask_pd(m) & 1) != 0; }
    static UGP_INLINE bool all(M m) { return _mm_movemask_pd(m) == 3; }
    static UGP_INLINE bool any(M m) { return _mm_movemask_pd(m) != 0; }
    static UGP_INLINE V zero() { return _mm_setzero_pd(); }
    static UGP_INLINE V inf() { return _mm_set1_pd(std::numeric_limits<double>::infinity()); }
    static UGP_INLINE V cmax() { return _mm_set1_pd(std::numeric_limits<double>::max()); }
    static UGP_INLINE V nan() { return _mm_set1_pd(std::numeric_limits<double>::quiet_NaN()); }
    static UGP_INLINE V make(S u, S n) { return _mm_set_pd(n, u); }
    static UGP_INLINE V splat(S s) { return _mm_set1_pd(s); }
    static UGP_INLINE void barrier(V& v) { UGP_BARRIER(v); }
    static UGP_INLINE void barrier_s(S& v) { UGP_BARRIER(v); }
    static UGP_INLINE S upper(V v) { return _mm_cvtsd_f64(v); }
    static UGP_INLINE S nlower(V v) { return _mm_cvtsd_f64(_mm_unpackhi_pd(v, v)); }
};
#elif defined(__aarch64__)
// One NEON register of two doubles: each operation as include/kairn/gen/upward4.hpp prints it in its
// form NEON (min_nl FMINNM, max_nl FMAXNM, le0 a test of the bits as a signed integer).
struct RegOps {
    using S = double;
    using V = float64x2_t;
    using M = uint64x2_t;
    static UGP_INLINE uint64x2_t bits(V a) { return vreinterpretq_u64_f64(a); }
    static UGP_INLINE V add(V a, V b) { return vaddq_f64(a, b); }
    static UGP_INLINE V sub(V a, V b) { return vsubq_f64(a, b); }
    static UGP_INLINE V mulo(V a, V b) {
        V r = vmulq_f64(a, b);
        UGP_OPAQUE(r);
        return r;
    }
    static UGP_INLINE V fma(V a, V b, V c) { return vfmaq_f64(c, a, b); }
    static UGP_INLINE V fms(V a, V b, V c) { return vfmaq_f64(vnegq_f64(c), a, b); }
    static UGP_INLINE V min(V a, V b) { return vminnmq_f64(a, b); }
    static UGP_INLINE V max(V a, V b) { return vmaxnmq_f64(a, b); }
    static UGP_INLINE V abs(V a) { return vabsq_f64(a); }
    static UGP_INLINE V abs_bar(V a) {
        V r = abs(a);
        UGP_BARRIER(r);
        return r;
    }
    static UGP_INLINE V neg(V a) {
        V r = vnegq_f64(a);
        UGP_BARRIER(r);
        return r;
    }
    static UGP_INLINE M lt(V a, V b) { return vcltq_f64(a, b); }
    static UGP_INLINE M le(V a, V b) { return vcleq_f64(a, b); }
    static UGP_INLINE M eq(V a, V b) { return vceqq_f64(a, b); }
    static UGP_INLINE M le0(V a) { return vclezq_s64(vreinterpretq_s64_f64(a)); }
    static UGP_INLINE M is_nan(V a) {
        return vcgtq_u64(vandq_u64(bits(a), vdupq_n_u64(0x7fffffffffffffffu)), vdupq_n_u64(0x7ff0000000000000u));
    }
    static UGP_INLINE M unord(V a, V b) { return is_nan(vmaxq_f64(a, b)); }
    static UGP_INLINE M and_(M a, M b) { return vandq_u64(a, b); }
    static UGP_INLINE M or_(M a, M b) { return vorrq_u64(a, b); }
    static UGP_INLINE M not_(M a) { return vreinterpretq_u64_u32(vmvnq_u32(vreinterpretq_u32_u64(a))); }
    static UGP_INLINE M mtrue() { return vdupq_n_u64(~0ull); }
    static UGP_INLINE M mfalse() { return vdupq_n_u64(0); }
    static UGP_INLINE V sel(M m, V a, V b) { return vbslq_f64(m, a, b); }
    static UGP_INLINE V swap(V a) { return vextq_f64(a, a, 1); }
    static UGP_INLINE V bcast0(V a) { return vdupq_laneq_f64(a, 0); }
    static UGP_INLINE V bcast1(V a) { return vdupq_laneq_f64(a, 1); }
    static UGP_INLINE V lanes01(V a, V b) { return vcopyq_laneq_f64(a, 1, b, 1); }
    static UGP_INLINE bool lane0(M m) { return vgetq_lane_u64(m, 0) != 0; }
    static UGP_INLINE bool all(M m) { return vminvq_u32(vreinterpretq_u32_u64(m)) != 0; }
    static UGP_INLINE bool any(M m) { return vmaxvq_u32(vreinterpretq_u32_u64(m)) != 0; }
    static UGP_INLINE V zero() { return vdupq_n_f64(0.0); }
    static UGP_INLINE V inf() { return vdupq_n_f64(std::numeric_limits<double>::infinity()); }
    static UGP_INLINE V cmax() { return vdupq_n_f64(std::numeric_limits<double>::max()); }
    static UGP_INLINE V nan() { return vdupq_n_f64(std::numeric_limits<double>::quiet_NaN()); }
    static UGP_INLINE V make(S u, S n) { return vcombine_f64(vdup_n_f64(u), vdup_n_f64(n)); }
    static UGP_INLINE V splat(S s) { return vdupq_n_f64(s); }
    static UGP_INLINE void barrier(V& v) { UGP_BARRIER(v); }
    static UGP_INLINE void barrier_s(S& v) { UGP_BARRIER(v); }
    static UGP_INLINE S upper(V v) { return vgetq_lane_f64(v, 0); }
    static UGP_INLINE S nlower(V v) { return vgetq_lane_f64(v, 1); }
};
#endif

// --------------------------------------------------------------------------------------------
// The statics: a nat, a static boolean, a static list and a tuple are empty objects whose value
// is their type, so that a static is a constant expression wherever it is (UGP_V), captured or
// passed like any value; every operation on them is evaluated by the compiler.

template <int n>
struct nat {
    static constexpr int value = n;
};
template <bool b>
struct sbool {
    static constexpr bool value = b;
};
template <class... E>
struct slist {};

template <class A, class B>
struct T2 {
    A _0;
    B _1;
};
template <class A, class B>
T2(A, B) -> T2<A, B>;
template <class A, class B, class C>
struct T3 {
    A _0;
    B _1;
    C _2;
};
template <class A, class B, class C>
T3(A, B, C) -> T3<A, B, C>;

template <class L>
struct len_of;
template <class X, std::size_t N>
struct len_of<std::array<X, N>> {
    static constexpr int value = int(N);
};
template <class... E>
struct len_of<slist<E...>> {
    static constexpr int value = int(sizeof...(E));
};
template <class L>
inline constexpr int len_v = len_of<L>::value;

template <class T>
inline constexpr bool never = false;

// nat: S, Nat.pred, -, Nat.max, Nat.leb, Nat.ltb; &&, andb, orb, negb on static booleans.
template <int a>
UGP_INLINE constexpr auto succ(nat<a>) { return nat<a + 1>{}; }
template <int a>
UGP_INLINE constexpr auto pred(nat<a>) { return nat<(a > 0 ? a - 1 : 0)>{}; }
template <int a, int b>
UGP_INLINE constexpr auto sub(nat<a>, nat<b>) { return nat<(a > b ? a - b : 0)>{}; }
template <int a, int b>
UGP_INLINE constexpr auto nmax(nat<a>, nat<b>) { return nat<(a > b ? a : b)>{}; }
template <int a, int b>
UGP_INLINE constexpr auto leb(nat<a>, nat<b>) { return sbool<(a <= b)>{}; }
template <int a, int b>
UGP_INLINE constexpr auto ltb(nat<a>, nat<b>) { return sbool<(a < b)>{}; }
template <bool a, bool b>
UGP_INLINE constexpr auto sand(sbool<a>, sbool<b>) { return sbool<(a && b)>{}; }
template <bool a, bool b>
UGP_INLINE constexpr auto sor(sbool<a>, sbool<b>) { return sbool<(a || b)>{}; }
template <bool a>
UGP_INLINE constexpr auto snot(sbool<a>) { return sbool<!a>{}; }

template <class L>
UGP_INLINE constexpr auto len(const L&) { return nat<len_v<L>>{}; }

// --------------------------------------------------------------------------------------------
// Lists of values: std::array, every function a pack expansion over the indices (no loop is left
// to the compiler).

template <class X, std::size_t N>
UGP_INLINE std::array<X, N + 1> cons(const X& h, const std::array<X, N>& t) {
    return [&]<std::size_t... I>(std::index_sequence<I...>) UGP_LAMBDA { return std::array<X, N + 1>{h, t[I]...}; }(
        std::make_index_sequence<N>{});
}
template <class X, std::size_t N, std::size_t M>
UGP_INLINE std::array<X, N + M> cat(const std::array<X, N>& a, const std::array<X, M>& b) {
    return [&]<std::size_t... I, std::size_t... J>(std::index_sequence<I...>, std::index_sequence<J...>) UGP_LAMBDA {
        return std::array<X, N + M>{a[I]..., b[J]...};
    }(std::make_index_sequence<N>{}, std::make_index_sequence<M>{});
}
template <std::size_t off, class X, std::size_t N>
UGP_INLINE std::array<X, N - off> drop(const std::array<X, N>& a) {
    static_assert(off <= N);
    return [&]<std::size_t... I>(std::index_sequence<I...>) UGP_LAMBDA { return std::array<X, N - off>{a[off + I]...}; }(
        std::make_index_sequence<N - off>{});
}
template <class X, std::size_t N>
UGP_INLINE auto tl(const std::array<X, N>& a) {
    if constexpr (N == 0)
        return a;
    else
        return drop<1>(a);
}
template <class X, std::size_t N>
UGP_INLINE X hd(const X& d, const std::array<X, N>& a) {
    if constexpr (N == 0)
        return d;
    else
        return a[0];
}
template <int i, class X, std::size_t N>
UGP_INLINE X nth(nat<i>, const std::array<X, N>& a, const X& d) {
    if constexpr (i < int(N))
        return a[i];
    else
        return d;
}
template <class X, int n>
UGP_INLINE std::array<X, n> repeat(const X& x, nat<n>) {
    return [&]<std::size_t... I>(std::index_sequence<I...>) UGP_LAMBDA {
        return std::array<X, n>{((void)I, x)...};
    }(std::make_index_sequence<n>{});
}
template <class R, class F, class X, std::size_t N>
UGP_INLINE std::array<R, N> map(F&& f, const std::array<X, N>& a) {
    return [&]<std::size_t... I>(std::index_sequence<I...>) UGP_LAMBDA { return std::array<R, N>{f(a[I])...}; }(
        std::make_index_sequence<N>{});
}
template <class F, class X, std::size_t N, class A>
UGP_INLINE A fold(F&& f, const std::array<X, N>& a, A acc) {
    [&]<std::size_t... I>(std::index_sequence<I...>) UGP_LAMBDA { ((acc = f(acc, a[I])), ...); }(
        std::make_index_sequence<N>{});
    return acc;
}
template <class X, std::size_t N, class Y, std::size_t M>
UGP_INLINE auto combine(const std::array<X, N>& a, const std::array<Y, M>& b) {
    constexpr std::size_t L = N < M ? N : M;
    return [&]<std::size_t... I>(std::index_sequence<I...>) UGP_LAMBDA {
        return std::array<T2<X, Y>, L>{T2<X, Y>{a[I], b[I]}...};
    }(std::make_index_sequence<L>{});
}
template <class A, class B>
UGP_INLINE A fst(const T2<A, B>& p) { return p._0; }
template <class A, class B>
UGP_INLINE B snd(const T2<A, B>& p) { return p._1; }

// --------------------------------------------------------------------------------------------
// Static lists (of nats and of tuples of nats): types.

template <class H, class... E>
UGP_INLINE constexpr auto scons(H, slist<E...>) { return slist<H, E...>{}; }
template <class... A, class... B>
UGP_INLINE constexpr auto scat(slist<A...>, slist<B...>) { return slist<A..., B...>{}; }
UGP_INLINE constexpr auto scat_all() { return slist<>{}; }
template <class L, class... R>
UGP_INLINE constexpr auto scat_all(L l, R... r) { return scat(l, scat_all(r...)); }
template <class... E>
UGP_INLINE constexpr auto slist_of(E...) { return slist<E...>{}; }
template <std::size_t off, class... E>
UGP_INLINE constexpr auto sat(slist<E...>) {
    return std::tuple_element_t<off, std::tuple<E...>>{};
}
template <std::size_t off, class... E>
UGP_INLINE constexpr auto sdrop(slist<E...> l) {
    if constexpr (off == 0)
        return l;
    else
        return []<class H, class... T>(slist<H, T...>) { return sdrop<off - 1>(slist<T...>{}); }(l);
}
template <int a, int n>
UGP_INLINE constexpr auto seq(nat<a>, nat<n>) {
    return []<int... I>(std::integer_sequence<int, I...>) { return slist<nat<a + I>...>{}; }(
        std::make_integer_sequence<int, n>{});
}
UGP_INLINE constexpr auto srev(slist<>) { return slist<>{}; }
template <class H, class... T>
UGP_INLINE constexpr auto srev(slist<H, T...>) { return scat(srev(slist<T...>{}), slist<H>{}); }
template <class F, class... E>
UGP_INLINE auto sflat_map(F&& f, slist<E...>) { return scat_all(f(E{})...); }
template <class F, class... E>
UGP_INLINE auto smap_s(F&& f, slist<E...>) { return slist<decltype(f(E{}))...>{}; }
template <class R, class F, class... E>
UGP_INLINE std::array<R, sizeof...(E)> smap_v(F&& f, slist<E...>) { return std::array<R, sizeof...(E)>{f(E{})...}; }
template <class F, class... E, class A>
UGP_INLINE A sfold(F&& f, slist<E...>, A acc) {
    ((acc = f(acc, E{})), ...);
    return acc;
}
template <class... E>
UGP_INLINE constexpr auto tl(slist<E...> l) {
    if constexpr (sizeof...(E) == 0)
        return l;
    else
        return sdrop<1>(l);
}

// --------------------------------------------------------------------------------------------
// Selects on a mask (both values computed: an if on a mask), on every type of value; the pairs of
// a Kernel (swap, bcast0, bcast1, mk) limb by limb; the barrier on every value of a type.

template <class Ops, class X>
UGP_INLINE X sel(const typename Ops::M& m, const X& a, const X& b) {
    if constexpr (std::is_same_v<X, typename Ops::V>) {
        return Ops::sel(m, a, b);
    } else if constexpr (requires { std::tuple_size<X>::value; } && !std::is_empty_v<X>) {
        return [&]<std::size_t... I>(std::index_sequence<I...>) UGP_LAMBDA {
            return X{sel<Ops>(m, a[I], b[I])...};
        }(std::make_index_sequence<std::tuple_size<X>::value>{});
    } else if constexpr (requires { a._2; }) {
        return X{sel<Ops>(m, a._0, b._0), sel<Ops>(m, a._1, b._1), sel<Ops>(m, a._2, b._2)};
    } else {
        return X{sel<Ops>(m, a._0, b._0), sel<Ops>(m, a._1, b._1)};
    }
}

template <class Ops, class X>
UGP_INLINE X lanewise(const X& a, auto&& f) {
    if constexpr (std::is_same_v<X, typename Ops::V>) {
        return f(a);
    } else {
        return [&]<std::size_t... I>(std::index_sequence<I...>) UGP_LAMBDA { return X{f(a[I])...}; }(
            std::make_index_sequence<std::tuple_size<X>::value>{});
    }
}
template <class Ops, class X>
UGP_INLINE X pswap(const X& a) {
    return lanewise<Ops>(a, [](typename Ops::V v) UGP_LAMBDA { return Ops::swap(v); });
}
template <class Ops, class X>
UGP_INLINE X pbcast0(const X& a) {
    return lanewise<Ops>(a, [](typename Ops::V v) UGP_LAMBDA { return Ops::bcast0(v); });
}
template <class Ops, class X>
UGP_INLINE X pbcast1(const X& a) {
    return lanewise<Ops>(a, [](typename Ops::V v) UGP_LAMBDA { return Ops::bcast1(v); });
}
template <class Ops, class X>
UGP_INLINE X pmk(const X& a, const X& b) {
    if constexpr (std::is_same_v<X, typename Ops::V>) {
        return Ops::lanes01(a, b);
    } else {
        return [&]<std::size_t... I>(std::index_sequence<I...>) UGP_LAMBDA {
            return X{Ops::lanes01(a[I], b[I])...};
        }(std::make_index_sequence<std::tuple_size<X>::value>{});
    }
}

template <class Ops, class X>
UGP_INLINE void bar(X& x) {
    if constexpr (std::is_same_v<X, typename Ops::V>) {
        Ops::barrier(x);
    } else if constexpr (std::is_empty_v<X> || std::is_same_v<X, bool>) {
    } else if constexpr (requires { std::tuple_size<X>::value; }) {
        [&]<std::size_t... I>(std::index_sequence<I...>) UGP_LAMBDA { (bar<Ops>(x[I]), ...); }(
            std::make_index_sequence<std::tuple_size<X>::value>{});
    } else if constexpr (requires { x._2; }) {
        bar<Ops>(x._0);
        bar<Ops>(x._1);
        bar<Ops>(x._2);
    } else if constexpr (requires { x._1; }) {
        bar<Ops>(x._0);
        bar<Ops>(x._1);
    }
}

}  // namespace ugp
