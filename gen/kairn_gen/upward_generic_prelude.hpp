// The fixed part of include/kairn/gen/upward_generic.hpp: the policies of operations and the
// compile-time helpers of the description language (gen/kairn_gen/glang.py; the meaning of each
// construct in C++, experiments/upward-generic/GENERATOR.md, "The trusted constructs"). Copied
// verbatim by gen/kairn_gen/upward_generic_cpp.py after the header's comment and before the printed
// networks; not edited by hand in the printed file. Everything that computes is in an unnamed
// namespace (internal linkage, as every shipped kernel that rounds: each file compiles its own, with
// its own options); the value types Two and Mask2 are not, so that an interval of external linkage
// may hold them.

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

// Inlining: every call in a kernel (Kernels<Ops, K>) and in a cold function is inlined into it,
// recursively; the cold functions are never inlined. The networks are printed twice, the same
// bodies: Net, every function and lambda forced inline (KAIRN_DETAIL_UG_INLINE,
// KAIRN_DETAIL_UG_LAMBDA), the kernels too; NetF, the functions plain inline (KAIRN_DETAIL_UG_NET_F)
// and the kernels that round (KernelsF) and the cold functions flattening every call in them
// (KAIRN_DETAIL_UG_ENTRY_F, KAIRN_DETAIL_UG_COLD_F). Kernels<Ops, K> takes the second from
// K = KAIRN_UPWARD_FLATTEN_FROM (5 with GCC; a test may set it, the same in every file of the
// program). Forced inline, GCC 13 expands and optimizes each intermediate instantiation of the
// recursions bottom up: minutes at K = 8 (GENERATOR.md, "Compile time"), where flatten expands each
// kernel once; but at K <= 4 its flattened code is slower. A function cannot both flatten and be
// forced inline (GCC skips the flattening of an always_inline function): with the second copy a
// kernel that rounds is a call. Clang's flatten does not reach the calls of what it inlines, and
// Clang compiles the forced copy at every K in seconds: it never takes the second (1000). The same
// operations in the same order either way.
#define KAIRN_DETAIL_UG_INLINE inline __attribute__((always_inline))
#define KAIRN_DETAIL_UG_LAMBDA __attribute__((always_inline))
#define KAIRN_DETAIL_UG_COLD __attribute__((noinline, cold))
#if defined(__clang__)
#define KAIRN_DETAIL_UG_NET_F KAIRN_DETAIL_UG_INLINE
#define KAIRN_DETAIL_UG_ENTRY_F KAIRN_DETAIL_UG_INLINE
#define KAIRN_DETAIL_UG_COLD_F KAIRN_DETAIL_UG_COLD
#ifndef KAIRN_UPWARD_FLATTEN_FROM
#define KAIRN_UPWARD_FLATTEN_FROM 1000
#endif
#else
#define KAIRN_DETAIL_UG_NET_F inline
#define KAIRN_DETAIL_UG_ENTRY_F inline __attribute__((flatten))
#define KAIRN_DETAIL_UG_COLD_F __attribute__((noinline, cold, flatten))
#ifndef KAIRN_UPWARD_FLATTEN_FROM
#define KAIRN_UPWARD_FLATTEN_FROM 5
#endif
#endif
// The value of a static (a nat, a static boolean): its type's, so that no object is read.
#define KAIRN_DETAIL_UG_V(x) (std::remove_cvref_t<decltype(x)>::value)
// The length of a list (an array of values or a static list), from its type.
#define KAIRN_DETAIL_UG_LEN(x) (::kairn::gen::upward_generic::len_v<std::remove_cvref_t<decltype(x)>>)
// A function of the networks as a value (an argument of renorm, zipw).
#define KAIRN_DETAIL_UG_FN(f) ([](auto&&... a) KAIRN_DETAIL_UG_LAMBDA { return f(a...); })

// The barriers. KAIRN_DETAIL_UPWARD_BARRIER, kairn/upward.hpp's (on GCC and Clang an empty volatile
// asm statement on a register: never removed, never merged, ordered with the change of the rounding
// mode), on the inputs and outputs of the kernels and of the cold functions, and on each sign change
// that may reach a rounded operation: every neg, and every absolute value but those only compared
// (abs_bar; rule U4' of docs/developer/design/upward-k.md). KAIRN_DETAIL_UG_OPAQUE, on every product
// (mul_ru): an asm statement that is not volatile, so that the compiler cannot contract the product
// into a sum (rule U8) but may still merge two equal products and drop an unused one (the model
// computes some products twice: mterm in level and in eterm). The barrier stays on every product
// (step G4b, GENERATOR.md, "The product barrier": one rule, safe with every compiler).
#if defined(__x86_64__)
#define KAIRN_DETAIL_UG_OPAQUE(v) __asm__("" : "+x"(v))
#elif defined(__aarch64__)
#define KAIRN_DETAIL_UG_OPAQUE(v) __asm__("" : "+w"(v))
#else
#define KAIRN_DETAIL_UG_OPAQUE(v) __asm__("" : "+m"(v))
#endif

namespace kairn::gen::upward_generic {

// --------------------------------------------------------------------------------------------
// The policies of operations on a pair V of the two lanes (lane 0 the upper bound's limb, lane 1
// the negated lower bound's) and its mask M; S the scalar. Each function is one operation of the
// IEEE model (the table of GENERATOR.md); every operation that rounds runs under the rounding mode
// upward (hardware) or rounds upward (emulated). Two and Mask2, the values of the two-number form,
// have external linkage; the rest is in the unnamed namespace below.

template <class S>
struct Two {
    S u, n;
};
struct Mask2 {
    bool u, n;
};

namespace {

template <class T>
struct HardArith {
    using S = T;
    static KAIRN_DETAIL_UG_INLINE T add(T a, T b) { return a + b; }
    static KAIRN_DETAIL_UG_INLINE T sub(T a, T b) { return a - b; }
    static KAIRN_DETAIL_UG_INLINE T mul(T a, T b) { return a * b; }
    static KAIRN_DETAIL_UG_INLINE T fma(T a, T b, T c) { return __builtin_fma(a, b, c); }
    static KAIRN_DETAIL_UG_INLINE T fms(T a, T b, T c) { return __builtin_fma(a, b, -c); }
    static KAIRN_DETAIL_UG_INLINE T omega() { return std::numeric_limits<T>::max(); }
    static KAIRN_DETAIL_UG_INLINE void barrier(T& v) { KAIRN_DETAIL_UPWARD_BARRIER(v); }
    static KAIRN_DETAIL_UG_INLINE void opaque(T& v) { KAIRN_DETAIL_UG_OPAQUE(v); }
};
template <>
KAIRN_DETAIL_UG_INLINE float HardArith<float>::fma(float a, float b, float c) { return __builtin_fmaf(a, b, c); }
template <>
KAIRN_DETAIL_UG_INLINE float HardArith<float>::fms(float a, float b, float c) { return __builtin_fmaf(a, b, -c); }

// Two numbers over a scalar arithmetic A (HardArith<T>, or an emulated format with the same
// functions): min_nl a < b ? a : b, max_nl a > b ? a : b, le0 a <= 0 (interp.py's forms sel, sel,
// cmp).
template <class A>
struct NumbersOps {
    using S = typename A::S;
    using V = Two<S>;
    using M = Mask2;
    static constexpr S inf_s = std::numeric_limits<S>::infinity();

    static KAIRN_DETAIL_UG_INLINE V add(V a, V b) { return {A::add(a.u, b.u), A::add(a.n, b.n)}; }
    static KAIRN_DETAIL_UG_INLINE V sub(V a, V b) { return {A::sub(a.u, b.u), A::sub(a.n, b.n)}; }
    static KAIRN_DETAIL_UG_INLINE V mulo(V a, V b) {
        V r{A::mul(a.u, b.u), A::mul(a.n, b.n)};
        opaque(r);
        return r;
    }
    static KAIRN_DETAIL_UG_INLINE V fma(V a, V b, V c) { return {A::fma(a.u, b.u, c.u), A::fma(a.n, b.n, c.n)}; }
    static KAIRN_DETAIL_UG_INLINE V fms(V a, V b, V c) { return {A::fms(a.u, b.u, c.u), A::fms(a.n, b.n, c.n)}; }
    static KAIRN_DETAIL_UG_INLINE S min1(S a, S b) { return a < b ? a : b; }
    static KAIRN_DETAIL_UG_INLINE S max1(S a, S b) { return a > b ? a : b; }
    static KAIRN_DETAIL_UG_INLINE V min(V a, V b) { return {min1(a.u, b.u), min1(a.n, b.n)}; }
    static KAIRN_DETAIL_UG_INLINE V max(V a, V b) { return {max1(a.u, b.u), max1(a.n, b.n)}; }
    static KAIRN_DETAIL_UG_INLINE S abs1(S a) { return std::bit_cast<S>(std::bit_cast<bits_t>(a) & ~sign_bit); }
    static KAIRN_DETAIL_UG_INLINE V abs(V a) { return {abs1(a.u), abs1(a.n)}; }
    static KAIRN_DETAIL_UG_INLINE V abs_bar(V a) {
        V r = abs(a);
        barrier(r);
        return r;
    }
    static KAIRN_DETAIL_UG_INLINE V neg(V a) {
        V r{-a.u, -a.n};
        barrier(r);
        return r;
    }
    static KAIRN_DETAIL_UG_INLINE M lt(V a, V b) { return {a.u < b.u, a.n < b.n}; }
    static KAIRN_DETAIL_UG_INLINE M le(V a, V b) { return {a.u <= b.u, a.n <= b.n}; }
    static KAIRN_DETAIL_UG_INLINE M eq(V a, V b) { return {a.u == b.u, a.n == b.n}; }
    static KAIRN_DETAIL_UG_INLINE M le0(V a) { return {a.u <= S(0), a.n <= S(0)}; }
    static KAIRN_DETAIL_UG_INLINE M unord(V a, V b) { return {a.u != a.u || b.u != b.u, a.n != a.n || b.n != b.n}; }
    static KAIRN_DETAIL_UG_INLINE M and_(M a, M b) { return {a.u && b.u, a.n && b.n}; }
    static KAIRN_DETAIL_UG_INLINE M or_(M a, M b) { return {a.u || b.u, a.n || b.n}; }
    static KAIRN_DETAIL_UG_INLINE M not_(M a) { return {!a.u, !a.n}; }
    static KAIRN_DETAIL_UG_INLINE M mtrue() { return {true, true}; }
    static KAIRN_DETAIL_UG_INLINE M mfalse() { return {false, false}; }
    static KAIRN_DETAIL_UG_INLINE V sel(M m, V a, V b) { return {m.u ? a.u : b.u, m.n ? a.n : b.n}; }
    static KAIRN_DETAIL_UG_INLINE V swap(V a) { return {a.n, a.u}; }
    static KAIRN_DETAIL_UG_INLINE V bcast0(V a) { return {a.u, a.u}; }
    static KAIRN_DETAIL_UG_INLINE V bcast1(V a) { return {a.n, a.n}; }
    static KAIRN_DETAIL_UG_INLINE V lanes01(V a, V b) { return {a.u, b.n}; }   // lane 0 of a, lane 1 of b
    static KAIRN_DETAIL_UG_INLINE bool lane0(M m) { return m.u; }
    static KAIRN_DETAIL_UG_INLINE bool all(M m) { return m.u & m.n; }
    static KAIRN_DETAIL_UG_INLINE bool any(M m) { return m.u | m.n; }
    static KAIRN_DETAIL_UG_INLINE V zero() { return {S(0), S(0)}; }
    static KAIRN_DETAIL_UG_INLINE V inf() { return {inf_s, inf_s}; }
    static KAIRN_DETAIL_UG_INLINE V cmax() { return {A::omega(), A::omega()}; }
    static KAIRN_DETAIL_UG_INLINE V nan() { return {std::numeric_limits<S>::quiet_NaN(), std::numeric_limits<S>::quiet_NaN()}; }
    static KAIRN_DETAIL_UG_INLINE V make(S u, S n) { return {u, n}; }
    static KAIRN_DETAIL_UG_INLINE V splat(S s) { return {s, s}; }
    static KAIRN_DETAIL_UG_INLINE void barrier(V& v) {
        A::barrier(v.u);
        A::barrier(v.n);
    }
    static KAIRN_DETAIL_UG_INLINE void opaque(V& v) {
        if constexpr (requires(S& s) { A::opaque(s); }) {
            A::opaque(v.u);
            A::opaque(v.n);
        }
    }
    static KAIRN_DETAIL_UG_INLINE void barrier_s(S& v) { A::barrier(v); }
    static KAIRN_DETAIL_UG_INLINE S upper(V v) { return v.u; }
    static KAIRN_DETAIL_UG_INLINE S nlower(V v) { return v.n; }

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
    static KAIRN_DETAIL_UG_INLINE V add(V a, V b) { return _mm_add_pd(a, b); }
    static KAIRN_DETAIL_UG_INLINE V sub(V a, V b) { return _mm_sub_pd(a, b); }
    static KAIRN_DETAIL_UG_INLINE V mulo(V a, V b) {
        V r = _mm_mul_pd(a, b);
        KAIRN_DETAIL_UG_OPAQUE(r);
        return r;
    }
    static KAIRN_DETAIL_UG_INLINE V fma(V a, V b, V c) { return _mm_fmadd_pd(a, b, c); }
    static KAIRN_DETAIL_UG_INLINE V fms(V a, V b, V c) { return _mm_fmsub_pd(a, b, c); }
    static KAIRN_DETAIL_UG_INLINE V min(V a, V b) { return _mm_min_pd(a, b); }
    static KAIRN_DETAIL_UG_INLINE V max(V a, V b) { return _mm_max_pd(a, b); }
    static KAIRN_DETAIL_UG_INLINE V abs(V a) { return _mm_andnot_pd(_mm_set1_pd(-0.0), a); }
    static KAIRN_DETAIL_UG_INLINE V abs_bar(V a) {
        V r = abs(a);
        KAIRN_DETAIL_UPWARD_BARRIER(r);
        return r;
    }
    static KAIRN_DETAIL_UG_INLINE V neg(V a) {
        V r = _mm_xor_pd(a, _mm_set1_pd(-0.0));
        KAIRN_DETAIL_UPWARD_BARRIER(r);
        return r;
    }
    static KAIRN_DETAIL_UG_INLINE M lt(V a, V b) { return _mm_cmplt_pd(a, b); }
    static KAIRN_DETAIL_UG_INLINE M le(V a, V b) { return _mm_cmple_pd(a, b); }
    static KAIRN_DETAIL_UG_INLINE M eq(V a, V b) { return _mm_cmpeq_pd(a, b); }
    static KAIRN_DETAIL_UG_INLINE M le0(V a) { return _mm_cmple_pd(a, _mm_setzero_pd()); }
    static KAIRN_DETAIL_UG_INLINE M unord(V a, V b) { return _mm_cmpunord_pd(a, b); }
    static KAIRN_DETAIL_UG_INLINE M and_(M a, M b) { return _mm_and_pd(a, b); }
    static KAIRN_DETAIL_UG_INLINE M or_(M a, M b) { return _mm_or_pd(a, b); }
    static KAIRN_DETAIL_UG_INLINE M not_(M a) { return _mm_xor_pd(a, _mm_castsi128_pd(_mm_set1_epi32(-1))); }
    static KAIRN_DETAIL_UG_INLINE M mtrue() { return _mm_castsi128_pd(_mm_set1_epi32(-1)); }
    static KAIRN_DETAIL_UG_INLINE M mfalse() { return _mm_setzero_pd(); }
    static KAIRN_DETAIL_UG_INLINE V sel(M m, V a, V b) {
#if defined(__SSE4_1__) || defined(__AVX__)
        return _mm_blendv_pd(b, a, m);
#else
        return _mm_or_pd(_mm_and_pd(m, a), _mm_andnot_pd(m, b));
#endif
    }
    static KAIRN_DETAIL_UG_INLINE V swap(V a) { return _mm_shuffle_pd(a, a, 1); }
    static KAIRN_DETAIL_UG_INLINE V bcast0(V a) { return _mm_unpacklo_pd(a, a); }
    static KAIRN_DETAIL_UG_INLINE V bcast1(V a) { return _mm_unpackhi_pd(a, a); }
    static KAIRN_DETAIL_UG_INLINE V lanes01(V a, V b) { return _mm_move_sd(b, a); }
    static KAIRN_DETAIL_UG_INLINE bool lane0(M m) { return (_mm_movemask_pd(m) & 1) != 0; }
    static KAIRN_DETAIL_UG_INLINE bool all(M m) { return _mm_movemask_pd(m) == 3; }
    static KAIRN_DETAIL_UG_INLINE bool any(M m) { return _mm_movemask_pd(m) != 0; }
    static KAIRN_DETAIL_UG_INLINE V zero() { return _mm_setzero_pd(); }
    static KAIRN_DETAIL_UG_INLINE V inf() { return _mm_set1_pd(std::numeric_limits<double>::infinity()); }
    static KAIRN_DETAIL_UG_INLINE V cmax() { return _mm_set1_pd(std::numeric_limits<double>::max()); }
    static KAIRN_DETAIL_UG_INLINE V nan() { return _mm_set1_pd(std::numeric_limits<double>::quiet_NaN()); }
    static KAIRN_DETAIL_UG_INLINE V make(S u, S n) { return _mm_set_pd(n, u); }
    static KAIRN_DETAIL_UG_INLINE V splat(S s) { return _mm_set1_pd(s); }
    static KAIRN_DETAIL_UG_INLINE void barrier(V& v) { KAIRN_DETAIL_UPWARD_BARRIER(v); }
    static KAIRN_DETAIL_UG_INLINE void barrier_s(S& v) { KAIRN_DETAIL_UPWARD_BARRIER(v); }
    static KAIRN_DETAIL_UG_INLINE S upper(V v) { return _mm_cvtsd_f64(v); }
    static KAIRN_DETAIL_UG_INLINE S nlower(V v) { return _mm_cvtsd_f64(_mm_unpackhi_pd(v, v)); }
};

// One SSE register of floats, with FMA: the pair in lanes 0 and 1, as include/kairn/gen/upward4.hpp
// prints its float form SSE2 (MINPS, MAXPS, CMPLEPS with zero). Lanes 2 and 3 are +0 in every
// value: the constants, make and splat set them so, the operations keep them (+0 op +0 is +0 in the
// mode upward, the sign masks touch lanes 0 and 1 only, the shuffles keep lanes 2 and 3) and a
// select of two values that have them +0 has them +0 whatever its mask. A mask may have them set (a
// comparison of their zeros): only lanes 0 and 1 of a mask are read (lane0, all, any), and every
// select is a blend, never the OR of a mask's bits with a NaN (which would put NaNs there: the
// finding of the float kernels of two and four limbs, upward2_cpp.py, or_selects).
struct RegOpsF {
    using S = float;
    using V = __m128;
    using M = __m128;
    static KAIRN_DETAIL_UG_INLINE V add(V a, V b) { return _mm_add_ps(a, b); }
    static KAIRN_DETAIL_UG_INLINE V sub(V a, V b) { return _mm_sub_ps(a, b); }
    static KAIRN_DETAIL_UG_INLINE V mulo(V a, V b) {
        V r = _mm_mul_ps(a, b);
        KAIRN_DETAIL_UG_OPAQUE(r);
        return r;
    }
    static KAIRN_DETAIL_UG_INLINE V fma(V a, V b, V c) { return _mm_fmadd_ps(a, b, c); }
    static KAIRN_DETAIL_UG_INLINE V fms(V a, V b, V c) { return _mm_fmsub_ps(a, b, c); }
    static KAIRN_DETAIL_UG_INLINE V min(V a, V b) { return _mm_min_ps(a, b); }
    static KAIRN_DETAIL_UG_INLINE V max(V a, V b) { return _mm_max_ps(a, b); }
    static KAIRN_DETAIL_UG_INLINE V sign01() { return _mm_set_ps(0.0f, 0.0f, -0.0f, -0.0f); }
    static KAIRN_DETAIL_UG_INLINE V abs(V a) { return _mm_andnot_ps(sign01(), a); }
    static KAIRN_DETAIL_UG_INLINE V abs_bar(V a) {
        V r = abs(a);
        KAIRN_DETAIL_UPWARD_BARRIER(r);
        return r;
    }
    static KAIRN_DETAIL_UG_INLINE V neg(V a) {
        V r = _mm_xor_ps(a, sign01());
        KAIRN_DETAIL_UPWARD_BARRIER(r);
        return r;
    }
    static KAIRN_DETAIL_UG_INLINE M lt(V a, V b) { return _mm_cmplt_ps(a, b); }
    static KAIRN_DETAIL_UG_INLINE M le(V a, V b) { return _mm_cmple_ps(a, b); }
    static KAIRN_DETAIL_UG_INLINE M eq(V a, V b) { return _mm_cmpeq_ps(a, b); }
    static KAIRN_DETAIL_UG_INLINE M le0(V a) { return _mm_cmple_ps(a, _mm_setzero_ps()); }
    static KAIRN_DETAIL_UG_INLINE M unord(V a, V b) { return _mm_cmpunord_ps(a, b); }
    static KAIRN_DETAIL_UG_INLINE M and_(M a, M b) { return _mm_and_ps(a, b); }
    static KAIRN_DETAIL_UG_INLINE M or_(M a, M b) { return _mm_or_ps(a, b); }
    static KAIRN_DETAIL_UG_INLINE M not_(M a) { return _mm_xor_ps(a, _mm_castsi128_ps(_mm_set1_epi32(-1))); }
    static KAIRN_DETAIL_UG_INLINE M mtrue() { return _mm_castsi128_ps(_mm_set1_epi32(-1)); }
    static KAIRN_DETAIL_UG_INLINE M mfalse() { return _mm_setzero_ps(); }
    static KAIRN_DETAIL_UG_INLINE V sel(M m, V a, V b) {
#if defined(__SSE4_1__) || defined(__AVX__)
        return _mm_blendv_ps(b, a, m);
#else
        return _mm_or_ps(_mm_and_ps(m, a), _mm_andnot_ps(m, b));
#endif
    }
    static KAIRN_DETAIL_UG_INLINE V swap(V a) { return _mm_shuffle_ps(a, a, _MM_SHUFFLE(3, 2, 0, 1)); }
    static KAIRN_DETAIL_UG_INLINE V bcast0(V a) { return _mm_shuffle_ps(a, a, _MM_SHUFFLE(3, 2, 0, 0)); }
    static KAIRN_DETAIL_UG_INLINE V bcast1(V a) { return _mm_shuffle_ps(a, a, _MM_SHUFFLE(3, 2, 1, 1)); }
    static KAIRN_DETAIL_UG_INLINE V lanes01(V a, V b) { return _mm_move_ss(b, a); }
    static KAIRN_DETAIL_UG_INLINE bool lane0(M m) { return (_mm_movemask_ps(m) & 1) != 0; }
    static KAIRN_DETAIL_UG_INLINE bool all(M m) { return (_mm_movemask_ps(m) & 3) == 3; }
    static KAIRN_DETAIL_UG_INLINE bool any(M m) { return (_mm_movemask_ps(m) & 3) != 0; }
    static KAIRN_DETAIL_UG_INLINE V pair(S s) { return _mm_set_ps(0.0f, 0.0f, s, s); }
    static KAIRN_DETAIL_UG_INLINE V zero() { return _mm_setzero_ps(); }
    static KAIRN_DETAIL_UG_INLINE V inf() { return pair(std::numeric_limits<float>::infinity()); }
    static KAIRN_DETAIL_UG_INLINE V cmax() { return pair(std::numeric_limits<float>::max()); }
    static KAIRN_DETAIL_UG_INLINE V nan() { return pair(std::numeric_limits<float>::quiet_NaN()); }
    static KAIRN_DETAIL_UG_INLINE V make(S u, S n) { return _mm_set_ps(0.0f, 0.0f, n, u); }
    static KAIRN_DETAIL_UG_INLINE V splat(S s) { return pair(s); }
    static KAIRN_DETAIL_UG_INLINE void barrier(V& v) { KAIRN_DETAIL_UPWARD_BARRIER(v); }
    static KAIRN_DETAIL_UG_INLINE void barrier_s(S& v) { KAIRN_DETAIL_UPWARD_BARRIER(v); }
    static KAIRN_DETAIL_UG_INLINE S upper(V v) { return _mm_cvtss_f32(v); }
    static KAIRN_DETAIL_UG_INLINE S nlower(V v) { return _mm_cvtss_f32(_mm_shuffle_ps(v, v, _MM_SHUFFLE(1, 1, 1, 1))); }
};
#elif defined(__aarch64__)
// One NEON register of two doubles: each operation as include/kairn/gen/upward4.hpp prints it in its
// form NEON (min_nl FMINNM, max_nl FMAXNM, le0 a test of the bits as a signed integer).
struct RegOps {
    using S = double;
    using V = float64x2_t;
    using M = uint64x2_t;
    static KAIRN_DETAIL_UG_INLINE uint64x2_t bits(V a) { return vreinterpretq_u64_f64(a); }
    static KAIRN_DETAIL_UG_INLINE V add(V a, V b) { return vaddq_f64(a, b); }
    static KAIRN_DETAIL_UG_INLINE V sub(V a, V b) { return vsubq_f64(a, b); }
    static KAIRN_DETAIL_UG_INLINE V mulo(V a, V b) {
        V r = vmulq_f64(a, b);
        KAIRN_DETAIL_UG_OPAQUE(r);
        return r;
    }
    static KAIRN_DETAIL_UG_INLINE V fma(V a, V b, V c) { return vfmaq_f64(c, a, b); }
    static KAIRN_DETAIL_UG_INLINE V fms(V a, V b, V c) { return vfmaq_f64(vnegq_f64(c), a, b); }
    static KAIRN_DETAIL_UG_INLINE V min(V a, V b) { return vminnmq_f64(a, b); }
    static KAIRN_DETAIL_UG_INLINE V max(V a, V b) { return vmaxnmq_f64(a, b); }
    static KAIRN_DETAIL_UG_INLINE V abs(V a) { return vabsq_f64(a); }
    static KAIRN_DETAIL_UG_INLINE V abs_bar(V a) {
        V r = abs(a);
        KAIRN_DETAIL_UPWARD_BARRIER(r);
        return r;
    }
    static KAIRN_DETAIL_UG_INLINE V neg(V a) {
        V r = vnegq_f64(a);
        KAIRN_DETAIL_UPWARD_BARRIER(r);
        return r;
    }
    static KAIRN_DETAIL_UG_INLINE M lt(V a, V b) { return vcltq_f64(a, b); }
    static KAIRN_DETAIL_UG_INLINE M le(V a, V b) { return vcleq_f64(a, b); }
    static KAIRN_DETAIL_UG_INLINE M eq(V a, V b) { return vceqq_f64(a, b); }
    static KAIRN_DETAIL_UG_INLINE M le0(V a) { return vclezq_s64(vreinterpretq_s64_f64(a)); }
    static KAIRN_DETAIL_UG_INLINE M is_nan(V a) {
        return vcgtq_u64(vandq_u64(bits(a), vdupq_n_u64(0x7fffffffffffffffu)), vdupq_n_u64(0x7ff0000000000000u));
    }
    static KAIRN_DETAIL_UG_INLINE M unord(V a, V b) { return is_nan(vmaxq_f64(a, b)); }
    static KAIRN_DETAIL_UG_INLINE M and_(M a, M b) { return vandq_u64(a, b); }
    static KAIRN_DETAIL_UG_INLINE M or_(M a, M b) { return vorrq_u64(a, b); }
    static KAIRN_DETAIL_UG_INLINE M not_(M a) { return vreinterpretq_u64_u32(vmvnq_u32(vreinterpretq_u32_u64(a))); }
    static KAIRN_DETAIL_UG_INLINE M mtrue() { return vdupq_n_u64(~0ull); }
    static KAIRN_DETAIL_UG_INLINE M mfalse() { return vdupq_n_u64(0); }
    static KAIRN_DETAIL_UG_INLINE V sel(M m, V a, V b) { return vbslq_f64(m, a, b); }
    static KAIRN_DETAIL_UG_INLINE V swap(V a) { return vextq_f64(a, a, 1); }
    static KAIRN_DETAIL_UG_INLINE V bcast0(V a) { return vdupq_laneq_f64(a, 0); }
    static KAIRN_DETAIL_UG_INLINE V bcast1(V a) { return vdupq_laneq_f64(a, 1); }
    static KAIRN_DETAIL_UG_INLINE V lanes01(V a, V b) { return vcopyq_laneq_f64(a, 1, b, 1); }
    static KAIRN_DETAIL_UG_INLINE bool lane0(M m) { return vgetq_lane_u64(m, 0) != 0; }
    static KAIRN_DETAIL_UG_INLINE bool all(M m) { return vminvq_u32(vreinterpretq_u32_u64(m)) != 0; }
    static KAIRN_DETAIL_UG_INLINE bool any(M m) { return vmaxvq_u32(vreinterpretq_u32_u64(m)) != 0; }
    static KAIRN_DETAIL_UG_INLINE V zero() { return vdupq_n_f64(0.0); }
    static KAIRN_DETAIL_UG_INLINE V inf() { return vdupq_n_f64(std::numeric_limits<double>::infinity()); }
    static KAIRN_DETAIL_UG_INLINE V cmax() { return vdupq_n_f64(std::numeric_limits<double>::max()); }
    static KAIRN_DETAIL_UG_INLINE V nan() { return vdupq_n_f64(std::numeric_limits<double>::quiet_NaN()); }
    static KAIRN_DETAIL_UG_INLINE V make(S u, S n) { return vcombine_f64(vdup_n_f64(u), vdup_n_f64(n)); }
    static KAIRN_DETAIL_UG_INLINE V splat(S s) { return vdupq_n_f64(s); }
    static KAIRN_DETAIL_UG_INLINE void barrier(V& v) { KAIRN_DETAIL_UPWARD_BARRIER(v); }
    static KAIRN_DETAIL_UG_INLINE void barrier_s(S& v) { KAIRN_DETAIL_UPWARD_BARRIER(v); }
    static KAIRN_DETAIL_UG_INLINE S upper(V v) { return vgetq_lane_f64(v, 0); }
    static KAIRN_DETAIL_UG_INLINE S nlower(V v) { return vgetq_lane_f64(v, 1); }
};

// One NEON register of two floats (a D register): each operation as include/kairn/gen/upward4.hpp
// prints its float form NEON (min_nl FMINNM, max_nl FMAXNM, le0 a test of the bits as a signed
// integer). Every lane is the pair's: no lane to keep.
struct RegOpsF {
    using S = float;
    using V = float32x2_t;
    using M = uint32x2_t;
    static KAIRN_DETAIL_UG_INLINE uint32x2_t bits(V a) { return vreinterpret_u32_f32(a); }
    static KAIRN_DETAIL_UG_INLINE V add(V a, V b) { return vadd_f32(a, b); }
    static KAIRN_DETAIL_UG_INLINE V sub(V a, V b) { return vsub_f32(a, b); }
    static KAIRN_DETAIL_UG_INLINE V mulo(V a, V b) {
        V r = vmul_f32(a, b);
        KAIRN_DETAIL_UG_OPAQUE(r);
        return r;
    }
    static KAIRN_DETAIL_UG_INLINE V fma(V a, V b, V c) { return vfma_f32(c, a, b); }
    static KAIRN_DETAIL_UG_INLINE V fms(V a, V b, V c) { return vfma_f32(vneg_f32(c), a, b); }
    static KAIRN_DETAIL_UG_INLINE V min(V a, V b) { return vminnm_f32(a, b); }
    static KAIRN_DETAIL_UG_INLINE V max(V a, V b) { return vmaxnm_f32(a, b); }
    static KAIRN_DETAIL_UG_INLINE V abs(V a) { return vabs_f32(a); }
    static KAIRN_DETAIL_UG_INLINE V abs_bar(V a) {
        V r = abs(a);
        KAIRN_DETAIL_UPWARD_BARRIER(r);
        return r;
    }
    static KAIRN_DETAIL_UG_INLINE V neg(V a) {
        V r = vneg_f32(a);
        KAIRN_DETAIL_UPWARD_BARRIER(r);
        return r;
    }
    static KAIRN_DETAIL_UG_INLINE M lt(V a, V b) { return vclt_f32(a, b); }
    static KAIRN_DETAIL_UG_INLINE M le(V a, V b) { return vcle_f32(a, b); }
    static KAIRN_DETAIL_UG_INLINE M eq(V a, V b) { return vceq_f32(a, b); }
    static KAIRN_DETAIL_UG_INLINE M le0(V a) { return vclez_s32(vreinterpret_s32_f32(a)); }
    static KAIRN_DETAIL_UG_INLINE M is_nan(V a) { return vcgt_u32(vand_u32(bits(a), vdup_n_u32(0x7fffffffu)), vdup_n_u32(0x7f800000u)); }
    static KAIRN_DETAIL_UG_INLINE M unord(V a, V b) { return is_nan(vmax_f32(a, b)); }
    static KAIRN_DETAIL_UG_INLINE M and_(M a, M b) { return vand_u32(a, b); }
    static KAIRN_DETAIL_UG_INLINE M or_(M a, M b) { return vorr_u32(a, b); }
    static KAIRN_DETAIL_UG_INLINE M not_(M a) { return vmvn_u32(a); }
    static KAIRN_DETAIL_UG_INLINE M mtrue() { return vdup_n_u32(~0u); }
    static KAIRN_DETAIL_UG_INLINE M mfalse() { return vdup_n_u32(0); }
    static KAIRN_DETAIL_UG_INLINE V sel(M m, V a, V b) { return vbsl_f32(m, a, b); }
    static KAIRN_DETAIL_UG_INLINE V swap(V a) { return vrev64_f32(a); }
    static KAIRN_DETAIL_UG_INLINE V bcast0(V a) { return vdup_lane_f32(a, 0); }
    static KAIRN_DETAIL_UG_INLINE V bcast1(V a) { return vdup_lane_f32(a, 1); }
    static KAIRN_DETAIL_UG_INLINE V lanes01(V a, V b) { return vcopy_lane_f32(a, 1, b, 1); }
    static KAIRN_DETAIL_UG_INLINE bool lane0(M m) { return vget_lane_u32(m, 0) != 0; }
    static KAIRN_DETAIL_UG_INLINE bool all(M m) { return vminv_u32(m) != 0; }
    static KAIRN_DETAIL_UG_INLINE bool any(M m) { return vmaxv_u32(m) != 0; }
    static KAIRN_DETAIL_UG_INLINE V zero() { return vdup_n_f32(0.0f); }
    static KAIRN_DETAIL_UG_INLINE V inf() { return vdup_n_f32(std::numeric_limits<float>::infinity()); }
    static KAIRN_DETAIL_UG_INLINE V cmax() { return vdup_n_f32(std::numeric_limits<float>::max()); }
    static KAIRN_DETAIL_UG_INLINE V nan() { return vdup_n_f32(std::numeric_limits<float>::quiet_NaN()); }
    static KAIRN_DETAIL_UG_INLINE V make(S u, S n) { return vset_lane_f32(n, vdup_n_f32(u), 1); }
    static KAIRN_DETAIL_UG_INLINE V splat(S s) { return vdup_n_f32(s); }
    static KAIRN_DETAIL_UG_INLINE void barrier(V& v) { KAIRN_DETAIL_UPWARD_BARRIER(v); }
    static KAIRN_DETAIL_UG_INLINE void barrier_s(S& v) { KAIRN_DETAIL_UPWARD_BARRIER(v); }
    static KAIRN_DETAIL_UG_INLINE S upper(V v) { return vget_lane_f32(v, 0); }
    static KAIRN_DETAIL_UG_INLINE S nlower(V v) { return vget_lane_f32(v, 1); }
};
#endif

// --------------------------------------------------------------------------------------------
// The statics: a nat, a static boolean, a static list and a tuple are empty objects whose value
// is their type, so that a static is a constant expression wherever it is (KAIRN_DETAIL_UG_V), captured or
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

// The rest of a list in a match (drop): a view of the elements off.. of a list that outlives it,
// so that no array is copied (with a copy of each rest, GCC's scalar replacement of the arrays
// gives up on the chains of copies and keeps them in memory: step G4b). A view is never copied, so
// that it never outlives its list: it cannot be returned, passed by value or stored (a tuple and tl
// make it an array), and a view of a temporary array does not compile.
template <class X, std::size_t N>
struct view {
    using value_type = X;
    const X* p;
    KAIRN_DETAIL_UG_INLINE explicit view(const X* q) : p(q) {}
    view(const view&) = delete;
    view& operator=(const view&) = delete;
    KAIRN_DETAIL_UG_INLINE const X& operator[](std::size_t i) const { return p[i]; }
    KAIRN_DETAIL_UG_INLINE const X* data() const { return p; }
    KAIRN_DETAIL_UG_INLINE operator std::array<X, N>() const {
        return [&]<std::size_t... I>(std::index_sequence<I...>) KAIRN_DETAIL_UG_LAMBDA { return std::array<X, N>{p[I]...}; }(
            std::make_index_sequence<N>{});
    }
};
template <class A>
struct own_of {
    using type = A;
};
template <class X, std::size_t N>
struct own_of<view<X, N>> {
    using type = std::array<X, N>;
};
template <class A>
using own_t = typename own_of<A>::type;
template <class L>
inline constexpr bool is_list = false;
template <class X, std::size_t N>
inline constexpr bool is_list<std::array<X, N>> = true;
template <class X, std::size_t N>
inline constexpr bool is_list<view<X, N>> = true;

template <class A, class B>
struct T2 {
    A _0;
    B _1;
};
template <class A, class B>
T2(A, B) -> T2<own_t<A>, own_t<B>>;
template <class A, class B, class C>
struct T3 {
    A _0;
    B _1;
    C _2;
};
template <class A, class B, class C>
T3(A, B, C) -> T3<own_t<A>, own_t<B>, own_t<C>>;

template <class L>
struct len_of;
template <class X, std::size_t N>
struct len_of<std::array<X, N>> {
    static constexpr int value = int(N);
};
template <class X, std::size_t N>
struct len_of<view<X, N>> {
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
KAIRN_DETAIL_UG_INLINE constexpr auto succ(nat<a>) { return nat<a + 1>{}; }
template <int a>
KAIRN_DETAIL_UG_INLINE constexpr auto pred(nat<a>) { return nat<(a > 0 ? a - 1 : 0)>{}; }
template <int a, int b>
KAIRN_DETAIL_UG_INLINE constexpr auto sub(nat<a>, nat<b>) { return nat<(a > b ? a - b : 0)>{}; }
template <int a, int b>
KAIRN_DETAIL_UG_INLINE constexpr auto nmax(nat<a>, nat<b>) { return nat<(a > b ? a : b)>{}; }
template <int a, int b>
KAIRN_DETAIL_UG_INLINE constexpr auto leb(nat<a>, nat<b>) { return sbool<(a <= b)>{}; }
template <int a, int b>
KAIRN_DETAIL_UG_INLINE constexpr auto ltb(nat<a>, nat<b>) { return sbool<(a < b)>{}; }
template <bool a, bool b>
KAIRN_DETAIL_UG_INLINE constexpr auto sand(sbool<a>, sbool<b>) { return sbool<(a && b)>{}; }
template <bool a, bool b>
KAIRN_DETAIL_UG_INLINE constexpr auto sor(sbool<a>, sbool<b>) { return sbool<(a || b)>{}; }
template <bool a>
KAIRN_DETAIL_UG_INLINE constexpr auto snot(sbool<a>) { return sbool<!a>{}; }

template <class L>
KAIRN_DETAIL_UG_INLINE constexpr auto len(const L&) { return nat<len_v<L>>{}; }

// --------------------------------------------------------------------------------------------
// Lists of values: std::array, or a view of one (a match's rest); every function a pack expansion
// over the indices (no loop is left to the compiler).

template <class L>
    requires is_list<L>
KAIRN_DETAIL_UG_INLINE auto cons(const typename L::value_type& h, const L& t) {
    using X = typename L::value_type;
    constexpr std::size_t N = len_v<L>;
    return [&]<std::size_t... I>(std::index_sequence<I...>) KAIRN_DETAIL_UG_LAMBDA { return std::array<X, N + 1>{h, t[I]...}; }(
        std::make_index_sequence<N>{});
}
template <class A, class B>
    requires is_list<A> && is_list<B>
KAIRN_DETAIL_UG_INLINE auto cat(const A& a, const B& b) {
    using X = typename A::value_type;
    static_assert(std::is_same_v<X, typename B::value_type>);
    constexpr std::size_t N = len_v<A>, M = len_v<B>;
    return [&]<std::size_t... I, std::size_t... J>(std::index_sequence<I...>, std::index_sequence<J...>) KAIRN_DETAIL_UG_LAMBDA {
        return std::array<X, N + M>{a[I]..., b[J]...};
    }(std::make_index_sequence<N>{}, std::make_index_sequence<M>{});
}
template <std::size_t off, class L>
    requires is_list<L>
KAIRN_DETAIL_UG_INLINE auto drop(const L& a) {
    static_assert(off <= std::size_t(len_v<L>));
    return view<typename L::value_type, len_v<L> - off>(a.data() + off);
}
template <std::size_t off, class X, std::size_t N>
void drop(const std::array<X, N>&&) = delete;   // a view of a temporary would outlive it
template <class L>
    requires is_list<L>
KAIRN_DETAIL_UG_INLINE auto tl(const L& a) {
    using X = typename L::value_type;
    if constexpr (len_v<L> == 0)
        return std::array<X, 0>{};
    else
        return std::array<X, len_v<L> - 1>(drop<1>(a));
}
template <class L>
    requires is_list<L>
KAIRN_DETAIL_UG_INLINE typename L::value_type hd(const typename L::value_type& d, const L& a) {
    if constexpr (len_v<L> == 0)
        return d;
    else
        return a[0];
}
template <int i, class L>
    requires is_list<L>
KAIRN_DETAIL_UG_INLINE typename L::value_type nth(nat<i>, const L& a, const typename L::value_type& d) {
    if constexpr (i < len_v<L>)
        return a[i];
    else
        return d;
}
template <class X, int n>
KAIRN_DETAIL_UG_INLINE std::array<X, n> repeat(const X& x, nat<n>) {
    return [&]<std::size_t... I>(std::index_sequence<I...>) KAIRN_DETAIL_UG_LAMBDA {
        return std::array<X, n>{((void)I, x)...};
    }(std::make_index_sequence<n>{});
}
template <class R, class F, class L>
    requires is_list<L>
KAIRN_DETAIL_UG_INLINE std::array<R, len_v<L>> map(F&& f, const L& a) {
    return [&]<std::size_t... I>(std::index_sequence<I...>) KAIRN_DETAIL_UG_LAMBDA { return std::array<R, len_v<L>>{f(a[I])...}; }(
        std::make_index_sequence<len_v<L>>{});
}
template <class F, class L, class A>
    requires is_list<L>
KAIRN_DETAIL_UG_INLINE A fold(F&& f, const L& a, A acc) {
    [&]<std::size_t... I>(std::index_sequence<I...>) KAIRN_DETAIL_UG_LAMBDA { ((acc = f(acc, a[I])), ...); }(
        std::make_index_sequence<len_v<L>>{});
    return acc;
}
template <class LA, class LB>
    requires is_list<LA> && is_list<LB>
KAIRN_DETAIL_UG_INLINE auto combine(const LA& a, const LB& b) {
    using X = typename LA::value_type;
    using Y = typename LB::value_type;
    constexpr std::size_t L = len_v<LA> < len_v<LB> ? len_v<LA> : len_v<LB>;
    return [&]<std::size_t... I>(std::index_sequence<I...>) KAIRN_DETAIL_UG_LAMBDA {
        return std::array<T2<X, Y>, L>{T2<X, Y>{a[I], b[I]}...};
    }(std::make_index_sequence<L>{});
}
template <class A, class B>
KAIRN_DETAIL_UG_INLINE A fst(const T2<A, B>& p) { return p._0; }
template <class A, class B>
KAIRN_DETAIL_UG_INLINE B snd(const T2<A, B>& p) { return p._1; }

// --------------------------------------------------------------------------------------------
// Static lists (of nats and of tuples of nats): types.

template <class H, class... E>
KAIRN_DETAIL_UG_INLINE constexpr auto scons(H, slist<E...>) { return slist<H, E...>{}; }
template <class... A, class... B>
KAIRN_DETAIL_UG_INLINE constexpr auto scat(slist<A...>, slist<B...>) { return slist<A..., B...>{}; }
KAIRN_DETAIL_UG_INLINE constexpr auto scat_all() { return slist<>{}; }
template <class L, class... R>
KAIRN_DETAIL_UG_INLINE constexpr auto scat_all(L l, R... r) { return scat(l, scat_all(r...)); }
template <class... E>
KAIRN_DETAIL_UG_INLINE constexpr auto slist_of(E...) { return slist<E...>{}; }
template <std::size_t off, class... E>
KAIRN_DETAIL_UG_INLINE constexpr auto sat(slist<E...>) {
    return std::tuple_element_t<off, std::tuple<E...>>{};
}
template <std::size_t off, class... E>
KAIRN_DETAIL_UG_INLINE constexpr auto sdrop(slist<E...> l) {
    if constexpr (off == 0)
        return l;
    else
        return []<class H, class... T>(slist<H, T...>) { return sdrop<off - 1>(slist<T...>{}); }(l);
}
template <int a, int n>
KAIRN_DETAIL_UG_INLINE constexpr auto seq(nat<a>, nat<n>) {
    return []<int... I>(std::integer_sequence<int, I...>) { return slist<nat<a + I>...>{}; }(
        std::make_integer_sequence<int, n>{});
}
KAIRN_DETAIL_UG_INLINE constexpr auto srev(slist<>) { return slist<>{}; }
template <class H, class... T>
KAIRN_DETAIL_UG_INLINE constexpr auto srev(slist<H, T...>) { return scat(srev(slist<T...>{}), slist<H>{}); }
template <class F, class... E>
KAIRN_DETAIL_UG_INLINE auto sflat_map(F&& f, slist<E...>) { return scat_all(f(E{})...); }
template <class F, class... E>
KAIRN_DETAIL_UG_INLINE auto smap_s(F&& f, slist<E...>) { return slist<decltype(f(E{}))...>{}; }
template <class R, class F, class... E>
KAIRN_DETAIL_UG_INLINE std::array<R, sizeof...(E)> smap_v(F&& f, slist<E...>) { return std::array<R, sizeof...(E)>{f(E{})...}; }
template <class F, class... E, class A>
KAIRN_DETAIL_UG_INLINE A sfold(F&& f, slist<E...>, A acc) {
    ((acc = f(acc, E{})), ...);
    return acc;
}
template <class... E>
KAIRN_DETAIL_UG_INLINE constexpr auto tl(slist<E...> l) {
    if constexpr (sizeof...(E) == 0)
        return l;
    else
        return sdrop<1>(l);
}

// --------------------------------------------------------------------------------------------
// Selects on a mask (both values computed: an if on a mask), on every type of value; the pairs of
// a Kernel (swap, bcast0, bcast1, mk) limb by limb; the barrier on every value of a type.

template <class Ops, class X>
KAIRN_DETAIL_UG_INLINE X sel(const typename Ops::M& m, const X& a, const X& b) {
    if constexpr (std::is_same_v<X, typename Ops::V>) {
        return Ops::sel(m, a, b);
    } else if constexpr (requires { std::tuple_size<X>::value; } && !std::is_empty_v<X>) {
        return [&]<std::size_t... I>(std::index_sequence<I...>) KAIRN_DETAIL_UG_LAMBDA {
            return X{sel<Ops>(m, a[I], b[I])...};
        }(std::make_index_sequence<std::tuple_size<X>::value>{});
    } else if constexpr (requires { a._2; }) {
        return X{sel<Ops>(m, a._0, b._0), sel<Ops>(m, a._1, b._1), sel<Ops>(m, a._2, b._2)};
    } else {
        return X{sel<Ops>(m, a._0, b._0), sel<Ops>(m, a._1, b._1)};
    }
}

template <class Ops, class X>
KAIRN_DETAIL_UG_INLINE X lanewise(const X& a, auto&& f) {
    if constexpr (std::is_same_v<X, typename Ops::V>) {
        return f(a);
    } else {
        return [&]<std::size_t... I>(std::index_sequence<I...>) KAIRN_DETAIL_UG_LAMBDA { return X{f(a[I])...}; }(
            std::make_index_sequence<std::tuple_size<X>::value>{});
    }
}
template <class Ops, class X>
KAIRN_DETAIL_UG_INLINE X pswap(const X& a) {
    return lanewise<Ops>(a, [](typename Ops::V v) KAIRN_DETAIL_UG_LAMBDA { return Ops::swap(v); });
}
template <class Ops, class X>
KAIRN_DETAIL_UG_INLINE X pbcast0(const X& a) {
    return lanewise<Ops>(a, [](typename Ops::V v) KAIRN_DETAIL_UG_LAMBDA { return Ops::bcast0(v); });
}
template <class Ops, class X>
KAIRN_DETAIL_UG_INLINE X pbcast1(const X& a) {
    return lanewise<Ops>(a, [](typename Ops::V v) KAIRN_DETAIL_UG_LAMBDA { return Ops::bcast1(v); });
}
template <class Ops, class X>
KAIRN_DETAIL_UG_INLINE X pmk(const X& a, const X& b) {
    if constexpr (std::is_same_v<X, typename Ops::V>) {
        return Ops::lanes01(a, b);
    } else {
        return [&]<std::size_t... I>(std::index_sequence<I...>) KAIRN_DETAIL_UG_LAMBDA {
            return X{Ops::lanes01(a[I], b[I])...};
        }(std::make_index_sequence<std::tuple_size<X>::value>{});
    }
}

template <class Ops, class X>
KAIRN_DETAIL_UG_INLINE void bar(X& x) {
    if constexpr (std::is_same_v<X, typename Ops::V>) {
        Ops::barrier(x);
    } else if constexpr (std::is_empty_v<X> || std::is_same_v<X, bool>) {
    } else if constexpr (requires { std::tuple_size<X>::value; }) {
        [&]<std::size_t... I>(std::index_sequence<I...>) KAIRN_DETAIL_UG_LAMBDA { (bar<Ops>(x[I]), ...); }(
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

}  // namespace
}  // namespace kairn::gen::upward_generic
