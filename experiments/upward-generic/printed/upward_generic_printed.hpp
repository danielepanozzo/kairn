// The round-up interval of K limbs for any K >= 2: printed by gen/kairn_gen/upward_generic.py from
// gen/kairn_gen/upward_generic.desc (do not edit: change the description and run
// python3 gen/kairn-gen generic). An experiment (experiments/upward-generic/GENERATOR.md): not part
// of the library. The same description is printed as the Rocq model GenDefs.v next to this file.
//
// ugp::Kernels<Ops, K>: the kernels on states of K pairs of Ops (ugp::RegOps, one register of
// two doubles; ugp::NumbersOps<A>, two numbers of the arithmetic A), each run under the rounding
// mode upward. ugp::Net<Ops>: every definition of the description that they use, printed by
// glang_cpp.py, every loop expanded at compile time; ugp::NetF<Ops> the same, flattened from
// K = UGP_FLATTEN_FROM with GCC (the prelude, "Inlining").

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

// Inlining: every call in a kernel (Kernels<Ops, K>) and in a cold function is inlined into it,
// recursively; the cold functions are never inlined. The networks are printed twice, the same
// bodies: Net, every function and lambda forced inline (UGP_INLINE, UGP_LAMBDA), the kernels too;
// NetF, the functions plain inline (UGP_NET_F) and the kernels that round (KernelsF) and the cold
// functions flattening every call in them (UGP_ENTRY_F, UGP_COLD_F). Kernels<Ops, K> takes the
// second from K = UGP_FLATTEN_FROM. Forced inline, GCC 13 expands and optimizes each intermediate
// instantiation of the recursions bottom up: minutes at K = 8 (GENERATOR.md, "Compile time"), where
// flatten expands each kernel once; but at K <= 4 its flattened code is slower. A function cannot
// both flatten and be forced inline (GCC skips the flattening of an always_inline function): with
// the second copy a kernel that rounds is a call. Clang's flatten does not reach the calls of what
// it inlines, and Clang compiles the forced copy at every K in seconds: it never takes the second.
// The same operations in the same order either way.
#define UGP_INLINE inline __attribute__((always_inline))
#define UGP_LAMBDA __attribute__((always_inline))
#define UGP_COLD __attribute__((noinline, cold))
#if defined(__clang__)
#define UGP_NET_F UGP_INLINE
#define UGP_ENTRY_F UGP_INLINE
#define UGP_COLD_F UGP_COLD
#ifndef UGP_FLATTEN_FROM
#define UGP_FLATTEN_FROM 1000
#endif
#else
#define UGP_NET_F inline
#define UGP_ENTRY_F inline __attribute__((flatten))
#define UGP_COLD_F __attribute__((noinline, cold, flatten))
#ifndef UGP_FLATTEN_FROM
#define UGP_FLATTEN_FROM 5
#endif
#endif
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
    static UGP_INLINE V add(V a, V b) { return _mm_add_ps(a, b); }
    static UGP_INLINE V sub(V a, V b) { return _mm_sub_ps(a, b); }
    static UGP_INLINE V mulo(V a, V b) {
        V r = _mm_mul_ps(a, b);
        UGP_OPAQUE(r);
        return r;
    }
    static UGP_INLINE V fma(V a, V b, V c) { return _mm_fmadd_ps(a, b, c); }
    static UGP_INLINE V fms(V a, V b, V c) { return _mm_fmsub_ps(a, b, c); }
    static UGP_INLINE V min(V a, V b) { return _mm_min_ps(a, b); }
    static UGP_INLINE V max(V a, V b) { return _mm_max_ps(a, b); }
    static UGP_INLINE V sign01() { return _mm_set_ps(0.0f, 0.0f, -0.0f, -0.0f); }
    static UGP_INLINE V abs(V a) { return _mm_andnot_ps(sign01(), a); }
    static UGP_INLINE V abs_bar(V a) {
        V r = abs(a);
        UGP_BARRIER(r);
        return r;
    }
    static UGP_INLINE V neg(V a) {
        V r = _mm_xor_ps(a, sign01());
        UGP_BARRIER(r);
        return r;
    }
    static UGP_INLINE M lt(V a, V b) { return _mm_cmplt_ps(a, b); }
    static UGP_INLINE M le(V a, V b) { return _mm_cmple_ps(a, b); }
    static UGP_INLINE M eq(V a, V b) { return _mm_cmpeq_ps(a, b); }
    static UGP_INLINE M le0(V a) { return _mm_cmple_ps(a, _mm_setzero_ps()); }
    static UGP_INLINE M unord(V a, V b) { return _mm_cmpunord_ps(a, b); }
    static UGP_INLINE M and_(M a, M b) { return _mm_and_ps(a, b); }
    static UGP_INLINE M or_(M a, M b) { return _mm_or_ps(a, b); }
    static UGP_INLINE M not_(M a) { return _mm_xor_ps(a, _mm_castsi128_ps(_mm_set1_epi32(-1))); }
    static UGP_INLINE M mtrue() { return _mm_castsi128_ps(_mm_set1_epi32(-1)); }
    static UGP_INLINE M mfalse() { return _mm_setzero_ps(); }
    static UGP_INLINE V sel(M m, V a, V b) {
#if defined(__SSE4_1__) || defined(__AVX__)
        return _mm_blendv_ps(b, a, m);
#else
        return _mm_or_ps(_mm_and_ps(m, a), _mm_andnot_ps(m, b));
#endif
    }
    static UGP_INLINE V swap(V a) { return _mm_shuffle_ps(a, a, _MM_SHUFFLE(3, 2, 0, 1)); }
    static UGP_INLINE V bcast0(V a) { return _mm_shuffle_ps(a, a, _MM_SHUFFLE(3, 2, 0, 0)); }
    static UGP_INLINE V bcast1(V a) { return _mm_shuffle_ps(a, a, _MM_SHUFFLE(3, 2, 1, 1)); }
    static UGP_INLINE V lanes01(V a, V b) { return _mm_move_ss(b, a); }
    static UGP_INLINE bool lane0(M m) { return (_mm_movemask_ps(m) & 1) != 0; }
    static UGP_INLINE bool all(M m) { return (_mm_movemask_ps(m) & 3) == 3; }
    static UGP_INLINE bool any(M m) { return (_mm_movemask_ps(m) & 3) != 0; }
    static UGP_INLINE V pair(S s) { return _mm_set_ps(0.0f, 0.0f, s, s); }
    static UGP_INLINE V zero() { return _mm_setzero_ps(); }
    static UGP_INLINE V inf() { return pair(std::numeric_limits<float>::infinity()); }
    static UGP_INLINE V cmax() { return pair(std::numeric_limits<float>::max()); }
    static UGP_INLINE V nan() { return pair(std::numeric_limits<float>::quiet_NaN()); }
    static UGP_INLINE V make(S u, S n) { return _mm_set_ps(0.0f, 0.0f, n, u); }
    static UGP_INLINE V splat(S s) { return pair(s); }
    static UGP_INLINE void barrier(V& v) { UGP_BARRIER(v); }
    static UGP_INLINE void barrier_s(S& v) { UGP_BARRIER(v); }
    static UGP_INLINE S upper(V v) { return _mm_cvtss_f32(v); }
    static UGP_INLINE S nlower(V v) { return _mm_cvtss_f32(_mm_shuffle_ps(v, v, _MM_SHUFFLE(1, 1, 1, 1))); }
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

// One NEON register of two floats (a D register): each operation as include/kairn/gen/upward4.hpp
// prints its float form NEON (min_nl FMINNM, max_nl FMAXNM, le0 a test of the bits as a signed
// integer). Every lane is the pair's: no lane to keep.
struct RegOpsF {
    using S = float;
    using V = float32x2_t;
    using M = uint32x2_t;
    static UGP_INLINE uint32x2_t bits(V a) { return vreinterpret_u32_f32(a); }
    static UGP_INLINE V add(V a, V b) { return vadd_f32(a, b); }
    static UGP_INLINE V sub(V a, V b) { return vsub_f32(a, b); }
    static UGP_INLINE V mulo(V a, V b) {
        V r = vmul_f32(a, b);
        UGP_OPAQUE(r);
        return r;
    }
    static UGP_INLINE V fma(V a, V b, V c) { return vfma_f32(c, a, b); }
    static UGP_INLINE V fms(V a, V b, V c) { return vfma_f32(vneg_f32(c), a, b); }
    static UGP_INLINE V min(V a, V b) { return vminnm_f32(a, b); }
    static UGP_INLINE V max(V a, V b) { return vmaxnm_f32(a, b); }
    static UGP_INLINE V abs(V a) { return vabs_f32(a); }
    static UGP_INLINE V abs_bar(V a) {
        V r = abs(a);
        UGP_BARRIER(r);
        return r;
    }
    static UGP_INLINE V neg(V a) {
        V r = vneg_f32(a);
        UGP_BARRIER(r);
        return r;
    }
    static UGP_INLINE M lt(V a, V b) { return vclt_f32(a, b); }
    static UGP_INLINE M le(V a, V b) { return vcle_f32(a, b); }
    static UGP_INLINE M eq(V a, V b) { return vceq_f32(a, b); }
    static UGP_INLINE M le0(V a) { return vclez_s32(vreinterpret_s32_f32(a)); }
    static UGP_INLINE M is_nan(V a) { return vcgt_u32(vand_u32(bits(a), vdup_n_u32(0x7fffffffu)), vdup_n_u32(0x7f800000u)); }
    static UGP_INLINE M unord(V a, V b) { return is_nan(vmax_f32(a, b)); }
    static UGP_INLINE M and_(M a, M b) { return vand_u32(a, b); }
    static UGP_INLINE M or_(M a, M b) { return vorr_u32(a, b); }
    static UGP_INLINE M not_(M a) { return vmvn_u32(a); }
    static UGP_INLINE M mtrue() { return vdup_n_u32(~0u); }
    static UGP_INLINE M mfalse() { return vdup_n_u32(0); }
    static UGP_INLINE V sel(M m, V a, V b) { return vbsl_f32(m, a, b); }
    static UGP_INLINE V swap(V a) { return vrev64_f32(a); }
    static UGP_INLINE V bcast0(V a) { return vdup_lane_f32(a, 0); }
    static UGP_INLINE V bcast1(V a) { return vdup_lane_f32(a, 1); }
    static UGP_INLINE V lanes01(V a, V b) { return vcopy_lane_f32(a, 1, b, 1); }
    static UGP_INLINE bool lane0(M m) { return vget_lane_u32(m, 0) != 0; }
    static UGP_INLINE bool all(M m) { return vminv_u32(m) != 0; }
    static UGP_INLINE bool any(M m) { return vmaxv_u32(m) != 0; }
    static UGP_INLINE V zero() { return vdup_n_f32(0.0f); }
    static UGP_INLINE V inf() { return vdup_n_f32(std::numeric_limits<float>::infinity()); }
    static UGP_INLINE V cmax() { return vdup_n_f32(std::numeric_limits<float>::max()); }
    static UGP_INLINE V nan() { return vdup_n_f32(std::numeric_limits<float>::quiet_NaN()); }
    static UGP_INLINE V make(S u, S n) { return vset_lane_f32(n, vdup_n_f32(u), 1); }
    static UGP_INLINE V splat(S s) { return vdup_n_f32(s); }
    static UGP_INLINE void barrier(V& v) { UGP_BARRIER(v); }
    static UGP_INLINE void barrier_s(S& v) { UGP_BARRIER(v); }
    static UGP_INLINE S upper(V v) { return vget_lane_f32(v, 0); }
    static UGP_INLINE S nlower(V v) { return vget_lane_f32(v, 1); }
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

// The rest of a list in a match (drop): a view of the elements off.. of a list that outlives it,
// so that no array is copied (with a copy of each rest, GCC's scalar replacement of the arrays
// gives up on the chains of copies and keeps them in memory: step G4b). A view is never copied, so
// that it never outlives its list: it cannot be returned, passed by value or stored (a tuple and tl
// make it an array), and a view of a temporary array does not compile.
template <class X, std::size_t N>
struct view {
    using value_type = X;
    const X* p;
    UGP_INLINE explicit view(const X* q) : p(q) {}
    view(const view&) = delete;
    view& operator=(const view&) = delete;
    UGP_INLINE const X& operator[](std::size_t i) const { return p[i]; }
    UGP_INLINE const X* data() const { return p; }
    UGP_INLINE operator std::array<X, N>() const {
        return [&]<std::size_t... I>(std::index_sequence<I...>) UGP_LAMBDA { return std::array<X, N>{p[I]...}; }(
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
// Lists of values: std::array, or a view of one (a match's rest); every function a pack expansion
// over the indices (no loop is left to the compiler).

template <class L>
    requires is_list<L>
UGP_INLINE auto cons(const typename L::value_type& h, const L& t) {
    using X = typename L::value_type;
    constexpr std::size_t N = len_v<L>;
    return [&]<std::size_t... I>(std::index_sequence<I...>) UGP_LAMBDA { return std::array<X, N + 1>{h, t[I]...}; }(
        std::make_index_sequence<N>{});
}
template <class A, class B>
    requires is_list<A> && is_list<B>
UGP_INLINE auto cat(const A& a, const B& b) {
    using X = typename A::value_type;
    static_assert(std::is_same_v<X, typename B::value_type>);
    constexpr std::size_t N = len_v<A>, M = len_v<B>;
    return [&]<std::size_t... I, std::size_t... J>(std::index_sequence<I...>, std::index_sequence<J...>) UGP_LAMBDA {
        return std::array<X, N + M>{a[I]..., b[J]...};
    }(std::make_index_sequence<N>{}, std::make_index_sequence<M>{});
}
template <std::size_t off, class L>
    requires is_list<L>
UGP_INLINE auto drop(const L& a) {
    static_assert(off <= std::size_t(len_v<L>));
    return view<typename L::value_type, len_v<L> - off>(a.data() + off);
}
template <std::size_t off, class X, std::size_t N>
void drop(const std::array<X, N>&&) = delete;   // a view of a temporary would outlive it
template <class L>
    requires is_list<L>
UGP_INLINE auto tl(const L& a) {
    using X = typename L::value_type;
    if constexpr (len_v<L> == 0)
        return std::array<X, 0>{};
    else
        return std::array<X, len_v<L> - 1>(drop<1>(a));
}
template <class L>
    requires is_list<L>
UGP_INLINE typename L::value_type hd(const typename L::value_type& d, const L& a) {
    if constexpr (len_v<L> == 0)
        return d;
    else
        return a[0];
}
template <int i, class L>
    requires is_list<L>
UGP_INLINE typename L::value_type nth(nat<i>, const L& a, const typename L::value_type& d) {
    if constexpr (i < len_v<L>)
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
template <class R, class F, class L>
    requires is_list<L>
UGP_INLINE std::array<R, len_v<L>> map(F&& f, const L& a) {
    return [&]<std::size_t... I>(std::index_sequence<I...>) UGP_LAMBDA { return std::array<R, len_v<L>>{f(a[I])...}; }(
        std::make_index_sequence<len_v<L>>{});
}
template <class F, class L, class A>
    requires is_list<L>
UGP_INLINE A fold(F&& f, const L& a, A acc) {
    [&]<std::size_t... I>(std::index_sequence<I...>) UGP_LAMBDA { ((acc = f(acc, a[I])), ...); }(
        std::make_index_sequence<len_v<L>>{});
    return acc;
}
template <class LA, class LB>
    requires is_list<LA> && is_list<LB>
UGP_INLINE auto combine(const LA& a, const LB& b) {
    using X = typename LA::value_type;
    using Y = typename LB::value_type;
    constexpr std::size_t L = len_v<LA> < len_v<LB> ? len_v<LA> : len_v<LB>;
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

namespace ugp {

template <class Ops>
struct Net {
    using V_ = typename Ops::V;
    using M_ = typename Ops::M;

    static UGP_INLINE auto two_sum(const auto& a, const auto& b) {
        auto s = Ops::add(a, b);
        auto e1 = Ops::add(Ops::sub(a, s), b);
        auto e2 = Ops::add(Ops::sub(b, s), a);
        return ugp::T2{s, Ops::min(e1, e2)};
    }

    static UGP_INLINE auto fast_two_sum(const auto& a, const auto& b) {
        auto s = Ops::add(a, b);
        return ugp::T2{s, Ops::add(Ops::sub(a, s), b)};
    }

    static UGP_INLINE auto two_sum_nonpos(const auto& a, const auto& b) {
        return fast_two_sum(Ops::min(a, b), Ops::max(a, b));
    }

    static UGP_INLINE auto rusum_from(const auto& acc, const auto& l) {
        if constexpr (UGP_LEN(l) == 0) {
            return acc;
        } else if constexpr (UGP_LEN(l) >= 1) {
            [[maybe_unused]] const auto& t = l[0];
            [[maybe_unused]] auto l_ = ugp::drop<1>(l);
            return rusum_from(Ops::add(acc, t), l_);
        } else {
            static_assert(ugp::never<decltype(l)>, "a match with no clause");
        }
    }

    static UGP_INLINE auto rusum_left(const auto& l) {
        if constexpr (UGP_LEN(l) == 0) {
            return Ops::zero();
        } else if constexpr (UGP_LEN(l) >= 1) {
            [[maybe_unused]] const auto& a = l[0];
            [[maybe_unused]] auto l_ = ugp::drop<1>(l);
            return rusum_from(a, l_);
        } else {
            static_assert(ugp::never<decltype(l)>, "a match with no clause");
        }
    }

    static UGP_INLINE auto rusum_bottom(const auto& l) {
        if constexpr (UGP_LEN(l) == 0) {
            return Ops::zero();
        } else if constexpr (UGP_LEN(l) >= 1) {
            [[maybe_unused]] const auto& a = l[0];
            [[maybe_unused]] auto l_ = ugp::drop<1>(l);
            if constexpr (UGP_LEN(l_) == 0) {
                return a;
            } else if constexpr (UGP_LEN(l_) >= 1) {
                return Ops::add(rusum_bottom(l_), a);
            } else {
                static_assert(ugp::never<decltype(l_)>, "a match with no clause");
            }
        } else {
            static_assert(ugp::never<decltype(l)>, "a match with no clause");
        }
    }

    static UGP_INLINE auto casc(const auto& b, const auto& n, const auto& prev, const auto& j) {
        if constexpr (UGP_V(j) == 0) {
            return std::array<V_, 0>{};
        } else if constexpr (UGP_V(j) >= 1) {
            [[maybe_unused]] auto j_ = ugp::nat<UGP_V(j) - 1>{};
            auto n_ = Ops::sub(n, prev);
            auto c = Ops::add(b, n_);
            return ugp::cons(c, casc(b, n_, c, j_));
        } else {
            static_assert(ugp::never<decltype(j)>, "a match with no clause");
        }
    }

    static UGP_INLINE auto heads(const auto& x0, const auto& y0, const auto& m) {
        auto ug_t1 = two_sum(x0, y0);
        const auto& s = ug_t1._0;
        const auto& c1 = ug_t1._1;
        if constexpr (UGP_V(m) >= 1 && UGP_V(m) >= 2) {
            [[maybe_unused]] auto m__ = ugp::nat<UGP_V(m) - 2>{};
            auto big = Ops::le(Ops::abs(y0), Ops::abs(x0));
            auto a = ugp::sel<Ops>(big, x0, y0);
            auto b = ugp::sel<Ops>(big, y0, x0);
            return ugp::T2{s, ugp::cons(c1, casc(b, Ops::sub(a, s), c1, ugp::succ(m__)))};
        } else {
            return ugp::T2{s, std::array<V_, 1>{c1}};
        }
    }

    static UGP_INLINE auto tsn_from(const auto& acc, const auto& l) {
        if constexpr (UGP_LEN(l) == 0) {
            return ugp::T2{acc, std::array<V_, 0>{}};
        } else if constexpr (UGP_LEN(l) >= 1) {
            [[maybe_unused]] const auto& t = l[0];
            [[maybe_unused]] auto l_ = ugp::drop<1>(l);
            auto ug_t2 = two_sum_nonpos(acc, t);
            const auto& a = ug_t2._0;
            const auto& e = ug_t2._1;
            auto ug_t3 = tsn_from(a, l_);
            const auto& r = ug_t3._0;
            const auto& es = ug_t3._1;
            return ugp::T2{r, ugp::cons(e, es)};
        } else {
            static_assert(ugp::never<decltype(l)>, "a match with no clause");
        }
    }

    static UGP_INLINE auto zipw(const auto& f, const auto& a, const auto& b) {
        if constexpr (UGP_LEN(a) >= 1 && UGP_LEN(b) >= 1) {
            [[maybe_unused]] const auto& x = a[0];
            [[maybe_unused]] auto a_ = ugp::drop<1>(a);
            [[maybe_unused]] const auto& y = b[0];
            [[maybe_unused]] auto b_ = ugp::drop<1>(b);
            return ugp::cons(f(x, y), zipw(f, a_, b_));
        } else {
            return std::array<ugp::T2<V_, V_>, 0>{};
        }
    }

    static UGP_INLINE auto gather(const auto& cs, const auto& ps, const auto& eprev, const auto& carries) {
        if constexpr (UGP_LEN(cs) >= 1 && UGP_LEN(ps) >= 1) {
            [[maybe_unused]] const auto& c = cs[0];
            [[maybe_unused]] auto cs_ = ugp::drop<1>(cs);
            [[maybe_unused]] const auto& s = ps[0]._0;
            [[maybe_unused]] const auto& e = ps[0]._1;
            [[maybe_unused]] auto ps_ = ugp::drop<1>(ps);
            auto ug_t4 = tsn_from(c, ugp::cons(s, ugp::cat(eprev, carries)));
            const auto& t = ug_t4._0;
            const auto& errs = ug_t4._1;
            return ugp::cons(t, gather(cs_, ps_, std::array<V_, 1>{e}, errs));
        } else {
            return std::array<V_, 1>{rusum_left(ugp::cat(eprev, carries))};
        }
    }

    static UGP_INLINE auto vsum(const auto& l) {
        if constexpr (UGP_LEN(l) == 0) {
            return ugp::T2{Ops::zero(), std::array<V_, 0>{}};
        } else if constexpr (UGP_LEN(l) >= 1) {
            [[maybe_unused]] const auto& t = l[0];
            [[maybe_unused]] auto l_ = ugp::drop<1>(l);
            if constexpr (UGP_LEN(l_) == 0) {
                return ugp::T2{t, std::array<V_, 0>{}};
            } else if constexpr (UGP_LEN(l_) >= 1) {
                auto ug_t5 = vsum(l_);
                const auto& v = ug_t5._0;
                const auto& es = ug_t5._1;
                auto ug_t6 = two_sum_nonpos(t, v);
                const auto& v_ = ug_t6._0;
                const auto& w = ug_t6._1;
                return ugp::T2{v_, ugp::cons(w, es)};
            } else {
                static_assert(ugp::never<decltype(l_)>, "a match with no clause");
            }
        } else {
            static_assert(ugp::never<decltype(l)>, "a match with no clause");
        }
    }

    static UGP_INLINE auto renorm(const auto& top, const auto& b, const auto& k) {
        if constexpr (UGP_V(k) == 0) {
            return std::array<V_, 0>{};
        } else if constexpr (UGP_V(k) >= 1 && UGP_V(k) == 1) {
            return std::array<V_, 1>{rusum_bottom(b)};
        } else if constexpr (UGP_V(k) >= 1 && UGP_V(k) >= 2) {
            [[maybe_unused]] auto k1 = ugp::nat<UGP_V(k) - 1>{};
            [[maybe_unused]] auto k__ = ugp::nat<UGP_V(k) - 2>{};
            if constexpr (UGP_LEN(b) == 0) {
                return ugp::repeat(Ops::zero(), ugp::succ(k1));
            } else if constexpr (UGP_LEN(b) >= 1) {
                [[maybe_unused]] const auto& b0 = b[0];
                [[maybe_unused]] auto rest = ugp::drop<1>(b);
                if constexpr (UGP_LEN(rest) == 0) {
                    return ugp::cons(b0, ugp::repeat(Ops::zero(), k1));
                } else if constexpr (UGP_LEN(rest) >= 1) {
                    if constexpr (UGP_V(k__) == 0) {
                        auto ug_t7 = top(b0, rusum_bottom(rest));
                        const auto& z0 = ug_t7._0;
                        const auto& z1 = ug_t7._1;
                        return std::array<V_, 2>{z0, z1};
                    } else if constexpr (UGP_V(k__) >= 1) {
                        auto ug_t8 = vsum(rest);
                        const auto& v = ug_t8._0;
                        const auto& es = ug_t8._1;
                        auto ug_t9 = top(b0, v);
                        const auto& z0 = ug_t9._0;
                        const auto& w1 = ug_t9._1;
                        return ugp::cons(z0, renorm(UGP_FN(two_sum_nonpos), ugp::cons(w1, es), k1));
                    } else {
                        static_assert(ugp::never<decltype(k__)>, "a match with no clause");
                    }
                } else {
                    static_assert(ugp::never<decltype(rest)>, "a match with no clause");
                }
            } else {
                static_assert(ugp::never<decltype(b)>, "a match with no clause");
            }
        } else {
            static_assert(ugp::never<decltype(k)>, "a match with no clause");
        }
    }

    static UGP_INLINE auto add_k_heads(const auto& x, const auto& y) {
        if constexpr (UGP_LEN(x) >= 1 && UGP_LEN(y) >= 1) {
            [[maybe_unused]] const auto& x0 = x[0];
            [[maybe_unused]] auto xs = ugp::drop<1>(x);
            [[maybe_unused]] const auto& y0 = y[0];
            [[maybe_unused]] auto ys = ugp::drop<1>(y);
            if constexpr (UGP_LEN(xs) == 0) {
                auto s = Ops::add(x0, y0);
                return ugp::T2{s, std::array<V_, 1>{s}};
            } else if constexpr (UGP_LEN(xs) >= 1) {
                auto ug_t10 = heads(x0, y0, ugp::len(xs));
                const auto& s0 = ug_t10._0;
                const auto& cs = ug_t10._1;
                auto ps = zipw(UGP_FN(two_sum_nonpos), xs, ys);
                auto ug_s11 = gather(cs, ps, std::array<V_, 0>{}, std::array<V_, 0>{});
                if constexpr (UGP_LEN(ug_s11) >= 1) {
                    [[maybe_unused]] const auto& t1 = ug_s11[0];
                    [[maybe_unused]] auto trest = ugp::drop<1>(ug_s11);
                    auto ug_t12 = two_sum(s0, t1);
                    const auto& v = ug_t12._0;
                    const auto& g = ug_t12._1;
                    return ugp::T2{s0, renorm(UGP_FN(two_sum), ugp::cons(v, ugp::cons(g, trest)), ugp::succ(ugp::len(xs)))};
                } else if constexpr (UGP_LEN(ug_s11) == 0) {
                    return ugp::T2{s0, std::array<V_, 0>{}};
                } else {
                    static_assert(ugp::never<decltype(ug_s11)>, "a match with no clause");
                }
            } else {
                static_assert(ugp::never<decltype(xs)>, "a match with no clause");
            }
        } else {
            return ugp::T2{Ops::zero(), std::array<V_, 0>{}};
        }
    }

    static UGP_INLINE auto test(const auto& z) {
        if constexpr (UGP_LEN(z) >= 1 && UGP_LEN(z) >= 2 && UGP_LEN(z) >= 3) {
            [[maybe_unused]] const auto& a = z[0];
            [[maybe_unused]] auto z_ = ugp::drop<1>(z);
            [[maybe_unused]] const auto& b = z[1];
            return Ops::and_(Ops::eq(Ops::add(a, b), a), test(z_));
        } else {
            return Ops::mtrue();
        }
    }

    static UGP_INLINE auto fallback_two(const auto& z) {
        if constexpr (UGP_LEN(z) == 0) {
            return std::array<V_, 0>{};
        } else if constexpr (UGP_LEN(z) >= 1) {
            [[maybe_unused]] const auto& z0 = z[0];
            [[maybe_unused]] auto rest = ugp::drop<1>(z);
            if constexpr (UGP_LEN(rest) == 0) {
                return std::array<V_, 1>{z0};
            } else if constexpr (UGP_LEN(rest) >= 1) {
                auto ug_t13 = two_sum(z0, rusum_bottom(rest));
                const auto& h = ug_t13._0;
                const auto& l = ug_t13._1;
                return ugp::cons(h, ugp::cons(l, ugp::repeat(Ops::zero(), ugp::pred(ugp::len(rest)))));
            } else {
                static_assert(ugp::never<decltype(rest)>, "a match with no clause");
            }
        } else {
            static_assert(ugp::never<decltype(z)>, "a match with no clause");
        }
    }

    static UGP_INLINE auto safe_n(const auto& n, const auto& z) {
        return ugp::sel<Ops>(test(z), z, [&]() UGP_LAMBDA { if constexpr (UGP_V(n) == 0) { return fallback_two(z); } else if constexpr (UGP_V(n) >= 1) { [[maybe_unused]] auto n_ = ugp::nat<UGP_V(n) - 1>{}; return safe_n(n_, renorm(UGP_FN(two_sum), z, ugp::len(z))); } else { static_assert(ugp::never<decltype(n)>, "a match with no clause"); } }());
    }

    static UGP_COLD auto guard(auto z) {
        ugp::bar<Ops>(z);
        auto ug_r = [&]() UGP_LAMBDA {
            return safe_n(ugp::nmax(ugp::nat<1>{}, ugp::sub(ugp::len(z), ugp::nat<2>{})), z);
        }();
        ugp::bar<Ops>(ug_r);
        return ug_r;
    }

    static UGP_INLINE auto clamp(const auto& z) {
        if constexpr (UGP_LEN(z) == 0) {
            return std::array<V_, 0>{};
        } else if constexpr (UGP_LEN(z) >= 1) {
            [[maybe_unused]] const auto& h = z[0];
            [[maybe_unused]] auto t = ugp::drop<1>(z);
            auto mb = Ops::not_(Ops::lt(Ops::abs(h), Ops::cmax()));
            return ugp::cons(h, ugp::map<V_>([&](auto v) UGP_LAMBDA { return ugp::sel<Ops>(mb, Ops::zero(), v); }, t));
        } else {
            static_assert(ugp::never<decltype(z)>, "a match with no clause");
        }
    }

    static UGP_INLINE auto specials_sum(const auto& s0, const auto& g) {
        if constexpr (UGP_LEN(g) == 0) {
            return std::array<V_, 0>{};
        } else if constexpr (UGP_LEN(g) >= 1) {
            [[maybe_unused]] const auto& g0 = g[0];
            [[maybe_unused]] auto gt = ugp::drop<1>(g);
            return clamp(ugp::cons(ugp::sel<Ops>(Ops::eq(s0, Ops::inf()), Ops::inf(), g0), gt));
        } else {
            static_assert(ugp::never<decltype(g)>, "a match with no clause");
        }
    }

    static UGP_INLINE auto upward_add_k(const auto& X, const auto& Y) {
        auto ug_t14 = add_k_heads(X, Y);
        const auto& s0 = ug_t14._0;
        const auto& z = ug_t14._1;
        auto okall = Ops::all(test(z));
        auto g = [&]() UGP_LAMBDA {
            if (okall) {
                return z;
            } else {
                return guard(z);
            }
        }();
        return specials_sum(s0, g);
    }

    static UGP_INLINE auto upward_sub_k(const auto& X, const auto& Y) {
        return upward_add_k(X, ugp::pswap<Ops>(Y));
    }

    static UGP_INLINE auto upward_neg_k(const auto& X) {
        return ugp::pswap<Ops>(X);
    }

    static UGP_INLINE auto upward_add_num_k(const auto& X, const auto& t) {
        auto k = ugp::len(X);
        auto tt = ugp::pmk<Ops>(ugp::cons(t, ugp::repeat(Ops::zero(), ugp::pred(k))), ugp::cons(Ops::neg(t), ugp::repeat(Ops::zero(), ugp::pred(k))));
        auto z = upward_add_k(X, tt);
        auto nf = (!Ops::lane0(Ops::lt(Ops::abs(t), Ops::inf())));
        auto sel_nf = [&](auto x0, auto z_1) UGP_LAMBDA { if constexpr (UGP_LEN(z_1) == 0) { return std::array<V_, 0>{}; } else if constexpr (UGP_LEN(z_1) >= 1) { [[maybe_unused]] const auto& z0 = z_1[0]; [[maybe_unused]] auto zt = ugp::drop<1>(z_1); return ugp::cons((nf ? Ops::add(x0, Ops::inf()) : z0), ugp::map<V_>([&](auto v) UGP_LAMBDA { return (nf ? Ops::zero() : v); }, zt)); } else { static_assert(ugp::never<decltype(z_1)>, "a match with no clause"); } };
        return sel_nf(ugp::hd(Ops::zero(), X), z);
    }

    static UGP_INLINE auto two_sum3(const auto& a, const auto& b) {
        auto s = Ops::add(a, b);
        auto r = Ops::sub(a, s);
        auto ug_t15 = fast_two_sum(r, b);
        const auto& y = ug_t15._0;
        const auto& k = ug_t15._1;
        return ugp::T3{s, y, k};
    }

    static UGP_INLINE auto two_sum3_any(const auto& a, const auto& b) {
        auto m = Ops::le(Ops::abs(b), Ops::abs(a));
        return two_sum3(ugp::sel<Ops>(m, a, b), ugp::sel<Ops>(m, b, a));
    }

    static UGP_INLINE auto ts_from(const auto& acc, const auto& l) {
        if constexpr (UGP_LEN(l) == 0) {
            return ugp::T2{acc, std::array<V_, 0>{}};
        } else if constexpr (UGP_LEN(l) >= 1) {
            [[maybe_unused]] const auto& t = l[0];
            [[maybe_unused]] auto l_ = ugp::drop<1>(l);
            auto ug_t16 = two_sum(acc, t);
            const auto& a = ug_t16._0;
            const auto& e = ug_t16._1;
            auto ug_t17 = ts_from(a, l_);
            const auto& r = ug_t17._0;
            const auto& es = ug_t17._1;
            return ugp::T2{r, ugp::cons(e, es)};
        } else {
            static_assert(ugp::never<decltype(l)>, "a match with no clause");
        }
    }

    static UGP_INLINE auto ts3_from(const auto& acc, const auto& l) {
        if constexpr (UGP_LEN(l) == 0) {
            return ugp::T2{acc, std::array<V_, 0>{}};
        } else if constexpr (UGP_LEN(l) >= 1) {
            [[maybe_unused]] const auto& t = l[0];
            [[maybe_unused]] auto l_ = ugp::drop<1>(l);
            auto ug_t18 = two_sum3_any(acc, t);
            const auto& a = ug_t18._0;
            const auto& y = ug_t18._1;
            const auto& k = ug_t18._2;
            auto ug_t19 = ts3_from(a, l_);
            const auto& r = ug_t19._0;
            const auto& es = ug_t19._1;
            return ugp::T2{r, ugp::cons(y, ugp::cons(k, es))};
        } else {
            static_assert(ugp::never<decltype(l)>, "a match with no clause");
        }
    }

    static UGP_INLINE auto mterm(const auto& P, const auto& Q, const auto& i, const auto& j) {
        return Ops::mulo(ugp::nth(i, P, Ops::zero()), ugp::nth(j, Q, Ops::zero()));
    }

    static UGP_INLINE auto eterm(const auto& P, const auto& Q, const auto& i, const auto& j) {
        return Ops::fms(ugp::nth(i, P, Ops::zero()), ugp::nth(j, Q, Ops::zero()), mterm(P, Q, i, j));
    }

    static UGP_INLINE auto lerrs(const auto& P, const auto& Q, const auto& j) {
        return ugp::smap_v<V_>([&](auto i) UGP_LAMBDA { return eterm(P, Q, i, ugp::sub(ugp::pred(j), i)); }, ugp::seq(ugp::nat<0>{}, j));
    }

    static UGP_INLINE auto level(const auto& P, const auto& Q, const auto& k, const auto& j, const auto& carries) {
        auto use3 = ugp::leb(j, ugp::sub(k, ugp::nat<3>{}));
        auto ug_t20 = two_sum_nonpos(mterm(P, Q, ugp::nat<0>{}, j), mterm(P, Q, j, ugp::nat<0>{}));
        const auto& pa0 = ug_t20._0;
        const auto& c1 = ug_t20._1;
        auto ps = ugp::smap_v<V_>([&](auto i) UGP_LAMBDA { return mterm(P, Q, i, ugp::sub(j, i)); }, ugp::seq(ugp::nat<1>{}, ugp::pred(j)));
        auto ug_t21 = [&]() UGP_LAMBDA { if constexpr (UGP_V(use3)) { return ts3_from(pa0, ps); } else { return ts_from(pa0, ps); } }();
        const auto& pa = ug_t21._0;
        const auto& c2 = ug_t21._1;
        auto L = ugp::cat(lerrs(P, Q, j), carries);
        auto ug_t22 = tsn_from(ugp::hd(Ops::zero(), L), ugp::tl(L));
        const auto& ea = ug_t22._0;
        const auto& c3 = ug_t22._1;
        auto ug_t26 = [&]() UGP_LAMBDA { if constexpr (UGP_LEN(ps) == 0) { auto ug_t23 = two_sum_nonpos(pa, ea); const auto& s = ug_t23._0; const auto& e = ug_t23._1; return ugp::T2{s, std::array<V_, 1>{e}}; } else if constexpr (UGP_LEN(ps) >= 1) { if constexpr (UGP_V(use3)) { auto ug_t24 = two_sum3_any(pa, ea); const auto& s = ug_t24._0; const auto& y = ug_t24._1; const auto& k3 = ug_t24._2; return ugp::T2{s, std::array<V_, 2>{y, k3}}; } else { auto ug_t25 = two_sum(pa, ea); const auto& s = ug_t25._0; const auto& e = ug_t25._1; return ugp::T2{s, std::array<V_, 1>{e}}; } } else { static_assert(ugp::never<decltype(ps)>, "a match with no clause"); } }();
        const auto& acc = ug_t26._0;
        const auto& c4 = ug_t26._1;
        return ugp::T2{acc, ugp::cons(c1, ugp::cat(c2, ugp::cat(c3, c4)))};
    }

    static UGP_INLINE auto levels(const auto& P, const auto& Q, const auto& k, const auto& j, const auto& n, const auto& carries) {
        if constexpr (UGP_V(n) == 0) {
            return ugp::T2{std::array<V_, 0>{}, carries};
        } else if constexpr (UGP_V(n) >= 1) {
            [[maybe_unused]] auto n_ = ugp::nat<UGP_V(n) - 1>{};
            auto ug_t27 = level(P, Q, k, j, carries);
            const auto& t = ug_t27._0;
            const auto& c = ug_t27._1;
            auto ug_t28 = levels(P, Q, k, ugp::succ(j), n_, c);
            const auto& ts = ug_t28._0;
            const auto& c_ = ug_t28._1;
            return ugp::T2{ugp::cons(t, ts), c_};
        } else {
            static_assert(ugp::never<decltype(n)>, "a match with no clause");
        }
    }

    static UGP_INLINE auto chain_pairs(const auto& k) {
        return ugp::sflat_map([&](auto lev) UGP_LAMBDA { return ugp::sflat_map([&](auto i) UGP_LAMBDA { if constexpr (UGP_V(ugp::sand(ugp::leb(i, lev), ugp::ltb(ugp::sub(lev, i), k)))) { return ugp::slist_of(ugp::T2{i, ugp::sub(lev, i)}); } else { return ugp::slist_of(); } }, ugp::srev(ugp::seq(ugp::nat<0>{}, k))); }, ugp::srev(ugp::seq(ugp::sub(k, ugp::nat<1>{}), k)));
    }

    static UGP_INLINE auto chain(const auto& P, const auto& Q, const auto& k) {
        auto ug_s29 = chain_pairs(k);
        if constexpr (UGP_LEN(ug_s29) == 0) {
            return Ops::zero();
        } else if constexpr (UGP_LEN(ug_s29) >= 1) {
            [[maybe_unused]] auto ij = ugp::sat<0>(ug_s29);
            [[maybe_unused]] auto rest = ugp::sdrop<1>(ug_s29);
            return ugp::sfold([&](auto c, auto ij_1) UGP_LAMBDA { return Ops::fma(ugp::nth(ugp::fst(ij_1), P, Ops::zero()), ugp::nth(ugp::snd(ij_1), Q, Ops::zero()), c); }, rest, Ops::mulo(ugp::nth(ugp::fst(ij), P, Ops::zero()), ugp::nth(ugp::snd(ij), Q, Ops::zero())));
        } else {
            static_assert(ugp::never<decltype(ug_s29)>, "a match with no clause");
        }
    }

    static UGP_INLINE auto vsum_m(const auto& n, const auto& l) {
        if constexpr (UGP_LEN(l) == 0) {
            return ugp::T2{Ops::zero(), std::array<V_, 0>{}};
        } else if constexpr (UGP_LEN(l) >= 1) {
            [[maybe_unused]] const auto& t = l[0];
            [[maybe_unused]] auto l_ = ugp::drop<1>(l);
            if constexpr (UGP_LEN(l_) == 0) {
                return ugp::T2{t, std::array<V_, 0>{}};
            } else if constexpr (UGP_LEN(l_) >= 1) {
                auto ug_t30 = vsum_m(ugp::pred(n), l_);
                const auto& v = ug_t30._0;
                const auto& es = ug_t30._1;
                if constexpr (UGP_V(n) == 0) {
                    auto ug_t31 = two_sum(t, v);
                    const auto& v_ = ug_t31._0;
                    const auto& w = ug_t31._1;
                    return ugp::T2{v_, ugp::cons(w, es)};
                } else if constexpr (UGP_V(n) >= 1) {
                    auto ug_t32 = two_sum3_any(t, v);
                    const auto& s = ug_t32._0;
                    const auto& y = ug_t32._1;
                    const auto& k3 = ug_t32._2;
                    return ugp::T2{s, ugp::cons(y, ugp::cons(k3, es))};
                } else {
                    static_assert(ugp::never<decltype(n)>, "a match with no clause");
                }
            } else {
                static_assert(ugp::never<decltype(l_)>, "a match with no clause");
            }
        } else {
            static_assert(ugp::never<decltype(l)>, "a match with no clause");
        }
    }

    static UGP_INLINE auto renorm_mul(const auto& b, const auto& k) {
        if constexpr (UGP_V(k) == 0) {
            return std::array<V_, 0>{};
        } else if constexpr (UGP_V(k) >= 1 && UGP_V(k) == 1) {
            return std::array<V_, 1>{rusum_bottom(b)};
        } else if constexpr (UGP_V(k) >= 1 && UGP_V(k) >= 2) {
            [[maybe_unused]] auto k__ = ugp::nat<UGP_V(k) - 2>{};
            if constexpr (UGP_LEN(b) == 0) {
                return ugp::repeat(Ops::zero(), k);
            } else if constexpr (UGP_LEN(b) >= 1) {
                [[maybe_unused]] const auto& b0 = b[0];
                [[maybe_unused]] auto rest = ugp::drop<1>(b);
                if constexpr (UGP_LEN(rest) == 0) {
                    return ugp::cons(b0, ugp::repeat(Ops::zero(), ugp::succ(k__)));
                } else if constexpr (UGP_LEN(rest) >= 1) {
                    if constexpr (UGP_V(k__) == 0) {
                        auto ug_t33 = fast_two_sum(b0, rusum_bottom(rest));
                        const auto& z0 = ug_t33._0;
                        const auto& z1 = ug_t33._1;
                        return std::array<V_, 2>{z0, z1};
                    } else if constexpr (UGP_V(k__) >= 1) {
                        [[maybe_unused]] auto k3 = ugp::nat<UGP_V(k__) - 1>{};
                        auto ug_t34 = vsum_m(k3, rest);
                        const auto& v = ug_t34._0;
                        const auto& es = ug_t34._1;
                        auto ug_t35 = fast_two_sum(b0, v);
                        const auto& z0 = ug_t35._0;
                        const auto& w1 = ug_t35._1;
                        return ugp::cons(z0, renorm(UGP_FN(two_sum_nonpos), ugp::cons(w1, es), ugp::succ(k__)));
                    } else {
                        static_assert(ugp::never<decltype(k__)>, "a match with no clause");
                    }
                } else {
                    static_assert(ugp::never<decltype(rest)>, "a match with no clause");
                }
            } else {
                static_assert(ugp::never<decltype(b)>, "a match with no clause");
            }
        } else {
            static_assert(ugp::never<decltype(k)>, "a match with no clause");
        }
    }

    static UGP_INLINE auto mul_k_lead(const auto& P, const auto& Q) {
        auto ug_s36 = ugp::len(P);
        if constexpr (UGP_V(ug_s36) == 0) {
            return ugp::T2{Ops::zero(), std::array<V_, 0>{}};
        } else if constexpr (UGP_V(ug_s36) >= 1 && UGP_V(ug_s36) == 1) {
            auto p = Ops::mulo(ugp::nth(ugp::nat<0>{}, P, Ops::zero()), ugp::nth(ugp::nat<0>{}, Q, Ops::zero()));
            return ugp::T2{p, std::array<V_, 1>{p}};
        } else if constexpr (UGP_V(ug_s36) >= 1 && UGP_V(ug_s36) >= 2) {
            [[maybe_unused]] auto k2 = ugp::nat<UGP_V(ug_s36) - 2>{};
            auto p = mterm(P, Q, ugp::nat<0>{}, ugp::nat<0>{});
            auto ug_t37 = levels(P, Q, ugp::succ(ugp::succ(k2)), ugp::nat<1>{}, k2, std::array<V_, 0>{});
            const auto& ts = ug_t37._0;
            const auto& carries = ug_t37._1;
            auto tlast = rusum_left(ugp::cons(chain(P, Q, ugp::succ(ugp::succ(k2))), ugp::cat(lerrs(P, Q, ugp::succ(k2)), carries)));
            return ugp::T2{p, renorm_mul(ugp::cons(p, ugp::cat(ts, std::array<V_, 1>{tlast})), ugp::succ(ugp::succ(k2)))};
        } else {
            static_assert(ugp::never<decltype(ug_s36)>, "a match with no clause");
        }
    }

    static UGP_INLINE auto lex_gt(const auto& a, const auto& b) {
        if constexpr (UGP_LEN(a) == 1 && UGP_LEN(b) == 1) {
            [[maybe_unused]] const auto& x = a[0];
            [[maybe_unused]] const auto& y = b[0];
            return Ops::lt(y, x);
        } else if constexpr (UGP_LEN(a) >= 1 && UGP_LEN(b) >= 1) {
            [[maybe_unused]] const auto& x = a[0];
            [[maybe_unused]] auto a_ = ugp::drop<1>(a);
            [[maybe_unused]] const auto& y = b[0];
            [[maybe_unused]] auto b_ = ugp::drop<1>(b);
            return Ops::or_(Ops::lt(y, x), Ops::and_(Ops::eq(x, y), lex_gt(a_, b_)));
        } else {
            return Ops::mfalse();
        }
    }

    static UGP_INLINE auto lexmax(const auto& a, const auto& b) {
        auto g = lex_gt(a, b);
        return ugp::map<V_>([&](auto xy) UGP_LAMBDA { return ugp::sel<Ops>(g, ugp::fst(xy), ugp::snd(xy)); }, ugp::combine(a, b));
    }

    static UGP_INLINE auto guard2(const auto& z) {
        auto okall = Ops::all(test(z));
        if (okall) {
            return z;
        } else {
            return guard(z);
        }
    }

    static UGP_INLINE auto product2(const auto& P, const auto& Q) {
        auto ug_t38 = mul_k_lead(P, Q);
        const auto& p = ug_t38._0;
        const auto& z = ug_t38._1;
        auto big = Ops::any(Ops::not_(Ops::lt(Ops::abs(p), Ops::cmax())));
        auto g = guard2(z);
        return ugp::T2{big, clamp(g)};
    }

    static UGP_COLD auto mul_special_k(auto k, auto x0, auto y0) {
        ugp::bar<Ops>(x0);
        ugp::bar<Ops>(y0);
        auto ug_r = [&]() UGP_LAMBDA {
            auto negy = Ops::neg(y0);
            auto q1 = Ops::mulo(x0, ugp::pbcast0<Ops>(y0));
            auto q2 = Ops::mulo(ugp::pswap<Ops>(x0), ugp::pbcast1<Ops>(y0));
            auto q3 = Ops::mulo(ugp::pswap<Ops>(x0), ugp::pbcast0<Ops>(negy));
            auto q4 = Ops::mulo(x0, ugp::pbcast1<Ops>(negy));
            auto m1 = ugp::sel<Ops>(Ops::unord(q1, q1), Ops::zero(), q1);
            auto m4 = Ops::max(q4, Ops::max(q3, Ops::max(q2, m1)));
            return ugp::cons(ugp::sel<Ops>(Ops::unord(x0, y0), Ops::nan(), m4), ugp::repeat(Ops::zero(), ugp::pred(k)));
        }();
        ugp::bar<Ops>(ug_r);
        return ug_r;
    }

    static UGP_INLINE auto upward_mul_k(const auto& X, const auto& Y) {
        auto bx = Ops::lane0(Ops::le0(ugp::hd(Ops::zero(), ugp::pbcast0<Ops>(X))));
        auto ax = Ops::lane0(Ops::le0(ugp::hd(Ops::zero(), ugp::pbcast1<Ops>(X))));
        auto dy = Ops::lane0(Ops::le0(ugp::hd(Ops::zero(), ugp::pbcast0<Ops>(Y))));
        auto cy = Ops::lane0(Ops::le0(ugp::hd(Ops::zero(), ugp::pbcast1<Ops>(Y))));
        auto nax = (!ax);
        auto nbx = (!bx);
        auto xz = (nax && nbx);
        auto ncy = (!cy);
        auto ndy = (!dy);
        auto yz = (ncy && ndy);
        auto zz = (xz && yz);
        if (!zz) {
            auto xneg = (bx && nax);
            auto yneg = (dy && ncy);
            auto pa = (ax ? ugp::pbcast0<Ops>(X) : ugp::pbcast1<Ops>(X));
            auto pbu = (yneg ? ugp::pbcast1<Ops>(X) : pa);
            auto pbn = (yneg ? ugp::pbcast0<Ops>(X) : pa);
            auto PU = (cy ? ugp::pbcast0<Ops>(X) : pbu);
            auto PN = (cy ? ugp::pbcast1<Ops>(X) : pbn);
            auto qa = (cy ? ugp::pbcast0<Ops>(Y) : ugp::pbcast1<Ops>(Y));
            auto qbu = (xneg ? ugp::pbcast1<Ops>(Y) : qa);
            auto qbn = (xneg ? ugp::pbcast0<Ops>(Y) : qa);
            auto qcu = (ax ? ugp::pbcast0<Ops>(Y) : qbu);
            auto qcn = (ax ? ugp::pbcast1<Ops>(Y) : qbn);
            auto sa = ((ax && cy) || (xneg && yneg));
            auto sb = ((ax && yneg) || (xneg && cy));
            auto qdu = (sb ? ugp::map<V_>([](auto... a) UGP_LAMBDA { return Ops::neg(a...); }, qcu) : qcu);
            auto QU = (sa ? qcu : qdu);
            auto QN = (sa ? ugp::map<V_>([](auto... a) UGP_LAMBDA { return Ops::neg(a...); }, qcn) : qcn);
            auto ug_t39 = product2(ugp::pmk<Ops>(PU, PN), ugp::pmk<Ops>(QU, QN));
            const auto& fbig = ug_t39._0;
            const auto& f = ug_t39._1;
            if (!fbig) {
                return f;
            } else {
                auto k = ugp::len(X);
                auto s = mul_special_k(k, ugp::hd(Ops::zero(), X), ugp::hd(Ops::zero(), Y));
                return s;
            }
        } else {
            auto ug_t40 = product2(ugp::pbcast1<Ops>(X), ugp::pswap<Ops>(Y));
            const auto& kbig = ug_t40._0;
            const auto& kc = ug_t40._1;
            auto ug_t41 = product2(ugp::pbcast0<Ops>(X), Y);
            const auto& hbig = ug_t41._0;
            const auto& hc = ug_t41._1;
            if (!(kbig || hbig)) {
                return lexmax(kc, hc);
            } else {
                auto k = ugp::len(X);
                auto s = mul_special_k(k, ugp::hd(Ops::zero(), X), ugp::hd(Ops::zero(), Y));
                return s;
            }
        }
    }

    static UGP_INLINE auto upward_sqr_k(const auto& X) {
        auto k = ugp::len(X);
        auto bz = Ops::lane0(Ops::le0(ugp::hd(Ops::zero(), ugp::pbcast0<Ops>(X))));
        auto az = Ops::lane0(Ops::le0(ugp::hd(Ops::zero(), ugp::pbcast1<Ops>(X))));
        auto shn = (az ? ugp::pbcast1<Ops>(X) : ugp::pbcast0<Ops>(X));
        auto keep = (az || bz);
        auto khn = (keep ? shn : ugp::repeat(Ops::zero(), k));
        auto PU = lexmax(ugp::pbcast0<Ops>(X), ugp::pbcast1<Ops>(X));
        auto ug_t42 = product2(ugp::pmk<Ops>(PU, khn), ugp::pmk<Ops>(PU, ugp::map<V_>([](auto... a) UGP_LAMBDA { return Ops::neg(a...); }, khn)));
        const auto& fbig = ug_t42._0;
        const auto& f = ug_t42._1;
        if (!fbig) {
            return f;
        } else {
            auto s = mul_special_k(k, ugp::hd(Ops::zero(), X), ugp::hd(Ops::zero(), X));
            return s;
        }
    }

    static UGP_INLINE auto upward_mul_num_k(const auto& X, const auto& t) {
        auto k = ugp::len(X);
        auto tneg = Ops::lane0(Ops::lt(t, Ops::zero()));
        auto P = (tneg ? ugp::pswap<Ops>(X) : X);
        auto ta = Ops::abs_bar(t);
        auto Q = ugp::cons(ta, ugp::repeat(Ops::zero(), ugp::pred(k)));
        auto ug_t43 = product2(P, Q);
        const auto& fbig = ug_t43._0;
        const auto& f = ug_t43._1;
        if (!fbig) {
            return f;
        } else {
            auto ft = Ops::lane0(Ops::lt(ta, Ops::inf()));
            auto tz = Ops::lane0(Ops::eq(t, Ops::zero()));
            auto mt = (tz ? Ops::zero() : Ops::neg(t));
            auto tu = (ft ? t : Ops::inf());
            auto tn = (ft ? mt : Ops::inf());
            auto s = mul_special_k(k, ugp::hd(Ops::zero(), X), ugp::pmk<Ops>(tu, tn));
            return s;
        }
    }

};

// The same networks, plain inline: flattened into the kernels of KernelsF.
template <class Ops>
struct NetF {
    using V_ = typename Ops::V;
    using M_ = typename Ops::M;

    static UGP_NET_F auto two_sum(const auto& a, const auto& b) {
        auto s = Ops::add(a, b);
        auto e1 = Ops::add(Ops::sub(a, s), b);
        auto e2 = Ops::add(Ops::sub(b, s), a);
        return ugp::T2{s, Ops::min(e1, e2)};
    }

    static UGP_NET_F auto fast_two_sum(const auto& a, const auto& b) {
        auto s = Ops::add(a, b);
        return ugp::T2{s, Ops::add(Ops::sub(a, s), b)};
    }

    static UGP_NET_F auto two_sum_nonpos(const auto& a, const auto& b) {
        return fast_two_sum(Ops::min(a, b), Ops::max(a, b));
    }

    static UGP_NET_F auto rusum_from(const auto& acc, const auto& l) {
        if constexpr (UGP_LEN(l) == 0) {
            return acc;
        } else if constexpr (UGP_LEN(l) >= 1) {
            [[maybe_unused]] const auto& t = l[0];
            [[maybe_unused]] auto l_ = ugp::drop<1>(l);
            return rusum_from(Ops::add(acc, t), l_);
        } else {
            static_assert(ugp::never<decltype(l)>, "a match with no clause");
        }
    }

    static UGP_NET_F auto rusum_left(const auto& l) {
        if constexpr (UGP_LEN(l) == 0) {
            return Ops::zero();
        } else if constexpr (UGP_LEN(l) >= 1) {
            [[maybe_unused]] const auto& a = l[0];
            [[maybe_unused]] auto l_ = ugp::drop<1>(l);
            return rusum_from(a, l_);
        } else {
            static_assert(ugp::never<decltype(l)>, "a match with no clause");
        }
    }

    static UGP_NET_F auto rusum_bottom(const auto& l) {
        if constexpr (UGP_LEN(l) == 0) {
            return Ops::zero();
        } else if constexpr (UGP_LEN(l) >= 1) {
            [[maybe_unused]] const auto& a = l[0];
            [[maybe_unused]] auto l_ = ugp::drop<1>(l);
            if constexpr (UGP_LEN(l_) == 0) {
                return a;
            } else if constexpr (UGP_LEN(l_) >= 1) {
                return Ops::add(rusum_bottom(l_), a);
            } else {
                static_assert(ugp::never<decltype(l_)>, "a match with no clause");
            }
        } else {
            static_assert(ugp::never<decltype(l)>, "a match with no clause");
        }
    }

    static UGP_NET_F auto casc(const auto& b, const auto& n, const auto& prev, const auto& j) {
        if constexpr (UGP_V(j) == 0) {
            return std::array<V_, 0>{};
        } else if constexpr (UGP_V(j) >= 1) {
            [[maybe_unused]] auto j_ = ugp::nat<UGP_V(j) - 1>{};
            auto n_ = Ops::sub(n, prev);
            auto c = Ops::add(b, n_);
            return ugp::cons(c, casc(b, n_, c, j_));
        } else {
            static_assert(ugp::never<decltype(j)>, "a match with no clause");
        }
    }

    static UGP_NET_F auto heads(const auto& x0, const auto& y0, const auto& m) {
        auto ug_t1 = two_sum(x0, y0);
        const auto& s = ug_t1._0;
        const auto& c1 = ug_t1._1;
        if constexpr (UGP_V(m) >= 1 && UGP_V(m) >= 2) {
            [[maybe_unused]] auto m__ = ugp::nat<UGP_V(m) - 2>{};
            auto big = Ops::le(Ops::abs(y0), Ops::abs(x0));
            auto a = ugp::sel<Ops>(big, x0, y0);
            auto b = ugp::sel<Ops>(big, y0, x0);
            return ugp::T2{s, ugp::cons(c1, casc(b, Ops::sub(a, s), c1, ugp::succ(m__)))};
        } else {
            return ugp::T2{s, std::array<V_, 1>{c1}};
        }
    }

    static UGP_NET_F auto tsn_from(const auto& acc, const auto& l) {
        if constexpr (UGP_LEN(l) == 0) {
            return ugp::T2{acc, std::array<V_, 0>{}};
        } else if constexpr (UGP_LEN(l) >= 1) {
            [[maybe_unused]] const auto& t = l[0];
            [[maybe_unused]] auto l_ = ugp::drop<1>(l);
            auto ug_t2 = two_sum_nonpos(acc, t);
            const auto& a = ug_t2._0;
            const auto& e = ug_t2._1;
            auto ug_t3 = tsn_from(a, l_);
            const auto& r = ug_t3._0;
            const auto& es = ug_t3._1;
            return ugp::T2{r, ugp::cons(e, es)};
        } else {
            static_assert(ugp::never<decltype(l)>, "a match with no clause");
        }
    }

    static UGP_NET_F auto zipw(const auto& f, const auto& a, const auto& b) {
        if constexpr (UGP_LEN(a) >= 1 && UGP_LEN(b) >= 1) {
            [[maybe_unused]] const auto& x = a[0];
            [[maybe_unused]] auto a_ = ugp::drop<1>(a);
            [[maybe_unused]] const auto& y = b[0];
            [[maybe_unused]] auto b_ = ugp::drop<1>(b);
            return ugp::cons(f(x, y), zipw(f, a_, b_));
        } else {
            return std::array<ugp::T2<V_, V_>, 0>{};
        }
    }

    static UGP_NET_F auto gather(const auto& cs, const auto& ps, const auto& eprev, const auto& carries) {
        if constexpr (UGP_LEN(cs) >= 1 && UGP_LEN(ps) >= 1) {
            [[maybe_unused]] const auto& c = cs[0];
            [[maybe_unused]] auto cs_ = ugp::drop<1>(cs);
            [[maybe_unused]] const auto& s = ps[0]._0;
            [[maybe_unused]] const auto& e = ps[0]._1;
            [[maybe_unused]] auto ps_ = ugp::drop<1>(ps);
            auto ug_t4 = tsn_from(c, ugp::cons(s, ugp::cat(eprev, carries)));
            const auto& t = ug_t4._0;
            const auto& errs = ug_t4._1;
            return ugp::cons(t, gather(cs_, ps_, std::array<V_, 1>{e}, errs));
        } else {
            return std::array<V_, 1>{rusum_left(ugp::cat(eprev, carries))};
        }
    }

    static UGP_NET_F auto vsum(const auto& l) {
        if constexpr (UGP_LEN(l) == 0) {
            return ugp::T2{Ops::zero(), std::array<V_, 0>{}};
        } else if constexpr (UGP_LEN(l) >= 1) {
            [[maybe_unused]] const auto& t = l[0];
            [[maybe_unused]] auto l_ = ugp::drop<1>(l);
            if constexpr (UGP_LEN(l_) == 0) {
                return ugp::T2{t, std::array<V_, 0>{}};
            } else if constexpr (UGP_LEN(l_) >= 1) {
                auto ug_t5 = vsum(l_);
                const auto& v = ug_t5._0;
                const auto& es = ug_t5._1;
                auto ug_t6 = two_sum_nonpos(t, v);
                const auto& v_ = ug_t6._0;
                const auto& w = ug_t6._1;
                return ugp::T2{v_, ugp::cons(w, es)};
            } else {
                static_assert(ugp::never<decltype(l_)>, "a match with no clause");
            }
        } else {
            static_assert(ugp::never<decltype(l)>, "a match with no clause");
        }
    }

    static UGP_NET_F auto renorm(const auto& top, const auto& b, const auto& k) {
        if constexpr (UGP_V(k) == 0) {
            return std::array<V_, 0>{};
        } else if constexpr (UGP_V(k) >= 1 && UGP_V(k) == 1) {
            return std::array<V_, 1>{rusum_bottom(b)};
        } else if constexpr (UGP_V(k) >= 1 && UGP_V(k) >= 2) {
            [[maybe_unused]] auto k1 = ugp::nat<UGP_V(k) - 1>{};
            [[maybe_unused]] auto k__ = ugp::nat<UGP_V(k) - 2>{};
            if constexpr (UGP_LEN(b) == 0) {
                return ugp::repeat(Ops::zero(), ugp::succ(k1));
            } else if constexpr (UGP_LEN(b) >= 1) {
                [[maybe_unused]] const auto& b0 = b[0];
                [[maybe_unused]] auto rest = ugp::drop<1>(b);
                if constexpr (UGP_LEN(rest) == 0) {
                    return ugp::cons(b0, ugp::repeat(Ops::zero(), k1));
                } else if constexpr (UGP_LEN(rest) >= 1) {
                    if constexpr (UGP_V(k__) == 0) {
                        auto ug_t7 = top(b0, rusum_bottom(rest));
                        const auto& z0 = ug_t7._0;
                        const auto& z1 = ug_t7._1;
                        return std::array<V_, 2>{z0, z1};
                    } else if constexpr (UGP_V(k__) >= 1) {
                        auto ug_t8 = vsum(rest);
                        const auto& v = ug_t8._0;
                        const auto& es = ug_t8._1;
                        auto ug_t9 = top(b0, v);
                        const auto& z0 = ug_t9._0;
                        const auto& w1 = ug_t9._1;
                        return ugp::cons(z0, renorm(UGP_FN(two_sum_nonpos), ugp::cons(w1, es), k1));
                    } else {
                        static_assert(ugp::never<decltype(k__)>, "a match with no clause");
                    }
                } else {
                    static_assert(ugp::never<decltype(rest)>, "a match with no clause");
                }
            } else {
                static_assert(ugp::never<decltype(b)>, "a match with no clause");
            }
        } else {
            static_assert(ugp::never<decltype(k)>, "a match with no clause");
        }
    }

    static UGP_NET_F auto add_k_heads(const auto& x, const auto& y) {
        if constexpr (UGP_LEN(x) >= 1 && UGP_LEN(y) >= 1) {
            [[maybe_unused]] const auto& x0 = x[0];
            [[maybe_unused]] auto xs = ugp::drop<1>(x);
            [[maybe_unused]] const auto& y0 = y[0];
            [[maybe_unused]] auto ys = ugp::drop<1>(y);
            if constexpr (UGP_LEN(xs) == 0) {
                auto s = Ops::add(x0, y0);
                return ugp::T2{s, std::array<V_, 1>{s}};
            } else if constexpr (UGP_LEN(xs) >= 1) {
                auto ug_t10 = heads(x0, y0, ugp::len(xs));
                const auto& s0 = ug_t10._0;
                const auto& cs = ug_t10._1;
                auto ps = zipw(UGP_FN(two_sum_nonpos), xs, ys);
                auto ug_s11 = gather(cs, ps, std::array<V_, 0>{}, std::array<V_, 0>{});
                if constexpr (UGP_LEN(ug_s11) >= 1) {
                    [[maybe_unused]] const auto& t1 = ug_s11[0];
                    [[maybe_unused]] auto trest = ugp::drop<1>(ug_s11);
                    auto ug_t12 = two_sum(s0, t1);
                    const auto& v = ug_t12._0;
                    const auto& g = ug_t12._1;
                    return ugp::T2{s0, renorm(UGP_FN(two_sum), ugp::cons(v, ugp::cons(g, trest)), ugp::succ(ugp::len(xs)))};
                } else if constexpr (UGP_LEN(ug_s11) == 0) {
                    return ugp::T2{s0, std::array<V_, 0>{}};
                } else {
                    static_assert(ugp::never<decltype(ug_s11)>, "a match with no clause");
                }
            } else {
                static_assert(ugp::never<decltype(xs)>, "a match with no clause");
            }
        } else {
            return ugp::T2{Ops::zero(), std::array<V_, 0>{}};
        }
    }

    static UGP_NET_F auto test(const auto& z) {
        if constexpr (UGP_LEN(z) >= 1 && UGP_LEN(z) >= 2 && UGP_LEN(z) >= 3) {
            [[maybe_unused]] const auto& a = z[0];
            [[maybe_unused]] auto z_ = ugp::drop<1>(z);
            [[maybe_unused]] const auto& b = z[1];
            return Ops::and_(Ops::eq(Ops::add(a, b), a), test(z_));
        } else {
            return Ops::mtrue();
        }
    }

    static UGP_NET_F auto fallback_two(const auto& z) {
        if constexpr (UGP_LEN(z) == 0) {
            return std::array<V_, 0>{};
        } else if constexpr (UGP_LEN(z) >= 1) {
            [[maybe_unused]] const auto& z0 = z[0];
            [[maybe_unused]] auto rest = ugp::drop<1>(z);
            if constexpr (UGP_LEN(rest) == 0) {
                return std::array<V_, 1>{z0};
            } else if constexpr (UGP_LEN(rest) >= 1) {
                auto ug_t13 = two_sum(z0, rusum_bottom(rest));
                const auto& h = ug_t13._0;
                const auto& l = ug_t13._1;
                return ugp::cons(h, ugp::cons(l, ugp::repeat(Ops::zero(), ugp::pred(ugp::len(rest)))));
            } else {
                static_assert(ugp::never<decltype(rest)>, "a match with no clause");
            }
        } else {
            static_assert(ugp::never<decltype(z)>, "a match with no clause");
        }
    }

    static UGP_NET_F auto safe_n(const auto& n, const auto& z) {
        return ugp::sel<Ops>(test(z), z, [&]() UGP_LAMBDA { if constexpr (UGP_V(n) == 0) { return fallback_two(z); } else if constexpr (UGP_V(n) >= 1) { [[maybe_unused]] auto n_ = ugp::nat<UGP_V(n) - 1>{}; return safe_n(n_, renorm(UGP_FN(two_sum), z, ugp::len(z))); } else { static_assert(ugp::never<decltype(n)>, "a match with no clause"); } }());
    }

    static UGP_COLD_F auto guard(auto z) {
        ugp::bar<Ops>(z);
        auto ug_r = [&]() UGP_LAMBDA {
            return safe_n(ugp::nmax(ugp::nat<1>{}, ugp::sub(ugp::len(z), ugp::nat<2>{})), z);
        }();
        ugp::bar<Ops>(ug_r);
        return ug_r;
    }

    static UGP_NET_F auto clamp(const auto& z) {
        if constexpr (UGP_LEN(z) == 0) {
            return std::array<V_, 0>{};
        } else if constexpr (UGP_LEN(z) >= 1) {
            [[maybe_unused]] const auto& h = z[0];
            [[maybe_unused]] auto t = ugp::drop<1>(z);
            auto mb = Ops::not_(Ops::lt(Ops::abs(h), Ops::cmax()));
            return ugp::cons(h, ugp::map<V_>([&](auto v) UGP_LAMBDA { return ugp::sel<Ops>(mb, Ops::zero(), v); }, t));
        } else {
            static_assert(ugp::never<decltype(z)>, "a match with no clause");
        }
    }

    static UGP_NET_F auto specials_sum(const auto& s0, const auto& g) {
        if constexpr (UGP_LEN(g) == 0) {
            return std::array<V_, 0>{};
        } else if constexpr (UGP_LEN(g) >= 1) {
            [[maybe_unused]] const auto& g0 = g[0];
            [[maybe_unused]] auto gt = ugp::drop<1>(g);
            return clamp(ugp::cons(ugp::sel<Ops>(Ops::eq(s0, Ops::inf()), Ops::inf(), g0), gt));
        } else {
            static_assert(ugp::never<decltype(g)>, "a match with no clause");
        }
    }

    static UGP_NET_F auto upward_add_k(const auto& X, const auto& Y) {
        auto ug_t14 = add_k_heads(X, Y);
        const auto& s0 = ug_t14._0;
        const auto& z = ug_t14._1;
        auto okall = Ops::all(test(z));
        auto g = [&]() UGP_LAMBDA {
            if (okall) {
                return z;
            } else {
                return guard(z);
            }
        }();
        return specials_sum(s0, g);
    }

    static UGP_NET_F auto upward_sub_k(const auto& X, const auto& Y) {
        return upward_add_k(X, ugp::pswap<Ops>(Y));
    }

    static UGP_NET_F auto upward_neg_k(const auto& X) {
        return ugp::pswap<Ops>(X);
    }

    static UGP_NET_F auto upward_add_num_k(const auto& X, const auto& t) {
        auto k = ugp::len(X);
        auto tt = ugp::pmk<Ops>(ugp::cons(t, ugp::repeat(Ops::zero(), ugp::pred(k))), ugp::cons(Ops::neg(t), ugp::repeat(Ops::zero(), ugp::pred(k))));
        auto z = upward_add_k(X, tt);
        auto nf = (!Ops::lane0(Ops::lt(Ops::abs(t), Ops::inf())));
        auto sel_nf = [&](auto x0, auto z_1) UGP_LAMBDA { if constexpr (UGP_LEN(z_1) == 0) { return std::array<V_, 0>{}; } else if constexpr (UGP_LEN(z_1) >= 1) { [[maybe_unused]] const auto& z0 = z_1[0]; [[maybe_unused]] auto zt = ugp::drop<1>(z_1); return ugp::cons((nf ? Ops::add(x0, Ops::inf()) : z0), ugp::map<V_>([&](auto v) UGP_LAMBDA { return (nf ? Ops::zero() : v); }, zt)); } else { static_assert(ugp::never<decltype(z_1)>, "a match with no clause"); } };
        return sel_nf(ugp::hd(Ops::zero(), X), z);
    }

    static UGP_NET_F auto two_sum3(const auto& a, const auto& b) {
        auto s = Ops::add(a, b);
        auto r = Ops::sub(a, s);
        auto ug_t15 = fast_two_sum(r, b);
        const auto& y = ug_t15._0;
        const auto& k = ug_t15._1;
        return ugp::T3{s, y, k};
    }

    static UGP_NET_F auto two_sum3_any(const auto& a, const auto& b) {
        auto m = Ops::le(Ops::abs(b), Ops::abs(a));
        return two_sum3(ugp::sel<Ops>(m, a, b), ugp::sel<Ops>(m, b, a));
    }

    static UGP_NET_F auto ts_from(const auto& acc, const auto& l) {
        if constexpr (UGP_LEN(l) == 0) {
            return ugp::T2{acc, std::array<V_, 0>{}};
        } else if constexpr (UGP_LEN(l) >= 1) {
            [[maybe_unused]] const auto& t = l[0];
            [[maybe_unused]] auto l_ = ugp::drop<1>(l);
            auto ug_t16 = two_sum(acc, t);
            const auto& a = ug_t16._0;
            const auto& e = ug_t16._1;
            auto ug_t17 = ts_from(a, l_);
            const auto& r = ug_t17._0;
            const auto& es = ug_t17._1;
            return ugp::T2{r, ugp::cons(e, es)};
        } else {
            static_assert(ugp::never<decltype(l)>, "a match with no clause");
        }
    }

    static UGP_NET_F auto ts3_from(const auto& acc, const auto& l) {
        if constexpr (UGP_LEN(l) == 0) {
            return ugp::T2{acc, std::array<V_, 0>{}};
        } else if constexpr (UGP_LEN(l) >= 1) {
            [[maybe_unused]] const auto& t = l[0];
            [[maybe_unused]] auto l_ = ugp::drop<1>(l);
            auto ug_t18 = two_sum3_any(acc, t);
            const auto& a = ug_t18._0;
            const auto& y = ug_t18._1;
            const auto& k = ug_t18._2;
            auto ug_t19 = ts3_from(a, l_);
            const auto& r = ug_t19._0;
            const auto& es = ug_t19._1;
            return ugp::T2{r, ugp::cons(y, ugp::cons(k, es))};
        } else {
            static_assert(ugp::never<decltype(l)>, "a match with no clause");
        }
    }

    static UGP_NET_F auto mterm(const auto& P, const auto& Q, const auto& i, const auto& j) {
        return Ops::mulo(ugp::nth(i, P, Ops::zero()), ugp::nth(j, Q, Ops::zero()));
    }

    static UGP_NET_F auto eterm(const auto& P, const auto& Q, const auto& i, const auto& j) {
        return Ops::fms(ugp::nth(i, P, Ops::zero()), ugp::nth(j, Q, Ops::zero()), mterm(P, Q, i, j));
    }

    static UGP_NET_F auto lerrs(const auto& P, const auto& Q, const auto& j) {
        return ugp::smap_v<V_>([&](auto i) UGP_LAMBDA { return eterm(P, Q, i, ugp::sub(ugp::pred(j), i)); }, ugp::seq(ugp::nat<0>{}, j));
    }

    static UGP_NET_F auto level(const auto& P, const auto& Q, const auto& k, const auto& j, const auto& carries) {
        auto use3 = ugp::leb(j, ugp::sub(k, ugp::nat<3>{}));
        auto ug_t20 = two_sum_nonpos(mterm(P, Q, ugp::nat<0>{}, j), mterm(P, Q, j, ugp::nat<0>{}));
        const auto& pa0 = ug_t20._0;
        const auto& c1 = ug_t20._1;
        auto ps = ugp::smap_v<V_>([&](auto i) UGP_LAMBDA { return mterm(P, Q, i, ugp::sub(j, i)); }, ugp::seq(ugp::nat<1>{}, ugp::pred(j)));
        auto ug_t21 = [&]() UGP_LAMBDA { if constexpr (UGP_V(use3)) { return ts3_from(pa0, ps); } else { return ts_from(pa0, ps); } }();
        const auto& pa = ug_t21._0;
        const auto& c2 = ug_t21._1;
        auto L = ugp::cat(lerrs(P, Q, j), carries);
        auto ug_t22 = tsn_from(ugp::hd(Ops::zero(), L), ugp::tl(L));
        const auto& ea = ug_t22._0;
        const auto& c3 = ug_t22._1;
        auto ug_t26 = [&]() UGP_LAMBDA { if constexpr (UGP_LEN(ps) == 0) { auto ug_t23 = two_sum_nonpos(pa, ea); const auto& s = ug_t23._0; const auto& e = ug_t23._1; return ugp::T2{s, std::array<V_, 1>{e}}; } else if constexpr (UGP_LEN(ps) >= 1) { if constexpr (UGP_V(use3)) { auto ug_t24 = two_sum3_any(pa, ea); const auto& s = ug_t24._0; const auto& y = ug_t24._1; const auto& k3 = ug_t24._2; return ugp::T2{s, std::array<V_, 2>{y, k3}}; } else { auto ug_t25 = two_sum(pa, ea); const auto& s = ug_t25._0; const auto& e = ug_t25._1; return ugp::T2{s, std::array<V_, 1>{e}}; } } else { static_assert(ugp::never<decltype(ps)>, "a match with no clause"); } }();
        const auto& acc = ug_t26._0;
        const auto& c4 = ug_t26._1;
        return ugp::T2{acc, ugp::cons(c1, ugp::cat(c2, ugp::cat(c3, c4)))};
    }

    static UGP_NET_F auto levels(const auto& P, const auto& Q, const auto& k, const auto& j, const auto& n, const auto& carries) {
        if constexpr (UGP_V(n) == 0) {
            return ugp::T2{std::array<V_, 0>{}, carries};
        } else if constexpr (UGP_V(n) >= 1) {
            [[maybe_unused]] auto n_ = ugp::nat<UGP_V(n) - 1>{};
            auto ug_t27 = level(P, Q, k, j, carries);
            const auto& t = ug_t27._0;
            const auto& c = ug_t27._1;
            auto ug_t28 = levels(P, Q, k, ugp::succ(j), n_, c);
            const auto& ts = ug_t28._0;
            const auto& c_ = ug_t28._1;
            return ugp::T2{ugp::cons(t, ts), c_};
        } else {
            static_assert(ugp::never<decltype(n)>, "a match with no clause");
        }
    }

    static UGP_NET_F auto chain_pairs(const auto& k) {
        return ugp::sflat_map([&](auto lev) UGP_LAMBDA { return ugp::sflat_map([&](auto i) UGP_LAMBDA { if constexpr (UGP_V(ugp::sand(ugp::leb(i, lev), ugp::ltb(ugp::sub(lev, i), k)))) { return ugp::slist_of(ugp::T2{i, ugp::sub(lev, i)}); } else { return ugp::slist_of(); } }, ugp::srev(ugp::seq(ugp::nat<0>{}, k))); }, ugp::srev(ugp::seq(ugp::sub(k, ugp::nat<1>{}), k)));
    }

    static UGP_NET_F auto chain(const auto& P, const auto& Q, const auto& k) {
        auto ug_s29 = chain_pairs(k);
        if constexpr (UGP_LEN(ug_s29) == 0) {
            return Ops::zero();
        } else if constexpr (UGP_LEN(ug_s29) >= 1) {
            [[maybe_unused]] auto ij = ugp::sat<0>(ug_s29);
            [[maybe_unused]] auto rest = ugp::sdrop<1>(ug_s29);
            return ugp::sfold([&](auto c, auto ij_1) UGP_LAMBDA { return Ops::fma(ugp::nth(ugp::fst(ij_1), P, Ops::zero()), ugp::nth(ugp::snd(ij_1), Q, Ops::zero()), c); }, rest, Ops::mulo(ugp::nth(ugp::fst(ij), P, Ops::zero()), ugp::nth(ugp::snd(ij), Q, Ops::zero())));
        } else {
            static_assert(ugp::never<decltype(ug_s29)>, "a match with no clause");
        }
    }

    static UGP_NET_F auto vsum_m(const auto& n, const auto& l) {
        if constexpr (UGP_LEN(l) == 0) {
            return ugp::T2{Ops::zero(), std::array<V_, 0>{}};
        } else if constexpr (UGP_LEN(l) >= 1) {
            [[maybe_unused]] const auto& t = l[0];
            [[maybe_unused]] auto l_ = ugp::drop<1>(l);
            if constexpr (UGP_LEN(l_) == 0) {
                return ugp::T2{t, std::array<V_, 0>{}};
            } else if constexpr (UGP_LEN(l_) >= 1) {
                auto ug_t30 = vsum_m(ugp::pred(n), l_);
                const auto& v = ug_t30._0;
                const auto& es = ug_t30._1;
                if constexpr (UGP_V(n) == 0) {
                    auto ug_t31 = two_sum(t, v);
                    const auto& v_ = ug_t31._0;
                    const auto& w = ug_t31._1;
                    return ugp::T2{v_, ugp::cons(w, es)};
                } else if constexpr (UGP_V(n) >= 1) {
                    auto ug_t32 = two_sum3_any(t, v);
                    const auto& s = ug_t32._0;
                    const auto& y = ug_t32._1;
                    const auto& k3 = ug_t32._2;
                    return ugp::T2{s, ugp::cons(y, ugp::cons(k3, es))};
                } else {
                    static_assert(ugp::never<decltype(n)>, "a match with no clause");
                }
            } else {
                static_assert(ugp::never<decltype(l_)>, "a match with no clause");
            }
        } else {
            static_assert(ugp::never<decltype(l)>, "a match with no clause");
        }
    }

    static UGP_NET_F auto renorm_mul(const auto& b, const auto& k) {
        if constexpr (UGP_V(k) == 0) {
            return std::array<V_, 0>{};
        } else if constexpr (UGP_V(k) >= 1 && UGP_V(k) == 1) {
            return std::array<V_, 1>{rusum_bottom(b)};
        } else if constexpr (UGP_V(k) >= 1 && UGP_V(k) >= 2) {
            [[maybe_unused]] auto k__ = ugp::nat<UGP_V(k) - 2>{};
            if constexpr (UGP_LEN(b) == 0) {
                return ugp::repeat(Ops::zero(), k);
            } else if constexpr (UGP_LEN(b) >= 1) {
                [[maybe_unused]] const auto& b0 = b[0];
                [[maybe_unused]] auto rest = ugp::drop<1>(b);
                if constexpr (UGP_LEN(rest) == 0) {
                    return ugp::cons(b0, ugp::repeat(Ops::zero(), ugp::succ(k__)));
                } else if constexpr (UGP_LEN(rest) >= 1) {
                    if constexpr (UGP_V(k__) == 0) {
                        auto ug_t33 = fast_two_sum(b0, rusum_bottom(rest));
                        const auto& z0 = ug_t33._0;
                        const auto& z1 = ug_t33._1;
                        return std::array<V_, 2>{z0, z1};
                    } else if constexpr (UGP_V(k__) >= 1) {
                        [[maybe_unused]] auto k3 = ugp::nat<UGP_V(k__) - 1>{};
                        auto ug_t34 = vsum_m(k3, rest);
                        const auto& v = ug_t34._0;
                        const auto& es = ug_t34._1;
                        auto ug_t35 = fast_two_sum(b0, v);
                        const auto& z0 = ug_t35._0;
                        const auto& w1 = ug_t35._1;
                        return ugp::cons(z0, renorm(UGP_FN(two_sum_nonpos), ugp::cons(w1, es), ugp::succ(k__)));
                    } else {
                        static_assert(ugp::never<decltype(k__)>, "a match with no clause");
                    }
                } else {
                    static_assert(ugp::never<decltype(rest)>, "a match with no clause");
                }
            } else {
                static_assert(ugp::never<decltype(b)>, "a match with no clause");
            }
        } else {
            static_assert(ugp::never<decltype(k)>, "a match with no clause");
        }
    }

    static UGP_NET_F auto mul_k_lead(const auto& P, const auto& Q) {
        auto ug_s36 = ugp::len(P);
        if constexpr (UGP_V(ug_s36) == 0) {
            return ugp::T2{Ops::zero(), std::array<V_, 0>{}};
        } else if constexpr (UGP_V(ug_s36) >= 1 && UGP_V(ug_s36) == 1) {
            auto p = Ops::mulo(ugp::nth(ugp::nat<0>{}, P, Ops::zero()), ugp::nth(ugp::nat<0>{}, Q, Ops::zero()));
            return ugp::T2{p, std::array<V_, 1>{p}};
        } else if constexpr (UGP_V(ug_s36) >= 1 && UGP_V(ug_s36) >= 2) {
            [[maybe_unused]] auto k2 = ugp::nat<UGP_V(ug_s36) - 2>{};
            auto p = mterm(P, Q, ugp::nat<0>{}, ugp::nat<0>{});
            auto ug_t37 = levels(P, Q, ugp::succ(ugp::succ(k2)), ugp::nat<1>{}, k2, std::array<V_, 0>{});
            const auto& ts = ug_t37._0;
            const auto& carries = ug_t37._1;
            auto tlast = rusum_left(ugp::cons(chain(P, Q, ugp::succ(ugp::succ(k2))), ugp::cat(lerrs(P, Q, ugp::succ(k2)), carries)));
            return ugp::T2{p, renorm_mul(ugp::cons(p, ugp::cat(ts, std::array<V_, 1>{tlast})), ugp::succ(ugp::succ(k2)))};
        } else {
            static_assert(ugp::never<decltype(ug_s36)>, "a match with no clause");
        }
    }

    static UGP_NET_F auto lex_gt(const auto& a, const auto& b) {
        if constexpr (UGP_LEN(a) == 1 && UGP_LEN(b) == 1) {
            [[maybe_unused]] const auto& x = a[0];
            [[maybe_unused]] const auto& y = b[0];
            return Ops::lt(y, x);
        } else if constexpr (UGP_LEN(a) >= 1 && UGP_LEN(b) >= 1) {
            [[maybe_unused]] const auto& x = a[0];
            [[maybe_unused]] auto a_ = ugp::drop<1>(a);
            [[maybe_unused]] const auto& y = b[0];
            [[maybe_unused]] auto b_ = ugp::drop<1>(b);
            return Ops::or_(Ops::lt(y, x), Ops::and_(Ops::eq(x, y), lex_gt(a_, b_)));
        } else {
            return Ops::mfalse();
        }
    }

    static UGP_NET_F auto lexmax(const auto& a, const auto& b) {
        auto g = lex_gt(a, b);
        return ugp::map<V_>([&](auto xy) UGP_LAMBDA { return ugp::sel<Ops>(g, ugp::fst(xy), ugp::snd(xy)); }, ugp::combine(a, b));
    }

    static UGP_NET_F auto guard2(const auto& z) {
        auto okall = Ops::all(test(z));
        if (okall) {
            return z;
        } else {
            return guard(z);
        }
    }

    static UGP_NET_F auto product2(const auto& P, const auto& Q) {
        auto ug_t38 = mul_k_lead(P, Q);
        const auto& p = ug_t38._0;
        const auto& z = ug_t38._1;
        auto big = Ops::any(Ops::not_(Ops::lt(Ops::abs(p), Ops::cmax())));
        auto g = guard2(z);
        return ugp::T2{big, clamp(g)};
    }

    static UGP_COLD_F auto mul_special_k(auto k, auto x0, auto y0) {
        ugp::bar<Ops>(x0);
        ugp::bar<Ops>(y0);
        auto ug_r = [&]() UGP_LAMBDA {
            auto negy = Ops::neg(y0);
            auto q1 = Ops::mulo(x0, ugp::pbcast0<Ops>(y0));
            auto q2 = Ops::mulo(ugp::pswap<Ops>(x0), ugp::pbcast1<Ops>(y0));
            auto q3 = Ops::mulo(ugp::pswap<Ops>(x0), ugp::pbcast0<Ops>(negy));
            auto q4 = Ops::mulo(x0, ugp::pbcast1<Ops>(negy));
            auto m1 = ugp::sel<Ops>(Ops::unord(q1, q1), Ops::zero(), q1);
            auto m4 = Ops::max(q4, Ops::max(q3, Ops::max(q2, m1)));
            return ugp::cons(ugp::sel<Ops>(Ops::unord(x0, y0), Ops::nan(), m4), ugp::repeat(Ops::zero(), ugp::pred(k)));
        }();
        ugp::bar<Ops>(ug_r);
        return ug_r;
    }

    static UGP_NET_F auto upward_mul_k(const auto& X, const auto& Y) {
        auto bx = Ops::lane0(Ops::le0(ugp::hd(Ops::zero(), ugp::pbcast0<Ops>(X))));
        auto ax = Ops::lane0(Ops::le0(ugp::hd(Ops::zero(), ugp::pbcast1<Ops>(X))));
        auto dy = Ops::lane0(Ops::le0(ugp::hd(Ops::zero(), ugp::pbcast0<Ops>(Y))));
        auto cy = Ops::lane0(Ops::le0(ugp::hd(Ops::zero(), ugp::pbcast1<Ops>(Y))));
        auto nax = (!ax);
        auto nbx = (!bx);
        auto xz = (nax && nbx);
        auto ncy = (!cy);
        auto ndy = (!dy);
        auto yz = (ncy && ndy);
        auto zz = (xz && yz);
        if (!zz) {
            auto xneg = (bx && nax);
            auto yneg = (dy && ncy);
            auto pa = (ax ? ugp::pbcast0<Ops>(X) : ugp::pbcast1<Ops>(X));
            auto pbu = (yneg ? ugp::pbcast1<Ops>(X) : pa);
            auto pbn = (yneg ? ugp::pbcast0<Ops>(X) : pa);
            auto PU = (cy ? ugp::pbcast0<Ops>(X) : pbu);
            auto PN = (cy ? ugp::pbcast1<Ops>(X) : pbn);
            auto qa = (cy ? ugp::pbcast0<Ops>(Y) : ugp::pbcast1<Ops>(Y));
            auto qbu = (xneg ? ugp::pbcast1<Ops>(Y) : qa);
            auto qbn = (xneg ? ugp::pbcast0<Ops>(Y) : qa);
            auto qcu = (ax ? ugp::pbcast0<Ops>(Y) : qbu);
            auto qcn = (ax ? ugp::pbcast1<Ops>(Y) : qbn);
            auto sa = ((ax && cy) || (xneg && yneg));
            auto sb = ((ax && yneg) || (xneg && cy));
            auto qdu = (sb ? ugp::map<V_>([](auto... a) UGP_LAMBDA { return Ops::neg(a...); }, qcu) : qcu);
            auto QU = (sa ? qcu : qdu);
            auto QN = (sa ? ugp::map<V_>([](auto... a) UGP_LAMBDA { return Ops::neg(a...); }, qcn) : qcn);
            auto ug_t39 = product2(ugp::pmk<Ops>(PU, PN), ugp::pmk<Ops>(QU, QN));
            const auto& fbig = ug_t39._0;
            const auto& f = ug_t39._1;
            if (!fbig) {
                return f;
            } else {
                auto k = ugp::len(X);
                auto s = mul_special_k(k, ugp::hd(Ops::zero(), X), ugp::hd(Ops::zero(), Y));
                return s;
            }
        } else {
            auto ug_t40 = product2(ugp::pbcast1<Ops>(X), ugp::pswap<Ops>(Y));
            const auto& kbig = ug_t40._0;
            const auto& kc = ug_t40._1;
            auto ug_t41 = product2(ugp::pbcast0<Ops>(X), Y);
            const auto& hbig = ug_t41._0;
            const auto& hc = ug_t41._1;
            if (!(kbig || hbig)) {
                return lexmax(kc, hc);
            } else {
                auto k = ugp::len(X);
                auto s = mul_special_k(k, ugp::hd(Ops::zero(), X), ugp::hd(Ops::zero(), Y));
                return s;
            }
        }
    }

    static UGP_NET_F auto upward_sqr_k(const auto& X) {
        auto k = ugp::len(X);
        auto bz = Ops::lane0(Ops::le0(ugp::hd(Ops::zero(), ugp::pbcast0<Ops>(X))));
        auto az = Ops::lane0(Ops::le0(ugp::hd(Ops::zero(), ugp::pbcast1<Ops>(X))));
        auto shn = (az ? ugp::pbcast1<Ops>(X) : ugp::pbcast0<Ops>(X));
        auto keep = (az || bz);
        auto khn = (keep ? shn : ugp::repeat(Ops::zero(), k));
        auto PU = lexmax(ugp::pbcast0<Ops>(X), ugp::pbcast1<Ops>(X));
        auto ug_t42 = product2(ugp::pmk<Ops>(PU, khn), ugp::pmk<Ops>(PU, ugp::map<V_>([](auto... a) UGP_LAMBDA { return Ops::neg(a...); }, khn)));
        const auto& fbig = ug_t42._0;
        const auto& f = ug_t42._1;
        if (!fbig) {
            return f;
        } else {
            auto s = mul_special_k(k, ugp::hd(Ops::zero(), X), ugp::hd(Ops::zero(), X));
            return s;
        }
    }

    static UGP_NET_F auto upward_mul_num_k(const auto& X, const auto& t) {
        auto k = ugp::len(X);
        auto tneg = Ops::lane0(Ops::lt(t, Ops::zero()));
        auto P = (tneg ? ugp::pswap<Ops>(X) : X);
        auto ta = Ops::abs_bar(t);
        auto Q = ugp::cons(ta, ugp::repeat(Ops::zero(), ugp::pred(k)));
        auto ug_t43 = product2(P, Q);
        const auto& fbig = ug_t43._0;
        const auto& f = ug_t43._1;
        if (!fbig) {
            return f;
        } else {
            auto ft = Ops::lane0(Ops::lt(ta, Ops::inf()));
            auto tz = Ops::lane0(Ops::eq(t, Ops::zero()));
            auto mt = (tz ? Ops::zero() : Ops::neg(t));
            auto tu = (ft ? t : Ops::inf());
            auto tn = (ft ? mt : Ops::inf());
            auto s = mul_special_k(k, ugp::hd(Ops::zero(), X), ugp::pmk<Ops>(tu, tn));
            return s;
        }
    }

};

// The kernels, every call forced inline.
template <class Ops, int K>
struct KernelsI {
    using N = Net<Ops>;
    using V = typename Ops::V;
    using S = typename Ops::S;
    using St = std::array<V, K>;

    static UGP_INLINE St add(St x, St y) {
        ugp::bar<Ops>(x);   // the pin of the inputs
        ugp::bar<Ops>(y);
        St z = N::upward_add_k(x, y);
        ugp::bar<Ops>(z);
        return z;
    }

    static UGP_INLINE St sub(St x, St y) {
        ugp::bar<Ops>(x);   // the pin of the inputs
        ugp::bar<Ops>(y);
        St z = N::upward_sub_k(x, y);
        ugp::bar<Ops>(z);
        return z;
    }

    static UGP_INLINE St neg(St x) {
        St z = N::upward_neg_k(x);
        return z;
    }

    static UGP_INLINE St add_num(St x, S t) {
        ugp::bar<Ops>(x);   // the pin of the inputs
        Ops::barrier_s(t);
        St z = N::upward_add_num_k(x, Ops::splat(t));
        ugp::bar<Ops>(z);
        return z;
    }

    static UGP_INLINE St mul(St x, St y) {
        ugp::bar<Ops>(x);   // the pin of the inputs
        ugp::bar<Ops>(y);
        St z = N::upward_mul_k(x, y);
        ugp::bar<Ops>(z);
        return z;
    }

    static UGP_INLINE St mul_num(St x, S t) {
        ugp::bar<Ops>(x);   // the pin of the inputs
        Ops::barrier_s(t);
        St z = N::upward_mul_num_k(x, Ops::splat(t));
        ugp::bar<Ops>(z);
        return z;
    }

    static UGP_INLINE St sqr(St x) {
        ugp::bar<Ops>(x);   // the pin of the inputs
        St z = N::upward_sqr_k(x);
        ugp::bar<Ops>(z);
        return z;
    }

    static UGP_INLINE St mul_special(St x, St y) {
        ugp::bar<Ops>(x);   // the pin of the inputs
        ugp::bar<Ops>(y);
        St z = N::mul_special_k(ugp::nat<K>{}, x[0], y[0]);
        ugp::bar<Ops>(z);
        return z;
    }

};

// The kernels that round, each flattening NetF in a function of its own; neg is KernelsI's.
template <class Ops, int K>
struct KernelsF : KernelsI<Ops, K> {
    using N = NetF<Ops>;
    using V = typename Ops::V;
    using S = typename Ops::S;
    using St = std::array<V, K>;

    static UGP_ENTRY_F St add(St x, St y) {
        ugp::bar<Ops>(x);   // the pin of the inputs
        ugp::bar<Ops>(y);
        St z = N::upward_add_k(x, y);
        ugp::bar<Ops>(z);
        return z;
    }

    static UGP_ENTRY_F St sub(St x, St y) {
        ugp::bar<Ops>(x);   // the pin of the inputs
        ugp::bar<Ops>(y);
        St z = N::upward_sub_k(x, y);
        ugp::bar<Ops>(z);
        return z;
    }

    static UGP_ENTRY_F St add_num(St x, S t) {
        ugp::bar<Ops>(x);   // the pin of the inputs
        Ops::barrier_s(t);
        St z = N::upward_add_num_k(x, Ops::splat(t));
        ugp::bar<Ops>(z);
        return z;
    }

    static UGP_ENTRY_F St mul(St x, St y) {
        ugp::bar<Ops>(x);   // the pin of the inputs
        ugp::bar<Ops>(y);
        St z = N::upward_mul_k(x, y);
        ugp::bar<Ops>(z);
        return z;
    }

    static UGP_ENTRY_F St mul_num(St x, S t) {
        ugp::bar<Ops>(x);   // the pin of the inputs
        Ops::barrier_s(t);
        St z = N::upward_mul_num_k(x, Ops::splat(t));
        ugp::bar<Ops>(z);
        return z;
    }

    static UGP_ENTRY_F St sqr(St x) {
        ugp::bar<Ops>(x);   // the pin of the inputs
        St z = N::upward_sqr_k(x);
        ugp::bar<Ops>(z);
        return z;
    }

    static UGP_ENTRY_F St mul_special(St x, St y) {
        ugp::bar<Ops>(x);   // the pin of the inputs
        ugp::bar<Ops>(y);
        St z = N::mul_special_k(ugp::nat<K>{}, x[0], y[0]);
        ugp::bar<Ops>(z);
        return z;
    }

};

template <class Ops, int K>
struct Kernels : std::conditional_t<(K < UGP_FLATTEN_FROM), KernelsI<Ops, K>, KernelsF<Ops, K>> {
    static_assert(K >= 2, "K >= 2");
};

}  // namespace ugp

#if defined(__GNUC__) && !defined(__clang__)
#pragma GCC diagnostic pop  // the prelude's push
#endif
