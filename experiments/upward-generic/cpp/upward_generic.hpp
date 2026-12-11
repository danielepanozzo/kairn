// The round-up interval of K limbs for any K >= 2 at compile time: a prototype (step K1 of the
// generic-k probe, C++ side). Not part of the library.
//
// The networks and the kernels are transcribed operation for operation from the description
// gen/kairn_gen/upward_k.py (its blocks two_sum ... lexmax and its kernels kernel_add ...
// kernel_sqr): the same operations, the same operand order, the same order of statements, with K a
// template parameter where the module has its constant K. At K = 4 the results are those of the
// shipped kernels of include/kairn/gen/upward4.hpp bit for bit (add, sub, neg, mul, sqr; checked by
// check_b64.cpp), but for the payload of a NaN, which the comparisons treat as one value.
//
// Two departures from the description, both stated where they occur:
// - add_num and mul_num compute with actual +0 limbs: x + (t, +0, ..., +0) and P times
//   (|t|, +0, ..., +0), where the module folds the operations with a zero operand at trace time
//   (its ZERO). The selects for a t that is not finite are the module's. These are the networks the
//   Rocq model of the generic-k probe is about; the shipped kernels of four limbs are the folded
//   ones (the two agree in value and state, not in bits).
// - The selects whose mask is one scalar test (the guard's "both lanes pass", the product's case
//   table, the slow paths) are branches, as the shipped kernels print them (a fix-up and its cold
//   function): the selected values are the same, only the work not selected is skipped.
//
// The networks are written once over a policy O of operations on a pair V (lane 0 the upper
// bound's limb, lane 1 the negated lower bound's; both lanes run the same network) and its mask M:
// - RegOps: one register of two lanes, x86-64 SSE2 with FMA (min_nl _mm_min_pd, max_nl
//   _mm_max_pd) or arm64 NEON (FMINNM, FMAXNM, the sign tests on the bits), as the shipped
//   kernels print each operation (include/kairn/gen/upward4.hpp);
// - NumbersOps<A>: two numbers, every operation a scalar one of the arithmetic A: hardware double
//   or float rounded upward by the mode (min_nl a < b ? a : b, max_nl a > b ? a : b, le0 a <= 0),
//   or the emulated format of tiny.hpp (the same forms).
// Every operation that rounds runs under the rounding mode upward (hardware) or rounds upward
// (emulated). Barriers (an empty asm statement on a register) on the inputs, the outputs, each sign
// change that reaches a rounded operation and each product that feeds a sum (rules U4' and U8 of
// docs/developer/design/upward-k.md, "Barriers"), so that nothing is folded or moved across a change
// of the rounding mode and no product is contracted.
//
// Loops over limbs are expanded at compile time (each, each_down below): no loop is left to the
// compiler's unrolling, every index is a constant (README.md, "Unrolling").
#pragma once

#include <array>
#include <bit>
#include <cmath>
#include <cstdint>
#include <limits>
#include <type_traits>
#include <utility>

#if defined(__x86_64__)
#include <immintrin.h>
#elif defined(__aarch64__)
#include <arm_neon.h>
#endif

#define UG_INLINE inline __attribute__((always_inline))
#define UG_COLD __attribute__((noinline, cold))

#if defined(__x86_64__)
#define UG_BARRIER(v) __asm__ __volatile__("" : "+x"(v))
#elif defined(__aarch64__)
#define UG_BARRIER(v) __asm__ __volatile__("" : "+w"(v))
#else
#define UG_BARRIER(v) __asm__ __volatile__("" : "+m"(v))
#endif

namespace ug {

// --------------------------------------------------------------------------------------------
// The policies of operations

// Two numbers and two booleans: the two-number form.
template <class S>
struct Two {
    S u, n;
};
struct Mask2 {
    bool u, n;
};

// The scalar arithmetic of the hardware, rounded by the current mode (upward in every scope of the
// programs here). With -frounding-math the compiler neither folds nor reorders these.
template <class T>
struct HardArith {
    using S = T;
    static UG_INLINE T add(T a, T b) { return a + b; }
    static UG_INLINE T sub(T a, T b) { return a - b; }
    static UG_INLINE T mul(T a, T b) { return a * b; }
    static UG_INLINE T fma(T a, T b, T c) { return __builtin_fma(a, b, c); }
    static UG_INLINE T fms(T a, T b, T c) { return __builtin_fma(a, b, -c); }
    static UG_INLINE T omega() { return std::numeric_limits<T>::max(); }
    static UG_INLINE void barrier(T& v) { UG_BARRIER(v); }
};
template <>
UG_INLINE float HardArith<float>::fma(float a, float b, float c) { return __builtin_fmaf(a, b, c); }
template <>
UG_INLINE float HardArith<float>::fms(float a, float b, float c) { return __builtin_fmaf(a, b, -c); }

// The two-number form over a scalar arithmetic A (HardArith<T>, or tiny::Arith).
template <class A>
struct NumbersOps {
    using S = typename A::S;
    using V = Two<S>;
    using M = Mask2;
    static constexpr S inf_s = std::numeric_limits<S>::infinity();

    static UG_INLINE V add(V a, V b) { return {A::add(a.u, b.u), A::add(a.n, b.n)}; }
    static UG_INLINE V sub(V a, V b) { return {A::sub(a.u, b.u), A::sub(a.n, b.n)}; }
    static UG_INLINE V mul(V a, V b) { return {A::mul(a.u, b.u), A::mul(a.n, b.n)}; }
    static UG_INLINE V fma(V a, V b, V c) { return {A::fma(a.u, b.u, c.u), A::fma(a.n, b.n, c.n)}; }
    static UG_INLINE V fms(V a, V b, V c) { return {A::fms(a.u, b.u, c.u), A::fms(a.n, b.n, c.n)}; }
    // min_nl and max_nl in the form of the two-number kernels (interp.py min_sel, max_sel).
    static UG_INLINE S min1(S a, S b) { return a < b ? a : b; }
    static UG_INLINE S max1(S a, S b) { return a > b ? a : b; }
    static UG_INLINE V min(V a, V b) { return {min1(a.u, b.u), min1(a.n, b.n)}; }
    static UG_INLINE V max(V a, V b) { return {max1(a.u, b.u), max1(a.n, b.n)}; }
    static UG_INLINE S abs1(S a) { return std::bit_cast<S>(std::bit_cast<bits_t>(a) & ~sign_bit); }
    static UG_INLINE V abs(V a) { return {abs1(a.u), abs1(a.n)}; }
    static UG_INLINE M lt(V a, V b) { return {a.u < b.u, a.n < b.n}; }
    static UG_INLINE M le(V a, V b) { return {a.u <= b.u, a.n <= b.n}; }
    static UG_INLINE M eq(V a, V b) { return {a.u == b.u, a.n == b.n}; }
    static UG_INLINE M le0(V a) { return {a.u <= S(0), a.n <= S(0)}; }
    // not(lt(abs(a), const max)), one fused test.
    static UG_INLINE M big(V a) { return {!(abs1(a.u) < A::omega()), !(abs1(a.n) < A::omega())}; }
    static UG_INLINE M eq_inf(V a) { return {a.u == inf_s, a.n == inf_s}; }
    static UG_INLINE M unord(V a, V b) { return {a.u != a.u || b.u != b.u, a.n != a.n || b.n != b.n}; }
    static UG_INLINE M and_(M a, M b) { return {a.u && b.u, a.n && b.n}; }
    static UG_INLINE M or_(M a, M b) { return {a.u || b.u, a.n || b.n}; }
    static UG_INLINE M not_(M a) { return {!a.u, !a.n}; }
    static UG_INLINE V sel(M m, V a, V b) { return {m.u ? a.u : b.u, m.n ? a.n : b.n}; }
    static UG_INLINE V sel(bool m, V a, V b) { return m ? a : b; }
    // sel(e, const nan, v), as the two-number kernels print it.
    static UG_INLINE V sel_nan(M e, V v) {
        return {e.u ? std::numeric_limits<S>::quiet_NaN() : v.u, e.n ? std::numeric_limits<S>::quiet_NaN() : v.n};
    }
    static UG_INLINE V swap(V a) { return {a.n, a.u}; }
    static UG_INLINE V bcast0(V a) { return {a.u, a.u}; }
    static UG_INLINE V bcast1(V a) { return {a.n, a.n}; }
    static UG_INLINE V lanes01(V a, V b) { return {a.u, b.n}; }   // lane 0 of a, lane 1 of b
    static UG_INLINE V neg_lane0(V a) {
        V r{-a.u, a.n};
        barrier(r);
        return r;
    }
    static UG_INLINE V neg_lane1(V a) {
        V r{a.u, -a.n};
        barrier(r);
        return r;
    }
    static UG_INLINE V neg(V a) {
        V r{-a.u, -a.n};
        barrier(r);
        return r;
    }
    static UG_INLINE bool lane0(M m) { return m.u; }
    static UG_INLINE bool lane1(M m) { return m.n; }
    static UG_INLINE bool all(M m) { return m.u & m.n; }
    static UG_INLINE bool any(M m) { return m.u | m.n; }
    static UG_INLINE V zero() { return {S(0), S(0)}; }
    static UG_INLINE V inf() { return {inf_s, inf_s}; }
    static UG_INLINE V make(S u, S n) { return {u, n}; }
    static UG_INLINE V splat(S s) { return {s, s}; }
    static UG_INLINE void barrier(V& v) {
        A::barrier(v.u);
        A::barrier(v.n);
    }
    static UG_INLINE void barrier_s(S& v) { A::barrier(v); }
    static UG_INLINE S upper(V v) { return v.u; }
    static UG_INLINE S nlower(V v) { return v.n; }

  private:
    using bits_t = std::conditional_t<sizeof(S) == 8, std::uint64_t, std::uint32_t>;
    static constexpr bits_t sign_bit = bits_t(1) << (8 * sizeof(S) - 1);
};

#if defined(__x86_64__) && defined(__FMA__)
// One SSE2 register of two doubles, with FMA: each operation as include/kairn/gen/upward4.hpp prints
// it in its form SSE2. (Without FMA, -mfma, the register form is not defined; the two-number form
// is.)
struct RegOps {
    using S = double;
    using V = __m128d;
    using M = __m128d;
    static UG_INLINE V add(V a, V b) { return _mm_add_pd(a, b); }
    static UG_INLINE V sub(V a, V b) { return _mm_sub_pd(a, b); }
    static UG_INLINE V mul(V a, V b) { return _mm_mul_pd(a, b); }
    static UG_INLINE V fma(V a, V b, V c) { return _mm_fmadd_pd(a, b, c); }
    static UG_INLINE V fms(V a, V b, V c) { return _mm_fmsub_pd(a, b, c); }
    static UG_INLINE V min(V a, V b) { return _mm_min_pd(a, b); }
    static UG_INLINE V max(V a, V b) { return _mm_max_pd(a, b); }
    static UG_INLINE V abs(V a) { return _mm_andnot_pd(_mm_set1_pd(-0.0), a); }
    static UG_INLINE M lt(V a, V b) { return _mm_cmplt_pd(a, b); }
    static UG_INLINE M le(V a, V b) { return _mm_cmple_pd(a, b); }
    static UG_INLINE M eq(V a, V b) { return _mm_cmpeq_pd(a, b); }
    static UG_INLINE M le0(V a) { return _mm_cmple_pd(a, _mm_setzero_pd()); }
    static UG_INLINE M big(V a) { return _mm_cmpnlt_pd(abs(a), _mm_set1_pd(std::numeric_limits<double>::max())); }
    static UG_INLINE M eq_inf(V a) { return _mm_cmpeq_pd(a, _mm_set1_pd(std::numeric_limits<double>::infinity())); }
    static UG_INLINE M unord(V a, V b) { return _mm_cmpunord_pd(a, b); }
    static UG_INLINE M and_(M a, M b) { return _mm_and_pd(a, b); }
    static UG_INLINE M or_(M a, M b) { return _mm_or_pd(a, b); }
    static UG_INLINE M not_(M a) { return _mm_xor_pd(a, _mm_castsi128_pd(_mm_set1_epi32(-1))); }
    static UG_INLINE V sel(M m, V a, V b) {
#if defined(__SSE4_1__) || defined(__AVX__)
        return _mm_blendv_pd(b, a, m);
#else
        return _mm_or_pd(_mm_and_pd(m, a), _mm_andnot_pd(m, b));
#endif
    }
    static UG_INLINE V sel(bool m, V a, V b) { return m ? a : b; }
    static UG_INLINE V sel_nan(M e, V v) { return _mm_or_pd(v, e); }
    static UG_INLINE V swap(V a) { return _mm_shuffle_pd(a, a, 1); }
    static UG_INLINE V bcast0(V a) { return _mm_unpacklo_pd(a, a); }
    static UG_INLINE V bcast1(V a) { return _mm_unpackhi_pd(a, a); }
    static UG_INLINE V lanes01(V a, V b) { return _mm_move_sd(b, a); }
    static UG_INLINE V neg_lane0(V a) {
        V r = _mm_xor_pd(a, _mm_set_pd(0.0, -0.0));
        barrier(r);
        return r;
    }
    static UG_INLINE V neg_lane1(V a) {
        V r = _mm_xor_pd(a, _mm_set_pd(-0.0, 0.0));
        barrier(r);
        return r;
    }
    static UG_INLINE V neg(V a) {
        V r = _mm_xor_pd(a, _mm_set1_pd(-0.0));
        barrier(r);
        return r;
    }
    static UG_INLINE bool lane0(M m) { return (_mm_movemask_pd(m) & 1) != 0; }
    static UG_INLINE bool lane1(M m) { return (_mm_movemask_pd(m) & 2) != 0; }
    static UG_INLINE bool all(M m) { return _mm_movemask_pd(m) == 3; }
    static UG_INLINE bool any(M m) { return _mm_movemask_pd(m) != 0; }
    static UG_INLINE V zero() { return _mm_setzero_pd(); }
    static UG_INLINE V inf() { return _mm_set1_pd(std::numeric_limits<double>::infinity()); }
    static UG_INLINE V make(S u, S n) { return _mm_set_pd(n, u); }
    static UG_INLINE V splat(S s) { return _mm_set1_pd(s); }
    static UG_INLINE void barrier(V& v) { UG_BARRIER(v); }
    static UG_INLINE void barrier_s(S& v) { UG_BARRIER(v); }
    static UG_INLINE S upper(V v) { return _mm_cvtsd_f64(v); }
    static UG_INLINE S nlower(V v) { return _mm_cvtsd_f64(_mm_unpackhi_pd(v, v)); }
};
#elif defined(__aarch64__)
// One NEON register of two doubles: each operation as include/kairn/gen/upward4.hpp prints it in its
// form NEON (FMINNM, FMAXNM; le0, the clamp's test and the test of +inf on the bits).
struct RegOps {
    using S = double;
    using V = float64x2_t;
    using M = uint64x2_t;
    static UG_INLINE uint64x2_t bits(V a) { return vreinterpretq_u64_f64(a); }
    static UG_INLINE V add(V a, V b) { return vaddq_f64(a, b); }
    static UG_INLINE V sub(V a, V b) { return vsubq_f64(a, b); }
    static UG_INLINE V mul(V a, V b) { return vmulq_f64(a, b); }
    static UG_INLINE V fma(V a, V b, V c) { return vfmaq_f64(c, a, b); }
    static UG_INLINE V fms(V a, V b, V c) { return vfmaq_f64(vnegq_f64(c), a, b); }
    static UG_INLINE V min(V a, V b) { return vminnmq_f64(a, b); }
    static UG_INLINE V max(V a, V b) { return vmaxnmq_f64(a, b); }
    static UG_INLINE V abs(V a) { return vabsq_f64(a); }
    static UG_INLINE M lt(V a, V b) { return vcltq_f64(a, b); }
    static UG_INLINE M le(V a, V b) { return vcleq_f64(a, b); }
    static UG_INLINE M eq(V a, V b) { return vceqq_f64(a, b); }
    static UG_INLINE M le0(V a) { return vclezq_s64(vreinterpretq_s64_f64(a)); }
    static UG_INLINE M big(V a) {
        return vcgeq_u64(vandq_u64(bits(a), vdupq_n_u64(0x7fffffffffffffffu)), vdupq_n_u64(0x7fefffffffffffffu));
    }
    static UG_INLINE M eq_inf(V a) { return vceqq_u64(bits(a), vdupq_n_u64(0x7ff0000000000000u)); }
    static UG_INLINE M is_nan(V a) {
        return vcgtq_u64(vandq_u64(bits(a), vdupq_n_u64(0x7fffffffffffffffu)), vdupq_n_u64(0x7ff0000000000000u));
    }
    static UG_INLINE M unord(V a, V b) { return is_nan(vmaxq_f64(a, b)); }
    static UG_INLINE M and_(M a, M b) { return vandq_u64(a, b); }
    static UG_INLINE M or_(M a, M b) { return vorrq_u64(a, b); }
    static UG_INLINE M not_(M a) { return vreinterpretq_u64_u32(vmvnq_u32(vreinterpretq_u32_u64(a))); }
    static UG_INLINE V sel(M m, V a, V b) { return vbslq_f64(m, a, b); }
    static UG_INLINE V sel(bool m, V a, V b) { return m ? a : b; }
    static UG_INLINE V sel_nan(M e, V v) { return vreinterpretq_f64_u64(vorrq_u64(bits(v), e)); }
    static UG_INLINE V swap(V a) { return vextq_f64(a, a, 1); }
    static UG_INLINE V bcast0(V a) { return vdupq_laneq_f64(a, 0); }
    static UG_INLINE V bcast1(V a) { return vdupq_laneq_f64(a, 1); }
    static UG_INLINE V lanes01(V a, V b) { return vcopyq_laneq_f64(a, 1, b, 1); }
    static UG_INLINE V neg_lane0(V a) {
        V r = vreinterpretq_f64_u64(veorq_u64(bits(a), vcombine_u64(vcreate_u64(0x8000000000000000u), vcreate_u64(0))));
        barrier(r);
        return r;
    }
    static UG_INLINE V neg_lane1(V a) {
        V r = vreinterpretq_f64_u64(veorq_u64(bits(a), vcombine_u64(vcreate_u64(0), vcreate_u64(0x8000000000000000u))));
        barrier(r);
        return r;
    }
    static UG_INLINE V neg(V a) {
        V r = vnegq_f64(a);
        barrier(r);
        return r;
    }
    static UG_INLINE bool lane0(M m) { return vgetq_lane_u64(m, 0) != 0; }
    static UG_INLINE bool lane1(M m) { return vgetq_lane_u64(m, 1) != 0; }
    static UG_INLINE bool all(M m) { return vminvq_u32(vreinterpretq_u32_u64(m)) != 0; }
    static UG_INLINE bool any(M m) { return vmaxvq_u32(vreinterpretq_u32_u64(m)) != 0; }
    static UG_INLINE V zero() { return vdupq_n_f64(0.0); }
    static UG_INLINE V inf() { return vdupq_n_f64(std::numeric_limits<double>::infinity()); }
    static UG_INLINE V make(S u, S n) { return vcombine_f64(vdup_n_f64(u), vdup_n_f64(n)); }
    static UG_INLINE V splat(S s) { return vdupq_n_f64(s); }
    static UG_INLINE void barrier(V& v) { UG_BARRIER(v); }
    static UG_INLINE void barrier_s(S& v) { UG_BARRIER(v); }
    static UG_INLINE S upper(V v) { return vgetq_lane_f64(v, 0); }
    static UG_INLINE S nlower(V v) { return vgetq_lane_f64(v, 1); }
};
#endif

// --------------------------------------------------------------------------------------------
// The networks (upward_k.py, "The blocks" to "The invariant")
//
// Every loop over limbs is expanded at compile time: each<B, E>(f) calls f(i) for i = B..E-1 and
// each_down<B, E>(f) for i = E-1..B, i a compile-time constant (a template recursion, the bodies
// forced inline). Every index is then a constant and every count a constant expression, so the
// arrays below are sets of registers whatever the compiler's unrolling heuristics (a first version
// with unroll pragmas left loops and copies through memory in the products: README.md).

#define UG_BODY __attribute__((always_inline))

template <int B, int E, class F>
UG_INLINE void each(F&& f) {
    if constexpr (B < E) {
        f(std::integral_constant<int, B>{});
        each<B + 1, E>(f);
    }
}
template <int B, int E, class F>
UG_INLINE void each_down(F&& f) {
    if constexpr (B < E) {
        f(std::integral_constant<int, E - 1>{});
        each_down<B, E - 1>(f);
    }
}
#define UG_I(I) decltype(I)::value

enum class Top { two_sum, fast_two_sum, two_sum_nonpos };

template <class O>
struct Net {
    using V = typename O::V;
    using M = typename O::M;
    using S = typename O::S;
    struct P2 {
        V s, e;
    };
    struct P3 {
        V s, y, k;
    };

    // two_sum: s = RU(a + b) and the smaller of Knuth's two error terms, each rounded up.
    static UG_INLINE P2 two_sum(V a, V b) {
        V s = O::add(a, b);
        V t1 = O::add(O::sub(a, s), b);
        V t2 = O::add(O::sub(b, s), a);
        return {s, O::min(t1, t2)};
    }
    // fast_two_sum: s = RU(a + b) and RU(RU(a - s) + b).
    static UG_INLINE P2 fast_two_sum(V a, V b) {
        V s = O::add(a, b);
        return {s, O::add(O::sub(a, s), b)};
    }
    // two_sum_nonpos: fast_two_sum(min, max).
    static UG_INLINE P2 two_sum_nonpos(V a, V b) {
        V lo = O::min(a, b);
        V hi = O::max(a, b);
        return fast_two_sum(lo, hi);
    }
    template <Top t>
    static UG_INLINE P2 top(V a, V b) {
        if constexpr (t == Top::two_sum)
            return two_sum(a, b);
        else if constexpr (t == Top::fast_two_sum)
            return fast_two_sum(a, b);
        else
            return two_sum_nonpos(a, b);
    }
    // two_sum3: s = RU(a + b), r = RU(a - s), then fast_two_sum(r, b).
    static UG_INLINE P3 two_sum3(V a, V b) {
        V s = O::add(a, b);
        V r = O::sub(a, s);
        P2 yk = fast_two_sum(r, b);
        return {s, yk.s, yk.e};
    }
    // ge_abs: |a| >= |b|, as le(abs(b), abs(a)).
    static UG_INLINE M ge_abs(V a, V b) {
        V ab = O::abs(b);
        V aa = O::abs(a);
        return O::le(ab, aa);
    }
    // two_sum3_any: two_sum3 after ordering the operands by magnitude.
    static UG_INLINE P3 two_sum3_any(V a, V b) {
        M m = ge_abs(a, b);
        V big = O::sel(m, a, b);
        V small = O::sel(m, b, a);
        return two_sum3(big, small);
    }
    // rusum_left(terms[0..n)): RU(RU(L0 + L1) + L2) ...
    template <int n, std::size_t N>
    static UG_INLINE V rusum_left(const std::array<V, N>& t) {
        V acc = t[0];
        each<1, n>([&](auto I) UG_BODY { acc = O::add(acc, t[UG_I(I)]); });
        return acc;
    }
    // rusum_bottom(terms[from..n)): the same from the last term up.
    template <int from, int n, std::size_t N>
    static UG_INLINE V rusum_bottom(const std::array<V, N>& t) {
        V acc = t[n - 1];
        each_down<from, n - 1>([&](auto I) UG_BODY { acc = O::add(acc, t[UG_I(I)]); });
        return acc;
    }

    // heads: s = RU(x0 + y0) and m numbers c_1..c_m (cs[0..m)) whose sum is at least its error.
    template <int m>
    static UG_INLINE V heads(V x0, V y0, std::array<V, (m > 0 ? m : 1)>& cs) {
        P2 sc = two_sum(x0, y0);
        cs[0] = sc.e;
        if constexpr (m >= 2) {
            M big = ge_abs(x0, y0);
            V a = O::sel(big, x0, y0);
            V b = O::sel(big, y0, x0);
            V n = O::sub(a, sc.s);
            V prev = sc.e;
            each<2, m + 1>([&](auto I) UG_BODY {
                n = O::sub(n, prev);
                prev = O::add(b, n);
                cs[UG_I(I) - 1] = prev;
            });
        }
        return sc.s;
    }

    // renorm: k limbs from the N terms b by repeated vector sums from the last term up; the steps at
    // positions 1..exact3 are two_sum3_any (the product's).
    static constexpr int errs_of(int N, int exact3) {
        const int e3 = exact3 < N - 2 ? exact3 : N - 2;
        return (N - 1) + (e3 > 0 ? e3 : 0);
    }
    static constexpr int errs_before(int N, int exact3, int i) {   // the errors of the steps N-2..i+1
        int ne = 0;
        for (int s = N - 2; s > i; --s) ne += s <= exact3 ? 2 : 1;
        return ne;
    }
    template <int k, int N, Top top_ = Top::two_sum, Top lower = Top::two_sum_nonpos, int exact3 = 0>
    static UG_INLINE std::array<V, k> renorm(const std::array<V, N>& b) {
        std::array<V, k> out;
        if constexpr (k == 1) {
            out[0] = rusum_bottom<0, N>(b);
        } else {
            static_assert(N >= 2, "renorm: one term (the module's ZERO padding) does not occur here");
            if constexpr (k == 2) {
                V w = rusum_bottom<1, N>(b);
                P2 z = top<top_>(b[0], w);
                out[0] = z.s;
                out[1] = z.e;
            } else {
                constexpr int NE = errs_of(N, exact3);
                std::array<V, NE> errs;
                V v = b[N - 1];
                each_down<1, N - 1>([&](auto I) UG_BODY {
                    constexpr int i = UG_I(I);
                    constexpr int ne = errs_before(N, exact3, i);
                    if constexpr (i <= exact3) {
                        P3 r = two_sum3_any(b[i], v);
                        v = r.s;
                        errs[ne] = r.k;
                        errs[ne + 1] = r.y;
                    } else {
                        P2 r = top<lower>(b[i], v);
                        v = r.s;
                        errs[ne] = r.e;
                    }
                });
                static_assert(errs_before(N, exact3, 0) == NE - 1);
                P2 z = top<top_>(b[0], v);
                errs[NE - 1] = z.e;
                std::array<V, NE> rev;
                each<0, NE>([&](auto I) UG_BODY { rev[UG_I(I)] = errs[NE - 1 - UG_I(I)]; });
                std::array<V, k - 1> rest = renorm<k - 1, NE, Top::two_sum_nonpos>(rev);
                out[0] = z.s;
                each<0, k - 1>([&](auto I) UG_BODY { out[UG_I(I) + 1] = rest[UG_I(I)]; });
            }
        }
        return out;
    }

    // add_k_heads (m = k - 1): the sum of two expansions of K limbs and the heads' sum s0.
    static constexpr int add_ncar(int j) {   // the carries after level j
        int nc = 0;
        for (int l = 1; l <= j; ++l) nc = 1 + (l >= 2 ? 1 : 0) + nc;
        return nc;
    }
    template <int K>
    static UG_INLINE std::array<V, K> add_k_heads(const std::array<V, K>& x, const std::array<V, K>& y, V& s0) {
        std::array<V, K> z;
        if constexpr (K == 1) {
            s0 = O::add(x[0], y[0]);
            z[0] = s0;
        } else {
            std::array<V, K - 1> cs;
            s0 = heads<K - 1>(x[0], y[0], cs);
            std::array<V, K> S_, E_;
            each<1, K>([&](auto I) UG_BODY {
                P2 r = two_sum_nonpos(x[UG_I(I)], y[UG_I(I)]);
                S_[UG_I(I)] = r.s;
                E_[UG_I(I)] = r.e;
            });
            // The levels: 1 to K - 1 gathered by two_sum_nonpos, their errors carried one level down.
            constexpr int CAP = 2 * K + 2;
            std::array<V, CAP> carries, terms;
            std::array<V, K + 1> t;
            each<1, K>([&](auto J) UG_BODY {
                constexpr int j = UG_I(J);
                constexpr int ncp = add_ncar(j - 1);
                constexpr int off = j >= 2 ? 3 : 2;
                constexpr int nt = off + ncp;
                static_assert(nt <= CAP);
                terms[0] = cs[j - 1];
                terms[1] = S_[j];
                if constexpr (j >= 2) terms[2] = E_[j - 1];
                each<0, ncp>([&](auto C) UG_BODY { terms[off + UG_I(C)] = carries[UG_I(C)]; });
                V acc = terms[0];
                each<1, nt>([&](auto I) UG_BODY {
                    P2 r = two_sum_nonpos(acc, terms[UG_I(I)]);
                    acc = r.s;
                    carries[UG_I(I) - 1] = r.e;
                });
                t[j] = acc;
            });
            {
                constexpr int ncp = add_ncar(K - 1);
                terms[0] = E_[K - 1];
                each<0, ncp>([&](auto C) UG_BODY { terms[1 + UG_I(C)] = carries[UG_I(C)]; });
                t[K] = rusum_left<1 + ncp>(terms);
            }
            // The head with level 1: two_sum; then the renormalization, two_sum at the top.
            P2 vg = two_sum(s0, t[1]);
            std::array<V, K + 1> b;
            b[0] = vg.s;
            b[1] = vg.e;
            each<2, K + 1>([&](auto I) UG_BODY { b[UG_I(I)] = t[UG_I(I)]; });
            z = renorm<K, K + 1>(b);
        }
        return z;
    }

    // mul_k_lead's lists, level j (1..K-1): two products of the ends (ms), j - 1 inner products
    // (ps, j <= K - 2), j errors (es); the carries after level j (j <= K - 2), and the most terms or
    // carries of a level (the lengths of the module's lists).
    static constexpr int mul_w(int K, int j) { return j <= K - 3 ? 2 : 1; }
    static constexpr int mul_ncar(int K, int j) {
        int ncar = 0;
        for (int l = 1; l <= j; ++l) {
            const int nps = l - 1, nt = l + ncar, w = mul_w(K, l);
            ncar = 1 + w * nps + (nt - 1) + (nps == 0 ? 1 : w);
        }
        return ncar;
    }
    static constexpr int mul_cap(int K) {
        int mx = 1;
        for (int j = 1; j < K; ++j) {
            const int ncar = mul_ncar(K, j - 1);
            const int nt = j <= K - 2 ? j + ncar : 1 + j + ncar;
            mx = nt > mx ? nt : mx;
            if (j <= K - 2) mx = mul_ncar(K, j) > mx ? mul_ncar(K, j) : mx;
        }
        return mx;
    }

    // mul_k_lead: the repaired product of two expansions of K limbs and its leading product p.
    template <int K>
    static UG_INLINE std::array<V, K> mul_k_lead(const std::array<V, K>& P, const std::array<V, K>& Q, V& p) {
        std::array<V, K> z;
        if constexpr (K == 1) {
            p = O::mul(P[0], Q[0]);
            z[0] = p;
        } else {
            // The leading product and its error (a barrier: p feeds a sum, rule U8).
            p = O::mul(P[0], Q[0]);
            O::barrier(p);
            std::array<std::array<V, K>, K> ms, ps, es;   // [level][entry]
            es[1][0] = O::fms(P[0], Q[0], p);
            // The products of levels 1 to K - 2 and their errors.
            each<1, K - 1>([&](auto J) UG_BODY {
                constexpr int j = UG_I(J);
                each<0, j + 1>([&](auto I) UG_BODY {
                    constexpr int i = UG_I(I);
                    V m_ = O::mul(P[i], Q[j - i]);
                    if constexpr (0 < i && i < j) {
                        O::barrier(m_);       // feeds a two-sum directly (rule U8)
                        ps[j][i - 1] = m_;
                    } else {
                        ms[j][i == 0 ? 0 : 1] = m_;
                    }
                    es[j + 1][i] = O::fms(P[i], Q[j - i], m_);
                });
            });
            // The chain of levels K - 1 and below, from the lowest level up.
            V chain;
            each_down<K - 1, 2 * (K - 1) + 1>([&](auto L) UG_BODY {
                constexpr int lev = UG_I(L);
                each_down<0, K>([&](auto I) UG_BODY {
                    constexpr int i = UG_I(I);
                    constexpr int j = lev - i;
                    if constexpr (j >= 0 && j < K) {
                        if constexpr (lev == 2 * (K - 1))
                            chain = O::mul(P[i], Q[j]);
                        else
                            chain = O::fma(P[i], Q[j], chain);
                    }
                });
            });
            // The levels: the products first, the errors apart, then the two; the last level the
            // chain first.
            constexpr int CAP = mul_cap(K);
            std::array<V, CAP> carries, nc, terms;
            std::array<V, K> t;
            each<1, K>([&](auto J) UG_BODY {
                constexpr int j = UG_I(J);
                constexpr int ncar = mul_ncar(K, j - 1);
                if constexpr (j <= K - 2) {
                    constexpr int nps = j - 1;
                    constexpr bool three = j <= K - 3;
                    constexpr int w = mul_w(K, j);
                    V pa = ms[j][0];
                    {
                        P2 r = two_sum_nonpos(pa, ms[j][1]);
                        pa = r.s;
                        nc[0] = r.e;
                    }
                    each<0, nps>([&](auto I) UG_BODY {
                        constexpr int i = UG_I(I);
                        constexpr int at = 1 + w * i;
                        if constexpr (three) {
                            P3 r = two_sum3_any(pa, ps[j][i]);
                            pa = r.s;
                            nc[at] = r.y;
                            nc[at + 1] = r.k;
                        } else {
                            P2 r = two_sum(pa, ps[j][i]);
                            pa = r.s;
                            nc[at] = r.e;
                        }
                    });
                    constexpr int nt = j + ncar;
                    each<0, j>([&](auto I) UG_BODY { terms[UG_I(I)] = es[j][UG_I(I)]; });
                    each<0, ncar>([&](auto C) UG_BODY { terms[j + UG_I(C)] = carries[UG_I(C)]; });
                    V ea = terms[0];
                    constexpr int at2 = 1 + w * nps;
                    each<1, nt>([&](auto I) UG_BODY {
                        P2 r = two_sum_nonpos(ea, terms[UG_I(I)]);
                        ea = r.s;
                        nc[at2 + UG_I(I) - 1] = r.e;
                    });
                    constexpr int at3 = at2 + nt - 1;
                    V acc;
                    if constexpr (nps == 0) {
                        P2 r = two_sum_nonpos(pa, ea);
                        acc = r.s;
                        nc[at3] = r.e;
                    } else if constexpr (three) {
                        P3 r = two_sum3_any(pa, ea);
                        acc = r.s;
                        nc[at3] = r.y;
                        nc[at3 + 1] = r.k;
                    } else {
                        P2 r = two_sum(pa, ea);
                        acc = r.s;
                        nc[at3] = r.e;
                    }
                    t[j] = acc;
                    constexpr int nn = mul_ncar(K, j);
                    static_assert(nn == at3 + (nps != 0 && three ? 2 : 1));
                    each<0, nn>([&](auto C) UG_BODY { carries[UG_I(C)] = nc[UG_I(C)]; });
                } else {
                    terms[0] = chain;
                    each<0, j>([&](auto I) UG_BODY { terms[1 + UG_I(I)] = es[j][UG_I(I)]; });
                    each<0, ncar>([&](auto C) UG_BODY { terms[1 + j + UG_I(C)] = carries[UG_I(C)]; });
                    t[j] = rusum_left<1 + j + ncar>(terms);
                }
            });
            // The renormalization, fast_two_sum at the top (two_sum below, two_sum3 at 1..K-3).
            std::array<V, K> b;
            b[0] = p;
            each<1, K>([&](auto I) UG_BODY { b[UG_I(I)] = t[UG_I(I)]; });
            z = renorm<K, K, Top::fast_two_sum, Top::two_sum, (K - 3 > 0 ? K - 3 : 0)>(b);
        }
        return z;
    }

    // tested: RU(z_i + z_(i+1)) = z_i for i = 0..K-3, one mask (per lane). K >= 3.
    template <int K>
    static UG_INLINE M tested(const std::array<V, K>& z) {
        M ok = O::eq(O::add(z[0], z[1]), z[0]);
        each<1, K - 2>([&](auto I) UG_BODY {
            V q = O::add(z[UG_I(I)], z[UG_I(I) + 1]);
            M e = O::eq(q, z[UG_I(I)]);
            ok = O::and_(ok, e);
        });
        return ok;
    }
    // fallback_two: two_sum(z_0, the rounded-up sum of the rest), padded with +0.
    template <int K>
    static UG_INLINE std::array<V, K> fallback_two(const std::array<V, K>& z) {
        V w = rusum_bottom<1, K>(z);
        P2 hl = two_sum(z[0], w);
        std::array<V, K> r;
        r[0] = hl.s;
        r[1] = hl.e;
        each<2, K>([&](auto I) UG_BODY { r[UG_I(I)] = O::zero(); });
        return r;
    }
    // The guard's work where the test fails in a lane: up to max(1, K - 2) renormalizations, each
    // tested, then the two-limb normalization; per lane, the first that passes. Cold, never inlined.
    template <int K>
    static UG_COLD std::array<V, K> guard_cold(std::array<V, K> z, M ok) {
        each<0, K>([&](auto I) UG_BODY { O::barrier(z[UG_I(I)]); });
        constexpr int passes = K - 2 > 1 ? K - 2 : 1;
        std::array<std::array<V, K>, passes> ws;
        std::array<M, passes> oks;
        std::array<V, K> w = z;
        each<0, passes>([&](auto I) UG_BODY {
            w = renorm<K, K>(w);
            ws[UG_I(I)] = w;
            oks[UG_I(I)] = tested<K>(w);
        });
        std::array<V, K> r = fallback_two<K>(w);
        each_down<0, passes>([&](auto I) UG_BODY {
            each<0, K>([&](auto L) UG_BODY { r[UG_I(L)] = O::sel(oks[UG_I(I)], ws[UG_I(I)][UG_I(L)], r[UG_I(L)]); });
        });
        each<0, K>([&](auto L) UG_BODY { r[UG_I(L)] = O::sel(ok, z[UG_I(L)], r[UG_I(L)]); });
        each<0, K>([&](auto L) UG_BODY { O::barrier(r[UG_I(L)]); });
        return r;
    }
    // guard (decision 16), both lanes: z where the test holds in both lanes (the fast path, one
    // test), otherwise the cold function.
    template <int K>
    static UG_INLINE std::array<V, K> guard(const std::array<V, K>& z) {
        if constexpr (K <= 2) {
            return z;   // no pair but the last: no test (upward_k.tested gives None)
        } else {
            M ok = tested<K>(z);
            if (O::all(ok)) [[likely]]
                return z;
            return guard_cold<K>(z, ok);
        }
    }
    // clamp: a head that is not finite and below Omega gets zero later limbs.
    template <int K>
    static UG_INLINE std::array<V, K> clamp(const std::array<V, K>& z) {
        M mb = O::big(z[0]);
        std::array<V, K> r;
        r[0] = z[0];
        each<1, K>([&](auto I) UG_BODY { r[UG_I(I)] = O::sel(mb, O::zero(), z[UG_I(I)]); });
        return r;
    }
    // lexmax: the greater of two canonical expansions (IEEE comparisons); equal lists give b.
    template <int K>
    static UG_INLINE std::array<V, K> lexmax(const std::array<V, K>& a, const std::array<V, K>& b) {
        std::array<M, K> gt, eq;
        each<0, K>([&](auto I) UG_BODY { gt[UG_I(I)] = O::lt(b[UG_I(I)], a[UG_I(I)]); });
        each<0, K - 1>([&](auto I) UG_BODY { eq[UG_I(I)] = O::eq(a[UG_I(I)], b[UG_I(I)]); });
        M agt = gt[K - 1];
        each_down<0, K - 1>([&](auto I) UG_BODY { agt = O::or_(gt[UG_I(I)], O::and_(eq[UG_I(I)], agt)); });
        std::array<V, K> r;
        each<0, K>([&](auto I) UG_BODY { r[UG_I(I)] = O::sel(agt, a[UG_I(I)], b[UG_I(I)]); });
        return r;
    }
    // _specials_sum: a heads' sum +inf makes the bound +inf; then the clamp.
    template <int K>
    static UG_INLINE std::array<V, K> specials_sum(V s0, const std::array<V, K>& g) {
        M si = O::eq_inf(s0);
        std::array<V, K> h = g;
        h[0] = O::sel(si, O::inf(), g[0]);
        return clamp<K>(h);
    }
    // _product: one candidate, mul_k on both lanes, the guard and the clamp; big: a lane of the
    // leading product is not below Omega (or a NaN).
    template <int K>
    static UG_INLINE std::array<V, K> product(const std::array<V, K>& P, const std::array<V, K>& Q, bool& big) {
        V p;
        std::array<V, K> z = mul_k_lead<K>(P, Q, p);
        big = O::any(O::big(p));
        std::array<V, K> g = guard<K>(z);
        return clamp<K>(g);
    }
};

// --------------------------------------------------------------------------------------------
// The kernels (upward_k.py, "The kernels of four limbs", with K for 4)

template <class O, int K>
struct Kernels {
    static_assert(K >= 2, "K >= 2");
    using N_ = Net<O>;
    using V = typename O::V;
    using M = typename O::M;
    using S = typename O::S;
    using St = std::array<V, K>;

    static UG_INLINE void pin_inputs(St& x) {
        O::barrier(x[0]);   // the pin of the first input (rule U4')
        each<1, K>([&](auto I) UG_BODY { O::barrier(x[UG_I(I)]); });
    }
    static UG_INLINE void bar_inputs(St& x) {
        each<0, K>([&](auto I) UG_BODY { O::barrier(x[UG_I(I)]); });
    }
    static UG_INLINE St out(St z) {
        each<0, K>([&](auto I) UG_BODY { O::barrier(z[UG_I(I)]); });
        return z;
    }

    // kernel_add: x + y, add_k on each lane, the guard, the specials.
    static UG_INLINE St add_body(const St& x, const St& y) {
        V s0;
        St z = N_::template add_k_heads<K>(x, y, s0);
        St g = N_::template guard<K>(z);
        return N_::template specials_sum<K>(s0, g);
    }
    static UG_INLINE St add(St x, St y) {
        pin_inputs(x);
        bar_inputs(y);
        return out(add_body(x, y));
    }
    // kernel_sub: the sum on y's lanes exchanged.
    static UG_INLINE St sub(St x, St y) {
        pin_inputs(x);
        bar_inputs(y);
        St ys;
        each<0, K>([&](auto I) UG_BODY { ys[UG_I(I)] = O::swap(y[UG_I(I)]); });
        return out(add_body(x, ys));
    }
    // kernel_neg: the lanes exchanged, limb by limb (exact: no barrier, as upward_neg_4).
    static UG_INLINE St neg(const St& x) {
        St z;
        each<0, K>([&](auto I) UG_BODY { z[UG_I(I)] = O::swap(x[UG_I(I)]); });
        return z;
    }
    // kernel_add_num with actual +0 limbs: add_k with y = ((t, -t), (+0, +0), ...); for a t that is
    // not finite, the whole line (x0 + inf) or the empty set, later limbs +0 (a branch on the scalar
    // test: the module's selects by nf).
    static UG_INLINE St add_num(St x, S t) {
        pin_inputs(x);
        O::barrier_s(t);
        const S ta = std::bit_cast<S>(std::bit_cast<bits_t>(t) & ~sign_bit);
        const bool ft = ta < std::numeric_limits<S>::infinity();
        const bool nf = !ft;
        St z;
        if (nf) {
            z[0] = O::add(x[0], O::inf());
            each<1, K>([&](auto I) UG_BODY { z[UG_I(I)] = O::zero(); });
        } else {
            V tt = O::neg_lane1(O::splat(t));   // (t, -t): neg_lane(t, 1)
            St y;
            y[0] = tt;
            each<1, K>([&](auto I) UG_BODY { y[UG_I(I)] = O::zero(); });
            z = add_body(x, y);
        }
        return out(z);
    }

    // kernel_mul_special: upward_mul_1 on the heads, padded with +0.
    static UG_INLINE St mul_special(V x0, V y0) {
        V ny = O::neg(y0);
        V q1 = O::mul(x0, O::bcast0(y0));
        V q2 = O::mul(O::swap(x0), O::bcast1(y0));
        V q3 = O::mul(O::swap(x0), O::bcast0(ny));
        V q4 = O::mul(x0, O::bcast1(ny));
        M e1 = O::unord(q1, q1);
        V m1 = O::sel(e1, O::zero(), q1);
        V m2 = O::max(q2, m1);
        V m3 = O::max(q3, m2);
        V m4 = O::max(q4, m3);
        M e = O::unord(x0, y0);
        St z;
        z[0] = O::sel_nan(e, m4);
        each<1, K>([&](auto I) UG_BODY { z[UG_I(I)] = O::zero(); });
        return z;
    }
    static UG_COLD St mul_special_cold(V x0, V y0) {
        O::barrier(x0);
        O::barrier(y0);
        return out(mul_special(x0, y0));
    }
    static UG_INLINE St mul_special_entry(St x, St y) {
        pin_inputs(x);
        bar_inputs(y);
        return out(mul_special(x[0], y[0]));
    }

    // kernel_mul: the two-limb case table on the heads' signs, mul_k per lane, the guard and the
    // clamp; where both operands contain zero, two candidates and their lexicographic maximum; the
    // slow path otherwise. The final selects of the module are branches here (the same values).
    static UG_INLINE St mul(St x, St y) {
        pin_inputs(x);
        bar_inputs(y);
        const M sx = O::le0(x[0]);
        const M sy = O::le0(y[0]);
        const bool bx = O::lane0(sx), ax = O::lane1(sx), dy = O::lane0(sy), cy = O::lane1(sy);
        const bool nax = !ax;
        const bool xneg = bx && nax;
        const bool nbx = !bx;
        const bool xz = nax && nbx;
        const bool ncy = !cy;
        const bool yneg = dy && ncy;
        const bool ndy = !dy;
        const bool yz = ncy && ndy;
        const bool zz = xz && yz;
        St z;
        if (!zz) {
            // P: x where y >= 0, swap(x) where y <= 0; where 0 is inside y, dup0(x) for x >= 0
            // and dup1(x) for x <= 0.
            St P, Q;
            each<0, K>([&](auto I) UG_BODY {
                constexpr int i = UG_I(I);
                V pa = O::sel(ax, O::bcast0(x[i]), O::bcast1(x[i]));
                V pb = O::sel(yneg, O::swap(x[i]), pa);
                P[i] = O::sel(cy, x[i], pb);
            });
            // Q before its sign, then its sign.
            const bool sap = ax && cy, san = xneg && yneg, sa = sap || san;
            const bool sbp = ax && yneg, sbn = xneg && cy, sb = sbp || sbn;
            each<0, K>([&](auto I) UG_BODY {
                constexpr int i = UG_I(I);
                V qa = O::sel(cy, O::bcast0(y[i]), O::bcast1(y[i]));
                V qb = O::sel(xneg, O::swap(y[i]), qa);
                V qc = O::sel(ax, y[i], qb);
                // fa = neg_lane(qc, 1), fb = neg_lane(qc, 0), qd = sel(sb, fb, qc), Q = sel(sa, fa,
                // qd): only the selected sign change is computed.
                Q[i] = sa ? O::neg_lane1(qc) : (sb ? O::neg_lane0(qc) : qc);
            });
            bool fbig;
            St f = N_::template product<K>(P, Q, fbig);
            const bool ok = !fbig;   // and nzz
            if (ok) [[likely]]
                z = f;
            else
                z = mul_special_cold(x[0], y[0]);
        } else {
            // Both operands contain zero in their interior: (ac | -ad) and (bd | -bc).
            St Pk, Qk, Ph;
            each<0, K>([&](auto I) UG_BODY {
                constexpr int i = UG_I(I);
                Pk[i] = O::bcast1(x[i]);
                Qk[i] = O::swap(y[i]);
                Ph[i] = O::bcast0(x[i]);
            });
            bool kbig, hbig;
            St kc = N_::template product<K>(Pk, Qk, kbig);
            St hc = N_::template product<K>(Ph, y, hbig);
            const bool khbig = kbig || hbig;
            const bool okz = !khbig;   // and zz
            if (okz) [[likely]]
                z = N_::template lexmax<K>(kc, hc);
            else
                z = mul_special_cold(x[0], y[0]);
        }
        return out(z);
    }

    // kernel_mul_num with actual +0 limbs: mul_k of P (x, its lanes exchanged for t < 0) by
    // Q = ((|t|, |t|), (+0, +0), ...); the guard and the clamp; the slow path with Interval(t).
    static UG_INLINE St mul_num(St x, S t) {
        pin_inputs(x);
        O::barrier_s(t);
        const bool tneg = t < S(0);
        St P;
        each<0, K>([&](auto I) UG_BODY { P[UG_I(I)] = O::sel(tneg, O::swap(x[UG_I(I)]), x[UG_I(I)]); });
        S ta = std::bit_cast<S>(std::bit_cast<bits_t>(t) & ~sign_bit);
        O::barrier_s(ta);
        St Q;
        Q[0] = O::splat(ta);
        each<1, K>([&](auto I) UG_BODY { Q[UG_I(I)] = O::zero(); });
        bool fbig;
        St f = N_::template product<K>(P, Q, fbig);
        const bool ok = !fbig;
        St z;
        if (ok) [[likely]] {
            z = f;
        } else {
            const bool ft = ta < std::numeric_limits<S>::infinity();
            const bool tz = t == S(0);
            const S nt = -t;
            const S mt = tz ? S(0) : nt;
            const S tu = ft ? t : std::numeric_limits<S>::infinity();
            const S tn = ft ? mt : std::numeric_limits<S>::infinity();
            z = mul_special_cold(x[0], O::make(tu, tn));
        }
        return out(z);
    }

    // kernel_sqr: mul_k of (M, m) by (M, -m), M the lexicographic maximum of the two bounds (in both
    // lanes), m: xn where a >= 0, xu where b <= 0, 0 otherwise; the guard and the clamp; the slow
    // path.
    static UG_INLINE St sqr(St x) {
        pin_inputs(x);
        St sw;
        each<0, K>([&](auto I) UG_BODY { sw[UG_I(I)] = O::swap(x[UG_I(I)]); });
        St Mx = N_::template lexmax<K>(x, sw);
        const M sz = O::le0(x[0]);
        const bool bz = O::lane0(sz), az = O::lane1(sz);
        const bool keep = az || bz;
        St P, Q;
        each<0, K>([&](auto I) UG_BODY {
            constexpr int i = UG_I(I);
            V sh = O::sel(az, x[i], sw[i]);
            V kh = O::sel(keep, sh, O::zero());
            P[i] = O::lanes01(Mx[i], kh);   // sel(ln, kh, M), ln = (false, true)
            Q[i] = O::neg_lane1(P[i]);
        });
        bool fbig;
        St f = N_::template product<K>(P, Q, fbig);
        St z;
        if (!fbig) [[likely]]
            z = f;
        else
            z = mul_special_cold(x[0], x[0]);
        return out(z);
    }

  private:
    using bits_t = std::conditional_t<sizeof(S) == 8, std::uint64_t, std::uint32_t>;
    static constexpr bits_t sign_bit = bits_t(1) << (8 * sizeof(S) - 1);
};

}  // namespace ug
