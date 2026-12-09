/// @file
/// EXPERIMENTAL, NOT VERIFIED, not part of the library: no bound stated here is proved. The forms of
/// the product, the square and the sum of the four-limb interval rounded upward that were measured against the
/// ones the type uses (experiments/upward4/README.md), kept for the measurements and the checks only:
/// the type itself (upward4.hpp) does not use them. Requires the rounding mode upward set by
/// kairn::upward::Scope and the options of docs/concepts/upward.md (GCC and Clang -frounding-math).
#pragma once

#include <kairn/experimental/upward4.hpp>

namespace kairn::experimental::upward4::detail {

#if KAIRN_UPWARD4_COUNT
/// The calls of the second path of the form "warm" (below), counted as the cold paths are (one set per
/// thread, for the checks only).
inline thread_local long warm_count = 0;
#define KAIRN_UPWARD4_WARM_COUNTED() (++::kairn::experimental::upward4::detail::warm_count)
#else
#define KAIRN_UPWARD4_WARM_COUNTED() ((void)0)
#endif

namespace {

// --- The sums -------------------------------------------------------------------------------------------
//
// The type's two sums through the type's tests and cold path (the forms "accurate", the type's, and
// "sloppy"), and the forms of the sum measured against the type's on 2026-11-28 (experiments/upward4/
// README.md, "The sum of far magnitudes"): "tested", the type's sum until then; "cascade4", "warm" and
// "inexact". Each takes the exact cold path where its tests fail.

KAIRN_FORCEINLINE R4 add_accurate_r(const R4& x, const R4& y) noexcept {
    R4 z;
    qadd_accurate(x.r0, x.r1, x.r2, x.r3, y.r0, y.r1, y.r2, y.r3, z.r0, z.r1, z.r2, z.r3);
    const M ok = not_small(z.r0, mul(vmax(vabs(x.r0), vabs(y.r0)), vset(0x1p-48)));
    if (!(all_set(ok) && normal(z))) [[unlikely]]
        return add_special(x, y);
    return z;
}
KAIRN_FORCEINLINE R4 add_sloppy_r(const R4& x, const R4& y) noexcept {
    R4 z;
    qadd_sloppy(x.r0, x.r1, x.r2, x.r3, y.r0, y.r1, y.r2, y.r3, z.r0, z.r1, z.r2, z.r3);
    const M ok = not_small(z.r0, mul(vmax(vabs(x.r0), vabs(y.r0)), vset(0x1p-48)));
    if (!(all_set(ok) && normal(z))) [[unlikely]]
        return add_special(x, y);
    return z;
}

// Form "tested": the type's accurate sum until 2026-11-28. The heads by two_sum_x, which clears the lanes
// of ok where its error t is not the exact error (the smaller head positive and more than about 53 bits
// below the larger: then the error is a run of ones that no number holds, and t its rounding up, losing
// as much as 2^-53 of it, 2^-105 of the result); the rest as the type's network without the cascade's
// terms; the exact cold path where ok fails. Where ok holds, the type's sum gives the same bits.
template <class P>
KAIRN_FORCEINLINE void qadd_tested(P x0, P x1, P x2, P x3, P y0, P y1, P y2, P y3, P& z0, P& z1, P& z2, P& z3,
                                   typename Mask<P>::type& ok) noexcept {
    P s0, e0, s1, e1, s2, e2, s3, e3;
    two_sum_x(x0, y0, s0, e0, ok);
    two_sum_nonpos(x1, y1, s1, e1);
    two_sum_nonpos(x2, y2, s2, e2);
    two_sum_nonpos(x3, y3, s3, e3);
    P t1, f1, u, g1, t2, g2, h1, h2, t3, h3;
    two_sum_nonpos(s1, e0, t1, f1);
    two_sum(s0, t1, s0, t1);
    two_sum_nonpos(s2, e1, u, g1);
    two_sum_nonpos(u, f1, t2, g2);
    two_sum_nonpos(s3, e2, u, h1);
    two_sum_nonpos(u, g1, u, h2);
    two_sum_nonpos(u, g2, t3, h3);
    const P t4 = add(e3, add(h1, add(h2, h3)));
    renorm5_sum(s0, t1, t2, t3, t4, z0, z1, z2, z3);
}
KAIRN_FORCEINLINE R4 add_tested_r(const R4& x, const R4& y) noexcept {
    R4 z;
    M ok = mall();
    qadd_tested(x.r0, x.r1, x.r2, x.r3, y.r0, y.r1, y.r2, y.r3, z.r0, z.r1, z.r2, z.r3, ok);
    ok = mand(ok, not_small(z.r0, mul(vmax(vabs(x.r0), vabs(y.r0)), vset(0x1p-48))));
    if (!(all_set(ok) && normal(z))) [[unlikely]]
        return add_special(x, y);
    return z;
}

// Form "cascade4": the type's cascade one step deeper (c4 = RU(b + n3), n3 = RU(n2 - c3): the same
// reasons, two_sum_cascade's comment in upward4.hpp; the rest left out is then below level 5), and c3 and
// level 2's error g3 kept exactly in level 3 by two more two_sum_nonpos, their errors and c4 joining the
// last level. As tight as the earlier sum on far magnitudes (the type's cascade rounds c3 and g3 into the
// last level), and 7 to 18% slower than the type's on every sum (the README).
template <class P>
KAIRN_FORCEINLINE void two_sum_cascade4(P x, P y, P& s, P& c1, P& c2, P& c3, P& c4) noexcept {
    const auto m = ge_abs(x, y);
    const P a = blend(m, x, y), b = blend(m, y, x);
    s = add(x, y);
    const P r = sub(a, s);
    c1 = add(r, b);
    const P n1 = sub(r, c1);
    c2 = add(b, n1);
    const P n2 = sub(n1, c2);
    c3 = add(b, n2);
    const P n3 = sub(n2, c3);
    c4 = add(b, n3);
}
template <class P>
KAIRN_FORCEINLINE void qadd_cascade4(P x0, P x1, P x2, P x3, P y0, P y1, P y2, P y3, P& z0, P& z1, P& z2, P& z3) noexcept {
    P s0, c1, c2, c3, c4, s1, e1, s2, e2, s3, e3;
    two_sum_cascade4(x0, y0, s0, c1, c2, c3, c4);
    two_sum_nonpos(x1, y1, s1, e1);
    two_sum_nonpos(x2, y2, s2, e2);
    two_sum_nonpos(x3, y3, s3, e3);
    P t1, f1, u, g1, t2, g2, g3, h1, h2, t3, h3, h4, h5;
    two_sum_nonpos(s1, c1, t1, f1);
    two_sum(s0, t1, s0, t1);
    two_sum_nonpos(s2, e1, u, g1);
    two_sum_nonpos(u, f1, u, g2);
    two_sum_nonpos(u, c2, t2, g3);
    two_sum_nonpos(s3, e2, u, h1);
    two_sum_nonpos(u, g1, u, h2);
    two_sum_nonpos(u, g2, u, h3);
    two_sum_nonpos(u, g3, u, h4);
    two_sum_nonpos(u, c3, t3, h5);
    const P t4 = add(add(c4, add(h4, h5)), add(e3, add(h1, add(h2, h3))));
    renorm5_sum(s0, t1, t2, t3, t4, z0, z1, z2, z3);
}
KAIRN_FORCEINLINE R4 add_cascade4_r(const R4& x, const R4& y) noexcept {
    R4 z;
    qadd_cascade4(x.r0, x.r1, x.r2, x.r3, y.r0, y.r1, y.r2, y.r3, z.r0, z.r1, z.r2, z.r3);
    const M ok = not_small(z.r0, mul(vmax(vabs(x.r0), vabs(y.r0)), vset(0x1p-48)));
    if (!(all_set(ok) && normal(z))) [[unlikely]]
        return add_special(x, y);
    return z;
}

// Form "warm": the form "tested" on the fast path; where only its test of the heads' exactness failed,
// cascade4's network as a second path (not inlined: the first path's code stays as it is), and the exact
// cold path where that fails too.
[[gnu::noinline]] R4 add_warm_path(R4 x, R4 y) noexcept {
    KAIRN_UPWARD4_WARM_COUNTED();
    pin(x);
    bar(y);
    R4 z;
    qadd_cascade4(x.r0, x.r1, x.r2, x.r3, y.r0, y.r1, y.r2, y.r3, z.r0, z.r1, z.r2, z.r3);
    const M ok = not_small(z.r0, mul(vmax(vabs(x.r0), vabs(y.r0)), vset(0x1p-48)));
    if (!(all_set(ok) && normal(z))) [[unlikely]]
        return add_special(x, y);
    bar(z);
    return z;
}
KAIRN_FORCEINLINE R4 add_warm_r(const R4& x, const R4& y) noexcept {
    R4 z;
    M okx = mall();
    qadd_tested(x.r0, x.r1, x.r2, x.r3, y.r0, y.r1, y.r2, y.r3, z.r0, z.r1, z.r2, z.r3, okx);
    const M ok = not_small(z.r0, mul(vmax(vabs(x.r0), vabs(y.r0)), vset(0x1p-48)));
    if (!(all_set(mand(okx, ok)) && normal(z))) [[unlikely]]
        return all_set(okx) ? add_special(x, y) : add_warm_path(x, y);
    return z;
}

// Form "inexact" (a reference for the tightness only): the form "tested" without its test of the heads'
// exactness, the heads' error rounded up as the two-limb type's sum does: an upper bound, which loses as
// much as 2^-105 of the result.
KAIRN_FORCEINLINE R4 add_inexact_r(const R4& x, const R4& y) noexcept {
    R4 z;
    M ignored = mall();
    qadd_tested(x.r0, x.r1, x.r2, x.r3, y.r0, y.r1, y.r2, y.r3, z.r0, z.r1, z.r2, z.r3, ignored);
    const M ok = not_small(z.r0, mul(vmax(vabs(x.r0), vabs(y.r0)), vset(0x1p-48)));
    if (!(all_set(ok) && normal(z))) [[unlikely]]
        return add_special(x, y);
    return z;
}

// --- The products ------------------------------------------------------------------------------------------
//
// Each computes, on a fast path, candidate quadruples by qmul and tests that every leading product p
// computed is finite with |p| < MAX and that the result passes normal(); otherwise it returns
// mul_special.

// Form "table": the operands of the case by a table of lane permutations (the two-limb experiment's
// controls, copied below from its forms, which were removed with its header, on each of the four
// registers), no branch but the one to the case x ∋ 0, y ∋ 0 (two candidates, mul_zero_zero) and the
// cold path.
#if KAIRN_UPWARD2_FORM == KAIRN_UPWARD2_FORM_SSE || KAIRN_UPWARD2_FORM == KAIRN_UPWARD2_FORM_NEON
// The controls of the cases, six 64-bit words each: the lane picks of P (two words), of Q (two),
// and the sign mask of Q (two). On x86-64 vpermilpd selects by bit 1 of each 64-bit control; on
// AArch64 TBL takes byte indices, lane k of the source being bytes 8 k to 8 k + 7.
#if KAIRN_UPWARD2_FORM == KAIRN_UPWARD2_FORM_SSE
inline constexpr std::uint64_t kPick0 = 0, kPick1 = 2;
#else
inline constexpr std::uint64_t kPick0 = 0x0706050403020100u, kPick1 = 0x0f0e0d0c0b0a0908u;
#endif
inline constexpr std::uint64_t kSign = 0x8000000000000000u;
#define KAIRN_UPWARD4_CTL(k)                                                                                     \
    {kCases[k].p0 == 1 ? kPick1 : kPick0, kCases[k].p1 == 1 ? kPick1 : kPick0, kCases[k].q0 == 1 ? kPick1 : kPick0, \
     kCases[k].q1 == 1 ? kPick1 : kPick0, kCases[k].s0 ? kSign : 0, kCases[k].s1 ? kSign : 0}
alignas(16) inline constexpr std::uint64_t kCtl[16][6] = {
    KAIRN_UPWARD4_CTL(0),  KAIRN_UPWARD4_CTL(1),  KAIRN_UPWARD4_CTL(2),  KAIRN_UPWARD4_CTL(3),
    KAIRN_UPWARD4_CTL(4),  KAIRN_UPWARD4_CTL(5),  KAIRN_UPWARD4_CTL(6),  KAIRN_UPWARD4_CTL(7),
    KAIRN_UPWARD4_CTL(8),  KAIRN_UPWARD4_CTL(9),  KAIRN_UPWARD4_CTL(10), KAIRN_UPWARD4_CTL(11),
    KAIRN_UPWARD4_CTL(12), KAIRN_UPWARD4_CTL(13), KAIRN_UPWARD4_CTL(14), KAIRN_UPWARD4_CTL(15)};
#undef KAIRN_UPWARD4_CTL
#endif
#if KAIRN_UPWARD2_FORM == KAIRN_UPWARD2_FORM_NEON
KAIRN_FORCEINLINE int case4(const R4& x, const R4& y) noexcept {
    const uint64x2_t wx = vandq_u64(le0(x.r0), vcombine_u64(vcreate_u64(1), vcreate_u64(2)));
    const uint64x2_t wy = vandq_u64(le0(y.r0), vcombine_u64(vcreate_u64(4), vcreate_u64(8)));
    return int(vaddvq_u64(vorrq_u64(wx, wy)));
}
#else
KAIRN_FORCEINLINE int case4(const R4& x, const R4& y) noexcept { return bits(le0(x.r0)) | (bits(le0(y.r0)) << 2); }
#endif

#if KAIRN_UPWARD2_FORM == KAIRN_UPWARD2_FORM_SSE
KAIRN_FORCEINLINE void pick_case4(const R4& x, const R4& y, int k, R4& p, R4& q) noexcept {
    const __m128i cp = _mm_load_si128(reinterpret_cast<const __m128i*>(&kCtl[k][0]));
    const __m128i cq = _mm_load_si128(reinterpret_cast<const __m128i*>(&kCtl[k][2]));
    const __m128d s = _mm_castsi128_pd(_mm_load_si128(reinterpret_cast<const __m128i*>(&kCtl[k][4])));
    p = R4{_mm_permutevar_pd(x.r0, cp), _mm_permutevar_pd(x.r1, cp), _mm_permutevar_pd(x.r2, cp), _mm_permutevar_pd(x.r3, cp)};
    q = R4{_mm_xor_pd(_mm_permutevar_pd(y.r0, cq), s), _mm_xor_pd(_mm_permutevar_pd(y.r1, cq), s),
           _mm_xor_pd(_mm_permutevar_pd(y.r2, cq), s), _mm_xor_pd(_mm_permutevar_pd(y.r3, cq), s)};
}
#elif KAIRN_UPWARD2_FORM == KAIRN_UPWARD2_FORM_NEON
KAIRN_FORCEINLINE V pick4(V a, uint8x16_t c) noexcept { return vreinterpretq_f64_u8(vqtbl1q_u8(vreinterpretq_u8_f64(a), c)); }
KAIRN_FORCEINLINE V pickq4(V a, uint8x16_t c, uint64x2_t s) noexcept {
    return vreinterpretq_f64_u64(veorq_u64(vreinterpretq_u64_f64(pick4(a, c)), s));
}
KAIRN_FORCEINLINE void pick_case4(const R4& x, const R4& y, int k, R4& p, R4& q) noexcept {
    const uint8x16_t cp = vld1q_u8(reinterpret_cast<const std::uint8_t*>(&kCtl[k][0]));
    const uint8x16_t cq = vld1q_u8(reinterpret_cast<const std::uint8_t*>(&kCtl[k][2]));
    const uint64x2_t s = vld1q_u64(&kCtl[k][4]);
    p = R4{pick4(x.r0, cp), pick4(x.r1, cp), pick4(x.r2, cp), pick4(x.r3, cp)};
    q = R4{pickq4(y.r0, cq, s), pickq4(y.r1, cq, s), pickq4(y.r2, cq, s), pickq4(y.r3, cq, s)};
}
#else
KAIRN_FORCEINLINE double at4(V a, int i) noexcept { return i ? a.v1 : a.v0; }
KAIRN_FORCEINLINE void pick_case4(const R4& x, const R4& y, int k, R4& p, R4& q) noexcept {
    const Case& c = kCases[k];
    auto pp = [&](V a) noexcept { return V{at4(a, c.p0), at4(a, c.p1)}; };
    const M s{c.s0 != 0, c.s1 != 0};
    auto qq = [&](V a) noexcept { return flip(s, V{at4(a, c.q0), at4(a, c.q1)}); };
    p = R4{pp(x.r0), pp(x.r1), pp(x.r2), pp(x.r3)};
    q = R4{qq(y.r0), qq(y.r1), qq(y.r2), qq(y.r3)};
}
#endif

KAIRN_FORCEINLINE R4 mul_table(const R4& x, const R4& y) noexcept {
    const int k = case4(x, y);
    if (k == 0) return mul_zero_zero(x, y);
    R4 p, q;
    pick_case4(x, y, k, p, q);
    bar(q);
    return mul_one(p, q, x, y);
}

// Form "sel2": operands selected by the signs of the bounds with blends, two candidates per lane, the
// greater kept (the two-limb form sel2's selection, now the kernel upward_mul_sel2_2 of
// include/kairn/gen/upward2.hpp, with its argument, on each of the four registers): branch-free, two
// product networks.
KAIRN_FORCEINLINE void select2_4(const R4& x, const R4& y, R4& pa, R4& qa, R4& pb, R4& qb) noexcept {
    const M xle = le0(x.r0);   // lanes: b <= 0, a >= 0
    const M ylt = lt0(y.r0);   // lanes: d < 0, c > 0
    const M ma = mand(mdup0(xle), mswap(ylt));
    const M mb = mand(mdup1(xle), ylt);
    auto sa = [&](V a) noexcept { return blend(ma, dup0(a), dup1(a)); };
    auto sb = [&](V a) noexcept { return blend(mb, dup1(a), dup0(a)); };
    pa = R4{sa(x.r0), sa(x.r1), sa(x.r2), sa(x.r3)};
    pb = R4{sb(x.r0), sb(x.r1), sb(x.r2), sb(x.r3)};
    qa = R4{flip(ma, swap(y.r0)), flip(ma, swap(y.r1)), flip(ma, swap(y.r2)), flip(ma, swap(y.r3))};
    qb = R4{flip(mb, y.r0), flip(mb, y.r1), flip(mb, y.r2), flip(mb, y.r3)};
    bar(qa);
    bar(qb);
}
KAIRN_FORCEINLINE R4 mul_sel2(const R4& x, const R4& y) noexcept {
    R4 pa, qa, pb, qb, a, b, z;
    select2_4(x, y, pa, qa, pb, qb);
    V p1, p2;
    M oka = mall(), okb = mall();
    qmul<V, true>(pa.r0, pa.r1, pa.r2, pa.r3, qa.r0, qa.r1, qa.r2, qa.r3, p1, a.r0, a.r1, a.r2, a.r3, oka);
    qmul<V, true>(pb.r0, pb.r1, pb.r2, pb.r3, qb.r0, qb.r1, qb.r2, qb.r3, p2, b.r0, b.r1, b.r2, b.r3, okb);
    // Only the chosen candidate's exactness matters: the other is an upper bound of a smaller corner
    // (an inexact one that came out above the exact one would have been chosen, and is then tested).
    const M ok = mblend(qmax(a.r0, a.r1, a.r2, a.r3, b.r0, b.r1, b.r2, b.r3, z.r0, z.r1, z.r2, z.r3), oka, okb);
    if (!(all_set(ok) && normal(z)) || any(mor(big(p1), big(p2)))) [[unlikely]]
        return mul_special(x, y);
    return z;
}

// The square, form "sel" (branch-free on the signs; the type's sqr_r chooses by branches): A = (M, m) of
// sqr_r by masks. Where the first limbs differ (u0 != n0), M is the quadruple of the greater one (d =
// RU(u0 - n0) has the sign of u0 - n0: a nonzero difference of two numbers does not round to zero); where
// they are equal (a symmetric interval, [0, 0]: a branch that the signs do not move), qmax's. Limb i of A
// from x_i = (u_i, n_i) and swap(x_i) = (n_i, u_i): lane 0 n_i where u0 < n0, else u_i; lane 1 u_i where
// b <= 0 (u0 <= 0), else n_i; then lane 1 zero where a < 0 < b.
KAIRN_FORCEINLINE R4 sqr_sel(const R4& x) noexcept {
    const M xle = le0(x.r0);   // lanes: b <= 0, a >= 0
    const M l1 = mlane1(), keep = mor(mdup0(xle), mdup1(xle));   // keep: x has one sign
    const V d = sub(x.r0, swap(x.r0));                             // (RU(u0 - n0), RU(n0 - u0))
    R4 a;
    if (!any(veq(d, vzero()))) [[likely]] {
        const M s = mblend(l1, mdup0(xle), le0(d)), k = mornot(keep, l1);
        auto pick = [&](V xr) noexcept { return blend(k, blend(s, swap(xr), xr), vzero()); };
        a = R4{pick(x.r0), pick(x.r1), pick(x.r2), pick(x.r3)};
    } else {
        R4 mx;
        qmax(x.r0, x.r1, x.r2, x.r3, swap(x.r0), swap(x.r1), swap(x.r2), swap(x.r3), mx.r0, mx.r1, mx.r2, mx.r3);
        const M ap = mdup1(xle);
        // Lane 1: xn where a >= 0 (lane 1 of x), else xu where b <= 0 (lane 1 of swap(x)), else 0.
        auto lane_m = [&](V xr, V mr) noexcept { return blend(l1, blend(keep, blend(ap, xr, swap(xr)), vzero()), mr); };
        a = R4{lane_m(x.r0, mx.r0), lane_m(x.r1, mx.r1), lane_m(x.r2, mx.r2), lane_m(x.r3, mx.r3)};
    }
    return sqr_of(a, x);
}

#if KAIRN_UPWARD2_AVX2
// Form "sel4" (AVX2): sel2's two candidates in the four lanes of 256-bit registers, (A | B) for each
// of the four limbs, one product network on four lanes, then the greater of the halves.
KAIRN_FORCEINLINE V4 wide(V lo, V hi) noexcept { return _mm256_set_m128d(hi, lo); }
KAIRN_FORCEINLINE R4 mul_sel4(const R4& x, const R4& y) noexcept {
    R4 pa, qa, pb, qb, z;
    select2_4(x, y, pa, qa, pb, qb);
    V4 p, c0, c1, c2, c3;
    V4 ok = all_mask<V4>();
    qmul<V4, true>(wide(pa.r0, pb.r0), wide(pa.r1, pb.r1), wide(pa.r2, pb.r2), wide(pa.r3, pb.r3), wide(qa.r0, qb.r0), wide(qa.r1, qb.r1),
         wide(qa.r2, qb.r2), wide(qa.r3, qb.r3), p, c0, c1, c2, c3, ok);
    auto lo = [](V4 a) noexcept { return _mm256_castpd256_pd128(a); };
    auto hi = [](V4 a) noexcept { return _mm256_extractf128_pd(a, 1); };
    const M c = qmax(lo(c0), lo(c1), lo(c2), lo(c3), hi(c0), hi(c1), hi(c2), hi(c3), z.r0, z.r1, z.r2, z.r3);
    const M okc = mblend(c, lo(ok), hi(ok));   // the chosen candidate's exactness (as in sel2)
    if (!(all_set(okc) && normal(z)) || any(big(p))) [[unlikely]]
        return mul_special(x, y);
    return z;
}
#endif

}  // namespace
}  // namespace kairn::experimental::upward4::detail
