/// @file
/// EXPERIMENTAL, NOT VERIFIED, not part of the library: no bound stated here is proved. The forms of
/// the product, the square and the sum of the four-limb interval rounded upward that were measured against the
/// ones the type uses (experiments/upward4/README.md), kept for the measurements and the checks only:
/// the type itself (upward4.hpp) does not use them. Requires the rounding mode upward set by
/// kairn::upward::Scope and the options of docs/concepts/upward.md (GCC and Clang -frounding-math).
#pragma once

#include <kairn/experimental/upward2_forms.hpp>
#include <kairn/experimental/upward4.hpp>
#include <kairn/experimental/upward4_arrays.hpp>

namespace kairn::experimental::upward4::detail {

#if KAIRN_UPWARD4_COUNT
/// The calls of the warm path of the prototype "warm" (below), counted as the cold paths are (one set
/// per thread, for the checks only).
inline thread_local long warm_count = 0;
#define KAIRN_UPWARD4_WARM_COUNTED() (++::kairn::experimental::upward4::detail::warm_count)
#else
#define KAIRN_UPWARD4_WARM_COUNTED() ((void)0)
#endif

namespace {

// --- The two sums, each with the type's test and cold path ----------------------------------------------

KAIRN_FORCEINLINE R4 add_accurate_r(const R4& x, const R4& y) noexcept {
    R4 z;
    M ok = mall();
    qadd_accurate(x.r0, x.r1, x.r2, x.r3, y.r0, y.r1, y.r2, y.r3, z.r0, z.r1, z.r2, z.r3, ok);
    ok = mand(ok, not_small(z.r0, mul(vmax(vabs(x.r0), vabs(y.r0)), vset(0x1p-48))));
    if (!(all_set(ok) && normal(z))) [[unlikely]]
        return add_special(x, y);
    return z;
}
KAIRN_FORCEINLINE R4 add_sloppy_r(const R4& x, const R4& y) noexcept {
    R4 z;
    M ok = mall();
    qadd_sloppy(x.r0, x.r1, x.r2, x.r3, y.r0, y.r1, y.r2, y.r3, z.r0, z.r1, z.r2, z.r3, ok);
    ok = mand(ok, not_small(z.r0, mul(vmax(vabs(x.r0), vabs(y.r0)), vset(0x1p-48))));
    if (!(all_set(ok) && normal(z))) [[unlikely]]
        return add_special(x, y);
    return z;
}

// --- Prototypes of 2026-11-28: sums of operands whose magnitudes are far apart ------------------------------
//
// PROTOTYPES, NOT THE TYPE'S, NOT VERIFIED (experiments/upward4/README.md, "Sums of far magnitudes"). The
// type's sum leaves its fast path wherever the smaller head of a lane is positive and more than about 53
// bits below the larger (two_sum_x's test): the error of RU(a + b) is then a - s + b, a run of ones from
// the last place of s down to b, which no number holds.
//
// two_sum_cascade(x, y) -> (s, c1, c2, c3): s = RU(x + y) and its error e = x + y - s written as the sum
// of three numbers c1 + c2 + c3 and a rest d = e - c1 - c2 - c3 <= 0 that is left out (leaving it out
// rounds up): s + c1 + c2 + c3 >= x + y. With a the operand of the greater magnitude and b the other:
//   r   = RU(a - s)
//   c1  = RU(r + b)      the error rounded up (what the type's two_sum gives)
//   n1  = RU(r - c1)     minus the part of b that c1 took
//   c2  = RU(b + n1)
//   n2  = RU(n1 - c2)
//   c3  = RU(b + n2)
// THE UPPER BOUND, for any numbers (no overflow), with no lemma: every operation rounds up, so r >= a - s,
// e = (a - s) + b <= r + b <= c1; e - c1 <= r + b - c1 <= b + n1 <= c2; e - c1 - c2 <= b + n1 - c2 <=
// b + n2 <= c3. (The n's are the negated q's of a cascade written with differences, q1 = c1 - r: carried
// negated, each is rounded the way that keeps the chain an upper bound, at no cost: the same operations.)
// THE EXACTNESS, which only the tightness needs (the checks test it, check_cascade in check.cpp): r = a -
// s exactly (Fast2Sum's first two operations in a directed mode when |a| >= |b|: Boldo, Graillat and
// Muller 2017, the lemma the type already relies on), so e = r + b; where e is a number, c1 = e, n1 = -b,
// c2 = 0, n2 = -b, c3 = 0 exactly; where it is not, b > 0 and r <= -b (s >= a + b), so |r| >= |b|, and the
// same lemma on the pairs (r, b), (n1, b), (n2, b) (|n_k| >= b) makes each n exact: e = c1 + c2 + c3 + d
// with each c_k <= 0 and d = b + n2 - c3 in (-ulp(c3), 0]. Each step peels about 53 bits of the run of
// ones: c1 at the level of the last place of s (level 1), c2 at level 2, c3 at level 3, d below level 4.
// Where e is a number (every sum the type's fast path keeps), c1 = e and c2 = c3 = d = 0: the same values
// as two_sum_x's.
template <class P>
KAIRN_FORCEINLINE void two_sum_cascade(P x, P y, P& s, P& c1, P& c2, P& c3) noexcept {
    const auto m = ge_abs(x, y);
    const P a = blend(m, x, y), b = blend(m, y, x);
    s = add(x, y);
    const P r = sub(a, s);
    c1 = add(r, b);
    const P n1 = sub(r, c1);
    c2 = add(b, n1);
    const P n2 = sub(n1, c2);
    c3 = add(b, n2);
}

// qadd_cascade: the type's accurate network (qadd_accurate) with the heads' two-sum replaced by the
// cascade: c1 takes the place of e0 in level 1, c2 joins level 2 by one more two_sum_nonpos (its error
// g3, of level 3, with c3, of level 3, joins the last level: t4 rounded up, each rounding a unit of the
// last place of a level-3 term; in a sum of far magnitudes the head steps up and back down through the
// levels, whose terms are then larger than the result's, and the excess measured reaches 12 u^4, against
// 2 for the type's: README). Every term after the heads is still not positive, so every two-sum after the
// heads' has an exact error (two_sum_nonpos), and no test of exactness is needed. Where the heads' error
// is a number, c2 = c3 = g3 = 0 and the values are qadd_accurate's.
template <class P>
KAIRN_FORCEINLINE void qadd_cascade(P x0, P x1, P x2, P x3, P y0, P y1, P y2, P y3, P& z0, P& z1, P& z2, P& z3) noexcept {
    P s0, c1, c2, c3, s1, e1, s2, e2, s3, e3;
    two_sum_cascade(x0, y0, s0, c1, c2, c3);
    two_sum_nonpos(x1, y1, s1, e1);
    two_sum_nonpos(x2, y2, s2, e2);
    two_sum_nonpos(x3, y3, s3, e3);
    P t1, f1, u, g1, t2, g2, g3, h1, h2, t3, h3;
    two_sum_nonpos(s1, c1, t1, f1);
    two_sum(s0, t1, s0, t1);
    two_sum_nonpos(s2, e1, u, g1);
    two_sum_nonpos(u, f1, u, g2);
    two_sum_nonpos(u, c2, t2, g3);
    two_sum_nonpos(s3, e2, u, h1);
    two_sum_nonpos(u, g1, u, h2);
    two_sum_nonpos(u, g2, t3, h3);
    const P t4 = add(add(c3, g3), add(e3, add(h1, add(h2, h3))));
    renorm5_sum(s0, t1, t2, t3, t4, z0, z1, z2, z3);
}

// The same with the level-3 terms kept exactly: c3 and g3 join level 3 by two more two_sum_nonpos, their
// errors (level 4) join t4 ("cascade3", to measure what rounding them into t4 costs in tightness).
template <class P>
KAIRN_FORCEINLINE void qadd_cascade3(P x0, P x1, P x2, P x3, P y0, P y1, P y2, P y3, P& z0, P& z1, P& z2, P& z3) noexcept {
    P s0, c1, c2, c3, s1, e1, s2, e2, s3, e3;
    two_sum_cascade(x0, y0, s0, c1, c2, c3);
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
    const P t4 = add(add(h4, h5), add(e3, add(h1, add(h2, h3))));
    renorm5_sum(s0, t1, t2, t3, t4, z0, z1, z2, z3);
}

// "cascadeb": c3 kept exactly in level 3 (one two_sum_nonpos more than "cascade"), g3 rounded into t4.
template <class P>
KAIRN_FORCEINLINE void qadd_cascadeb(P x0, P x1, P x2, P x3, P y0, P y1, P y2, P y3, P& z0, P& z1, P& z2, P& z3) noexcept {
    P s0, c1, c2, c3, s1, e1, s2, e2, s3, e3;
    two_sum_cascade(x0, y0, s0, c1, c2, c3);
    two_sum_nonpos(x1, y1, s1, e1);
    two_sum_nonpos(x2, y2, s2, e2);
    two_sum_nonpos(x3, y3, s3, e3);
    P t1, f1, u, g1, t2, g2, g3, h1, h2, t3, h3, h4;
    two_sum_nonpos(s1, c1, t1, f1);
    two_sum(s0, t1, s0, t1);
    two_sum_nonpos(s2, e1, u, g1);
    two_sum_nonpos(u, f1, u, g2);
    two_sum_nonpos(u, c2, t2, g3);
    two_sum_nonpos(s3, e2, u, h1);
    two_sum_nonpos(u, g1, u, h2);
    two_sum_nonpos(u, g2, u, h3);
    two_sum_nonpos(u, c3, t3, h4);
    const P t4 = add(add(g3, h4), add(e3, add(h1, add(h2, h3))));
    renorm5_sum(s0, t1, t2, t3, t4, z0, z1, z2, z3);
}

// The cascade one step deeper: n3 = RU(n2 - c3), c4 = RU(b + n3) (the same reasons); the rest left out is
// then below level 5.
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
// "cascade4": cascade3 with the deeper cascade, c4 joining t4.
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
// "cascadel4": "cascade" (c3 and g3 rounded into t4) with the deeper cascade's c4 also in t4: what the
// rest d left out costs, apart from the roundings of t4.
template <class P>
KAIRN_FORCEINLINE void qadd_cascadel4(P x0, P x1, P x2, P x3, P y0, P y1, P y2, P y3, P& z0, P& z1, P& z2, P& z3) noexcept {
    P s0, c1, c2, c3, c4, s1, e1, s2, e2, s3, e3;
    two_sum_cascade4(x0, y0, s0, c1, c2, c3, c4);
    two_sum_nonpos(x1, y1, s1, e1);
    two_sum_nonpos(x2, y2, s2, e2);
    two_sum_nonpos(x3, y3, s3, e3);
    P t1, f1, u, g1, t2, g2, g3, h1, h2, t3, h3;
    two_sum_nonpos(s1, c1, t1, f1);
    two_sum(s0, t1, s0, t1);
    two_sum_nonpos(s2, e1, u, g1);
    two_sum_nonpos(u, f1, u, g2);
    two_sum_nonpos(u, c2, t2, g3);
    two_sum_nonpos(s3, e2, u, h1);
    two_sum_nonpos(u, g1, u, h2);
    two_sum_nonpos(u, g2, t3, h3);
    const P t4 = add(add(c3, add(g3, c4)), add(e3, add(h1, add(h2, h3))));
    renorm5_sum(s0, t1, t2, t3, t4, z0, z1, z2, z3);
}
KAIRN_FORCEINLINE R4 add_cascadel4_r(const R4& x, const R4& y) noexcept {
    R4 z;
    qadd_cascadel4(x.r0, x.r1, x.r2, x.r3, y.r0, y.r1, y.r2, y.r3, z.r0, z.r1, z.r2, z.r3);
    const M ok = not_small(z.r0, mul(vmax(vabs(x.r0), vabs(y.r0)), vset(0x1p-48)));
    if (!(all_set(ok) && normal(z))) [[unlikely]]
        return add_special(x, y);
    return z;
}
KAIRN_FORCEINLINE R4 add_cascadeb_r(const R4& x, const R4& y) noexcept {
    R4 z;
    qadd_cascadeb(x.r0, x.r1, x.r2, x.r3, y.r0, y.r1, y.r2, y.r3, z.r0, z.r1, z.r2, z.r3);
    const M ok = not_small(z.r0, mul(vmax(vabs(x.r0), vabs(y.r0)), vset(0x1p-48)));
    if (!(all_set(ok) && normal(z))) [[unlikely]]
        return add_special(x, y);
    return z;
}
KAIRN_FORCEINLINE R4 add_cascade4_r(const R4& x, const R4& y) noexcept {
    R4 z;
    qadd_cascade4(x.r0, x.r1, x.r2, x.r3, y.r0, y.r1, y.r2, y.r3, z.r0, z.r1, z.r2, z.r3);
    const M ok = not_small(z.r0, mul(vmax(vabs(x.r0), vabs(y.r0)), vset(0x1p-48)));
    if (!(all_set(ok) && normal(z))) [[unlikely]]
        return add_special(x, y);
    return z;
}

// The tests that remain: a deep cancellation (as the type's), and the invariant.
KAIRN_FORCEINLINE M sum_ok(const R4& x, const R4& y, const R4& z) noexcept {
    return mand(not_small(z.r0, mul(vmax(vabs(x.r0), vabs(y.r0)), vset(0x1p-48))), normal_lanes(z.r0, z.r1, z.r2, z.r3));
}

// Prototype "cascade": the cascade on the fast path, no test of exactness.
KAIRN_FORCEINLINE R4 add_cascade_r(const R4& x, const R4& y) noexcept {
    R4 z;
    qadd_cascade(x.r0, x.r1, x.r2, x.r3, y.r0, y.r1, y.r2, y.r3, z.r0, z.r1, z.r2, z.r3);
    const M ok = not_small(z.r0, mul(vmax(vabs(x.r0), vabs(y.r0)), vset(0x1p-48)));
    if (!(all_set(ok) && normal(z))) [[unlikely]]
        return add_special(x, y);
    return z;
}
KAIRN_FORCEINLINE R4 add_cascade3_r(const R4& x, const R4& y) noexcept {
    R4 z;
    qadd_cascade3(x.r0, x.r1, x.r2, x.r3, y.r0, y.r1, y.r2, y.r3, z.r0, z.r1, z.r2, z.r3);
    const M ok = not_small(z.r0, mul(vmax(vabs(x.r0), vabs(y.r0)), vset(0x1p-48)));
    if (!(all_set(ok) && normal(z))) [[unlikely]]
        return add_special(x, y);
    return z;
}

// Prototype "warm": the type's fast path unchanged; where only its test of the heads' exactness failed,
// the deepest cascade (cascade4) as a second path (not inlined: the fast path's code stays as it is), and the exact cold path
// where that fails too.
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
    qadd_accurate(x.r0, x.r1, x.r2, x.r3, y.r0, y.r1, y.r2, y.r3, z.r0, z.r1, z.r2, z.r3, okx);
    const M ok = not_small(z.r0, mul(vmax(vabs(x.r0), vabs(y.r0)), vset(0x1p-48)));
    if (!(all_set(mand(okx, ok)) && normal(z))) [[unlikely]]
        return all_set(okx) ? add_special(x, y) : add_warm_path(x, y);
    return z;
}

// Prototype "warmi": "warm" with the second path written in the operator (not a call), so that the
// operands stay in registers (a call passes the two R4 through memory on x86-64).
KAIRN_FORCEINLINE R4 add_warmi_r(const R4& x, const R4& y) noexcept {
    R4 z;
    M okx = mall();
    qadd_accurate(x.r0, x.r1, x.r2, x.r3, y.r0, y.r1, y.r2, y.r3, z.r0, z.r1, z.r2, z.r3, okx);
    const M ok = not_small(z.r0, mul(vmax(vabs(x.r0), vabs(y.r0)), vset(0x1p-48)));
    if (!(all_set(mand(okx, ok)) && normal(z))) [[unlikely]] {
        if (all_set(okx)) return add_special(x, y);
        KAIRN_UPWARD4_WARM_COUNTED();
        qadd_cascade4(x.r0, x.r1, x.r2, x.r3, y.r0, y.r1, y.r2, y.r3, z.r0, z.r1, z.r2, z.r3);
        if (!(all_set(not_small(z.r0, mul(vmax(vabs(x.r0), vabs(y.r0)), vset(0x1p-48)))) && normal(z))) [[unlikely]]
            return add_special(x, y);
    }
    return z;
}

// Prototype "lanes": the type's fast path; its cold path recomputes only the lanes that failed a test
// (each lane of the fast path is computed and tested on its own: a lane that passed is that bound's
// result), the others kept. The empty set (NaN heads in both lanes) fails in both.
KAIRN_DETAIL_COLD R4 add_special_lanes(R4 x, R4 y, R4 z, int bad) noexcept {
    KAIRN_UPWARD4_COUNTED(0);
    pin(x);
    bar(y);
    bar(z);
    const Q u = (bad & 1) ? ssum(lane_of(x, 0), lane_of(y, 0)) : lane_of(z, 0);
    const Q n = (bad & 2) ? ssum(lane_of(x, 1), lane_of(y, 1)) : lane_of(z, 1);
    R4 r = of_lanes(u, n);
    bar(r);
    return r;
}
KAIRN_FORCEINLINE R4 add_lanes_r(const R4& x, const R4& y) noexcept {
    R4 z;
    M ok = mall();
    qadd_accurate(x.r0, x.r1, x.r2, x.r3, y.r0, y.r1, y.r2, y.r3, z.r0, z.r1, z.r2, z.r3, ok);
    ok = mand(ok, sum_ok(x, y, z));
    if (!all_set(ok)) [[unlikely]]
        return add_special_lanes(x, y, z, 3 & ~u2d::bits(ok));
    return z;
}

// Prototype "cascade+lanes": the cascade on the fast path and the cold path lane by lane.
KAIRN_FORCEINLINE R4 add_cascade_lanes_r(const R4& x, const R4& y) noexcept {
    R4 z;
    qadd_cascade(x.r0, x.r1, x.r2, x.r3, y.r0, y.r1, y.r2, y.r3, z.r0, z.r1, z.r2, z.r3);
    const M ok = sum_ok(x, y, z);
    if (!all_set(ok)) [[unlikely]]
        return add_special_lanes(x, y, z, 3 & ~u2d::bits(ok));
    return z;
}

// Reference "inexact": the type's network with the heads' two-sum not tested (the two-limb type's way:
// its error rounded up, an upper bound, not exact): only to measure what that costs in tightness.
KAIRN_FORCEINLINE R4 add_inexact_r(const R4& x, const R4& y) noexcept {
    R4 z;
    M ignored = mall();
    qadd_accurate(x.r0, x.r1, x.r2, x.r3, y.r0, y.r1, y.r2, y.r3, z.r0, z.r1, z.r2, z.r3, ignored);
    const M ok = not_small(z.r0, mul(vmax(vabs(x.r0), vabs(y.r0)), vset(0x1p-48)));
    if (!(all_set(ok) && normal(z))) [[unlikely]]
        return add_special(x, y);
    return z;
}

// x + t for a number t with the cascade (the type's add_num_r with its heads' two-sum replaced): (s0, c1,
// c2, c3) = cascade(x0, t); (t1, f1) = two_sum_nonpos(x1, c1); (s0, t1) = two_sum(s0, t1); (u, g) =
// two_sum_nonpos(x2, f1); (t2, g2) = two_sum_nonpos(u, c2); (t3, h) = two_sum_nonpos(x3, g);
// t4 = RU(RU(c3 + g2) + h); renorm5_sum(s0, t1, t2, t3, t4).
KAIRN_FORCEINLINE R4 add_num_cascade_r(const R4& x, double t) noexcept {
    V tt = vmake(t, -t);
    bar(tt);
    V s0, c1, c2, c3, t1, f1, u, g, t2, g2, t3, h;
    two_sum_cascade(x.r0, tt, s0, c1, c2, c3);
    two_sum_nonpos(x.r1, c1, t1, f1);
    two_sum(s0, t1, s0, t1);
    two_sum_nonpos(x.r2, f1, u, g);
    two_sum_nonpos(u, c2, t2, g2);
    two_sum_nonpos(x.r3, g, t3, h);
    const V t4 = add(add(c3, g2), h);
    R4 z;
    renorm5_sum(s0, t1, t2, t3, t4, z.r0, z.r1, z.r2, z.r3);
    const M ok = not_small(z.r0, mul(vmax(vabs(x.r0), vabs(tt)), vset(0x1p-48)));
    if (!(all_set(ok) && normal(z)) || !(std::fabs(t) < kInf)) [[unlikely]]
        return add_num_special(x, t);
    return z;
}
// The same with cascade4's network: c3 and the level-3 error g2 joining level 3 exactly, c4 the last
// level: (s0, c1..c4) = cascade4(x0, t); (t1, f1) = nonpos(x1, c1); (s0, t1) = two_sum(s0, t1); (u, g) =
// nonpos(x2, f1); (t2, g2) = nonpos(u, c2); (u, h1) = nonpos(x3, g); (u, h2) = nonpos(u, g2); (t3, h3) =
// nonpos(u, c3); t4 = RU(c4 + RU(h1 + RU(h2 + h3))); renorm5_sum(s0, t1, t2, t3, t4).
KAIRN_FORCEINLINE R4 add_num_cascade4_r(const R4& x, double t) noexcept {
    V tt = vmake(t, -t);
    bar(tt);
    V s0, c1, c2, c3, c4, t1, f1, u, g, t2, g2, t3, h1, h2, h3;
    two_sum_cascade4(x.r0, tt, s0, c1, c2, c3, c4);
    two_sum_nonpos(x.r1, c1, t1, f1);
    two_sum(s0, t1, s0, t1);
    two_sum_nonpos(x.r2, f1, u, g);
    two_sum_nonpos(u, c2, t2, g2);
    two_sum_nonpos(x.r3, g, u, h1);
    two_sum_nonpos(u, g2, u, h2);
    two_sum_nonpos(u, c3, t3, h3);
    const V t4 = add(c4, add(h1, add(h2, h3)));
    R4 z;
    renorm5_sum(s0, t1, t2, t3, t4, z.r0, z.r1, z.r2, z.r3);
    const M ok = not_small(z.r0, mul(vmax(vabs(x.r0), vabs(tt)), vset(0x1p-48)));
    if (!(all_set(ok) && normal(z)) || !(std::fabs(t) < kInf)) [[unlikely]]
        return add_num_special(x, t);
    return z;
}

// The functions on arrays with a prototype's network: add_arrays<F>(z, x, y) is upward4_arrays.hpp's add
// with the sum of each pack computed by qadd_cascade (F = 1) or qadd_cascade4 (F = 4) and the same tests
// but the heads' exactness (a deep cancellation, the invariant lane by lane); a pack in which an element
// fails, and the remainder, through the prototype's operator (add_cascade_r, add_cascade4_r), so that each
// element is that operator's result bit for bit (the checks compare them).
template <int F>
KAIRN_FORCEINLINE void sum_bound_cascade(const AP* x, const AP* y, AP* z, AM& ok) noexcept {
    if constexpr (F == 4) qadd_cascade4(x[0], x[1], x[2], x[3], y[0], y[1], y[2], y[3], z[0], z[1], z[2], z[3]);
    else qadd_cascade(x[0], x[1], x[2], x[3], y[0], y[1], y[2], y[3], z[0], z[1], z[2], z[3]);
    ok = mand(ok, not_small(z[0], mul(vmax(vabs(x[0]), vabs(y[0])), bcast<AP>(0x1p-48))));
    ok = mand(ok, normal_lanes(z[0], z[1], z[2], z[3]));
}
template <int F>
KAIRN_FORCEINLINE Interval add_element_cascade(const Interval& p, const Interval& q) noexcept {
    R4 a = p.r_, b = q.r_;
    pin(a);
    bar(b);
    R4 z = F == 4 ? add_cascade4_r(a, b) : add_cascade_r(a, b);
    bar(z);
    return Interval(z);
}
template <int F>
void add_arrays(const View<double>& z, const View<const double>& x, const View<const double>& y) noexcept {
    ::kairn::upward::detail::RegisterScope scope;
    const std::size_t n = z.size;
    std::size_t k = 0;
    for (; k + kAW <= n; k += kAW) {
        Pack a = load(x, k), b = load(y, k);
        barriers(a, b);
        Pack c;
        AM ok = all_mask<AP>();
        sum_bound_cascade<F>(a.u, b.u, c.u, ok);
        sum_bound_cascade<F>(a.n, b.n, c.n, ok);
        if (!all_set(ok)) [[unlikely]] {
            for (std::size_t j = k; j < k + kAW; ++j) put(z, j, add_element_cascade<F>(element(x, j), element(y, j)));
            continue;
        }
        store(z, k, c);
    }
    for (; k < n; ++k) put(z, k, add_element_cascade<F>(element(x, k), element(y, k)));
}

// --- The products ------------------------------------------------------------------------------------------
//
// Each computes, on a fast path, candidate quadruples by qmul and tests that every leading product p
// computed is finite with |p| < MAX and that the result passes normal(); otherwise it returns
// mul_special.

// Form "table": the operands of the case by a table of lane permutations (the two-limb experiment's
// controls, upward2_forms.hpp, on each of the four registers), no branch but the one to the case x ∋ 0,
// y ∋ 0 (two candidates, mul_zero_zero) and the cold path.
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
    const __m128i cp = _mm_load_si128(reinterpret_cast<const __m128i*>(&u2d::kCtl[k][0]));
    const __m128i cq = _mm_load_si128(reinterpret_cast<const __m128i*>(&u2d::kCtl[k][2]));
    const __m128d s = _mm_castsi128_pd(_mm_load_si128(reinterpret_cast<const __m128i*>(&u2d::kCtl[k][4])));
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
    const uint8x16_t cp = vld1q_u8(reinterpret_cast<const std::uint8_t*>(&u2d::kCtl[k][0]));
    const uint8x16_t cq = vld1q_u8(reinterpret_cast<const std::uint8_t*>(&u2d::kCtl[k][2]));
    const uint64x2_t s = vld1q_u64(&u2d::kCtl[k][4]);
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
// greater kept (the two-limb form sel2's selection, upward2_forms.hpp, with its argument, on each of
// the four registers): branch-free, two product networks.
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
