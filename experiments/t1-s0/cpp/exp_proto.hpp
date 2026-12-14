// Probe S0 (experiments only, not part of the library, not verified): exp on enclosures by composition
// of operations of the type whose kernels are proved, plus one certified number.
//
//   x = (64 q + j) ln(2)/64 + r,  exp(x) = 2^q 2^(j/64) exp(r),  |r| <= rho = 45/8192 (>= ln(2)/128).
//   - k = 64 q + j = round(x 64/ln 2) from a head (any rounding: soundness does not depend on k);
//   - R = X - k c0 - k c1 - k c2 - k L_tail, with c_i doubles of 35 bits (k c_i exact, |k| < 2^17, a
//     product of doubles that the proof must show exact) and L_tail an enclosure of
//     ln(2)/64 - (c0 + c1 + c2): each step a difference with a point, or a product with a double, of
//     the type (Cody and Waite's splitting of the constant, W. J. Cody, W. Waite, Software Manual for
//     the Elementary Functions, 1980; J.-M. Muller, Elementary Functions, 3rd ed., 2016, ch. 11);
//   - the reduced range is checked at run time: R inside [-rho, rho] (heads), else the endpoints are
//     evaluated one by one (exp is increasing);
//   - P(R) by Horner on enclosures C_n of 1/n!, n <= N (N = 11 for two limbs, 20 for four), plus
//     [-eps, eps], eps = 2^-112 (2^-218): |exp(r) - P_N(r)| <= eps on [-rho, rho] is the certificate
//     (experiments/t1-s0/rocq/interval/Exp2L*.v, Exp4L*.v, CoqInterval);
//   - times the enclosure T_j of 2^(j/64), times 2^q (a product with a double, in two steps when
//     |q| > 1000, so that overflow gives +inf and underflow a bound at least 0).
// Special values handled only as far as the probe needs: empty, NaN, unbounded bounds (exp(-inf) = 0,
// exp(+inf) = +inf); the result of the default interval and of the ball at the top of the range is
// whatever the type's kernels give.
#pragma once

#include "exp_constants.hpp"
#include "upward_res.hpp"

#include <kairn/kairn.hpp>

#include <cmath>
#include <limits>

namespace t1s0::ex {

constexpr double kRho = 0x1.68p-8;   // 45/8192

template <class E>
struct Ops;

// ---------------------------------------------------------------- the round-up interval, K limbs
template <int K>
struct Ops<kairn::upward::Interval<double, K>> {
    using E = kairn::upward::Interval<double, K>;
    static constexpr int N = K == 2 ? 11 : 20;
    static constexpr double eps = K == 2 ? 0x1p-112 : 0x1p-218;
    static constexpr double near_point = K == 2 ? 0x1p-82 : 0x1p-188;
    static double width(const E& a) { return kairn::upward::width(a); }
    static E point(double a) { return E(a); }
    static E add(const E& a, const E& b) { return a + b; }
    static E mul(const E& a, const E& b) { return a * b; }
    static E sub(const E& a, const E& b) { return a - b; }
    static E mul_d(const E& a, double t) { return a * t; }
    static E add_d(const E& a, double t) { return a + t; }
    static double lo(const E& a) { return a.lower(); }
    static double hi(const E& a) { return a.upper(); }
    static double mid_head(const E& a) { return 0.5 * a.lower() + 0.5 * a.upper(); }
    static E pm(double e) { return E(-e, e); }
    static E konst(const expc::Const& c) {
        const auto x4 = kairn::upward::Interval<double, 4>::from_limbs(c.up4);
        if constexpr (K == 4) return x4;
        else return E(x4);
    }
    static bool empty(const E& a) { return a.is_empty(); }
    static E empty_set() { return E::empty(); }
    static E point_lo(const E& a) { return up::point_lower(a); }
    static E point_hi(const E& a) { return up::point_upper(a); }
    static E join(const E& upper_from, const E& lower_from) { return up::join(upper_from, lower_from); }
    static E zero_to(const E& a) {   // [0, sup a]
        double p[2 * K];
        a.to_limbs(p);
        for (int i = 0; i < K; ++i) p[2 * i + 1] = 0.0;
        return E::from_limbs(p);
    }
    static E whole() { return E::whole(); }
};

// ---------------------------------------------------------------- the default Interval<double, 2>
template <>
struct Ops<kairn::Interval<double, 2>> {
    using E = kairn::Interval<double, 2>;
    using X2 = kairn::Expansion<double, 2>;
    static constexpr int N = 11;
    static constexpr double eps = 0x1p-112;
    static constexpr double near_point = 0x1p-82;
    static double width(const E& a) { return (a.upper() - a.lower()).limb[0]; }
    static E point(double a) { return E::from_bounds(a, a); }
    static E add(const E& a, const E& b) { return a + b; }
    static E mul(const E& a, const E& b) { return a * b; }
    static E sub(const E& a, const E& b) { return a - b; }
    static E mul_d(const E& a, double t) { return a * point(t); }
    static E add_d(const E& a, double t) { return a + point(t); }
    // Outward heads: a bound (h, l) normalized to nearest lies within [pred h, succ h].
    static double lo(const E& a) { return std::nextafter(a.lower().limb[0], -INFINITY); }
    static double hi(const E& a) { return std::nextafter(a.upper().limb[0], INFINITY); }
    static double mid_head(const E& a) { return 0.5 * a.lower().limb[0] + 0.5 * a.upper().limb[0]; }
    static E pm(double e) { return E::from_bounds(-e, e); }
    static E konst(const expc::Const& c) {
        return E::from_bounds(X2::from_limbs(c.lo2), X2::from_limbs(c.hi2));
    }
    static bool empty(const E& a) { return a.is_empty(); }
    static E empty_set() { return E::empty(); }
    static E point_lo(const E& a) { return E::from_bounds(a.lower(), a.lower()); }
    static E point_hi(const E& a) { return E::from_bounds(a.upper(), a.upper()); }
    static E join(const E& upper_from, const E& lower_from) {
        return E::from_bounds(lower_from.lower(), upper_from.upper());
    }
    static E zero_to(const E& a) { return E::from_bounds(X2(0.0), a.upper()); }
    static E whole() { return E::whole(); }
};

// ---------------------------------------------------------------- Ball<double, 2>
template <>
struct Ops<kairn::Ball<double, 2>> {
    using E = kairn::Ball<double, 2>;
    using X2 = kairn::Expansion<double, 2>;
    static constexpr int N = 11;
    static constexpr double eps = 0x1p-112;
    static constexpr double near_point = 0x1p-82;
    static double width(const E& a) { return 2 * a.radius(); }
    static E point(double a) { return E(a); }
    static E add(const E& a, const E& b) { return a + b; }
    static E mul(const E& a, const E& b) { return a * b; }
    static E sub(const E& a, const E& b) { return a - b; }
    static E mul_d(const E& a, double t) { return a * t; }
    static E add_d(const E& a, double t) { return a + t; }
    static double lo(const E& a) { return std::nextafter(a.lower().limb[0], -INFINITY); }
    static double hi(const E& a) { return std::nextafter(a.upper().limb[0], INFINITY); }
    static double mid_head(const E& a) { return a.center().limb[0]; }
    static E pm(double e) { return E(X2(0.0), e); }
    static E konst(const expc::Const& c) { return E(X2::from_limbs(c.c2), c.r2); }
    static bool empty(const E&) { return false; }
    static E empty_set() { return E(0.0); }
    static E point_lo(const E& a) { return E(a.lower()); }
    static E point_hi(const E& a) { return E(a.upper()); }
    static E join(const E& upper_from, const E& lower_from) {
        return E(kairn::Interval<double, 2>::from_bounds(lower_from.lower(), upper_from.upper()));
    }
    static E zero_to(const E& a) { return E(kairn::Interval<double, 2>::from_bounds(X2(0.0), a.upper())); }
    static E whole() { return E::whole(); }
};

// The enclosure of exp on X, when the reduction of X by k lands in [-rho, rho]; ok = false otherwise.
// The constants as enclosures of the type, made once (exact moves of stored limbs).
template <class E>
struct Table {
    E inv_fact[expc::kMaxN + 1];
    E pow2[64];
    E tail;
    Table() {
        for (int n = 0; n <= expc::kMaxN; ++n) inv_fact[n] = Ops<E>::konst(expc::inv_fact[n]);
        for (int j = 0; j < 64; ++j) pow2[j] = Ops<E>::konst(expc::pow2_j64[j]);
        tail = Ops<E>::konst(expc::ln2_64_tail[0]);
    }
};
template <class E>
inline const Table<E>& table() {
    static const Table<E> t;
    return t;
}

template <class E>
inline E exp_core(const E& X, double k, bool& ok) {
    using O = Ops<E>;
    const Table<E>& tb = table<E>();
    E R = X;
    // k c_i is exact (|k| < 2^17, c_i of 35 bits: at most 52 bits), in every rounding mode.
    for (int i = 0; i < 3; ++i) R = O::sub(R, O::point(up::bar(k * expc::ln2_64_pieces[i])));
    R = O::sub(R, O::mul_d(tb.tail, k));
    ok = O::lo(R) >= -kRho && O::hi(R) <= kRho;
    if (!ok) return R;
    E H = tb.inv_fact[O::N];
    for (int n = O::N - 1; n >= 0; --n) {
        H = O::mul(H, R);
        H = n <= 1 ? O::add_d(H, 1.0) : n == 2 ? O::add_d(H, 0.5) : O::add(H, tb.inv_fact[n]);
    }
    H = O::add(H, O::pm(O::eps));
    const long kk = long(k);
    const long q = kk >= 0 ? kk / 64 : -((-kk + 63) / 64);
    const int j = int(kk - 64 * q);
    if (j != 0) H = O::mul(H, tb.pow2[j]);
    if (q > 1000 || q < -1000) {
        const long q1 = q / 2;
        H = O::mul_d(H, std::ldexp(1.0, int(q1)));
        H = O::mul_d(H, std::ldexp(1.0, int(q - q1)));
    } else if (q != 0) {
        H = O::mul_d(H, std::ldexp(1.0, int(q)));
    }
    return H;
}

inline double k_of(double x) {
    if (x > 710.0) x = 710.0;
    if (x < -746.0) x = -746.0;
    return std::round(x * expc::inv_ln2_64);   // std::round does not depend on the rounding mode
}

// exp on an enclosure X of finite bounds: one evaluation when X reduces into [-rho, rho] with one k,
// otherwise the two endpoints (each a near point).
template <class E>
inline E exp(const E& X) {
    using O = Ops<E>;
    if (O::empty(X)) return O::empty_set();
    const double xl = O::lo(X), xh = O::hi(X);
    if (!(xl > -INFINITY) || !(xh < INFINITY)) return O::whole();   // not handled by the probe
    if (xh > 710.0) return O::whole();                               // overflow: not handled by the probe
    bool ok;
    // One evaluation for a near point (width at most 2^-(53 K - 24) of max(1, |x|): the interval
    // Horner's dependency then adds about 1% of a width of a few units in the last place); otherwise
    // the two endpoints, each a near point.
    if (O::width(X) <= O::near_point * std::fmax(1.0, std::fmax(std::fabs(xl), std::fabs(xh)))) {
        E Z = exp_core(X, k_of(O::mid_head(X)), ok);
        if (ok) return Z;
    }
    const E PL = O::point_lo(X), PH = O::point_hi(X);
    E ZL = exp_core(PL, k_of(O::mid_head(PL)), ok);
    if (!ok) return O::whole();
    E ZH = exp_core(PH, k_of(O::mid_head(PH)), ok);
    if (!ok) return O::whole();
    return O::join(ZH, ZL);
}

// The default interval through the ball, bound by bound: exp is increasing, so each bound is the
// ball's bound on the matching endpoint (a point).
inline kairn::Interval<double, 2> exp_via_ball(const kairn::Interval<double, 2>& X) {
    using B2 = kairn::Ball<double, 2>;
    if (X.is_empty()) return kairn::Interval<double, 2>::empty();
    const auto xl = X.lower(), xu = X.upper();
    if (!std::isfinite(xl.limb[0]) || !std::isfinite(xu.limb[0]) || xu.limb[0] > 710.0)
        return kairn::Interval<double, 2>::whole();   // not handled by the probe
    const B2 L = exp(B2(xl));
    if (xl.limb[0] == xu.limb[0] && xl.limb[1] == xu.limb[1])
        return kairn::Interval<double, 2>::from_bounds(L.lower(), L.upper());
    const B2 U = exp(B2(xu));
    return kairn::Interval<double, 2>::from_bounds(L.lower(), U.upper());
}

}  // namespace t1s0::ex
