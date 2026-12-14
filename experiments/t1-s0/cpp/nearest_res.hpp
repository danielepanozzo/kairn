// Probe S0 (experiments only, not part of the library, not verified): division and square root of the
// default enclosures kairn::Interval<double, 2> and kairn::Ball<double, 2> (rounding to nearest) by
// the residual method, from their proved operations (sum, difference, product, the products and sums
// with a number or an Expansion, from_bounds, the conversions), with the approximation q (or s) of
// two limbs from the double-word algorithms of dw_divsqrt.hpp (any approximation is sound):
//   e / c = q + (e - q c) / c,          sqrt(e) = s + (e - s^2) / (sqrt(e) + s).
// The one-limb enclosures of 1/c and 1/(sqrt(e) + s) are computed to nearest and widened by relative
// margins of 2^-50 (each covers a few roundings of relative error at most u = 2^-53 each): a probe
// shortcut; a library version would use Kairn's directed one-limb primitives. Finite operands only;
// 0 in the divisor gives the whole line (the probe), a negative argument of sqrt is clipped at 0.
#pragma once

#include "dw_divsqrt.hpp"

#include <kairn/kairn.hpp>

#include <cmath>

namespace t1s0::nr {

using X2 = kairn::Expansion<double, 2>;
using I2 = kairn::Interval<double, 2>;
using B2 = kairn::Ball<double, 2>;

inline X2 x2(dw::DW v) {
    const double l[2] = {v.h, v.l};
    return X2::from_limbs(l);
}
inline dw::DW dw_of(const X2& x) { return {x.limb[0], x.limb[1]}; }

constexpr double kUp = 1 + 0x1p-50, kDn = 1 - 0x1p-50;

// [lo, hi] containing 1/c for every c in [a, b], 0 < a <= b (doubles), rounding to nearest.
inline void recip_bounds(double a, double b, double& lo, double& hi) {
    lo = (1.0 / b) * kDn;
    hi = (1.0 / a) * kUp;
}

inline I2 point(const X2& e) { return I2::from_bounds(e, e); }

// e / c for one bound (c > 0): the interval q + (e - q c) * R.
inline I2 div_endpoint(const X2& e, const X2& c) {
    const X2 q = x2(dw::div_dw3(dw_of(e), dw_of(c)));
    const I2 Q = point(q);
    const I2 T = point(e) - point(c) * Q;
    double lo, hi;
    // c in [pred c0, succ c0] (a pair normalized to nearest)
    recip_bounds(std::nextafter(c.limb[0], 0.0), std::nextafter(c.limb[0], INFINITY), lo, hi);
    return Q + T * I2::from_bounds(lo, hi);
}

inline I2 div(const I2& X, const I2& Y) {
    if (X.is_empty() || Y.is_empty()) return I2::empty();
    const X2 yl = Y.lower(), yu = Y.upper();
    if (!(yl.limb[0] > 0) && !(yu.limb[0] < 0)) return I2::whole();
    if (yu.limb[0] < 0) return -div(X, -Y);
    const X2 xl = X.lower(), xu = X.upper();
    const I2 U = div_endpoint(xu, xu.limb[0] >= 0 ? yl : yu);
    const I2 L = div_endpoint(xl, xl.limb[0] >= 0 ? yu : yl);
    return I2::from_bounds(L.lower(), U.upper());
}

// sqrt(e) for one bound e > 0.
inline I2 sqrt_endpoint(const X2& e) {
    const X2 s = x2(dw::sqrt_dw(dw_of(e)));
    const I2 S = point(s);
    const I2 T = point(e) - S * S;
    const double den = std::sqrt(e.limb[0]) + s.limb[0];
    double lo, hi;
    recip_bounds(den * kDn, den * kUp, lo, hi);
    return S + T * I2::from_bounds(lo, hi);
}

inline I2 sqrt(const I2& X) {
    if (X.is_empty()) return I2::empty();
    const X2 xl = X.lower(), xu = X.upper();
    if (xu.limb[0] < 0) return I2::empty();
    const X2 hi = xu.limb[0] == 0 ? X2(0.0) : sqrt_endpoint(xu).upper();
    const X2 lo = xl.limb[0] <= 0 ? X2(0.0) : sqrt_endpoint(xl).lower();
    return I2::from_bounds(lo, hi);
}

// Balls: Z = q + (X - q Y) * R, R containing 1/y for every y of Y.
inline B2 div(const B2& X, const B2& Y) {
    const X2 yc = Y.center();
    const double ry = Y.radius();
    // y in [ylo, yhi] (doubles): |y - yc0| <= |yc1| + ry
    const double d = (std::fabs(yc.limb[1]) + ry) * kUp;
    const double ylo = (std::fabs(yc.limb[0]) - d) * kDn, yhi = (std::fabs(yc.limb[0]) + d) * kUp;
    if (!(ylo > 0)) return B2::whole();
    const X2 q = x2(dw::div_dw3(dw_of(X.center()), dw_of(yc)));
    double lo, hi;
    recip_bounds(ylo, yhi, lo, hi);
    if (yc.limb[0] < 0) {
        const double t = lo;
        lo = -hi;
        hi = -t;
    }
    const B2 T = X - Y * q;
    return q + T * B2::from_bounds(lo, hi);
}

inline B2 sqrt(const B2& X) {
    const X2 xc = X.center();
    const double rx = X.radius();
    if (!(xc.limb[0] > 0)) return B2::whole();   // not handled by the probe
    const X2 s = x2(dw::sqrt_dw(dw_of(xc)));
    const double d = (std::fabs(xc.limb[1]) + rx) * kUp;
    const double xlo = (xc.limb[0] - d) * kDn, xhi = (xc.limb[0] + d) * kUp;
    if (!(xlo > 0)) return B2::whole();   // not handled by the probe
    const double den_lo = (std::sqrt(xlo) + s.limb[0]) * kDn, den_hi = (std::sqrt(xhi) + s.limb[0]) * kUp;
    double lo, hi;
    recip_bounds(den_lo, den_hi, lo, hi);
    const B2 T = X - B2(s) * s;
    return s + T * B2::from_bounds(lo, hi);
}

}  // namespace t1s0::nr

// ---- The default interval through the ball, bound by bound (probe of a design option) ----
// Each bound of the result is a bound of the ball computed on points (exact balls of radius 0), so
// the result is as tight as the ball's on points, and the containment follows from the ball's and
// from the conversions (Ball(Expansion) exact, Ball::lower()/upper() outward).
namespace t1s0::nr {

inline I2 div_via_ball(const I2& X, const I2& Y) {
    if (X.is_empty() || Y.is_empty()) return I2::empty();
    const X2 yl = Y.lower(), yu = Y.upper();
    if (!(yl.limb[0] > 0) && !(yu.limb[0] < 0)) return I2::whole();
    if (yu.limb[0] < 0) return -div_via_ball(X, -Y);
    const X2 xl = X.lower(), xu = X.upper();
    const B2 U = div(B2(xu), B2(xu.limb[0] >= 0 ? yl : yu));
    const B2 L = div(B2(xl), B2(xl.limb[0] >= 0 ? yu : yl));
    return I2::from_bounds(L.lower(), U.upper());
}

inline I2 sqrt_via_ball(const I2& X) {
    if (X.is_empty()) return I2::empty();
    const X2 xl = X.lower(), xu = X.upper();
    if (xu.limb[0] < 0) return I2::empty();
    const X2 hi = xu.limb[0] == 0 ? X2(0.0) : sqrt(B2(xu)).upper();
    const X2 lo = xl.limb[0] <= 0 ? X2(0.0) : sqrt(B2(xl)).lower();
    return I2::from_bounds(lo, hi);
}

}  // namespace t1s0::nr
