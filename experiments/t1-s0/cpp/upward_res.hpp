// Probe S0 (experiments only, not part of the library, not verified): division and square root of
// the round-up interval kairn::upward::Interval<double, K> (K = 2, 4) by the residual method, built
// ONLY from operations of the type whose kernels are proved (sum, difference, product, product and sum
// with a double, negation, the constructors from doubles, from_limbs/to_limbs, lower()/upper()), plus
// one-limb divisions and square roots of doubles computed under the rounding mode upward. Containment
// therefore follows by composition (see experiments/t1-s0/rocq/DivResidual.v for the statement and
// outline); how close the bounds are is only measured.
//
// The identity (exact for every q and every y != 0):   x / y = q + (x - q y) / y.
//   For the upper bound of X / Y (Y > 0, after a sign change), xu / c with c = yl when xu >= 0 and
//   c = yu otherwise: T_0 = X, T_{i+1} = T_i - C q_i (C a near-point interval around c, q_i a double
//   chosen from the head of sup T_i), K steps; then
//          xu / c  in  q_0 + ... + q_{K-1} + T_K * R_c,   R_c = [RD(1/c), RU(1/c)] (one limb),
//   because xu - (q_0 + ... + q_{K-1}) c is in T_K (each step's kernel contains every value). The upper
//   bound of that interval is the result's upper bound; the lower bound is computed the same way from
//   the lower bound of X with its own q's; the two are joined lane by lane (an exact move).
//   Plan reference: T1 plan, 5.1 point 3. Rump, "Verification methods", Acta Numerica 19 (2010), for
//   the residual (defect) technique in general.
//
// Square root (monotone): sqrt(a) = s + (a - s^2) / (sqrt(a) + s) for every s >= 0 with a + s > 0;
//   s = s_0 + ... + s_{K-1} digit by digit, T_{i+1} = T_i - (2 S_i + s_i) s_i with S_i the near-point
//   interval of s_0 + ... + s_{i-1}, then sqrt(a) in S_K + T_K * D, D = [RD(1/(sqrt(a) + s)),
//   RU(...)] from one-limb bounds.
//
// Special values handled only as far as the probe needs (finite operands; 0 in Y gives the whole
// line or the empty set for [0, 0]; a negative argument of sqrt is clipped at 0, an interval below 0
// is empty). Everything runs inside a kairn::upward::Scope.
#pragma once

#include <kairn/upward4.hpp>

#include <cmath>
#include <cstdio>
#include <limits>

namespace t1s0::up {

template <int K>
using I = kairn::upward::Interval<double, K>;

// A value barrier, so that a one-limb operation written here is computed where it is written, under
// the mode of the scope, and not folded at compile time (rounding to nearest).
inline double bar(double v) {
#if defined(__aarch64__)
    asm volatile("" : "+w"(v));
#else
    asm volatile("" : "+x"(v));
#endif
    return v;
}
// Under the mode upward: RU(a / b), RD(a / b) = -RU(-a / b), RU(sqrt a); RD(sqrt a) by the predecessor.
inline double div_ru(double a, double b) { return bar(bar(a) / bar(b)); }
inline double div_rd(double a, double b) { return -bar(bar(-a) / bar(b)); }
inline double sqrt_ru(double a) { return bar(std::sqrt(bar(a))); }
inline double sqrt_rd(double a) {
    const double s = sqrt_ru(a);
    return s * s == a ? s : std::nextafter(s, 0.0);
}
inline double add_rd(double a, double b) { return -bar(bar(-a) - bar(b)); }

// The near-point interval around the upper bound of x (from its upper expansion), and around its
// lower bound: I(u0) + u1 + ... (each sum of the type), and -(I(n0) + n1 + ...).
template <int K>
inline I<K> point_upper(const I<K>& x) {
    double p[2 * K];
    x.to_limbs(p);
    I<K> r(p[0]);
    for (int i = 1; i < K; ++i)
        if (p[2 * i] != 0) r = r + p[2 * i];
    return r;
}
template <int K>
inline I<K> point_lower(const I<K>& x) {
    double p[2 * K];
    x.to_limbs(p);
    I<K> r(p[1]);
    for (int i = 1; i < K; ++i)
        if (p[2 * i + 1] != 0) r = r + p[2 * i + 1];
    return -r;
}

// The interval whose upper expansion is a's and whose negated lower expansion is b's (exact moves).
template <int K>
inline I<K> join(const I<K>& a, const I<K>& b) {
    double pa[2 * K], pb[2 * K], z[2 * K];
    a.to_limbs(pa);
    b.to_limbs(pb);
    for (int i = 0; i < K; ++i) {
        z[2 * i] = pa[2 * i];
        z[2 * i + 1] = pb[2 * i + 1];
    }
#ifdef T1S0_DEBUG_JOIN
    if ((!(-z[1] <= z[0]) && !(z[0] != z[0])) || (-z[1] == z[0] && -z[3] > z[2])) {
        std::fprintf(stderr, "join: lower head %a > upper head %a\n", -z[1], z[0]);
        for (int i = 0; i < 2 * K; ++i) std::fprintf(stderr, " %a", z[i]);
        std::fprintf(stderr, "\n");
    }
#endif
    return I<K>::from_limbs(z);
}

// One chain of the division: an interval whose upper bound (Upper) or lower bound (!Upper) bounds
// e / c from above (below), e the matching bound of X, c the value C encloses (c > 0), ch ~ c.
template <int K, bool Upper>
inline I<K> div_chain(const I<K>& X, const I<K>& C, double ch, const I<K>& Rc) {
    I<K> T = X;
    double q[K];
    for (int i = 0; i < K; ++i) {
        const double s = Upper ? T.upper() : T.lower();
        q[i] = s / ch;   // any rounding: only the width depends on it
        T = T - C * q[i];
    }
    I<K> Z = T * Rc;
    for (int i = K - 1; i >= 0; --i) Z = Z + q[i];
    return Z;
}

// X / Y, Y > 0 bounded, X bounded.
template <int K>
inline I<K> div_pos(const I<K>& X, const I<K>& Y) {
    const I<K> CL = point_lower(Y), CU = point_upper(Y);
    const double yl = Y.lower(), yu = Y.upper();   // RD(yl), RU(yu)
    // One-limb enclosures of 1/yl and 1/yu from the near points' heads.
    const I<K> RL(div_rd(1.0, CL.upper()), div_ru(1.0, CL.lower()));
    const I<K> RU(div_rd(1.0, CU.upper()), div_ru(1.0, CU.lower()));
    const bool up_lo = X.upper() >= 0;   // xu >= 0: xu / yl, otherwise xu / yu
    const bool lo_hi = X.lower() >= 0;   // xl >= 0: xl / yu, otherwise xl / yl
    const I<K> Zu = up_lo ? div_chain<K, true>(X, CL, yl, RL) : div_chain<K, true>(X, CU, yu, RU);
    const I<K> Zl = lo_hi ? div_chain<K, false>(X, CU, yu, RU) : div_chain<K, false>(X, CL, yl, RL);
    return join(Zu, Zl);
}

// Near points (both operands of width at most 2^-(53K - 24) of their magnitude): ONE chain on the
// whole operands, T_{i+1} = T_i - Y q_i, and R containing 1/y for every y of Y (from Y's heads):
// x / y = Q + (x - Q y) / y lies in Q + T_K R for every x of X and y of Y; its two bounds are both
// close to the exact ones because the operands are narrow (the dependency on Y is of second order).
template <int K>
inline I<K> div_narrow(const I<K>& X, const I<K>& Y) {
    const double yl = Y.lower(), yu = Y.upper();   // Y > 0
    const I<K> R(div_rd(1.0, yu), div_ru(1.0, yl));
    I<K> T = X;
    double q[K];
    for (int i = 0; i < K; ++i) {
        q[i] = T.upper() / yl;
        T = T - Y * q[i];
    }
    I<K> Z = T * R;
    for (int i = K - 1; i >= 0; --i) Z = Z + q[i];
    return Z;
}

template <int K>
inline bool narrow(const I<K>& X) {
    const double m = std::fmax(std::fabs(X.lower()), std::fabs(X.upper()));
    return kairn::upward::width(X) <= std::ldexp(m, -(53 * K - 24));
}

template <int K>
inline I<K> div(const I<K>& X, const I<K>& Y) {
    if (X.is_empty() || Y.is_empty()) return I<K>::empty();
    const double yl = Y.lower(), yu = Y.upper();
    if (yl <= 0 && yu >= 0) {   // 0 in Y (the probe: [0, 0] empty, otherwise the whole line)
        if (yl == 0 && yu == 0) return I<K>::empty();
        return I<K>::whole();
    }
    if (!X.is_finite() || !Y.is_finite()) return I<K>::whole();   // not handled by the probe
    // Overflow of the quotient (|X|/|Y| possibly at least 2^1020): not handled by the probe, which
    // returns the whole line there (a library version returns the half-line or the one-limb bound).
    const double xm = std::fmax(std::fabs(X.upper()), std::fabs(X.lower()));
    const double ym = yl > 0 ? yl : -yu;
    if (div_ru(xm, ym) >= 0x1p1020) return I<K>::whole();
    const bool nar = narrow(X) && narrow(Y);
    if (yl > 0) return nar ? div_narrow(X, Y) : div_pos(X, Y);
    return nar ? -div_narrow(X, -Y) : -div_pos(X, -Y);
}

// One chain of the square root of the bound e of X (e >= 0 not checked here; eh = the head of e).
template <int K, bool Upper>
inline I<K> sqrt_chain(const I<K>& X, double e_lo, double e_hi) {
    // s_0 from the head, then digit by digit.
    double s[K];
    s[0] = std::sqrt(Upper ? e_hi : e_lo);
    I<K> S(s[0]);
    I<K> T = X - S * s[0];
    for (int i = 1; i < K; ++i) {
        const double r = Upper ? T.upper() : T.lower();
        s[i] = r / (2 * s[0]);
        T = T - (S * 2.0 + s[i]) * s[i];
        S = S + s[i];
    }
    // D contains 1 / (sqrt(e) + s), s in S: from e in [e_lo, e_hi] and S's heads.
    const double den_lo = add_rd(sqrt_rd(e_lo), S.lower());
    const double den_hi = bar(sqrt_ru(e_hi) + S.upper());
    const I<K> D(div_rd(1.0, den_hi), div_ru(1.0, den_lo));
    return S + T * D;
}

// Near point X > 0: one chain on X, D containing 1/(sqrt(x) + s) for every x of X (from X's heads).
template <int K>
inline I<K> sqrt_narrow(const I<K>& X) {
    const double xl = X.lower(), xu = X.upper();
    double s[K];
    s[0] = std::sqrt(xu);
    I<K> S(s[0]);
    I<K> T = X - S * s[0];
    for (int i = 1; i < K; ++i) {
        s[i] = T.upper() / (2 * s[0]);
        T = T - (S * 2.0 + s[i]) * s[i];
        S = S + s[i];
    }
    const double den_lo = add_rd(sqrt_rd(xl), S.lower());
    const double den_hi = bar(sqrt_ru(xu) + S.upper());
    return S + T * I<K>(div_rd(1.0, den_hi), div_ru(1.0, den_lo));
}

template <int K>
inline I<K> sqrt(const I<K>& X) {
    if (X.is_empty()) return I<K>::empty();
    const double xu = X.upper(), xl = X.lower();
    if (xu < 0) return I<K>::empty();
    if (!X.is_finite()) return I<K>::whole();   // not handled by the probe
    if (xl > 0 && narrow(X)) return sqrt_narrow(X);
    double p[2 * K];
    X.to_limbs(p);
    // xu in [pred(u0), u0] (u0 = RU(xu) > 0); xl in [-n0, -pred(n0)] (n0 = RU(-xl) < 0).
    I<K> Zu, Zl;
    if (xu == 0) Zu = I<K>(0.0);
    else Zu = sqrt_chain<K, true>(X, std::nextafter(p[0], 0.0), p[0]);
    if (xl <= 0) Zl = I<K>(0.0);
    else Zl = sqrt_chain<K, false>(X, -p[1], -std::nextafter(p[1], -std::numeric_limits<double>::infinity()));
    return join(Zu, Zl);
}

}  // namespace t1s0::up
