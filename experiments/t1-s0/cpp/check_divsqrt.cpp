// Probe S0: exact checks of the division and square root prototypes (experiments only).
//
// - Expansion<double, 2> by JMP17 (DWDivFP3, DWDivDW2, DWDivDW3) and LLMPR23 (SQRTDWtoDW): the
//   relative error of each result, exactly (|z y - x| / |x|, |z^2 - x| / 2x), in units of u^2.
// - kairn::upward::Interval<double, K> (K = 2, 4) by the residual method: containment of every corner
//   quotient x_c / y_c (resp. the square roots of the bounds), decided exactly, and how far each bound
//   lies outside the exact one, relative to it, in units of u^K.
// Exact arithmetic: tests/api/upward2/exact.hpp (exact integer arithmetic of 4480 bits).
//
// Usage: check_divsqrt N SEED   (N cases per class)
#include "dw_divsqrt.hpp"
#include "upward_res.hpp"
#include "nearest_res.hpp"

#include "exact.hpp"   // tests/api/upward2

#include <kairn/kairn.hpp>

#include <cinttypes>
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <vector>
#include <initializer_list>
#include <type_traits>

using x2test::Exact;

namespace {

std::mt19937_64 rng;
double uni() { return std::uniform_real_distribution<double>(0.0, 1.0)(rng); }
int irand(int a, int b) { return std::uniform_int_distribution<int>(a, b)(rng); }

// A random double with leading exponent e: m in [1, 2), random sign if sgn.
double rd(int e, bool sgn = true) {
    double m = 1.0 + uni();
    if (m >= 2.0) m = 1.0;
    double v = std::ldexp(m, e);
    return (sgn && (rng() & 1)) ? -v : v;
}

// Classes of operands: a list of limbs (a K-limb sum, each limb below half an ulp of the previous).
struct Gen {
    int K;
    int cls;   // 0 random, 1 tails at the edges, 2 near powers of two, 3 exponents far apart (gaps), 4 extreme range
    std::vector<double> num(int e0) {
        std::vector<double> l(K);
        int e = e0;
        l[0] = rd(e, false);
        if (cls == 2) l[0] = std::ldexp(1.0, e) * (irand(0, 1) ? 1.0 : (1.0 - std::ldexp(1.0, -53)));
        for (int i = 1; i < K; ++i) {
            int gap = 53 + (cls == 3 ? irand(0, 40) : irand(0, 2));
            e -= gap;
            if (e < -1000) { l[i] = 0; continue; }
            double t = rd(e);
            if (cls == 1) t = std::ldexp(irand(0, 1) ? 1.0 : 1.9999999999999998, e + 1) * (rng() & 1 ? 1 : -1);
            if (cls == 2 && (rng() & 1)) t = std::ldexp(rng() & 1 ? 1.0 : -1.0, e);
            l[i] = t;
        }
        return l;
    }
};

double u_k(int K) { return std::ldexp(1.0, -53 * K); }

// ---------------------------------------------------------------- numbers (Expansion<double, 2>)
struct Stat {
    double worst = 0;
    long n = 0, bad = 0;
    void add(double v) {
        ++n;
        if (v > worst) worst = v;
    }
};

// A nearest-normalized pair: (h, l) = fast_two_sum of a random two-term sum.
t1s0::dw::DW dwnum(Gen& g, int e) {
    auto l = g.num(e);
    return t1s0::dw::two_sum(l[0], l[1]);
}

void check_numbers(long N) {
    Gen g{2, 0};
    Stat sdiv2, sdiv3, sdivfp, ssqrt;
    for (int cls = 0; cls < 4; ++cls) {
        g.cls = cls;
        for (long n = 0; n < N; ++n) {
            const int ex = irand(-300, 300), ey = irand(-300, 300);
            const auto x = dwnum(g, ex), y = dwnum(g, ey);
            if (y.h == 0) continue;
            auto relerr_div = [&](t1s0::dw::DW z, double yh, double yl) {
                Exact E;
                E.add_product(z.h, yh);
                E.add_product(z.h, yl);
                E.add_product(z.l, yh);
                E.add_product(z.l, yl);
                E.sub(x.h);
                E.sub(x.l);
                return std::fabs(E.value()) / std::fabs(x.h) / u_k(2);
            };
            sdiv2.add(relerr_div(t1s0::dw::div_dw2(x, y), y.h, y.l));
            sdiv3.add(relerr_div(t1s0::dw::div_dw3(x, y), y.h, y.l));
            sdivfp.add(relerr_div(t1s0::dw::div_fp3(x, y.h), y.h, 0.0));
            // square root of |x|
            const t1s0::dw::DW a = x.h < 0 ? t1s0::dw::DW{-x.h, -x.l} : x;
            const auto z = t1s0::dw::sqrt_dw(a);
            Exact E;
            E.add_product(z.h, z.h);
            E.add_product(z.h, z.l);
            E.add_product(z.h, z.l);
            E.add_product(z.l, z.l);
            E.sub(a.h);
            E.sub(a.l);
            ssqrt.add(std::fabs(E.value()) / (2 * a.h) / u_k(2));
        }
    }
    std::printf("Expansion<double,2> (%ld cases each): max relative error in u^2:\n", sdiv2.n);
    std::printf("  DWDivDW2 (JMP17 Alg.17, bound 15u^2+56u^3): %.4f\n", sdiv2.worst);
    std::printf("  DWDivDW3 (JMP17 Alg.18, bound 9.8u^2):      %.4f\n", sdiv3.worst);
    std::printf("  DWDivFP3 (JMP17 Alg.15, bound 3u^2):        %.4f\n", sdivfp.worst);
    std::printf("  SQRTDWtoDW (LLMPR23 Alg.8, bound 3.125u^2): %.4f\n", ssqrt.worst);
}

// ---------------------------------------------------------------- round-up intervals
template <int K>
using I = kairn::upward::Interval<double, K>;

// The upper expansion and the negated lower expansion of x, outside any scope (exact moves).
template <int K>
void lanes(const I<K>& x, double* u, double* n) {
    double p[2 * K];
    x.to_limbs(p);
    for (int i = 0; i < K; ++i) {
        u[i] = p[2 * i];
        n[i] = p[2 * i + 1];
    }
}

// An interval from limbs lists lo (value a) and hi (value b): I(lo...) as point sums, hulled by
// joining lanes; inside the scope.
template <int K>
I<K> make(const std::vector<double>& lo, const std::vector<double>& hi) {
    I<K> a(lo[0]), b(hi[0]);
    for (int i = 1; i < K; ++i) {
        if (lo[i] != 0) a = a + lo[i];
        if (hi[i] != 0) b = b + hi[i];
    }
    return t1s0::up::join(b, a);
}

struct UStat {
    long n = 0, fail = 0;
    double worst_up = 0, worst_lo = 0;   // excess in u^K, relative to the exact bound
    double sum_up = 0;
};

// Adds sign * prod of the limbs of a (K limbs) and b (K limbs, or a scalar with K = 1).
void addprod(Exact& E, const double* a, int ka, const double* b, int kb, bool neg) {
    for (int i = 0; i < ka; ++i)
        for (int j = 0; j < kb; ++j) E.add_product(a[i], b[j], neg);
}

template <int K>
void check_upward(long N) {
    UStat sd[4], ss[4];   // per width class: 0 points, 1 narrow, 2 wide, 3 very wide
    UStat sdlow, sslow;   // operands or results within 2^(53K+64) of the subnormal range: containment only
    long nwhole = 0;
    const char* wname[4] = {"near-point", "relative width 2^-40..2^-10", "wide (relative width 2^-8..4, signs mixed)",
                            "very wide (bounds 2^1..2^40 apart)"};
    for (int cls = 0; cls < 5; ++cls) {
        Gen g{K, cls};
        for (long n = 0; n < N; ++n) {
            const int wc = n % 4;
            const int range = cls == 4 ? 900 : 200;
            const int ex = irand(-range, range), ey = irand(-range, range);
            auto x0 = g.num(ex), y0 = g.num(ey);
            std::vector<double> x1 = x0, y1 = y0;
            if (wc == 1) {
                x1[0] += std::ldexp(std::fabs(x0[0]), -irand(10, 40));
                y1[0] += std::ldexp(std::fabs(y0[0]), -irand(10, 40));
            } else if (wc == 2) {
                x1 = g.num(ex - irand(-2, 8));
                if (x1[0] < x0[0]) std::swap(x0, x1);
                y1[0] += std::ldexp(std::fabs(y0[0]), -irand(1, 8));
                if (y1[0] < y0[0]) std::swap(y0, y1);
            } else if (wc == 3) {   // very wide: bounds 2^1 to 2^40 apart, Y of one sign
                x1 = g.num(ex + irand(1, 40));
                y1 = g.num(ey + irand(1, 40));
                if ((y0[0] > 0) != (y1[0] > 0))
                    for (auto& v : y1) v = -v;
            }
            // order the bounds by their exact values
            auto less = [](const std::vector<double>& a, const std::vector<double>& b) {
                Exact E;
                for (double v : a) E.add(v);
                for (double v : b) E.sub(v);
                return E.sign() < 0;
            };
            if (less(x1, x0)) std::swap(x0, x1);
            if (less(y1, y0)) std::swap(y0, y1);
            I<K> X, Y, Q, S;
            {
                kairn::upward::Scope sc;
                X = make<K>(x0, x1);
                Y = make<K>(y0, y1);
                Q = t1s0::up::div(X, Y);
                S = t1s0::up::sqrt(X);
            }
            double xu[K], xn[K], yu[K], yn[K], qu[K], qn[K], su[K], sn[K];
            lanes(X, xu, xn);
            lanes(Y, yu, yn);
            lanes(Q, qu, qn);
            lanes(S, su, sn);
            // Division: 0 not in Y (lower > 0 or upper < 0)
            if (!(Y.lower() > 0 || Y.upper() < 0) || !Q.is_finite()) {
                ++nwhole;
            } else {
                const double thr = std::ldexp(1.0, -1074 + 53 * K + 64);
                const bool low = std::fmin(std::fabs(xu[0]), std::fabs(xn[0])) < thr ||
                                 std::fmin(std::fabs(qu[0]), std::fabs(qn[0])) < thr;
                auto& st = low ? sdlow : sd[wc];
                ++st.n;
                double best_up = 1e300, best_lo = 1e300;
                bool ok = true;
                // corners: x_c in {xu, -xn}, y_c in {yu, -yn}; sup Q >= x_c / y_c and inf Q <= x_c / y_c.
                for (int a = 0; a < 2; ++a)
                    for (int b = 0; b < 2; ++b) {
                        const double* xc = a ? xu : xn;   // value xu or -(sum xn)
                        const bool xneg = !a;
                        const double* yc = b ? yu : yn;
                        const bool yneg = !b;
                        const double ysign = (yc[0] > 0) != yneg ? 1.0 : -1.0;   // sign of y_c
                        // upper: qU - x/y >= 0  <=>  (qU y - x) * sign(y) >= 0
                        Exact E;
                        addprod(E, qu, K, yc, K, yneg);
                        for (int i = 0; i < K; ++i) xneg ? E.add(xc[i]) : E.sub(xc[i]);   // - x_c
                        // E = qU*y - x ; careful with signs of the stored lanes
                        int s = E.sign() * (ysign > 0 ? 1 : -1);
                        if (s < 0) ok = false;
                        double xv = 0;
                        for (int i = 0; i < K; ++i) xv += xneg ? -xc[i] : xc[i];
                        const double rel = E.value() * ysign / std::fabs(xv == 0 ? 1e-300 : xv);
                        if (xv != 0 && rel < best_up) best_up = rel;
                        // lower: x/y - qL >= 0 with qL = -(sum qn): (x + qn*y) * sign(y) >= 0
                        Exact F;
                        addprod(F, qn, K, yc, K, yneg);
                        for (int i = 0; i < K; ++i) xneg ? F.sub(xc[i]) : F.add(xc[i]);   // + x_c
                        const int s2 = F.sign() * (ysign > 0 ? 1 : -1);
                        if (s2 < 0) ok = false;
                        const double rel2 = F.value() * ysign / std::fabs(xv == 0 ? 1e-300 : xv);
                        if (xv != 0 && rel2 < best_lo) best_lo = rel2;
                    }
                if (!ok) {
                    ++st.fail;
                    if (st.fail <= 5) {
                        std::printf("DIV FAIL K=%d cls=%d: x=[", K, cls);
                        for (int i = 0; i < K; ++i) std::printf("%a ", -xn[i]);
                        std::printf(", ");
                        for (int i = 0; i < K; ++i) std::printf("%a ", xu[i]);
                        std::printf("] y=[");
                        for (int i = 0; i < K; ++i) std::printf("%a ", -yn[i]);
                        std::printf(", ");
                        for (int i = 0; i < K; ++i) std::printf("%a ", yu[i]);
                        std::printf("]\n");
                    }
                }
                static int shown = 0;
                if (!low && best_up < 1e300 && best_up / u_k(K) > 1e3 && shown < 4) {
                    ++shown;
                    std::printf("WIDE K=%d cls=%d wc=%d excess %.3g: x=[", K, cls, wc, best_up / u_k(K));
                    for (int i = 0; i < K; ++i) std::printf("%a ", -xn[i]);
                    std::printf(", ");
                    for (int i = 0; i < K; ++i) std::printf("%a ", xu[i]);
                    std::printf("] y=[");
                    for (int i = 0; i < K; ++i) std::printf("%a ", -yn[i]);
                    std::printf(", ");
                    for (int i = 0; i < K; ++i) std::printf("%a ", yu[i]);
                    std::printf("] q=[");
                    for (int i = 0; i < K; ++i) std::printf("%a ", -qn[i]);
                    std::printf(", ");
                    for (int i = 0; i < K; ++i) std::printf("%a ", qu[i]);
                    std::printf("]\n");
                }
                if (best_up < 1e300) {
                    best_up /= u_k(K);
                    st.sum_up += best_up;
                    if (best_up > st.worst_up) st.worst_up = best_up;
                }
                if (best_lo < 1e300) {
                    best_lo /= u_k(K);
                    if (best_lo > st.worst_lo) st.worst_lo = best_lo;
                }
            }
            // Square root: upper bound vs sqrt(xu) when xu > 0; lower vs sqrt(xl) when xl > 0.
            if (X.upper() > 0) {
                const double thr = std::ldexp(1.0, -1074 + 53 * K + 64);
                const bool low = std::fabs(xu[0]) < thr || (X.lower() > 0 && std::fabs(xn[0]) < thr);
                auto& st = low ? sslow : ss[wc];
                ++st.n;
                bool ok = true;
                Exact E;   // su^2 - xu >= 0
                addprod(E, su, K, su, K, false);
                for (int i = 0; i < K; ++i) E.sub(xu[i]);
                if (E.sign() < 0 || su[0] < 0) ok = false;
                double rel = E.value() / (2 * xu[0]) / u_k(K);
                if (rel > st.worst_up) st.worst_up = rel;
                st.sum_up += rel;
                if (X.lower() > 0) {
                    Exact F;   // xl - sl^2 >= 0, xl = -(sum xn), sl = -(sum sn)
                    for (int i = 0; i < K; ++i) F.sub(xn[i]);
                    addprod(F, sn, K, sn, K, true);
                    if (F.sign() < 0) ok = false;
                    double rel2 = F.value() / (-2 * xn[0]) / u_k(K);
                    if (rel2 > st.worst_lo) st.worst_lo = rel2;
                }
                if (!ok) {
                    ++st.fail;
                    if (st.fail <= 5) std::printf("SQRT FAIL K=%d cls=%d xu0=%a\n", K, cls, xu[0]);
                }
            }
        }
    }
    std::printf("upward::Interval<double,%d>, residual method (%d classes of operands):\n", K, 5);
    for (int w = 0; w < 4; ++w)
        std::printf("  div  %-45s n=%7ld fail=%ld  excess of the upper bound max %.3g mean %.3g u^%d, lower bound max %.3g u^%d\n",
                    wname[w], sd[w].n, sd[w].fail, sd[w].worst_up, sd[w].n ? sd[w].sum_up / sd[w].n : 0.0, K,
                    sd[w].worst_lo, K);
    for (int w = 0; w < 4; ++w)
        std::printf("  sqrt %-45s n=%7ld fail=%ld  excess of the upper bound max %.3g mean %.3g u^%d, lower bound max %.3g u^%d\n",
                    wname[w], ss[w].n, ss[w].fail, ss[w].worst_up, ss[w].n ? ss[w].sum_up / ss[w].n : 0.0, K,
                    ss[w].worst_lo, K);
    std::printf("  low range (an operand or the result below 2^(-1074+53K+64)): div n=%ld fail=%ld, sqrt n=%ld fail=%ld (containment only: relative excess meaningless there)\n",
                sdlow.n, sdlow.fail, sslow.n, sslow.fail);
    std::printf("  (divisor containing 0, or quotient possibly beyond 2^1020: whole line, not checked: %ld)\n", nwhole);
}

// ---------------------------------------------------------------- default Interval<double, 2>, Ball<double, 2>
using V = std::vector<double>;   // a value as a sum of doubles

double vsum_approx(const V& a) {
    double s = 0;
    for (double v : a) s += v;
    return s;
}
// sign of (sum a) * (sum b) - (sum c), exactly; and its value
int sgn_prod_minus(const V& a, const V& b, const V& c, double* val) {
    Exact E;
    for (double x : a)
        for (double y : b) E.add_product(x, y);
    for (double z : c) E.sub(z);
    const int s = E.sign();
    if (val) *val = E.value();
    return s;
}

// Division check from exact bounds: every corner x_c / y_c inside [ql, qu].
void judge_div(const V& xl, const V& xu, const V& yl, const V& yu, const V& ql, const V& qu, UStat& st, double uk) {
    ++st.n;
    bool ok = true;
    double best_up = 1e300, best_lo = 1e300;
    for (const V* xc : {&xl, &xu})
        for (const V* yc : {&yl, &yu}) {
            const double ys = vsum_approx(*yc) > 0 ? 1.0 : -1.0, xv = vsum_approx(*xc);
            double v;
            // qu * y - x, times sign(y), >= 0
            if (sgn_prod_minus(qu, *yc, *xc, &v) * ys < 0) ok = false;
            if (xv != 0) best_up = std::fmin(best_up, v * ys / std::fabs(xv));
            // x - ql * y, times sign(y), >= 0  <=>  -(ql*y - x) * sign(y) >= 0
            if (sgn_prod_minus(ql, *yc, *xc, &v) * ys > 0) ok = false;
            if (xv != 0) best_lo = std::fmin(best_lo, -v * ys / std::fabs(xv));
        }
    if (!ok) {
        ++st.fail;
        if (st.fail <= 3) std::printf("DIV FAIL (default type) x=[%a, %a] y=[%a, %a]\n", xl[0], xu[0], yl[0], yu[0]);
        return;
    }
    if (best_up < 1e300) {
        st.worst_up = std::fmax(st.worst_up, best_up / uk);
        st.sum_up += best_up / uk;
    }
    if (best_lo < 1e300) st.worst_lo = std::fmax(st.worst_lo, best_lo / uk);
}

void judge_sqrt(const V& xl, const V& xu, const V& sl, const V& su, UStat& st, double uk) {
    ++st.n;
    double v;
    bool ok = sgn_prod_minus(su, su, xu, &v) >= 0 && vsum_approx(su) >= 0;
    const double up = v / (2 * vsum_approx(xu)) / uk;
    double lo = 0;
    if (vsum_approx(xl) > 0) {
        double w;
        if (sgn_prod_minus(sl, sl, xl, &w) > 0) ok = false;
        lo = -w / (2 * vsum_approx(xl)) / uk;
    }
    if (!ok) {
        ++st.fail;
        if (st.fail <= 3) std::printf("SQRT FAIL (default type) x=[%a, %a]\n", xl[0], xu[0]);
        return;
    }
    st.worst_up = std::fmax(st.worst_up, up);
    st.sum_up += up;
    st.worst_lo = std::fmax(st.worst_lo, lo);
}

template <class E>
void bounds_of(const E& z, V& lo, V& hi) {
    if constexpr (std::is_same_v<E, t1s0::nr::I2>) {
        lo = {z.lower().limb[0], z.lower().limb[1]};
        hi = {z.upper().limb[0], z.upper().limb[1]};
    } else {
        lo = {z.center().limb[0], z.center().limb[1], -z.radius()};
        hi = {z.center().limb[0], z.center().limb[1], z.radius()};
    }
}

template <class E, bool ViaBall = false>
void check_default(long N, const char* name) {
    UStat sd[3], ss[3];
    double ratio_div[3] = {0, 0, 0}, ratio_sqrt[3] = {0, 0, 0};
    long nwhole = 0;
    const double uk = u_k(2);
    const char* wname[3] = {"point", "relative width 2^-40..2^-10", "wide (relative width 2^-8..2^-1, signs mixed)"};
    for (int cls = 0; cls < 4; ++cls) {
        Gen g{2, cls};
        for (long n = 0; n < N; ++n) {
            const int wc = n % 3;
            const int ex = irand(-200, 200), ey = irand(-200, 200);
            auto a = g.num(ex), b = g.num(ey);
            auto na = t1s0::dw::two_sum(a[0], a[1]), nb = t1s0::dw::two_sum(b[0], b[1]);
            double xw = 0, yw = 0;
            if (wc == 1) {
                xw = std::ldexp(std::fabs(na.h), -irand(10, 40));
                yw = std::ldexp(std::fabs(nb.h), -irand(10, 40));
            } else if (wc == 2) {
                xw = std::ldexp(std::fabs(na.h), irand(-8, 1));
                yw = std::ldexp(std::fabs(nb.h), -irand(1, 8));
            }
            using X2 = t1s0::nr::X2;
            const X2 xl = t1s0::nr::x2(na), xu = t1s0::nr::x2(t1s0::dw::plus_fp(na, xw));
            const X2 yl = t1s0::nr::x2(nb), yu = t1s0::nr::x2(t1s0::dw::plus_fp(nb, yw));
            const auto IX = t1s0::nr::I2::from_bounds(xl, xu), IY = t1s0::nr::I2::from_bounds(yl, yu);
            E X, Y;
            if constexpr (std::is_same_v<E, t1s0::nr::I2>) {
                X = IX;
                Y = IY;
            } else {
                X = E(IX);
                Y = E(IY);
            }
            E Q, S;
            if constexpr (ViaBall) {
                Q = t1s0::nr::div_via_ball(X, Y);
                S = t1s0::nr::sqrt_via_ball(X);
            } else {
                Q = t1s0::nr::div(X, Y);
                S = t1s0::nr::sqrt(X);
            }
            V xlo, xhi, ylo, yhi, qlo, qhi, slo, shi;
            bounds_of(X, xlo, xhi);
            bounds_of(Y, ylo, yhi);
            bounds_of(Q, qlo, qhi);
            bounds_of(S, slo, shi);
            if (!std::isfinite(qhi[0]) || !std::isfinite(qlo[0]) || !std::isfinite(qhi.back()))
                ++nwhole;
            else
                judge_div(xlo, xhi, ylo, yhi, qlo, qhi, sd[wc], uk);
            if (wc > 0) {   // width of the result over the width of the exact range (long double corners)
                auto ld = [](const V& v) { long double t = 0; for (double d : v) t += d; return t; };
                long double c[4] = {ld(xlo) / ld(ylo), ld(xlo) / ld(yhi), ld(xhi) / ld(ylo), ld(xhi) / ld(yhi)};
                long double mn = c[0], mx = c[0];
                for (auto v : c) { mn = std::min(mn, v); mx = std::max(mx, v); }
                const double r = double((ld(qhi) - ld(qlo)) / (mx - mn));
                if (std::isfinite(r)) ratio_div[wc] = std::max(ratio_div[wc], r);
                if (ld(xlo) > 0) {
                    const double rs = double((ld(shi) - ld(slo)) / (std::sqrt(ld(xhi)) - std::sqrt(ld(xlo))));
                    if (std::isfinite(rs)) ratio_sqrt[wc] = std::max(ratio_sqrt[wc], rs);
                }
            }
            if (vsum_approx(xhi) > 0 && std::isfinite(shi[0]) && std::isfinite(shi.back()))
                judge_sqrt(xlo, xhi, slo, shi, ss[wc], uk);
        }
    }
    std::printf("%s, residual method (4 classes of operands):\n", name);
    for (int w = 0; w < 3; ++w)
        std::printf("  div  %-45s n=%7ld fail=%ld  excess of the upper bound max %.3g mean %.3g u^2, lower bound max %.3g u^2\n",
                    wname[w], sd[w].n, sd[w].fail, sd[w].worst_up, sd[w].n ? sd[w].sum_up / sd[w].n : 0.0, sd[w].worst_lo);
    for (int w = 0; w < 3; ++w)
        std::printf("  sqrt %-45s n=%7ld fail=%ld  excess of the upper bound max %.3g mean %.3g u^2, lower bound max %.3g u^2\n",
                    wname[w], ss[w].n, ss[w].fail, ss[w].worst_up, ss[w].n ? ss[w].sum_up / ss[w].n : 0.0, ss[w].worst_lo);
    for (int w = 1; w < 3; ++w)
        std::printf("  %-50s width of the result / width of the exact range: div max %.6f, sqrt max %.6f\n", wname[w],
                    ratio_div[w], ratio_sqrt[w]);
    std::printf("  (whole line, not checked: %ld)\n", nwhole);
}

}  // namespace

int main(int argc, char** argv) {
    const long N = argc > 1 ? std::atol(argv[1]) : 100000;
    rng.seed(argc > 2 ? std::strtoull(argv[2], nullptr, 10) : 1);
    check_numbers(N);
    check_upward<2>(N);
    check_upward<4>(N);
    check_default<t1s0::nr::I2>(N, "Interval<double,2> (default)");
    check_default<t1s0::nr::B2>(N, "Ball<double,2> (default)");
    check_default<t1s0::nr::I2, true>(N, "Interval<double,2> (default) through Ball<double,2>, bound by bound");
    return 0;
}
