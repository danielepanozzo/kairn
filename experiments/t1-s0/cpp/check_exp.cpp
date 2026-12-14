// Probe S0: checks of the exp prototype (experiments only) against MPFR (an independent reference):
// for each enclosure type, the result must contain exp at both bounds of the operand, decided with
// MPFR's exp rounded down and up at 800 bits on the operand's exact bounds (sums of limbs, exact at
// 2400 bits). Reports the excess of each bound over the exact one, relative to it, in units of u^K.
//
// Usage: check_exp N SEED
#include "dw_divsqrt.hpp"
#include "exp_proto.hpp"

#include <gmp.h>
#include <mpfr.h>

#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <string>
#include <vector>

namespace {

std::mt19937_64 rng;
double uni() { return std::uniform_real_distribution<double>(0.0, 1.0)(rng); }

// A random value of K limbs near v (the limbs after the first random below half an ulp).
std::vector<double> limbs_near(double v, int K) {
    std::vector<double> l(K, 0.0);
    l[0] = v;
    int e = std::ilogb(v == 0 ? 1.0 : v) - 54;
    for (int i = 1; i < K; ++i) {
        if (e < -1000) break;
        l[i] = std::ldexp(uni() * 2 - 1, e);
        e -= 53;
    }
    return l;
}

struct Mp {
    mpfr_t v;
    Mp(int prec = 2400) { mpfr_init2(v, prec); mpfr_set_zero(v, 1); }
    ~Mp() { mpfr_clear(v); }
    void sum(const double* a, int n, bool negate = false) {
        mpfr_set_zero(v, 1);
        for (int i = 0; i < n; ++i) mpfr_add_d(v, v, negate ? -a[i] : a[i], MPFR_RNDN);   // exact at 2400 bits
    }
};

struct Stat {
    long n = 0, fail = 0, low = 0;
    double worst_up = 0, worst_lo = 0, sum_up = 0, sum_w = 0, worst_w = 0;
};

// Checks [lo, hi] (exact values in MPFR) against exp(xl), exp(xu); uk = u^K.
void judge(Stat& st, mpfr_t lo, mpfr_t hi, mpfr_t xl, mpfr_t xu, double uk, bool point, int K) {
    ++st.n;
    Mp el(800), eu(800), t(800);
    mpfr_exp(el.v, xl, MPFR_RNDD);   // el <= exp(xl)
    mpfr_exp(eu.v, xu, MPFR_RNDU);   // eu >= exp(xu)
    bool ok = mpfr_cmp(lo, el.v) <= 0 && mpfr_cmp(hi, eu.v) >= 0;
    if (!ok) {
        ++st.fail;
        if (st.fail <= 5) mpfr_printf("FAIL: lo %.40Re exp(xl) %.40Re hi %.40Re exp(xu) %.40Re\n", lo, el.v, hi, eu.v);
        return;
    }
    if (mpfr_cmp_d(el.v, std::ldexp(1.0, -1074 + 53 * K + 64)) < 0) {   // results near the subnormal range: containment only
        ++st.low;
        return;
    }
    mpfr_sub(t.v, hi, eu.v, MPFR_RNDU);
    mpfr_div(t.v, t.v, eu.v, MPFR_RNDU);
    const double up = mpfr_get_d(t.v, MPFR_RNDU) / uk;
    mpfr_sub(t.v, el.v, lo, MPFR_RNDU);
    mpfr_div(t.v, t.v, el.v, MPFR_RNDU);
    double dn = mpfr_get_d(t.v, MPFR_RNDU) / uk;
    if (!point) {   // a wide operand: the excess of each bound relative to the exact width
        Mp wd(800);
        mpfr_sub(wd.v, eu.v, el.v, MPFR_RNDD);
        mpfr_sub(t.v, hi, eu.v, MPFR_RNDU);
        mpfr_div(t.v, t.v, wd.v, MPFR_RNDU);
        const double up2 = mpfr_get_d(t.v, MPFR_RNDU);
        mpfr_sub(t.v, el.v, lo, MPFR_RNDU);
        mpfr_div(t.v, t.v, wd.v, MPFR_RNDU);
        dn = mpfr_get_d(t.v, MPFR_RNDU);
        if (up2 > st.worst_up) st.worst_up = up2;
        if (dn > st.worst_lo) st.worst_lo = dn;
        st.sum_up += up2;
        return;
    }
    if (up > 1e6 && getenv("T1S0_SHOW")) {
        static int shown = 0;
        if (shown++ < 3) mpfr_printf("BIG: xl %.70Rg\n     xu %.70Rg\n     lo %.70Rg\n     hi %.70Rg\n", xl, xu, lo, hi);
    }
    if (up > st.worst_up) st.worst_up = up;
    if (dn > st.worst_lo) st.worst_lo = dn;
    st.sum_up += up;
    if (point) {
        mpfr_sub(t.v, hi, lo, MPFR_RNDU);
        mpfr_div(t.v, t.v, eu.v, MPFR_RNDU);
        const double w = mpfr_get_d(t.v, MPFR_RNDU) / uk;
        st.sum_w += w;
        if (w > st.worst_w) st.worst_w = w;
    }
}

const char* kClass[] = {"|x| < 2^-60", "|x| < 1/256", "|x| < 20", "-708 < x < 709", "x near k ln2/64",
                        "-745 < x < -708 (subnormal results)", "wide: [a, a + w], w in 2^-40..8 (*)"};
constexpr int kClasses = 7;

// The bounds of class c: (lo, hi) as values (hi = lo for the point classes).
void sample(int c, double& lo, double& w) {
    w = 0;
    switch (c) {
    case 0: lo = std::ldexp(uni() * 2 - 1, -60 - int(uni() * 40)); break;
    case 1: lo = (uni() * 2 - 1) / 256; break;
    case 2: lo = (uni() * 2 - 1) * 20; break;
    case 3: lo = -708 + uni() * 1417; break;
    case 4: {
        const double k = std::floor((uni() * 2 - 1) * 60000);
        lo = k * 0.6931471805599453 / 64 + std::ldexp(uni() * 2 - 1, -40 - int(uni() * 12));
        break;
    }
    case 5: lo = -745 + uni() * 37; break;
    default:
        lo = (uni() * 2 - 1) * 300;
        w = std::ldexp(1.0, -40 + int(uni() * 44));
        break;
    }
}

template <int K>
void run_upward(long N, std::vector<Stat>& S) {
    using E = kairn::upward::Interval<double, K>;
    const double uk = std::ldexp(1.0, -53 * K);
    for (int c = 0; c < kClasses; ++c)
        for (long n = 0; n < N; ++n) {
            double a, w;
            sample(c, a, w);
            auto ll = limbs_near(a, K), hl = w > 0 ? limbs_near(a + w, K) : ll;
            E X, Z;
            {
                kairn::upward::Scope sc;
                E A(ll[0]), B(hl[0]);
                for (int i = 1; i < K; ++i) {
                    A = A + ll[i];
                    B = B + hl[i];
                }
                X = t1s0::up::join(B, A);
                Z = t1s0::ex::exp(X);
            }
            if (!Z.is_finite()) {
                ++S[c].n;
                ++S[c].low;
                continue;
            }
            double px[2 * K], pz[2 * K], xu[K], xn[K], zu[K], zn[K];
            X.to_limbs(px);
            Z.to_limbs(pz);
            for (int i = 0; i < K; ++i) {
                xu[i] = px[2 * i];
                xn[i] = px[2 * i + 1];
                zu[i] = pz[2 * i];
                zn[i] = pz[2 * i + 1];
            }
            Mp XL, XU, ZL, ZU;
            XL.sum(xn, K, true);
            XU.sum(xu, K);
            ZL.sum(zn, K, true);
            ZU.sum(zu, K);
            judge(S[c], ZL.v, ZU.v, XL.v, XU.v, uk, w == 0, K);
        }
}

template <class E, bool ViaBall = false>
void run_nearest(long N, std::vector<Stat>& S) {
    using X2 = kairn::Expansion<double, 2>;
    const double uk = std::ldexp(1.0, -106);
    for (int c = 0; c < kClasses; ++c)
        for (long n = 0; n < N; ++n) {
            double a, w;
            sample(c, a, w);
            auto ll = limbs_near(a, 2), hl = w > 0 ? limbs_near(a + w, 2) : ll;
            const auto lo2 = t1s0::dw::two_sum(ll[0], ll[1]);
            const auto hi2 = t1s0::dw::two_sum(hl[0], hl[1]);
            const double lo_l[2] = {lo2.h, lo2.l}, hi_l[2] = {hi2.h, hi2.l};
            const auto I = kairn::Interval<double, 2>::from_bounds(X2::from_limbs(lo_l), X2::from_limbs(hi_l));
            E X;
            if constexpr (std::is_same_v<E, kairn::Interval<double, 2>>) X = I;
            else X = E(I);
            E Z;
            if constexpr (ViaBall) Z = t1s0::ex::exp_via_ball(X);
            else Z = t1s0::ex::exp(X);
            Mp XL, XU, ZL, ZU;
            const auto xl = X.lower(), xu = X.upper(), zl = Z.lower(), zu = Z.upper();
            if (!std::isfinite(zu.limb[0]) || !std::isfinite(zl.limb[0])) {
                ++S[c].n;
                ++S[c].low;
                continue;
            }
            if constexpr (std::is_same_v<E, kairn::Interval<double, 2>>) {
                XL.sum(xl.limb, 2);
                XU.sum(xu.limb, 2);
                ZL.sum(zl.limb, 2);
                ZU.sum(zu.limb, 2);
            } else {   // a ball: the exact bounds c - r and c + r
                const double xr = X.radius(), zr = Z.radius();
                double xs[3] = {X.center().limb[0], X.center().limb[1], -xr};
                double xt[3] = {X.center().limb[0], X.center().limb[1], xr};
                double zs[3] = {Z.center().limb[0], Z.center().limb[1], -zr};
                double zt[3] = {Z.center().limb[0], Z.center().limb[1], zr};
                XL.sum(xs, 3);
                XU.sum(xt, 3);
                ZL.sum(zs, 3);
                ZU.sum(zt, 3);
            }
            judge(S[c], ZL.v, ZU.v, XL.v, XU.v, uk, w == 0, 2);
        }
}

void report(const char* name, int K, const std::vector<Stat>& S) {
    std::printf("%s:\n", name);
    for (int c = 0; c < kClasses; ++c) {
        const Stat& s = S[c];
        if (c == 6) {   // wide operands: the excess as a fraction of the exact width (a plain ratio)
            std::printf("  %-38s n=%6ld fail=%ld  excess over the exact width: up max %.3g, down max %.3g of the width\n",
                        kClass[c], s.n, s.fail, s.worst_up, s.worst_lo);
            continue;
        }
        std::printf("  %-38s n=%6ld fail=%ld not judged=%ld  excess up max %.3g mean %.3g, down max %.3g u^%d",
                    kClass[c], s.n, s.fail, s.low, s.worst_up, s.n - s.low > 0 ? s.sum_up / (s.n - s.low) : 0.0,
                    s.worst_lo, K);
        std::printf("; width/value max %.3g mean %.3g u^%d", s.worst_w, s.n - s.low > 0 ? s.sum_w / (s.n - s.low) : 0.0, K);
        std::printf("\n");
    }
}

}  // namespace

int main(int argc, char** argv) {
    const long N = argc > 1 ? std::atol(argv[1]) : 10000;
    rng.seed(argc > 2 ? std::strtoull(argv[2], nullptr, 10) : 1);
    std::printf("MPFR %s, GMP %s\n", mpfr_get_version(), gmp_version);
    {
        std::vector<Stat> S(kClasses);
        run_upward<2>(N, S);
        report("upward::Interval<double,2>", 2, S);
    }
    {
        std::vector<Stat> S(kClasses);
        run_upward<4>(N, S);
        report("upward::Interval<double,4>", 4, S);
    }
    {
        std::vector<Stat> S(kClasses);
        run_nearest<kairn::Interval<double, 2>>(N, S);
        report("Interval<double,2> (default, nearest)", 2, S);
    }
    {
        std::vector<Stat> S(kClasses);
        run_nearest<kairn::Ball<double, 2>>(N, S);
        report("Ball<double,2> (default, nearest)", 2, S);
    }
    {
        std::vector<Stat> S(kClasses);
        run_nearest<kairn::Interval<double, 2>, true>(N, S);
        report("Interval<double,2> (default) through Ball<double,2>, bound by bound", 2, S);
    }
    return 0;
}
