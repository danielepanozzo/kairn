// Checks of the negation network neg4.hpp (rounding upward). EXPERIMENT
// (experiments/expansion4/README.md, Part B).
//
//   negru win p G [threads]          every upper expansion of four limbs of the window model (below),
//                                    both signs of the head, at precision p (no underflow)
//   negru hw FMT count seed          random upper expansions in binary64 or binary32 (strata of the
//                                    gaps between limbs), on the hardware under FE_UPWARD
//
// For each: z >= -x (an upper bound), z an upper expansion (z_i = RU(z_i + z_(i+1)), tails <= 0),
// and the largest (z - (-x)) / (u^4 |x|). The window model: x0 in [1, 2) of either sign; each later
// limb zero (then the rest too) or negative of exponent within G binades below the greatest allowed
// (|x_(i+1)| < the gap below x_i), every significand that keeps x_i = RU(x_i + x_(i+1)).
#include "neg4.hpp"

#include <array>
#include <atomic>
#include <cfenv>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <limits>
#include <mutex>
#include <random>
#include <string>
#include <thread>
#include <vector>

using I = __int128;
static int P = 4;
static const int U = -120;   // the unit of the counts; numbers here stay above 2^(U + p)

static int msb(I a) {
    const unsigned long long hi = (unsigned long long)(a >> 64), lo = (unsigned long long)a;
    return hi ? 127 - __builtin_clzll(hi) : 63 - __builtin_clzll(lo);
}
static I absI(I a) { return a < 0 ? -a : a; }
static I ru(I x) {   // RU to p bits, no underflow (checked: the last place stays above 2^U)
    if (x == 0) return 0;
    const I a = absI(x);
    const int e = msb(a);
    const int s = e - P + 1;
    if (s <= 0) return x;
    const I m0 = a >> s, rem = a - (m0 << s);
    if (x > 0) return (rem ? m0 + 1 : m0) << s;
    return -(m0 << s);   // toward +inf for a negative: truncate the magnitude
}
struct EOps {
    I add(I a, I b) const { return ru(a + b); }
    I sub(I a, I b) const { return ru(a - b); }
    I neg(I a) const { return -a; }
    bool eq(I a, I b) const { return a == b; }
    I sel(bool c, I a, I b) const { return c ? a : b; }
    I zero() const { return 0; }
};
static bool upper(const I* z) {
    for (int i = 0; i < 3; ++i) {
        if (ru(z[i] + z[i + 1]) != z[i]) return false;
        if (z[i + 1] > 0) return false;
    }
    return true;
}

// the negative numbers y with RU(h + y) = h (h a number of the format, nonzero), of exponent in the G
// binades below the greatest such
static void tails(I h, int G, std::vector<I>& out) {
    out.clear();
    const int eh = msb(absI(h));
    // the gap below h: the distance from h to the next number below it
    I gap;
    if (h > 0) gap = (absI(h) == ((I)1 << eh)) ? ((I)1 << (eh - P)) : ((I)1 << (eh - P + 1));
    else gap = (I)1 << (eh - P + 1);
    // |y| < gap; the largest exponent of |y| is that of gap/2 .. gap
    const int etop = msb(gap - 1);
    for (int e = etop; e > etop - G; --e) {
        if (e - P + 1 < 0) break;
        const I lo = (I)1 << e, step = (I)1 << (e - P + 1);
        for (I m = lo; m < ((I)1 << (e + 1)); m += step) {
            if (ru(h - m) == h) out.push_back(-m);
        }
    }
}

static void enumerate(int G, std::vector<std::array<I, 4>>& X) {
    const int e0 = -U - 8;   // x0 in [2^e0, 2^(e0+1)) in units: keeps every limb far above the unit
    std::vector<I> t1, t2, t3;
    for (int sg = 0; sg < 2; ++sg)
        for (I m = (I)1 << e0; m < ((I)1 << (e0 + 1)); m += (I)1 << (e0 - P + 1)) {
            const I x0 = sg ? -m : m;
            X.push_back({x0, 0, 0, 0});
            tails(x0, G, t1);
            for (I x1 : t1) {
                X.push_back({x0, x1, 0, 0});
                tails(x1, G, t2);
                for (I x2 : t2) {
                    X.push_back({x0, x1, x2, 0});
                    tails(x2, G, t3);
                    for (I x3 : t3) X.push_back({x0, x1, x2, x3});
                }
            }
        }
}
static void run_win(int G, int threads) {
    std::vector<std::array<I, 4>> X;
    enumerate(G, X);
    std::printf("negru win p %d G %d: %zu expansions\n", P, G, X.size());
    std::atomic<size_t> next{0};
    std::mutex mu;
    unsigned long long below = 0, notup = 0, n = 0;
    double worst = 0;
    std::array<I, 4> wx{};
    auto work = [&] {
        EOps o;
        unsigned long long b = 0, nu = 0, c = 0;
        double w = 0;
        std::array<I, 4> wxx{};
        for (;;) {
            const size_t i = next.fetch_add(1);
            if (i >= X.size()) break;
            const auto& x = X[i];
            I z[4];
            e4::negru4(o, x.data(), z);
            const I v = -(x[0] + x[1] + x[2] + x[3]);
            const I zs = z[0] + z[1] + z[2] + z[3];
            ++c;
            if (zs < v) ++b;
            if (!upper(z)) {
                if (nu < 3 && getenv("SHOW")) {
                    std::lock_guard<std::mutex> g(mu);
                    std::printf("not upper: x = %lld %lld %lld %lld -> z = %lld %lld %lld %lld (units 2^%d)\n",
                                (long long)(x[0] >> 80), (long long)(x[1] >> 80), (long long)(x[2] >> 80),
                                (long long)(x[3] >> 80), (long long)(z[0] >> 80), (long long)(z[1] >> 80),
                                (long long)(z[2] >> 80), (long long)(z[3] >> 80), U + 80);
                }
                ++nu;
            }
            if (v != 0) {
                const double r = std::ldexp((double)(zs - v) / (double)absI(v), 4 * P);
                if (r > w) { w = r; wxx = x; }
            }
        }
        std::lock_guard<std::mutex> g(mu);
        below += b; notup += nu; n += c;
        if (w > worst) { worst = w; wx = wxx; }
    };
    std::vector<std::thread> ts;
    for (int t = 0; t < threads; ++t) ts.emplace_back(work);
    for (auto& t : ts) t.join();
    std::printf("cases %llu below-exact %llu not-upper %llu max (z+x)/(u^4|x|) = %.4g\n", n, below, notup, worst);
    std::printf("worst x = %.17g %.17g %.17g %.17g (x2^%d)\n", (double)wx[0], (double)wx[1], (double)wx[2],
                (double)wx[3], U);
}

// --- hardware ---
template <class T>
struct HOps {
    T add(T a, T b) const { volatile T r = a + b; return r; }
    T sub(T a, T b) const { volatile T r = a - b; return r; }
    T neg(T a) const { return -a; }
    bool eq(T a, T b) const { return a == b; }
    T sel(bool c, T a, T b) const { return c ? a : b; }
    T zero() const { return T(0); }
};

// value comparison through exact rational arithmetic on scaled integers: every number drawn here is a
// multiple of 2^-1100 and below 2^4, so the sums are integers below 2^1104 (sign-magnitude, two's
// complement in 20 words)
struct Wide {
    static constexpr int N = 20;
    unsigned long long w[N] = {};   // two's complement, little-endian words
    void add_double(double d) {
        if (d == 0) return;
        int e;
        const double m = std::frexp(d, &e);              // d = m 2^e, 0.5 <= |m| < 1
        long long sig = (long long)std::ldexp(m, 53);    // exact, |sig| < 2^53
        int sh = e - 53 + 1100;                          // d = sig 2^(e-53), units 2^-1100
        unsigned long long t[N] = {};
        const bool ng = sig < 0;
        unsigned long long a = (unsigned long long)(ng ? -sig : sig);
        const int wi = sh / 64, bi = sh % 64;
        t[wi] = a << bi;
        if (bi && wi + 1 < N) t[wi + 1] = a >> (64 - bi);
        if (ng) {   // negate t
            unsigned long long c = 1;
            for (int i = 0; i < N; ++i) {
                t[i] = ~t[i] + c;
                c = (c && t[i] == 0) ? 1 : 0;
            }
        }
        unsigned long long c = 0;
        for (int i = 0; i < N; ++i) {
            const unsigned long long s = w[i] + t[i];
            const unsigned long long c1 = s < w[i];
            w[i] = s + c;
            const unsigned long long c2 = w[i] < s;
            c = c1 | c2;
        }
    }
    bool negative() const { return (long long)w[N - 1] < 0; }
    bool zero() const {
        for (int i = 0; i < N; ++i)
            if (w[i]) return false;
        return true;
    }
    double approx() const {   // a double close to the value (for ratios)
        Wide t = *this;
        const bool ng = negative();
        if (ng) {
            unsigned long long c = 1;
            for (int i = 0; i < N; ++i) {
                t.w[i] = ~t.w[i] + c;
                c = (c && t.w[i] == 0) ? 1 : 0;
            }
        }
        double r = 0;
        for (int i = N - 1; i >= 0; --i) r = r * 18446744073709551616.0 + (double)t.w[i];
        r = std::ldexp(r, -1100);
        return ng ? -r : r;
    }
};

template <class T>
static void run_hw(long long count, unsigned seed) {
    constexpr int p = std::numeric_limits<T>::digits;
    std::mt19937_64 rng(seed);
    std::uniform_real_distribution<double> uni(0, 1);
    std::fesetround(FE_UPWARD);
    HOps<T> o;
    unsigned long long below = 0, notup = 0, n = 0;
    double worst = 0;
    T wx[4] = {};
    for (long long it = 0; it < count; ++it) {
        T x[4];
        x[0] = (T)(1 + uni(rng));
        if (rng() & 1) x[0] = -x[0];
        const int maxgap = (int)(rng() % 4) == 0 ? 3 * p : 4;
        for (int i = 1; i < 4; ++i) {
            if (x[i - 1] == 0 || (rng() % 16) == 0) { x[i] = 0; continue; }
            // a negative tail below the gap under x_(i-1)
            const T h = x[i - 1];
            const T below_h = std::nextafter(h, -std::numeric_limits<T>::infinity());
            const T gap = h - below_h;   // exact
            const int sh = (int)(rng() % (maxgap + 1));
            T t = (T)(-std::ldexp((double)gap * (0.5 + 0.5 * uni(rng)), -sh));
            if ((rng() % 8) == 0) t = (T)-std::ldexp((double)gap, -sh - 1);   // powers of two
            // keep the invariant x_(i-1) = RU(x_(i-1) + t)
            volatile T chk = h + t;
            if (chk != h) t = 0;
            x[i] = t;
            if (t == 0) {
                for (int j = i + 1; j < 4; ++j) x[j] = 0;
                break;
            }
        }
        T z[4];
        e4::negru4(o, x, z);
        Wide d;
        for (int i = 0; i < 4; ++i) d.add_double((double)z[i]);
        for (int i = 0; i < 4; ++i) d.add_double((double)x[i]);   // z - (-x)
        ++n;
        if (d.negative()) ++below;
        bool up = true;
        for (int i = 0; i < 3; ++i) {
            volatile T s = z[i] + z[i + 1];
            if (s != z[i] || z[i + 1] > 0) up = false;
        }
        if (!up) ++notup;
        const double r = std::ldexp(d.approx() / std::fabs((double)x[0]), 4 * p);
        if (r > worst) {
            worst = r;
            for (int i = 0; i < 4; ++i) wx[i] = x[i];
        }
    }
    std::fesetround(FE_TONEAREST);
    std::printf("negru hw %s: cases %llu below-exact %llu not-upper %llu max (z+x)/(u^4|x0|) = %.4g\n",
                p == 53 ? "binary64" : "binary32", n, below, notup, worst);
    std::printf("worst x = %a %a %a %a\n", (double)wx[0], (double)wx[1], (double)wx[2], (double)wx[3]);
}

int main(int argc, char** argv) {
    if (argc < 2) return 2;
    const std::string mode = argv[1];
    if (mode == "win" && argc >= 4) {
        P = std::atoi(argv[2]);
        run_win(std::atoi(argv[3]), argc > 4 ? std::atoi(argv[4]) : 4);
        return 0;
    }
    if (mode == "hw" && argc >= 5) {
        const std::string f = argv[2];
        if (f == "binary64") run_hw<double>(std::atoll(argv[3]), (unsigned)std::atoi(argv[4]));
        else run_hw<float>(std::atoll(argv[3]), (unsigned)std::atoi(argv[4]));
        return 0;
    }
    std::fprintf(stderr, "usage: negru win p G [threads] | negru hw binary64|binary32 count seed\n");
    return 2;
}
