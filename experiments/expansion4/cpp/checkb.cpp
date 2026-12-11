// Random checks of the two prototypes of Part B (experiments/expansion4/README.md) against the exact
// result: the round-up number (ru4.hpp) and the nearest number (rn4.hpp), four limbs, binary64 and
// binary32. EXPERIMENT.
//
//   checkb MODE FMT count seed      MODE ru or rn, FMT binary64 or binary32
//
// Operations: add, sub, mul, sqr, neg. Strata of operands: uniform (heads within 2^+-20, gaps between
// limbs mostly small, sometimes up to 3p binades), cancel (y close to -x for add, to x for sub),
// under (heads near the smallest normal: tails subnormal), over (heads near Omega), special (an
// infinite, NaN or zero head among finite ones). Reported per operation and stratum: cases; results
// that are not finite where the exact result is within Omega; for ru: results below the exact one
// (unsound) and results that are not upper expansions; for rn: results that are not normalized; the
// least |v| / Omega among the results that are not finite (finite inputs: where overflow begins); the
// largest |z - v| / (u^4 |v|) where |v| >= 2^(emin + 4p) (away from underflow), and for the sum and
// the difference also over u^4 (|x| + |y|) (the round-up networks' bound is of that form); for the specials,
// results that differ from the IEEE operation on the heads.
#include "exact.hpp"
#include "rn4.hpp"
#include "ru4.hpp"

#include <cfenv>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <limits>
#include <random>
#include <string>

enum Mode { RU, RN };
enum OpK { ADD, SUB, MUL, SQR, NEG, NOPS };
static const char* opname[] = {"add", "sub", "mul", "sqr", "neg"};
enum St { UNI, CANCEL, UNDER, OVER, SPECIAL, NST };
static const char* stname[] = {"uniform", "cancel", "under", "over", "special"};

struct Stats {
    unsigned long long n = 0, nonfinite = 0, below = 0, notnorm = 0, special_bad = 0;
    long double worst = 0, worst_mixed = 0;   // over u^4 |v|; over u^4 (|x| + |y|) (sums) or u^4 |v|
    long double min_nonfinite = INFINITY;     // the least |v| / Omega among results that are not finite
};

template <class T>
struct Gen {
    std::mt19937_64 g;
    Mode mode;
    explicit Gen(uint64_t s, Mode m) : g(s), mode(m) {}
    double uni() { return std::uniform_real_distribution<double>(0, 1)(g); }
    // an expansion with head of exponent e (random sign), tails of the mode's form
    void make(int e, T* x) {
        constexpr int p = std::numeric_limits<T>::digits;
        x[0] = (T)std::ldexp(1 + uni(), e);
        if (g() & 1) x[0] = -x[0];
        const bool wide = (g() % 4) == 0;
        x[1] = x[2] = x[3] = 0;
        for (int i = 1; i < 4; ++i) {
            x[i] = 0;
            if (x[i - 1] == 0 || (g() % 32) == 0) continue;
            const T h = x[i - 1];
            const int sh = (int)(g() % ((wide ? 3 * p : 3) + 1));
            T t;
            if (mode == RU) {   // negative, below the gap under h
                const T gap = h - std::nextafter(h, -std::numeric_limits<T>::infinity());
                t = (T)-std::ldexp((double)gap * (0.5 + 0.5 * uni()), -sh);
                volatile T c = h + t;
                if (c != h) t = 0;
            } else {   // either sign, at most half an ulp of h
                const T ulp = std::nextafter(std::fabs(h), std::numeric_limits<T>::infinity()) - std::fabs(h);
                t = (T)(std::ldexp((double)ulp * (0.5 * uni()), -sh));
                if (g() & 1) t = -t;
                volatile T c = h + t;
                if (c != h) t = 0;
            }
            x[i] = t;
            if (t == 0) break;
        }
    }
};

template <class T>
static bool is_upper(const T* z) {   // under FE_UPWARD
    for (int i = 0; i < 3; ++i) {
        volatile T s = z[i] + z[i + 1];
        if (s != z[i] || z[i + 1] > 0) return false;
    }
    return true;
}
template <class T>
static bool is_norm(const T* z) {   // under FE_TONEAREST
    for (int i = 0; i < 3; ++i) {
        volatile T s = z[i] + z[i + 1];
        if (s != z[i]) return false;
    }
    return true;
}

template <class T>
static void apply(Mode m, OpK op, const T* x, const T* y, T* z) {
    if (m == RU) {
        switch (op) {
            case ADD: e4ru::add4(x, y, z); break;
            case SUB: e4ru::sub4(x, y, z); break;
            case MUL: e4ru::mul4(x, y, z); break;
            case SQR: e4ru::sqr4(x, z); break;
            case NEG: e4ru::neg4(x, z); break;
            default: break;
        }
    } else {
        switch (op) {
            case ADD: e4rn::add4(x, y, z); break;
            case SUB: e4rn::sub4(x, y, z); break;
            case MUL: e4rn::mul4(x, y, z); break;
            case SQR: e4rn::sqr4(x, z); break;
            case NEG: e4rn::neg4(x, z); break;
            default: break;
        }
    }
}

template <class T>
static void exact(OpK op, const T* x, const T* y, Big& v) {
    switch (op) {
        case ADD:
            for (int i = 0; i < 4; ++i) v.add(x[i]), v.add(y[i]);
            break;
        case SUB:
            for (int i = 0; i < 4; ++i) v.add(x[i]), v.add(y[i], true);
            break;
        case NEG:
            for (int i = 0; i < 4; ++i) v.add(x[i], true);
            break;
        case MUL:
        case SQR: {
            const T* b = op == SQR ? x : y;
            for (int i = 0; i < 4; ++i)
                for (int k = 0; k < 4; ++k) v.add_prod(x[i], b[k]);
            break;
        }
        default: break;
    }
}

template <class T>
static void run(Mode m, long long count, uint64_t seed) {
    constexpr int p = std::numeric_limits<T>::digits;
    constexpr int emin = std::numeric_limits<T>::min_exponent - 1;   // the smallest normal 2^emin
    constexpr int emax = std::numeric_limits<T>::max_exponent - 1;
    const T inf = std::numeric_limits<T>::infinity(), nan = std::numeric_limits<T>::quiet_NaN();
    Stats S[NOPS][NST];
    Gen<T> G(seed, m);
    const int rnd = m == RU ? FE_UPWARD : FE_TONEAREST;
    for (long long it = 0; it < count; ++it) {
        for (int st = 0; st < NST; ++st)
            for (int op = 0; op < NOPS; ++op) {
                T x[4], y[4], z[4];
                std::fesetround(rnd);
                int ex = (int)(G.g() % 41) - 20, ey = (int)(G.g() % 41) - 20;
                if (st == UNDER) {
                    ex = emin + (int)(G.g() % (p + 4));
                    ey = op == ADD || op == SUB ? emin + (int)(G.g() % (p + 4)) : (int)(G.g() % 5) - 2;
                    if (op == MUL && (G.g() & 1)) ex = emin / 2 + (int)(G.g() % 8), ey = emin / 2 + (int)(G.g() % 8);
                }
                if (st == OVER) {
                    ex = emax - (int)(G.g() % 3);
                    ey = op == ADD || op == SUB ? emax - (int)(G.g() % 3) : (int)(G.g() % 3);
                    if (op == MUL && (G.g() & 1)) ex = emax / 2 + (int)(G.g() % 3) - 1, ey = emax / 2 + (int)(G.g() % 3) - 1;
                    if (op == SQR) ex = emax / 2 + (int)(G.g() % 3) - 1;
                }
                G.make(ex, x);
                G.make(ey, y);
                if (st == CANCEL && (op == ADD || op == SUB)) {
                    // y = -x (add) or x (sub) in the leading limbs, different below
                    const int keep = 1 + (int)(G.g() % 3);
                    T w[4];
                    G.make(ex - (int)(G.g() % (2 * p)) - p, w);
                    for (int i = 0; i < 4; ++i) y[i] = i < keep ? (op == ADD ? -x[i] : x[i]) : T(0);
                    // the lower limbs of y from w, where they keep the invariant
                    for (int i = keep; i < 4; ++i) {
                        T t = w[i - keep];
                        if (m == RU && t > 0) t = -t;
                        volatile T c = y[i - 1] + t;
                        if (c != y[i - 1]) break;
                        y[i] = t;
                    }
                    if (m == RU && op == ADD) {
                        // -x is not an upper expansion: take y = neg4(x) with its lower limbs
                        T nx[4];
                        e4ru::neg4(x, nx);
                        for (int i = 0; i < keep; ++i) y[i] = nx[i];
                        for (int i = keep; i < 4; ++i) y[i] = 0;
                    }
                }
                bool spec = false;
                if (st == SPECIAL) {
                    const T sv[5] = {inf, -inf, nan, T(0), -T(0)};
                    const int k = (int)(G.g() % 5);
                    T* tgt = (G.g() & 1) || op == SQR || op == NEG ? x : y;
                    tgt[0] = sv[k];
                    tgt[1] = tgt[2] = tgt[3] = 0;
                    spec = true;
                }
                apply(m, (OpK)op, x, y, z);
                Stats& s = S[op][st];
                ++s.n;
                if (spec) {
                    // the IEEE operation on the heads (in the mode), later limbs 0 (or NaN for rn
                    // where the head is NaN)
                    T h;
                    switch (op) {
                        case ADD: h = x[0] + y[0]; break;
                        case SUB: h = x[0] - y[0]; break;
                        case MUL: h = x[0] * y[0]; break;
                        case SQR: h = x[0] * x[0]; break;
                        default: h = -x[0]; break;
                    }
                    const bool hf = std::isfinite(h);
                    if (!hf) {
                        bool ok = (h != h) ? (z[0] != z[0]) : (z[0] == h);
                        for (int i = 1; i < 4; ++i) ok = ok && (z[i] == 0 || (m == RN && h != h && z[i] != z[i]));
                        if (!ok) ++s.special_bad;
                        continue;
                    }
                    // a zero head with finite others: an ordinary case, judged below
                }
                bool fin = true;
                for (int i = 0; i < 4; ++i) fin = fin && std::isfinite(x[i]) && std::isfinite(y[i]);
                if (!fin) continue;
                Big v;
                exact((OpK)op, x, y, v);
                const long double av = v.mag();
                const long double omega = std::numeric_limits<T>::max();
                bool zf = true;
                for (int i = 0; i < 4; ++i) zf = zf && std::isfinite(z[i]);
                if (!zf) {
                    // +inf is sound for ru when v > 0 is large; it is a fault where |v| <= Omega
                    if (av <= omega) ++s.nonfinite;
                    if (av / omega < s.min_nonfinite) s.min_nonfinite = av / omega;
                    continue;
                }
                Big e = v;
                for (int i = 0; i < 4; ++i) e.add(z[i], true);   // v - z
                if (m == RU) {
                    if (!e.zero() && !e.negative()) ++s.below;
                    std::fesetround(FE_UPWARD);
                    if (!is_upper(z)) ++s.notnorm;
                } else {
                    std::fesetround(FE_TONEAREST);
                    if (!is_norm(z)) ++s.notnorm;
                }
                long double mix = av;
                if (op == ADD || op == SUB) {
                    Big ax, ay;
                    for (int i = 0; i < 4; ++i) ax.add(x[i]), ay.add(y[i]);
                    mix = ax.mag() + ay.mag();
                }
                if (mix >= std::ldexp(1.0L, emin + 4 * p) && av <= omega) {
                    const long double r = std::ldexp(e.mag() / mix, 4 * p);
                    if (r > s.worst_mixed) s.worst_mixed = r;
                }
                if (av >= std::ldexp(1.0L, emin + 4 * p) && av <= omega) {
                    const long double r = std::ldexp(e.mag() / av, 4 * p);
                    if (r > s.worst) {
                        s.worst = r;
                        if (getenv("SHOWW") && r > 1e6)
                            std::printf("worst %s %s r=%Lg av=%Lg x=%a %a %a %a y=%a %a %a %a z=%a %a %a %a\n",
                                        opname[op], stname[st], r, av, (double)x[0], (double)x[1], (double)x[2],
                                        (double)x[3], (double)y[0], (double)y[1], (double)y[2], (double)y[3],
                                        (double)z[0], (double)z[1], (double)z[2], (double)z[3]);
                    }
                }
            }
    }
    std::fesetround(FE_TONEAREST);
    std::printf("checkb %s %s: %lld rounds\n", m == RU ? "ru" : "rn", p == 53 ? "binary64" : "binary32", count);
    std::printf("%-4s %-8s %10s %10s %10s %10s %10s %12s %14s %12s\n", "op", "stratum", "cases", "nonfinite", "below",
                "notnorm", "special", "max u^4|v|", "max u^4(|x|+|y|)", "inf from |v|/Omega");
    for (int op = 0; op < NOPS; ++op)
        for (int st = 0; st < NST; ++st) {
            const Stats& s = S[op][st];
            std::printf("%-4s %-8s %10llu %10llu %10llu %10llu %10llu %12.4Lg %14.4Lg %12.6Lg\n", opname[op], stname[st], s.n,
                        s.nonfinite, s.below, s.notnorm, s.special_bad, s.worst, s.worst_mixed, s.min_nonfinite);
        }
}

int main(int argc, char** argv) {
    if (argc < 5) {
        std::fprintf(stderr, "usage: checkb ru|rn binary64|binary32 count seed\n");
        return 2;
    }
    const Mode m = std::string(argv[1]) == "ru" ? RU : RN;
    const long long n = std::atoll(argv[3]);
    const uint64_t seed = std::strtoull(argv[4], nullptr, 10);
    if (std::string(argv[2]) == "binary64") run<double>(m, n, seed);
    else run<float>(m, n, seed);
    return 0;
}
