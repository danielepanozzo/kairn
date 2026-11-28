// The study of the four-limb sum of operands whose magnitudes are far apart (experiments/upward4/
// README.md, "The sum of far magnitudes"). EXPERIMENTAL, NOT VERIFIED, not part of the library: a
// measurement program, not a check (the checks are check.cpp). Requires the rounding mode upward set by
// kairn::upward::Scope and the options of docs/concepts/upward.md (GCC and Clang -frounding-math).
//
// Usage: x4-study MODE [N] [seed]
//   gaps   for each gap d (the second operand's head 2^-d of the first's) and each configuration of
//          kinds and signs, the share of sums that leave the type's fast path, which test fails (the
//          heads' exactness in lane 0 or 1, the cancellation test, the invariant), and the share of
//          cold (and warm) paths of the type's sum and of the forms (built with KAIRN_UPWARD4_COUNT 1:
//          x4-studyc);
//   time   the time per sum of each form on sets of operands (a loop of independent sums, and chains
//          that accumulate terms into one interval), the minimum over samples (x4-study-LEVEL, no
//          counting);
//   cold   the time of the exact cold path and of its parts, by gap;
//   kernels  the benchmark's determinant and Horner, and a Taylor polynomial, on operands of wider ranges
//          of magnitudes: the share of their sums that took the cold path, and the time of each form;
//   arrays the type's functions on arrays (the sum), ns per element;
//   width  width(x) of narrow intervals: the share that takes the exact cold path, and the time.
#include <kairn/experimental/upward4.hpp>
#include <kairn/experimental/upward4_arrays.hpp>
#include <kairn/experimental/upward4_forms.hpp>
#include <kairn/kairn.hpp>

#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <limits>
#include <string>
#include <vector>

#include "../../upward2/tests/exact.hpp"

namespace {

namespace u4 = kairn::experimental::upward4;
namespace d4 = kairn::experimental::upward4::detail;
using x2test::Exact;
using T = u4::Interval;

constexpr double kInf = std::numeric_limits<double>::infinity();
constexpr double kMax = std::numeric_limits<double>::max();

struct Rng {
    std::uint64_t s;
    std::uint64_t next() {
        std::uint64_t z = (s += 0x9e3779b97f4a7c15u);
        z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9u;
        z = (z ^ (z >> 27)) * 0x94d049bb133111ebu;
        return z ^ (z >> 31);
    }
    double unit() { return double(next() >> 11) * 0x1p-53; }
    int range(int a, int b) { return a + int(next() % std::uint64_t(b - a + 1)); }
};

struct Q4 {
    double a[4];
};
struct I4 {
    Q4 u, n;
};
T of_state(const I4& s) {
    const double p[8] = {s.u.a[0], s.n.a[0], s.u.a[1], s.n.a[1], s.u.a[2], s.n.a[2], s.u.a[3], s.n.a[3]};
    return T::from_limbs(p);
}
bool normalized_pair(double h, double l) {
    if (h != h || l != l || h == -kInf || std::fabs(l) == kInf) return false;
    if (l > 0) return false;
    if (h == 0) return l == 0;
    return -l < h - std::nextafter(h, -kInf);
}
// A normalized quadruple with head sign * (1 + r) 2^k and later limbs of shape 0 (random), 1 (gaps), 2
// (near a full gap), 3 (truncated), 4 (mixed), as check.cpp's number4; limbs = 1: the head alone.
Q4 number4(Rng& g, double sign, int k, int shape, int limbs = 4) {
    Q4 q{};
    q.a[0] = sign * std::ldexp(1.0 + g.unit(), k);
    if (!(std::fabs(q.a[0]) <= kMax)) q.a[0] = sign * kMax;
    if (std::fabs(q.a[0]) == kMax) return q;
    const int stop = shape == 3 ? g.range(1, 4) : limbs;
    for (int i = 0; i + 1 < 4; ++i) {
        if (i + 1 >= stop || q.a[i] == 0) break;
        const int sh = shape == 4 ? g.range(0, 2) : shape == 3 ? 0 : shape;
        double f = g.unit();
        if (sh == 1) f = std::ldexp(f, -g.range(1, 150));
        if (sh == 2) f = 1.0 - std::ldexp(f, -g.range(1, 52));
        const double gap = q.a[i] - std::nextafter(q.a[i], -kInf);
        double l = -(f * gap);
        if (!normalized_pair(q.a[i], l)) l = 0.0;
        q.a[i + 1] = l + 0.0;
    }
    return q;
}
Exact val(const Q4& q) {
    Exact e;
    for (double v : q.a) e.add(v);
    return e;
}
Q4 up4(const Exact& v) {
    Q4 q;
    x2test::upper4(v, q.a);
    return q;
}
I4 make(const Exact& lo, const Exact& hi) {
    Exact m = lo;
    m.mul(-1.0);
    return I4{up4(hi), up4(m)};
}
// Kinds: 0 a point of one limb, 1 a point of four limbs, 2 narrow (half-width 2^-rel of the center), 3
// around zero ([-|c| f, |c|], f in (0, 1]), 4 wide (center and a bound of another magnitude below it).
I4 interval4(Rng& g, int kind, double sign, int k) {
    if (kind == 0) {
        const Q4 c = number4(g, sign, k, 0, 1);
        return make(val(c), val(c));
    }
    const Q4 c = number4(g, sign, k, g.range(0, 4));
    Exact cv = val(c);
    if (kind == 1) return make(cv, cv);
    if (kind == 2) {
        const double w = std::fabs(c.a[0]) * std::ldexp(0.5 + 0.5 * g.unit(), -g.range(20, 200));
        Exact lo = cv, hi = cv;
        lo.sub(w);
        hi.add(w);
        return make(lo, hi);
    }
    if (kind == 3) {
        Exact o = val(number4(g, -sign, k - g.range(0, 3), g.range(0, 4)));
        return sign > 0 ? make(o, cv) : make(cv, o);
    }
    Exact o = val(number4(g, sign, k - g.range(1, 40), g.range(0, 4)));
    return sign > 0 ? make(o, cv) : make(cv, o);
}

[[maybe_unused]] const char* const kKind[5] = {"1-limb points", "4-limb points", "narrow", "y around 0", "wide"};

// --- The forms timed and counted -------------------------------------------------------------------------

// native: the type's operator (the sum with the cascade); tested: the type's sum until 2026-11-28; cascade4,
// warm, inexact, sloppy: the forms of upward4_forms.hpp.
enum Form { NATIVE, TESTED, CASCADE4, WARM, INEXACT, SLOPPY, N_FORMS };
const char* const kForm[N_FORMS] = {"native", "tested", "cascade4", "warm", "inexact", "sloppy"};

template <int F>
KAIRN_FORCEINLINE T addf(const T& x, const T& y) {
    if constexpr (F == NATIVE) {
        return x + y;
    } else {
        d4::R4 a = x.r_, b = y.r_;
        d4::pin(a);
        d4::bar(b);
        d4::R4 z;
        if constexpr (F == TESTED) z = d4::add_tested_r(a, b);
        else if constexpr (F == CASCADE4) z = d4::add_cascade4_r(a, b);
        else if constexpr (F == WARM) z = d4::add_warm_r(a, b);
        else if constexpr (F == INEXACT) z = d4::add_inexact_r(a, b);
        else z = d4::add_sloppy_r(a, b);
        d4::bar(z);
        return T(z);
    }
}
[[maybe_unused]] T add_any(int f, const T& x, const T& y) {
    kairn::upward::Scope scope;
    switch (f) {
    case NATIVE: return addf<NATIVE>(x, y);
    case TESTED: return addf<TESTED>(x, y);
    case CASCADE4: return addf<CASCADE4>(x, y);
    case WARM: return addf<WARM>(x, y);
    case INEXACT: return addf<INEXACT>(x, y);
    default: return addf<SLOPPY>(x, y);
    }
}

constexpr int kN = 256;

// A loop of independent sums, and a chain z = z + y[i].
template <int F>
[[gnu::noinline]] void loop_of(const T* x, const T* y, T* z, int reps) {
    kairn::upward::Scope scope;
    for (int r = 0; r < reps; ++r) {
        for (int i = 0; i < kN; ++i) z[i] = addf<F>(x[i], y[i]);
        __asm__ __volatile__("" ::: "memory");
    }
}
template <int F>
[[gnu::noinline]] void chain_of(const T* x, const T* y, T* z, int reps) {
    kairn::upward::Scope scope;
    for (int r = 0; r < reps; ++r) {
        T a = x[0];
        for (int i = 0; i < kN; ++i) a = addf<F>(a, y[i]);
        z[r & (kN - 1)] = a;
        __asm__ __volatile__("" ::: "memory");
    }
}
using Fn = void (*)(const T*, const T*, T*, int);
template <int... F>
struct Table {
    static constexpr Fn loop[N_FORMS] = {loop_of<F>...};
    static constexpr Fn chain[N_FORMS] = {chain_of<F>...};
};
using Tab = Table<NATIVE, TESTED, CASCADE4, WARM, INEXACT, SLOPPY>;

double time_ns(Fn fn, const T* x, const T* y, T* z, int samples) {
    const int reps = 64;
    fn(x, y, z, 4);   // warm the caches and the predictors
    double best = 1e30;
    for (int s = 0; s < samples; ++s) {
        const auto t0 = std::chrono::steady_clock::now();
        fn(x, y, z, reps);
        const auto t1 = std::chrono::steady_clock::now();
        best = std::min(best, std::chrono::duration<double, std::nano>(t1 - t0).count() / (double(reps) * kN));
    }
    return best;
}

// --- Operand sets ------------------------------------------------------------------------------------------

struct Set {
    std::string name;
    std::vector<T> x, y;
};
// x at 2^k (k in [-30, 30]), y at 2^(k - d), d from dmin to dmax; kinds from kinds (random among them),
// signs random; swapped at random when swap.
Set gap_set(const std::string& name, Rng& g, int dmin, int dmax, const std::vector<int>& kinds, bool swap = true) {
    Set s{name, {}, {}};
    for (int i = 0; i < kN; ++i) {
        const int k = g.range(-30, 30), d = g.range(dmin, dmax);
        const double sx = (g.next() & 1) ? 1.0 : -1.0, sy = (g.next() & 1) ? 1.0 : -1.0;
        I4 a = interval4(g, kinds[g.next() % kinds.size()], sx, k);
        I4 b = interval4(g, kinds[g.next() % kinds.size()], sy, k - d);
        if (swap && (g.next() & 1)) std::swap(a, b);
        s.x.push_back(of_state(a));
        s.y.push_back(of_state(b));
    }
    return s;
}
// The benchmark's operands: two-limb intervals of half-width 2^-80 at 2^[-8, 8] (check.cpp's
// bench_like).
I4 bench_like(Rng& g) {
    const Q4 c = number4(g, (g.next() & 1) ? 1.0 : -1.0, g.range(-8, 8), 0);
    Exact cv;
    cv.add(c.a[0]);
    cv.add(c.a[1]);
    const double w = std::fabs(c.a[0]) * std::ldexp(0.5 + 0.5 * g.unit(), -80);
    Exact lo = cv, hi = cv;
    lo.sub(w);
    hi.add(w);
    return make(lo, hi);
}
// Any kind over 2^[-e, e] (independent magnitudes).
Set spread_set(const std::string& name, Rng& g, int e) {
    Set s{name, {}, {}};
    for (int i = 0; i < kN; ++i) {
        const double sx = (g.next() & 1) ? 1.0 : -1.0, sy = (g.next() & 1) ? 1.0 : -1.0;
        s.x.push_back(of_state(interval4(g, g.range(0, 4), sx, g.range(-e, e))));
        s.y.push_back(of_state(interval4(g, g.range(0, 4), sy, g.range(-e, e))));
    }
    return s;
}

// --- Mode gaps ---------------------------------------------------------------------------------------------

#if KAIRN_UPWARD4_COUNT
long cold_now() { return d4::cold_count[0]; }
long warm_now() { return d4::warm_count; }
#else
[[maybe_unused]] long cold_now() { return 0; }
[[maybe_unused]] long warm_now() { return 0; }
#endif

void mode_gaps(long n, std::uint64_t seed) {
#if !KAIRN_UPWARD4_COUNT
    std::printf("mode gaps needs KAIRN_UPWARD4_COUNT 1 (x4-studyc)\n");
    (void)n;
    (void)seed;
#else
    const int gaps[] = {0, 10, 20, 30, 40, 45, 48, 50, 51, 52, 53, 54, 55, 56, 58, 60, 70, 80, 100, 104, 105, 106, 107, 110, 120, 150, 159, 160, 200, 212, 250, 300, 500, 1000};
    // tested: the earlier sum's tests lane by lane (head0, head1, both: its test of the heads' exactness
    // failed in lane 0, 1 or both; cancel: the test of a deep cancellation; unnorm: the invariant alone);
    // type: the share of the type's sums that took the cold path; warm, warm>c: the form warm's second
    // path and its cold path; inexact: that form's cold path.
    std::printf("%-14s %-6s %5s | %7s | %7s %7s %7s | %7s %7s | %7s | %7s %7s | %7s\n", "kind", "signs", "gap", "tested", "head0", "head1", "both",
                "cancel", "unnorm", "type", "warm", "warm>c", "inexact");
    for (int kind = 0; kind < 5; ++kind)
        for (int sg = 0; sg < 2; ++sg)
            for (int d : gaps) {
                Rng g{seed + std::uint64_t(1000 * kind + 100 * sg + d)};
                long cold = 0, h0 = 0, h1 = 0, hb = 0, can = 0, unn = 0, tc = 0, wc = 0, ww = 0, ic = 0;
                for (long i = 0; i < n; ++i) {
                    const int k = g.range(-30, 30);
                    const double sx = 1.0, sy = sg ? -1.0 : 1.0;
                    const I4 a = interval4(g, kind == 3 ? 2 : kind, sx, k), b = interval4(g, kind, sy, k - d);
                    const T x = of_state(a), y = of_state(b);
                    {   // the earlier sum's tests, lane by lane
                        kairn::upward::Scope scope;
                        d4::R4 xr = x.r_, yr = y.r_, z;
                        d4::pin(xr);
                        d4::bar(yr);
                        d4::M ok = d4::mall();
                        d4::qadd_tested(xr.r0, xr.r1, xr.r2, xr.r3, yr.r0, yr.r1, yr.r2, yr.r3, z.r0, z.r1, z.r2, z.r3, ok);
                        const int hb_ = 3 & ~d4::u2d::bits(ok);
                        const int cn = 3 & ~d4::u2d::bits(d4::not_small(z.r0, d4::mul(d4::vmax(d4::vabs(xr.r0), d4::vabs(yr.r0)), d4::vset(0x1p-48))));
                        const int nm = 3 & ~d4::u2d::bits(d4::normal_lanes(z.r0, z.r1, z.r2, z.r3));
                        if (hb_ || cn || nm) ++cold;
                        if (hb_ == 1) ++h0;
                        if (hb_ == 2) ++h1;
                        if (hb_ == 3) ++hb;
                        if (cn) ++can;
                        if (!hb_ && !cn && nm) ++unn;
                    }
                    long c0 = cold_now(), w0 = warm_now();
                    (void)add_any(NATIVE, x, y);
                    tc += cold_now() - c0;
                    c0 = cold_now();
                    (void)add_any(WARM, x, y);
                    wc += warm_now() - w0;
                    ww += cold_now() - c0;
                    c0 = cold_now();
                    (void)add_any(INEXACT, x, y);
                    ic += cold_now() - c0;
                }
                auto pc = [&](long v) { return 100.0 * double(v) / double(n); };
                std::printf("%-14s %-6s %5d | %6.2f%% | %6.2f%% %6.2f%% %6.2f%% | %6.2f%% %6.2f%% | %6.2f%% | %6.2f%% %6.2f%% | %6.2f%%\n", kKind[kind],
                            sg ? "+ -" : "+ +", d, pc(cold), pc(h0), pc(h1), pc(hb), pc(can), pc(unn), pc(tc), pc(wc), pc(ww), pc(ic));
                std::fflush(stdout);
            }
#endif
}

// --- Mode time ---------------------------------------------------------------------------------------------

void mode_time(int samples, std::uint64_t seed) {
    Rng g{seed};
    std::vector<Set> sets;
    {
        Set s{"benchmark's (2 limbs, 2^-80, 2^+-8)", {}, {}};
        for (int i = 0; i < kN; ++i) {
            s.x.push_back(of_state(bench_like(g)));
            s.y.push_back(of_state(bench_like(g)));
        }
        sets.push_back(s);
    }
    sets.push_back(spread_set("any kind, 2^+-60", g, 60));
    sets.push_back(spread_set("any kind, 2^+-300", g, 300));
    sets.push_back(gap_set("gap 0..20", g, 0, 20, {0, 1, 2, 3, 4}));
    sets.push_back(gap_set("gap 60", g, 60, 60, {0, 1, 2, 3, 4}));
    sets.push_back(gap_set("gap 100", g, 100, 100, {0, 1, 2, 3, 4}));
    sets.push_back(gap_set("gap 300", g, 300, 300, {0, 1, 2, 3, 4}));
    sets.push_back(gap_set("points, gap 60", g, 60, 60, {1}));
    std::vector<T> z(kN);
    {   // half a second of work first, so that the processor runs at its sustained clock
        const auto t0 = std::chrono::steady_clock::now();
        while (std::chrono::steady_clock::now() - t0 < std::chrono::milliseconds(500)) Tab::loop[NATIVE](sets[0].x.data(), sets[0].y.data(), z.data(), 16);
    }
    std::printf("loop of independent sums, ns per sum (minimum of %d samples)\n%-38s", samples, "operands");
    for (int f = 0; f < N_FORMS; ++f) std::printf(" %13s", kForm[f]);
    std::printf("\n");
    for (const Set& s : sets) {
        std::printf("%-38s", s.name.c_str());
        for (int f = 0; f < N_FORMS; ++f) std::printf(" %13.2f", time_ns(Tab::loop[f], s.x.data(), s.y.data(), z.data(), samples));
        std::printf("\n");
        std::fflush(stdout);
    }
    // Chains: z = x0 + y[0] + ... + y[255], x0 at 2^0, y[i] at 2^-d (random signs, kinds mixed).
    std::printf("chain z = z + y[i] (z near 1, y[i] about 2^-d of it, random signs and kinds), ns per sum\n%-38s", "terms");
    for (int f = 0; f < N_FORMS; ++f) std::printf(" %13s", kForm[f]);
    std::printf("\n");
    for (int d : {0, 20, 40, 60, 100, 300}) {
        Set s{"d = " + std::to_string(d), {}, {}};
        for (int i = 0; i < kN; ++i) {
            s.x.push_back(of_state(interval4(g, 2, 1.0, 0)));
            s.y.push_back(of_state(interval4(g, g.range(0, 2), (g.next() & 1) ? 1.0 : -1.0, -d - g.range(0, 3))));
        }
        std::printf("%-38s", s.name.c_str());
        for (int f = 0; f < N_FORMS; ++f) std::printf(" %13.2f", time_ns(Tab::chain[f], s.x.data(), s.y.data(), z.data(), samples));
        std::printf("\n");
        std::fflush(stdout);
    }
}

// --- Mode cold ---------------------------------------------------------------------------------------------

template <class Fn2>
double per_call(Fn2 f, int count, int samples) {
    double best = 1e30;
    for (int s = 0; s < samples; ++s) {
        const auto t0 = std::chrono::steady_clock::now();
        f();
        const auto t1 = std::chrono::steady_clock::now();
        best = std::min(best, std::chrono::duration<double, std::nano>(t1 - t0).count() / count);
    }
    return best;
}

volatile double g_sink = 0;

void mode_cold(int samples, std::uint64_t seed) {
    std::printf("the exact cold path of the sum, ns per call (minimum of %d samples), points of four limbs, random signs\n", samples);
    std::printf("%-10s %10s %12s %12s %12s %12s %12s %12s %6s\n", "gap", "add_special", "qmul_special", "ssum 1 lane", "terms+init", "acc_quad",
                "4x acc_limb", "fast path", "words");
    for (int d : {0, 20, 60, 100, 200, 300, 600, 1000}) {
        Rng g{seed + std::uint64_t(d)};
        std::vector<T> xs, ys;
        for (int i = 0; i < kN; ++i) {
            const int k = g.range(-30, 30);
            xs.push_back(of_state(interval4(g, 1, (g.next() & 1) ? 1.0 : -1.0, k)));
            ys.push_back(of_state(interval4(g, 1, (g.next() & 1) ? 1.0 : -1.0, k - d)));
        }
        const int reps = 16;
        const double full = per_call(
            [&]() {
                kairn::upward::Scope scope;
                for (int r = 0; r < reps; ++r)
                    for (int i = 0; i < kN; ++i) {
                        const d4::R4 z = d4::add_special(xs[size_t(i)].r_, ys[size_t(i)].r_);
                        g_sink = d4::lane0(z.r0);
                    }
            },
            reps * kN, samples);
        // the product's exact path of one network (both lanes: the products of the quadruples as stored)
        const double prod = per_call(
            [&]() {
                kairn::upward::Scope scope;
                for (int r = 0; r < reps; ++r)
                    for (int i = 0; i < kN; ++i) {
                        const d4::R4 z = d4::qmul_special(xs[size_t(i)].r_, ys[size_t(i)].r_, xs[size_t(i)].r_, ys[size_t(i)].r_);
                        g_sink = d4::lane0(z.r0);
                    }
            },
            reps * kN, samples);
        const double one = per_call(
            [&]() {
                kairn::upward::Scope scope;
                for (int r = 0; r < reps; ++r)
                    for (int i = 0; i < kN; ++i) {
                        const d4::Q q = d4::ssum(d4::lane_of(xs[size_t(i)].r_, 0), d4::lane_of(ys[size_t(i)].r_, 0));
                        g_sink = q.a[0];
                    }
            },
            reps * kN, samples);
        long words = 0;
        bool counting = true;
        const double init = per_call(
            [&]() {
                kairn::upward::Scope scope;
                for (int r = 0; r < reps; ++r)
                    for (int i = 0; i < kN; ++i) {
                        const d4::Q x = d4::lane_of(xs[size_t(i)].r_, 0), y = d4::lane_of(ys[size_t(i)].r_, 0);
                        d4::Term t[8];
                        for (int j = 0; j < 4; ++j) {
                            d4::term_of(x.a[j], t[j]);
                            d4::term_of(y.a[j], t[4 + j]);
                        }
                        d4::Acc a;
                        d4::acc_init(a, t, 8);
                        g_sink = double(a.w[0]);
                        if (r == 0 && counting) words += a.nw;
                    }
                counting = false;   // the words counted in the first sample only
            },
            reps * kN, samples);
        // acc_quad alone: on accumulators prepared outside the timed part (the copy of the accumulator is
        // timed with it, and subtracted below by timing a copy alone).
        std::vector<d4::Acc> accs(kN);
        {
            kairn::upward::Scope scope;
            for (int i = 0; i < kN; ++i) {
                const d4::Q x = d4::lane_of(xs[size_t(i)].r_, 0), y = d4::lane_of(ys[size_t(i)].r_, 0);
                d4::Term t[8];
                for (int j = 0; j < 4; ++j) {
                    d4::term_of(x.a[j], t[j]);
                    d4::term_of(y.a[j], t[4 + j]);
                }
                d4::acc_init(accs[size_t(i)], t, 8);
            }
        }
        const double quad = per_call(
            [&]() {
                kairn::upward::Scope scope;
                for (int r = 0; r < reps; ++r)
                    for (int i = 0; i < kN; ++i) {
                        d4::Acc a = accs[size_t(i)];
                        const d4::Q q = d4::acc_quad(a);
                        g_sink = q.a[3];
                    }
            },
            reps * kN, samples);
        const double copy = per_call(
            [&]() {
                for (int r = 0; r < reps; ++r)
                    for (int i = 0; i < kN; ++i) {
                        d4::Acc a = accs[size_t(i)];
                        __asm__ __volatile__("" : : "r"(&a) : "memory");
                        g_sink = double(a.w[0]);
                    }
            },
            reps * kN, samples);
        double limb = 0;
        {
            // the first limb alone, four times: acc_limb's cost per limb (on the same accumulator state)
            limb = per_call(
                [&]() {
                    kairn::upward::Scope scope;
                    for (int r = 0; r < reps; ++r)
                        for (int i = 0; i < kN; ++i) {
                            d4::Acc a = accs[size_t(i)];
                            g_sink = d4::acc_limb(a);
                        }
                },
                reps * kN, samples) -
                copy;
        }
        std::vector<T> zz(kN);
        const double fast = time_ns(Tab::loop[NATIVE], xs.data(), ys.data(), zz.data(), samples);
        std::printf("%-10d %10.1f %12.1f %12.1f %12.1f %12.1f %12.1f %12.1f %6.1f\n", d, full, prod, one, init, quad - copy, 4 * limb, fast,
                    double(words) / kN);
        std::fflush(stdout);
    }
}

// --- Mode kernels ------------------------------------------------------------------------------------------
//
// The benchmark's kernels on operands of wider ranges of magnitudes: the determinant of coordinate
// differences on points (bench/x2_data.hpp's det3pt, the same expression) with coordinates +-(1 + r) 2^k,
// k in [-e, e]; Horner of degree 8 (the Chebyshev polynomial T8, as the benchmark) on narrow intervals
// (half-width 2^-80 of the center) around t with |t| = 2^[-kmax, -kmin]; and a Taylor polynomial of
// exp of degree 16 (coefficients 1/k! rounded up, points) on the same arguments. For each, the share of
// its sums that took the cold path (x4-studyc), and the time per evaluation of each form.
template <int F>
struct Ops {
    static KAIRN_FORCEINLINE T add(const T& a, const T& b) { return addf<F>(a, b); }
    static KAIRN_FORCEINLINE T sub(const T& a, const T& b) { return addf<F>(a, -b); }
};
template <class O>
KAIRN_FORCEINLINE T det3pt(const T* p) {   // p: 12 points' coordinates a, b, c, d
    const T adx = O::sub(p[0], p[9]), ady = O::sub(p[1], p[10]), adz = O::sub(p[2], p[11]);
    const T bdx = O::sub(p[3], p[9]), bdy = O::sub(p[4], p[10]), bdz = O::sub(p[5], p[11]);
    const T cdx = O::sub(p[6], p[9]), cdy = O::sub(p[7], p[10]), cdz = O::sub(p[8], p[11]);
    return O::add(O::add(adx * O::sub(bdy * cdz, bdz * cdy), bdx * O::sub(cdy * adz, cdz * ady)), cdx * O::sub(ady * bdz, adz * bdy));
}
template <class O>
KAIRN_FORCEINLINE T horner(const T* c, int deg, const T& x) {
    T p = c[deg];
    for (int k = deg - 1; k >= 0; --k) p = O::add(p * x, c[k]);
    return p;
}
constexpr int kKernels = 64;
template <int F>
[[gnu::noinline]] void det_of(const T* pts, T* z, int reps) {
    kairn::upward::Scope scope;
    for (int r = 0; r < reps; ++r) {
        for (int i = 0; i < kKernels; ++i) z[i] = det3pt<Ops<F>>(pts + 12 * i);
        __asm__ __volatile__("" ::: "memory");
    }
}
template <int F>
[[gnu::noinline]] void horner_of(const T* c, int deg, const T* xs, T* z, int reps) {
    kairn::upward::Scope scope;
    for (int r = 0; r < reps; ++r) {
        for (int i = 0; i < kKernels; ++i) z[i] = horner<Ops<F>>(c, deg, xs[i]);
        __asm__ __volatile__("" ::: "memory");
    }
}
void mode_kernels(int samples, std::uint64_t seed) {
    constexpr int kF[] = {NATIVE, TESTED, CASCADE4, WARM};
    using DetFn = void (*)(const T*, T*, int);
    using HorFn = void (*)(const T*, int, const T*, T*, int);
    const DetFn dets[] = {det_of<NATIVE>, det_of<TESTED>, det_of<CASCADE4>, det_of<WARM>};
    const HorFn hors[] = {horner_of<NATIVE>, horner_of<TESTED>, horner_of<CASCADE4>, horner_of<WARM>};
    std::vector<T> z(kKernels);
    auto best_of = [&](auto&& run) {
        run(2);
        double best = 1e30;
        for (int s = 0; s < samples; ++s) {
            const auto t0 = std::chrono::steady_clock::now();
            run(16);
            const auto t1 = std::chrono::steady_clock::now();
            best = std::min(best, std::chrono::duration<double, std::nano>(t1 - t0).count() / (16.0 * kKernels));
        }
        return best;
    };
    std::printf("ns per evaluation (minimum of %d samples); cold: the share of the sums of the form tested (the type's until 2026-11-28) that took the cold path\n", samples);
    std::printf("%-44s %8s", "kernel", "cold");
    for (int f : kF) std::printf(" %10s", kForm[f]);
    std::printf("\n");
    Rng g{seed};
    {   // half a second of work first
        std::vector<T> pts(12 * kKernels, T(1.0));
        const auto t0 = std::chrono::steady_clock::now();
        while (std::chrono::steady_clock::now() - t0 < std::chrono::milliseconds(500)) dets[0](pts.data(), z.data(), 4);
    }
    for (int e : {8, 20, 30, 60}) {
        std::vector<T> pts;
        for (int i = 0; i < 12 * kKernels; ++i) pts.push_back(T(((g.next() & 1) ? 1.0 : -1.0) * std::ldexp(1.0 + g.unit(), g.range(-e, e))));
        const long c0 = cold_now();
        dets[1](pts.data(), z.data(), 1);
        const double share = 100.0 * double(cold_now() - c0) / (14.0 * kKernels);
        char name[64];
        std::snprintf(name, sizeof name, "det3pt, coordinates 2^[-%d, %d]", e, e);
        std::printf("%-44s %7.2f%%", name, share);
        for (std::size_t f = 0; f < sizeof kF / sizeof kF[0]; ++f) std::printf(" %10.1f", best_of([&](int reps) { dets[f](pts.data(), z.data(), reps); }));
        std::printf("\n");
        std::fflush(stdout);
    }
    const double t8[9] = {1, 0, -32, 0, 160, 0, -256, 0, 128};
    std::vector<T> ct8, cexp;
    for (double c : t8) ct8.push_back(T(c));
    {
        kairn::upward::Scope scope;   // 1/k! rounded up, as points of the type (one limb)
        double f = 1;
        for (int k = 0; k <= 16; ++k) {
            cexp.push_back(T(1.0 / f));
            f *= k + 1;
        }
    }
    for (int poly = 0; poly < 2; ++poly)
        for (auto [kmin, kmax] : {std::pair<int, int>{0, 1}, {10, 20}, {30, 40}, {50, 60}, {80, 100}}) {
            std::vector<T> xs;
            for (int i = 0; i < kKernels; ++i) {
                const double t = ((g.next() & 1) ? 1.0 : -1.0) * std::ldexp(1.0 + g.unit(), -g.range(kmin, kmax));
                const double w = std::fabs(t) * std::ldexp(0.5 + 0.5 * g.unit(), -80);
                Exact lo, hi;
                lo.add(t);
                lo.sub(w);
                hi.add(t);
                hi.add(w);
                xs.push_back(of_state(make(lo, hi)));
            }
            const std::vector<T>& c = poly ? cexp : ct8;
            const int deg = poly ? 16 : 8;
            const long c0 = cold_now();
            hors[1](c.data(), deg, xs.data(), z.data(), 1);
            const double share = 100.0 * double(cold_now() - c0) / (double(deg) * kKernels);
            char name[80];
            std::snprintf(name, sizeof name, "%s, |x| in 2^[-%d, -%d]", poly ? "Taylor exp deg 16" : "Horner T8", kmax, kmin);
            std::printf("%-44s %7.2f%%", name, share);
            for (std::size_t f = 0; f < sizeof kF / sizeof kF[0]; ++f)
                std::printf(" %10.1f", best_of([&](int reps) { hors[f](c.data(), deg, xs.data(), z.data(), reps); }));
            std::printf("\n");
            std::fflush(stdout);
        }
}

// --- Mode arrays -------------------------------------------------------------------------------------------
//
// The type's functions on arrays (upward4_arrays.hpp), add and sub, ns per element on 256 elements, on
// operand sets of mode time.
template <int F>
[[gnu::noinline]] void arr_of(const u4::View<double>& z, const u4::View<const double>& x, const u4::View<const double>& y, int reps) {
    for (int r = 0; r < reps; ++r) {
        if constexpr (F == 0) u4::add(z, x, y);
        else u4::sub(z, x, y);
        __asm__ __volatile__("" ::: "memory");
    }
}
void mode_arrays(int samples, std::uint64_t seed) {
    Rng g{seed};
    std::vector<Set> sets;
    {
        Set s{"benchmark's (2 limbs, 2^-80, 2^+-8)", {}, {}};
        for (int i = 0; i < kN; ++i) {
            s.x.push_back(of_state(bench_like(g)));
            s.y.push_back(of_state(bench_like(g)));
        }
        sets.push_back(s);
    }
    sets.push_back(spread_set("any kind, 2^+-60", g, 60));
    sets.push_back(spread_set("any kind, 2^+-300", g, 300));
    sets.push_back(gap_set("gap 60", g, 60, 60, {0, 1, 2, 3, 4}));
    std::vector<double> buf(24 * kN);
    auto view = [&](int k) {
        u4::View<double> v;
        for (int i = 0; i < 4; ++i) {
            v.u[i] = &buf[size_t((8 * k + i) * kN)];
            v.n[i] = &buf[size_t((8 * k + 4 + i) * kN)];
        }
        v.size = kN;
        return v;
    };
    auto cview = [](const u4::View<double>& v) {
        u4::View<const double> c;
        for (int i = 0; i < 4; ++i) c.u[i] = v.u[i], c.n[i] = v.n[i];
        c.size = v.size;
        return c;
    };
    const u4::View<double> vx = view(0), vy = view(1), vz = view(2);
    using AFn = void (*)(const u4::View<double>&, const u4::View<const double>&, const u4::View<const double>&, int);
    const AFn fns[2] = {arr_of<0>, arr_of<1>};
    std::printf("functions on arrays, ns per element (256 elements, minimum of %d samples)\n%-38s %12s %12s\n", samples, "operands", "add", "sub");
    bool warmed = false;
    for (const Set& s : sets) {
        for (int i = 0; i < kN; ++i) {
            double p[8], q[8];
            s.x[size_t(i)].to_limbs(p);
            s.y[size_t(i)].to_limbs(q);
            for (int k = 0; k < 4; ++k) {
                vx.u[k][i] = p[2 * k], vx.n[k][i] = p[2 * k + 1];
                vy.u[k][i] = q[2 * k], vy.n[k][i] = q[2 * k + 1];
            }
        }
        if (!warmed) {   // half a second of work first
            const auto t0 = std::chrono::steady_clock::now();
            while (std::chrono::steady_clock::now() - t0 < std::chrono::milliseconds(500)) fns[0](vz, cview(vx), cview(vy), 16);
            warmed = true;
        }
        std::printf("%-38s", s.name.c_str());
        for (const AFn fn : fns) {
            fn(vz, cview(vx), cview(vy), 4);
            double best = 1e30;
            for (int k = 0; k < samples; ++k) {
                const auto t0 = std::chrono::steady_clock::now();
                fn(vz, cview(vx), cview(vy), 64);
                const auto t1 = std::chrono::steady_clock::now();
                best = std::min(best, std::chrono::duration<double, std::nano>(t1 - t0).count() / (64.0 * kN));
            }
            std::printf(" %12.2f", best);
        }
        std::printf("\n");
        std::fflush(stdout);
    }
}

// --- Mode width --------------------------------------------------------------------------------------------
//
// width(x) (and radius, width * 0.5) of intervals of half-width 2^-k of their center, k from 1 to 200:
// the share that takes the sum's exact cold path (x4-studyc), and the time per call (x4-study-LEVEL).
[[gnu::noinline]] double widths_of(const T* x, int n, int reps) {
    kairn::upward::Scope scope;
    double acc = 0;
    for (int r = 0; r < reps; ++r)
        for (int i = 0; i < n; ++i) acc = std::max(acc, u4::width(x[i]));
    return acc;
}
void mode_width(int samples, std::uint64_t seed) {
    Rng g{seed};
    std::printf("width(x) of intervals [c - w, c + w], w = 2^-k |c| (four-limb centers at 2^[-30, 30]): cold share, ns per call\n");
    std::printf("%6s %10s %10s\n", "k", "cold", "ns");
    {   // half a second of work first
        std::vector<T> warm(kN, T(1.0, 2.0));
        const auto t0 = std::chrono::steady_clock::now();
        while (std::chrono::steady_clock::now() - t0 < std::chrono::milliseconds(500)) g_sink = widths_of(warm.data(), kN, 16);
    }
    for (int k : {1, 10, 20, 30, 40, 45, 47, 48, 49, 50, 60, 80, 100, 150, 200}) {
        std::vector<T> xs;
        for (int i = 0; i < kN; ++i) {
            const Q4 c = number4(g, (g.next() & 1) ? 1.0 : -1.0, g.range(-30, 30), g.range(0, 4));
            const Exact cv = val(c);
            const double w = std::fabs(c.a[0]) * std::ldexp(0.5 + 0.5 * g.unit(), -k);
            Exact lo = cv, hi = cv;
            lo.sub(w);
            hi.add(w);
            xs.push_back(of_state(make(lo, hi)));
        }
        const long c0 = cold_now();
        g_sink = widths_of(xs.data(), kN, 1);
        const double share = 100.0 * double(cold_now() - c0) / kN;
        double best = 1e30;
        for (int s = 0; s < samples; ++s) {
            const auto t0 = std::chrono::steady_clock::now();
            g_sink = widths_of(xs.data(), kN, 16);
            const auto t1 = std::chrono::steady_clock::now();
            best = std::min(best, std::chrono::duration<double, std::nano>(t1 - t0).count() / (16.0 * kN));
        }
        std::printf("%6d %9.2f%% %10.1f\n", k, share, best);
        std::fflush(stdout);
    }
}

}  // namespace

int main(int argc, char** argv) {
    const std::string mode = argc > 1 ? argv[1] : "time";
    const long n = argc > 2 ? std::atol(argv[2]) : 0;
    const std::uint64_t seed = argc > 3 ? std::strtoull(argv[3], nullptr, 0) : 20261128u;
    std::printf("x4-study %s: form %d (1 SSE, 2 NEON, 3 numbers), AVX2 %d, flags: %s\n", mode.c_str(), KAIRN_UPWARD2_FORM, KAIRN_UPWARD2_AVX2,
#ifdef X4_FLAGS
                X4_FLAGS
#else
                "?"
#endif
    );
    if (mode == "gaps") mode_gaps(n ? n : 100000, seed);
    else if (mode == "time") mode_time(n ? int(n) : 31, seed);
    else if (mode == "cold") mode_cold(n ? int(n) : 15, seed);
    else if (mode == "kernels") mode_kernels(n ? int(n) : 15, seed);
    else if (mode == "arrays") mode_arrays(n ? int(n) : 31, seed);
    else if (mode == "width") mode_width(n ? int(n) : 15, seed);
    else std::printf("unknown mode %s\n", mode.c_str());
    return 0;
}
