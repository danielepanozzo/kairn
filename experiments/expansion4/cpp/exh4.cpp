// Exhaustive and sampled runs of the four-limb networks of nets4.hpp on small formats, rounding to
// nearest (emu.hpp). EXPERIMENT (experiments/expansion4/README.md).
//
// For every case: the result's invariant (z_i = RN(z_i + z_(i+1)), i = 0, 1, 2) and the error
// |z - v| (v the exact sum or product of the operands' values) as a ratio to u^4 |v| (u = 2^-p).
// Reported: the number of cases, of results not normalized, of errors above the published
// leading-order bound (8 u^4 |v| for the sum, 256 u^4 |v| for the product; none is published for the
// square: 256 is used), the largest ratio with its case, and the simplest failing case of each kind
// (fewest nonzero limbs, then smallest exponent span).
//
//   exh4 win  OP p G lo   [threads [stride]]   every pair in the window model (below)
//   exh4 fmt  OP p emin lo hi [threads [stride]] every pair of normalized expansions of the format
//                                               fp:p:emin (gradual underflow), heads 0 or of magnitude
//                                               in [2^lo, 2^hi), the first head positive
//   exh4 rand OP p G lo count seed [threads]    random cases in the window model, gaps up to G
//   exh4 lines OP p G lo count seed             random window cases as completed lines of the oracle's
//                                               protocol (format fp:p:emin:200), for a cross-check
//   exh4 gates OP p G lo [threads [stride]]     the window model, instrumented: for each Fast2Sum gate the
//                                               cases where |b| > |a| (a != 0), also e_b > e_a, and where it
//                                               is not exact; for each sum whose error is dropped, the
//                                               largest error over u^4 |v| and the largest |a + b|/|v|
//   exh4 count p G lo                           the numbers of expansions of the window model
//
// OP: add (add44), mul (mul44, form 1), mulf (mul44, form 2: the FMA chain), sqr (sqr4; one operand).
//
// The window model: no underflow (the format's emin is far below every rounding, which is checked);
// x0 in [1, 2) and positive (no loss: the networks commute with scaling by powers of two and with a
// change of the sign of every input); for the sum, y0 = 0 or |y0| in [2^lo, 2) with |y0| <= x0 (the
// sum is symmetric in x and y), for the products y0 in [1, 2) positive (each operand scaled and signed
// apart); each later limb zero, or of exponent within G binades below the greatest allowed (|x_i| <=
// ulp(x_(i-1))/2), every significand and sign that keeps the invariant. The window is the only
// restriction: gaps above G are not seen.
#include "emu.hpp"
#include "nets4.hpp"

#include <array>
#include <atomic>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <mutex>
#include <random>
#include <string>
#include <thread>
#include <vector>

using namespace e4emu;
using E = std::array<I, 4>;

// --- the instrumented runs (mode gates): every Fast2Sum and every dropped sum, by its position ----
// For each Fast2Sum gate k: how often its operands meet |b| <= |a| (or a = 0), how often only the
// weaker exponent condition e_b <= e_a, and how often it is not exact (s + e != a + b). For each sum
// whose error is dropped: the largest |a + b - RN(a + b)| / (u^4 |v|) and the largest |a + b| / |v|.
struct TOps : Ops {};
constexpr int MAXG = 32;
struct GateStats {
    unsigned long long fs_calls[MAXG] = {}, fs_not_ordered[MAXG] = {}, fs_not_expo[MAXG] = {}, fs_inexact[MAXG] = {};
    unsigned long long pl_calls[MAXG] = {};
    long double pl_err[MAXG] = {}, pl_mag[MAXG] = {};
    void merge(const GateStats& o) {
        for (int k = 0; k < MAXG; ++k) {
            fs_calls[k] += o.fs_calls[k];
            fs_not_ordered[k] += o.fs_not_ordered[k];
            fs_not_expo[k] += o.fs_not_expo[k];
            fs_inexact[k] += o.fs_inexact[k];
            pl_calls[k] += o.pl_calls[k];
            pl_err[k] = std::max(pl_err[k], o.pl_err[k]);
            pl_mag[k] = std::max(pl_mag[k], o.pl_mag[k]);
        }
    }
};
inline thread_local GateStats* gstats = nullptr;
inline thread_local int fs_k = 0, pl_k = 0;
inline thread_local I cur_v = 0;
namespace e4 {
template <>
inline void fast_two_sum<TOps, I>(const TOps& o, I a, I b, I& s, I& e) {
    const I a0 = a, b0 = b;
    s = o.add(a, b);
    const I z = o.sub(s, a);
    e = o.sub(b, z);
    GateStats& g = *gstats;
    const int k = fs_k++;
    ++g.fs_calls[k];
    if (!(absI(b0) <= absI(a0) || a0 == 0)) {
        ++g.fs_not_ordered[k];
        if (b0 != 0 && msb(absI(b0)) > msb(absI(a0))) ++g.fs_not_expo[k];
    }
    if (s + e != a0 + b0) ++g.fs_inexact[k];
}
template <>
inline I plain<TOps, I>(const TOps& o, I a, I b) {
    const I r = o.add(a, b);
    GateStats& g = *gstats;
    const int k = pl_k++;
    ++g.pl_calls[k];
    if (cur_v != 0) {
        const long double av = (long double)absI(cur_v);
        g.pl_err[k] = std::max(g.pl_err[k], std::ldexp((long double)absI(a + b - r) / av, 4 * F.p));
        g.pl_mag[k] = std::max(g.pl_mag[k], (long double)absI(a + b) / av);
    }
    return r;
}
}  // namespace e4

enum class Op { add, mul, mulf, sqr };
static Op OPK;
static bool is_mul() { return OPK != Op::add; }
static double published() { return OPK == Op::add ? 8.0 : 256.0; }

static void run_op(const E& x, const E& y, E& z) {
    Ops o;
    switch (OPK) {
        case Op::add: e4::add44(o, x.data(), y.data(), z.data()); break;
        case Op::mul: e4::mul44<false>(o, x.data(), y.data(), z.data()); break;
        case Op::mulf: e4::mul44<true>(o, x.data(), y.data(), z.data()); break;
        case Op::sqr: e4::sqr4(o, x.data(), z.data()); break;
    }
}
static I exact(const E& x, const E& y) {
    if (OPK == Op::add) return x[0] + x[1] + x[2] + x[3] + y[0] + y[1] + y[2] + y[3];
    const E& b = OPK == Op::sqr ? x : y;
    I s = 0;
    for (int i = 0; i < 4; ++i)
        for (int j = 0; j < 4; ++j) s += Ops::exact_prod(x[i], b[j]);
    return s;
}

static int expo(I a) { return msb(absI(a)) + F.U; }
static long double ld(I a) {   // the value of a count, as a long double
    return std::ldexp((long double)a, F.U);
}
static std::string show(I a) {
    if (a == 0) return "0";
    char b[64];
    std::snprintf(b, sizeof b, "%.20Lg", ld(a));
    return b;
}
static std::string hexv(I a) {   // C99 hexadecimal literal of the exact value
    if (a == 0) return "0x0p+0";
    const I m = absI(a);
    const int e = msb(m);
    // significand of at most p bits: shift the count so that it is m' 2^k with m' odd
    int tz = 0;
    while (((m >> tz) & 1) == 0) ++tz;
    const unsigned long long sig = (unsigned long long)(m >> tz);
    const int bits = e - tz + 1;   // <= p <= 53
    // value = sig * 2^(tz + U); as 1.f * 2^(top)
    const int top = e + F.U;
    const unsigned long long frac = (sig - (1ull << (bits - 1))) << (52 - (bits - 1));
    char b[64];
    std::snprintf(b, sizeof b, "%s0x1.%013llxp%+d", a < 0 ? "-" : "", frac, top);
    return b;
}
static std::string show_e(const E& x) {
    std::string s;
    for (int i = 0; i < 4; ++i) s += (i ? " " : "") + show(x[i]);
    return s;
}

// --- enumeration ------------------------------------------------------------------------------------

static int G = 1, LO = -10, HI = 1;
static bool FMT_MODE = false;
static std::vector<I> fmt_numbers;   // nonnegative numbers of the format below 2^HI (format mode)

// the numbers of the format of magnitude in [2^e, 2^(e+1)), positive
static void binade(int e, std::vector<I>& out) {
    const int q = std::max(e - F.p + 1, F.emin);
    if (e < F.emin + F.p - 1) return;   // subnormal binades are listed by the caller
    for (I m = (I)1 << (F.p - 1); m < ((I)1 << F.p); ++m) out.push_back(m * pow2(q));
}
static void tails_of(I a, std::vector<I>& out) {
    out.clear();
    out.push_back(0);
    if (a == 0) return;
    const int ea = expo(a);
    if (!FMT_MODE) {
        std::vector<I> pos;
        for (int e = ea - F.p - G; e <= ea - F.p; ++e) binade(e, pos);
        for (I t : pos)
            for (int s = 0; s < 2; ++s) {
                const I v = s ? -t : t;
                if (rn(a + v) == a) out.push_back(v);
            }
    } else {
        const I lim = pow2(ea - F.p + 1);   // ulp(a) bounds every admissible tail
        for (I t : fmt_numbers) {
            if (t == 0) continue;
            if (t > lim) break;
            for (int s = 0; s < 2; ++s) {
                const I v = s ? -t : t;
                if (rn(a + v) == a) out.push_back(v);
            }
        }
    }
}
static void expansions_from(const std::vector<I>& heads, std::vector<E>& out) {
    std::vector<I> t1, t2, t3;
    for (I h : heads) {
        if (h == 0) {
            out.push_back(E{0, 0, 0, 0});
            continue;
        }
        tails_of(h, t1);
        for (I a : t1) {
            if (a == 0) {
                out.push_back(E{h, 0, 0, 0});
                continue;
            }
            tails_of(a, t2);
            for (I b : t2) {
                if (b == 0) {
                    out.push_back(E{h, a, 0, 0});
                    continue;
                }
                tails_of(b, t3);
                for (I c : t3) out.push_back(E{h, a, b, c});
            }
        }
    }
}

// --- statistics ---------------------------------------------------------------------------------------

struct Case {
    E x{}, y{}, z{};
    int nnz = 99, span = 1 << 20;
    bool set = false;
};
static int complexity_nnz(const E& x, const E& y) {
    int n = 0;
    for (int i = 0; i < 4; ++i) n += (x[i] != 0) + (y[i] != 0);
    return n;
}
static int complexity_span(const E& x, const E& y) {
    int lo = 1 << 20, hi = -(1 << 20);
    for (int i = 0; i < 4; ++i)
        for (I v : {x[i], y[i]})
            if (v != 0) {
                lo = std::min(lo, expo(v));
                hi = std::max(hi, expo(v));
            }
    return hi - lo;
}
static void keep_simplest(Case& c, const E& x, const E& y, const E& z) {
    const int n = complexity_nnz(x, y), s = complexity_span(x, y);
    if (!c.set || n < c.nnz || (n == c.nnz && s < c.span)) c = Case{x, y, z, n, s, true};
}
struct Stats {
    unsigned long long cases = 0, notnorm = 0, above = 0, zero_v_nonzero_z = 0, underflow = 0;
    long double worst = 0;
    Case worst_case, first_notnorm, first_above;
    unsigned long long hist[8] = {};   // ratio > 0.5, 1, 2, 4, 8, 16, 64, 256
    void merge(const Stats& o) {
        cases += o.cases;
        notnorm += o.notnorm;
        above += o.above;
        zero_v_nonzero_z += o.zero_v_nonzero_z;
        underflow += o.underflow;
        for (int i = 0; i < 8; ++i) hist[i] += o.hist[i];
        if (o.worst > worst || !worst_case.set) {
            if (o.worst_case.set && (o.worst > worst || !worst_case.set)) {
                worst = o.worst;
                worst_case = o.worst_case;
            }
        }
        if (o.first_notnorm.set) keep_simplest(first_notnorm, o.first_notnorm.x, o.first_notnorm.y, o.first_notnorm.z);
        if (o.first_above.set) keep_simplest(first_above, o.first_above.x, o.first_above.y, o.first_above.z);
    }
};

static void judge(const E& x, const E& y, Stats& st) {
    E z;
    track_min = 0;
    run_op(x, y, z);
    ++st.cases;
    if (!FMT_MODE && track_min != 0 && track_min < pow2(F.emin + F.p)) ++st.underflow;
    if (!normalized(z.data(), 4)) {
        ++st.notnorm;
        keep_simplest(st.first_notnorm, x, y, z);
    }
    const I v = exact(x, y);
    const I zv = z[0] + z[1] + z[2] + z[3];
    const I err = absI(zv - v);
    if (v == 0) {
        if (err != 0) {
            ++st.zero_v_nonzero_z;
            keep_simplest(st.first_above, x, y, z);
        }
        return;
    }
    const long double r = std::ldexp((long double)err / (long double)absI(v), 4 * F.p);
    static const double th[8] = {0.5, 1, 2, 4, 8, 16, 64, 256};
    for (int i = 0; i < 8; ++i) st.hist[i] += r > th[i];
    if (r > st.worst || !st.worst_case.set) {
        st.worst = r;
        st.worst_case = Case{x, y, z, 0, 0, true};
    }
    // exact test of err > c u^4 |v| with c = 2^k: err 2^(4p) > 2^k |v|
    bool above = false;
    if (err != 0) {
        const int k = OPK == Op::add ? 3 : 8, sh = 4 * F.p - k;
        const I av = absI(v);
        if (sh >= 0) above = msb(err) + sh >= 125 || (err << sh) > av;
        else above = msb(av) - sh < 125 && err > (av << -sh);
    }
    if (above) {
        ++st.above;
        keep_simplest(st.first_above, x, y, z);
    }
}

static void print_case(const char* what, const Case& c) {
    if (!c.set) return;
    std::printf("%s:\n  x = %s\n", what, show_e(c.x).c_str());
    if (OPK != Op::sqr) std::printf("  y = %s\n", show_e(c.y).c_str());
    const I v = exact(c.x, c.y), zv = c.z[0] + c.z[1] + c.z[2] + c.z[3];
    std::printf("  z = %s\n  normalized(z) = %d, |z - v|/(u^4 |v|) = %.6Lg\n", show_e(c.z).c_str(),
                (int)normalized(c.z.data(), 4),
                v == 0 ? (long double)INFINITY
                       : std::ldexp((long double)absI(zv - v) / (long double)absI(v), 4 * F.p));
}
static void report(const Stats& st) {
    std::printf("cases %llu not-normalized %llu above-published(%g u^4|v|) %llu v=0,z!=0 %llu",
                st.cases, st.notnorm, published(), st.above, st.zero_v_nonzero_z);
    if (!FMT_MODE) std::printf(" rounded-below-normal %llu", st.underflow);
    std::printf("\nmax |z - v|/(u^4 |v|) = %.6Lg\n", st.worst);
    std::printf("ratio histogram: >0.5 %llu, >1 %llu, >2 %llu, >4 %llu, >8 %llu, >16 %llu, >64 %llu, >256 %llu\n",
                st.hist[0], st.hist[1], st.hist[2], st.hist[3], st.hist[4], st.hist[5], st.hist[6], st.hist[7]);
    print_case("worst case", st.worst_case);
    print_case("simplest not-normalized case", st.first_notnorm);
    print_case("simplest case above the published bound", st.first_above);
}

static Op parse_op(const char* s) {
    if (!std::strcmp(s, "add")) return Op::add;
    if (!std::strcmp(s, "mul")) return Op::mul;
    if (!std::strcmp(s, "mulf")) return Op::mulf;
    if (!std::strcmp(s, "sqr")) return Op::sqr;
    std::fprintf(stderr, "unknown OP %s\n", s);
    std::exit(2);
}

// the heads: x0 in [1, 2) (window) or in [2^lo, 2^hi) (format), positive
static void heads_x(std::vector<I>& h) {
    if (!FMT_MODE) binade(0, h);
    else
        for (int e = LO; e < HI; ++e) binade(e, h);
}
static void heads_y(std::vector<I>& h) {
    std::vector<I> pos;
    if (!FMT_MODE) {
        if (is_mul()) {
            binade(0, h);
            return;
        }
        for (int e = LO; e <= 0; ++e) binade(e, pos);
    } else
        for (int e = LO; e < HI; ++e) binade(e, pos);
    h.push_back(0);
    for (I v : pos) {
        h.push_back(v);
        h.push_back(-v);
    }
}

static void set_format_window(int p) {
    F.p = p;
    // products need U = 2 emin with every magnitude below 2^126 units; sums only U <= emin
    if (OPK == Op::add) {
        F.emin = -122;
        F.U = -122;
    } else {
        F.emin = -61;
        F.U = -122;
    }
}

static void run_pairs(std::vector<E>& X, std::vector<E>& Y, int threads, int stride) {
    std::printf("expansions: %zu first operands%s, %zu second operands\n", X.size(),
                stride > 1 ? " (every stride-th)" : "", Y.size());
    std::atomic<size_t> next{0};
    std::mutex mu;
    Stats all;
    auto work = [&] {
        Stats st;
        for (;;) {
            const size_t i = next.fetch_add(1) * stride;
            if (i >= X.size()) break;
            const E& x = X[i];
            if (OPK == Op::sqr) {
                judge(x, x, st);
                continue;
            }
            for (const E& y : Y) {
                if (OPK == Op::add && !FMT_MODE && absI(y[0]) > x[0]) continue;
                judge(x, y, st);
            }
        }
        std::lock_guard<std::mutex> g(mu);
        all.merge(st);
    };
    std::vector<std::thread> ts;
    for (int t = 0; t < threads; ++t) ts.emplace_back(work);
    for (auto& t : ts) t.join();
    report(all);
}

static void run_gates(std::vector<E>& X, std::vector<E>& Y, int threads, int stride) {
    std::printf("expansions: %zu first operands%s, %zu second operands\n", X.size(),
                stride > 1 ? " (every stride-th)" : "", Y.size());
    std::atomic<size_t> next{0};
    std::mutex mu;
    GateStats all;
    unsigned long long cases = 0;
    auto work = [&] {
        GateStats st;
        unsigned long long n = 0;
        gstats = &st;
        TOps o;
        for (;;) {
            const size_t i = next.fetch_add(1) * stride;
            if (i >= X.size()) break;
            const E& x = X[i];
            auto one = [&](const E& y) {
                E z;
                cur_v = exact(x, y);
                fs_k = pl_k = 0;
                switch (OPK) {
                    case Op::add: e4::add44(o, x.data(), y.data(), z.data()); break;
                    case Op::mul: e4::mul44<false>(o, x.data(), y.data(), z.data()); break;
                    case Op::mulf: e4::mul44<true>(o, x.data(), y.data(), z.data()); break;
                    case Op::sqr: e4::sqr4(o, x.data(), z.data()); break;
                }
                ++n;
            };
            if (OPK == Op::sqr) {
                one(x);
                continue;
            }
            for (const E& y : Y) {
                if (OPK == Op::add && absI(y[0]) > x[0]) continue;
                one(y);
            }
        }
        std::lock_guard<std::mutex> g(mu);
        all.merge(st);
        cases += n;
    };
    std::vector<std::thread> ts;
    for (int t = 0; t < threads; ++t) ts.emplace_back(work);
    for (auto& t : ts) t.join();
    std::printf("cases %llu\n", cases);
    std::printf("Fast2Sum gates, in the order of the network: calls, |b| > |a| with a != 0, also e_b > e_a, not exact\n");
    for (int k = 0; k < MAXG && all.fs_calls[k]; ++k)
        std::printf("  fs%-3d %llu %llu %llu %llu\n", k + 1, all.fs_calls[k], all.fs_not_ordered[k], all.fs_not_expo[k],
                    all.fs_inexact[k]);
    std::printf("sums whose error is dropped: max |a + b - RN(a + b)|/(u^4 |v|), max |a + b|/|v|\n");
    long double tot = 0;
    for (int k = 0; k < MAXG && all.pl_calls[k]; ++k) {
        std::printf("  pl%-3d %.6Lg %.6Lg\n", k + 1, all.pl_err[k], all.pl_mag[k]);
        tot += all.pl_err[k];
    }
    std::printf("  sum of the maxima %.6Lg\n", tot);
}

// --- random window cases ------------------------------------------------------------------------------

struct Rng {
    std::mt19937_64 g;
    explicit Rng(unsigned long long s) : g(s) {}
    unsigned long long u64() { return g(); }
    int below(int n) { return (int)(g() % (unsigned long long)n); }
    bool coin(int num, int den) { return below(den) < num; }
};
static I rand_sig(Rng& r) {   // a significand in [2^(p-1), 2^p), biased to the extremes
    const I lo = (I)1 << (F.p - 1), hi = ((I)1 << F.p) - 1;
    switch (r.below(6)) {
        case 0: return lo;
        case 1: return hi;
        case 2: return lo + 1;
        case 3: return hi - 1 > lo ? hi - 1 : lo;
        default: return lo + (I)(r.u64() % (unsigned long long)(hi - lo + 1));
    }
}
static I rand_number(Rng& r, int e) {   // a number of exponent e, random sign
    const I v = rand_sig(r) * pow2(e - F.p + 1);
    return r.coin(1, 2) ? -v : v;
}
static bool rand_tail(Rng& r, I a, I& t, int gmax) {
    if (r.coin(1, 12)) {
        t = 0;
        return true;
    }
    const int ea = expo(a);
    for (int tries = 0; tries < 50; ++tries) {
        const int gap = r.coin(1, 2) ? 0 : r.below(gmax + 1);
        const int e = ea - F.p - gap;
        if (e < F.emin + F.p + 2) return false;
        // half the time a power of two at the top of the window (the ties of the invariant)
        I v = (gap == 0 && r.coin(1, 3)) ? pow2(e) : rand_number(r, e);
        if (v > 0 && r.coin(1, 2)) v = -v;
        if (rn(a + v) == a) {
            t = v;
            return true;
        }
    }
    return false;
}
static bool rand_expansion(Rng& r, I head, E& x, int gmax) {
    x = E{head, 0, 0, 0};
    if (head == 0) return true;
    for (int i = 1; i < 4; ++i) {
        if (!rand_tail(r, x[i - 1], x[i], gmax)) return false;
        if (x[i] == 0) break;
    }
    return true;
}
static bool rand_pair(Rng& r, E& x, E& y) {
    const I x0 = rand_sig(r) * pow2(1 - F.p);   // [1, 2)
    if (!rand_expansion(r, x0, x, G)) return false;
    if (OPK == Op::sqr) {
        y = x;
        return true;
    }
    I y0;
    if (is_mul()) y0 = rand_sig(r) * pow2(1 - F.p);
    else {
        const int kind = r.below(4);
        if (kind == 0) {
            // cancellation: y0 = -x0 up to a few units of the last place, or -x0 exactly
            const I ulp = pow2(1 - F.p);
            y0 = -x0 + (I)(r.below(7) - 3) * ulp;
            if (absI(y0) > x0 || y0 == 0) y0 = -x0;
        } else if (kind == 1) {
            y0 = 0;
        } else {
            const int e = -r.below(-LO + 1);
            y0 = rand_number(r, e);
            if (absI(y0) > x0) y0 = -x0;
        }
    }
    if (!rand_expansion(r, y0, y, G)) return false;
    if (!is_mul() && y0 != 0 && r.coin(1, 3)) {
        // the tails of y cancel those of x too, where they are admissible
        for (int i = 1; i < 4; ++i) {
            E t = y;
            t[i] = -x[i];
            for (int j = i + 1; j < 4; ++j) t[j] = 0;
            if (normalized(t.data(), 4)) y = t;
            else break;
        }
    }
    return true;
}

int main(int argc, char** argv) {
    if (argc < 2) {
        std::fprintf(stderr, "see the comment at the top of exh4.cpp\n");
        return 2;
    }
    const std::string mode = argv[1];
    if (mode == "count") {
        OPK = Op::add;
        set_format_window(std::atoi(argv[2]));
        G = std::atoi(argv[3]);
        LO = std::atoi(argv[4]);
        std::vector<I> hx, hy;
        heads_x(hx);
        heads_y(hy);
        std::vector<E> X, Y;
        expansions_from(hx, X);
        expansions_from(hy, Y);
        std::printf("p %d G %d lo %d: %zu expansions with x0 in [1, 2), %zu with y0 = 0 or |y0| in [2^lo, 2)\n",
                    F.p, G, LO, X.size(), Y.size());
        return 0;
    }
    OPK = parse_op(argv[2]);
    if (mode == "win") {
        set_format_window(std::atoi(argv[3]));
        G = std::atoi(argv[4]);
        LO = std::atoi(argv[5]);
        const int threads = argc > 6 ? std::atoi(argv[6]) : 4;
        const int stride = argc > 7 ? std::atoi(argv[7]) : 1;
        std::printf("mode win op %s p %d G %d lo %d (emin %d)\n", argv[2], F.p, G, LO, F.emin);
        std::vector<I> hx, hy;
        heads_x(hx);
        heads_y(hy);
        std::vector<E> X, Y;
        expansions_from(hx, X);
        if (OPK != Op::sqr) expansions_from(hy, Y);
        run_pairs(X, Y, threads, stride);
    } else if (mode == "gates") {
        set_format_window(std::atoi(argv[3]));
        G = std::atoi(argv[4]);
        LO = std::atoi(argv[5]);
        const int threads = argc > 6 ? std::atoi(argv[6]) : 4;
        const int stride = argc > 7 ? std::atoi(argv[7]) : 1;
        std::printf("mode gates op %s p %d G %d lo %d (emin %d)\n", argv[2], F.p, G, LO, F.emin);
        std::vector<I> hx, hy;
        heads_x(hx);
        heads_y(hy);
        std::vector<E> X, Y;
        expansions_from(hx, X);
        if (OPK != Op::sqr) expansions_from(hy, Y);
        run_gates(X, Y, threads, stride);
    } else if (mode == "fmt") {
        FMT_MODE = true;
        F.p = std::atoi(argv[3]);
        F.emin = std::atoi(argv[4]);
        F.U = 2 * F.emin;
        LO = std::atoi(argv[5]);
        HI = std::atoi(argv[6]);
        const int threads = argc > 7 ? std::atoi(argv[7]) : 4;
        const int stride = argc > 8 ? std::atoi(argv[8]) : 1;
        std::printf("mode fmt op %s format fp:%d:%d (gradual underflow) heads in [2^%d, 2^%d)\n", argv[2], F.p,
                    F.emin, LO, HI);
        // the nonnegative numbers below 2^HI, increasing
        for (I m = 0; m < ((I)1 << (F.p - 1)); ++m) fmt_numbers.push_back(m * pow2(F.emin));
        for (int e = F.emin + F.p - 1; e < HI; ++e) binade(e, fmt_numbers);
        std::vector<I> hx, hy;
        heads_x(hx);
        heads_y(hy);
        std::vector<E> X, Y;
        expansions_from(hx, X);
        if (OPK != Op::sqr) expansions_from(hy, Y);
        run_pairs(X, Y, threads, stride);
    } else if (mode == "rand" || mode == "lines") {
        set_format_window(std::atoi(argv[3]));
        G = std::atoi(argv[4]);
        LO = std::atoi(argv[5]);
        const unsigned long long count = std::strtoull(argv[6], nullptr, 10);
        const unsigned long long seed = std::strtoull(argv[7], nullptr, 10);
        const int threads = mode == "lines" ? 1 : (argc > 8 ? std::atoi(argv[8]) : 4);
        if (mode == "lines") {
            Rng r(seed);
            const char* name = OPK == Op::add ? "add_4_4" : OPK == Op::mul ? "mul_4_4" : OPK == Op::mulf ? "mulf_4_4" : "sqr_4";
            for (unsigned long long n = 0; n < count;) {
                E x, y, z;
                if (!rand_pair(r, x, y)) continue;
                run_op(x, y, z);
                std::printf("%s fp:%d:%d:200", name, F.p, F.emin);
                for (int i = 0; i < 4; ++i) std::printf(" %s", hexv(x[i]).c_str());
                if (OPK != Op::sqr)
                    for (int i = 0; i < 4; ++i) std::printf(" %s", hexv(y[i]).c_str());
                std::printf(" #r:%llu ->", n);
                for (int i = 0; i < 4; ++i) std::printf(" %s", hexv(z[i]).c_str());
                std::printf("\n");
                ++n;
            }
            return 0;
        }
        std::printf("mode rand op %s p %d G %d lo %d count %llu seed %llu (emin %d)\n", argv[2], F.p, G, LO, count,
                    seed, F.emin);
        std::mutex mu;
        Stats all;
        std::atomic<unsigned long long> done{0};
        auto work = [&](int t) {
            Rng r(seed * 1000003ull + (unsigned long long)t);
            Stats st;
            for (;;) {
                if (done.fetch_add(1) >= count) break;
                E x, y;
                while (!rand_pair(r, x, y)) {
                }
                judge(x, y, st);
            }
            std::lock_guard<std::mutex> g(mu);
            all.merge(st);
        };
        std::vector<std::thread> ts;
        for (int t = 0; t < threads; ++t) ts.emplace_back(work, t);
        for (auto& t : ts) t.join();
        report(all);
    } else {
        std::fprintf(stderr, "unknown mode %s\n", mode.c_str());
        return 2;
    }
    return 0;
}
