// Exhaustive runs of the generic k-limb round-up sum and product on small formats.
//
// Every canonical k-limb expansion (z_i = RU(z_i + z_{i+1}), limbs numbers of the format) whose head
// is zero or of magnitude in [2^lo, 2^hi) is enumerated; every pair of them is given to the network.
// For each result: the upper bound (value >= exact), the limbs numbers of the format, the limbs after
// the head not positive, the last pair upper-normalized, the invariant (canonical), and the excess
// E = value - exact >= 0, as ratios to u^k |v| (v the exact value), to u^k (|x| + |y|) (the operands)
// and to eta. A violation of the upper bound or of a structural property is printed and counted.
//
//   exhaustive sum  p emin lo hi k m  [threads]     the sum add_k (m levels gathered exactly; -1: k-1)
//   exhaustive sumr p emin lo hi       [threads]    the experimental four-limb qadd_accurate (k = 4)
//   exhaustive mul  p emin lo hi k     [threads]    the product mul_k on (x, y) and (-x, y); the ratios on the
//                                                   lanes of the interval product only (see `lane`)
//   exhaustive mulr p emin lo hi       [threads]    the experimental four-limb qmul (k = 4)
//   exhaustive ball p emin lo hi k m   [threads]    the two-lane ball sum: the spread w (accurate: the head
//                                                   sum of add_k(z, n); cheap: limb by limb) against the excess
//   exhaustive count p emin lo hi k                 only the number of expansions
#include "toy.hpp"

#include <atomic>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <mutex>
#include <string>
#include <thread>

using namespace upk;

static std::vector<I> all_nonpos;   // every number of the format in [-2^hi, 0], increasing

static void numbers(int hi) {
    // nonnegative numbers below 2^hi: multiples of the spacing of each binade
    std::vector<I> pos;
    pos.push_back(0);
    const I e = eta();
    for (I m = 1; m < ((I)1 << (F.p - 1)); ++m) pos.push_back(m * e);   // subnormals
    for (int b = F.emin + F.p - 1; b < hi; ++b) {                       // binade [2^b, 2^(b+1))
        const int q = b - F.p + 1;
        const I step = (I)1 << (q - 2 * F.emin);
        const I start = (I)1 << (b - 2 * F.emin);
        for (I m = 0; m < ((I)1 << (F.p - 1)); ++m) pos.push_back(start + m * step);
    }
    all_nonpos.clear();
    for (size_t i = pos.size(); i-- > 0;) all_nonpos.push_back(-pos[i]);
}

// numbers t with lim < t <= 0
static void tails_above(I lim, std::vector<I>& out) {
    out.clear();
    auto it = std::upper_bound(all_nonpos.begin(), all_nonpos.end(), lim);
    out.assign(it, all_nonpos.end());
}

static I pred_of(I h) {
    // the greatest number below h: RU(h - tiny) - step, via the ulp of h from below
    // the spacing below h: for h > 0, at a normal power of two it is half the spacing above
    if (h == 0) return -eta();
    const I a = absI(h);
    const int eabs = msb(a) + 2 * F.emin;
    int q = std::max(eabs - F.p + 1, F.emin);
    if (h > 0) {
        if (q > F.emin && a == ((I)1 << (eabs - 2 * F.emin))) q -= 1;
        return h - ((I)1 << (q - 2 * F.emin));
    }
    return h - ((I)1 << (q - 2 * F.emin));
}

static std::vector<V> expansions(int lo, int hi, int k) {
    std::vector<I> heads;
    for (I t : all_nonpos) {
        const I a = absI(t);
        if (t == 0 || (a >= ((I)1 << (lo - 2 * F.emin)) && a < ((I)1 << (hi - 2 * F.emin)))) {
            heads.push_back(t);
            if (t != 0) heads.push_back(-t);
        }
    }
    std::vector<V> out;
    std::vector<I> tl;
    std::vector<V> cur;
    for (I h : heads) cur.push_back(V{h});
    for (int level = 1; level < k; ++level) {
        std::vector<V> next;
        for (const V& z : cur) {
            const I last = z.back();
            tails_above(pred_of(last) - last, tl);
            for (I t : tl) {
                V w = z;
                w.push_back(t);
                next.push_back(w);
            }
        }
        cur.swap(next);
    }
    return cur;
}

struct Stat {
    long long n = 0, bad = 0, noncanon = 0, path2 = 0, path3 = 0;
    double rel = 0, relops = 0, abs_eta = 0;   // max E/(u^k|v|) (|v| >= T), max E/(u^k S), max E/eta (|v| < T)
    double comb = 0;                           // max E/(u^k|v| + eta), every case
    double cheap_rel = 0;                      // the ball's cheap spread over u^k |v|
    long long over2 = 0;                       // k = 2: cases above the proved bound (sum 64u^2|v| + 16eta, product 40u^2|v| + 8eta)
    double safe_rel = 0, safe_relops = 0;      // the same after the fallback
    V wx, wy;                                  // the worst case of rel
    void merge(const Stat& o) {
        n += o.n; bad += o.bad; noncanon += o.noncanon; path2 += o.path2; path3 += o.path3;
        if (o.rel > rel) { rel = o.rel; wx = o.wx; wy = o.wy; }
        relops = std::max(relops, o.relops); abs_eta = std::max(abs_eta, o.abs_eta);
        comb = std::max(comb, o.comb); over2 += o.over2; cheap_rel = std::max(cheap_rel, o.cheap_rel);
        safe_rel = std::max(safe_rel, o.safe_rel); safe_relops = std::max(safe_relops, o.safe_relops);
    }
};

static double ld(I a) { return (double)(long double)a; }

// The cross-check with the Python reference: reads lines "p emin k x_0..x_{k-1} y_0..y_{k-1}" (each a
// count of units 2^(2 emin), in decimal) and prints the limbs of add_k (m = k-1), add_k (m = k-2,
// k >= 2), mul_k and, at k = 4, qadd_accurate and qmul, as counts.
static I parseI(const char* s) {
    bool neg = *s == '-';
    if (neg || *s == '+') ++s;
    I v = 0;
    while (*s >= '0' && *s <= '9') v = v * 10 + (*s++ - '0');
    return neg ? -v : v;
}
static void printI(I v) {
    if (v < 0) { std::putchar('-'); v = -v; }
    char buf[64];
    int n = 0;
    do { buf[n++] = char('0' + (int)(v % 10)); v /= 10; } while (v);
    while (n) std::putchar(buf[--n]);
}
static int crosscheck() {
    char tok[128];
    const Ops o;
    while (std::scanf("%127s", tok) == 1) {
        F.p = std::atoi(tok);
        int k;
        if (std::scanf("%d %d", &F.emin, &k) != 2) return 1;
        V x(k), y(k);
        for (auto* v : {&x, &y})
            for (int i = 0; i < k; ++i) {
                if (std::scanf("%127s", tok) != 1) return 1;
                (*v)[i] = parseI(tok);
            }
        std::vector<V> outs{add_k(o, x, y, k - 1)};
        if (k >= 2) outs.push_back(add_k(o, x, y, k - 2));
        outs.push_back(mul_k(o, x, y));
        if (k == 4) {
            outs.push_back(qadd_accurate(o, x, y));
            outs.push_back(qmul(o, x, y));
        }
        for (const V& z : outs)
            for (I t : z) { printI(t); std::putchar(' '); }
        std::putchar('\n');
    }
    return 0;
}

int main(int argc, char** argv) {
    if (argc >= 2 && std::strcmp(argv[1], "file") == 0) return crosscheck();
    if (argc < 6) {
        std::fprintf(stderr, "usage: exhaustive mode p emin lo hi [k m] [threads]\n");
        return 2;
    }
    const std::string mode = argv[1];
    F.p = std::atoi(argv[2]);
    F.emin = std::atoi(argv[3]);
    const int lo = std::atoi(argv[4]), hi = std::atoi(argv[5]);
    int k = 4, m = -1, threads = 1;
    int a = 6;
    if (mode == "sum" || mode == "mul" || mode == "ball" || mode == "count") k = std::atoi(argv[a++]);
    if (mode == "sum" || mode == "ball") m = std::atoi(argv[a++]);
    if (argc > a) threads = std::atoi(argv[a++]);
    if (m < 0) m = k - 1;
    numbers(hi + 1);
    const std::vector<V> X = expansions(lo, hi, k);
    std::printf("mode %s p %d emin %d heads in [2^%d, 2^%d) k %d m %d: %zu expansions, %zu pairs\n", mode.c_str(),
                F.p, F.emin, lo, hi, k, m, X.size(), X.size() * X.size());
    for (const V& z : X)
        if (!canonical(z)) { std::printf("enumeration not canonical\n"); return 1; }
    if (mode == "count") return 0;
    const double uk = std::ldexp(1.0, -F.p * k);
    const I T = (I)1 << (F.emin + F.p * (k + 1) - 2 * F.emin);   // |v| >= 2^(emin + p(k+1)): far from underflow
    const Ops o;
    std::atomic<size_t> next{0};
    std::mutex mu;
    Stat total;
    auto work = [&]() {
        Stat st;
        for (;;) {
            const size_t i = next.fetch_add(1);
            if (i >= X.size()) break;
            const V& x = X[i];
            for (const V& y0 : X) {
                for (int sg = 0; sg < ((mode == "mul" || mode == "mulr") ? 2 : 1); ++sg) {
                    V xx = x;
                    if (sg) for (I& t : xx) t = -t;
                    const V& y = y0;
                    // the lanes of the interval product's case table: two upper expansions of values
                    // >= 0 (tails <= 0), or the negation of one of a value <= 0 (tails >= 0) times one
                    // of a value <= 0; other operands are checked for the upper bound only
                    const bool lane = (mode != "mul" && mode != "mulr") ||
                                      (sg == 0 ? (x[0] >= 0 && y[0] >= 0) : (x[0] <= 0 && y[0] <= 0));
                    I exact, S;
                    V z;
                    if (mode == "sum" || mode == "sumr" || mode == "ball") {
                        exact = val(xx) + val(y);
                        S = absI(val(xx)) + absI(val(y));
                        z = mode == "sumr" ? qadd_accurate(o, xx, y) : add_k(o, xx, y, m);
                    } else {
                        // the exact product in units 2^(4 emin) would overflow the scale: compare
                        // value(z) * 2^(-2emin) with val(x) val(y) in units 2^(4 emin)
                        exact = 0;
                        S = 0;
                        z = mode == "mulr" ? qmul(o, xx, y) : mul_k(o, xx, y);
                    }
                    ++st.n;
                    bool ok = true;
                    for (size_t j = 0; j < z.size(); ++j) {
                        if (!isnum(z[j])) ok = false;
                        if (j > 0 && z[j] > 0) ok = false;
                    }
                    if (z.size() >= 2 && ru(z[z.size() - 2] + z.back()) != z[z.size() - 2] && mode != "sumr" && mode != "mulr") ok = false;
                    double E, vabs, Sd;
                    if (mode == "mul" || mode == "mulr") {
                        const I vx = val(xx) >> (-F.emin), vy = val(y) >> (-F.emin);   // units 2^emin
                        const I ex = vx * vy;                                         // units 2^(2emin)
                        const I zz = val(z);
                        if (zz < ex) ok = false;
                        E = ld(zz - ex);
                        vabs = ld(absI(ex));
                        Sd = vabs;
                        exact = ex;
                    } else {
                        if (val(z) < exact) ok = false;
                        E = ld(val(z) - exact);
                        vabs = ld(absI(exact));
                        Sd = ld(S);
                    }
                    if (!ok) {
                        if (++st.bad <= 5) {
                            std::lock_guard<std::mutex> g(mu);
                            std::printf("VIOLATION x=");
                            for (I t : xx) std::printf(" %.17g", ld(t));
                            std::printf(" y=");
                            for (I t : y) std::printf(" %.17g", ld(t));
                            std::printf(" z=");
                            for (I t : z) std::printf(" %.17g", ld(t));
                            std::printf("\n");
                        }
                        continue;
                    }
                    const double unit = std::ldexp(1.0, 2 * F.emin);   // value of one count
                    if (!lane) continue;
                    if (absI(exact) >= T) {
                        const double r = E / (uk * vabs);
                        if (r > st.rel) { st.rel = r; st.wx = xx; st.wy = y; }
                    } else {
                        st.abs_eta = std::max(st.abs_eta, E * unit / std::ldexp(1.0, F.emin));
                    }
                    if (Sd > 0) st.relops = std::max(st.relops, E / (uk * Sd));
                    st.comb = std::max(st.comb, E / (uk * vabs + ld(eta())));
                    if (k == 2 && (mode == "sum" || mode == "mul")) {
                        const double A = mode == "sum" ? 64 : 40, B = mode == "sum" ? 16 : 8;
                        if (E > A * uk * vabs + B * ld(eta())) ++st.over2;
                    }
                    if (mode == "ball") {
                        // the two-lane ball: n = add_k(-x, -y), w = RU-sum of RU(z_i + n_i) >= excess
                        V nx = xx, ny = y;
                        for (I& t : nx) t = -t;
                        for (I& t : ny) t = -t;
                        const V n = add_k(o, nx, ny, m);
                        V s(z.size());
                        for (size_t j = 0; j < z.size(); ++j) s[j] = o.add(z[j], n[j]);
                        const I wc = rusum_bottom(o, s);               // the cheap spread
                        const I w = rusum_bottom(o, add_k(o, z, n, m));  // the accurate spread
                        if (w < val(z) - exact || wc < val(z) - exact) { ++st.bad; continue; }
                        if (absI(exact) >= T) {
                            st.safe_rel = std::max(st.safe_rel, ld(w) / (uk * vabs));
                            st.cheap_rel = std::max(st.cheap_rel, ld(wc) / (uk * vabs));
                        }
                        if (Sd > 0) st.safe_relops = std::max(st.safe_relops, ld(w) / (uk * Sd));
                        continue;
                    }
                    if (!canonical(z)) {
                        ++st.noncanon;
                        int path;
                        const V zs = safe(o, z, path);
                        (path == 2 ? st.path2 : st.path3)++;
                        if (!canonical(zs) || val(zs) < (mode == "mul" || mode == "mulr" ? exact : exact)) ++st.bad;
                        const double Es = ld(val(zs) - exact);
                        if (absI(exact) >= T) st.safe_rel = std::max(st.safe_rel, Es / (uk * vabs));
                        if (Sd > 0) st.safe_relops = std::max(st.safe_relops, Es / (uk * Sd));
                    } else {
                        if (absI(exact) >= T) st.safe_rel = std::max(st.safe_rel, E / (uk * vabs));
                        if (Sd > 0) st.safe_relops = std::max(st.safe_relops, E / (uk * Sd));
                    }
                }
            }
        }
        std::lock_guard<std::mutex> g(mu);
        total.merge(st);
    };
    std::vector<std::thread> pool;
    for (int t = 0; t < threads; ++t) pool.emplace_back(work);
    for (auto& t : pool) t.join();
    std::printf("cases %lld violations %lld not-canonical %lld (fallback paths: renorm %lld, two-limb %lld)\n", total.n,
                total.bad, total.noncanon, total.path2, total.path3);
    std::printf("excess/(u^k|v| + eta) max %.4g", total.comb);
    if (k == 2 && (mode == "sum" || mode == "mul")) std::printf("; above the proved two-limb bound: %lld", total.over2);
    std::printf("\n");
    if (mode == "ball")
        std::printf("excess/(u^k|v|) max %.4g; spread w/(u^k|v|) max %.4g; w/(u^k(|x|+|y|)) max %.4g; cheap spread/(u^k|v|) max %.4g; excess/eta (small v) max %.4g\n",
                    total.rel, total.safe_rel, total.safe_relops, total.cheap_rel, total.abs_eta);
    else
        std::printf("excess/(u^k|v|) max %.4g [|v| >= 2^(emin+p(k+1))]; excess/(u^k(|x|+|y|)) max %.4g; excess/eta (small v) max %.4g; "
                    "after fallback: rel %.4g, relops %.4g\n",
                    total.rel, total.relops, total.abs_eta, total.safe_rel, total.safe_relops);
    if (!total.wx.empty()) {
        const double unit = std::ldexp(1.0, 2 * F.emin);
        std::printf("worst rel: x =");
        for (I t : total.wx) std::printf(" %.17g", ld(t) * unit);
        std::printf("  y =");
        for (I t : total.wy) std::printf(" %.17g", ld(t) * unit);
        std::printf("\n");
    }
    return 0;
}
