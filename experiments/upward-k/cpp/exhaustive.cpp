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
//
// The product's accuracy gap and the sum's fallback (README, section 13):
//
//   exhaustive hyb  p emin lo hi v      [threads [stride]]   the hybrids of qmul and mul_k at k = 4
//                                                   (hybrid.hpp; v: bit 0 mul_k's level 2, bit 1 its level 3,
//                                                   bit 2 its renormalization), on the lanes of the product only
//   exhaustive gen  p emin lo hi k f    [threads [stride]]   the variants mul_kv(f) of mul_k (mulv.hpp), the
//                                                   same, with the worst excess per lane kind
//   exhaustive same p emin lo hi k      [threads [stride]]   identities: mul_kv(0) = mul_k, hybrid4(0) = qmul,
//                                                   hybrid4(7) = mul_k on every lane case (exit 1 otherwise);
//                                                   reported: the candidate repairs against qmul (k = 4) and
//                                                   pair_mul (k = 2)
//   exhaustive passes p emin lo hi k m  [threads [stride]]   for every result of add_k(m) that fails the
//                                                   invariant: the renormalization passes until it holds, the
//                                                   pairs failing before and after each pass, and the decision's
//                                                   F-A (one pass, then two limbs) on the same results
//
// stride s: only every s-th first operand (a sample, for quick runs).
#include "toy.hpp"
#include "hybrid.hpp"
#include "mulv.hpp"

#include <atomic>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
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
    double lane_rel[2] = {0, 0};               // the products: rel per lane kind (0: tails <= 0, 1: the mirror)
    double comb = 0;                           // max E/(u^k|v| + eta), every case
    double cheap_rel = 0;                      // the ball's cheap spread over u^k |v|
    long long over2 = 0;                       // k = 2: cases above the proved bound (sum 64u^2|v| + 16eta, product 40u^2|v| + 8eta)
    double safe_rel = 0, safe_relops = 0;      // the same after the fallback
    V wx, wy;                                  // the worst case of rel
    void merge(const Stat& o) {
        n += o.n; bad += o.bad; noncanon += o.noncanon; path2 += o.path2; path3 += o.path3;
        if (o.rel > rel) { rel = o.rel; wx = o.wx; wy = o.wy; }
        lane_rel[0] = std::max(lane_rel[0], o.lane_rel[0]);
        lane_rel[1] = std::max(lane_rel[1], o.lane_rel[1]);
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
    int k = 4, m = -1, threads = 1, variant = 0, stride = 1;
    int a = 6;
    if (mode == "sum" || mode == "mul" || mode == "ball" || mode == "count" || mode == "gen" || mode == "same" || mode == "passes") k = std::atoi(argv[a++]);
    if (mode == "sum" || mode == "ball" || mode == "passes") m = std::atoi(argv[a++]);
    if (mode == "hyb" || mode == "gen") variant = std::atoi(argv[a++]);
    if (argc > a) threads = std::atoi(argv[a++]);
    if (argc > a) stride = std::atoi(argv[a++]);
    const bool isprod = mode == "mul" || mode == "mulr" || mode == "hyb" || mode == "gen";
    if (m < 0) m = k - 1;
    numbers(hi + 1);
    const std::vector<V> X = expansions(lo, hi, k);
    std::printf("mode %s p %d emin %d heads in [2^%d, 2^%d) k %d m %d: %zu expansions, %zu pairs\n", mode.c_str(),
                F.p, F.emin, lo, hi, k, m, X.size(), X.size() * X.size());
    for (const V& z : X)
        if (!canonical(z)) { std::printf("enumeration not canonical\n"); return 1; }
    if (mode == "count") return 0;
    if (mode == "passes") {
        // The fallback of the sum: for every result of add_k (m levels) that is not canonical, the
        // renormalization passes until it is (at most 4k), the histogram of their number, and two
        // properties of each pass: the index of the topmost failing pair strictly increases (the
        // argument "each pass fixes at least the topmost failing pair"), and a pass never breaks a pair
        // above the topmost failing one.
        const Ops o;
        std::atomic<size_t> next{0};
        std::mutex mu;
        std::vector<long long> hist(4 * k + 2, 0);
        long long n = 0, nonmono = 0, broke = 0, never = 0, over_bound = 0, fa_two = 0;
        double worst_after = 0, worst_rel = 0, fa_rel = 0, fa_ops = 0;
        const double uk = std::ldexp(1.0, -F.p * k);
        const I T = (I)1 << (F.emin + F.p * (k + 1) - 2 * F.emin);
        auto topfail = [&](const V& z) {
            for (size_t i = 0; i + 1 < z.size(); ++i)
                if (ru(z[i] + z[i + 1]) != z[i]) return (int)i;
            return -1;
        };
        auto failmask = [&](const V& z) {
            int msk = 0;
            for (size_t i = 0; i + 1 < z.size(); ++i)
                if (ru(z[i] + z[i + 1]) != z[i]) msk |= 1 << i;
            return msk;
        };
        std::map<std::pair<int, int>, long long> trans;
        auto work = [&]() {
            std::map<std::pair<int, int>, long long> tr;
            std::vector<long long> h(4 * k + 2, 0);
            long long nn = 0, nm = 0, br = 0, nv = 0, ob = 0, f2 = 0;
            double wa = 0, wr = 0, far_ = 0, fao = 0;
            for (;;) {
                const size_t i = next.fetch_add(1);
                if (i >= X.size()) break;
                if (i % stride) continue;
                for (const V& y : X) {
                    const V z = add_k(o, X[i], y, m);
                    ++nn;
                    int t = topfail(z);
                    if (t < 0) { ++h[0]; continue; }
                    V w = z;
                    int passes = 0;
                    while (t >= 0 && passes < 4 * k) {
                        const V w2 = renorm(o, w, k);
                        ++passes;
                        ++tr[{failmask(w), failmask(w2)}];
                        const int t2 = topfail(w2);
                        if (t2 >= 0 && t2 <= t) ++nm;
                        for (int j = 0; j < t && j + 1 < k; ++j)
                            if (ru(w2[j] + w2[j + 1]) != w2[j]) { ++br; break; }
                        w = w2;
                        t = t2;
                    }
                    if (t >= 0) { ++nv; continue; }
                    ++h[passes];
                    const I exact = val(X[i]) + val(y);
                    const double S = ld(absI(val(X[i])) + absI(val(y)));
                    // relative to the operands (the results that fail the test are cancellations)
                    const double r = ld(val(w) - exact) / (uk * S);
                    wa = std::max(wa, r);
                    if (absI(exact) >= T) wr = std::max(wr, ld(val(w) - exact) / (uk * ld(absI(exact))));
                    if (absI(exact) >= T && ld(val(w) - exact) > 8 * uk * ld(absI(exact))) ++ob;
                    // F-A of the four-limb design (decision 5): one pass, then the two-limb normalization
                    V fa = renorm(o, z, k);
                    if (topfail(fa) >= 0) { fa = fallback_two(o, fa); ++f2; }
                    fao = std::max(fao, ld(val(fa) - exact) / (uk * S));
                    if (absI(exact) >= T) far_ = std::max(far_, ld(val(fa) - exact) / (uk * ld(absI(exact))));
                }
            }
            std::lock_guard<std::mutex> g(mu);
            for (size_t j = 0; j < h.size(); ++j) hist[j] += h[j];
            for (auto& kv : tr) trans[kv.first] += kv.second;
            n += nn; nonmono += nm; broke += br; never += nv; over_bound += ob; fa_two += f2;
            worst_after = std::max(worst_after, wa);
            worst_rel = std::max(worst_rel, wr);
            fa_rel = std::max(fa_rel, far_);
            fa_ops = std::max(fa_ops, fao);
        };
        std::vector<std::thread> pool;
        for (int t = 0; t < threads; ++t) pool.emplace_back(work);
        for (auto& t : pool) t.join();
        std::printf("passes: %lld results; passes needed:", n);
        for (size_t j = 0; j < hist.size(); ++j)
            if (hist[j]) std::printf(" %zu: %lld", j, hist[j]);
        std::printf("\n  never canonical within 4k passes: %lld; a pass whose topmost failing pair did not move down: %lld; "
                    "a pass that broke a pair above the topmost failing one: %lld\n  after the passes: excess/(u^k(|x|+|y|)) max %.4g, "
                    "excess/(u^k|v|) max %.4g (|v| >= 2^(emin+p(k+1))); cases with such |v| and excess above 8 u^k|v|: %lld\n"
                    "  F-A (one pass, then two limbs) on the same results: two-limb path %lld; excess/(u^k(|x|+|y|)) max %.4g, "
                    "excess/(u^k|v|) max %.4g\n",
                    never, nonmono, broke, worst_after, worst_rel, over_bound, fa_two, fa_ops, fa_rel);
        std::printf("  failing pairs before -> after a pass (bit i: the pair (z_i, z_i+1) fails):");
        for (auto& kv : trans) std::printf(" %x->%x: %lld;", kv.first.first, kv.first.second, kv.second);
        std::printf("\n");
        return 0;
    }
    if (mode == "same") {   // the variants that must reproduce the probe's and the experimental networks
        const Ops o;
        // and, reported but not required: the candidate repairs (flags 9, 17, 21) against qmul at k = 4,
        // and against mul_k (the two-limb pair_mul) at k = 2
        std::atomic<long long> n{0}, d0{0}, dq{0}, dg{0}, r9{0}, r17{0}, r21{0};
        std::atomic<size_t> next{0};
        auto work = [&]() {
            for (;;) {
                const size_t i = next.fetch_add(stride);
                if (i >= X.size()) break;
                for (size_t j = 0; j < X.size(); j += stride)
                    for (int sg = 0; sg < 2; ++sg) {
                        V xx = X[i];
                        if (sg) for (I& t : xx) t = -t;
                        const V& y = X[j];
                        const bool lane = sg == 0 ? (X[i][0] >= 0 && y[0] >= 0) : (X[i][0] <= 0 && y[0] <= 0);
                        if (!lane) continue;
                        ++n;
                        const V g = mul_k(o, xx, y);
                        if (mul_kv(o, xx, y, 0) != g) ++d0;
                        if (k == 4 && hybrid4(o, xx, y, 0) != qmul(o, xx, y)) ++dq;
                        if (k == 4 && hybrid4(o, xx, y, 7) != g) ++dg;
                        const V ref = k == 4 ? qmul(o, xx, y) : g;
                        if (k == 4 || k == 2) {
                            if (mul_kv(o, xx, y, 9) != ref) ++r9;
                            if (mul_kv(o, xx, y, 17) != ref) ++r17;
                            if (mul_kv(o, xx, y, 21) != ref) ++r21;
                        }
                    }
            }
        };
        std::vector<std::thread> pool;
        for (int t = 0; t < threads; ++t) pool.emplace_back(work);
        for (auto& t : pool) t.join();
        std::printf("same: %lld lane cases; mul_kv(0) != mul_k: %lld; hybrid4(0) != qmul: %lld; hybrid4(7) != mul_k: %lld\n",
                    n.load(), d0.load(), dq.load(), dg.load());
        if (k == 4 || k == 2)
            std::printf("  the candidate repairs against %s: mul_kv(9) differs in %lld, mul_kv(17) in %lld, mul_kv(21) in %lld\n",
                        k == 4 ? "qmul" : "mul_k (pair_mul)", r9.load(), r17.load(), r21.load());
        return (d0 || dq || dg) ? 1 : 0;
    }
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
            if (i % stride) continue;
            const V& x = X[i];
            for (const V& y0 : X) {
                for (int sg = 0; sg < (isprod ? 2 : 1); ++sg) {
                    V xx = x;
                    if (sg) for (I& t : xx) t = -t;
                    const V& y = y0;
                    // the lanes of the interval product's case table: two upper expansions of values
                    // >= 0 (tails <= 0), or the negation of one of a value <= 0 (tails >= 0) times one
                    // of a value <= 0; other operands are checked for the upper bound only
                    const bool lane = !isprod ||
                                      (sg == 0 ? (x[0] >= 0 && y[0] >= 0) : (x[0] <= 0 && y[0] <= 0));
                    if (!lane && (mode == "hyb" || mode == "gen")) continue;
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
                        z = mode == "mulr" ? qmul(o, xx, y)
                          : mode == "hyb"  ? hybrid4(o, xx, y, variant)
                          : mode == "gen"  ? mul_kv(o, xx, y, variant)
                                           : mul_k(o, xx, y);
                    }
                    ++st.n;
                    bool ok = true;
                    for (size_t j = 0; j < z.size(); ++j) {
                        if (!isnum(z[j])) ok = false;
                        if (j > 0 && z[j] > 0) ok = false;
                    }
                    if (z.size() >= 2 && ru(z[z.size() - 2] + z.back()) != z[z.size() - 2] && mode != "sumr" && mode != "mulr" && mode != "hyb") ok = false;
                    double E, vabs, Sd;
                    if (isprod) {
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
                        if (isprod) st.lane_rel[sg] = std::max(st.lane_rel[sg], r);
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
    if (isprod) std::printf("per lane: rel max first lane (tails <= 0) %.4g, mirror lane %.4g; variant %d stride %d\n",
                            total.lane_rel[0], total.lane_rel[1], variant, stride);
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
