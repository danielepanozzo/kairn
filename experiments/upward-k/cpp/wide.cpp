// Exhaustive runs of the guarded k-limb round-up sum and product on small formats with a WIDE exponent
// range (W1's measurements: experiments/upward-k/results/w1/). The networks are toy.hpp's (the same
// code as exhaustive.cpp), compiled with UPK_TRACK so that every rounding records its exact argument.
//
// Why a wide range. exhaustive.cpp enumerates heads near 1 with emin = -14 to -24, so a cancellation
// deeper than k levels lands within a few binades of eta: its cases are filtered out (|v| below
// 2^(emin + p(k+1))) or absorbed in the B eta term. Here the heads are fixed near 1 and emin is far
// below, so a value k + 2 or k + 3 levels below the operands is still far from underflow.
//
// What is enumerated (scale: the networks commute with multiplication by a power of two when nothing
// rounds near underflow, so one binade of heads stands for all):
//   sum:  x every canonical k-limb expansion with |x_0| in [1, 2) (both signs); y every canonical
//         expansion with y_0 = 0 or 2^ylo <= |y_0| <= |x_0| (both signs). add_k is symmetric in x and
//         y (two_sum takes the min of both orders, the cascade orders the heads by magnitude, the other
//         blocks sort their operands), so |y_0| <= |x_0| loses nothing.
//   mul:  the two lanes of the interval product: P, Q canonical with heads in [1, 2) (tails <= 0); and
//         the mirror, P = -x, Q = y with x, y canonical, heads in -[1, 2) (P's tails >= 0). Both orders.
//   Tails: every number t with |t| below the gap under the limb above (the canonical condition), t = 0
//   or |t| >= 2^tmin (default tmin = emin + p); with D > 0 only those within D binades of that gap,
//   |t| >= gap 2^-D (D = 0: no such restriction).
//
// Every case: the network's result z, the guarded result zs = safe(z) (the test, up to k - 2
// renormalization passes, the two-limb normalization), the exact v, E = value(zs) - v >= 0 (checked,
// with zs canonical), S = |x| + |y| (sum) or |v| (product). A case is FAR (from underflow) when every
// exact argument of every rounding of the network, of the passes and of the tests, and every operand
// limb, is zero or of magnitude >= 2^(emin + p).
//
//   wide sum   p emin k m ylo D [threads [stride [tmin]]]
//   wide mul   p emin k D       [threads [stride [tmin]]]   the probe's product mul_k (toy.hpp)
//   wide mulr  p emin k D       [threads [stride [tmin]]]   the repaired product the design adopts,
//                                                           mul_kv(flags 9) of mulv.hpp
//   wide count p emin k ylo D   [tmin]
//   wide file                   stdin lines "sum p emin k m x.. y.." or "mul|mulr p emin k x.. y.." (counts
//                               of 2^(2 emin), decimal); prints z, zs, the passes and the far flag
//
// Reported (u = 2^-p, eta = 2^emin, T = 2^(emin + p(k+1)); "least A" is the maximum over the cases of
// the ratio that makes the claim hold, with its worst case):
//   result-relative:  far, v != 0: E/(u^k|v|); the same for |v| >= T; for B = 16, 64 over ALL cases
//                     (E - B eta)/(u^k |v|) where E > B eta (v = 0 with E > B eta: no finite A, counted)
//   operand-relative: E/(u^k S) (far), (E - B eta)/(u^k S) (all)
//   mixed:            E/(u^k|v| + u^(k+1) S) (far), (E - B eta)/(...) (all)
//   by depth:         d = floor(log2(S/|v|)/p), far, v != 0: max E/(u^k|v|) per d
//   E/|v|:            far: its maximum and the number of cases with E >= |v|/8
//   passes:           histogram of the guard's paths (0: canonical; n: after n passes; k-1: two limbs)
//   P_hyp (sums, k >= 3): the network's results (before the guard) where the hypothesis P_hyp of
//                     rocq/UpkPasses.v fails (py/w1/check_P.py's definition; see p_hyp below)
// Compiled with -DUPK_BLOW=0 (step W2), the smaller B of the ALL-cases measures is 0 instead of 16: the
// claims with no eta term, as proved in proofs/theories/UpwardKRealSumExcess.v.
#ifndef UPK_BLOW
#define UPK_BLOW 16
#endif
#define UPK_STR2(x) #x
#define UPK_STR(x) UPK_STR2(x)
#define UPK_TRACK 1
#include "toy.hpp"
#include "mulv.hpp"

#include <atomic>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <mutex>
#include <string>
#include <thread>

using namespace upk;

static int TMIN;                      // tails: zero or of magnitude >= 2^TMIN
static std::vector<I> all_nonpos;     // every number of the format in [-2^hi, 0], zero or >= 2^TMIN, increasing

static I pw(int e) { return (I)1 << (e - 2 * F.emin); }   // the count of 2^e

static void numbers(int hi) {
    std::vector<I> pos;
    pos.push_back(0);
    const I e = eta();
    for (I m = 1; m < ((I)1 << (F.p - 1)); ++m) pos.push_back(m * e);
    for (int b = F.emin + F.p - 1; b < hi; ++b) {
        const I step = (I)1 << (b - F.p + 1 - 2 * F.emin);
        const I start = (I)1 << (b - 2 * F.emin);
        for (I m = 0; m < ((I)1 << (F.p - 1)); ++m) pos.push_back(start + m * step);
    }
    all_nonpos.clear();
    const I lim = pw(TMIN);
    for (size_t i = pos.size(); i-- > 0;)
        if (pos[i] == 0 || pos[i] >= lim) all_nonpos.push_back(-pos[i]);
}

static I gap_below(I h) {   // h - pred(h)
    if (h == 0) return eta();
    const I a = absI(h);
    const int eabs = msb(a) + 2 * F.emin;
    int q = std::max(eabs - F.p + 1, F.emin);
    if (h > 0 && q > F.emin && a == ((I)1 << (eabs - 2 * F.emin))) q -= 1;
    return (I)1 << (q - 2 * F.emin);
}

// every canonical expansion of k limbs with the given heads; D > 0: tails within D binades of the gap
static std::vector<V> expansions(const std::vector<I>& heads, int k, int D) {
    std::vector<V> cur;
    for (I h : heads) cur.push_back(V{h});
    for (int level = 1; level < k; ++level) {
        std::vector<V> next;
        for (const V& z : cur) {
            const I g = gap_below(z.back());
            const I lo = D > 0 ? (g >> D) : 0;
            auto it = std::upper_bound(all_nonpos.begin(), all_nonpos.end(), -g);   // t > -g
            for (; it != all_nonpos.end(); ++it) {
                const I t = *it;
                if (t != 0 && -t < lo) continue;
                V w = z;
                w.push_back(t);
                next.push_back(std::move(w));
            }
        }
        cur.swap(next);
    }
    return cur;
}

static std::vector<I> heads_in(int lo_exp, int hi_exp, int sign) {   // numbers with 2^lo <= |t| < 2^hi, given sign
    std::vector<I> out;
    for (int b = lo_exp; b < hi_exp; ++b) {
        const I step = (I)1 << (b - F.p + 1 - 2 * F.emin);
        for (I m = 0; m < ((I)1 << (F.p - 1)); ++m) out.push_back(sign * (pw(b) + m * step));
    }
    return out;
}

static double ld(I a) { return (double)(long double)a; }

static void printI(FILE* f, I v) {
    if (v < 0) { std::fputc('-', f); v = -v; }
    char buf[64];
    int n = 0;
    do { buf[n++] = char('0' + (int)(v % 10)); v /= 10; } while (v);
    while (n) std::fputc(buf[--n], f);
}
// a count as an exact "m*2^e" (m odd, or 0)
static void printN(FILE* f, I c) {
    if (c == 0) { std::fputs("0", f); return; }
    int e = 2 * F.emin;
    while ((c & 1) == 0) { c >>= 1; ++e; }
    printI(f, c);
    std::fprintf(f, "*2^%d", e);
}
static void printV(FILE* f, const V& z) {
    std::fputc('[', f);
    for (size_t i = 0; i < z.size(); ++i) {
        if (i) std::fputs(", ", f);
        printN(f, z[i]);
    }
    std::fputc(']', f);
}

// the guard: path 0 canonical as computed; n = 1..k-2 canonical after n passes; k - 1 the two-limb normalization
static V guard(const Ops& o, const V& z, int& path) {
    if (canonical(z)) { path = 0; return z; }
    const int k = (int)z.size();
    const int passes = std::max(1, k - 2);
    V w = z;
    for (int n = 1; n <= passes; ++n) {
        w = renorm(o, w, k);
        if (canonical(w)) { path = n; return w; }
    }
    path = passes + 1;
    return fallback_two(o, w);
}

struct Worst {
    double r = -1;
    V x, y, z, zs;
    I v = 0;
    int path = 0;
    void see(double rr, const V& xx, const V& yy, const V& zz, const V& zzs, I vv, int pth) {
        if (rr > r) { r = rr; x = xx; y = yy; z = zz; zs = zzs; v = vv; path = pth; }
    }
    void merge(const Worst& o) {
        if (o.r > r) *this = o;
    }
    void print(const char* name) const {
        if (r < 0) { std::printf("  %-26s none\n", name); return; }
        std::printf("  %-26s %.6g  x = ", name, r);
        printV(stdout, x);
        std::printf("  y = ");
        printV(stdout, y);
        std::printf("  v = ");
        printN(stdout, v);
        std::printf("  network z = ");
        printV(stdout, z);
        std::printf("  guarded = ");
        printV(stdout, zs);
        std::printf("  path %d\n", path);
    }
};

constexpr int ND = 16;   // depth buckets 0..ND-2, ND-1 = ND-1 and above

struct Stat {
    long long n = 0, far = 0, bad = 0, v0far = 0, v0far_pos = 0, big = 0, farT = 0;
    long long pfail = 0, pfail_far = 0;   // the network's results (before the guard) where P_hyp fails
    V pfx, pfy, pfz;                      // the first such case seen
    long long inf16 = 0, inf64 = 0;
    long long paths[8] = {0}, paths_far[8] = {0};
    long long ndep[ND] = {0};
    Worst rel, relT, ops, mix, ev, rel16, rel64, ops16, ops64, mix16, mix64, dep[ND], depops[ND], net_rel;
    double v0_eta = 0;   // far, v = 0: max E/eta
    void merge(const Stat& o) {
        n += o.n; far += o.far; bad += o.bad; v0far += o.v0far; v0far_pos += o.v0far_pos; big += o.big; farT += o.farT;
        inf16 += o.inf16; inf64 += o.inf64;
        for (int i = 0; i < 8; ++i) { paths[i] += o.paths[i]; paths_far[i] += o.paths_far[i]; }
        for (int i = 0; i < ND; ++i) { ndep[i] += o.ndep[i]; dep[i].merge(o.dep[i]); depops[i].merge(o.depops[i]); }
        rel.merge(o.rel); relT.merge(o.relT); ops.merge(o.ops); mix.merge(o.mix); ev.merge(o.ev);
        rel16.merge(o.rel16); rel64.merge(o.rel64); ops16.merge(o.ops16); ops64.merge(o.ops64);
        mix16.merge(o.mix16); mix64.merge(o.mix64); net_rel.merge(o.net_rel);
        v0_eta = std::max(v0_eta, o.v0_eta);
        pfail += o.pfail;
        pfail_far += o.pfail_far;
        if (pfx.empty() && !o.pfx.empty()) { pfx = o.pfx; pfy = o.pfy; pfz = o.pfz; }
    }
};

static std::mutex out_mu;

// one case: x, y operands; z the network's result; exact value v and S (counts); records into st
static void record(Stat& st, int k, bool isprod, const V& x, const V& y, const V& z, const V& zs, int path, I v, I S,
                   bool far) {
    ++st.n;
    ++st.paths[std::min(path, 7)];
    const I E = val(zs) - v;
    bool ok = E >= 0 && canonical(zs);
    for (size_t j = 1; j < zs.size(); ++j)
        if (zs[j] > 0) ok = false;
    if (!ok) {
        if (++st.bad <= 5) {
            std::lock_guard<std::mutex> g(out_mu);
            std::printf("VIOLATION x = ");
            printV(stdout, x);
            std::printf(" y = ");
            printV(stdout, y);
            std::printf(" zs = ");
            printV(stdout, zs);
            std::printf("\n");
        }
        return;
    }
    const double uk = std::ldexp(1.0, -F.p * k), uk1 = std::ldexp(1.0, -F.p * (k + 1));
    const double Ed = ld(E), vd = ld(absI(v)), Sd = ld(S), et = ld(eta());
    const I av = absI(v);
    // every case: the claims with B eta
    for (int b = 0; b < 2; ++b) {
        const double B = b ? 64 : UPK_BLOW;
        Worst& R = b ? st.rel64 : st.rel16;
        Worst& O = b ? st.ops64 : st.ops16;
        Worst& M = b ? st.mix64 : st.mix16;
        const double Er = Ed - B * et;
        if (Er > 0) {
            if (v == 0) (b ? st.inf64 : st.inf16)++;
            else R.see(Er / (uk * vd), x, y, z, zs, v, path);
            if (Sd > 0) O.see(Er / (uk * Sd), x, y, z, zs, v, path);
            if (Sd > 0) M.see(Er / (uk * vd + uk1 * Sd), x, y, z, zs, v, path);
        }
    }
    if (!far) return;
    ++st.far;
    ++st.paths_far[std::min(path, 7)];
    if (v == 0) {
        ++st.v0far;
        if (E > 0) { ++st.v0far_pos; st.v0_eta = std::max(st.v0_eta, Ed / et); }
        return;
    }
    const double r = Ed / (uk * vd);
    st.rel.see(r, x, y, z, zs, v, path);
    if (av >= pw(F.emin + F.p * (k + 1))) { ++st.farT; st.relT.see(r, x, y, z, zs, v, path); }
    st.net_rel.see(ld(val(z) - v) / (uk * vd), x, y, z, zs, v, path);
    if (Sd > 0) st.ops.see(Ed / (uk * Sd), x, y, z, zs, v, path);
    st.mix.see(Ed / (uk * vd + uk1 * Sd), x, y, z, zs, v, path);
    st.ev.see(Ed / vd, x, y, z, zs, v, path);
    if (8 * E >= av) ++st.big;
    if (!isprod) {
        // d = floor(log2(S/|v|) / p)
        int L = msb(S) - msb(av);
        if (L > 0 && (av << L) > S) --L;
        if (L < 0) L = 0;
        const int d = std::min(L / F.p, ND - 1);
        ++st.ndep[d];
        st.dep[d].see(r, x, y, z, zs, v, path);
        st.depops[d].see(Ed / (uk1 * Sd), x, y, z, zs, v, path);
    }
}

// The hypothesis P_hyp of rocq/UpkPasses.v (py/w1/check_P.py) on a result z of the network:
//   canonical z, or (every limb a number, z_1..z_{k-1} canonical, z_1 <= 0, z_0 a multiple of
//   ulp(z_1) (ulp(0) = eta), and the last limb zero).
static I ulp_count(I t) {
    if (t == 0) return eta();
    const int q = std::max(msb(absI(t)) + 2 * F.emin - F.p + 1, F.emin);
    return (I)1 << (q - 2 * F.emin);
}
static bool p_hyp(const V& z) {
    if (canonical(z)) return true;
    if (z.size() < 2) return false;
    for (I a : z) if (!isnum(a)) return false;
    if (!canonical(V(z.begin() + 1, z.end()))) return false;
    if (z[1] > 0) return false;
    if (z[0] % ulp_count(z[1]) != 0) return false;
    return z.back() == 0;
}
static void see_p(Stat& st, const V& x, const V& y, const V& z, bool far) {
    if (p_hyp(z)) return;
    ++st.pfail;
    if (far) ++st.pfail_far;
    if (st.pfx.empty()) { st.pfx = x; st.pfy = y; st.pfz = z; }
}

static bool far_ops(const V& x, const V& y) {
    const I lim = pw(F.emin + F.p);
    for (I t : x) if (t != 0 && absI(t) < lim) return false;
    for (I t : y) if (t != 0 && absI(t) < lim) return false;
    return true;
}

static void report(const Stat& t, int k, bool isprod, const char* what) {
    std::printf("== %s: cases %lld, violations %lld, far %lld (far with |v| >= 2^(emin+p(k+1)): %lld)\n", what, t.n,
                t.bad, t.far, t.farT);
    std::printf("  guard paths (0 canonical; n after n passes; %d the two-limb normalization), all:", std::max(2, k - 1));
    for (int i = 0; i < 8; ++i) if (t.paths[i]) std::printf(" %d: %lld", i, t.paths[i]);
    std::printf("; far:");
    for (int i = 0; i < 8; ++i) if (t.paths_far[i]) std::printf(" %d: %lld", i, t.paths_far[i]);
    std::printf("\n  far, v = 0: %lld cases, with E > 0: %lld (max E/eta %.4g)\n", t.v0far, t.v0far_pos, t.v0_eta);
    std::printf("  far, E >= |v|/8: %lld cases\n", t.big);
    std::printf("  v = 0 with E > " UPK_STR(UPK_BLOW) " eta: %lld; with E > 64 eta: %lld (no finite result-relative A)\n",
                t.inf16, t.inf64);
    if (!isprod && k >= 3) {
        std::printf("  P_hyp false on the network's result (before the guard): %lld (far: %lld)", t.pfail, t.pfail_far);
        if (!t.pfx.empty()) {
            std::printf("; first: x = ");
            printV(stdout, t.pfx);
            std::printf(" y = ");
            printV(stdout, t.pfy);
            std::printf(" z = ");
            printV(stdout, t.pfz);
        }
        std::printf("\n");
    }
    std::printf("least constants (the worst case of each; limbs and v exact, m*2^e):\n");
    t.rel.print("far: E/(u^k|v|)");
    t.relT.print("far, |v|>=T: E/(u^k|v|)");
    t.net_rel.print("far, network: E/(u^k|v|)");
    t.rel16.print("all: (E-" UPK_STR(UPK_BLOW) "eta)/(u^k|v|)");
    t.rel64.print("all: (E-64eta)/(u^k|v|)");
    t.ops.print("far: E/(u^k S)");
    t.ops16.print("all: (E-" UPK_STR(UPK_BLOW) "eta)/(u^k S)");
    t.ops64.print("all: (E-64eta)/(u^k S)");
    t.mix.print("far: E/(u^k|v|+u^(k+1)S)");
    t.mix16.print("all: (E-" UPK_STR(UPK_BLOW) "eta)/mix");
    t.mix64.print("all: (E-64eta)/mix");
    t.ev.print("far: E/|v|");
    if (!isprod) {
        std::printf("by depth d = floor(log2(S/|v|)/p), far, v != 0 (cases, max E/(u^k|v|)):\n");
        for (int d = 0; d < ND; ++d)
            if (t.ndep[d]) {
                char nm[64];
                std::snprintf(nm, sizeof nm, "d = %d%s (%lld cases):", d, d == ND - 1 ? "+" : "", t.ndep[d]);
                t.dep[d].print(nm);
            }
        std::printf("by depth, far, v != 0: max E/(u^(k+1) S) (the operand term of the mixed claim):\n");
        for (int d = 0; d < ND; ++d)
            if (t.ndep[d]) {
                char nm[64];
                std::snprintf(nm, sizeof nm, "d = %d%s:", d, d == ND - 1 ? "+" : "");
                t.depops[d].print(nm);
            }
    }
}

static int file_mode() {
    char tok[256];
    const Ops o;
    while (std::scanf("%255s", tok) == 1) {
        const bool isprod = std::strcmp(tok, "mul") == 0 || std::strcmp(tok, "mulr") == 0;
        const bool repaired = std::strcmp(tok, "mulr") == 0;
        int k, m = -1;
        if (std::scanf("%d %d %d", &F.p, &F.emin, &k) != 3) return 1;
        if (!isprod && std::scanf("%d", &m) != 1) return 1;
        V x(k), y(k);
        for (auto* v : {&x, &y})
            for (int i = 0; i < k; ++i) {
                if (std::scanf("%255s", tok) != 1) return 1;
                const char* s = tok;
                bool neg = *s == '-';
                if (neg) ++s;
                I a = 0;
                while (*s >= '0' && *s <= '9') a = a * 10 + (*s++ - '0');
                (*v)[i] = neg ? -a : a;
            }
        track_min = 0;
        const V z = repaired ? mul_kv(o, x, y, 9) : isprod ? mul_k(o, x, y) : add_k(o, x, y, m);
        int path;
        const V zs = guard(o, z, path);
        const bool far = (track_min == 0 || track_min >= pw(F.emin + F.p)) && far_ops(x, y);
        for (I t : z) { printI(stdout, t); std::putchar(' '); }
        std::printf("| ");
        for (I t : zs) { printI(stdout, t); std::putchar(' '); }
        std::printf("| %d %d %d\n", path, far ? 1 : 0, (int)p_hyp(z));
    }
    return 0;
}

int main(int argc, char** argv) {
    if (argc >= 2 && std::strcmp(argv[1], "file") == 0) return file_mode();
    if (argc < 5) {
        std::fprintf(stderr, "usage: see the head of wide.cpp\n");
        return 2;
    }
    const std::string mode = argv[1];
    F.p = std::atoi(argv[2]);
    F.emin = std::atoi(argv[3]);
    const int k = std::atoi(argv[4]);
    int a = 5, m = k - 1, ylo = 0, D = 0, threads = 1, stride = 1;
    if (mode == "sum") m = std::atoi(argv[a++]);
    if (mode == "sum" || mode == "count") ylo = std::atoi(argv[a++]);
    D = std::atoi(argv[a++]);
    TMIN = F.emin + F.p;
    if (mode == "count") {
        if (argc > a) TMIN = std::atoi(argv[a++]);
    } else {
        if (argc > a) threads = std::atoi(argv[a++]);
        if (argc > a) stride = std::atoi(argv[a++]);
        if (argc > a) TMIN = std::atoi(argv[a++]);
    }
    if (m < 0) m = k - 1;
    // counts of 2^(2 emin): operands and exact values below 4 in magnitude stay below 2^(2 - 2 emin) <= 2^122
    if (F.emin < -60 || F.emin > -2 * F.p) { std::fprintf(stderr, "emin must be in [-60, -2p]\n"); return 2; }
    numbers(1);
    const bool isprod = mode == "mul" || mode == "mulr";
    const bool repaired = mode == "mulr";
    std::vector<V> X, Y, Xm, Ym;
    if (!isprod) {
        std::vector<I> hx = heads_in(0, 1, 1), hn = heads_in(0, 1, -1);
        hx.insert(hx.end(), hn.begin(), hn.end());
        std::vector<I> hy = heads_in(ylo, 1, 1), hyn = heads_in(ylo, 1, -1);
        hy.insert(hy.end(), hyn.begin(), hyn.end());
        hy.push_back(0);
        X = expansions(hx, k, D);
        Y = expansions(hy, k, D);
    } else {
        X = expansions(heads_in(0, 1, 1), k, D);     // lane 1: heads in [1, 2), tails <= 0
        Xm = expansions(heads_in(0, 1, -1), k, D);   // the mirror: heads in -[1, 2), tails <= 0
        Y = X;
        Ym = Xm;
    }
    for (const auto* L : {&X, &Y, &Xm})
        for (const V& z : *L)
            if (!canonical(z)) { std::printf("enumeration not canonical\n"); return 1; }
    std::printf("mode %s p %d emin %d k %d m %d ylo %d D %d tmin %d stride %d: %zu x, %zu y%s\n", mode.c_str(), F.p, F.emin,
                k, m, ylo, D, TMIN, stride, X.size(), Y.size(), isprod ? " (each lane)" : "");
    std::fflush(stdout);
    if (mode == "count") return 0;
    const Ops o;
    std::atomic<size_t> next{0};
    std::mutex mu;
    Stat total[2];
    const size_t NX = isprod ? 2 * X.size() : X.size();
    auto work = [&]() {
        Stat st[2];
        for (;;) {
            const size_t i = next.fetch_add(1);
            if (i >= NX) break;
            if ((i % X.size()) % stride) continue;
            if (!isprod) {
                const V& x = X[i];
                const I ax = absI(x[0]);
                for (const V& y : Y) {
                    if (absI(y[0]) > ax) continue;
                    track_min = 0;
                    const V z = add_k(o, x, y, m);
                    int path;
                    const V zs = guard(o, z, path);
                    const bool far = (track_min == 0 || track_min >= pw(F.emin + F.p)) && far_ops(x, y);
                    const I v = val(x) + val(y), S = absI(val(x)) + absI(val(y));
                    record(st[0], k, false, x, y, z, zs, path, v, S, far);
                    if (k >= 3) see_p(st[0], x, y, z, far);
                }
            } else {
                const int lane = i >= X.size();
                V P = lane ? Xm[i - X.size()] : X[i];
                if (lane) for (I& t : P) t = -t;
                const std::vector<V>& QQ = lane ? Ym : Y;
                const I vp = val(P) >> (-F.emin);
                for (const V& Qv : QQ) {
                    track_min = 0;
                    const V z = repaired ? mul_kv(o, P, Qv, 9) : mul_k(o, P, Qv);
                    int path;
                    const V zs = guard(o, z, path);
                    const bool far = (track_min == 0 || track_min >= pw(F.emin + F.p)) && far_ops(P, Qv);
                    const I v = vp * (val(Qv) >> (-F.emin));
                    record(st[lane], k, true, P, Qv, z, zs, path, v, absI(v), far);
                }
            }
        }
        std::lock_guard<std::mutex> g(mu);
        total[0].merge(st[0]);
        total[1].merge(st[1]);
    };
    std::vector<std::thread> pool;
    for (int t = 0; t < threads; ++t) pool.emplace_back(work);
    for (auto& t : pool) t.join();
    if (!isprod) {
        report(total[0], k, false, "sum, guarded");
    } else {
        report(total[0], k, true, "product, first lane (P, Q >= 0, tails <= 0), guarded");
        report(total[1], k, true, "product, mirror lane (P >= 0 with tails >= 0, Q <= 0), guarded");
    }
    const long long bad = total[0].bad + total[1].bad;
    std::printf("exit %d\n", bad ? 1 : 0);
    return bad ? 1 : 0;
}
