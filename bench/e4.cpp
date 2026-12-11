// The speed of the experimental Expansion<T, 4> (kairn/experimental/expansion4.hpp; EXPERIMENTAL, NOT
// VERIFIED), against Expansion<T, 2> and against the prototype of the four-limb number rounding to
// nearest of the probe (experiments/expansion4/cpp/rn4.hpp: the same networks and fix-up, written by
// hand and inlined by force), for double and float. bench/README.md, "The experimental four-limb
// number"; the results are in results/expansion4/.
//
//   kairn-bench-e4-LEVEL [samples] [n]     default 300 samples of loops of n = 512 operations
//
// The loops of the probe (experiments/expansion4/bench/loops.hpp): each operation in a loop of n on
// arrays (throughput); as a chain of n dependent operations (latency: sums of the array's numbers,
// products by numbers near 1, squares of 1); a Horner evaluation of degree 8 (8 products, 8 sums);
// a 3x3 determinant (9 products, 5 sums or differences). Operands: random normalized numbers, heads
// in [2^-4, 2^4) of either sign, later limbs at most half an ulp of the one before; the two-limb
// operands are the first two limbs of the same numbers. For each loop, the minimum and the median of
// the samples of the time per operation (per evaluation for Horner, per determinant for det3), in
// nanoseconds; the load average before and after. Compiled without contraction and with kairn::fma.
#define KAIRN_EXPERIMENTAL_UNVERIFIED
#include <kairn/experimental/expansion4.hpp>
#include <kairn/kairn.hpp>

#define KAIRN_E4_INLINE KAIRN_FORCEINLINE
#include "../experiments/expansion4/cpp/rn4.hpp"

#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <limits>
#include <random>
#include <string>
#include <vector>

#if defined(__unix__) || defined(__APPLE__)
#include <stdlib.h>
#endif

namespace {

double loadavg1() {
    double l[3] = {-1, -1, -1};
#if defined(__unix__) || defined(__APPLE__)
    if (getloadavg(l, 3) < 1) return -1;
#endif
    return l[0];
}

// The number types, on arrays of K limbs: the library's four limbs, the probe's, the library's two.
template <class T>
struct Lib4 {
    static constexpr int K = 4;
    using N = kairn::Expansion<T, 4>;
    static KAIRN_FORCEINLINE N load(const T* x) {
        N a;
        for (int i = 0; i < K; ++i) a.limb[i] = x[i];
        return a;
    }
    static KAIRN_FORCEINLINE void store(T* z, const N& a) {
        for (int i = 0; i < K; ++i) z[i] = a.limb[i];
    }
    static KAIRN_FORCEINLINE void add(const T* x, const T* y, T* z) { store(z, load(x) + load(y)); }
    static KAIRN_FORCEINLINE void sub(const T* x, const T* y, T* z) { store(z, load(x) - load(y)); }
    static KAIRN_FORCEINLINE void mul(const T* x, const T* y, T* z) { store(z, load(x) * load(y)); }
    static KAIRN_FORCEINLINE void sqr(const T* x, T* z) { store(z, kairn::square(load(x))); }
};
template <class T>
struct Probe4 {
    static constexpr int K = 4;
    static KAIRN_FORCEINLINE void add(const T* x, const T* y, T* z) { e4rn::add4(x, y, z); }
    static KAIRN_FORCEINLINE void sub(const T* x, const T* y, T* z) { e4rn::sub4(x, y, z); }
    static KAIRN_FORCEINLINE void mul(const T* x, const T* y, T* z) { e4rn::mul4(x, y, z); }
    static KAIRN_FORCEINLINE void sqr(const T* x, T* z) { e4rn::sqr4(x, z); }
};
template <class T>
struct Lib2 {
    static constexpr int K = 2;
    using N = kairn::Expansion<T, 2>;
    static KAIRN_FORCEINLINE N load(const T* x) {
        N a;
        a.limb[0] = x[0];
        a.limb[1] = x[1];
        return a;
    }
    static KAIRN_FORCEINLINE void store(T* z, const N& a) {
        z[0] = a.limb[0];
        z[1] = a.limb[1];
    }
    static KAIRN_FORCEINLINE void add(const T* x, const T* y, T* z) { store(z, load(x) + load(y)); }
    static KAIRN_FORCEINLINE void sub(const T* x, const T* y, T* z) { store(z, load(x) - load(y)); }
    static KAIRN_FORCEINLINE void mul(const T* x, const T* y, T* z) { store(z, load(x) * load(y)); }
    // Two limbs have no square of their own: x * x.
    static KAIRN_FORCEINLINE void sqr(const T* x, T* z) { store(z, load(x) * load(x)); }
};

// The loops (experiments/expansion4/bench/loops.hpp), on arrays of K limbs per number.
template <class T, class N>
struct Loops {
    static constexpr int K = N::K;
    static void add_tp(const T* x, const T* y, T* z, int n) {
        for (int i = 0; i < n; ++i) N::add(x + K * i, y + K * i, z + K * i);
    }
    static void mul_tp(const T* x, const T* y, T* z, int n) {
        for (int i = 0; i < n; ++i) N::mul(x + K * i, y + K * i, z + K * i);
    }
    static void sqr_tp(const T* x, const T*, T* z, int n) {
        for (int i = 0; i < n; ++i) N::sqr(x + K * i, z + K * i);
    }
    static void add_lat(const T* x, const T*, T* z, int n) {
        T a[K], t[K];
        for (int k = 0; k < K; ++k) a[k] = z[k];
        for (int i = 0; i < n; ++i) {
            N::add(a, x + K * i, t);
            for (int k = 0; k < K; ++k) a[k] = t[k];
        }
        for (int k = 0; k < K; ++k) z[k] = a[k];
    }
    static void mul_lat(const T* x, const T*, T* z, int n) {
        T a[K], t[K];
        for (int k = 0; k < K; ++k) a[k] = z[k];
        for (int i = 0; i < n; ++i) {
            N::mul(a, x + K * i, t);
            for (int k = 0; k < K; ++k) a[k] = t[k];
        }
        for (int k = 0; k < K; ++k) z[k] = a[k];
    }
    static void sqr_lat(const T*, const T*, T* z, int n) {
        T a[K], t[K];
        for (int k = 0; k < K; ++k) a[k] = z[k];
        for (int i = 0; i < n; ++i) {
            N::sqr(a, t);
            for (int k = 0; k < K; ++k) a[k] = t[k];
        }
        for (int k = 0; k < K; ++k) z[k] = a[k];
    }
    static void horner(const T* x, const T* c, T* z, int n) {
        for (int i = 0; i < n; ++i) {
            T a[K], t[K];
            for (int k = 0; k < K; ++k) a[k] = c[k];
            for (int d = 1; d <= 8; ++d) {
                N::mul(a, x + K * i, t);
                N::add(t, c + K * d, a);
            }
            for (int k = 0; k < K; ++k) z[K * i + k] = a[k];
        }
    }
    static void det3(const T* x, const T*, T* z, int n) {
        for (int i = 0; i < n; ++i) {
            const T* m = x + 9 * K * i;
            const T *a = m, *b = m + K, *c = m + 2 * K, *d = m + 3 * K, *e = m + 4 * K, *f = m + 5 * K,
                    *g = m + 6 * K, *h = m + 7 * K, *k = m + 8 * K;
            T p1[K], p2[K], m1[K], m2[K], m3[K], s[K], t[K];
            N::mul(e, k, p1);
            N::mul(f, h, p2);
            N::sub(p1, p2, m1);
            N::mul(d, k, p1);
            N::mul(f, g, p2);
            N::sub(p1, p2, m2);
            N::mul(d, h, p1);
            N::mul(e, g, p2);
            N::sub(p1, p2, m3);
            N::mul(a, m1, p1);
            N::mul(b, m2, p2);
            N::sub(p1, p2, s);
            N::mul(c, m3, p1);
            N::add(s, p1, t);
            for (int q = 0; q < K; ++q) z[K * i + q] = t[q];
        }
    }
};

// Random normalized four-limb numbers (experiments/expansion4/bench/bench_main.cpp, nearest).
template <class T>
void make(std::mt19937_64& g, int elo, int ehi, bool pos, T* x) {
    std::uniform_real_distribution<double> uni(0, 1);
    const int e = elo + int(g() % unsigned(ehi - elo + 1));
    x[0] = T(std::ldexp(1 + uni(g), e));
    if (!pos && (g() & 1)) x[0] = -x[0];
    x[1] = x[2] = x[3] = 0;
    for (int i = 1; i < 4; ++i) {
        const T h = x[i - 1];
        const int sh = int(g() % 3);
        const T ulp = std::nextafter(std::fabs(h), std::numeric_limits<T>::infinity()) - std::fabs(h);
        T t = T(std::ldexp(double(ulp) * 0.5 * uni(g), -sh));
        if (g() & 1) t = -t;
        volatile T c = h + t;
        if (c != h) t = 0;
        x[i] = t;
        if (t == 0) break;
    }
}

// The operands, four limbs per number; take(K) keeps the first K limbs of each.
template <class T>
struct Data {
    std::vector<T> x, y, ones, mats, xs, coef;
    static std::vector<T> take(const std::vector<T>& v, int k) {
        std::vector<T> out;
        for (std::size_t i = 0; i < v.size(); i += 4)
            for (int j = 0; j < k; ++j) out.push_back(v[i + j]);
        return out;
    }
    Data take(int k) const { return {take(x, k), take(y, k), take(ones, k), take(mats, k), take(xs, k), take(coef, k)}; }
};
template <class T>
Data<T> data(int n, std::uint64_t seed) {
    std::mt19937_64 g(seed);
    Data<T> d;
    d.x.resize(4 * n), d.y.resize(4 * n), d.ones.resize(4 * n), d.mats.resize(36 * n), d.xs.resize(4 * n);
    d.coef.resize(36);
    std::uniform_real_distribution<double> uni(-1, 1);
    for (int i = 0; i < n; ++i) {
        make(g, -4, 3, false, &d.x[4 * i]);
        make(g, -4, 3, false, &d.y[4 * i]);
        d.ones[4 * i] = T(1 + std::ldexp(uni(g), -10));  // a multiplier near 1, one limb
        for (int k = 0; k < 9; ++k) make(g, -2, 2, false, &d.mats[36 * i + 4 * k]);
        make(g, -1, -1, false, &d.xs[4 * i]);  // |x| in [1/2, 1)
    }
    for (int k = 0; k < 9; ++k) make(g, -3, 1, false, &d.coef[4 * k]);
    return d;
}

struct Res {
    double mn, med;
};
template <class T>
using Fn = void (*)(const T*, const T*, T*, int);

template <class T>
Res time_loop(Fn<T> f, const T* a, const T* b, T* z, int k, int n, int samples, bool chain) {
    std::vector<double> t;
    t.reserve(samples);
    for (int s = -5; s < samples; ++s) {  // 5 warm-up runs
        if (chain) {
            z[0] = T(1);
            for (int i = 1; i < k; ++i) z[i] = 0;
        }
        const auto t0 = std::chrono::steady_clock::now();
        f(a, b, z, n);
        const auto t1 = std::chrono::steady_clock::now();
        if (s >= 0) t.push_back(std::chrono::duration<double, std::nano>(t1 - t0).count() / n);
    }
    std::sort(t.begin(), t.end());
    return {t.front(), t[t.size() / 2]};
}

template <class T>
void run_all(const char* tname, int samples, int n) {
    const Data<T> d4 = data<T>(n, 7), d2 = d4.take(2);
    std::vector<T> z(36 * n);
    using L4 = Loops<T, Lib4<T>>;
    using P4 = Loops<T, Probe4<T>>;
    using L2 = Loops<T, Lib2<T>>;
    struct Row {
        const char* name;
        Fn<T> f[3];
        int which;  // 0 x, y; 1 x; 2 ones, chain; 3 chain on z; 4 horner; 5 det3
    };
    const Row rows[] = {
        {"add  throughput", {&L4::add_tp, &P4::add_tp, &L2::add_tp}, 0},
        {"mul  throughput", {&L4::mul_tp, &P4::mul_tp, &L2::mul_tp}, 0},
        {"sqr  throughput", {&L4::sqr_tp, &P4::sqr_tp, &L2::sqr_tp}, 1},
        {"add  latency", {&L4::add_lat, &P4::add_lat, &L2::add_lat}, 1},
        {"mul  latency", {&L4::mul_lat, &P4::mul_lat, &L2::mul_lat}, 2},
        {"sqr  latency", {&L4::sqr_lat, &P4::sqr_lat, &L2::sqr_lat}, 3},
        {"Horner deg 8 (16 ops)", {&L4::horner, &P4::horner, &L2::horner}, 4},
        {"det 3x3 (14 ops)", {&L4::det3, &P4::det3, &L2::det3}, 5},
    };
    std::printf("\n%s: ns per operation (Horner: per evaluation, det: per determinant); min / median of %d "
                "samples of %d\n",
                tname, samples, n);
    std::printf("%-24s %17s %17s %17s %10s %10s\n", "", "Expansion<T, 4>", "probe (rn4.hpp)", "Expansion<T, 2>",
                "4 / probe", "4 / 2");
    for (const Row& r : rows) {
        std::printf("%-24s", r.name);
        double mins[3];
        for (int k = 0; k < 3; ++k) {
            const Data<T>& d = k == 2 ? d2 : d4;
            const int limbs = k == 2 ? 2 : 4;
            const T *a = nullptr, *b = nullptr;
            bool chain = false;
            switch (r.which) {
                case 0: a = d.x.data(), b = d.y.data(); break;
                case 1: a = d.x.data(), b = d.y.data(), chain = std::string(r.name).find("latency") != std::string::npos; break;
                case 2: a = d.ones.data(), chain = true; break;
                case 3: chain = true; break;
                case 4: a = d.xs.data(), b = d.coef.data(); break;
                case 5: a = d.mats.data(); break;
            }
            const Res res = time_loop<T>(r.f[k], a, b, z.data(), limbs, n, samples, chain);
            mins[k] = res.mn;
            std::printf(" %8.2f / %6.2f", res.mn, res.med);
        }
        std::printf(" %10.2f %10.2f\n", mins[0] / mins[1], mins[0] / mins[2]);
    }
    double cs = 0;  // a checksum, so that nothing is left out
    for (T v : z) cs += std::isfinite(double(v)) ? double(v) : 0;
    std::printf("(checksum %.6g)\n", cs);
}

}  // namespace

int main(int argc, char** argv) {
    const int samples = argc > 1 ? std::atoi(argv[1]) : 300;
    const int n = argc > 2 ? std::atoi(argv[2]) : 512;
    std::printf("Expansion<T, 4> (EXPERIMENTAL, NOT VERIFIED), the probe's rn4.hpp and Expansion<T, 2>\n");
#if defined(KAIRN_BENCH_FLAGS)
    std::printf("compiler and flags: %s\n", KAIRN_BENCH_FLAGS);
#endif
    std::printf("load average (1 min) before: %.2f\n", loadavg1());
    {  // about a second of work first, so that the core runs at its full clock from the first row
        const Data<double> d = data<double>(n, 3);
        std::vector<double> z(4 * n);
        const auto t0 = std::chrono::steady_clock::now();
        while (std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() < 1.0)
            Loops<double, Lib4<double>>::mul_tp(d.x.data(), d.y.data(), z.data(), n);
    }
    run_all<double>("binary64", samples, n);
    run_all<float>("binary32", samples, n);
    std::printf("\nload average (1 min) after: %.2f\n", loadavg1());
    return 0;
}
