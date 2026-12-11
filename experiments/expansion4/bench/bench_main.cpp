// The speed of the two four-limb prototypes of Part B (experiments/expansion4/README.md), like for
// like: the number rounding to nearest (rn4.hpp) and the round-up number (ru4.hpp), the latter with
// the mode set once per loop, set and restored around each operation (kairn::upward::Scope), and
// around each operation with the register-only scope. EXPERIMENT.
//
//   bench4 [samples] [n]     default 300 samples of loops of n = 512 operations
//
// For each loop, the minimum and the median over the samples of the time per operation (per
// evaluation for Horner, per determinant for det3), in nanoseconds; the load average of the machine
// before and after. Operands: random four-limb numbers of each kind (normalized to nearest, or upper
// expansions), heads in [2^-4, 2^4) of either sign, gaps between limbs mostly small; one row of
// products of positive operands only (no negation in the round-up product); the latency chains: sums
// of such numbers, products by one-limb numbers in [1 - 2^-10, 1 + 2^-10], squares of 1.
#include "table.hpp"

#include <algorithm>
#include <cfenv>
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

using namespace e4bench;

static double loadavg1() {
    double l[3] = {-1, -1, -1};
#if defined(__unix__) || defined(__APPLE__)
    if (getloadavg(l, 3) < 1) return -1;
#endif
    return l[0];
}

template <class T>
struct Data {
    std::vector<T> x, y, ones, mats, xs, coef, z, xp, yp;
};

// random four-limb numbers: rn = normalized to nearest, ru = upper expansions (made under FE_UPWARD)
template <class T>
static void make(std::mt19937_64& g, bool ru, int elo, int ehi, bool pos, T* x) {
    std::uniform_real_distribution<double> uni(0, 1);
    const int e = elo + (int)(g() % (unsigned)(ehi - elo + 1));
    x[0] = (T)std::ldexp(1 + uni(g), e);
    if (!pos && (g() & 1)) x[0] = -x[0];
    x[1] = x[2] = x[3] = 0;
    std::fesetround(ru ? FE_UPWARD : FE_TONEAREST);
    for (int i = 1; i < 4; ++i) {
        const T h = x[i - 1];
        const int sh = (int)(g() % 3);
        T t;
        if (ru) {
            const T gap = h - std::nextafter(h, -std::numeric_limits<T>::infinity());
            t = (T)-std::ldexp((double)gap * (0.5 + 0.5 * uni(g)), -sh);
        } else {
            const T ulp = std::nextafter(std::fabs(h), std::numeric_limits<T>::infinity()) - std::fabs(h);
            t = (T)std::ldexp((double)ulp * 0.5 * uni(g), -sh);
            if (g() & 1) t = -t;
        }
        volatile T c = h + t;
        if (c != h) t = 0;
        x[i] = t;
        if (t == 0) break;
    }
    std::fesetround(FE_TONEAREST);
}

template <class T>
static Data<T> data(bool ru, int n, uint64_t seed) {
    std::mt19937_64 g(seed);
    Data<T> d;
    d.x.resize(4 * n), d.y.resize(4 * n), d.ones.resize(4 * n), d.mats.resize(36 * n), d.xs.resize(4 * n);
    d.coef.resize(36), d.z.resize(4 * n), d.xp.resize(4 * n), d.yp.resize(4 * n);
    for (int i = 0; i < n; ++i) {
        make(g, ru, -4, 3, false, &d.x[4 * i]);
        make(g, ru, -4, 3, false, &d.y[4 * i]);
        make(g, ru, -4, 3, true, &d.xp[4 * i]);
        make(g, ru, -4, 3, true, &d.yp[4 * i]);
        // a multiplier near 1, one limb (a number of either kind): 1 + r 2^-10, r in [-1, 1)
        std::uniform_real_distribution<double> uni(-1, 1);
        d.ones[4 * i] = (T)(1 + std::ldexp(uni(g), -10));
        d.ones[4 * i + 1] = d.ones[4 * i + 2] = d.ones[4 * i + 3] = 0;
        for (int k = 0; k < 9; ++k) make(g, ru, -2, 2, false, &d.mats[36 * i + 4 * k]);
        make(g, ru, -1, -1, false, &d.xs[4 * i]);   // |x| in [1/2, 1)
    }
    for (int k = 0; k < 9; ++k) make(g, ru, -3, 1, false, &d.coef[4 * k]);
    return d;
}

struct Res {
    double mn, med;
};

template <class T>
static Res time_loop(typename Table<T>::F f, const T* a, const T* b, T* z, int n, int samples, bool chain) {
    std::vector<double> t;
    t.reserve(samples);
    for (int s = -5; s < samples; ++s) {   // 5 warm-up runs
        if (chain) z[0] = (T)1, z[1] = z[2] = z[3] = 0;
        const auto t0 = std::chrono::steady_clock::now();
        f(a, b, z, n);
        const auto t1 = std::chrono::steady_clock::now();
        if (s >= 0) t.push_back(std::chrono::duration<double, std::nano>(t1 - t0).count() / n);
    }
    std::sort(t.begin(), t.end());
    return {t.front(), t[t.size() / 2]};
}

template <class T>
static void run_all(const char* tname, Table<T> rn, Table<T> ru, Table<T> rus, Table<T> rur, int samples, int n) {
    const Data<T> dn = data<T>(false, n, 7), du = data<T>(true, n, 7);
    std::vector<T> z(36 * n);
    struct Row {
        const char* name;
        typename Table<T>::F Table<T>::*f;
        int which;   // 0 x,y; 1 x only; 2 ones; 3 chain on z; 4 horner; 5 det3; 6 positive x, y
        int ops;     // operations per element
    };
    const Row rows[] = {
        {"add  throughput", &Table<T>::add_tp, 0, 1}, {"mul  throughput", &Table<T>::mul_tp, 0, 1},
        {"mul  throughput, x,y > 0", &Table<T>::mul_tp, 6, 1}, {"sqr  throughput", &Table<T>::sqr_tp, 1, 1},
        {"neg  throughput", &Table<T>::neg_tp, 1, 1}, {"add  latency", &Table<T>::add_lat, 1, 1},
        {"mul  latency", &Table<T>::mul_lat, 2, 1},   {"sqr  latency", &Table<T>::sqr_lat, 3, 1},
        {"Horner deg 8 (16 ops)", &Table<T>::horner, 4, 16}, {"det 3x3 (14 ops)", &Table<T>::det3, 5, 14},
    };
    std::printf("\n%s: ns per operation (Horner: per evaluation, det: per determinant); min / median of %d "
                "samples of %d\n",
                tname, samples, n);
    std::printf("%-24s %17s %17s %17s %17s %8s\n", "", "nearest", "round-up (1 scope)", "round-up (Scope/op)",
                "round-up (reg/op)", "ru/rn");
    const Table<T>* tabs[4] = {&rn, &ru, &rus, &rur};
    for (const Row& r : rows) {
        std::printf("%-24s", r.name);
        double mins[4];
        for (int k = 0; k < 4; ++k) {
            const Data<T>& d = k == 0 ? dn : du;
            const T *a = nullptr, *b = nullptr;
            bool chain = false;
            switch (r.which) {
                case 0: a = d.x.data(), b = d.y.data(); break;
                case 1: a = d.x.data(), b = d.y.data(); break;
                case 2: a = d.ones.data(), b = nullptr, chain = true; break;
                case 3: a = nullptr, b = nullptr, chain = true; break;
                case 4: a = d.xs.data(), b = d.coef.data(); break;
                case 5: a = d.mats.data(), b = nullptr; break;
                case 6: a = d.xp.data(), b = d.yp.data(); break;
            }
            if (r.which == 1 && std::string(r.name).find("latency") != std::string::npos) chain = true;
            const Res res = time_loop<T>(tabs[k]->*(r.f), a, b, z.data(), n, samples, chain);
            mins[k] = res.mn;
            std::printf(" %8.2f / %6.2f", res.mn, res.med);
        }
        std::printf(" %8.2f\n", mins[1] / mins[0]);
    }
    // a checksum, so that nothing is left out
    double cs = 0;
    for (T v : z) cs += std::isfinite((double)v) ? (double)v : 0;
    std::printf("(checksum %.6g)\n", cs);
}

int main(int argc, char** argv) {
    const int samples = argc > 1 ? std::atoi(argv[1]) : 300;
    const int n = argc > 2 ? std::atoi(argv[2]) : 512;
    std::printf("load average (1 min) before: %.2f\n", loadavg1());
    {   // about a second of work first, so that the core runs at its full clock from the first row
        const Data<double> d = data<double>(false, n, 3);
        std::vector<double> z(4 * n);
        const Table<double> t = table_rn_double();
        const auto t0 = std::chrono::steady_clock::now();
        while (std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() < 1.0)
            t.mul_tp(d.x.data(), d.y.data(), z.data(), n);
    }
    run_all<double>("binary64", table_rn_double(), table_ru_double(), table_rus_double(), table_rur_double(), samples, n);
    run_all<float>("binary32", table_rn_float(), table_ru_float(), table_rus_float(), table_rur_float(), samples, n);
    std::printf("\nload average (1 min) after: %.2f\n", loadavg1());
    return 0;
}
