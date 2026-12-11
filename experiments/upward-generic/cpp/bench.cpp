// The speed of the template's kernels (upward_generic.hpp, the register form: one interval at a time,
// its two lanes in one register) at K = 3, 4, 6, 8, against the shipped kernels of four limbs
// (kairn/upward4.hpp, include/kairn/gen/upward4.hpp, the same form): add, mul, sqr, add_num, mul_num.
//
// Two measures per kernel, in ns per operation (the least of 7 runs):
//   throughput  z[i] = x[i] op y[i] over arrays of 1024 intervals (independent operations);
//   latency     z = z op y[i], each result the next operand (a chain).
// The operands are positive intervals (no zero inside: one case of the product's table, the
// branches predictable), random K-limb upper expansions of values in [1, 2) (the farthest later
// limbs kept within the admissible range), widths about 2^-30 relative; the chains keep their values
// near 1 (y near 1 for the products, near 0 for the sums; sqr's chain is on [1, 1], which stays
// [1, 1]: the operations are the same, no value is subnormal).
//
// Before timing, the K = 4 template and the shipped kernels are compared on the operands (bitwise for
// add, mul, sqr; by value for add_num and mul_num): a difference stops the program.
//
// Build (from the repository root; -frounding-math and no contraction, as the library's kernels):
//   clang++ -std=c++20 -O2 -frounding-math -ffp-contract=off -Iinclude -Iexperiments/upward-generic/cpp \
//       experiments/upward-generic/cpp/bench.cpp -o bench            (arm64; x86-64: add -mavx2 -mfma)
#include <algorithm>
#include <array>
#include <cfenv>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <random>
#include <string>
#include <vector>

#include "kairn/upward4.hpp"
#include "upward_generic.hpp"
// -DUG_PRINTED: the template printed from the description (include/kairn/gen/upward_generic.hpp since
// step G5; GENERATOR.md) too, its rows beside the prototype's, and its K = 4 kernels checked against
// the shipped ones as the prototype's are.
#ifdef UG_PRINTED
#include "kairn/gen/upward_generic.hpp"
namespace ugp = ::kairn::gen::upward_generic;
#endif

#pragma STDC FENV_ACCESS ON

namespace sh = kairn::gen::upward;
using O = ug::RegOps;
using V = O::V;

static constexpr int N = 1024;
static std::mt19937_64 rng(12345);
static double uni() { return std::uniform_real_distribution<double>(0, 1)(rng); }

// An upper expansion of K limbs with head h > 0: each later limb in (-gap, 0], gap = h - pred(h)
// (exact: a power of two times a number of [0.5, 1)).
template <int K>
static std::array<double, K> limbs(double h) {
    std::array<double, K> b;
    b[0] = h;
    for (int i = 1; i < K; ++i) {
        const double prev = b[i - 1];
        if (prev == 0) {
            b[i] = 0;
            continue;
        }
        const double gap = std::fabs(prev) - std::nextafter(std::fabs(prev), 0.0);
        b[i] = -gap * (0.5 + 0.25 * uni());
        if (uni() < 0.1) b[i] = 0;
    }
    return b;
}
// A positive interval [a, b] around c, relative width about w: U the upper expansion of b, N that of -a.
template <int K>
static std::array<V, K> interval(double c, double w) {
    const double hb = c * (1 + w * (0.5 + uni())), ha = c * (1 - w * (0.5 + uni()));
    const std::array<double, K> u = limbs<K>(hb), n = limbs<K>(-ha);
    std::array<V, K> r;
    for (int i = 0; i < K; ++i) r[i] = O::make(u[i], n[i]);
    return r;
}
template <int K>
static std::array<V, K> thin_one() {
    std::array<V, K> r;
    r[0] = O::make(1.0, -1.0);
    for (int i = 1; i < K; ++i) r[i] = O::zero();
    return r;
}

enum Op { ADD, MUL, SQR, ADD_NUM, MUL_NUM, NOP };
static const char* ONAME[NOP] = {"add", "mul", "sqr", "add_num", "mul_num"};

template <int K>
struct Data {
    std::vector<std::array<V, K>> x, y, z, cy;   // cy: the chain's operands
    std::vector<double> t, ct;
    Data() : x(N), y(N), z(N), cy(N), t(N), ct(N) {
        for (int i = 0; i < N; ++i) {
            x[i] = interval<K>(1 + uni(), std::ldexp(1.0, -30));
            y[i] = interval<K>(1 + uni(), std::ldexp(1.0, -30));
            t[i] = 1 + uni();
        }
    }
    void chain_for(Op op) {
        for (int i = 0; i < N; ++i) {
            if (op == ADD) cy[i] = interval<K>(std::ldexp(1.0, -20) * (0.5 + uni()), std::ldexp(1.0, -30));
            else cy[i] = interval<K>(1 + std::ldexp(uni() - 0.5, -20), std::ldexp(1.0, -40));
            ct[i] = op == ADD_NUM ? std::ldexp(uni() - 0.5, -20) : 1 + std::ldexp(uni() - 0.5, -20);
        }
    }
};

template <int K>
struct Gen {
    using KK = ug::Kernels<O, K>;
    static UG_INLINE std::array<V, K> op(Op o, const std::array<V, K>& x, const std::array<V, K>& y, double t) {
        switch (o) {
        case ADD: return KK::add(x, y);
        case MUL: return KK::mul(x, y);
        case SQR: return KK::sqr(x);
        case ADD_NUM: return KK::add_num(x, t);
        default: return KK::mul_num(x, t);
        }
    }
};
#ifdef UG_PRINTED
template <int K>
struct Printed {
    using KK = ugp::Kernels<ugp::RegOps, K>;
    static UG_INLINE std::array<V, K> op(Op o, const std::array<V, K>& x, const std::array<V, K>& y, double t) {
        switch (o) {
        case ADD: return KK::add(x, y);
        case MUL: return KK::mul(x, y);
        case SQR: return KK::sqr(x);
        case ADD_NUM: return KK::add_num(x, t);
        default: return KK::mul_num(x, t);
        }
    }
};
#endif
struct Shipped {
    static UG_INLINE std::array<V, 4> op(Op o, const std::array<V, 4>& x, const std::array<V, 4>& y, double t) {
        std::array<V, 4> z;
        switch (o) {
        case ADD: sh::upward_add_4(x[0], x[1], x[2], x[3], y[0], y[1], y[2], y[3], z[0], z[1], z[2], z[3]); break;
        case MUL: sh::upward_mul_4(x[0], x[1], x[2], x[3], y[0], y[1], y[2], y[3], z[0], z[1], z[2], z[3]); break;
        case SQR: sh::upward_sqr_4(x[0], x[1], x[2], x[3], z[0], z[1], z[2], z[3]); break;
        case ADD_NUM: sh::upward_add_num_4(x[0], x[1], x[2], x[3], t, z[0], z[1], z[2], z[3]); break;
        default: sh::upward_mul_num_4(x[0], x[1], x[2], x[3], t, z[0], z[1], z[2], z[3]); break;
        }
        return z;
    }
};

// One timed loop per operation (the operation a template argument: one loop body each).
template <class Impl, int K, Op o>
__attribute__((noinline)) static void through(Data<K>& d, int reps) {
    for (int r = 0; r < reps; ++r)
        for (int i = 0; i < N; ++i) d.z[i] = Impl::op(o, d.x[i], d.y[i], d.t[i]);
}
template <class Impl, int K, Op o>
__attribute__((noinline)) static std::array<V, K> chain(Data<K>& d, int reps, std::array<V, K> z) {
    for (int r = 0; r < reps; ++r)
        for (int i = 0; i < N; ++i) z = Impl::op(o, z, d.cy[i], d.ct[i]);
    return z;
}

static double now() {
    return std::chrono::duration<double>(std::chrono::steady_clock::now().time_since_epoch()).count();
}
template <class F>
static double best_ns(F f, int reps) {
    double best = 1e30;
    for (int run = 0; run < 7; ++run) {
        const double t0 = now();
        f(reps);
        const double t1 = now();
        best = std::min(best, (t1 - t0) * 1e9 / (static_cast<double>(reps) * N));
    }
    return best;
}
static volatile double sink;

template <class Impl, int K, Op o>
static void measure(Data<K>& d, double& tp, double& lat) {
    d.chain_for(o);
    // about 0.1 s a run
    int reps = 1;
    for (;;) {
        const double t0 = now();
        through<Impl, K, o>(d, reps);
        if (now() - t0 > 0.05 || reps > (1 << 24)) break;
        reps *= 2;
    }
    tp = best_ns([&](int r) { through<Impl, K, o>(d, r); }, reps);
    const std::array<V, K> z0 = o == SQR ? thin_one<K>() : (o == ADD || o == ADD_NUM ? d.x[0] : d.x[1]);
    lat = best_ns(
        [&](int r) {
            const std::array<V, K> z = chain<Impl, K, o>(d, r, z0);
            sink = O::upper(z[0]);
        },
        reps / 2 > 0 ? reps / 2 : 1);
    sink = O::upper(d.z[N - 1][0]);
}

struct Row {
    double tp[NOP], lat[NOP];
};

template <class Impl, int K>
static Row row() {
    Data<K> d;
    Row r{};
    measure<Impl, K, ADD>(d, r.tp[ADD], r.lat[ADD]);
    measure<Impl, K, MUL>(d, r.tp[MUL], r.lat[MUL]);
    measure<Impl, K, SQR>(d, r.tp[SQR], r.lat[SQR]);
    measure<Impl, K, ADD_NUM>(d, r.tp[ADD_NUM], r.lat[ADD_NUM]);
    measure<Impl, K, MUL_NUM>(d, r.tp[MUL_NUM], r.lat[MUL_NUM]);
    return r;
}

static bool same(V a, V b) {
    const double au = O::upper(a), an = O::nlower(a), bu = O::upper(b), bn = O::nlower(b);
    auto eqd = [](double p, double q) { return (p != p && q != q) || std::memcmp(&p, &q, sizeof p) == 0; };
    return eqd(au, bu) && eqd(an, bn);
}
static long double value(const std::array<V, 4>& z, bool up) {
    long double s = 0;
    for (int i = 3; i >= 0; --i) s += up ? O::upper(z[i]) : O::nlower(z[i]);   // a check of agreement only
    return s;
}

int main() {
    std::fesetround(FE_UPWARD);
    // The check: K = 4 template against the shipped kernels on the operands.
    {
        Data<4> d;
        long diff = 0;
        for (int o = 0; o < NOP; ++o)
            for (int i = 0; i < N; ++i) {
                const auto a = Gen<4>::op(static_cast<Op>(o), d.x[i], d.y[i], d.t[i]);
                const auto b = Shipped::op(static_cast<Op>(o), d.x[i], d.y[i], d.t[i]);
#ifdef UG_PRINTED
                const auto p = Printed<4>::op(static_cast<Op>(o), d.x[i], d.y[i], d.t[i]);
#endif
                bool eq = true;
                if (o == ADD_NUM || o == MUL_NUM) {
                    eq = value(a, true) == value(b, true) && value(a, false) == value(b, false);
#ifdef UG_PRINTED
                    eq = eq && value(p, true) == value(b, true) && value(p, false) == value(b, false);
#endif
                } else {
                    for (int l = 0; l < 4; ++l) eq = eq && same(a[l], b[l]);
#ifdef UG_PRINTED
                    for (int l = 0; l < 4; ++l) eq = eq && same(p[l], b[l]);
#endif
                }
                if (!eq) ++diff;
            }
        if (diff) {
            std::printf("the K = 4 template differs from the shipped kernels in %ld cases\n", diff);
            return 1;
        }
    }
#ifdef UG_PRINTED
    constexpr int NR = 9;
    Row rows[NR];
    const char* names[NR] = {"shipped upward4", "template K=3", "template K=4", "template K=6", "template K=8",
                             "printed K=3",     "printed K=4",  "printed K=6",  "printed K=8"};
    rows[5] = row<Printed<3>, 3>();
    rows[6] = row<Printed<4>, 4>();
    rows[7] = row<Printed<6>, 6>();
    rows[8] = row<Printed<8>, 8>();
#else
    constexpr int NR = 5;
    Row rows[NR];
    const char* names[NR] = {"shipped upward4", "template K=3", "template K=4", "template K=6", "template K=8"};
#endif
    rows[0] = row<Shipped, 4>();
    rows[1] = row<Gen<3>, 3>();
    rows[2] = row<Gen<4>, 4>();
    rows[3] = row<Gen<6>, 6>();
    rows[4] = row<Gen<8>, 8>();
    for (int m = 0; m < 2; ++m) {
        std::printf("%s, ns per operation (ratio to the shipped kernel of four limbs)\n", m == 0 ? "throughput" : "latency");
        std::printf("%-18s", "");
        for (int o = 0; o < NOP; ++o) std::printf(" %16s", ONAME[o]);
        std::printf("\n");
        for (int r = 0; r < NR; ++r) {
            std::printf("%-18s", names[r]);
            for (int o = 0; o < NOP; ++o) {
                const double v = m == 0 ? rows[r].tp[o] : rows[r].lat[o];
                const double s = m == 0 ? rows[0].tp[o] : rows[0].lat[o];
                char buf[64];
                std::snprintf(buf, sizeof buf, "%.2f (%.2f)", v, v / s);
                std::printf(" %16s", buf);
            }
            std::printf("\n");
        }
    }
    std::printf("bench done\n");
    return 0;
}
