// A timing probe (not the library's benchmark, bench/): the generic networks traced from the
// reference model (gen_unrolled.hpp, made by py/gen_cpp.py), as the interval's two lanes at once (a
// vector of two doubles, as the library's two-limb kernels hold them) and as one lane, and a round-up
// ball prototype (Ball-A of the README), against kairn::upward::Interval<double, 2>, the experimental
// four-limb interval and kairn::Ball<double, 2>. Throughput of z[i] = x[i] op y[i] over arrays of
// 1024 elements (best of 9 trials of 2000 passes), and the latency of a chain s = s + x[i]. Positive
// operands for the products (the case table of the interval product is not written: the generic
// products here are its first case only, a lower bound of its cost; the library's product pays its
// whole table). AArch64 only (NEON vectors of two doubles). Build from the repository's root, after
// generating the networks (gen_unrolled.hpp is not committed: about 200 KB of generated code):
//   python3 experiments/upward-k/py/gen_cpp.py > experiments/upward-k/cpp/gen_unrolled.hpp
//   clang++ -std=c++20 -O3 -DNDEBUG -ffp-contract=off -frounding-math -Iinclude \
//       experiments/upward-k/cpp/timing.cpp -o <scratch>/timing
#define KAIRN_EXPERIMENTAL_UNVERIFIED 1   // the experimental four-limb header, timed for comparison
#include <kairn/ball.hpp>
#include <kairn/experimental/upward4.hpp>
#include <kairn/upward.hpp>
#include <kairn/upward2.hpp>

#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstring>
#include <random>
#include <vector>

#include "gen_unrolled.hpp"

namespace {

using kup::D2;
namespace ku = kairn::upward;
namespace u4 = kairn::experimental::upward4;

constexpr int kN = 1024;
constexpr int kReps = 2000;

#define BARRIER() asm volatile("" ::: "memory")

template <class F>
double best_ns(F&& f, int per_pass = kN) {
    double best = 1e30;
    for (int t = 0; t < 9; ++t) {
        const auto t0 = std::chrono::steady_clock::now();
        for (int r = 0; r < kReps; ++r) {
            f();
            BARRIER();
        }
        const auto t1 = std::chrono::steady_clock::now();
        best = std::min(best, std::chrono::duration<double, std::nano>(t1 - t0).count() / (double(kReps) * per_pass));
    }
    return best;
}

// --- Operands (made under the rounding mode upward) ---------------------------------------------------

double ulp_of(double a) {
    const double m = std::fabs(a);
    return std::nextafter(m, INFINITY) - m;
}

// a canonical upper expansion of k limbs with head h: each tail in (-ulp/4, 0] of the limb above
void tails(std::mt19937_64& g, double h, int k, double* out) {
    std::uniform_real_distribution<double> U(0.0, 1.0);
    out[0] = h;
    for (int i = 1; i < k; ++i) out[i] = out[i - 1] == 0 ? 0.0 : -U(g) * ulp_of(out[i - 1]) * 0.25;
}

// k-limb intervals with positive bounds: U = (u_0..), N = (n_0..), the lower bound -(n_0 + ..)
struct IntervalData {
    int k;
    std::vector<double> u, n;   // [i * k + j]
};
IntervalData make_intervals(int k, std::uint64_t seed) {
    std::mt19937_64 g(seed);
    std::uniform_real_distribution<double> U(1.0, 2.0);
    IntervalData d{k, std::vector<double>(kN * k), std::vector<double>(kN * k)};
    for (int i = 0; i < kN; ++i) {
        const double h = std::ldexp(U(g), int(g() % 40) - 20);
        tails(g, h, k, &d.u[i * k]);
        tails(g, -h + h * 0x1p-20, k, &d.n[i * k]);
    }
    return d;
}

bool canonical_lane(const double* z, int k) {
    for (int j = 0; j + 1 < k; ++j)
        if (z[j] + z[j + 1] != z[j]) return false;
    return true;
}

// --- The generic interval (two lanes in one vector) ----------------------------------------------------

template <int K>
struct GI {
    D2 z[K];
};

// the fallback, cold: the head and the rounded sum of the rest (two limbs) padded with zeros
template <int K>
[[gnu::noinline, gnu::cold]] void fallback(D2* z) {
    D2 s = z[K - 1];
    for (int j = K - 2; j >= 1; --j) s = z[j] + s;
    const D2 a = z[0] + s;
    const D2 t1 = (z[0] - a) + s, t2 = (s - a) + z[0];
    z[0] = a;
    z[1] = vminq_f64(t1, t2);
    for (int j = 2; j < K; ++j) z[j] = D2{0.0, 0.0};
}

template <int K>
KUP_INLINE bool canonical_v(const D2* z) {
    if constexpr (K <= 2) {
        return true;   // the last pair is upper-normalized by construction
    } else {
        uint64x2_t ok = vceqq_f64(z[0] + z[1], z[0]);
        for (int j = 1; j + 2 < K; ++j) ok = vandq_u64(ok, vceqq_f64(z[j] + z[j + 1], z[j]));
        return vminvq_u32(vreinterpretq_u32_u64(ok)) != 0;
    }
}

template <int K, bool M2>
KUP_INLINE void gi_add(const D2* x, const D2* y, D2* z) {
    if constexpr (M2) kup::Net<K>::add_m2(x, y, z);
    else kup::Net<K>::add(x, y, z);
    if (!canonical_v<K>(z)) [[unlikely]] fallback<K>(z);
}

// the first case of the product (both intervals positive): lane U = Ux Uy, lane N = (-Ny) Nx
template <int K>
KUP_INLINE void gi_mul_pos(const D2* x, const D2* y, D2* z) {
    D2 a[K], b[K];
    for (int j = 0; j < K; ++j) {
        a[j] = D2{vgetq_lane_f64(x[j], 0), -vgetq_lane_f64(y[j], 1)};
        b[j] = D2{vgetq_lane_f64(y[j], 0), vgetq_lane_f64(x[j], 1)};
    }
    kup::Net<K>::mul(a, b, z);
    if (!canonical_v<K>(z)) [[unlikely]] fallback<K>(z);
}

template <int K>
std::vector<D2> pack(const IntervalData& d) {
    std::vector<D2> v(kN * K);
    for (int i = 0; i < kN * K; ++i) v[i] = D2{d.u[i], d.n[i]};
    return v;
}

// --- The round-up ball prototype (Ball-A): a k-limb centre (one lane) and a radius -----------------------

template <int K>
[[gnu::noinline, gnu::cold]] void fallback1(double* z) {
    double s = z[K - 1];
    for (int j = K - 2; j >= 1; --j) s = z[j] + s;
    const double a = z[0] + s;
    const double t1 = (z[0] - a) + s, t2 = (s - a) + z[0];
    z[0] = a;
    z[1] = std::fmin(t1, t2);
    for (int j = 2; j < K; ++j) z[j] = 0.0;
}

template <int K>
KUP_INLINE void check1(double* z) {
    if constexpr (K > 2) {
        bool ok = true;
        for (int j = 0; j + 2 < K; ++j) ok &= (z[j] + z[j + 1] == z[j]);
        if (!ok) [[unlikely]] fallback1<K>(z);
    }
}

// constants of the prototype (placeholders of the size the measurements give; not proved)
constexpr double kA = 0x1p-200, kB = 0x1p-1060;

template <int K>
KUP_INLINE void ball_add(const double* cx, double rx, const double* cy, double ry, double* cz, double& rz) {
    kup::Net<K>::add(cx, cy, cz);
    check1<K>(cz);
    const double mag = std::fabs(cx[0]) + std::fabs(cy[0]);
    rz = (rx + ry) + std::fma(kA, mag, kB);
}

template <int K>
KUP_INLINE void ball_mul(const double* cx, double rx, const double* cy, double ry, double* cz, double& rz) {
    kup::Net<K>::mul(cx, cy, cz);
    check1<K>(cz);
    const double ax = std::fabs(cx[0]), ay = std::fabs(cy[0]);
    const double t = std::fma(ax, ry, std::fma(ay, rx, rx * ry));
    rz = std::fma(kA, ax * ay, t + kB);
}

struct BallData {
    std::vector<double> c;
    std::vector<double> r;
};
template <int K>
BallData make_balls(std::uint64_t seed) {
    const IntervalData d = make_intervals(K, seed);
    BallData b{d.u, std::vector<double>(kN)};
    for (int i = 0; i < kN; ++i) b.r[i] = std::fabs(d.u[i * K]) * 0x1p-150;
    return b;
}

double g_sink = 0;

template <int K>
void run_generic(bool m2) {
    std::vector<D2> x, y, z(kN * K);
    std::vector<double> cz(kN * K), rz(kN);
    double ns_add, ns_mul, ns_chain, ns_badd, ns_bmul;
    {
        ku::Scope scope;
        x = pack<K>(make_intervals(K, 1));
        y = pack<K>(make_intervals(K, 2));
        if (m2) {
            ns_add = best_ns([&] {
                for (int i = 0; i < kN; ++i) gi_add<K, true>(&x[i * K], &y[i * K], &z[i * K]);
            });
        } else {
            ns_add = best_ns([&] {
                for (int i = 0; i < kN; ++i) gi_add<K, false>(&x[i * K], &y[i * K], &z[i * K]);
            });
        }
        ns_mul = best_ns([&] {
            for (int i = 0; i < kN; ++i) gi_mul_pos<K>(&x[i * K], &y[i * K], &z[i * K]);
        });
        ns_chain = best_ns([&] {
            GI<K> s{};
            for (int j = 0; j < K; ++j) s.z[j] = x[j];
            for (int i = 1; i < kN; ++i) {
                GI<K> t;
                if (m2) gi_add<K, true>(s.z, &x[i * K], t.z);
                else gi_add<K, false>(s.z, &x[i * K], t.z);
                s = t;
            }
            g_sink += vgetq_lane_f64(s.z[0], 0);
        });
        const BallData bx = make_balls<K>(3), by = make_balls<K>(4);
        ns_badd = best_ns([&] {
            for (int i = 0; i < kN; ++i) ball_add<K>(&bx.c[i * K], bx.r[i], &by.c[i * K], by.r[i], &cz[i * K], rz[i]);
        });
        ns_bmul = best_ns([&] {
            for (int i = 0; i < kN; ++i) ball_mul<K>(&bx.c[i * K], bx.r[i], &by.c[i * K], by.r[i], &cz[i * K], rz[i]);
        });
    }
    g_sink += vgetq_lane_f64(z[0], 0) + cz[0] + rz[0];
    std::printf("| generic interval, k = %d%s | %.2f | %.2f | %.2f |\n", K, m2 ? " (m = k-2)" : "", ns_add, ns_mul,
                ns_chain);
    if (!m2) std::printf("| round-up ball prototype (Ball-A), k = %d | %.2f | %.2f | |\n", K, ns_badd, ns_bmul);
}

void run_library() {
    using I2 = ku::Interval<double, 2>;
    std::vector<I2> x(kN), y(kN), z(kN);
    std::vector<u4::Interval> x4(kN), y4(kN), z4(kN);
    double a2, m2, c2, a4, m4, c4;
    {
        ku::Scope scope;
        const IntervalData dx = make_intervals(2, 1), dy = make_intervals(2, 2);
        for (int i = 0; i < kN; ++i) {
            const double px[4] = {dx.u[2 * i], dx.n[2 * i], dx.u[2 * i + 1], dx.n[2 * i + 1]};
            const double py[4] = {dy.u[2 * i], dy.n[2 * i], dy.u[2 * i + 1], dy.n[2 * i + 1]};
            x[i] = I2::from_limbs(px);
            y[i] = I2::from_limbs(py);
        }
        const IntervalData ex = make_intervals(4, 1), ey = make_intervals(4, 2);
        for (int i = 0; i < kN; ++i) {
            double px[8], py[8];
            for (int j = 0; j < 4; ++j) {
                px[2 * j] = ex.u[4 * i + j];
                px[2 * j + 1] = ex.n[4 * i + j];
                py[2 * j] = ey.u[4 * i + j];
                py[2 * j + 1] = ey.n[4 * i + j];
            }
            x4[i] = u4::Interval::from_limbs(px);
            y4[i] = u4::Interval::from_limbs(py);
        }
        a2 = best_ns([&] {
            for (int i = 0; i < kN; ++i) z[i] = x[i] + y[i];
        });
        m2 = best_ns([&] {
            for (int i = 0; i < kN; ++i) z[i] = kairn::unverified(x[i]) * y[i];
        });
        c2 = best_ns([&] {
            I2 s = x[0];
            for (int i = 1; i < kN; ++i) s = s + x[i];
            z[0] = s;
        });
        a4 = best_ns([&] {
            for (int i = 0; i < kN; ++i) z4[i] = x4[i] + y4[i];
        });
        m4 = best_ns([&] {
            for (int i = 0; i < kN; ++i) z4[i] = x4[i] * y4[i];
        });
        c4 = best_ns([&] {
            u4::Interval s = x4[0];
            for (int i = 1; i < kN; ++i) s = s + x4[i];
            z4[0] = s;
        });
    }
    std::printf("| library kairn::upward::Interval<double, 2> | %.2f | %.2f | %.2f |\n", a2, m2, c2);
    std::printf("| experimental four-limb interval (upward4.hpp) | %.2f | %.2f | %.2f |\n", a4, m4, c4);

    // kairn::Ball<double, 2>, rounding to nearest (no scope)
    using B2 = kairn::Ball<double, 2>;
    std::vector<B2> bx(kN), by(kN), bz(kN);
    {
        const BallData dx = make_balls<2>(3), dy = make_balls<2>(4);
        for (int i = 0; i < kN; ++i) {
            bx[i] = B2(kairn::Expansion<double, 2>::from_limbs(&dx.c[2 * i]), dx.r[i]);
            by[i] = B2(kairn::Expansion<double, 2>::from_limbs(&dy.c[2 * i]), dy.r[i]);
        }
    }
    const double ba = best_ns([&] {
        for (int i = 0; i < kN; ++i) bz[i] = bx[i] + by[i];
    });
    const double bm = best_ns([&] {
        for (int i = 0; i < kN; ++i) bz[i] = bx[i] * by[i];
    });
    const double bc = best_ns([&] {
        B2 s = bx[0];
        for (int i = 1; i < kN; ++i) s = s + bx[i];
        bz[0] = s;
    });
    std::printf("| library kairn::Ball<double, 2> (to nearest) | %.2f | %.2f | %.2f |\n", ba, bm, bc);
    g_sink += z[0].upper() + bz[0].radius();
}

// the generic k = 2 interval sum (m = k - 2) against the library's, bit for bit; the product's lanes
void check_k2() {
    using I2 = ku::Interval<double, 2>;
    ku::Scope scope;
    const IntervalData dx = make_intervals(2, 11), dy = make_intervals(2, 12);
    int same_add = 0, same_mul = 0;
    for (int i = 0; i < kN; ++i) {
        const double px[4] = {dx.u[2 * i], dx.n[2 * i], dx.u[2 * i + 1], dx.n[2 * i + 1]};
        const double py[4] = {dy.u[2 * i], dy.n[2 * i], dy.u[2 * i + 1], dy.n[2 * i + 1]};
        const I2 a = I2::from_limbs(px), b = I2::from_limbs(py);
        double lib[4], lmul[4];
        (a + b).to_limbs(lib);
        (kairn::unverified(a) * b).to_limbs(lmul);
        const D2 x[2] = {D2{px[0], px[1]}, D2{px[2], px[3]}}, y[2] = {D2{py[0], py[1]}, D2{py[2], py[3]}};
        D2 z[2], w[2];
        gi_add<2, true>(x, y, z);
        gi_mul_pos<2>(x, y, w);
        const double gen[4] = {vgetq_lane_f64(z[0], 0), vgetq_lane_f64(z[0], 1), vgetq_lane_f64(z[1], 0),
                               vgetq_lane_f64(z[1], 1)};
        const double gmul[4] = {vgetq_lane_f64(w[0], 0), vgetq_lane_f64(w[0], 1), vgetq_lane_f64(w[1], 0),
                                vgetq_lane_f64(w[1], 1)};
        same_add += std::memcmp(lib, gen, sizeof lib) == 0;
        same_mul += std::memcmp(lmul, gmul, sizeof lmul) == 0;
    }
    std::printf("k = 2 against the library, bit for bit: sum %d of %d, product (positive operands) %d of %d\n",
                same_add, kN, same_mul, kN);
}

}  // namespace

int main() {
    check_k2();
    std::printf("| type | x + y (ns) | x * y, positive (ns) | chain s + x (ns) |\n|---|---|---|---|\n");
    run_library();
    run_generic<2>(true);
    run_generic<2>(false);
    run_generic<3>(false);
    run_generic<4>(false);
    run_generic<4>(true);
    run_generic<6>(false);
    run_generic<8>(false);
    std::printf("(sink %g)\n", g_sink);
    return 0;
}
