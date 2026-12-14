// Probe S0: time of the prototypes against the existing operations of the same type (experiments only).
// Throughput loops: z[i] = op(x[i], y[i]) over arrays of 512 elements, repeated; the minimum over 7
// runs of about 50 ms each; ns per operation. The round-up types run inside one kairn::upward::Scope
// held around the whole loop. Operands: x, y positive (no branch on signs), x in [1, 2) 2^e with e in
// [-10, 10]; exp on x in [-20, 20]; every interval and ball a point (or near point, for the round-up
// types: the sum of its limbs). Usage: bench_ops [filter]
#include "dw_divsqrt.hpp"
#include "exp_proto.hpp"
#include "nearest_res.hpp"
#include "upward_res.hpp"

#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstring>
#include <random>
#include <string>
#include <type_traits>
#include <vector>

namespace {

constexpr int kN = 512;
volatile double g_sink;

template <class F>
double time_ns(F&& body) {
    using clk = std::chrono::steady_clock;
    // calibrate
    long reps = 1;
    for (;;) {
        const auto t0 = clk::now();
        for (long r = 0; r < reps; ++r) body();
        const double s = std::chrono::duration<double>(clk::now() - t0).count();
        if (s > 0.05) break;
        reps *= 2;
    }
    double best = 1e300;
    for (int t = 0; t < 7; ++t) {
        const auto t0 = clk::now();
        for (long r = 0; r < reps; ++r) body();
        const double s = std::chrono::duration<double>(clk::now() - t0).count();
        best = std::min(best, s);
    }
    return best / reps / kN * 1e9;
}

std::mt19937_64 rng(7);
double pos() { return std::ldexp(1.0 + std::uniform_real_distribution<double>(0, 1)(rng), int(rng() % 21) - 10); }
double tail(double h) { return std::ldexp(std::uniform_real_distribution<double>(-1, 1)(rng), std::ilogb(h) - 54); }

std::string filter;
void row(const char* type, const char* op, double ns) {
    if (!filter.empty() && std::string(type).find(filter) == std::string::npos) return;
    std::printf("%-28s %-26s %8.2f ns\n", type, op, ns);
    std::fflush(stdout);
}

void bench_expansion() {
    using X2 = kairn::Expansion<double, 2>;
    std::vector<X2> x(kN), y(kN), z(kN);
    std::vector<t1s0::dw::DW> a(kN), b(kN), c(kN);
    for (int i = 0; i < kN; ++i) {
        const double h0 = pos(), h1 = pos();
        a[i] = t1s0::dw::two_sum(h0, tail(h0));
        b[i] = t1s0::dw::two_sum(h1, tail(h1));
        x[i] = t1s0::nr::x2(a[i]);
        y[i] = t1s0::nr::x2(b[i]);
    }
    auto sink = [&] { double s = 0; for (auto& v : c) s += v.h; for (auto& v : z) s += v.limb[0]; g_sink = s; };
    row("Expansion<double,2>", "add (kairn)", time_ns([&] { for (int i = 0; i < kN; ++i) z[i] = x[i] + y[i]; sink(); }));
    row("Expansion<double,2>", "mul (kairn)", time_ns([&] { for (int i = 0; i < kN; ++i) z[i] = x[i] * y[i]; sink(); }));
    row("Expansion<double,2>", "div DWDivDW2 (JMP17 Alg.17)", time_ns([&] { for (int i = 0; i < kN; ++i) c[i] = t1s0::dw::div_dw2(a[i], b[i]); sink(); }));
    row("Expansion<double,2>", "div DWDivDW3 (JMP17 Alg.18)", time_ns([&] { for (int i = 0; i < kN; ++i) c[i] = t1s0::dw::div_dw3(a[i], b[i]); sink(); }));
    row("Expansion<double,2>", "div DWDivFP3 (by a double)", time_ns([&] { for (int i = 0; i < kN; ++i) c[i] = t1s0::dw::div_fp3(a[i], b[i].h); sink(); }));
    row("Expansion<double,2>", "sqrt SQRTDWtoDW (LLMPR23)", time_ns([&] { for (int i = 0; i < kN; ++i) c[i] = t1s0::dw::sqrt_dw(a[i]); sink(); }));
}

template <int K>
void bench_upward() {
    using E = kairn::upward::Interval<double, K>;
    std::vector<E> x(kN), y(kN), z(kN), e(kN);
    char name[64];
    std::snprintf(name, sizeof name, "upward::Interval<double,%d>", K);
    kairn::upward::Scope sc;
    for (int i = 0; i < kN; ++i) {
        const double h0 = pos(), h1 = pos();
        E A(h0), B(h1);
        for (int k = 1; k < K; ++k) {
            A = A + std::ldexp(tail(h0), -53 * (k - 1));
            B = B + std::ldexp(tail(h1), -53 * (k - 1));
        }
        x[i] = A;
        y[i] = B;
        e[i] = E(std::uniform_real_distribution<double>(-20, 20)(rng));
    }
    auto sink = [&] { double s = 0; for (auto& v : z) s += v.upper(); g_sink = s; };
    row(name, "add (kairn)", time_ns([&] { for (int i = 0; i < kN; ++i) z[i] = x[i] + y[i]; sink(); }));
    row(name, "mul (kairn)", time_ns([&] { for (int i = 0; i < kN; ++i) z[i] = x[i] * y[i]; sink(); }));
    row(name, "div (residual)", time_ns([&] { for (int i = 0; i < kN; ++i) z[i] = t1s0::up::div(x[i], y[i]); sink(); }));
    row(name, "sqrt (residual)", time_ns([&] { for (int i = 0; i < kN; ++i) z[i] = t1s0::up::sqrt(x[i]); sink(); }));
    row(name, "exp (composition)", time_ns([&] { for (int i = 0; i < kN; ++i) z[i] = t1s0::ex::exp(e[i]); sink(); }));
}

template <class E>
void bench_default(const char* name) {
    std::vector<E> x(kN), y(kN), z(kN), e(kN);
    for (int i = 0; i < kN; ++i) {
        const double h0 = pos(), h1 = pos();
        const auto a = t1s0::nr::x2(t1s0::dw::two_sum(h0, tail(h0)));
        const auto b = t1s0::nr::x2(t1s0::dw::two_sum(h1, tail(h1)));
        const auto ex = t1s0::nr::X2(std::uniform_real_distribution<double>(-20, 20)(rng));
        if constexpr (std::is_same_v<E, t1s0::nr::I2>) {
            x[i] = E::from_bounds(a, a);
            y[i] = E::from_bounds(b, b);
            e[i] = E::from_bounds(ex, ex);
        } else {
            x[i] = E(a);
            y[i] = E(b);
            e[i] = E(ex);
        }
    }
    auto sink = [&] { double s = 0; for (auto& v : z) s += v.upper().limb[0]; g_sink = s; };
    row(name, "add (kairn)", time_ns([&] { for (int i = 0; i < kN; ++i) z[i] = x[i] + y[i]; sink(); }));
    row(name, "mul (kairn)", time_ns([&] { for (int i = 0; i < kN; ++i) z[i] = x[i] * y[i]; sink(); }));
    row(name, "div (residual)", time_ns([&] { for (int i = 0; i < kN; ++i) z[i] = t1s0::nr::div(x[i], y[i]); sink(); }));
    row(name, "sqrt (residual)", time_ns([&] { for (int i = 0; i < kN; ++i) z[i] = t1s0::nr::sqrt(x[i]); sink(); }));
    row(name, "exp (composition)", time_ns([&] { for (int i = 0; i < kN; ++i) z[i] = t1s0::ex::exp(e[i]); sink(); }));
    if constexpr (std::is_same_v<E, t1s0::nr::I2>) {
        row(name, "div (through Ball, by bound)", time_ns([&] { for (int i = 0; i < kN; ++i) z[i] = t1s0::nr::div_via_ball(x[i], y[i]); sink(); }));
        row(name, "sqrt (through Ball, by bound)", time_ns([&] { for (int i = 0; i < kN; ++i) z[i] = t1s0::nr::sqrt_via_ball(x[i]); sink(); }));
        row(name, "exp (through Ball, by bound)", time_ns([&] { for (int i = 0; i < kN; ++i) z[i] = t1s0::ex::exp_via_ball(e[i]); sink(); }));
    }
}

}  // namespace

int main(int argc, char** argv) {
    if (argc > 1) filter = argv[1];
#if defined(__clang__)
    std::printf("compiler: clang %s\n", __clang_version__);
#elif defined(__GNUC__)
    std::printf("compiler: gcc %s\n", __VERSION__);
#endif
    bench_expansion();
    bench_default<t1s0::nr::I2>("Interval<double,2> (default)");
    bench_default<t1s0::nr::B2>("Ball<double,2> (default)");
    bench_upward<2>();
    bench_upward<4>();
    return 0;
}
