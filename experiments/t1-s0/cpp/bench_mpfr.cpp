// Probe S0: a reference point for the timings, MPFR (test-only dependency) computing an interval the
// way an MPFR-based interval code would: each bound with its own directed rounding (two calls), at 106
// and 212 bits, on the same kind of operands as bench_ops.cpp (x, y in [1, 2) 2^e, e in [-10, 10];
// exp on x in [-20, 20]); ns per interval operation. Not a Kairn comparison target, only context.
#include <gmp.h>
#include <mpfr.h>

#include <chrono>
#include <cmath>
#include <cstdio>
#include <random>
#include <vector>

namespace {
constexpr int kN = 256;

template <class F>
double time_ns(F&& body) {
    using clk = std::chrono::steady_clock;
    long reps = 1;
    for (;;) {
        const auto t0 = clk::now();
        for (long r = 0; r < reps; ++r) body();
        if (std::chrono::duration<double>(clk::now() - t0).count() > 0.05) break;
        reps *= 2;
    }
    double best = 1e300;
    for (int t = 0; t < 5; ++t) {
        const auto t0 = clk::now();
        for (long r = 0; r < reps; ++r) body();
        best = std::min(best, std::chrono::duration<double>(clk::now() - t0).count());
    }
    return best / reps / kN * 1e9;
}
}  // namespace

int main() {
    std::mt19937_64 rng(7);
    std::printf("MPFR %s\n", mpfr_get_version());
    for (int prec : {106, 212}) {
        std::vector<__mpfr_struct> xs(kN), ys(kN), es(kN), los(kN), his(kN);
        auto x = [&](int i) { return &xs[i]; }; auto y = [&](int i) { return &ys[i]; };
        auto e = [&](int i) { return &es[i]; }; auto lo = [&](int i) { return &los[i]; };
        auto hi = [&](int i) { return &his[i]; };
        for (int i = 0; i < kN; ++i) {
            mpfr_inits2(prec, x(i), y(i), e(i), lo(i), hi(i), (mpfr_ptr) nullptr);
            mpfr_set_d(x(i), std::ldexp(1 + std::uniform_real_distribution<double>(0, 1)(rng), int(rng() % 21) - 10), MPFR_RNDN);
            mpfr_set_d(y(i), std::ldexp(1 + std::uniform_real_distribution<double>(0, 1)(rng), int(rng() % 21) - 10), MPFR_RNDN);
            mpfr_set_d(e(i), std::uniform_real_distribution<double>(-20, 20)(rng), MPFR_RNDN);
        }
        auto run = [&](const char* name, auto op) {
            std::printf("MPFR %3d bits, two directed roundings: %-6s %8.1f ns\n", prec, name, time_ns([&] {
                            for (int i = 0; i < kN; ++i) op(i);
                        }));
        };
        run("add", [&](int i) { mpfr_add(lo(i), x(i), y(i), MPFR_RNDD); mpfr_add(hi(i), x(i), y(i), MPFR_RNDU); });
        run("mul", [&](int i) { mpfr_mul(lo(i), x(i), y(i), MPFR_RNDD); mpfr_mul(hi(i), x(i), y(i), MPFR_RNDU); });
        run("div", [&](int i) { mpfr_div(lo(i), x(i), y(i), MPFR_RNDD); mpfr_div(hi(i), x(i), y(i), MPFR_RNDU); });
        run("sqrt", [&](int i) { mpfr_sqrt(lo(i), x(i), MPFR_RNDD); mpfr_sqrt(hi(i), x(i), MPFR_RNDU); });
        run("exp", [&](int i) { mpfr_exp(lo(i), e(i), MPFR_RNDD); mpfr_exp(hi(i), e(i), MPFR_RNDU); });
        for (int i = 0; i < kN; ++i) mpfr_clears(x(i), y(i), e(i), lo(i), hi(i), (mpfr_ptr) nullptr);
    }
    mpfr_free_cache();
    return 0;
}
