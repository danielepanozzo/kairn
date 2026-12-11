// The operation of api.upward_k.units: ../upward/units_b.cpp for the round-up interval of K limbs, at
// K = 5 (the generic kernels, flattened with GCC), built into the same program as
// ../upward/units_a.cpp (built with UPWARD_TEST_K_LIMBS), which holds the scopes and runs the same
// probes. Requires the rounding mode upward set by kairn::upward::Scope and the options of
// docs/concepts/upward.md (GCC and Clang -frounding-math).
//
// Each function gives the head of the upper bound, u0, of an operation of
// kairn::upward::Interval<double, 5> on points: the exact (1 + 2^-52)^2 = 1 + 2^-51 + 2^-104 has the
// head 1 + 3 2^-52 rounded upward and 1 + 2^-51 to nearest (the later limbs the rest), and the sum
// 1 + 2^-60 the head 1 + 2^-52 upward and 1 to nearest, as the one-limb probes' upper bounds. With
// the marker, which compiles whatever the header says of the kernels.
#include <kairn/upward_k.hpp>

#include <array>

#include "../upward/units.hpp"

namespace {
constexpr int K = 5;
using I = kairn::upward::Interval<double, K>;
I point(double x) noexcept {
    double p[2 * K] = {};
    p[0] = x;
    p[1] = -x;
    return I::from_limbs(p);
}
double head(const I& z) noexcept {
    double p[2 * K];
    z.to_limbs(p);
    return p[0];
}
}  // namespace

double units::mul(double x, double y) noexcept { return head(kairn::unverified(point(x)) * point(y)); }

double units::add(double x, double y) noexcept { return head(kairn::unverified(point(x)) + point(y)); }

double units::mul_number(double x, double t) noexcept { return head(kairn::unverified(point(x)) * t); }

double units::held_mul(double x, double y) noexcept {
    kairn::upward::Scope up;
    return mul(x, y);
}

void units::square_array(double x, double* z, int n) noexcept {
    using kairn::upward::View;
    constexpr int most = 16;
    double xu[K][most], xn[K][most], zu[K - 1][most], zn[K][most];
    const int m = n < most ? n : most;
    for (int i = 0; i < m; ++i) {
        xu[0][i] = x;
        xn[0][i] = -x;
        for (int k = 1; k < K; ++k) xu[k][i] = xn[k][i] = 0.0;
    }
    const auto count = static_cast<std::size_t>(m);
    std::array<const double*, K> vu, vn;
    std::array<double*, K> wu, wn;
    for (std::size_t k = 0; k < std::size_t(K); ++k) {
        vu[k] = xu[k];
        vn[k] = xn[k];
        wu[k] = k == 0 ? z : zu[k - 1];
        wn[k] = zn[k];
    }
    const View<const double, K> v(vu, vn, count);
    kairn::upward::mul(View<double, K>(wu, wn, count), kairn::unverified(v), v);
}

const void* units::zero_address() noexcept { return nullptr; }
