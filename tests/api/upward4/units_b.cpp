// The operation of api.upward4.units: ../upward/units_b.cpp for the round-up interval of four limbs,
// built into the same program as ../upward/units_a.cpp (built with UPWARD_TEST_FOUR_LIMBS), which
// holds the scopes and runs the same probes. Requires the rounding mode upward set by
// kairn::upward::Scope and the options of docs/concepts/upward.md (GCC and Clang -frounding-math).
//
// Each function gives the head of the upper bound, u0, of an operation of
// kairn::upward::Interval<double, 4> on points: the exact (1 + 2^-52)^2 = 1 + 2^-51 + 2^-104 has
// the head 1 + 3 2^-52 rounded upward and 1 + 2^-51 to nearest (the later limbs the rest), and the
// sum 1 + 2^-60 the head 1 + 2^-52 upward and 1 to nearest, as the one-limb probes' upper bounds.
// With the marker, which compiles whatever gen/upward4.hpp says of the kernels.
#include <kairn/upward4.hpp>

#include "../upward/units.hpp"

namespace {
using I = kairn::upward::Interval<double, 4>;
I point(double x) noexcept {
    const double p[8] = {x, -x, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0};
    return I::from_limbs(p);
}
double head(const I& z) noexcept {
    double p[8];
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
    double xu[4][most], xn[4][most], zu[3][most], zn[4][most];
    const int m = n < most ? n : most;
    for (int i = 0; i < m; ++i) {
        xu[0][i] = x;
        xn[0][i] = -x;
        for (int k = 1; k < 4; ++k) xu[k][i] = xn[k][i] = 0.0;
    }
    const auto count = static_cast<std::size_t>(m);
    const View<const double, 4> v(xu[0], xu[1], xu[2], xu[3], xn[0], xn[1], xn[2], xn[3], count);
    kairn::upward::mul(View<double, 4>(z, zu[0], zu[1], zu[2], zn[0], zn[1], zn[2], zn[3], count), kairn::unverified(v), v);
}

const void* units::zero_address() noexcept { return nullptr; }
