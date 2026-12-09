// The operation of api.upward2.units: ../upward/units_b.cpp for the round-up interval of two limbs,
// built into the same program as ../upward/units_a.cpp (built with UPWARD_TEST_TWO_LIMBS), which
// holds the scopes and runs the same probes. Requires the rounding mode upward set by
// kairn::upward::Scope and the options of docs/concepts/upward.md (GCC and Clang -frounding-math).
//
// Each function gives the head of the upper bound, uh, of an operation of
// kairn::upward::Interval<double, 2> on points: the exact (1 + 2^-52)^2 = 1 + 2^-51 + 2^-104 has
// the head 1 + 3 2^-52 rounded upward and 1 + 2^-51 to nearest (the second limb the rest), and the
// sum 1 + 2^-60 the head 1 + 2^-52 upward and 1 to nearest, as the one-limb probes' upper bounds.
// With the marker, which compiles whatever gen/upward2.hpp says of the kernels.
#include <kairn/upward2.hpp>

#include "../upward/units.hpp"

namespace {
using I = kairn::upward::Interval<double, 2>;
I point(double x) noexcept {
    const double p[4] = {x, -x, 0.0, 0.0};
    return I::from_limbs(p);
}
double head(const I& z) noexcept {
    double p[4];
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
    double xuh[most], xul[most], xnh[most], xnl[most], zul[most], znh[most], znl[most];
    const int m = n < most ? n : most;
    for (int i = 0; i < m; ++i) {
        xuh[i] = x;
        xnh[i] = -x;
        xul[i] = xnl[i] = 0.0;
    }
    const View<const double, 2> v(xuh, xul, xnh, xnl, static_cast<std::size_t>(m));
    kairn::upward::mul(View<double, 2>(z, zul, znh, znl, static_cast<std::size_t>(m)), kairn::unverified(v), v);
}

const void* units::zero_address() noexcept { return nullptr; }
