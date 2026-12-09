// api.upward2.checks, api.upward2.checks.off: the assertions of a checked build of
// <kairn/upward2.hpp>, the round-up interval of two limbs, reported through a
// KAIRN_ENVIRONMENT_FAILURE of the program's own that records the reason and returns (as
// ../upward/checks.cpp for one limb). Requires the rounding mode upward set by kairn::upward::Scope
// and the options of docs/concepts/upward.md (GCC and Clang -frounding-math).
//
// - api.upward2.checks (KAIRN_CHECKS 1): an operation that rounds reports outside any scope and in a
//   NearestScope, once per operation, and nothing in a Scope; the exact operations and the functions
//   on arrays report nothing outside a scope; the conversion to the default type reports inside a
//   Scope (it rounds to nearest) and not outside; a state that is not canonical (a NaN head beside a
//   number, a head -inf, a signaling NaN, a second limb positive or too large, crossed pairs, a
//   second limb that is not zero beside an infinite head or not NaN nor zero in the empty set)
//   reports when from_limbs builds it and when an operation, exact or not, takes it, and a canonical
//   one (the empty set, the whole line, an unbounded side) does not; so does a default interval that
//   is not canonical given to the conversion; a function on arrays reports views of different
//   lengths, an array written that overlaps one read or another one written, and an element that is
//   not canonical, and not the same view written and read.
// - api.upward2.checks.off (KAIRN_CHECKS 0, KAIRN_TEST_CHECKS_OFF): none of them reports.
#include <cstdio>
#include <cstring>

namespace {
int calls = 0;
const char* last_reason = nullptr;
void record(const char* reason) {
    ++calls;
    last_reason = reason;
}
}  // namespace

#define KAIRN_ENVIRONMENT_FAILURE(reason) record(reason)
#include <kairn/upward2.hpp>

#include "../upward/environment.hpp"

#if defined(KAIRN_TEST_CHECKS_OFF)
#if KAIRN_CHECKS != 0
#error "checks.cpp built with KAIRN_TEST_CHECKS_OFF tests a build without the checks: KAIRN_CHECKS must be 0"
#endif
constexpr bool checks_on = false;
#else
#if KAIRN_CHECKS != 1
#error "checks.cpp tests the checks of KAIRN_CHECKS: build it with KAIRN_CHECKS 1"
#endif
constexpr bool checks_on = true;
#endif

using namespace upward_test;
using kairn::upward::NearestScope;
using kairn::upward::Scope;

namespace {

char line[512];

// What ran reports exactly `expected` times (0 or 1), each reason containing `words`.
void expect_reports(const char* what, int before, int expected, const char* words) {
    const int made = calls - before;
    const bool reason_ok = expected == 0 || (last_reason && std::strstr(last_reason, words));
    std::snprintf(line, sizeof line, "%s: %s (%d made%s%s)", what, expected ? "one report" : "no report", made,
                  made ? ": " : "", made && last_reason ? last_reason : "");
    expect(made == expected && reason_ok, line);
}

// Every operation is written with the marker, which compiles whatever gen/upward2.hpp says of its
// kernel. A result is stored to a volatile object, so that the operation is not removed.
using I = kairn::upward::Interval<double, 2>;
using U1 = kairn::upward::Interval<double>;
using D = kairn::Interval<double, 2>;
using kairn::unverified;
volatile double sink = 0;
void keep(const I& z) {
    double p[4] = {};
    z.to_limbs(p);
    sink = p[0] + p[1] + p[2] + p[3];
}
const char* const not_upward = "not upward";
const char* const not_canonical = "not canonical";

// The interval of the limbs (uh, nh, ul, nl), and whether building it reported (expected 0 or 1).
I limbs(const char* what, double uh, double nh, double ul, double nl, int expected) {
    const double p[4] = {uh, nh, ul, nl};
    const int before = calls;
    const I x = I::from_limbs(p);
    expect_reports(what, before, expected, "from_limbs");
    return x;
}

void type_reports() {
    const int r = checks_on ? 1 : 0;
    volatile double v1 = 1, v2 = 2;
    const I x = limbs("from_limbs of [1, 2]", 2.0, -1.0, 0.0, 0.0, 0);
    const I y = limbs("from_limbs of [-1, 3 - 2^-60]", 3.0, 1.0, -0x1p-60, 0.0, 0);
    int before = calls;
    keep(unverified(x) + y);
    expect_reports("an interval sum outside any scope", before, r, not_upward);
    before = calls;
    keep(unverified(x) * 2.0);
    expect_reports("an interval times a number outside any scope", before, r, not_upward);
    before = calls;
    keep(1.0 - unverified(x));
    expect_reports("a number minus an interval outside any scope", before, r, not_upward);
    before = calls;
    sink = kairn::upward::width(unverified(x));
    expect_reports("the width outside any scope", before, r, not_upward);
    before = calls;
    keep(-unverified(x));
    keep(I(unverified(double(v1)), double(v2)));
    keep(I(U1(unverified(double(v1)), double(v2))));
    sink = U1(unverified(x)).upper();
    sink = unverified(x).is_empty() ? 1.0 : 0.0;
    sink = unverified(x).certainly_positive() ? 1.0 : 0.0;
    sink = unverified(x).contains_zero() ? 1.0 : 0.0;
    sink = unverified(x).lower();
    sink = x.is_finite() ? 1.0 : 0.0;
    sink = kairn::upward::to_interval(unverified(x)).upper().limb[0];
    expect_reports("the exact operations, and the conversion to the default type, outside any scope", before, 0, "");
    {
        Scope s;
        before = calls;
        keep(unverified(x) + y);
        keep(unverified(x) - y);
        keep(unverified(x) * y);
        keep(kairn::upward::sqr(unverified(x)));
        keep(unverified(x) + 0.5);
        keep(0.5 - unverified(x));
        keep(unverified(x) * 3.0);
        sink = kairn::upward::width(unverified(x)) + kairn::upward::radius(unverified(x));
        keep(kairn::upward::from_interval(unverified(D(unverified(double(v1)), double(v2)))));
        expect_reports("the operations that round, in a Scope", before, 0, "");
        {
            NearestScope n;
            before = calls;
            keep(unverified(x) * y);
            expect_reports("an interval product in a NearestScope inside a Scope", before, r, not_upward);
        }
        before = calls;
        sink = kairn::upward::to_interval(unverified(x)).upper().limb[0];
        expect_reports("the conversion to the default type inside a Scope", before, r, "not to nearest");
    }

    // States that are not canonical, and the canonical ones next to them.
    const double inf = std::numeric_limits<double>::infinity(), nan = std::numeric_limits<double>::quiet_NaN();
    const double snan = std::numeric_limits<double>::signaling_NaN();
    limbs("from_limbs of the empty set (NaN, NaN, NaN, NaN)", nan, nan, nan, nan, 0);
    limbs("from_limbs of the empty set (NaN, NaN, 0, 0)", nan, nan, 0.0, 0.0, 0);
    limbs("from_limbs of the whole line (+inf, +inf, 0, 0)", inf, inf, 0.0, 0.0, 0);
    limbs("from_limbs of (+inf, -1, 0, 0), [1, +inf]", inf, -1.0, 0.0, 0.0, 0);
    limbs("from_limbs of (1, -(1 - 2^-53), -2^-60, -2^-60), [1 - 2^-53 + 2^-60, 1 - 2^-60]", 1.0, -(1 - 0x1p-53),
          -0x1p-60, -0x1p-60, 0);
    limbs("from_limbs of one NaN head", 1.0, nan, 0.0, 0.0, r);
    limbs("from_limbs of a head -inf", -inf, 0.0, 0.0, 0.0, r);
    limbs("from_limbs of signaling NaNs", snan, snan, 0.0, 0.0, r);
    limbs("from_limbs of a second limb positive", 1.0, -1.0, 0x1p-60, 0.0, r);
    limbs("from_limbs of a second limb as large as the gap under its head", 1.0, -1.0, -0x1p-53, 0.0, r);
    limbs("from_limbs of a second limb beside an infinite head", inf, -1.0, -1.0, 0.0, r);
    limbs("from_limbs of the empty set with a second limb 1", nan, nan, 1.0, 0.0, r);
    const I crossed = limbs("from_limbs of crossed pairs, -n > u", 1.0, -3.0, 0.0, 0.0, r);
    {
        Scope s;
        before = calls;
        keep(unverified(crossed) + y);
        expect_reports("an interval sum of a state that is not canonical, in a Scope", before, r, not_canonical);
        before = calls;
        keep(unverified(y) * crossed);
        expect_reports("an interval product with a state that is not canonical, in a Scope", before, r, not_canonical);
    }
    before = calls;
    sink = unverified(crossed).is_empty();
    expect_reports("is_empty() of a state that is not canonical", before, r, not_canonical);
    before = calls;
    keep(-unverified(crossed));
    expect_reports("the negation of a state that is not canonical", before, r, not_canonical);
    {
        Scope s;
        before = calls;
        keep(kairn::upward::from_interval(unverified(D(kairn::detail::kernel_result, kairn::Expansion<double, 2>(2.0),
                                                       kairn::Expansion<double, 2>(1.0)))));
        expect_reports("the conversion of a default interval [2, 1], not canonical", before, r, "converted is not canonical");
        kairn::Expansion<double, 2> wide;
        wide.limb[0] = 1.0;
        wide.limb[1] = 1.0;
        before = calls;
        keep(kairn::upward::from_interval(unverified(D(kairn::detail::kernel_result, kairn::Expansion<double, 2>(0.5), wide))));
        expect_reports("the conversion of a default interval whose upper bound (1, 1) is not canonical", before, r,
                       "converted is not canonical");
    }

    // The functions on arrays: from code that rounds to nearest, so that their own scopes set the
    // mode. Elements [1, 2], [-1, 3], the whole line, the empty set; a view is (uh, ul, nh, nl).
    double auh[4] = {2, 3, inf, nan}, aul[4] = {}, anh[4] = {-1, 1, inf, nan}, anl[4] = {};
    double zuh[4] = {}, zul[4] = {}, znh[4] = {}, znl[4] = {};
    using CV = kairn::upward::View<const double, 2>;
    using V = kairn::upward::View<double, 2>;
    const CV a(auh, aul, anh, anl, 4), a3(auh, aul, anh, anl, 3);
    const V z(zuh, zul, znh, znl, 4);
    before = calls;
    kairn::upward::add(z, unverified(a), a);
    kairn::upward::mul(z, unverified(a), a);
    double buh[4] = {2, 3, inf, nan}, bul[4] = {}, bnh[4] = {-1, 1, inf, nan}, bnl[4] = {};
    const V b(buh, bul, bnh, bnl, 4);
    kairn::upward::sub(b, unverified(CV(b)), a);
    expect_reports("the functions on arrays, from rounding to nearest, and in place", before, 0, "");
    before = calls;
    kairn::upward::add(z, unverified(a3), a);
    expect_reports("a function on arrays with views of different lengths", before, r, "different lengths");
    before = calls;
    kairn::upward::add(V(auh + 1, zul, znh, znl, 3), unverified(CV(auh, aul, anh, anl, 3)), CV(auh, aul, anh, anl, 3));
    expect_reports("a function on arrays whose array written overlaps one read", before, r, "overlaps");
    before = calls;
    kairn::upward::add(V(zuh, zuh + 1, znh, znl, 2), unverified(CV(auh, aul, anh, anl, 2)), CV(auh, aul, anh, anl, 2));
    expect_reports("a function on arrays whose two arrays written overlap", before, r, "overlaps");
    // (1, -3) crossed. Storage of four for a view of two, as for one limb (GCC's -Warray-bounds on
    // the loop of registers, which never runs here).
    double cuh[4] = {1, 2}, cul[4] = {}, cnh[4] = {-3, -1}, cnl[4] = {};
    before = calls;
    kairn::upward::add(V(zuh, zul, znh, znl, 2), unverified(CV(cuh, cul, cnh, cnl, 2)), CV(auh, aul, anh, anl, 2));
    expect_reports("a function on arrays with an element that is not canonical", before, r, "not a canonical state");
}

}  // namespace

int main() {
    type_reports();
    return summary(checks_on ? "api.upward2.checks" : "api.upward2.checks.off");
}
