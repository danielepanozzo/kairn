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
//
// Each for double, then for float (kairn::upward::Interval<T, 2>, T each of them): the states next to
// the gap under a head are those of the format, u = 2^-53 or 2^-24.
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

// The format of the cases that run, double or float, named in each line.
const char* format = "double";

// What ran reports exactly `expected` times (0 or 1), each reason containing `words`.
void expect_reports(const char* what, int before, int expected, const char* words) {
    const int made = calls - before;
    const bool reason_ok = expected == 0 || (last_reason && std::strstr(last_reason, words));
    std::snprintf(line, sizeof line, "%s (%s): %s (%d made%s%s)", what, format, expected ? "one report" : "no report",
                  made, made ? ": " : "", made && last_reason ? last_reason : "");
    expect(made == expected && reason_ok, line);
}

// Every operation is written with the marker, which compiles whatever gen/upward2.hpp says of its
// kernel. A result is stored to a volatile object, so that the operation is not removed.
using kairn::unverified;
volatile double sink = 0;
template <class T>
void keep(const kairn::upward::Interval<T, 2>& z) {
    T p[4] = {};
    z.to_limbs(p);
    sink = double(p[0]) + double(p[1]) + double(p[2]) + double(p[3]);
}
const char* const not_upward = "not upward";
const char* const not_canonical = "not canonical";

// The interval of the limbs (uh, nh, ul, nl), and whether building it reported (expected 0 or 1).
template <class T>
kairn::upward::Interval<T, 2> limbs(const char* what, T uh, T nh, T ul, T nl, int expected) {
    const T p[4] = {uh, nh, ul, nl};
    const int before = calls;
    const kairn::upward::Interval<T, 2> x = kairn::upward::Interval<T, 2>::from_limbs(p);
    expect_reports(what, before, expected, "from_limbs");
    return x;
}

template <class T>
void type_reports() {
    using I = kairn::upward::Interval<T, 2>;
    using U1 = kairn::upward::Interval<T>;
    using D = kairn::Interval<T, 2>;
    format = sizeof(T) == 8 ? "double" : "float";
    const int r = checks_on ? 1 : 0;
    // u, the unit roundoff of T: the gap under 1.
    constexpr T u = std::numeric_limits<T>::epsilon() / 2;
    volatile T v1 = 1, v2 = 2;
    const I x = limbs<T>("from_limbs of [1, 2]", 2, -1, 0, 0, 0);
    const I y = limbs<T>("from_limbs of [-1, 3 - 2^-60]", 3, 1, T(-0x1p-60), 0, 0);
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
    keep(I(unverified(T(v1)), T(v2)));
    keep(I(U1(unverified(T(v1)), T(v2))));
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
        keep(kairn::upward::from_interval(unverified(D(unverified(T(v1)), T(v2)))));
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
    const T inf = std::numeric_limits<T>::infinity(), nan = std::numeric_limits<T>::quiet_NaN();
    const T snan = std::numeric_limits<T>::signaling_NaN();
    limbs<T>("from_limbs of the empty set (NaN, NaN, NaN, NaN)", nan, nan, nan, nan, 0);
    limbs<T>("from_limbs of the empty set (NaN, NaN, 0, 0)", nan, nan, 0, 0, 0);
    limbs<T>("from_limbs of the whole line (+inf, +inf, 0, 0)", inf, inf, 0, 0, 0);
    limbs<T>("from_limbs of (+inf, -1, 0, 0), [1, +inf]", inf, -1, 0, 0, 0);
    limbs<T>("from_limbs of (1, -(1 - u), -2^-60, -2^-60), [1 - u + 2^-60, 1 - 2^-60]", 1, -(1 - u), T(-0x1p-60),
             T(-0x1p-60), 0);
    limbs<T>("from_limbs of one NaN head", 1, nan, 0, 0, r);
    limbs<T>("from_limbs of a head -inf", -inf, 0, 0, 0, r);
    limbs<T>("from_limbs of signaling NaNs", snan, snan, 0, 0, r);
    limbs<T>("from_limbs of a second limb positive", 1, -1, T(0x1p-60), 0, r);
    limbs<T>("from_limbs of a second limb as large as the gap u under its head", 1, -1, -u, 0, r);
    limbs<T>("from_limbs of a second limb beside an infinite head", inf, -1, -1, 0, r);
    limbs<T>("from_limbs of the empty set with a second limb 1", nan, nan, 1, 0, r);
    const I crossed = limbs<T>("from_limbs of crossed pairs, -n > u", 1, -3, 0, 0, r);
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
        keep(kairn::upward::from_interval(unverified(D(kairn::detail::kernel_result, kairn::Expansion<T, 2>(T(2)),
                                                       kairn::Expansion<T, 2>(T(1))))));
        expect_reports("the conversion of a default interval [2, 1], not canonical", before, r, "converted is not canonical");
        kairn::Expansion<T, 2> wide;
        wide.limb[0] = 1;
        wide.limb[1] = 1;
        before = calls;
        keep(kairn::upward::from_interval(unverified(D(kairn::detail::kernel_result, kairn::Expansion<T, 2>(T(0.5)), wide))));
        expect_reports("the conversion of a default interval whose upper bound (1, 1) is not canonical", before, r,
                       "converted is not canonical");
    }

    // The functions on arrays: from code that rounds to nearest, so that their own scopes set the
    // mode. Elements [1, 2], [-1, 3], the whole line, the empty set; a view is (uh, ul, nh, nl).
    T auh[4] = {2, 3, inf, nan}, aul[4] = {}, anh[4] = {-1, 1, inf, nan}, anl[4] = {};
    T zuh[4] = {}, zul[4] = {}, znh[4] = {}, znl[4] = {};
    using CV = kairn::upward::View<const T, 2>;
    using V = kairn::upward::View<T, 2>;
    const CV a(auh, aul, anh, anl, 4), a3(auh, aul, anh, anl, 3);
    const V z(zuh, zul, znh, znl, 4);
    before = calls;
    kairn::upward::add(z, unverified(a), a);
    kairn::upward::mul(z, unverified(a), a);
    T buh[4] = {2, 3, inf, nan}, bul[4] = {}, bnh[4] = {-1, 1, inf, nan}, bnl[4] = {};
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
    T cuh[4] = {1, 2}, cul[4] = {}, cnh[4] = {-3, -1}, cnl[4] = {};
    before = calls;
    kairn::upward::add(V(zuh, zul, znh, znl, 2), unverified(CV(cuh, cul, cnh, cnl, 2)), CV(auh, aul, anh, anl, 2));
    expect_reports("a function on arrays with an element that is not canonical", before, r, "not a canonical state");
}

}  // namespace

int main() {
    type_reports<double>();
    type_reports<float>();
    return summary(checks_on ? "api.upward2.checks" : "api.upward2.checks.off");
}
