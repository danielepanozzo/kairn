// api.upward4.checks, api.upward4.checks.off: the assertions of a checked build of
// <kairn/upward4.hpp>, the round-up interval of four limbs, reported through a
// KAIRN_ENVIRONMENT_FAILURE of the program's own that records the reason and returns (as
// ../upward2/checks.cpp for two limbs). Requires the rounding mode upward set by
// kairn::upward::Scope and the options of docs/concepts/upward.md (GCC and Clang -frounding-math).
//
// - api.upward4.checks (KAIRN_CHECKS 1): an operation that rounds reports outside any scope and in a
//   NearestScope, once per operation, and nothing in a Scope; the exact operations (the conversions
//   between 1, 2 and 4 limbs among them) and the functions on arrays report nothing outside a scope;
//   the conversion to the default type reports inside a Scope (it rounds to nearest) and not
//   outside; a state that is not canonical (a NaN head beside a number, a head -inf, a signaling
//   NaN, a later limb positive, too large for the limb before it or not zero after a zero limb, an
//   infinite head or a head MAX with a later limb that is not zero, a later limb that is not NaN nor
//   zero in the empty set, expansions crossed by their heads or only by their third limbs) reports
//   when from_limbs builds it and when an operation, exact or not, takes it, and a canonical one
//   (the empty set, the whole line, an unbounded side, four limbs each nonzero, expansions a gap of
//   2^-132 apart) does not; so does a default interval that is not canonical given to the
//   conversion; a function on arrays reports views of different lengths, an array written that
//   overlaps one read or another one written, and an element that is not canonical, and not the
//   same view written and read.
// - api.upward4.checks.off (KAIRN_CHECKS 0, KAIRN_TEST_CHECKS_OFF): none of them reports.
//
// Each for double, then for float (kairn::upward::Interval<T, 4>, T each of them): the states built
// from the gaps of the format are those of its precision (the struct states below), 2^-132 apart in
// binary64 and 2^-62 in binary32.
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
#include <kairn/upward4.hpp>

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

// Every operation is written with the marker, which compiles whatever gen/upward4.hpp says of its
// kernel. A result is stored to a volatile object, so that the operation is not removed.
using kairn::unverified;
volatile double sink = 0;
template <class T>
void keep(const kairn::upward::Interval<T, 4>& z) {
    T p[8] = {};
    z.to_limbs(p);
    double t = 0;
    for (const T v : p) t += double(v);
    sink = t;
}
const char* const not_upward = "not upward";
const char* const not_canonical = "not canonical";

// The interval of the limbs u0..u3 of the upper bound and n0..n3 of the negated lower bound, and
// whether building it reported (expected 0 or 1).
template <class T>
kairn::upward::Interval<T, 4> limbs(const char* what, const T (&u)[4], const T (&n)[4], int expected) {
    const T p[8] = {u[0], n[0], u[1], n[1], u[2], n[2], u[3], n[3]};
    const int before = calls;
    const kairn::upward::Interval<T, 4> x = kairn::upward::Interval<T, 4>::from_limbs(p);
    expect_reports(what, before, expected, "from_limbs");
    return x;
}

// The states of each format that its gaps decide: y, an upper expansion of four nonzero limbs;
// a = 1 - 2^-60 - 2^-131 (binary64) or 1 - 2^-30 - 2^-61 (binary32), its negation's expansion na,
// above it the upper expansion b_above (2^-132 or 2^-62 apart) and below it b_crossed, crossed by
// the third limbs only (a - 2^-131 or a - 2^-61); a third limb positive; a fourth limb as large as
// the gap under the third (2^-172 under 2^-120, 2^-83 under 2^-60); a second limb beside a head
// MAX, below the gap under MAX (2^971, 2^104).
template <class T>
struct states;
template <>
struct states<double> {
    static constexpr const char* y_name = "from_limbs of [-1, 3 - 2^-60 - 2^-120 - 2^-180]";
    static constexpr double y[4] = {3.0, -0x1p-60, -0x1p-120, -0x1p-180};
    static constexpr double na[4] = {-1 + 0x1p-53, -(0x1p-53 - 0x1p-60 - 0x1p-106), -(0x1p-106 - 0x1p-131), 0.0};
    static constexpr const char* above_name = "from_limbs of bounds 2^-132 apart, crossed by no limb";
    static constexpr double b_above[4] = {1.0, -0x1p-60, -0x1p-132, 0.0};
    static constexpr const char* crossed_name = "from_limbs of bounds crossed by their third limbs only, b = a - 2^-131";
    static constexpr double b_crossed[4] = {1.0, -0x1p-60, -0x1p-130, 0.0};
    static constexpr double third_positive[4] = {1.0, -0x1p-60, 0x1p-130, 0.0};
    static constexpr double fourth_gap[4] = {1.0, -0x1p-60, -0x1p-120, -0x1p-172};
    static constexpr double beside_max = -0x1p960;
};
template <>
struct states<float> {
    static constexpr const char* y_name = "from_limbs of [-1, 3 - 2^-30 - 2^-60 - 2^-90]";
    static constexpr float y[4] = {3.0f, -0x1p-30f, -0x1p-60f, -0x1p-90f};
    static constexpr float na[4] = {-1 + 0x1p-24f, -(0x1p-24f - 0x1p-30f - 0x1p-48f), -(0x1p-48f - 0x1p-61f), 0.0f};
    static constexpr const char* above_name = "from_limbs of bounds 2^-62 apart, crossed by no limb";
    static constexpr float b_above[4] = {1.0f, -0x1p-30f, -0x1p-62f, 0.0f};
    static constexpr const char* crossed_name = "from_limbs of bounds crossed by their third limbs only, b = a - 2^-61";
    static constexpr float b_crossed[4] = {1.0f, -0x1p-30f, -0x1p-60f, 0.0f};
    static constexpr float third_positive[4] = {1.0f, -0x1p-30f, 0x1p-60f, 0.0f};
    static constexpr float fourth_gap[4] = {1.0f, -0x1p-30f, -0x1p-60f, -0x1p-83f};
    static constexpr float beside_max = -0x1p100f;
};

template <class T>
void type_reports() {
    using I = kairn::upward::Interval<T, 4>;
    using U2 = kairn::upward::Interval<T, 2>;
    using U1 = kairn::upward::Interval<T>;
    using D = kairn::Interval<T, 2>;
    using F = states<T>;
    format = sizeof(T) == 8 ? "double" : "float";
    const int r = checks_on ? 1 : 0;
    volatile T v1 = 1, v2 = 2;
    const I x = limbs<T>("from_limbs of [1, 2]", {2, 0, 0, 0}, {-1, 0, 0, 0}, 0);
    const I y = limbs<T>(F::y_name, F::y, {1, 0, 0, 0}, 0);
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
    keep(kairn::upward::sqr(unverified(y)));
    expect_reports("the square outside any scope", before, r, not_upward);
    before = calls;
    keep(-unverified(x));
    keep(I(unverified(T(v1)), T(v2)));
    keep(I(unverified(U1(unverified(T(v1)), T(v2)))));
    keep(I(unverified(U2(unverified(T(v1)), T(v2)))));
    sink = U1(unverified(y)).upper();
    sink = unverified(U2(unverified(y))).upper();
    sink = unverified(x).is_empty() ? 1.0 : 0.0;
    sink = unverified(x).certainly_positive() ? 1.0 : 0.0;
    sink = unverified(x).certainly_negative() ? 1.0 : 0.0;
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
        keep(kairn::upward::from_interval<4>(unverified(D(unverified(T(v1)), T(v2)))));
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
    const T snan = std::numeric_limits<T>::signaling_NaN(), max = std::numeric_limits<T>::max();
    limbs<T>("from_limbs of the empty set, every limb NaN", {nan, nan, nan, nan}, {nan, nan, nan, nan}, 0);
    limbs<T>("from_limbs of the empty set (NaN, 0, 0, 0)", {nan, 0, 0, 0}, {nan, 0, 0, 0}, 0);
    limbs<T>("from_limbs of the whole line (+inf, 0, 0, 0)", {inf, 0, 0, 0}, {inf, 0, 0, 0}, 0);
    limbs<T>("from_limbs of [1, +inf]", {inf, 0, 0, 0}, {-1, 0, 0, 0}, 0);
    limbs<T>("from_limbs of [-MAX, MAX]", {max, 0, 0, 0}, {max, 0, 0, 0}, 0);
    limbs<T>(F::above_name, F::b_above, F::na, 0);
    limbs<T>("from_limbs of one NaN head", {1, 0, 0, 0}, {nan, 0, 0, 0}, r);
    limbs<T>("from_limbs of a head -inf", {-inf, 0, 0, 0}, {0, 0, 0, 0}, r);
    limbs<T>("from_limbs of signaling NaNs", {snan, 0, 0, 0}, {snan, 0, 0, 0}, r);
    limbs<T>("from_limbs of a second limb positive", {1, T(0x1p-60), 0, 0}, {-1, 0, 0, 0}, r);
    limbs<T>("from_limbs of a third limb positive", F::third_positive, {-1, 0, 0, 0}, r);
    limbs<T>("from_limbs of a fourth limb as large as the gap under the third", F::fourth_gap, {-1, 0, 0, 0}, r);
    limbs<T>("from_limbs of a third limb not zero after a zero second limb", {2, 0, 0, 0}, {-1, 0, T(-0x1p-60), 0}, r);
    limbs<T>("from_limbs of a fourth limb beside an infinite head", {inf, 0, 0, -1}, {-1, 0, 0, 0}, r);
    limbs<T>("from_limbs of a later limb beside a head MAX", {max, F::beside_max, 0, 0}, {max, 0, 0, 0}, r);
    limbs<T>("from_limbs of the empty set with a third limb 1", {nan, 0, 1, 0}, {nan, 0, 0, 0}, r);
    const I crossed = limbs<T>("from_limbs of crossed heads, -n0 > u0", {1, 0, 0, 0}, {-3, 0, 0, 0}, r);
    limbs<T>(F::crossed_name, F::b_crossed, F::na, r);
    {
        Scope s;
        before = calls;
        keep(unverified(crossed) + y);
        expect_reports("an interval sum of a state that is not canonical, in a Scope", before, r, not_canonical);
        before = calls;
        keep(unverified(y) * crossed);
        expect_reports("an interval product with a state that is not canonical, in a Scope", before, r, not_canonical);
        before = calls;
        sink = kairn::upward::radius(unverified(crossed));
        expect_reports("the radius of a state that is not canonical, in a Scope", before, r, not_canonical);
    }
    before = calls;
    sink = unverified(crossed).is_empty();
    expect_reports("is_empty() of a state that is not canonical", before, r, not_canonical);
    before = calls;
    keep(-unverified(crossed));
    expect_reports("the negation of a state that is not canonical", before, r, not_canonical);
    before = calls;
    {
        T p[4] = {};
        U2(unverified(crossed)).to_limbs(p);
        sink = p[0];
    }
    expect_reports("the conversion to two limbs of a state that is not canonical", before, r, not_canonical);
    {
        Scope s;
        before = calls;
        keep(kairn::upward::from_interval<4>(unverified(D(kairn::detail::kernel_result, kairn::Expansion<T, 2>(T(2)),
                                                          kairn::Expansion<T, 2>(T(1))))));
        expect_reports("the conversion of a default interval [2, 1], not canonical", before, r, "converted is not canonical");
        kairn::Expansion<T, 2> wide;
        wide.limb[0] = 1;
        wide.limb[1] = 1;
        before = calls;
        keep(kairn::upward::from_interval<4>(
            unverified(D(kairn::detail::kernel_result, kairn::Expansion<T, 2>(T(0.5)), wide))));
        expect_reports("the conversion of a default interval whose upper bound (1, 1) is not canonical", before, r,
                       "converted is not canonical");
    }

    // The functions on arrays: from code that rounds to nearest, so that their own scopes set the
    // mode. Elements [1, 2], [-1, 3], the whole line, the empty set; a view is (u0..u3, n0..n3).
    T au[4][4] = {{2, 3, inf, nan}, {}, {}, {}}, an[4][4] = {{-1, 1, inf, nan}, {}, {}, {}};
    T zu[4][4] = {}, zn[4][4] = {};
    using CV = kairn::upward::View<const T, 4>;
    using V = kairn::upward::View<T, 4>;
    const auto view = [](T (&u)[4][4], T (&n)[4][4], std::size_t m) {
        return V(u[0], u[1], u[2], u[3], n[0], n[1], n[2], n[3], m);
    };
    const CV a = view(au, an, 4), a3 = view(au, an, 3);
    const V z = view(zu, zn, 4);
    before = calls;
    kairn::upward::add(z, unverified(a), a);
    kairn::upward::mul(z, unverified(a), a);
    T bu[4][4] = {{2, 3, inf, nan}, {}, {}, {}}, bn[4][4] = {{-1, 1, inf, nan}, {}, {}, {}};
    const V b = view(bu, bn, 4);
    kairn::upward::sub(b, unverified(CV(b)), a);
    expect_reports("the functions on arrays, from rounding to nearest, and in place", before, 0, "");
    before = calls;
    kairn::upward::add(z, unverified(a3), a);
    expect_reports("a function on arrays with views of different lengths", before, r, "different lengths");
    before = calls;
    kairn::upward::add(V(au[0] + 1, zu[1], zu[2], zu[3], zn[0], zn[1], zn[2], zn[3], 3), unverified(view(au, an, 3)),
                       view(au, an, 3));
    expect_reports("a function on arrays whose array written overlaps one read", before, r, "overlaps");
    before = calls;
    kairn::upward::add(V(zu[0], zu[1], zu[2], zu[0] + 1, zn[0], zn[1], zn[2], zn[3], 2), unverified(view(au, an, 2)),
                       view(au, an, 2));
    expect_reports("a function on arrays whose two arrays written overlap", before, r, "overlaps");
    // (1, -3) crossed. Storage of four for a view of two, as for one and two limbs.
    T cu[4][4] = {{1, 2}, {}, {}, {}}, cn[4][4] = {{-3, -1}, {}, {}, {}};
    before = calls;
    kairn::upward::add(view(zu, zn, 2), unverified(view(cu, cn, 2)), view(au, an, 2));
    expect_reports("a function on arrays with an element that is not canonical", before, r, "not a canonical state");
}

}  // namespace

int main() {
    type_reports<double>();
    type_reports<float>();
    return summary(checks_on ? "api.upward4.checks" : "api.upward4.checks.off");
}
