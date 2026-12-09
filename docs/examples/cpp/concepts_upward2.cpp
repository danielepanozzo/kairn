// The example of "The round-up interval", section "Two limbs" (docs/concepts/upward.md):
// kairn::upward::Interval<double, 2> of kairn/upward2.hpp, which requires the rounding mode upward
// set by kairn::upward::Scope and the options of docs/concepts/upward.md (GCC and Clang
// -frounding-math), and refuses MSVC. The self-check, which covers both types in a file that includes
// kairn/upward2.hpp; a sign that one limb cannot decide and two can; the conversions from and to the
// default Interval<double, 2> and to one limb; a function on arrays. The products are marked
// (kairn::unverified), which compiles whether or not their kernels are proved, so that the example
// does not depend on the proofs page's statuses. ctest builds it with kairn::upward and kairn::fma,
// with the build's flags and under each contraction setting (tests/api/upward2/CMakeLists.txt,
// api.example.concepts_upward2), and compares what it prints with concepts_upward2.txt, which the
// page shows; it also checks each result itself, against the exact values, and exits with 1 if one
// is not what the page says.
// --8<-- [start:include]
#include <kairn/upward2.hpp>   // includes kairn/upward.hpp
// --8<-- [end:include]

#include <kairn/kairn.hpp>

#include <cstdio>
#include <string>

#include "concepts_print.hpp"

namespace {

int failures = 0;

void check(bool ok, const char* what) {
    if (!ok) {
        std::printf("FAILED: %s\n", what);
        ++failures;
    }
}

using concepts::hex;

template <class I>
std::string text(const I& x) {
    if (x.is_empty()) return "empty";
    std::string s = "[" + hex(x.lower()) + ", " + hex(x.upper()) + "]";
    if (x.certainly_positive()) return s + ", certainly positive";
    if (x.certainly_negative()) return s + ", certainly negative";
    return s + ", contains zero";
}

// --8<-- [start:sign]
using U1 = kairn::upward::Interval<double>;      // one limb, Interval<double, 1>
using U2 = kairn::upward::Interval<double, 2>;   // two limbs

// x^2 - (1 + 2^-51) on x = [a, a], a = 1 + 2^-52: exactly 2^-104, but x^2 = 1 + 2^-51 + 2^-104
// needs 105 bits. Every operation runs inside the caller's kairn::upward::Scope.
U1 square_minus(const U1& x) { return x * x - (1 + 0x1p-51); }
U2 square_minus(const U2& x) { return kairn::unverified(x) * x - (1 + 0x1p-51); }
// --8<-- [end:sign]

}  // namespace

int main() {
    // --8<-- [start:self_test]
    // In a file that includes kairn/upward2.hpp, the self-check also checks the kernels of two limbs.
    const kairn::Status status = kairn::upward::self_test();
    if (!status) {
        std::fprintf(stderr, "kairn::upward::self_test: %s (%s)\n", status.message(), status.kernel);
        return 1;
    }
    // --8<-- [end:self_test]
    std::printf("kairn::upward::self_test(): %s\n", status.message());

    // --8<-- [start:sign_call]
    const double a = 1 + 0x1p-52;
    U1 r1;
    U2 r2;
    {
        kairn::upward::Scope up;
        r1 = square_minus(U1(a));
        r2 = square_minus(U2(a));
    }
    // lower(), upper() and the predicates are exact: any rounding mode.
    std::printf("one limb:  %s\n", text(r1).c_str());
    std::printf("two limbs: %s\n", text(r2).c_str());
    // --8<-- [end:sign_call]
    check(r1.contains(0.0) && r1.lower() <= 0x1p-104 && 0x1p-104 <= r1.upper(), "one limb contains 0 and 2^-104");
    check(r2.certainly_positive() && r2.lower() == 0x1p-104 && r2.upper() == 0x1p-104, "two limbs give 2^-104 exactly");

    // --8<-- [start:convert]
    // From the default Interval<double, 2> under the mode upward, back under rounding to nearest.
    const kairn::Interval<double, 2> d = kairn::Interval<double, 2>::from_bounds(1.0, 3.0);
    U2 y;
    double w = 0;
    {
        kairn::upward::Scope up;
        y = kairn::upward::from_interval(d);   // the same set, exactly
        y = kairn::upward::sqr(kairn::unverified(y)) - kairn::unverified(y) * 2.0;   // [1, 9] - [2, 6]
        w = kairn::upward::width(y);   // its width, rounded up
    }
    const kairn::Interval<double, 2> back = kairn::upward::to_interval(y);   // the same bounds
    const U1 one(y);   // one limb, exact: the narrowest interval of doubles that contains y
    std::printf("y:         %s, width %s\n", text(y).c_str(), hex(w).c_str());
    std::printf("back:      [%s, %s]\n", hex(back.lower().limb[0]).c_str(), hex(back.upper().limb[0]).c_str());
    std::printf("one limb:  %s\n", text(one).c_str());
    // --8<-- [end:convert]
    check(y.lower() == -5 && y.upper() == 7 && w == 12, "[1, 9] - [2, 6] is [-5, 7]");
    check(back.lower().limb[0] == -5 && back.upper().limb[0] == 7, "the conversion back keeps the bounds");
    check(one.lower() == -5 && one.upper() == 7, "the conversion to one limb keeps the bounds");

    // --8<-- [start:arrays]
    // [1, 1] and [-1, 2] in the four plain arrays of a View<double, 2>: the heads and the second limbs
    // of the upper bounds, then those of the lower bounds negated.
    double uh[2] = {1, 2}, ul[2] = {0, 0}, nh[2] = {-1, 1}, nl[2] = {0, 0};
    double zuh[2], zul[2], znh[2], znl[2];
    const kairn::upward::View<const double, 2> xs(uh, ul, nh, nl, 2);
    const kairn::upward::View<double, 2> zs(zuh, zul, znh, znl, 2);
    kairn::upward::add(zs, xs, xs);   // element by element; it holds its own scope
    for (int k = 0; k < 2; ++k)
        std::printf("x[%d] + x[%d]: [%s, %s]\n", k, k, hex(-znh[k]).c_str(), hex(zuh[k]).c_str());
    // --8<-- [end:arrays]
    check(zuh[0] == 2 && znh[0] == -2 && zuh[1] == 4 && znh[1] == 2, "[1, 1] + [1, 1] = [2, 2], [-1, 2] + [-1, 2] = [-2, 4]");
    check(zul[0] == 0 && znl[0] == 0 && zul[1] == 0 && znl[1] == 0, "the second limbs are zero");

    return failures == 0 ? 0 : 1;
}
