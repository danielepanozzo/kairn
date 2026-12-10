// The example of "The round-up interval", section "Four limbs" (docs/concepts/upward.md):
// kairn::upward::Interval<double, 4> of kairn/upward4.hpp, which requires the rounding mode upward
// set by kairn::upward::Scope and the options of docs/concepts/upward.md (GCC and Clang
// -frounding-math), and refuses MSVC. The self-check, which covers the three types in a file that
// includes kairn/upward4.hpp; a sign that two limbs cannot decide and four can; the conversions from
// and to the default Interval<double, 2> and to two limbs; a function on arrays. Every kernel of four
// limbs is proved, so no operation needs the marker kairn::unverified. ctest builds it with
// kairn::upward and kairn::fma, with the build's flags and under each contraction setting
// (tests/api/upward4/CMakeLists.txt, api.example.concepts_upward4), and compares what it prints with
// concepts_upward4.txt, which the page shows; it also checks each result itself, against the exact
// values, and exits with 1 if one is not what the page says.
// --8<-- [start:include]
#include <kairn/upward4.hpp>   // includes kairn/upward2.hpp and kairn/upward.hpp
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
using U2 = kairn::upward::Interval<double, 2>;   // two limbs
using U4 = kairn::upward::Interval<double, 4>;   // four limbs

// x^3 - (1 + 3 2^-52) - 3 2^-104 on x = [a, a], a = 1 + 2^-52: exactly 2^-156, but
// x^3 = 1 + 3 2^-52 + 3 2^-104 + 2^-156 needs 157 bits. Every operation runs inside the caller's
// kairn::upward::Scope.
U2 cube_minus(const U2& x) { return x * x * x - (1 + 0x3p-52) - 0x3p-104; }
U4 cube_minus(const U4& x) { return x * x * x - (1 + 0x3p-52) - 0x3p-104; }
// --8<-- [end:sign]

}  // namespace

int main() {
    // --8<-- [start:self_test]
    // In a file that includes kairn/upward4.hpp, the self-check also checks the kernels of four limbs.
    const kairn::Status status = kairn::upward::self_test();
    if (!status) {
        std::fprintf(stderr, "kairn::upward::self_test: %s (%s)\n", status.message(), status.kernel);
        return 1;
    }
    // --8<-- [end:self_test]
    std::printf("kairn::upward::self_test(): %s\n", status.message());

    // --8<-- [start:sign_call]
    const double a = 1 + 0x1p-52;
    U2 r2;
    U4 r4;
    {
        kairn::upward::Scope up;
        r2 = cube_minus(U2(a));
        r4 = cube_minus(U4(a));
    }
    // lower(), upper() and the predicates are exact: any rounding mode.
    std::printf("two limbs:  %s\n", text(r2).c_str());
    std::printf("four limbs: %s\n", text(r4).c_str());
    // --8<-- [end:sign_call]
    check(r2.lower() <= 0x1p-156 && 0x1p-156 <= r2.upper() && !r2.certainly_positive(),
          "two limbs contain 2^-156 and cannot tell its sign");
    check(r4.certainly_positive() && r4.lower() == 0x1p-156 && r4.upper() == 0x1p-156,
          "four limbs give 2^-156 exactly");

    // --8<-- [start:convert]
    // From the default Interval<double, 2> under the mode upward, back under rounding to nearest.
    const kairn::Interval<double, 2> d = kairn::Interval<double, 2>::from_bounds(1.0, 3.0);
    U4 y;
    double w = 0;
    {
        kairn::upward::Scope up;
        y = kairn::upward::from_interval<4>(d);   // the same set, exactly
        y = kairn::upward::sqr(y) - y * 2.0;      // [1, 9] - [2, 6]
        w = kairn::upward::width(y);              // its width, rounded up
    }
    const kairn::Interval<double, 2> back = kairn::upward::to_interval(y);   // the same bounds
    const U2 two(y);   // two limbs, exact: the narrowest interval of two limbs that contains y
    std::printf("y:          %s, width %s\n", text(y).c_str(), hex(w).c_str());
    std::printf("back:       [%s, %s]\n", hex(back.lower().limb[0]).c_str(), hex(back.upper().limb[0]).c_str());
    std::printf("two limbs:  %s\n", text(two).c_str());
    // --8<-- [end:convert]
    check(y.lower() == -5 && y.upper() == 7 && w == 12, "[1, 9] - [2, 6] is [-5, 7]");
    check(back.lower().limb[0] == -5 && back.upper().limb[0] == 7, "the conversion back keeps the bounds");
    check(two.lower() == -5 && two.upper() == 7, "the conversion to two limbs keeps the bounds");

    // --8<-- [start:arrays]
    // [1, 1] and [-1, 2] in the eight plain arrays of a View<double, 4>: the four limbs of the upper
    // bounds, then those of the lower bounds negated.
    double u0[2] = {1, 2}, u1[2] = {}, u2[2] = {}, u3[2] = {};
    double n0[2] = {-1, 1}, n1[2] = {}, n2[2] = {}, n3[2] = {};
    double z[8][2];
    const kairn::upward::View<const double, 4> xs(u0, u1, u2, u3, n0, n1, n2, n3, 2);
    const kairn::upward::View<double, 4> zs(z[0], z[1], z[2], z[3], z[4], z[5], z[6], z[7], 2);
    kairn::upward::add(zs, xs, xs);   // element by element; it holds its own scope
    for (int k = 0; k < 2; ++k)
        std::printf("x[%d] + x[%d]: [%s, %s]\n", k, k, hex(-z[4][k]).c_str(), hex(z[0][k]).c_str());
    // --8<-- [end:arrays]
    check(z[0][0] == 2 && z[4][0] == -2 && z[0][1] == 4 && z[4][1] == 2, "[1, 1] + [1, 1] = [2, 2], [-1, 2] + [-1, 2] = [-2, 4]");
    bool zero_tails = true;
    for (int i : {1, 2, 3, 5, 6, 7})
        zero_tails = zero_tails && z[i][0] == 0 && z[i][1] == 0;
    check(zero_tails, "the later limbs are zero");

    return failures == 0 ? 0 : 1;
}
