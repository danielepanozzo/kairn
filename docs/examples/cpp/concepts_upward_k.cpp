// The example of "The round-up interval", section "Any number of limbs" (docs/concepts/upward.md):
// kairn::upward::Interval<double, K> of kairn/upward_k.hpp for K = 3 and K >= 5, the generic kernels,
// which requires the rounding mode upward set by kairn::upward::Scope and the options of
// docs/concepts/upward.md (GCC and Clang -frounding-math), and refuses MSVC. The self-check, which
// covers the generic kernels in a file that includes kairn/upward_k.hpp; a sign that two limbs cannot
// decide and three can, and one that four cannot decide and six can; the conversions between limb
// counts, from and to the default Interval<double, 2>; a function on arrays. ctest builds it with
// kairn::upward and kairn::fma, with the build's flags and under each contraction setting
// (tests/api/upward_k/CMakeLists.txt, api.example.concepts_upward_k), and compares what it prints with
// concepts_upward_k.txt, which the page shows; it also checks each result itself, against the exact
// values, and exits with 1 if one is not what the page says.
// --8<-- [start:include]
#include <kairn/upward_k.hpp>   // includes kairn/upward4.hpp, kairn/upward2.hpp and kairn/upward.hpp
// --8<-- [end:include]

#include <kairn/kairn.hpp>

#include <array>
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
using U2 = kairn::upward::Interval<double, 2>;   // two limbs (kairn/upward2.hpp)
using U3 = kairn::upward::Interval<double, 3>;   // three limbs, the generic kernels
using U4 = kairn::upward::Interval<double, 4>;   // four limbs (kairn/upward4.hpp)
using U6 = kairn::upward::Interval<double, 6>;   // six limbs, the generic kernels

// x^3 - (1 + 3 2^-52) - 3 2^-104 on x = [a, a], a = 1 + 2^-52: exactly 2^-156 (157 bits).
template <class U>
U cube_minus(const U& x) {
    return x * x * x - (1 + 0x3p-52) - 0x3p-104;
}
// x^5 - (1 + 5 2^-52) - 10 2^-104 - 10 2^-156 - 5 2^-208 - 2^-259 on the same x: exactly -2^-260.
template <class U>
U fifth_minus(const U& x) {
    const U s = kairn::upward::sqr(x);
    return s * s * x - (1 + 0x5p-52) - 0xap-104 - 0xap-156 - 0x5p-208 - 0x1p-259;
}
// --8<-- [end:sign]

}  // namespace

int main() {
    // --8<-- [start:self_test]
    // In a file that includes kairn/upward_k.hpp, the self-check also checks the generic kernels.
    const kairn::Status status = kairn::upward::self_test();
    if (!status) {
        std::fprintf(stderr, "kairn::upward::self_test: %s (%s)\n", status.message(), status.kernel);
        return 1;
    }
    // --8<-- [end:self_test]
    std::printf("kairn::upward::self_test(): %s\n", status.message());

    // --8<-- [start:sign_call]
    const double a = 1 + 0x1p-52;
    U2 c2;
    U3 c3;
    U4 f4;
    U6 f6;
    {
        kairn::upward::Scope up;
        c2 = cube_minus(U2(a));
        c3 = cube_minus(U3(a));
        f4 = fifth_minus(U4(a));
        f6 = fifth_minus(U6(a));
    }
    std::printf("cube, two limbs:    %s\n", text(c2).c_str());
    std::printf("cube, three limbs:  %s\n", text(c3).c_str());
    std::printf("fifth, four limbs:  %s\n", text(f4).c_str());
    std::printf("fifth, six limbs:   %s\n", text(f6).c_str());
    // --8<-- [end:sign_call]
    check(!c2.certainly_positive() && c2.lower() <= 0x1p-156 && 0x1p-156 <= c2.upper(),
          "two limbs contain 2^-156 and cannot tell its sign");
    check(c3.certainly_positive() && c3.lower() == 0x1p-156 && c3.upper() == 0x1p-156, "three limbs give 2^-156");
    check(!f4.certainly_negative() && f4.lower() <= -0x1p-260 && -0x1p-260 <= f4.upper(),
          "four limbs contain -2^-260 and cannot tell its sign");
    check(f6.certainly_negative() && f6.lower() == -0x1p-260 && f6.upper() == -0x1p-260, "six limbs give -2^-260");

    // --8<-- [start:convert]
    // Between limb counts: to more limbs exact, to fewer limbs rounded outward; both explicit.
    const U6 wide(c3);   // the same set, zero limbs after it
    const U2 narrow(f6);   // the narrowest interval of two limbs that contains f6
    std::printf("three to six:       %s\n", text(wide).c_str());
    std::printf("six to two:         %s\n", text(narrow).c_str());
    // From the default Interval<double, 2> under the mode upward, back under rounding to nearest.
    const kairn::Interval<double, 2> d = kairn::Interval<double, 2>::from_bounds(1.0, 3.0);
    U3 y;
    double w = 0;
    {
        kairn::upward::Scope up;
        y = kairn::upward::from_interval<3>(d);   // the same set, exactly
        y = kairn::upward::sqr(y) - y * 2.0;      // [1, 9] - [2, 6]
        w = kairn::upward::width(y);              // its width, rounded up
    }
    const kairn::Interval<double, 2> back = kairn::upward::to_interval(y);   // the same bounds
    std::printf("y:                  %s, width %s\n", text(y).c_str(), hex(w).c_str());
    std::printf("back:               [%s, %s]\n", hex(back.lower().limb[0]).c_str(), hex(back.upper().limb[0]).c_str());
    // --8<-- [end:convert]
    check(wide.lower() == 0x1p-156 && wide.upper() == 0x1p-156, "three to six limbs keeps the set");
    check(narrow.lower() <= -0x1p-260 && -0x1p-260 <= narrow.upper(), "six to two limbs contains the set");
    check(y.lower() == -5 && y.upper() == 7 && w == 12, "[1, 9] - [2, 6] is [-5, 7]");
    check(back.lower().limb[0] == -5 && back.upper().limb[0] == 7, "the conversion back keeps the bounds");

    // --8<-- [start:arrays]
    // [1, 1] and [-1, 2] in the six plain arrays of a View<double, 3>: the limbs of the upper bounds,
    // then those of the lower bounds negated, each a pointer in a std::array.
    double u[3][2] = {{1, 2}}, n[3][2] = {{-1, 1}}, zu[3][2], zn[3][2];
    const kairn::upward::View<const double, 3> xs({u[0], u[1], u[2]}, {n[0], n[1], n[2]}, 2);
    const kairn::upward::View<double, 3> zs({zu[0], zu[1], zu[2]}, {zn[0], zn[1], zn[2]}, 2);
    kairn::upward::add(zs, xs, xs);   // element by element; it holds its own scope
    for (int k = 0; k < 2; ++k)
        std::printf("x[%d] + x[%d]:        [%s, %s]\n", k, k, hex(-zn[0][k]).c_str(), hex(zu[0][k]).c_str());
    // --8<-- [end:arrays]
    check(zu[0][0] == 2 && zn[0][0] == -2 && zu[0][1] == 4 && zn[0][1] == 2,
          "[1, 1] + [1, 1] = [2, 2], [-1, 2] + [-1, 2] = [-2, 4]");
    bool zero_tails = true;
    for (int i : {1, 2})
        for (int k : {0, 1}) zero_tails = zero_tails && zu[i][k] == 0 && zn[i][k] == 0;
    check(zero_tails, "the later limbs are zero");

    return failures == 0 ? 0 : 1;
}
