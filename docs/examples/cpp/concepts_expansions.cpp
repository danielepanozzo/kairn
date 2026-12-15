// The example of "Numbers of several limbs" (docs/concepts/expansions.md): 1 + 2^-60 as two
// doubles, what normalized means, what the operators return at overflow and for infinities and
// NaN, and the quotient and the square root. ctest builds and runs it (tests/api/CMakeLists.txt,
// api.example.concepts_expansions) and compares what it prints with concepts_expansions.txt, which
// the page shows; it also checks each result itself and exits with 1 if one is not what the page
// says.
#include <kairn/kairn.hpp>

#include <cmath>
#include <cstdio>
#include <limits>

#include "concepts_print.hpp"

namespace {

int failures = 0;

void check(bool ok, const char* what) {
    if (!ok) {
        std::printf("FAILED: %s\n", what);
        ++failures;
    }
}

const char* yes(bool b) { return b ? "yes" : "no"; }

}  // namespace

int main() {
    using concepts::hex;

    // --8<-- [start:limbs]
    using Number = kairn::Expansion<double, 2>;

    // 1 + 2^-60 needs 61 significant bits; a double has 53, so the sum of two doubles rounds it to 1.
    const double tiny = 0x1p-60;
    const double rounded = 1.0 + tiny;    // 1
    const Number x = Number(1.0) + tiny;  // limbs 1 and 2^-60: the value 1 + 2^-60, exactly
    // --8<-- [end:limbs]
    std::printf("1 + 2^-60 as a double:    %s\n", hex(rounded).c_str());
    std::printf("1 + 2^-60 as two limbs:   %s + %s\n", hex(x.limb[0]).c_str(), hex(x.limb[1]).c_str());
    check(rounded == 1.0, "the double sum rounds to 1");
    check(x.limb[0] == 1.0 && x.limb[1] == tiny, "the two limbs are 1 and 2^-60");
    check(kairn::to_nearest(x) == 1.0, "the leading limb is the value rounded to nearest");

    // --8<-- [start:normalized]
    // 1 + 2^-53 lies halfway between 1 and the next double, 1 + 2^-52, and ties round to 1.
    // Two pairs of doubles have that value; only the first has its value rounded as leading limb.
    const double first[2] = {1.0, 0x1p-53};
    const double second[2] = {1.0 + 0x1p-52, -0x1p-53};
    const bool first_ok = kairn::is_normalized(Number::from_limbs_unchecked(first));    // true
    const bool second_ok = kairn::is_normalized(Number::from_limbs_unchecked(second));  // false
    // --8<-- [end:normalized]
    std::printf("(1, 2^-53) normalized:            %s\n", yes(first_ok));
    std::printf("(1 + 2^-52, -2^-53) normalized:   %s\n", yes(second_ok));
    check(first_ok && !second_ok, "only the first pair is normalized");

    // --8<-- [start:special]
    const Number big(0x1p1023);
    const Number sum = big + big;                      // 2^1024 overflows: (+inf, 0)
    const Number nan = sum - sum;                      // inf - inf: (NaN, NaN)
    const Number core = kairn::finite::add(big, big);  // the core alone: a leading limb that is not finite
    // --8<-- [end:special]
    std::printf("2^1023 + 2^1023:                  %s + %s\n", hex(sum.limb[0]).c_str(), hex(sum.limb[1]).c_str());
    std::printf("(inf, 0) - (inf, 0):              %s + %s\n", hex(nan.limb[0]).c_str(), hex(nan.limb[1]).c_str());
    std::printf("finite::add(2^1023, 2^1023) is finite: %s\n", yes(kairn::isfinite(core)));
    check(sum.limb[0] == std::numeric_limits<double>::infinity() && sum.limb[1] == 0, "the overflow is (+inf, 0)");
    check(nan.limb[0] != nan.limb[0] && nan.limb[1] != nan.limb[1], "inf - inf is (NaN, NaN)");
    check(!kairn::isfinite(core), "the core's result is not finite");

    // --8<-- [start:divsqrt]
    const Number third = kairn::recip(Number(3.0));  // 1/3 to about 106 bits
    const Number root = kairn::sqrt(Number(2.0));    // the square root of 2, likewise
    const Number back = root * root - 2.0;           // 2^-104: the errors of sqrt and of *
    const Number inf = Number(1.0) / Number(0.0);    // (+inf, 0), as 1.0 / 0.0 gives +inf
    const Number bad = kairn::sqrt(Number(-1.0));    // (NaN, NaN), as std::sqrt(-1.0) gives NaN
    // --8<-- [end:divsqrt]
    std::printf("recip(3):                         %s + %s\n", hex(third.limb[0]).c_str(), hex(third.limb[1]).c_str());
    std::printf("sqrt(2):                          %s + %s\n", hex(root.limb[0]).c_str(), hex(root.limb[1]).c_str());
    std::printf("sqrt(2) * sqrt(2) - 2:            %s\n", hex(back.limb[0]).c_str());
    std::printf("1 / 0:                            %s + %s\n", hex(inf.limb[0]).c_str(), hex(inf.limb[1]).c_str());
    std::printf("sqrt(-1):                         %s + %s\n", hex(bad.limb[0]).c_str(), hex(bad.limb[1]).c_str());
    check(third.limb[0] == 1.0 / 3.0 && root.limb[0] == std::sqrt(2.0), "the leading limbs are those of double");
    check(std::fabs(back.limb[0]) <= 0x1p-100, "sqrt(2) squared is 2 to about 2^-100");
    check(inf.limb[0] == std::numeric_limits<double>::infinity() && inf.limb[1] == 0, "1 / 0 is (+inf, 0)");
    check(bad.limb[0] != bad.limb[0] && bad.limb[1] != bad.limb[1], "sqrt(-1) is (NaN, NaN)");
    return failures == 0 ? 0 : 1;
}
