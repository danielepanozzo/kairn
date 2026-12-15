// The example of "Experimental headers" (docs/concepts/experimental.md): the experimental four-limb
// number, Expansion<double, 4> of kairn/experimental/expansion4.hpp (EXPERIMENTAL, PARTLY VERIFIED).
// ctest builds and runs it (tests/experimental/CMakeLists.txt, experimental.example) and compares
// what it prints with concepts_experimental.txt, which the page shows; it also checks each result
// itself and exits with 1 if one is not what the page says.
// --8<-- [start:opt_in]
// Written before the first experimental header, in every file that includes one: without it the
// header stops the build. It states, in the program's code, that the bounds of the header are tested
// and not proved.
#define KAIRN_EXPERIMENTAL_UNVERIFIED
#include <kairn/experimental/expansion4.hpp>
// --8<-- [end:opt_in]

#include <cstdio>

#include "concepts_print.hpp"

namespace {

int failures = 0;

void check(bool ok, const char* what) {
    if (!ok) {
        std::printf("FAILED: %s\n", what);
        ++failures;
    }
}

}  // namespace

int main() {
    using concepts::hex;

    // --8<-- [start:cube]
    using Four = kairn::Expansion<double, 4>;
    using Two = kairn::Expansion<double, 2>;

    // x = 1 + 2^-52; its cube 1 + 3 2^-52 + 3 2^-104 + 2^-156 needs 157 bits, which two limbs
    // (about 106) cannot hold, so the last term is lost; four limbs (about 212) hold it.
    const Four x = Four(1.0) + 0x1p-52;
    const Four c4 = x * x * x - (Four(1.0) + 3 * 0x1p-52 + 3 * 0x1p-104);  // 2^-156, exactly
    const Two y = Two(1.0) + 0x1p-52;
    const Two c2 = y * y * y - (Two(1.0) + 3 * 0x1p-52 + 3 * 0x1p-104);  // 0
    // --8<-- [end:cube]
    std::printf("x^3 - (1 + 3 2^-52 + 3 2^-104), four limbs: %s\n", hex(c4.limb[0]).c_str());
    std::printf("x^3 - (1 + 3 2^-52 + 3 2^-104), two limbs:  %s\n", hex(c2.limb[0]).c_str());
    check(c4.limb[0] == 0x1p-156 && c4.limb[1] == 0 && c4.limb[2] == 0 && c4.limb[3] == 0,
          "four limbs give 2^-156 exactly");
    check(c2.limb[0] == 0 && c2.limb[1] == 0, "two limbs give 0");

    // --8<-- [start:compare]
    // 1 + 2^-53 + 2^-106 has two normalized forms: (1, 2^-53, 2^-106, 0) and
    // (1 + 2^-52, -2^-53 + 2^-106, 0, 0). Their limbs differ; the comparisons compare values.
    const double first[4] = {1.0, 0x1p-53, 0x1p-106, 0.0};
    const double second[4] = {1.0 + 0x1p-52, -0x1p-53 + 0x1p-106, 0.0, 0.0};
    const Four a = Four::from_limbs(first), b = Four::from_limbs(second);
    const bool equal = a == b;                         // true
    const bool less = a < b + 0x1p-1074;               // true: b moved by the smallest double
    const bool normalized = kairn::is_normalized(a) && kairn::is_normalized(b);  // true
    // --8<-- [end:compare]
    std::printf("two forms of 1 + 2^-53 + 2^-106: equal %s, both normalized %s, less than the second "
                "plus 2^-1074 %s\n",
                equal ? "yes" : "no", normalized ? "yes" : "no", less ? "yes" : "no");
    check(equal && less && normalized, "the two forms are equal and normalized");

    // --8<-- [start:convert]
    const Two narrowed = static_cast<Two>(x * x * x);  // rounds: within 3u^2/(1 - 4u) of the value
    const double leading = static_cast<kairn::Expansion<double, 1>>(x * x * x).limb[0];
    const Four widened = narrowed;  // exact: (x0, x1, 0, 0)
    // --8<-- [end:convert]
    std::printf("x^3 as two limbs: %s + %s; as one: %s; back to four: %s + %s + %s + %s\n",
                hex(narrowed.limb[0]).c_str(), hex(narrowed.limb[1]).c_str(), hex(leading).c_str(),
                hex(widened.limb[0]).c_str(), hex(widened.limb[1]).c_str(), hex(widened.limb[2]).c_str(),
                hex(widened.limb[3]).c_str());
    check(narrowed.limb[0] == 1 + 3 * 0x1p-52 && narrowed.limb[1] == 3 * 0x1p-104, "two limbs of x^3");
    check(leading == 1 + 3 * 0x1p-52, "one limb of x^3");

    // --8<-- [start:special]
    const Four big(0x1p1023);
    const Four sum = big + big;  // overflows: (+inf, 0, 0, 0)
    const Four nan = sum - sum;  // inf - inf: four NaN
    // --8<-- [end:special]
    std::printf("2^1023 + 2^1023: %s %s %s %s; inf - inf: %s %s %s %s\n", hex(sum.limb[0]).c_str(),
                hex(sum.limb[1]).c_str(), hex(sum.limb[2]).c_str(), hex(sum.limb[3]).c_str(),
                hex(nan.limb[0]).c_str(), hex(nan.limb[1]).c_str(), hex(nan.limb[2]).c_str(),
                hex(nan.limb[3]).c_str());
    check(sum.limb[0] > 0 && sum.limb[0] == sum.limb[0] * 2 && sum.limb[1] == 0 && sum.limb[3] == 0,
          "the overflow is (+inf, 0, 0, 0)");
    check(nan.limb[0] != nan.limb[0] && nan.limb[3] != nan.limb[3], "inf - inf is four NaN");
    return failures == 0 ? 0 : 1;
}
