// The consumer checks' program of the round-up interval of two limbs (tests/CMakeLists.txt):
// <kairn/upward2.hpp>, which requires the rounding mode upward set by kairn::upward::Scope and the
// options of docs/concepts/upward.md (GCC and Clang -frounding-math). It compiles only if linking
// kairn::upward (with kairn::fma) is enough to include the header, installed or from the source tree;
// the consumer projects build it with GCC- and Clang-style compilers (the header refuses MSVC), and
// run only consume.cpp. Its result: the sums [1, 1] + [2^-60, 2^-60] of double and
// [1, 1] + [2^-30, 2^-30] of float, which two limbs hold exactly.
#include <kairn/upward2.hpp>

int main() {
    volatile double a = 1.0, b = 0x1p-60;
    volatile float af = 1.0f, bf = 0x1p-30f;
    const float afv = af, bfv = bf;
    double limbs[4] = {};
    float flimbs[4] = {};
    {
        kairn::upward::Scope scope;
        const kairn::upward::Interval<double, 2> x(a), y(b);
        (x + y).to_limbs(limbs);
        const kairn::upward::Interval<float, 2> xf(afv), yf(bfv);
        (xf + yf).to_limbs(flimbs);
    }
    const bool ok_double = limbs[0] + limbs[2] == 1 + 0x1p-60 && limbs[1] + limbs[3] == -(1 + 0x1p-60);
    // The limbs of float added in double, where the sums are exact.
    const bool ok_float = double(flimbs[0]) + double(flimbs[2]) == 1 + 0x1p-30 &&
                          double(flimbs[1]) + double(flimbs[3]) == -(1 + 0x1p-30);
    return ok_double && ok_float ? 0 : 1;
}
