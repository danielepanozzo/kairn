// The consumer checks' program of the round-up interval of four limbs (tests/CMakeLists.txt):
// <kairn/upward4.hpp>, whose operations compile without kairn::unverified (every kernel proved),
// which requires the rounding mode upward set by kairn::upward::Scope and the options of
// docs/concepts/upward.md (GCC and Clang -frounding-math). It compiles only if linking
// kairn::upward (with kairn::fma) is enough to include the header, installed or from the source
// tree; the consumer projects build it with GCC- and Clang-style compilers (the header refuses
// MSVC), and run only consume.cpp. Its result: the sums [1, 1] + [2^-60, 2^-60] + [2^-130, 2^-130]
// of double and [1, 1] + [2^-30, 2^-30] + [2^-60, 2^-60] of float, which four limbs hold exactly,
// so that the head of the upper bound is RU(1 + 2^-60 + 2^-130) = 1 + 2^-52 in double,
// RU(1 + 2^-30 + 2^-60) = 1 + 2^-23 in float, and that of the negated lower bound -1.
#include <kairn/upward4.hpp>

int main() {
    volatile double a = 1.0, b = 0x1p-60, c = 0x1p-130;
    volatile float af = 1.0f, bf = 0x1p-30f, cf = 0x1p-60f;
    const double av = a, bv = b, cv = c;
    const float afv = af, bfv = bf, cfv = cf;
    double limbs[8] = {};
    float flimbs[8] = {};
    {
        kairn::upward::Scope scope;
        const kairn::upward::Interval<double, 4> x(av), y(bv), z(cv);
        (x + y + z).to_limbs(limbs);
        const kairn::upward::Interval<float, 4> xf(afv), yf(bfv), zf(cfv);
        (xf + yf + zf).to_limbs(flimbs);
    }
    return limbs[0] == 1 + 0x1p-52 && limbs[1] == -1 && flimbs[0] == 1 + 0x1p-23f && flimbs[1] == -1 ? 0 : 1;
}
