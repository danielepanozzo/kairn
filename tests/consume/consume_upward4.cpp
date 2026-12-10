// The consumer checks' program of the round-up interval of four limbs (tests/CMakeLists.txt):
// <kairn/upward4.hpp> (UNVERIFIED: every operation needs kairn::unverified), which requires the
// rounding mode upward set by kairn::upward::Scope and the options of docs/concepts/upward.md (GCC and
// Clang -frounding-math). It compiles only if linking kairn::upward (with kairn::fma) is enough to
// include the header, installed or from the source tree; the consumer projects build it with GCC- and
// Clang-style compilers (the header refuses MSVC), and run only consume.cpp. Its result: the sum
// [1, 1] + [2^-60, 2^-60] + [2^-130, 2^-130], which four limbs hold exactly, so that the head of the
// upper bound is RU(1 + 2^-60 + 2^-130) = 1 + 2^-52 and that of the negated lower bound -1.
#include <kairn/upward4.hpp>

int main() {
    volatile double a = 1.0, b = 0x1p-60, c = 0x1p-130;
    const double av = a, bv = b, cv = c;
    double limbs[8] = {};
    {
        using kairn::unverified;
        kairn::upward::Scope scope;
        const kairn::upward::Interval<double, 4> x(unverified(av)), y(unverified(bv)), z(unverified(cv));
        const kairn::upward::Interval<double, 4> s = unverified(unverified(x) + y) + z;
        s.to_limbs(limbs);
    }
    return limbs[0] == 1 + 0x1p-52 && limbs[1] == -1 ? 0 : 1;
}
