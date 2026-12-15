// The consumer checks' program of the experimental four-limb number (tests/CMakeLists.txt):
// <kairn/experimental/expansion4.hpp>, EXPERIMENTAL and PARTLY VERIFIED, which compiles only in a file
// that defines KAIRN_EXPERIMENTAL_UNVERIFIED first (docs/concepts/experimental.md). It compiles only if
// linking kairn::kairn (with kairn::fma) is enough to include the header, installed or from the
// source tree; the consumer projects build it and run only consume.cpp. Its result: 1 + 2^-60 +
// 2^-130 + 2^-200, which four limbs hold exactly, minus its leading limb.
#define KAIRN_EXPERIMENTAL_UNVERIFIED
#include <kairn/experimental/expansion4.hpp>

int main() {
    volatile double a = 1.0, b = 0x1p-60, c = 0x1p-130, d = 0x1p-200;
    const kairn::Expansion<double, 4> x = kairn::Expansion<double, 4>(a) + b + c + d;
    const kairn::Expansion<double, 4> y = x - 1.0;
    return y.limb[0] == 0x1p-60 && y.limb[1] == 0x1p-130 && y.limb[2] == 0x1p-200 && y.limb[3] == 0 ? 0 : 1;
}
