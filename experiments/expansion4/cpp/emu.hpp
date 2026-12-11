// Rounding to nearest (ties to even) on small binary formats, in exact fixed point, for the exhaustive
// and sampled runs of exh4.cpp. The pattern of experiments/upward-k/cpp/toy.hpp (rounding upward
// there): a value is an __int128 count of units 2^U; RN rounds such a count to a number of the format
// of precision p with gradual underflow below 2^emin and no overflow. For products U = 2 emin, so that
// the product of two numbers of the format (multiples of 2^emin) is a whole count; the callers keep
// every magnitude below 2^126 units. Nothing here is shipped.
#pragma once
#include <algorithm>
#include <cstdint>

namespace e4emu {

using I = __int128;

struct Fmt {
    int p = 3;
    int emin = -60;   // the smallest exponent of the grid: numbers are multiples of 2^emin
    int U = -120;     // the unit of the counts, 2^U (U <= emin; U = 2 emin for products)
};
inline Fmt F;

inline int msb(I a) {   // a > 0
    const unsigned long long hi = (unsigned long long)(a >> 64), lo = (unsigned long long)a;
    return hi ? 127 - __builtin_clzll(hi) : 63 - __builtin_clzll(lo);
}
inline I absI(I a) { return a < 0 ? -a : a; }

// the least magnitude (in units) of a nonzero exact argument of a rounding since the last reset; a run
// whose arguments all stay at or above 2^(emin + p - 1) never rounds in the subnormal range
inline thread_local I track_min = 0;

inline I rn(I x) {
    if (x == 0) return 0;
    const I a = absI(x);
    if (track_min == 0 || a < track_min) track_min = a;
    const int e = msb(a) + F.U;                     // floor(log2 |x|)
    const int q = std::max(e - F.p + 1, F.emin);    // the exponent of the last place kept
    const int s = q - F.U;                          // >= emin - U >= 0
    if (s <= 0) return x;
    const I m0 = a >> s, rem = a - (m0 << s), half = (I)1 << (s - 1);
    I m = m0;
    if (rem > half || (rem == half && (m0 & 1))) ++m;
    const I r = m << s;
    return x < 0 ? -r : r;
}
inline bool isnum(I x) { return rn(x) == x; }
inline I pow2(int e) { return (I)1 << (e - F.U); }   // 2^e as a count (e >= U)

struct Ops {
    I add(I a, I b) const { return rn(a + b); }
    I sub(I a, I b) const { return rn(a - b); }
    // a product of two counts is in units 2^(2U); with U = 2 emin both are multiples of 2^(-emin)
    // units, so the exact product in units 2^U is (a / 2^-emin) (b / 2^-emin)
    static I exact_prod(I a, I b) { return (a >> (-F.emin)) * (b >> (-F.emin)); }
    I prod(I a, I b) const { return rn(exact_prod(a, b)); }
    I fma(I a, I b, I c) const { return rn(exact_prod(a, b) + c); }
    I fms(I a, I b, I c) const { return rn(exact_prod(a, b) - c); }
    I two() const { return pow2(1); }
};

// the invariant x_i = RN(x_i + x_(i+1)), i = 0 .. n-2
inline bool normalized(const I* z, int n) {
    for (int i = 0; i + 1 < n; ++i)
        if (rn(z[i] + z[i + 1]) != z[i]) return false;
    return true;
}

}  // namespace e4emu
