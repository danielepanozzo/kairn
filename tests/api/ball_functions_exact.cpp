// What tests/api/ball_functions_exact.py checks in exact rational arithmetic: the functions of a set
// of stage S1 on a ball (abs, min, max, sqr, floor, ceil, trunc, round, roundeven), which go
// through the interval of the ball (interval.hpp), for float and double, one and two limbs. One
// line per call:
//
//   NAME K FORMAT X... [Y...] = Z... MARKED
//
// each ball as its center's limbs and its radius, as C99 hexadecimal literals of double (a float
// converts exactly), "nan" and "inf" as such; MARKED is 1 when the form with a marked operand gave
// the same bits. The operands: centers that are small integers and halves (where the roundings tie
// and the order of two balls is often certain), random numbers over a wide range of exponents,
// numbers near the largest finite one and subnormal ones; radii of zero, small dyadic ones, ones
// relative to the center and random ones; the empty set and the whole line.
#include <kairn/kairn.hpp>

#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <limits>
#include <type_traits>

namespace {

void put(double v) {
    if (v != v) {
        std::printf(" nan");
    } else if (v == std::numeric_limits<double>::infinity()) {
        std::printf(" inf");
    } else if (v == -std::numeric_limits<double>::infinity()) {
        std::printf(" -inf");
    } else {
        std::printf(" %a", v);
    }
}

template <class T, int K>
void put(const kairn::Ball<T, K>& x) {
    for (int i = 0; i < K; ++i) put(static_cast<double>(x.center().limb[i]));
    put(static_cast<double>(x.radius()));
}

template <class T, int K>
bool same(const kairn::Ball<T, K>& x, const kairn::Ball<T, K>& y) {
    return std::memcmp(&x, &y, sizeof x) == 0;
}

// A small generator of its own (SplitMix64), so that the cases are the same on every platform.
struct Random {
    std::uint64_t s;
    std::uint64_t next() {
        std::uint64_t z = (s += 0x9e3779b97f4a7c15ULL);
        z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
        z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
        return z ^ (z >> 31);
    }
    int below(int n) { return static_cast<int>(next() % static_cast<std::uint64_t>(n)); }
    double unit() { return static_cast<double>(next() >> 11) * 0x1p-53; }  // [0, 1)
};

template <class T>
T number(Random& g) {
    constexpr int emax = std::numeric_limits<T>::max_exponent;
    switch (g.below(6)) {
        case 0:
        case 1:
            return static_cast<T>((g.below(33) - 16) * 0.5);  // -8 .. 8 by halves
        case 2: {
            const int e = g.below(41) - 20;
            const T m = static_cast<T>(1 + g.unit());
            return static_cast<T>((g.below(2) ? -1 : 1) * std::ldexp(m, e));
        }
        case 3: {
            const int e = g.below(2 * emax - 8) - (emax - 4);
            return static_cast<T>((g.below(2) ? -1 : 1) * std::ldexp(static_cast<T>(1 + g.unit()), e));
        }
        case 4:  // near the largest finite number
            return static_cast<T>((g.below(2) ? -1 : 1) * std::numeric_limits<T>::max() * static_cast<T>(0.5 + g.unit() / 2));
        default:  // subnormal or near the smallest normal number
            return static_cast<T>((g.below(2) ? -1 : 1) * std::numeric_limits<T>::denorm_min() *
                                  static_cast<T>(g.below(1 << 12)));
    }
}

template <class T>
T radius(Random& g, T c) {
    switch (g.below(6)) {
        case 0:
            return T(0);
        case 1:
            return static_cast<T>(g.below(13) * 0.25);  // 0 .. 3 by quarters
        case 2:
            return static_cast<T>(std::fabs(c) * std::ldexp(T(1), -g.below(30)));
        case 3:
            return static_cast<T>(std::fabs(c) * std::ldexp(T(1), -g.below(30)) * g.unit());
        case 4:
            return static_cast<T>(std::ldexp(static_cast<T>(g.unit()), g.below(60) - 30));
        default:
            return std::fabs(number<T>(g));
    }
}

template <class T, int K>
kairn::Ball<T, K> ball(Random& g) {
    using B = kairn::Ball<T, K>;
    const int kind = g.below(40);
    if (kind == 0) return B::empty();
    if (kind == 1) return B::whole();
    const T c0 = number<T>(g);
    kairn::Expansion<T, K> c(c0);
    if constexpr (K == 2) {
        // A second limb well below half a unit in the last place of the first: canonical.
        if (g.below(2) && c0 != T(0) && std::fabs(c0) >= std::numeric_limits<T>::min() * T(1 << 30)) {
            const T limbs[2] = {c0, static_cast<T>(c0 * std::ldexp(T(1), -(std::numeric_limits<T>::digits + 3)) *
                                                   static_cast<T>(g.unit() * 2 - 1))};
            c = kairn::Expansion<T, 2>::from_limbs(limbs);
        }
    }
    return B(c, radius<T>(g, c0));
}

template <class T>
const char* format() {
    return std::is_same_v<T, double> ? "binary64" : "binary32";
}

template <class T, int K>
void unary(const char* name, const kairn::Ball<T, K>& x, const kairn::Ball<T, K>& z, const kairn::Ball<T, K>& m) {
    std::printf("%s %d %s", name, K, format<T>());
    put(x);
    std::printf(" =");
    put(z);
    std::printf(" %d\n", same(z, m) ? 1 : 0);
}

template <class T, int K>
void binary(const char* name, const kairn::Ball<T, K>& x, const kairn::Ball<T, K>& y, const kairn::Ball<T, K>& z,
            const kairn::Ball<T, K>& m) {
    std::printf("%s %d %s", name, K, format<T>());
    put(x);
    put(y);
    std::printf(" =");
    put(z);
    std::printf(" %d\n", same(z, m) ? 1 : 0);
}

template <class T, int K>
void cases(std::uint64_t seed, int n) {
    using kairn::unverified;
    Random g{seed};
    for (int i = 0; i < n; ++i) {
        const kairn::Ball<T, K> x = ball<T, K>(g);
        kairn::Ball<T, K> y = ball<T, K>(g);
        if (g.below(4) == 0) y = x + kairn::Ball<T, K>(kairn::Expansion<T, K>(static_cast<T>(g.below(9) - 4)), T(0));
        unary("abs", x, kairn::abs(x), kairn::abs(unverified(x)));
        unary("sqr", x, kairn::sqr(x), kairn::sqr(unverified(x)));
        unary("floor", x, kairn::floor(x), kairn::floor(unverified(x)));
        unary("ceil", x, kairn::ceil(x), kairn::ceil(unverified(x)));
        unary("trunc", x, kairn::trunc(x), kairn::trunc(unverified(x)));
        unary("round", x, kairn::round(x), kairn::round(unverified(x)));
        unary("roundeven", x, kairn::roundeven(x), kairn::roundeven(unverified(x)));
        binary("min", x, y, (kairn::min)(x, y), (kairn::min)(unverified(x), y));
        binary("max", x, y, (kairn::max)(x, y), (kairn::max)(x, unverified(y)));
    }
}

}  // namespace

int main(int argc, char** argv) {
    const int n = argc > 1 ? std::atoi(argv[1]) : 3000;
    cases<double, 1>(1, n);
    cases<double, 2>(2, n);
    cases<float, 1>(3, n);
    cases<float, 2>(4, n);
    return 0;
}
