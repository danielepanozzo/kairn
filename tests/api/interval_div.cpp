// The division, the reciprocal, mul_rev_to_pair and the square root of Interval<T, 1>, Interval<T, 2>
// and Ball<T, 1> (stage S3; include/kairn/interval.hpp), for T = double and float, on every case of
// IEEE 1788 for these operations, each written out here with the result it must give:
//
// - the quotient X / Y: a divisor away from 0 of either sign; a divisor with 0 at one end and a
//   dividend on one side of 0, or with 0 at an end, which give a half-line; 0 strictly inside the
//   divisor, or a dividend with members of both signs over a divisor that contains 0, which give the
//   whole line; [0, 0] over any divisor but [0, 0], which gives [0, 0]; the divisor [0, 0] and an
//   empty operand, which give the empty set; unbounded operands (x / inf = 0 as a bound); an
//   inexact quotient, rounded outward to the two neighbours; a quotient beyond Omega;
// - every form: X / Y, X / a, a / Y, /=, recip(Y) (which is Interval(1) / Y, bit for bit), the
//   standard's spellings, the marked operands;
// - the square root: X clipped to its part at least 0, X below 0 (the empty set), [-inf, 0],
//   unbounded X, the empty set, an inexact root;
// - mul_rev_to_pair: B and C both containing 0 (the whole line), B = [0, 0] with C away from 0 (the
//   empty set twice), 0 strictly inside B (two half-lines, the lower first), B on one side of 0;
// - the balls: X / Y, recip and sqrt of Ball<T, 1> and Ball<T, 2> through the interval;
// - the same cases for Interval<T, 2>, whose finite bounds are the quotients and roots of two limbs
//   moved outward by the proved bounds of their errors: each such bound on its side of the exact one
//   and within 40 u^2 of it in relative terms (the claim is about 36 u^2 for the quotient and 10.25 u^2
//   for the root), the zero and infinite bounds exactly, the cases of IEEE 1788 the same.
//
// The bounds themselves are judged by the oracle on random cases (api.oracle.interval_div_1,
// interval_sqrt_1, interval_div_2, interval_sqrt_2, and the cross-checks).
#include <kairn/kairn.hpp>

#include <bit>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <limits>
#include <type_traits>

namespace {

long failures = 0, checked = 0;

template <class T>
using I = kairn::Interval<T, 1>;
template <class T>
using B = kairn::Ball<T, 1>;

template <class T>
const char* name() {
    return sizeof(T) == 8 ? "double" : "float";
}

template <class T>
bool same(T a, T b) {
    if (a != a) return b != b;
    return a == b;  // the sign of a zero is not specified
}

template <class T>
auto bits(T a) {
    return std::bit_cast<std::conditional_t<sizeof(T) == 8, std::uint64_t, std::uint32_t>>(a);
}

template <class T>
bool is(const I<T>& z, T lo, T hi) {
    if (lo > hi) return z.is_empty();
    return !z.is_empty() && same(z.lower().limb[0], lo) && same(z.upper().limb[0], hi);
}

template <class T>
void expect(bool ok, const char* what, int line) {
    ++checked;
    if (!ok) {
        ++failures;
        std::printf("FAIL %s line %d: %s\n", name<T>(), line, what);
    }
}

#define EXPECT(T, cond) expect<T>((cond), #cond, __LINE__)

template <class T>
void division() {
    using L = std::numeric_limits<T>;
    const T inf = L::infinity(), omega = L::max();
    const I<T> empty = I<T>::empty(), whole = I<T>::whole();
    auto iv = [](T a, T b) { return I<T>(a, b); };
    // A divisor away from 0, of either sign; exact quotients.
    EXPECT(T, is(iv(1, 2) / iv(4, 8), T(0.125), T(0.5)));
    EXPECT(T, is(iv(1, 2) / iv(-8, -4), T(-0.5), T(-0.125)));
    EXPECT(T, is(iv(-2, 1) / iv(4, 8), T(-0.5), T(0.25)));
    EXPECT(T, is(iv(-2, 1) / iv(-8, -4), T(-0.25), T(0.5)));
    // 0 at an end of the divisor: half-lines.
    EXPECT(T, is(iv(1, 2) / iv(0, 4), T(0.25), inf));
    EXPECT(T, is(iv(1, 2) / iv(-4, 0), -inf, T(-0.25)));
    EXPECT(T, is(iv(-2, -1) / iv(0, 4), -inf, T(-0.25)));
    EXPECT(T, is(iv(-2, -1) / iv(-4, 0), T(0.25), inf));
    EXPECT(T, is(iv(0, 2) / iv(0, 4), T(0), inf));
    EXPECT(T, is(iv(-1, 0) / iv(0, 4), -inf, T(0)));
    EXPECT(T, is(iv(0, 2) / iv(-4, 0), -inf, T(0)));
    // 0 inside the divisor, or a dividend of both signs over a divisor that contains 0.
    EXPECT(T, is(iv(1, 2) / iv(-4, 4), -inf, inf));
    EXPECT(T, is(iv(-1, 2) / iv(0, 4), -inf, inf));
    EXPECT(T, is(iv(-1, 2) / iv(-4, 0), -inf, inf));
    // [0, 0] over a divisor that is not [0, 0]; the divisor [0, 0].
    EXPECT(T, is(iv(0, 0) / iv(-4, 4), T(0), T(0)));
    EXPECT(T, is(iv(0, 0) / iv(0, 4), T(0), T(0)));
    EXPECT(T, is(iv(0, 0) / whole, T(0), T(0)));
    EXPECT(T, (iv(1, 2) / iv(0, 0)).is_empty());
    EXPECT(T, (iv(0, 0) / iv(0, 0)).is_empty());
    EXPECT(T, (whole / iv(0, 0)).is_empty());
    // Empty operands.
    EXPECT(T, (empty / iv(1, 2)).is_empty());
    EXPECT(T, (iv(1, 2) / empty).is_empty());
    EXPECT(T, (empty / empty).is_empty());
    // Unbounded operands: x / inf = 0 as a bound of the range.
    EXPECT(T, is(whole / iv(1, 2), -inf, inf));
    EXPECT(T, is(iv(1, inf) / iv(1, inf), T(0), inf));
    EXPECT(T, is(iv(1, 2) / iv(1, inf), T(0), T(2)));
    EXPECT(T, is(iv(-inf, -1) / iv(1, inf), -inf, T(0)));
    EXPECT(T, is(iv(1, 2) / iv(-inf, -1), T(-2), T(0)));
    EXPECT(T, is(iv(1, 2) / whole, -inf, inf));
    EXPECT(T, is(iv(1, 2) / iv(0, inf), T(0), inf));
    // An inexact quotient: the two neighbours of 1/3.
    const I<T> third = iv(1, 1) / iv(3, 3);
    EXPECT(T, third.lower().limb[0] < third.upper().limb[0] &&
                  std::nextafter(third.lower().limb[0], inf) == third.upper().limb[0] &&
                  T(3) * third.lower().limb[0] < T(1.000001) && T(3) * third.upper().limb[0] > T(0.999999));
    // Beyond Omega: the largest number below, +inf above.
    EXPECT(T, is(iv(omega, omega) / iv(T(0.5), T(0.5)), omega, inf));
    EXPECT(T, is(iv(-omega, -omega) / iv(T(0.5), T(0.5)), -inf, -omega));
    // The forms with a number: a point interval.
    EXPECT(T, is(iv(1, 2) / T(4), T(0.25), T(0.5)));
    EXPECT(T, is(T(1) / iv(4, 8), T(0.125), T(0.25)));
    EXPECT(T, (iv(1, 2) / T(0)).is_empty());
    EXPECT(T, is(T(0) / iv(4, 8), T(0), T(0)));
    EXPECT(T, is(iv(1, 2) / L::quiet_NaN(), -inf, inf));
    EXPECT(T, is(iv(1, 2) / inf, -inf, inf));
    I<T> x = iv(1, 2);
    x /= iv(4, 8);
    EXPECT(T, is(x, T(0.125), T(0.5)));
    x = iv(1, 2);
    x /= T(2);
    EXPECT(T, is(x, T(0.5), T(1)));
    // Marked operands, and the standard's spellings.
    EXPECT(T, is(iv(1, 2) / kairn::unverified(iv(4, 8)), T(0.125), T(0.5)));
    EXPECT(T, is(kairn::unverified(iv(1, 2)) / iv(0, 4), T(0.25), inf));
    // recip(Y) is Interval(1) / Y, bit for bit.
    const I<T> ys[] = {iv(4, 8), iv(-8, -4), iv(0, 4), iv(-4, 0), iv(-4, 4), iv(0, 0), iv(3, 7), iv(1, inf),
                       iv(-inf, -3), whole, empty, iv(L::denorm_min(), L::denorm_min()), iv(omega, omega)};
    for (const I<T>& y : ys) {
        const I<T> r = kairn::recip(y), q = I<T>(T(1)) / y, s = kairn::ieee1788::recip(y);
        EXPECT(T, r.is_empty() == q.is_empty() && s.is_empty() == q.is_empty());
        if (!q.is_empty()) {
            EXPECT(T, bits(r.lower().limb[0]) == bits(q.lower().limb[0]) &&
                          bits(r.upper().limb[0]) == bits(q.upper().limb[0]) &&
                          bits(s.lower().limb[0]) == bits(q.lower().limb[0]) &&
                          bits(s.upper().limb[0]) == bits(q.upper().limb[0]));
        }
    }
    EXPECT(T, is(kairn::recip(iv(1, inf)), T(0), T(1)));
    EXPECT(T, is(kairn::recip(iv(0, 4)), T(0.25), inf));
    EXPECT(T, is(kairn::recip(kairn::unverified(iv(2, 4))), T(0.25), T(0.5)));
}

template <class T>
void square_root() {
    using L = std::numeric_limits<T>;
    const T inf = L::infinity();
    auto iv = [](T a, T b) { return I<T>(a, b); };
    EXPECT(T, is(kairn::sqrt(iv(4, 9)), T(2), T(3)));
    EXPECT(T, is(kairn::sqrt(iv(-4, 9)), T(0), T(3)));
    EXPECT(T, kairn::sqrt(iv(-4, -1)).is_empty());
    EXPECT(T, is(kairn::sqrt(iv(-inf, 0)), T(0), T(0)));
    EXPECT(T, is(kairn::sqrt(iv(0, 0)), T(0), T(0)));
    EXPECT(T, is(kairn::sqrt(iv(1, inf)), T(1), inf));
    EXPECT(T, is(kairn::sqrt(I<T>::whole()), T(0), inf));
    EXPECT(T, kairn::sqrt(I<T>::empty()).is_empty());
    const I<T> r2 = kairn::sqrt(iv(2, 2));
    EXPECT(T, std::nextafter(r2.lower().limb[0], inf) == r2.upper().limb[0] &&
                  (r2.lower().limb[0] == std::sqrt(T(2)) || r2.upper().limb[0] == std::sqrt(T(2))));
    // Unqualified beside std::sqrt, the standard's spelling, a marked operand.
    using std::sqrt;
    EXPECT(T, is(sqrt(iv(4, 9)), T(2), T(3)));
    EXPECT(T, sqrt(T(4)) == T(2));
    EXPECT(T, is(kairn::ieee1788::sqrt(iv(-1, 4)), T(0), T(2)));
    EXPECT(T, is(kairn::sqrt(kairn::unverified(iv(4, 9))), T(2), T(3)));
}

template <class T>
void reverse_product() {
    const T inf = std::numeric_limits<T>::infinity();
    auto iv = [](T a, T b) { return I<T>(a, b); };
    auto pair_is = [](const kairn::IntervalPair<T, 1>& p, T a, T b, T c, T d) {
        return is(p.first, a, b) && is(p.second, c, d);
    };
    // B and C both contain 0: every x solves x 0 = 0.
    EXPECT(T, pair_is(kairn::mul_rev_to_pair(iv(-1, 1), iv(-1, 1)), -inf, inf, T(1), T(0)));
    EXPECT(T, pair_is(kairn::mul_rev_to_pair(iv(0, 0), iv(-1, 1)), -inf, inf, T(1), T(0)));
    EXPECT(T, pair_is(kairn::mul_rev_to_pair(iv(0, 2), iv(0, 0)), -inf, inf, T(1), T(0)));
    // B = [0, 0] and C away from 0: no solution.
    EXPECT(T, pair_is(kairn::mul_rev_to_pair(iv(0, 0), iv(1, 2)), T(1), T(0), T(1), T(0)));
    // 0 strictly inside B and C away from 0: two half-lines, the lower one first.
    EXPECT(T, pair_is(kairn::mul_rev_to_pair(iv(-1, 1), iv(1, 2)), -inf, T(-1), T(1), inf));
    EXPECT(T, pair_is(kairn::mul_rev_to_pair(iv(-1, 1), iv(-2, -1)), -inf, T(-1), T(1), inf));
    EXPECT(T, pair_is(kairn::mul_rev_to_pair(iv(-2, 4), iv(1, 2)), -inf, T(-0.5), T(0.25), inf));
    // B on one side of 0: C / B, one interval.
    EXPECT(T, pair_is(kairn::mul_rev_to_pair(iv(1, 2), iv(2, 4)), T(1), T(4), T(1), T(0)));
    EXPECT(T, pair_is(kairn::mul_rev_to_pair(iv(0, 1), iv(1, 2)), T(1), inf, T(1), T(0)));
    EXPECT(T, pair_is(kairn::mul_rev_to_pair(iv(-1, 0), iv(1, 2)), -inf, T(-1), T(1), T(0)));
    // An empty operand.
    EXPECT(T, pair_is(kairn::mul_rev_to_pair(I<T>::empty(), iv(1, 2)), T(1), T(0), T(1), T(0)));
    EXPECT(T, pair_is(kairn::mul_rev_to_pair(iv(1, 2), I<T>::empty()), T(1), T(0), T(1), T(0)));
    EXPECT(T, pair_is(kairn::ieee1788::mulRevToPair(iv(-1, 1), iv(1, 2)), -inf, T(-1), T(1), inf));
    // A marked operand: the same bits.
    EXPECT(T, pair_is(kairn::mul_rev_to_pair(kairn::unverified(iv(-2, 4)), iv(1, 2)), -inf, T(-0.5), T(0.25), inf));
    EXPECT(T, pair_is(kairn::mul_rev_to_pair(iv(1, 2), kairn::unverified(iv(2, 4))), T(1), T(4), T(1), T(0)));
}

template <class T>
void balls() {
    const B<T> q = B<T>(T(1)) / B<T>(T(4));
    EXPECT(T, !q.is_empty() && q.contains(T(0.25)));
    EXPECT(T, (B<T>(T(1)) / B<T>(T(0))).is_empty());
    EXPECT(T, (B<T>::empty() / B<T>(T(2))).is_empty());
    EXPECT(T, kairn::recip(B<T>(T(4))).contains(T(0.25)));
    const B<T> r = kairn::sqrt(B<T>(T(4)));
    EXPECT(T, !r.is_empty() && r.contains(T(2)));
    EXPECT(T, kairn::sqrt(B<T>(T(-4))).is_empty());
    B<T> x = B<T>(T(3));
    x /= B<T>(T(3));
    EXPECT(T, x.contains(T(1)));
    // A divisor that contains 0 and is not a point: the whole line, but for the point 0 divided.
    EXPECT(T, (B<T>(T(1)) / B<T>(T(1), T(2))).is_whole());
    EXPECT(T, (B<T>(T(1)) / B<T>(T(1), T(1))).is_whole());
    const B<T> z = B<T>(T(0)) / B<T>(T(1), T(2));
    EXPECT(T, !z.is_empty() && z.contains(T(0)) && !z.contains(T(1)));
    // The marked forms: the same bits.
    auto same = [](const B<T>& a, const B<T>& b) {
        return bits(a.center().limb[0]) == bits(b.center().limb[0]) && bits(a.radius()) == bits(b.radius());
    };
    EXPECT(T, same(kairn::unverified(B<T>(T(1))) / B<T>(T(3)), B<T>(T(1)) / B<T>(T(3))));
    EXPECT(T, same(B<T>(T(1)) / kairn::unverified(B<T>(T(3))), B<T>(T(1)) / B<T>(T(3))));
    EXPECT(T, same(kairn::recip(kairn::unverified(B<T>(T(3)))), kairn::recip(B<T>(T(3)))));
    EXPECT(T, same(kairn::sqrt(kairn::unverified(B<T>(T(2)))), kairn::sqrt(B<T>(T(2)))));
}

// Intervals of two limbs (interval_div_2, interval_sqrt_2).
template <class T>
using J = kairn::Interval<T, 2>;

// Whether the bound b of two limbs is v (a number of T, or an infinity) for a zero or an infinite
// v, and otherwise on its side of v (below for the lower bound) and within 40 u^2 |v| of it. The
// difference is computed in T: b0 - v is exact (b0 is v rounded outward and moved, within a factor
// 2), and its sum with the tail keeps the sign of the exact difference.
template <class T>
bool near(const kairn::Expansion<T, 2>& b, T v, bool lower) {
    const T b0 = b.limb[0], b1 = b.limb[1];
    if (v == T(0) || !std::isfinite(v)) return b0 == v && b1 == T(0);
    if (!std::isfinite(b0) || !std::isfinite(b1)) return false;
    const T d = (b0 - v) + b1;  // the bound minus v
    const T u = std::numeric_limits<T>::epsilon() / 2;
    const T limit = T(40) * u * u * std::fabs(v);
    return lower ? (d <= T(0) && -d <= limit) : (d >= T(0) && d <= limit);
}
template <class T>
bool is2(const J<T>& z, T lo, T hi) {
    if (lo > hi) return z.is_empty();
    return !z.is_empty() && near(z.lower(), lo, true) && near(z.upper(), hi, false);
}

template <class T>
void division2() {
    using L = std::numeric_limits<T>;
    const T inf = L::infinity();
    const J<T> empty = J<T>::empty(), whole = J<T>::whole();
    auto iv = [](T a, T b) { return J<T>(a, b); };
    // A divisor away from 0, of either sign; the bounds of the range are numbers of T.
    EXPECT(T, is2(iv(1, 2) / iv(4, 8), T(0.125), T(0.5)));
    EXPECT(T, is2(iv(1, 2) / iv(-8, -4), T(-0.5), T(-0.125)));
    EXPECT(T, is2(iv(-2, 1) / iv(4, 8), T(-0.5), T(0.25)));
    EXPECT(T, is2(iv(-2, 1) / iv(-8, -4), T(-0.25), T(0.5)));
    // 0 at an end of the divisor: half-lines; a zero dividend bound gives 0 exactly.
    EXPECT(T, is2(iv(1, 2) / iv(0, 4), T(0.25), inf));
    EXPECT(T, is2(iv(1, 2) / iv(-4, 0), -inf, T(-0.25)));
    EXPECT(T, is2(iv(-2, -1) / iv(0, 4), -inf, T(-0.25)));
    EXPECT(T, is2(iv(-2, -1) / iv(-4, 0), T(0.25), inf));
    EXPECT(T, is2(iv(0, 2) / iv(0, 4), T(0), inf));
    EXPECT(T, is2(iv(-1, 0) / iv(0, 4), -inf, T(0)));
    EXPECT(T, is2(iv(0, 2) / iv(-4, 0), -inf, T(0)));
    // 0 inside the divisor, or a dividend of both signs over a divisor that contains 0.
    EXPECT(T, is2(iv(1, 2) / iv(-4, 4), -inf, inf));
    EXPECT(T, is2(iv(-1, 2) / iv(0, 4), -inf, inf));
    EXPECT(T, is2(iv(-1, 2) / iv(-4, 0), -inf, inf));
    // [0, 0] over a divisor that is not [0, 0]; the divisor [0, 0]; empty operands.
    EXPECT(T, is2(iv(0, 0) / iv(-4, 4), T(0), T(0)));
    EXPECT(T, is2(iv(0, 0) / iv(0, 4), T(0), T(0)));
    EXPECT(T, is2(iv(0, 0) / whole, T(0), T(0)));
    EXPECT(T, (iv(1, 2) / iv(0, 0)).is_empty());
    EXPECT(T, (iv(0, 0) / iv(0, 0)).is_empty());
    EXPECT(T, (whole / iv(0, 0)).is_empty());
    EXPECT(T, (empty / iv(1, 2)).is_empty());
    EXPECT(T, (iv(1, 2) / empty).is_empty());
    // Unbounded operands: x / inf = 0 as a bound of the range.
    EXPECT(T, is2(whole / iv(1, 2), -inf, inf));
    EXPECT(T, is2(iv(1, inf) / iv(1, inf), T(0), inf));
    EXPECT(T, is2(iv(1, 2) / iv(1, inf), T(0), T(2)));
    EXPECT(T, is2(iv(-inf, -1) / iv(1, inf), -inf, T(0)));
    EXPECT(T, is2(iv(1, 2) / iv(-inf, -1), T(-2), T(0)));
    EXPECT(T, is2(iv(1, 2) / whole, -inf, inf));
    // An inexact quotient: 1/3 inside, within about 36 u^2 of it on each side.
    const J<T> third = iv(1, 1) / iv(3, 3);
    EXPECT(T, !third.is_empty() && third.lower().limb[0] <= T(1) / T(3) && third.upper().limb[0] >= T(1) / T(3));
    EXPECT(T, third.contains(kairn::Expansion<T, 2>(T(1)) / kairn::Expansion<T, 2>(T(3))));
    // Beyond half the overflow threshold: a bound may be infinite, never a wrong finite one. The
    // quotient 2 Omega of [Omega, Omega] / [1/2, 1/2] overflows in the leading limb, and both bounds
    // are infinite (the whole line, which contains it); Omega / 1 stays finite.
    const T big = L::max();
    const J<T> over = iv(big, big) / iv(T(0.5), T(0.5));
    EXPECT(T, !over.is_empty() && over.upper().limb[0] == inf);
    const J<T> one = iv(big, big) / iv(T(1), T(1));
    EXPECT(T, !one.is_empty() && one.lower().limb[0] == big && one.upper().limb[0] == big &&
                  one.lower().limb[1] <= T(0) && one.upper().limb[1] >= T(0));
    // The forms with a number: a point interval.
    EXPECT(T, is2(iv(1, 2) / T(4), T(0.25), T(0.5)));
    EXPECT(T, is2(T(1) / iv(4, 8), T(0.125), T(0.25)));
    EXPECT(T, (iv(1, 2) / T(0)).is_empty());
    EXPECT(T, is2(T(0) / iv(4, 8), T(0), T(0)));
    EXPECT(T, is2(iv(1, 2) / L::quiet_NaN(), -inf, inf));
    J<T> x = iv(1, 2);
    x /= iv(4, 8);
    EXPECT(T, is2(x, T(0.125), T(0.5)));
    x = iv(1, 2);
    x /= T(2);
    EXPECT(T, is2(x, T(0.5), T(1)));
    // Marked operands, recip(Y) as Interval(1) / Y bit for bit, the standard's spelling.
    EXPECT(T, is2(iv(1, 2) / kairn::unverified(iv(4, 8)), T(0.125), T(0.5)));
    const J<T> ys[] = {iv(4, 8), iv(-8, -4), iv(0, 4), iv(-4, 0), iv(-4, 4), iv(0, 0), iv(3, 7), iv(1, inf), whole, empty};
    for (const J<T>& y : ys) {
        const J<T> r = kairn::recip(y), q = J<T>(T(1)) / y, s = kairn::ieee1788::recip(y);
        EXPECT(T, r.is_empty() == q.is_empty() && s.is_empty() == q.is_empty());
        if (!q.is_empty()) {
            for (int i = 0; i < 2; ++i) {
                EXPECT(T, bits(r.lower().limb[i]) == bits(q.lower().limb[i]) &&
                              bits(r.upper().limb[i]) == bits(q.upper().limb[i]) &&
                              bits(s.lower().limb[i]) == bits(q.lower().limb[i]) &&
                              bits(s.upper().limb[i]) == bits(q.upper().limb[i]));
            }
        }
    }
    EXPECT(T, is2(kairn::recip(iv(0, 4)), T(0.25), inf));
    EXPECT(T, is2(kairn::recip(kairn::unverified(iv(2, 4))), T(0.25), T(0.5)));
    // mul_rev_to_pair: the cases of one limb.
    auto pair_is = [](const kairn::IntervalPair<T, 2>& p, T a, T b, T c, T d) {
        return is2(p.first, a, b) && is2(p.second, c, d);
    };
    EXPECT(T, pair_is(kairn::mul_rev_to_pair(iv(-1, 1), iv(-1, 1)), -inf, inf, T(1), T(0)));
    EXPECT(T, pair_is(kairn::mul_rev_to_pair(iv(0, 0), iv(1, 2)), T(1), T(0), T(1), T(0)));
    EXPECT(T, pair_is(kairn::mul_rev_to_pair(iv(-1, 1), iv(1, 2)), -inf, T(-1), T(1), inf));
    EXPECT(T, pair_is(kairn::mul_rev_to_pair(iv(-1, 1), iv(-2, -1)), -inf, T(-1), T(1), inf));
    EXPECT(T, pair_is(kairn::mul_rev_to_pair(iv(-2, 4), iv(1, 2)), -inf, T(-0.5), T(0.25), inf));
    EXPECT(T, pair_is(kairn::mul_rev_to_pair(iv(1, 2), iv(2, 4)), T(1), T(4), T(1), T(0)));
    EXPECT(T, pair_is(kairn::mul_rev_to_pair(iv(0, 1), iv(1, 2)), T(1), inf, T(1), T(0)));
    EXPECT(T, pair_is(kairn::mul_rev_to_pair(J<T>::empty(), iv(1, 2)), T(1), T(0), T(1), T(0)));
    EXPECT(T, pair_is(kairn::ieee1788::mulRevToPair(iv(-1, 1), iv(1, 2)), -inf, T(-1), T(1), inf));
    EXPECT(T, pair_is(kairn::mul_rev_to_pair(kairn::unverified(iv(-2, 4)), iv(1, 2)), -inf, T(-0.5), T(0.25), inf));
}

template <class T>
void square_root2() {
    using L = std::numeric_limits<T>;
    const T inf = L::infinity();
    auto iv = [](T a, T b) { return J<T>(a, b); };
    EXPECT(T, is2(kairn::sqrt(iv(4, 9)), T(2), T(3)));
    EXPECT(T, is2(kairn::sqrt(iv(-4, 9)), T(0), T(3)));
    EXPECT(T, kairn::sqrt(iv(-4, -1)).is_empty());
    EXPECT(T, is2(kairn::sqrt(iv(-inf, 0)), T(0), T(0)));
    EXPECT(T, is2(kairn::sqrt(iv(0, 0)), T(0), T(0)));
    EXPECT(T, is2(kairn::sqrt(iv(1, inf)), T(1), inf));
    EXPECT(T, is2(kairn::sqrt(J<T>::whole()), T(0), inf));
    EXPECT(T, kairn::sqrt(J<T>::empty()).is_empty());
    // An inexact root: sqrt(2) inside.
    const J<T> r2 = kairn::sqrt(iv(2, 2));
    EXPECT(T, !r2.is_empty() && r2.contains(kairn::sqrt(kairn::Expansion<T, 2>(T(2)))));
    // Near the largest number: finite bounds (the root is far below the overflow threshold).
    const J<T> top = kairn::sqrt(iv(L::max(), L::max()));
    EXPECT(T, !top.is_empty() && std::isfinite(top.lower().limb[0]) && std::isfinite(top.upper().limb[0]));
    // Unqualified beside std::sqrt, the standard's spelling, a marked operand.
    using std::sqrt;
    EXPECT(T, is2(sqrt(iv(4, 9)), T(2), T(3)));
    EXPECT(T, is2(kairn::ieee1788::sqrt(iv(-1, 4)), T(0), T(2)));
    EXPECT(T, is2(kairn::sqrt(kairn::unverified(iv(4, 9))), T(2), T(3)));
}

// Balls of two limbs (through Interval<T, 2>).
template <class T>
using B2 = kairn::Ball<T, 2>;

template <class T>
void balls2() {
    using E = kairn::Expansion<T, 2>;
    const B2<T> q = B2<T>(E(T(1))) / B2<T>(E(T(4)));
    EXPECT(T, !q.is_empty() && q.contains(E(T(0.25))));
    const B2<T> third = B2<T>(E(T(1))) / B2<T>(E(T(3)));
    EXPECT(T, !third.is_empty() && third.contains(E(T(1)) / E(T(3))));
    EXPECT(T, (B2<T>(E(T(1))) / B2<T>(E(T(0)))).is_empty());
    EXPECT(T, (B2<T>::empty() / B2<T>(E(T(2)))).is_empty());
    EXPECT(T, (B2<T>(E(T(2))) / B2<T>::empty()).is_empty());
    EXPECT(T, kairn::recip(B2<T>(E(T(4)))).contains(E(T(0.25))));
    EXPECT(T, kairn::recip(B2<T>(E(T(3)))).contains(E(T(1)) / E(T(3))));
    const B2<T> r = kairn::sqrt(B2<T>(E(T(4))));
    EXPECT(T, !r.is_empty() && r.contains(E(T(2))));
    const B2<T> r2 = kairn::sqrt(B2<T>(E(T(2))));
    EXPECT(T, !r2.is_empty() && r2.contains(kairn::sqrt(E(T(2)))));
    EXPECT(T, kairn::sqrt(B2<T>(E(T(-4)))).is_empty());
    EXPECT(T, kairn::sqrt(B2<T>::empty()).is_empty());
    B2<T> x = B2<T>(E(T(3)));
    x /= B2<T>(E(T(3)));
    EXPECT(T, x.contains(E(T(1))));
    // A divisor that contains 0 and is not a point: the whole line, but for the point 0 divided.
    EXPECT(T, (B2<T>(E(T(1))) / B2<T>(E(T(1)), T(2))).is_whole());
    const B2<T> z = B2<T>(E(T(0))) / B2<T>(E(T(1)), T(2));
    EXPECT(T, !z.is_empty() && z.contains(E(T(0))) && !z.contains(E(T(1))));
    // A wide ball: [1, 3] / [2, 4] contains [1/4, 3/2].
    const B2<T> w = B2<T>(E(T(2)), T(1)) / B2<T>(E(T(3)), T(1));
    EXPECT(T, !w.is_empty() && w.contains(E(T(0.25))) && w.contains(E(T(1.5))) && w.contains(E(T(0.75))));
    // The marked forms: the same bits.
    auto same = [](const B2<T>& a, const B2<T>& b) {
        return bits(a.center().limb[0]) == bits(b.center().limb[0]) &&
               bits(a.center().limb[1]) == bits(b.center().limb[1]) && bits(a.radius()) == bits(b.radius());
    };
    EXPECT(T, same(kairn::unverified(B2<T>(E(T(1)))) / B2<T>(E(T(3))), B2<T>(E(T(1))) / B2<T>(E(T(3)))));
    EXPECT(T, same(B2<T>(E(T(1))) / kairn::unverified(B2<T>(E(T(3)))), B2<T>(E(T(1))) / B2<T>(E(T(3)))));
    EXPECT(T, same(kairn::recip(kairn::unverified(B2<T>(E(T(3))))), kairn::recip(B2<T>(E(T(3))))));
    EXPECT(T, same(kairn::sqrt(kairn::unverified(B2<T>(E(T(2))))), kairn::sqrt(B2<T>(E(T(2))))));
}

template <class T>
void all() {
    division<T>();
    square_root<T>();
    reverse_product<T>();
    balls<T>();
    division2<T>();
    square_root2<T>();
    balls2<T>();
}

}  // namespace

int main() {
    all<double>();
    all<float>();
    std::printf("api.interval_div: %ld checks, %ld failures\n", checked, failures);
    return failures ? 1 : 0;
}
