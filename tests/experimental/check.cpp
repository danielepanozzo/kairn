// experimental.expansion4.check (tests/experimental/CMakeLists.txt): exact checks of the experimental
// Expansion<T, 4> (include/kairn/experimental/expansion4.hpp; EXPERIMENTAL, PARTLY VERIFIED: its sum
// and difference are proved; its product, its square and its operations written by hand are not),
// through its public operators and functions, with float and double limbs. Tests, not proofs.
//
//   check CASES SEED      CASES cases of each class below, for each operation and each limb type
//
// 1. Arithmetic: x + y, x - y, x * y, square(x), and the mixed forms x + a, a - x, x * a (a a value of
//    T) and x + y2, x * y2 (y2 a two-limb number), on random normalized operands of six classes
//    (uniform exponents, close, cancelling to a depth of one to three limbs, ties in the tails, near
//    underflow, near overflow; the generator of experiments/expansion4/cpp/hw4.cpp). Every result
//    must be canonical; with a finite leading limb, normalized and within a bound (8u^4 |v| for sums,
//    the constant Zhang and Aiken published, kept as a tested claim: tighter than the proved
//    16/(1 - 2u) u^4 |v|; 256u^4 |v| + 5 eta for products and 256u^4 |v| + 3 eta for squares, the
//    bounds the header quotes; v the exact result), judged in exact integer arithmetic; after an overflow, (+-inf, 0, 0, 0)
//    with the sign of T's operation on the leading limbs, and never where the header says the result
//    is finite. Printed: the largest |z - v| / (u^4 |v|) away from underflow (|v| >= 2^(4p) eta), the
//    largest excess over the relative term in units of eta, and the least |v| / Omega of an overflow
//    (Omega the largest finite number).
// 2. Special values: every pair of a list of numbers (zeros, the smallest subnormal, one, the largest
//    finite number as one limb and as a full quadruple, an infinity of each sign, a NaN, and random
//    quadruples): an operand that is not finite gives the canonical form of T's operation on the
//    leading limbs; the result is canonical in every case.
// 3. Comparisons: <, <=, >, >=, == and != against the sign of x - y computed exactly, on pairs of the
//    classes above, on pairs of equal values written in two different normalized forms (a tail at a
//    tie: (a, h, h 2^-p, 0) and (succ(a), -pred(h), 0, 0) with h half an ulp of a), on such pairs
//    moved apart by the smallest subnormal, and on the special values (an infinity equals itself, a
//    NaN is unordered).
// 4. Conversions: T, Expansion<T, 1> and Expansion<T, 2> to four limbs and back give the same limbs
//    (+0 for -0); four limbs to two: normalized and within 3u^2/(1 - 4u) |x| (exactly judged); to one:
//    the value rounded to nearest, except, exactly where the header says, when x0 + x1 is halfway
//    between two numbers of T and x2 lies beyond x1 (then x0); from_limbs keeps the limbs.
// 5. The exact operations (EXPERIMENTAL, NOT VERIFIED, as the rest): floor, ceil, trunc, round,
//    roundeven, sign, to_down, to_up, ldexp, half, isfinite, isnan, isinf and signbit on CASES / 4
//    numbers of each of the classes above and of five more (exponents spread over the limbs, -4 to
//    4p + 4; leading limbs at 2^(p-1), 2^p, 2^(2p) and 2^(4p) and next to them; sparse numbers whose
//    last limb is near 1 under a leading limb up to 2^e_max; a limb forced to a half-integer, with a
//    zero, positive or negative tail; values below 1 and subnormal ones), and on a list of special
//    values (zeros, eta, halves, Omega, the infinities, a NaN, the constants of numeric_limits,
//    half-integers at 2^(p-1), ties in the last of four sparse limbs), each judged against the exact
//    result in integer arithmetic: an integer rounding must be canonical, normalized and exactly the
//    integer; ldexp (six scalings of each number, half among them) normalized, within eta of 2^n x,
//    exact where the header says, and finite where |2^n x| <= Omega; to_down and to_up the
//    neighbours of the exact value in T; sign the exact sign. min, max and <=> are checked with the
//    comparisons of 3 (the operand min and max return, and <=> agreeing with the exact sign and
//    with <, > and ==). std::numeric_limits<Expansion<T, 4>>: each constant against its derivation
//    in the header. A few results are also computed in constant expressions (static_assert).
//
// Exit status 0 when every check passes, 1 otherwise; the first failures are printed.
#define KAIRN_EXPERIMENTAL_UNVERIFIED
#include <kairn/experimental/expansion4.hpp>

#include <algorithm>
#include <array>
#include <cmath>
#include <compare>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <limits>
#include <random>
#include <string>
#include <vector>

namespace {

template <class T>
using E4 = kairn::Expansion<T, 4>;
template <class T>
using E2 = kairn::Expansion<T, 2>;
template <class T>
using E1 = kairn::Expansion<T, 1>;

template <class T>
constexpr int P = std::numeric_limits<T>::digits;  // 53, 24
template <class T>
constexpr int QMIN = std::numeric_limits<T>::min_exponent - P<T>;  // -1074, -149: eta = 2^QMIN
template <class T>
constexpr int EMAX = std::numeric_limits<T>::max_exponent - 1;  // 1023, 127

long failures = 0;
void fail(const std::string& what) {
    if (++failures <= 20) std::printf("FAIL %s\n", what.c_str());
}
template <class T>
std::string text(const T* x, int n) {
    std::string s;
    char b[64];
    for (int i = 0; i < n; ++i) {
        std::snprintf(b, sizeof b, "%s%a", i ? " " : "", static_cast<double>(x[i]));
        s += b;
    }
    return s;
}

// --- Exact arithmetic ----------------------------------------------------------------------------
//
// A two's complement integer of W words of 32 bits in units of 2^-OFF: every limb of double or
// float, every product of two and every shift right by at most 4p of such a product is a whole
// number of units, and the largest sum here is below 2^2100.
struct Big {
    static constexpr int W = 144, OFF = 2400;
    std::uint32_t w[W];
    Big() { std::memset(w, 0, sizeof w); }
    // + or - m 2^(pos - OFF), pos >= 0.
    void addbits(std::uint64_t m, int pos, bool neg) {
        const int q = pos / 32, r = pos % 32;
        const std::uint64_t lo = m << r, hi = r ? m >> (64 - r) : 0;
        const std::uint32_t parts[3] = {std::uint32_t(lo), std::uint32_t(lo >> 32), std::uint32_t(hi)};
        std::uint64_t carry = 0;
        for (int i = 0; q + i < W; ++i) {
            const std::uint64_t part = i < 3 ? parts[i] : 0;
            if (i >= 3 && carry == 0) break;
            if (!neg) {
                const std::uint64_t s = std::uint64_t(w[q + i]) + part + carry;
                w[q + i] = std::uint32_t(s);
                carry = s >> 32;
            } else {
                const std::uint64_t d = std::uint64_t(w[q + i]) - part - carry;
                w[q + i] = std::uint32_t(d);
                carry = (d >> 32) ? 1 : 0;
            }
        }
    }
    // |v| = m 2^e with m an integer, v finite and not zero.
    template <class T>
    static void decompose(T v, std::uint64_t& m, int& e) {
        int ex = 0;
        const T f = std::frexp(std::fabs(v), &ex);
        m = std::uint64_t(std::ldexp(f, P<T>));
        e = ex - P<T>;
    }
    template <class T>
    void add(T v, bool neg = false) {
        if (v == 0) return;
        std::uint64_t m = 0;
        int e = 0;
        decompose(v, m, e);
        addbits(m, e + OFF, neg != (v < 0));
    }
    // + or - a b exactly: the significands in halves of 27 bits, four partial products.
    template <class T>
    void add_prod(T a, T b, bool neg = false) {
        if (a == 0 || b == 0) return;
        std::uint64_t ma = 0, mb = 0;
        int ea = 0, eb = 0;
        decompose(a, ma, ea);
        decompose(b, mb, eb);
        const bool n = neg != ((a < 0) != (b < 0));
        const std::uint64_t a0 = ma & 0x7ffffff, a1 = ma >> 27, b0 = mb & 0x7ffffff, b1 = mb >> 27;
        const int e = ea + eb + OFF;
        addbits(a0 * b0, e, n);
        addbits(a0 * b1, e + 27, n);
        addbits(a1 * b0, e + 27, n);
        addbits(a1 * b1, e + 54, n);
    }
    void add(const Big& o, bool neg = false) {
        std::uint64_t carry = neg ? 1 : 0;
        for (int i = 0; i < W; ++i) {
            const std::uint64_t s = std::uint64_t(w[i]) + (neg ? std::uint32_t(~o.w[i]) : o.w[i]) + carry;
            w[i] = std::uint32_t(s);
            carry = s >> 32;
        }
    }
    bool negative() const { return w[W - 1] >> 31; }
    bool zero() const {
        for (int i = 0; i < W; ++i)
            if (w[i]) return false;
        return true;
    }
    int sign() const { return negative() ? -1 : zero() ? 0 : 1; }
    Big abs() const {
        if (!negative()) return *this;
        Big z;
        z.add(*this, true);
        return z;
    }
    // A value >= 0 shifted right by s bits, rounded up (exact when no bit is lost).
    Big shr_up(int s) const {
        Big z;
        const int q = s / 32, r = s % 32;
        bool lost = false;
        for (int i = 0; i < W; ++i) {
            if (i < q) lost = lost || w[i];
            if (i == q && r) lost = lost || (w[i] & ((1u << r) - 1));
            const std::uint64_t lo = i + q < W ? w[i + q] : 0, hi = i + q + 1 < W ? w[i + q + 1] : 0;
            z.w[i] = std::uint32_t(((hi << 32) | lo) >> r);
        }
        if (lost) z.addbits(1, 0, false);
        return z;
    }
    // Whether a <= b, for values of any sign.
    friend bool le(const Big& a, const Big& b) {
        Big d = b;
        d.add(a, true);
        return !d.negative();
    }
    // |v| 2^shift as a long double, from the leading 96 bits (for printing ratios only; shift keeps
    // it in the range of a double where long double is one).
    long double mag(int shift = 0) const {
        const Big a = abs();
        for (int i = W - 1; i >= 0; --i)
            if (a.w[i]) {
                long double v = 0;
                for (int k = 0; k < 3; ++k) v = v * 4294967296.0L + (i - k >= 0 ? a.w[i - k] : 0);
                return std::ldexp(v, 32 * (i - 2) - OFF + shift);
            }
        return 0;
    }
    // The exponent of the leading bit of |v| (v not zero).
    int top() const {
        const Big a = abs();
        for (int i = W - 1; i >= 0; --i)
            if (a.w[i]) {
                int b = 31;
                while (!(a.w[i] >> b)) --b;
                return 32 * i + b - OFF;
            }
        return -OFF;
    }
};

// --- Operands ------------------------------------------------------------------------------------

struct Rng {
    std::mt19937_64 g;
    explicit Rng(std::uint64_t s) : g(s) {}
    std::uint64_t u64() { return g(); }
    int below(int n) { return int(g() % std::uint64_t(n)); }
    bool coin(int a, int b) { return below(b) < a; }
};
template <class T>
bool normalized(const T* z) {
    for (int i = 0; i < 4; ++i)
        if (!std::isfinite(z[i])) return false;
    for (int i = 0; i < 3; ++i)
        if (!(z[i] + z[i + 1] == z[i])) return false;
    return true;
}
// A number whose leading bit is 2^e (subnormal below the normal range), of random significand and
// sign, often an extreme one.
template <class T>
T number(Rng& r, int e) {
    std::uint64_t m = 0;
    const std::uint64_t lo = std::uint64_t(1) << (P<T> - 1), hi = (std::uint64_t(1) << P<T>) - 1;
    switch (r.below(7)) {
        case 0: m = lo; break;
        case 1: m = hi; break;
        case 2: m = lo + 1; break;
        case 3: m = hi - 1; break;
        case 4: m = lo | (std::uint64_t(1) << r.below(P<T> - 1)); break;
        default: m = lo + r.u64() % (hi - lo + 1);
    }
    e = std::min(e, EMAX<T>);
    int q = e - P<T> + 1;
    if (q < QMIN<T>) {
        m >>= std::min(QMIN<T> - q, 63);
        q = QMIN<T>;
    }
    const T v = std::ldexp(T(m), q);
    return r.coin(1, 2) ? -v : v;
}
// A tail of a: a number t with a + t == a, mostly a full continuation (gap 0), sometimes a few
// binades lower, sometimes zero.
template <class T>
T tail(Rng& r, T a) {
    if (a == 0 || r.coin(1, 16)) return 0;
    for (int tries = 0; tries < 30; ++tries) {
        const int k = r.below(10);
        const int gap = k < 4 ? 0 : k < 8 ? 1 + r.below(3) : r.below(2 * P<T> + 1);
        const int e = std::ilogb(a) - P<T> - gap;
        if (e < QMIN<T>) return 0;
        const T v = (gap == 0 && r.coin(1, 3)) ? std::ldexp(T(1), e) * (r.coin(1, 2) ? T(1) : T(-1)) : number<T>(r, e);
        if (a + v == a) return v;
    }
    return 0;
}
template <class T>
void expansion(Rng& r, T h, T* x) {
    x[0] = h;
    for (int i = 1; i < 4; ++i) x[i] = x[i - 1] == 0 ? T(0) : tail(r, x[i - 1]);
}

enum class Op { add, sub, mul, sqr, add_limb, limb_sub, mul_limb, add_two, mul_two };
const char* const op_names[] = {"x + y", "x - y", "x * y", "square(x)", "x + a", "a - x", "x * a", "x + y2", "x * y2"};
constexpr int n_ops = 9;
bool product(Op op) { return op == Op::mul || op == Op::sqr || op == Op::mul_limb || op == Op::mul_two; }

enum class Class { uniform, close, cancel, ties, under, over };
const char* const class_names[] = {"uniform", "close", "cancel", "ties", "under", "over"};
constexpr int n_classes = 6;

// Operands x, y of the class for the operation (experiments/expansion4/cpp/hw4.cpp, make_case); the
// mixed forms then keep one limb or two of y.
template <class T>
void make_case(Rng& r, Op op, Class c, T* x, T* y) {
    const bool sum = !product(op);
    int ex = r.below(41) - 20, ey = ex - r.below(4 * P<T> + 8);
    if (!sum) ey = r.below(41) - 20;
    const int emin = std::numeric_limits<T>::min_exponent - 1;
    switch (c) {
        case Class::uniform:
            ex = r.below(81) - 40;
            ey = sum ? ex - r.below(5 * P<T>) : r.below(81) - 40;
            break;
        case Class::close: ey = ex - r.below(3); break;
        case Class::cancel: ey = ex; break;
        case Class::ties: ey = sum ? ex - P<T> - r.below(3 * P<T>) : ey; break;
        case Class::under:
            if (sum) {
                ex = emin + r.below(4 * P<T>);
                ey = ex - r.below(2 * P<T>);
            } else {
                const int target = emin - 2 * P<T> + r.below(6 * P<T>);
                ex = r.below(2 * P<T>) - P<T> + target / 2;
                ey = target - ex;
            }
            break;
        case Class::over:
            if (sum) {
                ex = EMAX<T> - r.below(4);
                ey = ex - r.below(4);
            } else {
                const int target = EMAX<T> - r.below(4);
                ex = target / 2 + r.below(9) - 4;
                ey = target - ex;
            }
            break;
    }
    expansion(r, number<T>(r, ex), x);
    T y0 = number<T>(r, ey);
    if (c == Class::cancel && sum) {
        // y0 = -x0 up to a few units in the last place, and tails cancelling x's to some depth.
        y0 = op == Op::add || op == Op::add_limb || op == Op::add_two ? -x[0] : x[0];
        const int k = r.below(7) - 3;
        for (int i = 0; i < (k < 0 ? -k : k); ++i)
            y0 = std::nextafter(y0, k > 0 ? std::numeric_limits<T>::infinity() : -std::numeric_limits<T>::infinity());
    }
    expansion(r, y0, y);
    if (c == Class::cancel && sum) {
        const T s = y0 == -x[0] || std::fabs(y0 + x[0]) < std::fabs(y0 - x[0]) ? T(-1) : T(1);
        const int depth = 1 + r.below(3);
        for (int i = 1; i <= depth && i < 4; ++i) {
            T t[4] = {y[0], y[1], y[2], y[3]};
            t[i] = s * x[i];
            if (r.coin(1, 3) && x[i] != 0)
                t[i] = std::nextafter(t[i], r.coin(1, 2) ? std::numeric_limits<T>::infinity() : -std::numeric_limits<T>::infinity());
            for (int j = i + 1; j < 4; ++j) t[j] = 0;
            if (i + 1 < 4 && t[i] != 0) t[i + 1] = tail(r, t[i]);
            if (!normalized(t)) break;
            std::copy(t, t + 4, y);
        }
    }
    if (c == Class::ties) {
        // Tails at exactly half an ulp of the limb before, of either sign, in both operands.
        for (T* e : {x, y})
            for (int i = 1; i < 4; ++i) {
                if (e[i - 1] == 0) break;
                const T h = std::ldexp(T(1), std::ilogb(e[i - 1]) - P<T>) * (r.coin(1, 2) ? T(1) : T(-1));
                if (e[i - 1] + h == e[i - 1] && r.coin(1, 2)) {
                    const T keep[4] = {e[0], e[1], e[2], e[3]};
                    e[i] = h;
                    for (int j = i + 1; j < 4; ++j) e[j] = 0;
                    if (i + 1 < 4) e[i + 1] = tail(r, e[i]);
                    if (!normalized(e)) std::copy(keep, keep + 4, e);
                }
            }
    }
    if (op == Op::sqr)
        for (int i = 0; i < 4; ++i) y[i] = x[i];
    if (op == Op::add_limb || op == Op::limb_sub || op == Op::mul_limb) y[1] = y[2] = y[3] = 0;
    if (op == Op::add_two || op == Op::mul_two) y[2] = y[3] = 0;
}

template <class T>
E4<T> four(const T* x) {
    return E4<T>::from_limbs(x);
}
template <class T>
E4<T> compute(Op op, const T* x, const T* y) {
    switch (op) {
        case Op::add: return four(x) + four(y);
        case Op::sub: return four(x) - four(y);
        case Op::mul: return four(x) * four(y);
        case Op::sqr: return kairn::square(four(x));
        case Op::add_limb: return four(x) + y[0];
        case Op::limb_sub: return y[0] - four(x);
        case Op::mul_limb: return four(x) * y[0];
        case Op::add_two: return four(x) + E2<T>::from_limbs(y);
        case Op::mul_two: return four(x) * E2<T>::from_limbs(y);
    }
    return E4<T>();
}
// T's operation on the leading limbs, which the fix-up multiplies by +inf.
template <class T>
T lead(Op op, const T* x, const T* y) {
    switch (op) {
        case Op::add:
        case Op::add_limb:
        case Op::add_two: return x[0] + y[0];
        case Op::sub: return x[0] - y[0];
        case Op::limb_sub: return y[0] - x[0];
        default: return std::fma(x[0], y[0], T(0));
    }
}
// The exact result.
template <class T>
Big exact(Op op, const T* x, const T* y) {
    Big v;
    if (product(op)) {
        for (int i = 0; i < 4; ++i)
            for (int k = 0; k < 4; ++k) v.add_prod(x[i], y[k]);
    } else {
        const bool minus_x = op == Op::limb_sub, minus_y = op == Op::sub;
        for (int i = 0; i < 4; ++i) {
            v.add(x[i], minus_x);
            v.add(y[i], minus_y);
        }
    }
    return v;
}
template <class T>
bool canonical(const E4<T>& z) {
    const T* l = z.limb;
    if (std::isfinite(l[0])) return normalized(l);
    if (!std::isnan(l[0])) return l[1] == 0 && l[2] == 0 && l[3] == 0;
    return std::isnan(l[1]) && std::isnan(l[2]) && std::isnan(l[3]);
}

struct Stats {
    long cases = 0, overflows = 0;
    long double ratio = 0;   // the largest |z - v| / (u^4 |v|) where |v| >= 2^(4p) eta
    long double excess = 0;  // the largest (|z - v| - c u^4 |v|) / eta
    long double least_overflow = 0;  // the least |v| / Omega among overflows
};

// Judges one result of finite operands; true if it passes.
template <class T>
bool judge(Op op, const T* x, const T* y, const E4<T>& z, Stats& st, const char* cls) {
    ++st.cases;
    const std::string where = std::string(op_names[int(op)]) + " " + (sizeof(T) == 8 ? "double" : "float") + " " +
                              cls + ": " + text(x, 4) + " ; " + text(y, 4) + " -> " + text(z.limb, 4);
    if (!canonical(z)) {
        fail("not canonical: " + where);
        return false;
    }
    const Big v = exact(op, x, y);
    const Big av = v.abs();
    const long double omega = std::numeric_limits<T>::max();
    if (!std::isfinite(z.limb[0])) {
        ++st.overflows;
        const T t = lead(op, x, y);
        const long double rho = av.mag(-EMAX<T>) / std::ldexp(omega, -EMAX<T>);
        if (st.overflows == 1 || rho < st.least_overflow) st.least_overflow = rho;
        if (std::isnan(z.limb[0]) || (t > 0) != (z.limb[0] > 0)) {
            fail("an overflow that is not +-inf with the sign of the leading operation: " + where);
            return false;
        }
        // Finite, as the header says, when |x| and |y| are at most 2^(e_max - 2) (a sum) or |x y| at
        // most 2^(e_max - 1) (a product).
        Big bound;
        bound.add(std::ldexp(T(1), product(op) ? EMAX<T> - 1 : EMAX<T> - 2));
        bool finite_claimed = false;
        if (product(op)) {
            finite_claimed = le(av, bound);
        } else {
            Big ax, ay;
            for (int i = 0; i < 4; ++i) {
                ax.add(x[i]);
                ay.add(y[i]);
            }
            finite_claimed = le(ax.abs(), bound) && le(ay.abs(), bound);
        }
        if (finite_claimed) {
            fail("an overflow where the header says the result is finite: " + where);
            return false;
        }
        return true;
    }
    Big e = v;
    for (int i = 0; i < 4; ++i) e.add(z.limb[i], true);
    const Big ae = e.abs();
    // The bound: 8u^4 |v| = |v| 2^(3 - 4p) for sums; 256u^4 |v| + 5 eta = |v| 2^(8 - 4p) + 5 eta for
    // products, + 3 eta for squares. The shift loses nothing (units of 2^-2400), so the comparison
    // is exact.
    Big allowed = av.shr_up(product(op) ? 4 * P<T> - 8 : 4 * P<T> - 3);
    if (product(op)) allowed.add(std::ldexp(T(op == Op::sqr ? 3 : 5), QMIN<T>));
    if (!le(ae, allowed)) {
        fail("above the bound: " + where);
        return false;
    }
    // The ratio, both scaled by the same power of two (exact enough for printing), where the result
    // is far enough from underflow; the excess over the relative term in units of eta, exactly to
    // the bits that mag keeps.
    if (!v.zero() && av.top() >= QMIN<T> + 4 * P<T>) {
        const int s = -av.top();
        st.ratio = std::max(st.ratio, std::ldexp(ae.mag(s) / av.mag(s), 4 * P<T>));
    }
    if (product(op)) {
        Big over = ae;
        over.add(av.shr_up(4 * P<T> - 8), true);
        if (!over.negative()) st.excess = std::max(st.excess, over.mag(-QMIN<T>));
    }
    return true;
}

template <class T>
void arithmetic(long cases, std::uint64_t seed) {
    for (int o = 0; o < n_ops; ++o) {
        const Op op = Op(o);
        Stats st;
        for (int c = 0; c < n_classes; ++c) {
            Rng r(seed * 1000003u + std::uint64_t(o) * 101u + std::uint64_t(c) * 7u + sizeof(T));
            for (long i = 0; i < cases; ++i) {
                T x[4], y[4];
                make_case(r, op, Class(c), x, y);
                if (!normalized(x) || !normalized(y)) continue;
                judge(op, x, y, compute(op, x, y), st, class_names[c]);
            }
        }
        std::printf("  %-10s %-6s %8ld cases, %6ld overflows (least |v|/Omega %.6Lg); largest |z - v|/(u^4 |v|) %.4Lg",
                    op_names[o], sizeof(T) == 8 ? "double" : "float", st.cases, st.overflows, st.least_overflow, st.ratio);
        if (product(op)) std::printf(", excess over 256u^4 |v| %.4Lg eta", st.excess);
        std::printf("\n");
    }
}

// --- Special values ------------------------------------------------------------------------------

template <class T>
void special(std::uint64_t seed) {
    const T inf = std::numeric_limits<T>::infinity(), nan = std::numeric_limits<T>::quiet_NaN();
    const T mx = std::numeric_limits<T>::max(), eta = std::numeric_limits<T>::denorm_min();
    std::vector<std::array<T, 4>> list = {{0, 0, 0, 0},       {-0.0f, 0, 0, 0}, {eta, 0, 0, 0}, {-eta, 0, 0, 0},
                                          {1, 0, 0, 0},       {-1, 0, 0, 0},    {mx, 0, 0, 0},  {-mx, 0, 0, 0},
                                          {inf, 0, 0, 0},     {-inf, 0, 0, 0},  {nan, nan, nan, nan}};
    // The largest quadruple: Omega's continuation, each limb the largest tail of the one before.
    std::array<T, 4> big = {mx, 0, 0, 0};
    for (int i = 1; i < 4; ++i) {
        const T h = std::ldexp(T(1), std::ilogb(big[i - 1]) - P<T>);  // half an ulp of the limb before
        big[i] = big[i - 1] + h == big[i - 1] ? h : std::nextafter(h, T(0));
    }
    list.push_back(big);
    Rng r(seed + 17);
    for (int k = 0; k < 8; ++k) {
        std::array<T, 4> a{};
        expansion(r, number<T>(r, r.below(21) - 10), a.data());
        list.push_back(a);
    }
    long n = 0;
    for (const auto& a : list)
        for (const auto& b : list) {
            const T* x = a.data();
            const T* y = b.data();
            for (Op op : {Op::add, Op::sub, Op::mul, Op::sqr}) {
                const bool finite = std::isfinite(x[0]) && (op == Op::sqr || std::isfinite(y[0]));
                const E4<T> z = compute(op, x, op == Op::sqr ? x : y);
                const std::string where = std::string(op_names[int(op)]) + " special: " + text(x, 4) + " ; " +
                                          text(y, 4) + " -> " + text(z.limb, 4);
                ++n;
                if (!canonical(z)) {
                    fail("not canonical: " + where);
                    continue;
                }
                if (finite) {
                    Stats st;
                    judge(op, x, op == Op::sqr ? x : y, z, st, "special");
                    continue;
                }
                const T t = lead(op, x, op == Op::sqr ? x : y);
                const bool same = std::isnan(t) ? std::isnan(z.limb[0]) : z.limb[0] == t;
                if (!same) fail("not T's operation on the leading limbs: " + where);
            }
        }
    std::printf("  special values: %ld results checked (each limb type)\n", n);
}

// --- Comparisons ---------------------------------------------------------------------------------

template <class T>
bool same_limbs(const T* a, const T* b, int n) {
    for (int i = 0; i < n; ++i)
        if (!(a[i] == b[i] || (std::isnan(a[i]) && std::isnan(b[i])))) return false;
    return true;
}
// The comparisons, and with them <=>, min and max (section 5): the order the exact sign s gives,
// <=> agreeing with <, > and ==, and min and max the operand the order selects (x when equal).
template <class T>
bool compare_all(const T* x, const T* y, int s, const char* what) {
    const E4<T> a = four(x), b = four(y);
    const bool ok = (a < b) == (s < 0) && (a <= b) == (s <= 0) && (a > b) == (s > 0) && (a >= b) == (s >= 0) &&
                    (a == b) == (s == 0) && (a != b) == (s != 0);
    if (!ok) fail(std::string("comparison (") + what + ") wrong, sign " + std::to_string(s) + ": " + text(x, 4) + " ; " + text(y, 4));
    const std::partial_ordering o = a <=> b;
    const std::partial_ordering want = s < 0 ? std::partial_ordering::less
                                       : s > 0 ? std::partial_ordering::greater
                                               : std::partial_ordering::equivalent;
    const bool agree = (o == std::partial_ordering::less) == (a < b) && (o == std::partial_ordering::greater) == (a > b) &&
                       (o == std::partial_ordering::equivalent) == (a == b);
    if (o != want || !agree)
        fail(std::string("<=> (") + what + ") wrong, sign " + std::to_string(s) + ": " + text(x, 4) + " ; " + text(y, 4));
    const E4<T> lo = kairn::min(a, b), hi = kairn::max(a, b);
    if (!same_limbs(lo.limb, s > 0 ? y : x, 4) || !same_limbs(hi.limb, s < 0 ? y : x, 4))
        fail(std::string("min or max (") + what + ") not the operand the order selects, sign " + std::to_string(s) + ": " +
             text(x, 4) + " ; " + text(y, 4) + " -> " + text(lo.limb, 4) + " ; " + text(hi.limb, 4));
    return ok;
}
template <class T>
void comparisons(long cases, std::uint64_t seed) {
    long n = 0, equal_forms = 0;
    for (int c = 0; c < n_classes; ++c) {
        Rng r(seed * 7919u + std::uint64_t(c) + 31 * sizeof(T));
        for (long i = 0; i < cases; ++i) {
            T x[4], y[4];
            make_case(r, Op::sub, Class(c), x, y);
            if (!normalized(x) || !normalized(y)) continue;
            if (r.coin(1, 8)) std::copy(x, x + 4, y);
            const Big d = exact(Op::sub, x, y);
            compare_all(x, y, d.sign(), class_names[c]);
            ++n;
        }
    }
    // Equal values in two forms: x = (a, h, h 2^-p, 0) and y = (succ(a), -pred(h), 0, 0), a of even
    // significand, h half an ulp of a; then y moved by the smallest subnormal either way (through
    // its last nonzero limb where that keeps it normalized).
    Rng r(seed + 99 + sizeof(T));
    for (long i = 0; i < cases; ++i) {
        T a = number<T>(r, r.below(2 * EMAX<T> - 4 * P<T>) - EMAX<T> + 3 * P<T>);
        if (std::fabs(a) == std::numeric_limits<T>::max()) continue;
        const int e = std::ilogb(a);
        const T ulp = std::ldexp(T(1), e - P<T> + 1);
        if (std::fmod(std::ldexp(std::fabs(a), P<T> - 1 - e), T(2)) != 0) a = std::nextafter(a, T(0));  // even
        if (std::ilogb(a) != e) continue;
        const T s = a > 0 ? T(1) : T(-1);
        const T h = s * ulp / 2;
        const T x[4] = {a, h, std::ldexp(h, -P<T>), 0};
        const T y[4] = {std::nextafter(a, s * std::numeric_limits<T>::infinity()), -std::nextafter(h, T(0)), 0, 0};
        if (!normalized(x) || !normalized(y)) {
            fail("two forms of one value: not normalized: " + text(x, 4) + " ; " + text(y, 4));
            continue;
        }
        if (exact(Op::sub, x, y).sign() != 0) {
            fail("two forms of one value: not equal: " + text(x, 4) + " ; " + text(y, 4));
            continue;
        }
        ++equal_forms;
        compare_all(x, y, 0, "two forms of one value");
        compare_all(y, x, 0, "two forms of one value");
        // y moved: its last limb (zero) becomes +-eta where that stays normalized.
        for (const T m : {std::numeric_limits<T>::denorm_min(), -std::numeric_limits<T>::denorm_min()}) {
            T z[4] = {y[0], y[1], m, 0};
            if (!normalized(z)) continue;
            compare_all(x, z, m > 0 ? -1 : 1, "two forms, moved by eta");
            compare_all(z, x, m > 0 ? 1 : -1, "two forms, moved by eta");
        }
    }
    // Special values: infinities equal themselves and are ordered; a NaN is unordered.
    const T inf = std::numeric_limits<T>::infinity(), nan = std::numeric_limits<T>::quiet_NaN();
    const T pinf[4] = {inf, 0, 0, 0}, minf[4] = {-inf, 0, 0, 0}, one[4] = {1, 0, 0, 0}, mx[4] = {std::numeric_limits<T>::max(), 0, 0, 0};
    compare_all(pinf, pinf, 0, "inf, inf");
    compare_all(minf, minf, 0, "-inf, -inf");
    compare_all(minf, pinf, -1, "-inf, inf");
    compare_all(one, pinf, -1, "1, inf");
    compare_all(mx, pinf, -1, "max, inf");
    compare_all(minf, one, -1, "-inf, 1");
    const T nn[4] = {nan, nan, nan, nan};
    for (const T* o : {nn, pinf, minf, one}) {
        const E4<T> a = four(nn), b = four(o);
        if (a < b || a <= b || a > b || a >= b || a == b || !(a != b) || b < a || b == a || !(b != a))
            fail("a NaN compares as ordered");
        if ((a <=> b) != std::partial_ordering::unordered || (b <=> a) != std::partial_ordering::unordered)
            fail("<=> with a NaN is not unordered");
        for (const E4<T>& m : {kairn::min(a, b), kairn::min(b, a), kairn::max(a, b), kairn::max(b, a)})
            if (!(std::isnan(m.limb[0]) && std::isnan(m.limb[1]) && std::isnan(m.limb[2]) && std::isnan(m.limb[3])))
                fail("min or max with a NaN is not four NaN");
    }
    // The difference of two finite numbers overflows: still ordered.
    const T nmx[4] = {-std::numeric_limits<T>::max(), 0, 0, 0};
    compare_all(nmx, mx, -1, "-max, max");
    compare_all(mx, nmx, 1, "max, -max");
    std::printf("  comparisons: %ld pairs of the classes, %ld pairs of equal values in two forms\n", n, equal_forms);
}

// --- Conversions ---------------------------------------------------------------------------------

template <class T>
void conversions(long cases, std::uint64_t seed) {
    long n = 0, not_nearest = 0;
    const T inf = std::numeric_limits<T>::infinity(), nan = std::numeric_limits<T>::quiet_NaN();
    for (const T a : {T(0), T(1), T(-0.75), std::numeric_limits<T>::max(), std::numeric_limits<T>::denorm_min(), inf, -inf, nan}) {
        const E4<T> x = a;
        const T back = E1<T>(x).limb[0];
        if (!(back == a || (std::isnan(a) && std::isnan(back))) || !canonical(x)) fail("T to four limbs and back");
        const E4<T> y = E1<T>(a);
        if (!same_limbs(x.limb, y.limb, 4)) fail("Expansion<T, 1> to four limbs");
        const E2<T> two = E2<T>(a);
        const E2<T> two_back = E2<T>(E4<T>(two));
        if (!same_limbs(two.limb, two_back.limb, 2)) fail("Expansion<T, 2> to four limbs and back, special");
    }
    for (int c = 0; c < n_classes; ++c) {
        Rng r(seed * 31337u + std::uint64_t(c) + sizeof(T));
        for (long i = 0; i < cases; ++i) {
            T x[4], y[4];
            make_case(r, Op::add, Class(c), x, y);
            if (!normalized(x)) continue;
            ++n;
            const E4<T> X = four(x);
            if (!same_limbs(X.limb, x, 4)) fail("from_limbs: " + text(x, 4));
            // Two limbs and back.
            const T p[2] = {x[0], x[1]};
            const E2<T> x2 = E2<T>::from_limbs(p);
            const E4<T> x24 = x2;
            const T want[4] = {x[0], x[1], 0, 0};
            if (!same_limbs(x24.limb, want, 4)) fail("Expansion<T, 2> to four limbs: " + text(p, 2));
            if (!same_limbs(E2<T>(x24).limb, p, 2)) fail("Expansion<T, 2> to four limbs and back: " + text(p, 2));
            // Four limbs to two: normalized, within 3u^2/(1 - 4u) |x| (checked as |e| (1 - 4u) <= 3u^2 |x|,
            // that is |e| 2^(2p) <= 3 |x| + 4 |e| 2^(p)... written exactly with integers).
            const E2<T> z = static_cast<E2<T>>(X);
            if (!(z.limb[0] + z.limb[1] == z.limb[0])) fail("four limbs to two: not normalized: " + text(x, 4));
            Big v, e;
            for (int k = 0; k < 4; ++k) v.add(x[k]);
            e = v;
            e.add(z.limb[0], true);
            e.add(z.limb[1], true);
            // |e| <= 3u^2 |v| / (1 - 4u) <=> |e| (2^p - 4) 2^p <= 3 |v| 2^p... in units: compare
            // |e| (1 - 4u) with 3u^2 |v|, both scaled by 2^(2p): |e| 2^(2p) - 4 |e| 2^p <= 3 |v|.
            const Big ae = e.abs(), av = v.abs();
            Big lhs, rhs;
            lhs.add(ae);
            lhs.add(ae.shr_up(P<T>), true);  // (|e| - 4u|e|) 2^(2p) / 2^(2p): |e| - 4|e|u, with 4u = 2^(2 - p)
            lhs.add(ae.shr_up(P<T>), true);
            lhs.add(ae.shr_up(P<T>), true);
            lhs.add(ae.shr_up(P<T>), true);
            rhs.add(av.shr_up(2 * P<T>));
            rhs.add(av.shr_up(2 * P<T>));
            rhs.add(av.shr_up(2 * P<T>));
            if (!le(lhs, rhs)) fail("four limbs to two: above 3u^2/(1 - 4u) |x|: " + text(x, 4));
            // Four limbs to one: x rounded to nearest but where the header says.
            const T one = E1<T>(X).limb[0];
            if (one != x[0]) fail("four limbs to one: not the leading limb: " + text(x, 4));
            if (x[0] != 0 && std::isfinite(x[0])) {
                // The neighbors of x0 and the midpoints between, exactly; x is at most half an ulp
                // of x0 (plus x2's share) away, so only the two neighbors can be nearer.
                const T up = std::nextafter(x[0], inf), down = std::nextafter(x[0], -inf);
                Big hi, lo, d;
                hi.add(x[0]);
                hi.add(up);  // 2 m+ = x0 + up
                lo.add(x[0]);
                lo.add(down);
                d.add(v);
                d.add(v);  // 2 x
                Big a1 = d, a2 = d;
                a1.add(hi, true);  // 2x - (x0 + up)
                a2.add(lo, true);
                const int above = std::isfinite(up) ? a1.sign() : -1, below = std::isfinite(down) ? a2.sign() : 1;
                const bool tie_case = (x[0] + 2 * x[1] != x[0] && x[1] != 0 &&
                                       std::fabs(x[1]) == std::fabs((x[1] > 0 ? up : down) - x[0]) / 2) &&
                                      x[2] != 0 && (x[2] > 0) == (x[1] > 0);
                const bool nearest_is_x0 = (above < 0 || (above == 0 && std::fmod(std::ldexp(std::fabs(x[0]), P<T> - 1 - std::ilogb(x[0])), T(2)) == 0)) &&
                                           (below > 0 || (below == 0 && std::fmod(std::ldexp(std::fabs(x[0]), P<T> - 1 - std::ilogb(x[0])), T(2)) == 0));
                if (!nearest_is_x0) {
                    ++not_nearest;
                    if (!tie_case) fail("four limbs to one: not the nearest, outside the stated case: " + text(x, 4));
                } else if (tie_case) {
                    fail("four limbs to one: the stated case, but x0 is the nearest: " + text(x, 4));
                }
            }
        }
    }
    std::printf("  conversions: %ld numbers (%ld in the stated case where the leading limb is not the nearest)\n", n,
                not_nearest);
}

// --- The exact operations ------------------------------------------------------------------------

// Exact helpers on Big (units of 2^-OFF, OFF a multiple of 32).
static_assert(Big::OFF % 32 == 0);
Big floor_big(const Big& v) {  // two's complement: clearing the bits below 1 rounds toward -inf
    Big z = v;
    for (int i = 0; i < Big::OFF / 32; ++i) z.w[i] = 0;
    return z;
}
Big unit(int pos) {  // 2^(pos - OFF)
    Big z;
    z.addbits(1, pos, false);
    return z;
}
bool equal(const Big& a, const Big& b) { return std::memcmp(a.w, b.w, sizeof a.w) == 0; }
template <class T>
Big value(const T* x) {
    Big v;
    for (int i = 0; i < 4; ++i) v.add(x[i]);
    return v;
}
// sum x_k 2^n exactly; ok becomes false if a term is outside the range of Big.
template <class T>
Big scaled(const T* x, int n, bool& ok) {
    Big v;
    for (int i = 0; i < 4; ++i)
        if (x[i] != 0 && std::isfinite(x[i])) {
            std::uint64_t m = 0;
            int e = 0;
            Big::decompose(x[i], m, e);
            const int pos = e + n + Big::OFF;
            if (pos < 0 || pos + 64 > 32 * Big::W - 8) {
                ok = false;
                continue;
            }
            v.addbits(m, pos, x[i] < 0);
        }
    return v;
}

enum class Kind { floor, ceil, trunc, away, even };
const char* const kind_names[] = {"floor", "ceil", "trunc", "round", "roundeven"};

// The integer the rounding makes of v, exactly.
Big rounded(Kind k, const Big& v) {
    const Big f = floor_big(v);
    Big frac = v;
    frac.add(f, true);  // in [0, 1)
    Big up = f;
    up.add(unit(Big::OFF));
    const bool exact = frac.zero();
    switch (k) {
        case Kind::floor: return f;
        case Kind::ceil: return exact ? f : up;
        case Kind::trunc: return exact || !v.negative() ? f : up;
        default: break;
    }
    const Big half = unit(Big::OFF - 1);
    if (!le(frac, half)) return up;
    if (!le(half, frac)) return f;
    if (k == Kind::away) return v.negative() ? f : up;
    return (f.w[Big::OFF / 32] & 1) ? up : f;  // the parity of an integer is its bit of weight 1
}
template <class T>
E4<T> apply(Kind k, const E4<T>& x) {
    switch (k) {
        case Kind::floor: return kairn::floor(x);
        case Kind::ceil: return kairn::ceil(x);
        case Kind::trunc: return kairn::trunc(x);
        case Kind::away: return kairn::round(x);
        case Kind::even: return kairn::roundeven(x);
    }
    return x;
}

// Numbers for the exact operations: the classes of make_case for x, then six more.
enum class XClass { spread, near, sparse, tie, small, special };
const char* const xclass_names[] = {"spread", "near", "sparse", "tie", "small", "special"};
constexpr int n_xclasses = 6;

template <class T>
bool is_integer(T a) {
    return std::floor(a) == a;
}
// A half-integer at the first limb of x that is not an integer, with a zero, positive or negative
// tail; x as it was when that is not normalized (or every limb is an integer).
template <class T>
void force_tie(Rng& r, T* x) {
    int i = 0;
    while (i < 4 && is_integer(x[i])) ++i;
    if (i == 4) return;
    const T keep[4] = {x[0], x[1], x[2], x[3]};
    x[i] = std::floor(x[i]) + T(0.5);  // exact: |x_i| < 2^(p-1)
    for (int j = i + 1; j < 4; ++j) x[j] = 0;
    if (i < 3 && r.coin(2, 3)) {
        x[i + 1] = tail(r, x[i]);
        for (int j = i + 2; j < 4; ++j) x[j] = x[j - 1] == 0 ? T(0) : tail(r, x[j - 1]);
    }
    if (!normalized(x)) std::copy(keep, keep + 4, x);
}
template <class T>
void exact_case(Rng& r, XClass c, T* x) {
    const int p = P<T>;
    switch (c) {
        case XClass::spread: expansion(r, number<T>(r, r.below(4 * p + 9) - 4), x); break;
        case XClass::near: {
            const int at[] = {p - 2, p - 1, p, 2 * p - 1, 2 * p, 2 * p + 1, 4 * p - 1, 4 * p, 4 * p + 1};
            const int e = at[r.below(9)];
            T h = r.coin(1, 2) ? std::ldexp(T(r.coin(1, 2) ? 1 : -1), e) : number<T>(r, e);
            for (int k = r.below(3); k > 0; --k) h = std::nextafter(h, r.coin(1, 2) ? T(0) : h * 2);
            expansion(r, h, x);
            break;
        }
        case XClass::sparse: {
            // e0 > e1 > e2 > e3, each at least p + 2 below the one before (so normalized, also under
            // a power of two), e3 near 0, e0 up to e_max.
            int e[4];
            e[3] = r.below(p + 5) - 4;
            for (int i = 2; i >= 1; --i) e[i] = e[i + 1] + p + 2 + r.below(p / 2);
            e[0] = e[1] + p + 2 + r.below(std::max(1, EMAX<T> - e[1] - p - 2));
            for (int i = 0; i < 4; ++i) x[i] = r.coin(1, 6) ? std::ldexp(T(r.coin(1, 2) ? 1 : -1), e[i]) : number<T>(r, e[i]);
            break;
        }
        case XClass::tie:
            exact_case(r, r.coin(1, 2) ? XClass::spread : XClass::near, x);
            force_tie(r, x);
            break;
        case XClass::small:
            expansion(r, number<T>(r, r.coin(1, 3) ? QMIN<T> + r.below(2 * p) : r.below(40) - 39), x);
            break;
        case XClass::special: break;
    }
}
template <class T>
std::vector<std::array<T, 4>> special_numbers() {
    using L = std::numeric_limits<E4<T>>;
    const T inf = std::numeric_limits<T>::infinity(), nan = std::numeric_limits<T>::quiet_NaN();
    const T mx = std::numeric_limits<T>::max(), eta = std::numeric_limits<T>::denorm_min();
    std::vector<std::array<T, 4>> list = {{0, 0, 0, 0},   {-T(0), 0, 0, 0}, {eta, 0, 0, 0},   {-eta, 0, 0, 0},
                                          {T(0.5), 0, 0, 0}, {-T(0.5), 0, 0, 0}, {1, 0, 0, 0}, {-1, 0, 0, 0},
                                          {T(1.5), 0, 0, 0}, {-T(2.5), 0, 0, 0}, {mx, 0, 0, 0},  {-mx, 0, 0, 0},
                                          {inf, 0, 0, 0},  {-inf, 0, 0, 0},  {nan, nan, nan, nan}};
    for (const E4<T>& c : {L::max(), L::lowest(), L::min(), L::epsilon(), L::denorm_min()})
        list.push_back({c.limb[0], c.limb[1], c.limb[2], c.limb[3]});
    // Half-integers at 2^(p-1): the largest, 2^(p-1) - 1/2, and 2^(p-1) + 2 +- 1/2 in two limbs (a tie
    // of the value with a zero tail); a tie in the last of four sparse limbs; 2^(2p) + 3 + 2^(1-p).
    const int p = P<T>;
    const T a = std::ldexp(T(1), p - 1), b = std::ldexp(T(1), p + 2) + 8;
    const T s0 = std::ldexp(T(1), 3 * p + 6), s1 = std::ldexp(T(1), 2 * p + 4);
    list.push_back({a - T(0.5), 0, 0, 0});
    list.push_back({-(a - T(0.5)), 0, 0, 0});
    list.push_back({a + 2, T(0.5), 0, 0});
    list.push_back({a + 2, -T(0.5), 0, 0});
    list.push_back({-(a + 2), T(0.5), 0, 0});
    list.push_back({s0, s1, b, T(0.5)});
    list.push_back({s0, s1, b, -T(0.5)});
    list.push_back({-s0, s1, -b, T(0.5)});
    list.push_back({std::ldexp(T(1), 2 * p), T(3), std::ldexp(T(1), 1 - p), 0});
    return list;
}

struct ExactStats {
    long numbers = 0, roundings = 0, ldexps = 0, carries = 0, overflows_beyond_omega = 0;
    long double worst_ldexp = 0;  // the largest |z - 2^n x| / eta
};

// One number through every exact operation.
template <class T>
void exact_ops(const T* x, Rng& r, ExactStats& st, const char* cls) {
    const T inf = std::numeric_limits<T>::infinity();
    const E4<T> X = four(x);
    const std::string where = std::string(sizeof(T) == 8 ? "double " : "float ") + cls + ": " + text(x, 4);
    const bool finite = std::isfinite(x[0]);
    ++st.numbers;
    // The classification functions.
    if (kairn::isfinite(X) != finite || kairn::isnan(X) != std::isnan(x[0]) ||
        kairn::isinf(X) != std::isinf(x[0]) || kairn::signbit(X) != std::signbit(X.limb[0]))
        fail("isfinite, isnan, isinf or signbit: " + where);
    if (!finite) {
        const int s = std::isnan(x[0]) ? 0 : x[0] > 0 ? 1 : -1;
        if (kairn::sign(X) != s) fail("sign of a special value: " + where);
        for (int k = 0; k < 5; ++k) {
            const E4<T> z = apply(Kind(k), X);
            if (!same_limbs(z.limb, X.limb, 4)) fail(std::string(kind_names[k]) + " of a special value: " + where);
        }
        for (const int n : {-3000, -1, 0, 7, 3000})
            if (!same_limbs(kairn::ldexp(X, n).limb, X.limb, 4)) fail("ldexp of a special value: " + where);
        if (!same_limbs(kairn::half(X).limb, X.limb, 4)) fail("half of a special value: " + where);
        const T d = kairn::to_down(X), u = kairn::to_up(X);
        if (!((std::isnan(x[0]) && std::isnan(d) && std::isnan(u)) || (d == x[0] && u == x[0])))
            fail("to_down or to_up of a special value: " + where);
        return;
    }
    const Big v = value(x);
    if (kairn::sign(X) != v.sign()) fail("sign: " + where);
    // The integer roundings.
    int first = 0;  // the first limb that is not an integer
    while (first < 4 && is_integer(x[first])) ++first;
    for (int k = 0; k < 5; ++k) {
        ++st.roundings;
        const E4<T> z = apply(Kind(k), X);
        const Big want = rounded(Kind(k), v);
        if (!normalized(z.limb) || !equal(value(z.limb), want)) {
            fail(std::string(kind_names[k]) + ": " + where + " -> " + text(z.limb, 4));
            continue;
        }
        // A carry into the leading limb from a later one.
        if (first >= 1 && first < 4 && z.limb[0] != x[0]) ++st.carries;
    }
    // to_down and to_up: the neighbours of v in T.
    {
        const T d = kairn::to_down(X), u = kairn::to_up(X);
        Big bd, bu, bdn, bun;
        const T dn = std::nextafter(d, inf), un = std::nextafter(u, -inf);
        bool ok = !std::isnan(d) && !std::isnan(u) && d != inf && u != -inf;
        if (ok && std::isfinite(d)) {
            bd.add(d);
            ok = le(bd, v) && (!std::isfinite(dn) || (bdn.add(dn), !le(bdn, v)));
        } else if (ok) {  // -inf: v below -Omega
            Big m;
            m.add(-std::numeric_limits<T>::max());
            ok = !le(m, v);
        }
        if (ok && std::isfinite(u)) {
            bu.add(u);
            ok = le(v, bu) && (!std::isfinite(un) || (bun.add(un), !le(v, bun)));
        } else if (ok) {
            Big m;
            m.add(std::numeric_limits<T>::max());
            ok = !le(v, m);
        }
        if (!ok) fail("to_down or to_up: " + where + " -> " + text(&d, 1) + " , " + text(&u, 1));
    }
    // ldexp and half: a few n, near the scalings that bring a limb to the bottom of the normal range.
    const int emin = std::numeric_limits<T>::min_exponent - 1;
    const int lead = x[0] != 0 ? std::ilogb(x[0]) : 0;
    const int span = EMAX<T> - QMIN<T> + P<T> + 2;  // beyond it every nonzero number overflows or vanishes
    int ns[6] = {-1, r.below(2 * span + 1) - span, emin - lead - r.below(4 * P<T> + 4), emin - lead + r.below(3),
                 EMAX<T> - lead + r.below(3) - 1, r.coin(1, 2) ? 3 * span : -3 * span};
    for (int t = 0; t < 6; ++t) {
        const int n = ns[t];
        const E4<T> z = t == 0 ? kairn::half(X) : kairn::ldexp(X, n);
        ++st.ldexps;
        const std::string w = "ldexp(x, " + std::to_string(n) + "): " + where + " -> " + text(z.limb, 4);
        if (!canonical(z)) {
            fail("not canonical: " + w);
            continue;
        }
        if (n < -span || n > span) {  // beyond the range: zero, or an infinity of x's sign
            const bool zero = x[0] == 0 || n < 0;
            const bool ok = zero ? (z.limb[0] == 0 && z.limb[1] == 0 && z.limb[2] == 0 && z.limb[3] == 0)
                                 : (z.limb[0] == (x[0] > 0 ? inf : -inf));
            if (!ok) fail(w);
            continue;
        }
        // Whether |2^n x| <= Omega: decided by the leading limb's exponent away from the top, exactly
        // (x 2^n in Big) next to it.
        bool within = true, ok = true;
        if (x[0] != 0 && lead + n >= EMAX<T> - 1) {
            within = false;
            if (lead + n <= EMAX<T>) {
                Big omega;
                omega.add(std::numeric_limits<T>::max());
                within = le(scaled(x, n, ok).abs(), omega);
            }
        }
        if (!std::isfinite(z.limb[0])) {
            if (within || std::isnan(z.limb[0]) || (z.limb[0] > 0) != (x[0] > 0)) fail("ldexp overflow: " + w);
            ++st.overflows_beyond_omega;
            continue;
        }
        // The error, judged at the scale of x: e = x - 2^-n z, against eta 2^-n.
        Big e = v;
        e.add(scaled(z.limb, -n, ok), true);
        if (!ok) {
            fail("ldexp: a limb outside the range of the exact check: " + w);
            continue;
        }
        const bool exact = e.zero();
        bool exact_claimed = n >= 0;
        if (!exact_claimed) {
            exact_claimed = true;
            for (int i = 0; i < 4; ++i)
                if (x[i] != 0 && std::ilogb(x[i]) + n < emin) exact_claimed = false;
        }
        if (!normalized(z.limb) || (n < 0 && le(unit(QMIN<T> - n + Big::OFF), e.abs())) || (n >= 0 && !exact)) {
            fail("ldexp not normalized or not within eta: " + w);
            continue;
        }
        if (exact_claimed && !exact) fail("ldexp not exact where the header says it is: " + w);
        if (!exact) st.worst_ldexp = std::max(st.worst_ldexp, e.mag(n - QMIN<T>));
    }
}

template <class T>
void exact_operations(long cases, std::uint64_t seed) {
    ExactStats st;
    Rng r(seed * 4099u + 5 + sizeof(T));
    // The classes of the arithmetic.
    for (int c = 0; c < n_classes; ++c)
        for (long i = 0; i < cases; ++i) {
            T x[4], y[4];
            make_case(r, Op::add, Class(c), x, y);
            if (normalized(x)) exact_ops(x, r, st, class_names[c]);
        }
    for (int c = 0; c < n_xclasses; ++c) {
        if (XClass(c) == XClass::special) {
            for (const auto& a : special_numbers<T>()) {
                if (std::isfinite(a[0]) && !normalized(a.data())) {
                    fail("a special number of the exact checks is not normalized: " + text(a.data(), 4));
                    continue;
                }
                exact_ops(a.data(), r, st, "special");
            }
            continue;
        }
        for (long i = 0; i < cases; ++i) {
            T x[4];
            exact_case(r, XClass(c), x);
            if (normalized(x)) {
                exact_ops(x, r, st, xclass_names[c]);
            } else {
                fail(std::string("a number of class ") + xclass_names[c] + " is not normalized: " + text(x, 4));
            }
        }
    }
    std::printf("  exact operations: %ld numbers, %ld integer roundings (%ld with a carry into the leading limb), "
                "%ld scalings (%ld overflows above Omega, largest error %.4Lg eta)\n",
                st.numbers, st.roundings, st.carries, st.ldexps, st.overflows_beyond_omega, st.worst_ldexp);
}

// std::numeric_limits<Expansion<T, 4>> against the derivations of the header.
template <class T>
void limits() {
    using L = std::numeric_limits<E4<T>>;
    using LT = std::numeric_limits<T>;
    const int p = P<T>, e_max = LT::max_exponent;
    const bool dbl = sizeof(T) == 8;
    if (L::digits != 4 * p || L::digits10 != (dbl ? 63 : 28) || L::max_digits10 != (dbl ? 65 : 30) ||
        L::min_exponent != LT::min_exponent + 3 * p || L::min_exponent != (dbl ? -862 : -53) ||
        L::max_exponent != e_max || L::max_exponent10 != LT::max_exponent10 || L::radix != 2 || !L::is_specialized ||
        L::is_iec559 || L::round_style != std::round_indeterminate || L::has_signaling_NaN)
        fail("numeric_limits: an integer constant");
    // min_exponent10: the least n with 10^n >= min().
    const double mn = std::ldexp(1.0, L::min_exponent - 1);
    if (!(std::pow(10.0, L::min_exponent10) >= mn && std::pow(10.0, L::min_exponent10 - 1) < mn))
        fail("numeric_limits: min_exponent10");
    const E4<T> mx = L::max(), lo = L::lowest();
    if (!normalized(mx.limb) || !kairn::is_normalized(mx) || mx.limb[0] != LT::max()) fail("numeric_limits: max() not normalized");
    for (int i = 1; i < 4; ++i) {
        // Each limb the largest tail of the one before.
        const T h = mx.limb[i], prev = mx.limb[i - 1];
        if (!(prev + h == prev) || prev + std::nextafter(h, LT::infinity()) == prev) fail("numeric_limits: max() limb not the largest");
    }
    const T want[4] = {LT::max(), T(std::ldexp(T(1), e_max - p - 1) - std::ldexp(T(1), e_max - 2 * p - 1)),
                       T(std::ldexp(T(1), e_max - 2 * p - 2) - std::ldexp(T(1), e_max - 3 * p - 2)),
                       T(std::ldexp(T(1), e_max - 3 * p - 3) - std::ldexp(T(1), e_max - 4 * p - 3))};
    if (!same_limbs(mx.limb, want, 4)) fail("numeric_limits: max() not (Omega, h1, h2, h3)");
    for (int i = 0; i < 4; ++i)
        if (lo.limb[i] != -mx.limb[i]) fail("numeric_limits: lowest() is not -max()");
    // max() exceeds Omega: compared with Omega exactly.
    Big om;
    om.add(LT::max());
    if (le(value(mx.limb), om)) fail("numeric_limits: max() not above Omega");
    const T one[4] = {std::ldexp(T(1), L::min_exponent - 1), 0, 0, 0};
    const T eps[4] = {std::ldexp(T(1), 1 - 4 * p), 0, 0, 0};
    const T re[4] = {T(128), 0, 0, 0};
    const T dm[4] = {LT::denorm_min(), 0, 0, 0};
    if (!same_limbs(L::min().limb, one, 4) || !same_limbs(L::epsilon().limb, eps, 4) ||
        !same_limbs(L::round_error().limb, re, 4) || !same_limbs(L::denorm_min().limb, dm, 4))
        fail("numeric_limits: min, epsilon, round_error or denorm_min");
    if (!kairn::isinf(L::infinity()) || !canonical(L::infinity()) || !(L::infinity().limb[0] > 0) ||
        !kairn::isnan(L::quiet_NaN()) || !canonical(L::quiet_NaN()) || !canonical(L::signaling_NaN()))
        fail("numeric_limits: infinity or NaN");
    std::printf("  numeric_limits: checked\n");
}

// Constant expressions: the exact operations are constexpr where the header says.
template <class T>
constexpr bool constant_checks() {
    using X = E4<T>;
    const X a = X(T(2.5));
    const X b = X(T(-2.5));
    return kairn::floor(a).limb[0] == 2 && kairn::ceil(a).limb[0] == 3 && kairn::trunc(b).limb[0] == -2 &&
           kairn::round(a).limb[0] == 3 && kairn::round(b).limb[0] == -3 && kairn::roundeven(a).limb[0] == 2 &&
           kairn::sign(b) == -1 && kairn::sign(X()) == 0 && kairn::min(a, b).limb[0] == -2.5 &&
           kairn::max(a, b).limb[0] == 2.5 && (a <=> b) == std::partial_ordering::greater &&
           kairn::ldexp(a, 3).limb[0] == 20 && kairn::half(a).limb[0] == 1.25 && kairn::to_down(a) == 2.5 &&
           kairn::to_up(b) == -2.5 && kairn::isfinite(a) && !kairn::isnan(a) && !kairn::isinf(a) && kairn::signbit(b) &&
           std::numeric_limits<X>::max().limb[0] == std::numeric_limits<T>::max();
}
static_assert(constant_checks<double>());
static_assert(constant_checks<float>());

template <class T>
void run(long cases, std::uint64_t seed) {
    std::printf("%s limbs:\n", sizeof(T) == 8 ? "double" : "float");
    arithmetic<T>(cases, seed);
    special<T>(seed);
    comparisons<T>(cases, seed);
    conversions<T>(cases, seed);
    // A quarter of CASES per class: each number goes through some twenty exact judgments. With CASES
    // of each class the quick tier's run took about 6 seconds more on the Linux machine (GCC 13,
    // 17.7 against 11.4); with a quarter, about 1.8 more.
    exact_operations<T>(std::max(1L, cases / 4), seed);
    limits<T>();
}

}  // namespace

int main(int argc, char** argv) {
    if (argc != 3) {
        std::fprintf(stderr, "usage: check CASES SEED\n");
        return 2;
    }
    // Line by line when the output is redirected, so that a run that stops shows how far it went.
    // A size of 0 is refused by MSVC's run-time library (its invalid-parameter handler ends the
    // program), which also buffers _IOLBF as _IOFBF.
    std::setvbuf(stdout, nullptr, _IOLBF, BUFSIZ);
    const long cases = std::atol(argv[1]);
    const std::uint64_t seed = std::strtoull(argv[2], nullptr, 10);
    std::printf("experimental Expansion<T, 4> (PARTLY VERIFIED): exact checks, %ld cases per class, seed %llu\n", cases,
                static_cast<unsigned long long>(seed));
    run<double>(cases, seed);
    run<float>(cases, seed);
    if (failures) {
        std::printf("%ld failures\n", failures);
        return 1;
    }
    std::printf("every check passed\n");
    return 0;
}
