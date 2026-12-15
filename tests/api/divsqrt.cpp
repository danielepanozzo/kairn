// The quotients, the reciprocal and the square root of Expansion<T, 2> and Packed<T, 2>
// (include/kairn/expansion.hpp, packed.hpp), for T = double and float, on what the oracle's random
// cases reach only by chance or not at all:
//
// - every row of the table of IEEE-like results (docs/developer/design/divsqrt.md, "IEEE-like
//   results"), each written out here with the result it must give, the sign of every zero and the
//   second limb +0 included: through every scalar form (x / y, x / a, a / y, the forms of
//   Expansion<T, 1>, /=, recip, sqrt, the marked forms) and every form of Packed, in each lane;
//   on the ordinary rows (finite operands, a nonzero divisor or a positive radicand, the result
//   finite) the core's result, finite::div, finite::recip or finite::sqrt, bit for bit;
// - kairn::recip(y) against 1 / y, bit for bit, on every divisor of the table;
// - the condition under which a quotient does not overflow spuriously (the finite_when of the
//   full kernels): |x| <= 2^(e_max - 1) and |x / y| <= 2^(e_max - 1) give a finite result, on
//   numerators at that limit over divisors near one;
// - the square root of a T, which stays std::sqrt with `using namespace kairn`, and Kairn's, found
//   by argument-dependent lookup beside `using std::sqrt`.
//
// The bounds themselves are judged by the oracle on random cases (api.oracle.div_*, sqrt_*). Built in
// every form of Packed, as packed.cpp (tests/api/CMakeLists.txt, api.divsqrt.FORM).
#include <kairn/kairn.hpp>
#include <kairn/packed.hpp>

#include <bit>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <limits>
#include <type_traits>

namespace {

template <class T>
using E1 = kairn::Expansion<T, 1>;
template <class T>
using E2 = kairn::Expansion<T, 2>;
template <class T>
using P1 = kairn::Packed<T, 1>;
template <class T>
using P2 = kairn::Packed<T, 2>;

long failures = 0, checked = 0;

template <class T>
using Bits = std::conditional_t<sizeof(T) == 8, std::uint64_t, std::uint32_t>;
// Under MSVC a packed kernel may keep the sign of a zero that it guards (packed.cpp says why): a
// zero result computed by the core from a -0 operand is then compared as a zero. The rows whose
// result is not the core's are selected from the IEEE operation on the leading limbs, which nothing
// guards, and compared with their sign everywhere.
#if defined(_MSC_VER) && !defined(__clang__)
constexpr bool zero_sign_free_core = true;
#else
constexpr bool zero_sign_free_core = false;
#endif
template <class T>
bool same_limb(T a, T b, bool zero_free) {
    if (a != a) return b != b;
    if (zero_free && a == T(0) && b == T(0)) return true;
    return std::bit_cast<Bits<T>>(a) == std::bit_cast<Bits<T>>(b);
}
template <class T>
bool same(const E2<T>& a, const E2<T>& b, bool zero_free = false) {
    return same_limb(a.limb[0], b.limb[0], zero_free) && same_limb(a.limb[1], b.limb[1], zero_free);
}
template <class T>
const char* type_name() {
    return sizeof(T) == 8 ? "double" : "float";
}
template <class T>
void expect(const char* form, const char* row, const E2<T>& got, const E2<T>& want, bool zero_free = false) {
    ++checked;
    if (same(got, want, zero_free)) return;
    if (++failures <= 20)
        std::printf("FAILED %s, %s (%s): got (%a, %a), want (%a, %a)\n", form, row, type_name<T>(), double(got.limb[0]),
                    double(got.limb[1]), double(want.limb[0]), double(want.limb[1]));
}
// A pair as given, without the constructors' checks (the table's operands are canonical).
template <class T>
E2<T> pair(T h, T l = T(0)) {
    E2<T> x;
    x.limb[0] = h;
    x.limb[1] = l;
    return x;
}
// Every lane of a Packed against one expected pair; the other lanes hold the same operation on
// the same operands, so a lane that differs is a lane-position fault.
template <class T>
void expect_lanes(const char* form, const char* row, const P2<T>& got, const E2<T>& want, bool zero_free) {
    for (int i = 0; i < P2<T>::lanes; ++i) expect(form, row, got.lane(i), want, zero_free);
}

template <class T>
struct Table {
    using L = std::numeric_limits<T>;
    static constexpr T u = L::epsilon() / 2;
    static constexpr T eta = L::denorm_min();
    static constexpr T omega = (L::max)();
    static constexpr T inf = L::infinity();
    static constexpr T nan = L::quiet_NaN();
    static constexpr T lambda = (L::min)();

    // A row of the division: x / y, its result (want), or the core's when core is true.
    struct Div {
        const char* row;
        E2<T> x, y, want;
        bool core;
    };
    // A row of the square root.
    struct Sqrt {
        const char* row;
        E2<T> x, want;
        bool core;
    };

    static void division() {
        const E2<T> pz = pair(T(0)), nz = pair(-T(0)), pi = pair(inf), ni = pair(-inf), na = pair(nan, nan);
        const E2<T> one = pair(T(1)), mone = pair(T(-1)), two = pair(T(2)), mtwo = pair(T(-2));
        const E2<T> x = pair(T(1.5), u / 4), y = pair(T(3), -u), t = pair(T(1), u / 2);
        const Div rows[] = {
            // Finite, divisor nonzero, quotient in range: the core's result.
            {"finite / finite", x, y, {}, true},
            {"finite / finite, one limb", x, mtwo, {}, true},
            {"one limb / finite", mone, y, {}, true},
            {"+0 / finite", pz, y, {}, true},
            {"-0 / finite", nz, mtwo, {}, true},
            {"subnormal / finite", pair(eta), t, {}, true},
            {"normal / subnormal", pair(lambda), pair(-3 * eta), {}, true},
            // Finite, divisor nonzero, the core overflows: the infinity of the exact quotient's sign.
            {"Omega / 0.5", pair(omega), pair(T(0.5)), pi, false},
            {"-Omega / 0.5", pair(-omega), pair(T(0.5)), ni, false},
            {"Omega / -eta", pair(omega), pair(-eta), ni, false},
            {"2 / eta", two, pair(eta), pi, false},
            // x finite nonzero, divisor a zero: the sign of x0 / y0 in IEEE 754.
            {"1 / +0", one, pz, pi, false},
            {"1 / -0", one, nz, ni, false},
            {"-1 / +0", mone, pz, ni, false},
            {"-1 / -0", mone, nz, pi, false},
            {"(1, u/2) / +0", t, pz, pi, false},
            {"eta / -0", pair(eta), nz, ni, false},
            // 0 / 0 and inf / inf.
            {"+0 / +0", pz, pz, na, false},
            {"-0 / +0", nz, pz, na, false},
            {"+0 / -0", pz, nz, na, false},
            {"+inf / +inf", pi, pi, na, false},
            {"-inf / +inf", ni, pi, na, false},
            {"+inf / -inf", pi, ni, na, false},
            // x finite, divisor infinite: the zero of x0 / y0 in IEEE 754, second limb +0.
            {"1 / +inf", one, pi, pz, false},
            {"-1 / +inf", mone, pi, nz, false},
            {"1 / -inf", one, ni, nz, false},
            {"-1 / -inf", mone, ni, pz, false},
            {"(1, u/2) / -inf", t, ni, nz, false},
            {"+0 / +inf", pz, pi, pz, false},
            {"-0 / +inf", nz, pi, nz, false},
            {"+0 / -inf", pz, ni, nz, false},
            {"Omega / +inf", pair(omega), pi, pz, false},
            // x infinite, divisor finite: the infinity of x0 / y0, a zero divisor included.
            {"+inf / 2", pi, two, pi, false},
            {"+inf / -2", pi, mtwo, ni, false},
            {"-inf / 2", ni, two, ni, false},
            {"+inf / +0", pi, pz, pi, false},
            {"+inf / -0", pi, nz, ni, false},
            {"-inf / -0", ni, nz, pi, false},
            {"+inf / (1, u/2)", pi, t, pi, false},
            // A NaN anywhere.
            {"NaN / 1", na, one, na, false},
            {"1 / NaN", one, na, na, false},
            {"NaN / NaN", na, na, na, false},
            {"NaN / +inf", na, pi, na, false},
            {"+0 / NaN", pz, na, na, false},
            {"+inf / NaN", pi, na, na, false},
        };
        for (const Div& r : rows) {
            // The core's result, where it is the operators': the cores' own forms.
            const E2<T> want2 = r.core ? kairn::finite::div(r.x, r.y) : r.want;
            const bool zf = r.core && zero_sign_free_core;
            expect("x / y", r.row, r.x / r.y, want2);
            expect("unverified(x) / y", r.row, kairn::unverified(r.x) / r.y, want2);
            E2<T> a = r.x;
            a /= r.y;
            expect("x /= y", r.row, a, want2);
            const P2<T> px = P2<T>::broadcast(r.x), py = P2<T>::broadcast(r.y);
            expect_lanes("p2 / p2", r.row, px / py, r.core ? kairn::finite::div(px, py).lane(0) : r.want, zf);
            P2<T> pa = px;
            pa /= py;
            expect_lanes("p2 /= p2", r.row, pa, want2, zf);
            if (r.y.limb[1] == 0) {
                // A divisor of one limb: x / a, through div_2_1_full_entry.
                const T d = r.y.limb[0];
                const E2<T> want1 = r.core ? kairn::finite::div(r.x, d) : r.want;
                expect("x / a", r.row, r.x / d, want1);
                expect("x / E1(a)", r.row, r.x / E1<T>(d), want1);
                expect("x / unverified(a)", r.row, r.x / kairn::unverified(d), want1);
                E2<T> b = r.x;
                b /= d;
                expect("x /= a", r.row, b, want1);
                b = r.x;
                b /= E1<T>(d);
                expect("x /= E1(a)", r.row, b, want1);
                const P1<T> pd = P1<T>::broadcast(E1<T>(d));
                expect_lanes("p2 / p1", r.row, px / pd, r.core ? kairn::finite::div(px, pd).lane(0) : r.want, zf);
                P2<T> pb = px;
                pb /= pd;
                expect_lanes("p2 /= p1", r.row, pb, want1, zf);
            }
            if (r.x.limb[1] == 0) {
                // A numerator of one limb: a / y, through div_1_2_full.
                const T n = r.x.limb[0];
                const E2<T> want1 = r.core ? kairn::finite::div(n, r.y) : r.want;
                expect("a / y", r.row, n / r.y, want1);
                expect("E1(a) / y", r.row, E1<T>(n) / r.y, want1);
                expect("unverified(a) / y", r.row, kairn::unverified(n) / r.y, want1);
                const P1<T> pn = P1<T>::broadcast(E1<T>(n));
                expect_lanes("p1 / p2", r.row, pn / py, r.core ? kairn::finite::div(pn, py).lane(0) : r.want, zf);
            }
            if (same(r.x, pair(T(1)))) {
                expect("recip(y)", r.row, kairn::recip(r.y), want2);
                expect("recip(unverified(y))", r.row, kairn::recip(kairn::unverified(r.y)), want2);
                expect_lanes("recip(p2)", r.row, kairn::recip(py), r.core ? kairn::finite::recip(py).lane(0) : r.want, zf);
            }
            // recip(y) is 1 / y, on every divisor; finite::recip(y) is finite::div(1, y) on the
            // ordinary ones.
            expect("recip(y) against 1 / y", r.row, kairn::recip(r.y), T(1) / r.y);
            expect_lanes("recip(p2) against 1 / p2", r.row, kairn::recip(py), (T(1) / r.y), zero_sign_free_core);
            if (r.core && r.y.limb[0] != 0) {
                expect("finite::recip(y)", r.row, kairn::finite::recip(r.y), kairn::finite::div(T(1), r.y));
                expect("finite::recip(unverified(y))", r.row, kairn::finite::recip(kairn::unverified(r.y)),
                       kairn::finite::div(T(1), r.y));
                expect("finite::div(E1(a), y)", r.row, kairn::finite::div(E1<T>(r.x.limb[0]), r.y),
                       kairn::finite::div(r.x.limb[0], r.y));
            }
        }
    }

    static void square_root() {
        const E2<T> pz = pair(T(0)), nz = pair(-T(0)), na = pair(nan, nan);
        const Sqrt rows[] = {
            // x > 0 finite: the core's result, which is always finite.
            {"sqrt(2)", pair(T(2)), {}, true},
            {"sqrt((1, u/2))", pair(T(1), u / 2), {}, true},
            {"sqrt((4, -u))", pair(T(4), -u), {}, true},
            {"sqrt(eta)", pair(eta), {}, true},
            {"sqrt(3 eta)", pair(3 * eta), {}, true},
            {"sqrt(Omega)", pair(omega), {}, true},
            // Zeros: their own sign, second limb +0.
            {"sqrt(+0)", pz, pz, false},
            {"sqrt(-0)", nz, nz, false},
            {"sqrt((-0, -0))", pair(-T(0), -T(0)), nz, false},
            // x < 0 and x = -inf: NaN.
            {"sqrt(-1)", pair(T(-1)), na, false},
            {"sqrt(-eta)", pair(-eta), na, false},
            {"sqrt((-1, u/2))", pair(T(-1), u / 2), na, false},
            {"sqrt(-Omega)", pair(-omega), na, false},
            {"sqrt(-inf)", pair(-inf), na, false},
            // +inf, and NaN.
            {"sqrt(+inf)", pair(inf), pair(inf), false},
            {"sqrt(NaN)", na, na, false},
        };
        for (const Sqrt& r : rows) {
            const E2<T> want = r.core ? kairn::finite::sqrt(r.x) : r.want;
            expect("sqrt(x)", r.row, kairn::sqrt(r.x), want);
            expect("sqrt(unverified(x))", r.row, kairn::sqrt(kairn::unverified(r.x)), want);
            {
                // As generic code writes it: Kairn's found by argument-dependent lookup.
                using std::sqrt;
                expect("sqrt(x) beside std::sqrt", r.row, sqrt(r.x), want);
            }
            const P2<T> px = P2<T>::broadcast(r.x);
            expect_lanes("sqrt(p2)", r.row, sqrt(px), r.core ? kairn::finite::sqrt(px).lane(0) : r.want,
                         r.core && zero_sign_free_core);
            if (r.core) {
                expect("finite::sqrt(unverified(x))", r.row, kairn::finite::sqrt(kairn::unverified(r.x)), want);
                ++checked;
                if (!(want.limb[0] > 0 && std::isfinite(want.limb[0]) && kairn::is_normalized(want))) {
                    ++failures;
                    std::printf("FAILED sqrt, %s (%s): not a finite positive normalized pair\n", r.row, type_name<T>());
                }
            }
        }
    }

    // The quotients do not overflow spuriously while |x| <= 2^(e_max - 1) and |x / y| <=
    // 2^(e_max - 1): the numerator at that limit, and its predecessor with a second limb, over
    // divisors from 1 to 4 of every kind of last bits, both signs, in every form.
    static void no_spurious_overflow() {
        const T limit = std::ldexp(T(1), L::max_exponent - 1);  // 2^(e_max - 1)
        const T below = std::nextafter(limit, T(0));
        const E2<T> xs[] = {pair(limit), pair(below, below * u / 4), pair(below, -below * u / 4)};
        long finite = 0;
        for (int k = 0; k < 4096; ++k) {
            // y0 in [1, 4): 1 + k / 1024 rounded to T, with a second limb of either sign.
            const T y0 = T(1) + T(k) / T(1024);
            const T y1 = (k & 1 ? -u : u) * T(k % 7) / T(8);  // below half an ulp of y0
            const E2<T> y = pair(y0, y1);
            for (const E2<T>& x0 : xs) {
                for (int s = 0; s < 4; ++s) {
                    const E2<T> x = s & 1 ? -x0 : x0;
                    const E2<T> d = s & 2 ? -y : y;
                    const E2<T> q2 = x / d, q1 = x / d.limb[0], q3 = x.limb[0] / d;
                    checked += 3;
                    finite += std::isfinite(q2.limb[0]) + std::isfinite(q1.limb[0]) + std::isfinite(q3.limb[0]);
                    if (!std::isfinite(q2.limb[0]) || !std::isfinite(q1.limb[0]) || !std::isfinite(q3.limb[0])) {
                        if (++failures <= 20)
                            std::printf("FAILED no spurious overflow (%s): (%a, %a) / (%a, %a)\n", type_name<T>(),
                                        double(x.limb[0]), double(x.limb[1]), double(d.limb[0]), double(d.limb[1]));
                    }
                    const P2<T> pq = P2<T>::broadcast(x) / P2<T>::broadcast(d);
                    for (int i = 0; i < P2<T>::lanes; ++i) expect("p2 / p2 near the limit", "", pq.lane(i), q2);
                }
            }
        }
        std::printf("%s: %ld quotients with |x| and |x / y| at most 2^(e_max - 1), all finite\n", type_name<T>(), finite);
    }

    // With `using namespace kairn`, the square root of a T is still std::sqrt's.
    static void root_of_a_limb() {
        using namespace kairn;
        using std::sqrt;
        const T values[] = {T(2), T(0.5), eta, omega, T(0), inf};
        for (T v : values) {
            ++checked;
            const T got = sqrt(v), want = std::sqrt(v);
            if (std::bit_cast<Bits<T>>(got) != std::bit_cast<Bits<T>>(want)) {
                ++failures;
                std::printf("FAILED sqrt of a %s: %a against std::sqrt's %a\n", type_name<T>(), double(got), double(want));
            }
        }
    }

    static void all() {
        const long before = failures, before_checked = checked;
        division();
        square_root();
        no_spurious_overflow();
        root_of_a_limb();
        std::printf("%s, %d lanes: %ld results checked, %ld wrong\n", type_name<T>(), P2<T>::lanes,
                    checked - before_checked, failures - before);
    }
};

}  // namespace

int main() {
    Table<double>::all();
    Table<float>::all();
    if (failures) {
        std::printf("FAILED: %ld wrong results\n", failures);
        return 1;
    }
    std::printf("ok: every row of the table of IEEE-like results, recip as 1 / y, no spurious overflow below "
                "2^(e_max - 1), std::sqrt untouched\n");
    return 0;
}
