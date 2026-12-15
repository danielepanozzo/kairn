// What must not compile with kairn::upward::Interval<T, 4>, the round-up interval of four limbs, T
// float or double (kairn/upward4.hpp; docs/developer/design/upward-k.md). ../compile_fail.cmake
// compiles this file once with KAIRN_TEST_CONTROL defined, which must succeed, and once without,
// which must fail with the expected message: the control writes what compiles instead. Compiled with
// the option of the target kairn::upward in both compilations (CMakeLists.txt here,
// api.upward4.reject.*), as a program builds it (GCC and Clang -frounding-math); only the front end
// runs. The limb type R of the cases is double, or float with KAIRN_TEST_FLOAT defined
// (api.upward4.reject.float.*, the float twins), and Q is the other one.
//
// KAIRN_TEST_CASE selects the case:
//   1-12   what the type does not have, each a function whose body says so (no four-limb kernel
//          computes it): the division and /=, the square root, the comparisons, the relations of
//          IEEE 1788, the membership, the hull, contains(), is_whole(), the member to_interval()
//          (the free kairn::upward::to_interval(x) converts), the negation and the operations with
//          a number on arrays
//   13-14  Interval<double, 8> (no type of eight limbs; the control is Interval<float, 4>), and
//          Interval<R, 4> with kairn/upward.hpp alone (the control includes kairn/upward4.hpp)
//   15-22  the conversions and the mixed operations: no constructor from the default
//          kairn::Interval<R, 2> (the conversion rounds: kairn::upward::from_interval<4> in a
//          Scope), the conversions from and to one and two limbs explicit, no operation of an
//          interval of four limbs with one of one or two limbs or with a default interval
//   23     kairn::upward::from_interval<K> for K other than 4 (the four-limb conversion is named
//          with its limb count; the control names 4)
//   24-37  against a copy of the headers in which every kernel of gen/upward4.hpp is marked
//          unverified (../upward/reject_fixture.cmake with UPWARD_HEADER upward4.hpp; its double and
//          float specializations): an operator, the constructor of two numbers, a member, a function
//          on arrays, the conversions from and to the default type, from and to one limb and from
//          and to two limbs, the width, the radius, the square, the negation and an operation with a
//          number, written without kairn::unverified; the control marks an operand
//   38     against a copy in which every kernel of gen/upward4.hpp is marked proved but
//          upward_add_num_4 (UPWARD_PROVE_OTHERS): x + t must not compile through the interval of t
//          (Interval(R) is then implicit, its kernel upward_make_4 proved, as is upward_add_4);
//          the control marks x, and writes every other operation of the type without the marker,
//          which must then compile: the type needs nothing but its kernels' statuses to drop the
//          marker when their proofs land
//   39-41  the two formats do not mix: no operation of Interval<R, 4> with Interval<Q, 4>, no
//          conversion from one to the other or from Interval<Q, 2>, no function on arrays that
//          writes a view of R from views of Q; the control uses R alone
//   42-45  (stage S1) what the type does not have of the exact operations of stage S1:
//          is_singleton(), ieee1788::precedes (and strictPrecedes), the integer roundings (floor
//          and the four others), magnitude() (and mignitude()); the control writes abs or less
//   46-49  (stage S1) against the copy of the headers of 24-37: abs, min, ieee1788::less and
//          is_common() written without kairn::unverified; the control marks an operand
#if KAIRN_TEST_CASE == 14 && !defined(KAIRN_TEST_CONTROL)
#include <kairn/upward.hpp>
#else
#include <kairn/upward4.hpp>
#endif

#if defined(KAIRN_TEST_CONTROL)
#define MARK(x) kairn::unverified(x)
#else
#define MARK(x) (x)
#endif

#if defined(KAIRN_TEST_FLOAT)
using R = float;
using Q = double;
#else
using R = double;
using Q = float;
#endif

volatile double sink = 0;

int main() {
#if KAIRN_TEST_CASE != 13 && KAIRN_TEST_CASE != 14
    using U4 = kairn::upward::Interval<R, 4>;
    using U2 = kairn::upward::Interval<R, 2>;
    using U1 = kairn::upward::Interval<R>;
    using D = kairn::Interval<R, 2>;
    using CV = kairn::upward::View<const R, 4>;
    using V = kairn::upward::View<R, 4>;
    using kairn::unverified;
    const R s = static_cast<R>(sink);
    const D d(unverified(s), R(2));
    kairn::upward::Scope up;
    const U4 x(unverified(s), R(2)), y(unverified(R(1)), R(3));
    const U2 w(unverified(s), R(2));
    const U1 o(unverified(s), R(2));
    R xa[8][2] = {{2, 3}, {}, {}, {}, {-1, -2}, {}, {}, {}}, za[8][2] = {};
    const CV xv(xa[0], xa[1], xa[2], xa[3], xa[4], xa[5], xa[6], xa[7], 2);
    const V zv(za[0], za[1], za[2], za[3], za[4], za[5], za[6], za[7], 2);
    // Intervals of four and two limbs and a view of the other format, Q.
    const kairn::upward::Interval<Q, 4> q(unverified(Q(1)), Q(2));
    const kairn::upward::Interval<Q, 2> qw(unverified(Q(1)), Q(2));
    Q qa[8][2] = {{2, 3}, {}, {}, {}, {-1, -2}, {}, {}, {}};
    const kairn::upward::View<const Q, 4> qv(qa[0], qa[1], qa[2], qa[3], qa[4], qa[5], qa[6], qa[7], 2);
    auto keep = [](const U4& z) { sink = unverified(z).upper(); };
    keep(x);
    keep(y);
    sink = unverified(o).upper() + unverified(w).upper() + d.upper().limb[0] + xv.u[0][0] + zv.u[0][0] +
           unverified(q).upper() + unverified(qw).upper() + qv.u[0][0];
#endif
#if KAIRN_TEST_CASE == 1
#if defined(KAIRN_TEST_CONTROL)
    keep(unverified(x) * y);
#else
    x / y;
#endif
#elif KAIRN_TEST_CASE == 2
    U4 z = x;
#if defined(KAIRN_TEST_CONTROL)
    z = unverified(z) * y;
#else
    z /= y;
#endif
    keep(z);
#elif KAIRN_TEST_CASE == 3
#if defined(KAIRN_TEST_CONTROL)
    keep(kairn::upward::sqr(unverified(x)));
#else
    kairn::upward::sqrt(x);
#endif
#elif KAIRN_TEST_CASE == 4
#if defined(KAIRN_TEST_CONTROL)
    sink = unverified(unverified(y) - x).certainly_positive();
#else
    kairn::upward::less(x, y);
#endif
#elif KAIRN_TEST_CASE == 5
#if defined(KAIRN_TEST_CONTROL)
    sink = unverified(x).lower() >= unverified(y).lower();
#else
    kairn::upward::ieee1788::subset(x, y);
#endif
#elif KAIRN_TEST_CASE == 6
#if defined(KAIRN_TEST_CONTROL)
    sink = unverified(unverified(x) - 1.5).contains_zero();
#else
    kairn::upward::member(1.5, x);
#endif
#elif KAIRN_TEST_CASE == 7
#if defined(KAIRN_TEST_CONTROL)
    keep(U4(unverified(unverified(x).lower()), unverified(y).upper()));
#else
    x.hull(y);
#endif
#elif KAIRN_TEST_CASE == 8
#if defined(KAIRN_TEST_CONTROL)
    sink = unverified(unverified(x) - 1.5).contains_zero();
#else
    x.contains(1.5);
#endif
#elif KAIRN_TEST_CASE == 9
#if defined(KAIRN_TEST_CONTROL)
    sink = !x.is_finite();
#else
    x.is_whole();
#endif
#elif KAIRN_TEST_CASE == 10
    {
        kairn::upward::NearestScope n;
#if defined(KAIRN_TEST_CONTROL)
        sink = kairn::upward::to_interval(unverified(x)).upper().limb[0];
#else
        x.to_interval();
#endif
    }
#elif KAIRN_TEST_CASE == 11
#if defined(KAIRN_TEST_CONTROL)
    kairn::upward::sub(zv, unverified(CV(zv)), xv);
#else
    kairn::upward::neg(zv, unverified(xv));
#endif
#elif KAIRN_TEST_CASE == 12
#if defined(KAIRN_TEST_CONTROL)
    kairn::upward::add(zv, unverified(xv), xv);
#else
    kairn::upward::add(zv, unverified(xv), 1.0);
#endif
#elif KAIRN_TEST_CASE == 13
#if defined(KAIRN_TEST_CONTROL)
    kairn::upward::Interval<float, 4> z;
#else
    kairn::upward::Interval<double, 8> z;
#endif
    sink = kairn::unverified(z).upper();
#elif KAIRN_TEST_CASE == 14
    kairn::upward::Interval<R, 4> z;
    sink = kairn::unverified(z).upper();
#elif KAIRN_TEST_CASE == 15
#if defined(KAIRN_TEST_CONTROL)
    const U4 z = kairn::upward::from_interval<4>(unverified(d));
#else
    const U4 z(d);
#endif
    keep(z);
#elif KAIRN_TEST_CASE == 16
#if defined(KAIRN_TEST_CONTROL)
    const U4 z(unverified(o));
#else
    const U4 z = o;
#endif
    keep(z);
#elif KAIRN_TEST_CASE == 17
#if defined(KAIRN_TEST_CONTROL)
    const U1 z(unverified(x));
#else
    const U1 z = x;
#endif
    sink = unverified(z).upper();
#elif KAIRN_TEST_CASE == 18
#if defined(KAIRN_TEST_CONTROL)
    const U4 z(unverified(w));
#else
    const U4 z = w;
#endif
    keep(z);
#elif KAIRN_TEST_CASE == 19
#if defined(KAIRN_TEST_CONTROL)
    const U2 z(unverified(x));
#else
    const U2 z = x;
#endif
    sink = unverified(z).upper();
#elif KAIRN_TEST_CASE == 20
#if defined(KAIRN_TEST_CONTROL)
    keep(unverified(x) + U4(unverified(o)));
#else
    keep(x + o);
#endif
#elif KAIRN_TEST_CASE == 21
#if defined(KAIRN_TEST_CONTROL)
    keep(unverified(x) + U4(unverified(w)));
#else
    keep(x + w);
#endif
#elif KAIRN_TEST_CASE == 22
#if defined(KAIRN_TEST_CONTROL)
    keep(unverified(x) + kairn::upward::from_interval<4>(unverified(d)));
#else
    keep(x + d);
#endif
#elif KAIRN_TEST_CASE == 23
#if defined(KAIRN_TEST_CONTROL)
    keep(kairn::upward::from_interval<4>(unverified(d)));
#else
    keep(kairn::upward::from_interval<3>(unverified(d)));
#endif
#elif KAIRN_TEST_CASE == 24
    keep(MARK(x) + y);
#elif KAIRN_TEST_CASE == 25
    const U4 z(MARK(s), s);
    keep(z);
#elif KAIRN_TEST_CASE == 26
    sink = MARK(x).is_empty();
#elif KAIRN_TEST_CASE == 27
    kairn::upward::add(zv, MARK(xv), xv);
#elif KAIRN_TEST_CASE == 28
    keep(kairn::upward::from_interval<4>(MARK(d)));
#elif KAIRN_TEST_CASE == 29
    {
        kairn::upward::NearestScope n;
        sink = kairn::upward::to_interval(MARK(x)).upper().limb[0];
    }
#elif KAIRN_TEST_CASE == 30
    const U4 z(MARK(o));
    keep(z);
#elif KAIRN_TEST_CASE == 31
    const U1 z(MARK(x));
    sink = unverified(z).upper();
#elif KAIRN_TEST_CASE == 32
    const U4 z(MARK(w));
    keep(z);
#elif KAIRN_TEST_CASE == 33
    const U2 z(MARK(x));
    sink = unverified(z).upper();
#elif KAIRN_TEST_CASE == 34
    sink = kairn::upward::width(MARK(x));
#elif KAIRN_TEST_CASE == 35
    sink = kairn::upward::radius(MARK(x));
#elif KAIRN_TEST_CASE == 36
    keep(kairn::upward::sqr(MARK(x)));
#elif KAIRN_TEST_CASE == 37
    keep(-MARK(x));
#elif KAIRN_TEST_CASE == 38
#if defined(KAIRN_TEST_CONTROL)
    // Every operation of the type without the marker, its kernels marked proved in the copy, but
    // those that call upward_add_num_4 (x + t, t + x, x - t, t - x, x += t, x -= t), still marked.
    {
        const U4 a(s), b(1.0, 3.0), c = U4::from_bounds(-1.0, s);
        U4 z = a + b;
        z = z - c;
        z = z * b;
        z = -z;
        z = kairn::upward::sqr(z);
        z = z * 2.0;
        z = 2.0 * z;
        z = 1.0 - unverified(z);
        z = unverified(z) - 0.5;
        z += b;
        z -= c;
        z *= b;
        z *= 0.5;
        sink = kairn::upward::width(z) + kairn::upward::radius(z) + z.lower() + z.upper();
        sink = z.is_empty() + z.certainly_positive() + z.certainly_negative() + z.contains_zero();
        // Stage S1: the exact operations.
        z = (kairn::upward::max)((kairn::upward::min)(kairn::upward::abs(z), b), c);
        sink = z.is_common() + kairn::upward::ieee1788::less(z, b) + kairn::upward::ieee1788::strictLess(z, c);
        const U4 f = kairn::upward::from_interval<4>(d);
        const U4 g(o), h(w);
        const U1 p(f);
        const U2 q(g);
        sink = unverified(p).upper() + unverified(q).upper() + unverified(h).upper();
        kairn::upward::add(zv, xv, xv);
        kairn::upward::sub(zv, xv, xv);
        kairn::upward::mul(zv, xv, xv);
        keep(z);
    }
    {
        kairn::upward::NearestScope n;
        sink = kairn::upward::to_interval(x).upper().limb[0];
    }
#endif
    keep(MARK(x) + s);
#elif KAIRN_TEST_CASE == 39
#if defined(KAIRN_TEST_CONTROL)
    keep(unverified(x) + y);
#else
    keep(x + q);
#endif
#elif KAIRN_TEST_CASE == 40
#if defined(KAIRN_TEST_CONTROL)
    const U4 z(y), t(w);
#else
    const U4 z(q), t(qw);
#endif
    keep(z);
    keep(t);
#elif KAIRN_TEST_CASE == 41
#if defined(KAIRN_TEST_CONTROL)
    kairn::upward::add(zv, unverified(xv), xv);
#else
    kairn::upward::add(zv, unverified(qv), qv);
#endif
#elif KAIRN_TEST_CASE == 42
#if defined(KAIRN_TEST_CONTROL)
    sink = x.lower() == x.upper();
#else
    x.is_singleton();
#endif
#elif KAIRN_TEST_CASE == 43
#if defined(KAIRN_TEST_CONTROL)
    sink = kairn::upward::ieee1788::less(unverified(x), y);
#else
    kairn::upward::ieee1788::precedes(x, y);
#endif
#elif KAIRN_TEST_CASE == 44
#if defined(KAIRN_TEST_CONTROL)
    keep(kairn::upward::abs(unverified(x)));
#else
    kairn::upward::floor(x);
#endif
#elif KAIRN_TEST_CASE == 45
#if defined(KAIRN_TEST_CONTROL)
    sink = kairn::upward::abs(unverified(x)).upper();
#else
    x.magnitude();
#endif
#elif KAIRN_TEST_CASE == 46
    keep(kairn::upward::abs(MARK(x)));
#elif KAIRN_TEST_CASE == 47
    keep((kairn::upward::min)(MARK(x), y));
#elif KAIRN_TEST_CASE == 48
    sink = kairn::upward::ieee1788::less(MARK(x), y);
#elif KAIRN_TEST_CASE == 49
    sink = MARK(x).is_common();
#endif
    return 0;
}
