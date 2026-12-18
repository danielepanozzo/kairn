// What must not compile with kairn::upward::Interval<T, 2>, the round-up interval of two limbs, T
// float or double (kairn/upward2.hpp; docs/concepts/upward.md). ../compile_fail.cmake compiles this
// file once with KAIRN_TEST_CONTROL defined, which must succeed, and once without, which must fail
// with the expected message: the control writes what compiles instead. Compiled with the option of
// the target kairn::upward in both compilations (CMakeLists.txt here, api.upward2.reject.*), as a
// program builds it (GCC and Clang -frounding-math); only the front end runs. The limb type R of the
// cases is double, or float with KAIRN_TEST_FLOAT defined (api.upward2.reject.float.*, the float
// twins), and Q is the other one.
//
// KAIRN_TEST_CASE selects the case:
//   1-3    (stage S3) the quotient, /= and the square root, which the type has through the
//          default type's kernels, mix no interval of one limb and no default interval
//   4-12   what the type does not have, each a function whose body says so (no two-limb kernel
//          computes it): the comparisons, the relations of
//          IEEE 1788, the membership, the hull, contains(), is_whole(), the member to_interval()
//          (the free kairn::upward::to_interval(x) converts), the negation and the operations with
//          a number on arrays
//   13-14  Interval<double, 3> (no type of three limbs; the control is Interval<float, 2>), and
//          Interval<R, 2> with kairn/upward.hpp alone (the control includes kairn/upward2.hpp)
//   15-19  the conversions and the mixed operations: no constructor from the default
//          kairn::Interval<R, 2> (the conversion rounds: kairn::upward::from_interval in a
//          Scope), the conversions from and to one limb explicit, no operation of an interval of
//          two limbs with one of one limb or with a default interval
//   20-29  against a copy of the headers in which every kernel of gen/upward2.hpp is marked
//          unverified (../upward/reject_fixture.cmake with UPWARD_HEADER upward2.hpp; its double
//          and float specializations): an operator, the constructor of two numbers, a member, a
//          function on arrays, the conversions from and to the default type and from and to one
//          limb, the width, written without kairn::unverified; the control marks an operand
//   30     against a copy in which upward_add_num_2 alone is unverified: x + t must not compile
//          through the interval of t (Interval(R) is implicit, and its kernel upward_make_2 is
//          proved, as is upward_add_2); the control marks x
//   31-33  the two formats do not mix: no operation of Interval<R, 2> with Interval<Q, 2>, no
//          conversion from one to the other, no function on arrays that writes a view of R from
//          views of Q; the control uses R alone
//   34-37  (stage S1) what the type does not have of the exact operations of stage S1:
//          is_singleton(), ieee1788::precedes (and strictPrecedes), the integer roundings (floor
//          and the four others), magnitude() (and mignitude()); the control writes abs or less
//   38-41  (stage S1) against the copy of the headers of 20-29: abs, min, ieee1788::less and
//          is_common() written without kairn::unverified; the control marks an operand
#if KAIRN_TEST_CASE == 14 && !defined(KAIRN_TEST_CONTROL)
#include <kairn/upward.hpp>
#else
#include <kairn/upward2.hpp>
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
    using U2 = kairn::upward::Interval<R, 2>;
    using U1 = kairn::upward::Interval<R>;
    using D = kairn::Interval<R, 2>;
    using CV = kairn::upward::View<const R, 2>;
    using V = kairn::upward::View<R, 2>;
    using kairn::unverified;
    const R s = static_cast<R>(sink);
    const D d(unverified(s), R(2));
    kairn::upward::Scope up;
    const U2 x(unverified(s), R(2)), y(unverified(R(1)), R(3));
    const U1 o(unverified(s), R(2));
    R xuh[2] = {2, 3}, xul[2] = {}, xnh[2] = {-1, -2}, xnl[2] = {}, zuh[2] = {}, zul[2] = {}, znh[2] = {}, znl[2] = {};
    const CV xv(xuh, xul, xnh, xnl, 2);
    const V zv(zuh, zul, znh, znl, 2);
    // An interval and a view of the other format, Q.
    const kairn::upward::Interval<Q, 2> q(unverified(Q(1)), Q(2));
    Q quh[2] = {2, 3}, qul[2] = {}, qnh[2] = {-1, -2}, qnl[2] = {};
    const kairn::upward::View<const Q, 2> qv(quh, qul, qnh, qnl, 2);
    auto keep = [](const U2& z) { sink = unverified(z).upper(); };
    keep(x);
    keep(y);
    sink = unverified(o).upper() + d.upper().limb[0] + xv.uh[0] + zv.uh[0] + unverified(q).upper() + qv.uh[0];
#endif
#if KAIRN_TEST_CASE == 1
    // The quotient (stage S3) mixes no interval of one limb, as the other operators: the conversion
    // by name.
#if defined(KAIRN_TEST_CONTROL)
    keep(unverified(x) / U2(unverified(o)));
#else
    keep(x / o);
#endif
#elif KAIRN_TEST_CASE == 2
    // Nor a default interval: kairn::upward::from_interval by name.
    U2 z = x;
#if defined(KAIRN_TEST_CONTROL)
    z /= kairn::upward::from_interval(unverified(d));
#else
    z /= d;
#endif
    keep(z);
#elif KAIRN_TEST_CASE == 3
    // The root of a default interval is the default type's (kairn::sqrt), not this header's.
#if defined(KAIRN_TEST_CONTROL)
    keep(kairn::upward::sqrt(kairn::upward::from_interval(unverified(d))));
#else
    keep(kairn::upward::sqrt(d));
#endif
#elif KAIRN_TEST_CASE == 4
#if defined(KAIRN_TEST_CONTROL)
    sink = (unverified(y) - x).certainly_positive();
#else
    kairn::upward::less(x, y);
#endif
#elif KAIRN_TEST_CASE == 5
#if defined(KAIRN_TEST_CONTROL)
    sink = x.lower() >= y.lower() && x.upper() <= y.upper();
#else
    kairn::upward::ieee1788::subset(x, y);
#endif
#elif KAIRN_TEST_CASE == 6
#if defined(KAIRN_TEST_CONTROL)
    sink = (unverified(x) - 1.5).contains_zero();
#else
    kairn::upward::member(1.5, x);
#endif
#elif KAIRN_TEST_CASE == 7
#if defined(KAIRN_TEST_CONTROL)
    keep(U2(unverified(x.lower() < y.lower() ? x.lower() : y.lower()), x.upper() > y.upper() ? x.upper() : y.upper()));
#else
    x.hull(y);
#endif
#elif KAIRN_TEST_CASE == 8
#if defined(KAIRN_TEST_CONTROL)
    sink = (unverified(x) - 1.5).contains_zero();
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
    kairn::upward::Interval<float, 2> z;
#else
    kairn::upward::Interval<double, 3> z;
#endif
    sink = kairn::unverified(z).upper();
#elif KAIRN_TEST_CASE == 14
    kairn::upward::Interval<R, 2> z;
    sink = kairn::unverified(z).upper();
#elif KAIRN_TEST_CASE == 15
#if defined(KAIRN_TEST_CONTROL)
    const U2 z = kairn::upward::from_interval(unverified(d));
#else
    const U2 z(d);
#endif
    keep(z);
#elif KAIRN_TEST_CASE == 16
#if defined(KAIRN_TEST_CONTROL)
    const U2 z(unverified(o));
#else
    const U2 z = o;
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
    keep(unverified(x) + U2(unverified(o)));
#else
    keep(x + o);
#endif
#elif KAIRN_TEST_CASE == 19
#if defined(KAIRN_TEST_CONTROL)
    keep(unverified(x) + kairn::upward::from_interval(unverified(d)));
#else
    keep(x + d);
#endif
#elif KAIRN_TEST_CASE == 20
    keep(MARK(x) + y);
#elif KAIRN_TEST_CASE == 21
    const U2 z(MARK(s), s);
    keep(z);
#elif KAIRN_TEST_CASE == 22
    sink = MARK(x).is_empty();
#elif KAIRN_TEST_CASE == 23
    kairn::upward::add(zv, MARK(xv), xv);
#elif KAIRN_TEST_CASE == 24
    keep(kairn::upward::from_interval(MARK(d)));
#elif KAIRN_TEST_CASE == 25
    {
        kairn::upward::NearestScope n;
        sink = kairn::upward::to_interval(MARK(x)).upper().limb[0];
    }
#elif KAIRN_TEST_CASE == 26
    const U2 z(MARK(o));
    keep(z);
#elif KAIRN_TEST_CASE == 27
    const U1 z(MARK(x));
    sink = unverified(z).upper();
#elif KAIRN_TEST_CASE == 28
    sink = kairn::upward::width(MARK(x));
#elif KAIRN_TEST_CASE == 29
    keep(-MARK(x));
#elif KAIRN_TEST_CASE == 30
    keep(MARK(x) + s);
#elif KAIRN_TEST_CASE == 31
#if defined(KAIRN_TEST_CONTROL)
    keep(unverified(x) + y);
#else
    keep(x + q);
#endif
#elif KAIRN_TEST_CASE == 32
#if defined(KAIRN_TEST_CONTROL)
    const U2 z(y);
#else
    const U2 z(q);
#endif
    keep(z);
#elif KAIRN_TEST_CASE == 33
#if defined(KAIRN_TEST_CONTROL)
    kairn::upward::add(zv, unverified(xv), xv);
#else
    kairn::upward::add(zv, unverified(qv), qv);
#endif
#elif KAIRN_TEST_CASE == 34
#if defined(KAIRN_TEST_CONTROL)
    sink = x.lower() == x.upper();
#else
    x.is_singleton();
#endif
#elif KAIRN_TEST_CASE == 35
#if defined(KAIRN_TEST_CONTROL)
    sink = kairn::upward::ieee1788::less(unverified(x), y);
#else
    kairn::upward::ieee1788::precedes(x, y);
#endif
#elif KAIRN_TEST_CASE == 36
#if defined(KAIRN_TEST_CONTROL)
    keep(kairn::upward::abs(unverified(x)));
#else
    kairn::upward::floor(x);
#endif
#elif KAIRN_TEST_CASE == 37
#if defined(KAIRN_TEST_CONTROL)
    sink = kairn::upward::abs(unverified(x)).upper();
#else
    x.magnitude();
#endif
#elif KAIRN_TEST_CASE == 38
    keep(kairn::upward::abs(MARK(x)));
#elif KAIRN_TEST_CASE == 39
    keep((kairn::upward::min)(MARK(x), y));
#elif KAIRN_TEST_CASE == 40
    sink = kairn::upward::ieee1788::less(MARK(x), y);
#elif KAIRN_TEST_CASE == 41
    sink = MARK(x).is_common();
#endif
    return 0;
}
