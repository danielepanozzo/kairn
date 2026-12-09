// What must not compile with kairn::upward::Interval<double, 2>, the round-up interval of two limbs
// (kairn/upward2.hpp; docs/concepts/upward.md). ../compile_fail.cmake compiles this file once with
// KAIRN_TEST_CONTROL defined, which must succeed, and once without, which must fail with the
// expected message: the control writes what compiles instead. Compiled with the option of the
// target kairn::upward in both compilations (CMakeLists.txt here, api.upward2.reject.*), as a
// program builds it (GCC and Clang -frounding-math); only the front end runs.
//
// KAIRN_TEST_CASE selects the case:
//   1-12   what the type does not have, each a function whose body says so (no two-limb kernel
//          computes it): the division and /=, the square root, the comparisons, the relations of
//          IEEE 1788, the membership, the hull, contains(), is_whole(), the member to_interval()
//          (the free kairn::upward::to_interval(x) converts), the negation and the operations with
//          a number on arrays
//   13-14  Interval<float, 2>, and Interval<double, 2> with kairn/upward.hpp alone (the control
//          includes kairn/upward2.hpp)
//   15-19  the conversions and the mixed operations: no constructor from the default
//          kairn::Interval<double, 2> (the conversion rounds: kairn::upward::from_interval in a
//          Scope), the conversions from and to one limb explicit, no operation of an interval of
//          two limbs with one of one limb or with a default interval
//   20-29  against a copy of the headers in which every kernel of gen/upward2.hpp is marked
//          unverified (../upward/reject_fixture.cmake with UPWARD_HEADER upward2.hpp): an operator,
//          the constructor of two numbers, a member, a function on arrays, the conversions from and
//          to the default type and from and to one limb, the width, written without
//          kairn::unverified; the control marks an operand
//   30     against a copy in which upward_add_num_2 alone is unverified: x + t must not compile
//          through the interval of t (Interval(double) is implicit, and its kernel upward_make_2 is
//          proved, as is upward_add_2); the control marks x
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

volatile double sink = 0;

int main() {
#if KAIRN_TEST_CASE != 13 && KAIRN_TEST_CASE != 14
    using U2 = kairn::upward::Interval<double, 2>;
    using U1 = kairn::upward::Interval<double>;
    using D = kairn::Interval<double, 2>;
    using CV = kairn::upward::View<const double, 2>;
    using V = kairn::upward::View<double, 2>;
    using kairn::unverified;
    const double s = sink;
    const D d(unverified(s), 2.0);
    kairn::upward::Scope up;
    const U2 x(unverified(s), 2.0), y(unverified(1.0), 3.0);
    const U1 o(unverified(s), 2.0);
    double xuh[2] = {2, 3}, xul[2] = {}, xnh[2] = {-1, -2}, xnl[2] = {}, zuh[2] = {}, zul[2] = {}, znh[2] = {}, znl[2] = {};
    const CV xv(xuh, xul, xnh, xnl, 2);
    const V zv(zuh, zul, znh, znl, 2);
    auto keep = [](const U2& z) { sink = unverified(z).upper(); };
    keep(x);
    keep(y);
    sink = unverified(o).upper() + d.upper().limb[0] + xv.uh[0] + zv.uh[0];
#endif
#if KAIRN_TEST_CASE == 1
#if defined(KAIRN_TEST_CONTROL)
    keep(unverified(x) * y);
#else
    x / y;
#endif
#elif KAIRN_TEST_CASE == 2
    U2 z = x;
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
    kairn::upward::Interval<float> z;
#else
    kairn::upward::Interval<float, 2> z;
#endif
    sink = kairn::unverified(z).upper();
#elif KAIRN_TEST_CASE == 14
    kairn::upward::Interval<double, 2> z;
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
#endif
    return 0;
}
