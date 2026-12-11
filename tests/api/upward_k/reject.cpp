// What must not compile with kairn::upward::Interval<T, K>, the round-up interval of K limbs, T float
// or double (kairn/upward_k.hpp; docs/developer/design/upward-k.md, "Any number of limbs"), here at
// K = 3 (and K = 5 where a second limb count is needed). ../compile_fail.cmake compiles this file once
// with KAIRN_TEST_CONTROL defined, which must succeed, and once without, which must fail with the
// expected message: the control writes what compiles instead. Compiled with the option of the target
// kairn::upward in both compilations (CMakeLists.txt here, api.upward_k.reject.*); only the front end
// runs. The limb type R of the cases is double, or float with KAIRN_TEST_FLOAT defined
// (api.upward_k.reject.float.*), and Q is the other one.
//
// KAIRN_TEST_CASE selects the case:
//   1-12   what the type does not have, each a function whose body says so (no kernel of K limbs
//          computes it): the division and /=, the square root, the comparisons, the relations of
//          IEEE 1788, the membership, the hull, contains(), is_whole(), the member to_interval(), the
//          negation and the operations with a number on arrays
//   13     Interval<R, 3> with kairn/upward4.hpp alone (the control includes kairn/upward_k.hpp)
//   14     Interval<R, 17>, above KAIRN_UPWARD_MAX_LIMBS (16 by default; the control is 16)
//   15     Interval<float, 2050> with KAIRN_UPWARD_MAX_LIMBS raised: the product of K limbs is proved
//          only under 4 (K - 1)^2 <= 2^24 for float (the control is 2049)
//   16-25  the conversions and the mixed operations: no constructor from the default
//          kairn::Interval<R, 2> (kairn::upward::from_interval<K> in a Scope), the conversions from
//          and to one limb, four limbs and another K explicit, no operation of an interval of K limbs
//          with one of one or four limbs, of another K, or with a default interval
//   26-36  against a copy of the headers in which every generic kernel is marked unverified
//          (../upward/reject_fixture.cmake with UPWARD_HEADER upward_generic.hpp): the sum, the
//          difference, the product, the sum and the product with a number, t - x, the negation, the
//          square, the width, the radius and a function on arrays, written without kairn::unverified;
//          the control marks an operand
//   37     against a copy in which only upward_add_num_k is unverified: x + t must not compile
//          through the interval of t (Interval(R) is implicit, upward_add_k proved); the control marks
//          x, and writes every other operation without the marker
//   38-40  the two formats do not mix: no operation of Interval<R, K> with Interval<Q, K>, no
//          conversion from one to the other, no function on arrays that writes a view of R from views
//          of Q; the control uses R alone
#if KAIRN_TEST_CASE == 15
#define KAIRN_UPWARD_MAX_LIMBS 3000
#endif
#if KAIRN_TEST_CASE == 13 && !defined(KAIRN_TEST_CONTROL)
#include <kairn/upward4.hpp>
#else
#include <kairn/upward_k.hpp>
#endif

#include <array>

// The operand of the cases against the unverified copy: marked in the control only.
#if defined(KAIRN_TEST_CONTROL)
#define MARKED_K(x) kairn::unverified(x)
#else
#define MARKED_K(x) (x)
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
#if KAIRN_TEST_CASE != 13 && KAIRN_TEST_CASE != 14 && KAIRN_TEST_CASE != 15
    using UK = kairn::upward::Interval<R, 3>;
    using U5 = kairn::upward::Interval<R, 5>;
    using U4 = kairn::upward::Interval<R, 4>;
    using U1 = kairn::upward::Interval<R>;
    using D = kairn::Interval<R, 2>;
    using CV = kairn::upward::View<const R, 3>;
    using V = kairn::upward::View<R, 3>;
    using kairn::unverified;
    const R s = static_cast<R>(sink);
    const D d(unverified(s), R(2));
    kairn::upward::Scope up;
    const UK x(unverified(s), R(2)), y(unverified(R(1)), R(3));
    const U5 x5(unverified(s), R(2));
    const U4 f(unverified(s), R(2));
    const U1 o(unverified(s), R(2));
    R xa[6][2] = {{2, 3}, {-1, -2}, {}, {}, {}, {}}, za[6][2] = {};
    const CV xv(std::array<const R*, 3>{xa[0], xa[2], xa[4]}, std::array<const R*, 3>{xa[1], xa[3], xa[5]}, 2);
    const V zv(std::array<R*, 3>{za[0], za[2], za[4]}, std::array<R*, 3>{za[1], za[3], za[5]}, 2);
    const kairn::upward::Interval<Q, 3> q(unverified(Q(1)), Q(2));
    Q qa[6][2] = {{2, 3}, {-1, -2}, {}, {}, {}, {}};
    const kairn::upward::View<const Q, 3> qv(std::array<const Q*, 3>{qa[0], qa[2], qa[4]},
                                             std::array<const Q*, 3>{qa[1], qa[3], qa[5]}, 2);
    auto keep = [](const UK& z) { sink = unverified(z).upper(); };
    keep(x);
    keep(y);
    sink = unverified(o).upper() + unverified(f).upper() + unverified(x5).upper() + d.upper().limb[0] + xv.u[0][0] +
           zv.u[0][0] + unverified(q).upper() + qv.u[0][0];
#endif
#if KAIRN_TEST_CASE == 1
#if defined(KAIRN_TEST_CONTROL)
    keep(unverified(x) * y);
#else
    x / y;
#endif
#elif KAIRN_TEST_CASE == 2
    UK z = x;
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
    sink = unverified(unverified(x) - R(1.5)).contains_zero();
#else
    kairn::upward::member(R(1.5), x);
#endif
#elif KAIRN_TEST_CASE == 7
#if defined(KAIRN_TEST_CONTROL)
    keep(UK(unverified(unverified(x).lower()), unverified(y).upper()));
#else
    x.hull(y);
#endif
#elif KAIRN_TEST_CASE == 8
#if defined(KAIRN_TEST_CONTROL)
    sink = unverified(unverified(x) - R(1.5)).contains_zero();
#else
    x.contains(R(1.5));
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
    kairn::upward::add(zv, unverified(xv), R(1));
#endif
#elif KAIRN_TEST_CASE == 13
    kairn::upward::Interval<R, 3> z;
    sink = kairn::unverified(z).upper();
#elif KAIRN_TEST_CASE == 14
#if defined(KAIRN_TEST_CONTROL)
    kairn::upward::Interval<R, 16> z;
#else
    kairn::upward::Interval<R, 17> z;
#endif
    sink = kairn::unverified(z).upper();
#elif KAIRN_TEST_CASE == 15
#if defined(KAIRN_TEST_CONTROL)
    static kairn::upward::Interval<float, 2049> z;
#else
    static kairn::upward::Interval<float, 2050> z;
#endif
    sink = kairn::unverified(z).upper();
#elif KAIRN_TEST_CASE == 16
#if defined(KAIRN_TEST_CONTROL)
    const UK z = kairn::upward::from_interval<3>(unverified(d));
#else
    const UK z(d);
#endif
    keep(z);
#elif KAIRN_TEST_CASE == 17
#if defined(KAIRN_TEST_CONTROL)
    const UK z(o);
#else
    const UK z = o;
#endif
    keep(z);
#elif KAIRN_TEST_CASE == 18
#if defined(KAIRN_TEST_CONTROL)
    const U1 z(x);
#else
    const U1 z = x;
#endif
    sink = unverified(z).upper();
#elif KAIRN_TEST_CASE == 19
#if defined(KAIRN_TEST_CONTROL)
    const UK z(f);
#else
    const UK z = f;
#endif
    keep(z);
#elif KAIRN_TEST_CASE == 20
#if defined(KAIRN_TEST_CONTROL)
    const U4 z(x);
#else
    const U4 z = x;
#endif
    sink = unverified(z).upper();
#elif KAIRN_TEST_CASE == 21
#if defined(KAIRN_TEST_CONTROL)
    const U5 z(x);
#else
    const U5 z = x;
#endif
    sink = unverified(z).upper();
#elif KAIRN_TEST_CASE == 22
#if defined(KAIRN_TEST_CONTROL)
    keep(unverified(x) + UK(o));
#else
    keep(x + o);
#endif
#elif KAIRN_TEST_CASE == 23
#if defined(KAIRN_TEST_CONTROL)
    keep(unverified(x) + UK(f));
#else
    keep(x + f);
#endif
#elif KAIRN_TEST_CASE == 24
#if defined(KAIRN_TEST_CONTROL)
    keep(unverified(x) + UK(x5));
#else
    keep(x + x5);
#endif
#elif KAIRN_TEST_CASE == 25
#if defined(KAIRN_TEST_CONTROL)
    keep(unverified(x) + kairn::upward::from_interval<3>(unverified(d)));
#else
    keep(x + d);
#endif
// Against the copy with every generic kernel unverified: each operation without the marker.
#elif KAIRN_TEST_CASE == 26
    keep(MARKED_K(x) + y);
#elif KAIRN_TEST_CASE == 27
    keep(MARKED_K(x) - y);
#elif KAIRN_TEST_CASE == 28
    keep(MARKED_K(x) * y);
#elif KAIRN_TEST_CASE == 29
    keep(MARKED_K(x) + R(1));
#elif KAIRN_TEST_CASE == 30
    keep(MARKED_K(x) * R(2));
#elif KAIRN_TEST_CASE == 31
    keep(R(1) - MARKED_K(x));
#elif KAIRN_TEST_CASE == 32
    keep(-MARKED_K(x));
#elif KAIRN_TEST_CASE == 33
    keep(kairn::upward::sqr(MARKED_K(x)));
#elif KAIRN_TEST_CASE == 34
    sink = kairn::upward::width(MARKED_K(x));
#elif KAIRN_TEST_CASE == 35
    sink = kairn::upward::radius(MARKED_K(x));
#elif KAIRN_TEST_CASE == 36
    kairn::upward::add(zv, MARKED_K(xv), xv);
#elif KAIRN_TEST_CASE == 37
#if defined(KAIRN_TEST_CONTROL)
    keep(unverified(x) + R(1));
    keep(x + y);
    keep(x - y);
    keep(x * y);
    keep(x * R(2));
    keep(-x);
    keep(kairn::upward::sqr(x));
    sink = kairn::upward::width(x) + kairn::upward::radius(x);
    kairn::upward::add(zv, xv, xv);
#else
    keep(x + R(1));
#endif
#elif KAIRN_TEST_CASE == 38
#if defined(KAIRN_TEST_CONTROL)
    keep(unverified(x) + y);
#else
    keep(unverified(x) + q);
#endif
#elif KAIRN_TEST_CASE == 39
#if defined(KAIRN_TEST_CONTROL)
    const UK z(x5);
#else
    const UK z(q);
#endif
    keep(z);
#elif KAIRN_TEST_CASE == 40
#if defined(KAIRN_TEST_CONTROL)
    kairn::upward::add(zv, unverified(xv), xv);
#else
    kairn::upward::add(zv, unverified(qv), qv);
#endif
#else
#error "unknown KAIRN_TEST_CASE"
#endif
    return 0;
}
