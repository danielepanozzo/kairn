// Every public operation of Kairn once, for float and double limbs, so that every function of the
// headers that a program can reach is compiled: tests/api/shadow.py compiles this file with the
// strictest warnings each compiler has about a declaration that hides another, as errors.
//
// With KAIRN_TEST_GLOBALS defined, shadow_globals.hpp, which shadow.py writes, is included first:
// a global variable for each name of a parameter or a local variable of Kairn's headers, as a
// program may have. This file's own names all start with use_, which shadow.py checks no name of
// Kairn's starts with, so that none of them hides a global of shadow_globals.hpp.
//
// kairn/upward.hpp, the round-up interval, is included too, with KAIRN_UPWARD_OPTIONS_UNCHECKED:
// it requires the rounding mode upward set by kairn::upward::Scope and the options of
// docs/concepts/upward.md (GCC and Clang -frounding-math, MSVC /fp:strict), and this file only
// goes through the front end, so its guard has nothing to protect here. kairn/upward2.hpp, the
// round-up interval of two limbs, is included where it compiles: not with MSVC, which it refuses, nor
// with clang-cl, with which it is not tested, and on x86 only with FMA (shadow.py passes the options
// of kairn::fma).
#if defined(KAIRN_TEST_GLOBALS)
#include "shadow_globals.hpp"
#endif
#define KAIRN_CHECKS 1
#include <kairn/batch.hpp>
#include <kairn/kairn.hpp>
#include <kairn/packed.hpp>
#include <kairn/soa.hpp>
#include <kairn/ball_vector.hpp>
#define KAIRN_UPWARD_OPTIONS_UNCHECKED
#include <kairn/upward.hpp>
#if !defined(_MSC_VER) && (KAIRN_UPWARD_FORM != KAIRN_UPWARD_FORM_SSE2 || defined(__FMA__))
#define KAIRN_TEST_UPWARD2 1
#include <kairn/upward2.hpp>
#endif

namespace use_test {

template <class UseT>
double use_every_operation(UseT use_a, UseT use_b) {
    using E1 = kairn::Expansion<UseT, 1>;
    using E2 = kairn::Expansion<UseT, 2>;
    using B1 = kairn::Ball<UseT, 1>;
    using B2 = kairn::Ball<UseT, 2>;
    using kairn::unverified;
    double use_sum = 0;
    auto use_add = [&use_sum](auto use_v) { use_sum += double(use_v); };

    // One limb: the constructors, the operators, the named functions and kairn::finite::.
    const UseT use_l1[1] = {use_a};
    E1 use_p = E1(use_a), use_q(use_b), use_r = E1::from_limbs(use_l1), use_s = E1::from_limbs_unchecked(use_l1);
    use_add((use_p + use_q).limb[0] + (use_p - use_q).limb[0] + (use_p * use_q).limb[0] + (-use_p).limb[0]);
    use_add((use_p + use_a).limb[0] + (use_a - use_p).limb[0] + (use_p * use_a).limb[0]);
    use_r += use_q;
    use_r -= use_q;
    use_r *= use_q;
    use_s += use_a;
    use_add(use_r.limb[0] + use_s.limb[0]);
    use_add((use_p < use_q) + (use_p > use_q) + (use_p <= use_q) + (use_p >= use_q) + (use_p == use_q) +
            (use_p != use_q));
    use_add(kairn::abs(use_p).limb[0] + kairn::add_fast(use_p, use_q).limb[0] + kairn::ldexp(use_p, 3).limb[0] +
            kairn::half(use_p).limb[0]);
    use_add(kairn::to_nearest(use_p) + kairn::to_down(use_p) + kairn::to_up(use_p) + kairn::abs_upper(use_p));
    use_add(kairn::sign(use_p) + kairn::isfinite(use_p) + kairn::is_normalized(use_p));
    use_add(kairn::finite::add(use_p, use_q).limb[0] + kairn::finite::add(use_p, use_a).limb[0] +
            kairn::finite::add(use_a, use_p).limb[0] + kairn::finite::sub(use_p, use_q).limb[0] +
            kairn::finite::sub(use_p, use_a).limb[0] + kairn::finite::sub(use_a, use_p).limb[0] +
            kairn::finite::mul(use_p, use_q).limb[0] + kairn::finite::mul(use_p, use_a).limb[0] +
            kairn::finite::mul(use_a, use_p).limb[0] + kairn::finite::add_fast(use_p, use_q).limb[0] +
            kairn::finite::ldexp(use_p, -2).limb[0]);
    // The marked forms.
    use_add((unverified(use_p) + use_q).limb[0] + (use_p - unverified(use_q)).limb[0] +
            (unverified(use_p) * use_a).limb[0] + (-unverified(use_p)).limb[0]);
    use_r += unverified(use_q);
    use_r -= unverified(use_a);
    use_r *= unverified(use_q);
    use_add((unverified(use_p) < use_q) + (unverified(use_p) > use_q) + (unverified(use_p) <= use_q) +
            (unverified(use_p) >= use_q) + (unverified(use_p) == use_q) + (unverified(use_p) != use_q));
    use_add(kairn::abs(unverified(use_p)).limb[0] + kairn::add_fast(unverified(use_p), use_q).limb[0] +
            kairn::ldexp(unverified(use_p), 1).limb[0] + kairn::half(unverified(use_p)).limb[0]);
    use_add(kairn::to_nearest(unverified(use_p)) + kairn::to_down(unverified(use_p)) +
            kairn::to_up(unverified(use_p)) + kairn::abs_upper(unverified(use_p)));
    use_add(kairn::finite::add(unverified(use_p), use_q).limb[0] + kairn::finite::sub(use_p, unverified(use_a)).limb[0] +
            kairn::finite::mul(unverified(use_p), use_q).limb[0] +
            kairn::finite::add_fast(unverified(use_p), use_q).limb[0] + kairn::finite::ldexp(unverified(use_p), 1).limb[0]);

    // Two limbs: every form of every operator, with a two-limb, a one-limb and a limb operand.
    const UseT use_l2[2] = {use_a, UseT(0)};
    E2 use_x = E2(use_a), use_y(use_q), use_z = E2::from_limbs(use_l2), use_w = E2::from_limbs_unchecked(use_l2);
    E2 use_m(unverified(use_b)), use_n(unverified(use_p));
    use_add((use_x + use_y).limb[1] + (use_x + use_a).limb[1] + (use_a + use_x).limb[1] + (use_x + use_p).limb[1] +
            (use_p + use_x).limb[1]);
    use_add((use_x - use_y).limb[1] + (use_x - use_a).limb[1] + (use_a - use_x).limb[1] + (use_x - use_p).limb[1] +
            (use_p - use_x).limb[1]);
    use_add((use_x * use_y).limb[1] + (use_x * use_a).limb[1] + (use_a * use_x).limb[1] + (use_x * use_p).limb[1] +
            (use_p * use_x).limb[1] + (-use_x).limb[1]);
    use_z += use_y;
    use_z += use_a;
    use_z += use_p;
    use_z -= use_y;
    use_z -= use_a;
    use_z -= use_p;
    use_z *= use_y;
    use_z *= use_a;
    use_z *= use_p;
    use_add((use_x / use_y).limb[1] + (use_x / use_a).limb[1] + (use_a / use_x).limb[1] + (use_x / use_p).limb[1] +
            (use_p / use_x).limb[1] + kairn::recip(use_x).limb[1] + kairn::sqrt(use_x).limb[1] + sqrt(use_y).limb[1]);
    use_z /= use_y;
    use_z /= use_a;
    use_z /= use_p;
    use_add(use_z.limb[1] + use_w.limb[1] + use_m.limb[1] + use_n.limb[1]);
    use_add((use_x < use_y) + (use_x > use_y) + (use_x <= use_y) + (use_x >= use_y) + (use_x == use_y) +
            (use_x != use_y));
    use_add((use_x < use_a) + (use_x > use_a) + (use_x <= use_a) + (use_x >= use_a) + (use_x == use_a) +
            (use_x != use_a));
    use_add((use_a < use_x) + (use_a > use_x) + (use_a <= use_x) + (use_a >= use_x) + (use_a == use_x) +
            (use_a != use_x));
    use_add((use_x < use_p) + (use_x > use_p) + (use_x <= use_p) + (use_x >= use_p) + (use_x == use_p) +
            (use_x != use_p));
    use_add((use_p < use_x) + (use_p > use_x) + (use_p <= use_x) + (use_p >= use_x) + (use_p == use_x) +
            (use_p != use_x));
    use_add(kairn::abs(use_x).limb[1] + kairn::add_fast(use_x, use_y).limb[1] + kairn::ldexp(use_x, 3).limb[1] +
            kairn::ldexp(use_x, 3000).limb[0] + kairn::ldexp(use_x, -3000).limb[0] + kairn::half(use_x).limb[1]);
    use_add(kairn::to_nearest(use_x) + kairn::to_down(use_x) + kairn::to_up(use_x) + kairn::abs_upper(use_x) +
            E1(use_x).limb[0] + E1(unverified(use_x)).limb[0]);
    use_add(kairn::sign(use_x) + kairn::isfinite(use_x) + kairn::is_normalized(use_x));
    use_add(kairn::finite::add(use_x, use_y).limb[1] + kairn::finite::add(use_x, use_a).limb[1] +
            kairn::finite::add(use_a, use_x).limb[1] + kairn::finite::add(use_x, use_p).limb[1] +
            kairn::finite::add(use_p, use_x).limb[1]);
    use_add(kairn::finite::sub(use_x, use_y).limb[1] + kairn::finite::sub(use_x, use_a).limb[1] +
            kairn::finite::sub(use_a, use_x).limb[1] + kairn::finite::sub(use_x, use_p).limb[1] +
            kairn::finite::sub(use_p, use_x).limb[1]);
    use_add(kairn::finite::mul(use_x, use_y).limb[1] + kairn::finite::mul(use_x, use_a).limb[1] +
            kairn::finite::mul(use_a, use_x).limb[1] + kairn::finite::mul(use_x, use_p).limb[1] +
            kairn::finite::mul(use_p, use_x).limb[1]);
    use_add(kairn::finite::div(use_x, use_y).limb[1] + kairn::finite::div(use_x, use_a).limb[1] +
            kairn::finite::div(use_a, use_x).limb[1] + kairn::finite::div(use_x, use_p).limb[1] +
            kairn::finite::div(use_p, use_x).limb[1] + kairn::finite::recip(use_x).limb[1] +
            kairn::finite::sqrt(use_x).limb[1]);
    use_add(kairn::finite::add_fast(use_x, use_y).limb[1] + kairn::finite::ldexp(use_x, 3000).limb[0] +
            kairn::finite::ldexp(use_x, -3000).limb[0]);
    // The marked forms.
    use_add((unverified(use_x) + use_y).limb[1] + (use_x - unverified(use_a)).limb[1] +
            (unverified(use_a) * use_x).limb[1] + (use_p + unverified(use_x)).limb[1] + (-unverified(use_x)).limb[1]);
    use_z += unverified(use_y);
    use_z -= unverified(use_a);
    use_z *= unverified(use_p);
    use_z /= unverified(use_y);
    use_add((unverified(use_x) / use_y).limb[1] + (use_a / unverified(use_x)).limb[1] + (use_x / unverified(use_p)).limb[1] +
            kairn::recip(unverified(use_x)).limb[1] + kairn::sqrt(unverified(use_x)).limb[1]);
    use_add(kairn::finite::div(unverified(use_x), use_y).limb[1] + kairn::finite::recip(unverified(use_x)).limb[1] +
            kairn::finite::sqrt(unverified(use_x)).limb[1]);
    use_add((unverified(use_x) < use_y) + (use_x > unverified(use_a)) + (unverified(use_a) <= use_x) +
            (use_x >= unverified(use_p)) + (unverified(use_x) == use_y) + (unverified(use_x) != use_a));
    use_add(kairn::abs(unverified(use_x)).limb[1] + kairn::add_fast(unverified(use_x), use_y).limb[1] +
            kairn::ldexp(unverified(use_x), 1).limb[1] + kairn::half(unverified(use_x)).limb[1]);
    use_add(kairn::to_nearest(unverified(use_x)) + kairn::to_down(unverified(use_x)) +
            kairn::to_up(unverified(use_x)) + kairn::abs_upper(unverified(use_x)));
    use_add(kairn::finite::add(unverified(use_x), use_y).limb[1] + kairn::finite::sub(unverified(use_a), use_x).limb[1] +
            kairn::finite::mul(use_x, unverified(use_p)).limb[1] +
            kairn::finite::add_fast(unverified(use_x), use_y).limb[1] + kairn::finite::ldexp(unverified(use_x), 1).limb[1]);

    // Balls of one and two limbs: the constructors, the three states, every form of every operator.
    const UseT use_rad = UseT(0.25);
    B1 use_b1 = B1(use_p, use_rad), use_c1(use_a), use_d1(use_p), use_e1(unverified(use_a)), use_f1(unverified(use_p));
    B1 use_g1(unverified(use_p), use_rad), use_h1 = B1::empty(), use_i1 = B1::whole(), use_j1;
    B2 use_b2 = B2(use_x, use_rad), use_c2(use_a), use_d2(use_x), use_e2(unverified(use_a)), use_f2(unverified(use_x));
    B2 use_g2(unverified(use_x), use_rad), use_h2 = B2::empty(), use_i2 = B2::whole(), use_j2;
    use_add(use_b1.radius() + use_c1.center().limb[0] + use_d1.radius() + use_e1.radius() + use_f1.radius() +
            use_g1.radius() + use_h1.is_empty() + use_i1.is_whole() + use_j1.is_finite());
    use_add(use_b2.radius() + use_c2.center().limb[1] + use_d2.radius() + use_e2.radius() + use_f2.radius() +
            use_g2.radius() + use_h2.is_empty() + use_i2.is_whole() + use_j2.is_finite());
    use_add((use_b1 + use_c1).radius() + (use_b1 + use_a).radius() + (use_a + use_b1).radius() +
            (use_b1 + use_p).radius() + (use_p + use_b1).radius());
    use_add((use_b1 - use_c1).radius() + (use_b1 - use_a).radius() + (use_a - use_b1).radius() +
            (use_b1 - use_p).radius() + (use_p - use_b1).radius());
    use_add((use_b1 * use_c1).radius() + (use_b1 * use_a).radius() + (use_a * use_b1).radius() +
            (use_b1 * use_p).radius() + (use_p * use_b1).radius() + (-use_b1).radius());
    use_add((use_b2 + use_c2).radius() + (use_b2 + use_a).radius() + (use_a + use_b2).radius() +
            (use_b2 + use_x).radius() + (use_x + use_b2).radius());
    use_add((use_b2 - use_c2).radius() + (use_b2 - use_a).radius() + (use_a - use_b2).radius() +
            (use_b2 - use_x).radius() + (use_x - use_b2).radius());
    use_add((use_b2 * use_c2).radius() + (use_b2 * use_a).radius() + (use_a * use_b2).radius() +
            (use_b2 * use_x).radius() + (use_x * use_b2).radius() + (-use_b2).radius());
    use_j1 += use_b1;
    use_j1 += use_a;
    use_j1 += use_p;
    use_j1 -= use_b1;
    use_j1 -= use_a;
    use_j1 -= use_p;
    use_j1 *= use_b1;
    use_j1 *= use_a;
    use_j2 += use_b2;
    use_j2 += use_a;
    use_j2 += use_x;
    use_j2 -= use_b2;
    use_j2 -= use_a;
    use_j2 -= use_x;
    use_j2 *= use_b2;
    use_j2 *= use_a;
    use_add(use_j1.radius() + use_j2.radius());
    // The marked forms.
    use_add((unverified(use_b1) + use_c1).radius() + (use_b1 - unverified(use_a)).radius() +
            (unverified(use_p) * use_b1).radius() + (-unverified(use_b1)).radius());
    use_add((unverified(use_b2) + use_c2).radius() + (use_b2 - unverified(use_x)).radius() +
            (unverified(use_a) * use_b2).radius() + (-unverified(use_b2)).radius());
    use_j1 += unverified(use_b1);
    use_j1 -= unverified(use_a);
    use_j1 *= unverified(use_b1);
    use_j2 += unverified(use_x);
    use_j2 -= unverified(use_b2);
    use_j2 *= unverified(use_a);
    use_add(use_j1.radius() + use_j2.radius());
    // The scaling by a power of two, the sign predicates and the ball of a constant.
    use_add(kairn::ldexp(use_b1, 3).radius() + kairn::ldexp(use_b2, -3000).radius() + kairn::half(use_b1).radius() +
            kairn::half(use_b2).radius() + kairn::ldexp(unverified(use_b2), 2).radius() +
            kairn::half(unverified(use_b1)).radius());
    use_add(use_b1.certainly_positive() + use_b1.certainly_negative() + use_b1.certainly_zero() +
            use_b2.certainly_positive() + use_b2.certainly_negative() + use_b2.certainly_zero());
    const B1 use_k1(kairn::rational<E1>(1, 3));
    const B2 use_k2(kairn::integer<E2>(7));
    use_add(use_k1.radius() + use_k2.center().limb[0]);

    // Intervals of one and two limbs: the constructors, the states, every operator and function,
    // with and without the marker; and the functions of a Ball of the interface the two share.
    using I1 = kairn::Interval<UseT, 1>;
    using I2 = kairn::Interval<UseT, 2>;
    const I1 use_v1(use_a, use_a + 1), use_v1p(use_a), use_v1e{E1(use_b), E1(use_a)}, use_v1m(unverified(use_b), use_a);
    const I2 use_v2(use_x, use_x + UseT(1)), use_v2p(use_a), use_v2t(use_b, use_a), use_v2m(unverified(use_x), use_x);
    use_add((use_v1 + use_v1p).lower().limb[0] + (use_v1 - use_v1e).upper().limb[0] + (use_v1 * use_v1m).lower().limb[0] +
            (-use_v1).upper().limb[0] + (unverified(use_v1) + use_v1).lower().limb[0] + (-unverified(use_v1)).lower().limb[0]);
    use_add((use_v2 + use_v2p).lower().limb[1] + (use_v2 - use_v2t).upper().limb[1] + (use_v2 * use_v2m).lower().limb[1] +
            (-use_v2).upper().limb[1] + (use_v2 * unverified(use_v2)).lower().limb[1]);
    I1 use_v1a = use_v1;
    use_v1a += use_v1p;
    use_v1a -= unverified(use_v1p);
    use_v1a *= use_v1e;
    I2 use_v2a = use_v2;
    use_v2a += unverified(use_v2p);
    use_v2a -= use_v2p;
    use_v2a *= use_v2t;
    use_add(use_v1a.lower().limb[0] + use_v2a.upper().limb[1] + I1::empty().lower().limb[0] + I2::whole().upper().limb[1] +
            I1().lower().limb[0]);
    use_add(use_v1.hull(use_v1e).lower().limb[0] + use_v1.intersection(unverified(use_v1e)).upper().limb[0] +
            use_v2.hull(unverified(use_v2t)).lower().limb[1] + use_v2.intersection(use_v2t).upper().limb[1]);
    const kairn::Split<I1> use_halves = use_v1.split();
    use_add(use_v1.midpoint().limb[0] + use_v1.radius() + use_halves.left.upper().limb[0] + use_halves.right.lower().limb[0] +
            use_v1.template lower_as<UseT>() + use_v2.template upper_as<UseT>() + use_v2.template lower_as<UseT>());
    const B1 use_ib(use_v1), use_ibm(unverified(use_v1)), use_nb(use_b2), use_nbm(unverified(use_b2));
    const I1 use_bi(use_b1), use_bim(unverified(use_b1));
    const B2 use_fi = B2::from_interval(use_a, use_a + 1), use_fim = B2::from_interval(unverified(use_b), use_a);
    use_add(use_ib.radius() + use_ibm.radius() + use_nb.radius() + use_nbm.radius() + use_bi.lower().limb[0] +
            use_bim.upper().limb[0] + use_fi.radius() + use_fim.center().limb[1]);
    use_add(use_b1.template lower_as<UseT>() + use_b1.template upper_as<UseT>() + use_b1.lower().limb[0] +
            use_b1.upper().limb[0] + use_b2.template lower_as<UseT>() + use_b2.template upper_as<UseT>() +
            use_b2.midpoint().limb[0] + use_b1.midpoint().limb[0]);

    // The enclosure interface of stage B2 (headers-pred): the predicates, the member and subset
    // tests, the three-valued comparisons and the relations of IEEE 1788, of both types and both
    // numbers of limbs, with and without the marker; the set operations of a ball; the midpoint,
    // radius, split and conversions of two limbs.
    use_add(use_v1.is_empty() + use_v1.is_whole() + use_v2.is_empty() + use_v2.is_whole() + use_v1.certainly_positive() +
            use_v1.certainly_negative() + use_v1.certainly_zero() + use_v2.certainly_positive() +
            use_v2.certainly_negative() + use_v2.certainly_zero());
    use_add(use_v1.contains(use_a) + use_v1.contains(E1(use_a)) + use_v1.contains(unverified(use_a)) +
            use_v1.contains(unverified(E1(use_a))) + use_v1.contains(use_v1e) + use_v1.contains(unverified(use_v1e)) +
            use_v2.contains(use_a) + use_v2.contains(use_x) + use_v2.contains(use_v2t) + use_v2.contains(unverified(use_x)));
    use_add(use_b1.contains(use_a) + use_b1.contains(E1(use_a)) + use_b1.contains(use_b1) +
            use_b1.contains(unverified(use_b1)) + use_b2.contains(use_a) + use_b2.contains(use_x) +
            use_b2.contains(use_b2) + use_b2.contains(unverified(use_a)));
    use_add(int(kairn::member(use_a, use_v1)) + int(kairn::member(use_x, use_v2)) + int(kairn::member(use_a, use_b1)) +
            int(kairn::member(use_x, use_b2)) + int(kairn::member(unverified(use_a), use_b2)) +
            int(kairn::member(E1(use_a), unverified(use_v1))));
    use_add(int(kairn::less(use_v1, use_v1e)) + int(kairn::less_equal(use_v2, use_v2t)) +
            int(kairn::equal(use_v1, unverified(use_v1e))) + int(kairn::greater(use_v2, use_v2t)) +
            int(kairn::greater_equal(unverified(use_v1), use_v1e)) + int(kairn::not_equal(use_v2, use_v2t)));
    use_add(int(kairn::less(use_b1, use_k1)) + int(kairn::less_equal(use_b2, use_k2)) +
            int(kairn::equal(use_b1, unverified(use_k1))) + int(kairn::greater(use_b2, use_k2)) +
            int(kairn::greater_equal(use_b1, use_k1)) + int(kairn::not_equal(unverified(use_b2), use_k2)));
    use_add(kairn::certainly(kairn::less(use_v1, use_v1)) + kairn::possibly(kairn::equal(use_b2, use_b2)));
    use_add(kairn::ieee1788::equal(use_v1, use_v1e) + kairn::ieee1788::subset(use_v2, use_v2t) +
            kairn::ieee1788::interior(use_v1, unverified(use_v1e)) + kairn::ieee1788::disjoint(unverified(use_v2), use_v2t));
    const kairn::Split<B1> use_bs1 = use_b1.split();
    const kairn::Split<B2> use_bs2 = use_b2.split();
    use_add(use_b1.hull(use_k1).radius() + use_b1.intersection(unverified(use_k1)).radius() +
            use_b2.hull(unverified(use_k2)).radius() + use_b2.intersection(use_k2).radius() + use_bs1.left.radius() +
            use_bs2.right.radius() + use_b1.mid_rad().radius + use_b2.mid_rad().midpoint.limb[1]);
    const kairn::MidRad<UseT, 2> use_mr2 = use_v2.mid_rad();
    const kairn::Split<I2> use_halves2 = use_v2.split();
    use_add(use_v2.midpoint().limb[1] + use_v2.radius() + use_mr2.radius + use_v1.mid_rad().radius +
            use_halves2.left.upper().limb[0]);
    const B2 use_ib2(use_v2), use_ib2m(unverified(use_v2));
    const I2 use_bi2(use_b2), use_bi2m(unverified(use_b2));
    const B1 use_fi1 = B1::from_interval(use_a, use_a + 1), use_fi1m = B1::from_interval(unverified(use_b), use_a);
    use_add(use_ib2.radius() + use_ib2m.radius() + use_bi2.lower().limb[1] + use_bi2m.upper().limb[0] +
            use_b2.lower().limb[0] + use_b2.upper().limb[1] + use_fi1.radius() + use_fi1m.center().limb[0]);

    // The building blocks on T, each with and without the marker, and the conversion of a sum.
    const kairn::SumAndError<UseT> use_sum2 = kairn::two_sum(use_a, use_b);
    const auto [use_fs, use_fe] = kairn::fast_two_sum(use_a, use_b);
    const kairn::ProductAndError<UseT> use_prod = kairn::two_prod(use_a, use_b);
    use_add(use_sum2.sum + use_sum2.error + use_fs + use_fe + use_prod.product + use_prod.error +
            E2(use_sum2).limb[1]);
    use_add(kairn::next_up(use_a) + kairn::next_down(use_a) + kairn::radd(use_a, use_b) + kairn::rmul(use_a, use_b) +
            kairn::add_down(use_a, use_b) + kairn::add_up(use_a, use_b) + kairn::sub_down(use_a, use_b) +
            kairn::sub_up(use_a, use_b) + kairn::mul_down(use_a, use_b) + kairn::mul_up(use_a, use_b));
    use_add(kairn::two_sum(unverified(use_a), use_b).sum + kairn::fast_two_sum(use_a, unverified(use_b)).sum +
            kairn::two_prod(unverified(use_a), use_b).error + kairn::next_up(unverified(use_a)) +
            kairn::next_down(unverified(use_a)) + kairn::radd(unverified(use_a), use_b) +
            kairn::rmul(use_a, unverified(use_b)) + kairn::add_down(unverified(use_a), use_b) +
            kairn::add_up(unverified(use_a), use_b) + kairn::sub_down(unverified(use_a), use_b) +
            kairn::sub_up(unverified(use_a), use_b) + kairn::mul_down(unverified(use_a), use_b) +
            kairn::mul_up(unverified(use_a), use_b));

    // The traits, and the markers of a limb.
    using TE1 = kairn::traits<E1>;
    using TE2 = kairn::traits<E2>;
    using TT = kairn::traits<UseT>;
    use_add(TE1::limbs + TE2::precision + TT::precision + TE2::add.verified + TE2::add_limb.verified +
            TE2::add_fast.verified + TE2::sub.verified + TE2::sub_limb.verified + TE2::mul.verified +
            TE2::mul_limb.verified + TE2::ldexp.verified + TE1::mul.verified);
    use_add(UseT(unverified(use_a)));

    // Packed (kairn/packed.hpp) and the containers (kairn/soa.hpp): every operation once.
    {
        using P1 = kairn::Packed<UseT, 1>;
        using P2 = kairn::Packed<UseT, 2>;
        constexpr int use_lanes = P2::lanes;
        UseT use_h[2 * use_lanes] = {}, use_k[2 * use_lanes] = {};
        for (int use_i = 0; use_i < 2 * use_lanes; ++use_i) use_h[use_i] = use_a + UseT(use_i);
        P2 use_px = P2::load(use_h, use_k), use_py = P2::load_unchecked(use_h, use_k);
        P2 use_pz = P2::load_partial(use_h, use_k, use_lanes - 1, use_x);
        const P1 use_pa = P1::load(use_h), use_pb = P1::load_partial(use_h, 1, use_p), use_pc = P1::load_unchecked(use_k);
        use_px = P2::from_limbs(use_px.limb[0], use_px.limb[1]) + P2::from_limbs_unchecked(use_py.limb[0], use_py.limb[1]);
        use_pz = use_px + use_py + use_pa + (use_pa + use_px) - use_py - use_pa + (use_pa - use_px) * use_py * use_pa;
        use_pz += use_py;
        use_pz += use_pa;
        use_pz -= use_py;
        use_pz -= use_pa;
        use_pz *= use_py;
        use_pz *= use_pa;
        use_pz /= use_py;
        use_pz /= use_pa;
        use_pz = (use_pz / use_py) + (use_pz / use_pa) + (use_pa / use_pz) + kairn::recip(use_pz) + kairn::sqrt(use_px) +
                 sqrt(use_py) + kairn::finite::div(use_px, use_py) + kairn::finite::div(use_px, use_pa) +
                 kairn::finite::div(use_pa, use_px) + kairn::finite::recip(use_px) + kairn::finite::sqrt(use_px);
        use_pz = (use_pa * use_pz) + (-use_pz) + kairn::abs(use_pz) + kairn::add_fast(use_pz, use_px) +
                 kairn::ldexp(use_pz, 3) + kairn::half(use_pz) + P2(use_pa) + P2::broadcast(use_x);
        use_pz = kairn::finite::add(use_px, use_py) + kairn::finite::add(use_px, use_pa) +
                 kairn::finite::add(use_pa, use_px) + kairn::finite::sub(use_px, use_py) +
                 kairn::finite::sub(use_px, use_pa) + kairn::finite::sub(use_pa, use_px) +
                 kairn::finite::mul(use_px, use_py) + kairn::finite::mul(use_px, use_pa) +
                 kairn::finite::mul(use_pa, use_px) + kairn::finite::add_fast(use_px, use_py) +
                 kairn::finite::ldexp(use_px, -2) + use_pz;
        P1 use_pq = -use_pa;
        use_pq = -use_pq;
        use_pq = kairn::abs(use_pq);
        use_pq = kairn::to_nearest(use_pq);
        use_pq = kairn::to_down(use_pq);
        use_pq = kairn::to_up(use_pq);
        use_pq = kairn::abs_upper(use_pq);
        use_pq = kairn::select(use_pq < use_pc, use_pq, kairn::to_nearest(use_px));
        use_pq = kairn::select(use_pq < use_pc, kairn::to_down(use_px), kairn::to_up(use_px));
        use_pq = kairn::select(use_pq < use_pc, kairn::abs_upper(use_px), P1(use_px));
        const kairn::PackedMask<UseT> use_mask = (use_px < use_py) | (use_px > use_py) | (use_px <= use_py) |
                                                 (use_px >= use_py) | (use_px == use_py) | (use_px != use_py) |
                                                 (use_px < use_pa) | (use_px > use_pa) | (use_px <= use_pa) |
                                                 (use_px >= use_pa) | (use_px == use_pa) | (use_px != use_pa) |
                                                 (use_pa < use_px) | (use_pa > use_px) | (use_pa <= use_px) |
                                                 (use_pa >= use_px) | (use_pa == use_px) | (use_pa != use_px) |
                                                 (use_pa < use_pb) | (use_pa > use_pb) | (use_pa <= use_pb) |
                                                 (use_pa >= use_pb) | (use_pa == use_pb) | !(use_pa != use_pb);
        use_pz = kairn::select(use_mask & use_mask, use_pz, use_px);
        use_pz.set_lane(0, use_x);
        use_pz.store(use_h, use_k);
        use_pz.store_partial(use_h, use_k, 1);
        use_pq.store(use_h);
        use_pq.store_partial(use_h, 1);
        use_add(use_pz.lane(0).limb[1] + use_pq.lane(0).limb[0] + kairn::any(use_mask) + kairn::all(use_mask) +
                use_mask.lane(0));
        kairn::SoA<UseT, 2> use_soa(std::size_t(2 * use_lanes), use_x), use_copy = use_soa;
        use_copy.resize(std::size_t(2 * use_lanes + 1));
        const kairn::SoAView<UseT, 2> use_view = use_soa;
        const kairn::SoAView<const UseT, 2> use_read = use_view;
        const kairn::SoAView<UseT, 1> use_plain(use_h, std::size_t(2 * use_lanes));
        use_view[0] = use_y;
        use_view[1] = use_view[0];
        use_view.set(2, use_read.get(1));
        use_view.store(0, use_read.load(1));
        use_view.store_partial(1, use_read.load_partial(0, 1, use_x), 1);
        use_plain[0] = E1(use_read.get(0));
        use_copy.swap(use_soa);
        use_add(E2(use_read[1]).limb[0] + use_read.subview(1, 1).get(0).limb[0] + double(use_read.size()) +
                use_plain.get(0).limb[0] + use_copy.get(0).limb[0] + use_soa.limb(0)[0] + use_soa.view().limb(1)[0] +
                E2(use_copy[0]).limb[0] + use_copy.load(0).lane(0).limb[0] + double(use_soa.empty()));
    }

    // The functions on arrays (kairn/batch.hpp) and the bounds as functions of the length, every
    // function once for one and two limbs; the accumulator (kairn/accumulator.hpp), every operation.
    {
        UseT use_arr_h1[4] = {use_a, use_b, use_a, use_b}, use_arr_h2[4] = {use_b, use_a, use_b, use_a};
        UseT use_arr_l1z[4] = {}, use_arr_l2z[4] = {}, use_arr_zh[7] = {}, use_arr_zl[7] = {};
        const kairn::SoAView<const UseT, 1> use_arr_v1(use_arr_h1, 4), use_arr_w1(use_arr_h2, 4);
        const kairn::SoAView<const UseT, 2> use_arr_v2(use_arr_h1, use_arr_l1z, 4), use_arr_w2(use_arr_h2, use_arr_l2z, 4);
        const kairn::SoAView<UseT, 1> use_arr_z1(use_arr_zh, 4);
        const kairn::SoAView<UseT, 2> use_arr_z2(use_arr_zh, use_arr_zl, 4), use_arr_c2(use_arr_zh, use_arr_zl, 7);
        use_add(kairn::sum(use_arr_v1).value.limb[0] + kairn::sum(kairn::sequential, use_arr_v2).value.limb[0] +
                kairn::sum_fast(use_arr_v2).value.limb[1] + kairn::sum_fast(kairn::sequential, use_arr_v1).finite +
                kairn::dot(use_arr_v1, use_arr_w1).value.limb[0] + kairn::dot(kairn::sequential, use_arr_v2, use_arr_w2).value.limb[0] +
                kairn::norm_upper(use_arr_v2).value + kairn::norm_upper(use_arr_v1).finite);
        use_add(kairn::sum_abs(use_arr_v1).value.limb[0] + kairn::sum_abs(kairn::sequential, use_arr_v2).value.limb[1] +
                kairn::sum_square(use_arr_v2).value.limb[0] + kairn::sum_square(kairn::sequential, use_arr_v1).finite);
        use_add(kairn::add(use_arr_v2, use_arr_w2, use_arr_z2) + kairn::sub(use_arr_v1, use_arr_w1, use_arr_z1) +
                kairn::scale(use_arr_v2, use_a, use_arr_z2) + kairn::mul_pow2(use_arr_v1, UseT(0.5), use_arr_z1) +
                kairn::axpy(use_a, use_arr_v1, use_arr_w1, use_arr_z1) + kairn::axpy(use_a, use_arr_v2, use_arr_w2, use_arr_z2) +
                kairn::axpy(E2(use_a), use_arr_v2, use_arr_w2, use_arr_z2) + kairn::conv(use_arr_v2, use_arr_w2, use_arr_c2));
        using use_arr_traits2 = kairn::traits<E2>;
        use_add(kairn::traits<UseT>::sum(4).unit + use_arr_traits2::dot(4).tiny + use_arr_traits2::sum_height(3).unit +
                use_arr_traits2::axpy.unit + use_arr_traits2::axpy_limb.tiny + kairn::traits<UseT>::axpy.unit);
        kairn::Accumulator<UseT, 2> use_arr_acc2, use_arr_other2;
        kairn::Accumulator<UseT, 1> use_arr_acc1;
        use_arr_acc2.add(use_x);
        use_arr_acc2.add(use_a);
        use_arr_acc2.add_product(use_x, use_y);
        use_arr_acc2.add_product(use_a, use_b);
        use_arr_other2.add(use_b);
        use_arr_acc2.merge(use_arr_other2);
        use_arr_acc1.add(use_a);
        use_arr_acc1.add_product(use_a, use_b);
        use_arr_acc1.merge(kairn::Accumulator<UseT, 1>::from_state(E1(use_a), use_a, 1));
        use_add(use_arr_acc2.sum().value.limb[0] + use_arr_acc2.error_bound() + use_arr_acc2.ball().radius() +
                double(use_arr_acc2.count()) + use_arr_acc2.magnitudes() + use_arr_acc2.running_sum().limb[1] +
                use_arr_acc1.error_bound() + use_arr_acc1.ball().center().limb[0] + use_arr_acc1.sum().finite);
    }

    // Ball vectors (kairn/ball_vector.hpp): every function and operator once, of one and two limbs.
    {
        using BV1 = kairn::BallVector<UseT, 1, 3>;
        using BV2 = kairn::BallVector<UseT, 2, 3>;
        const BV1 use_bv_u({use_a, use_b, use_a}, use_b);
        BV2 use_bv_w({use_x, use_y, use_x}, use_b);
        UseT use_bv_c3[3] = {use_a, use_b, use_a}, use_bv_r3 = use_b;
        const kairn::BallVectorView<UseT, 1> use_bv_m(kairn::SoAView<UseT, 1>(use_bv_c3, 3), use_bv_r3);
        const kairn::BallVectorView<const UseT, 1> use_bv_c = use_bv_m;
        BV1 use_bv_v = -use_bv_u + use_bv_u - use_bv_u * use_a;
        use_bv_v += use_bv_u;
        use_bv_v -= use_bv_u;
        use_bv_v *= use_b;
        use_bv_v = kairn::ldexp(use_a * use_bv_v, 3) + kairn::half(use_bv_v) + kairn::axpy(use_a, use_bv_u, use_bv_v);
        use_bv_v = kairn::ldexp(kairn::sequential, use_bv_v, -2000) + kairn::half(kairn::sequential, use_bv_v) +
                kairn::axpy(kairn::sequential, use_b, use_bv_u, use_bv_v) + BV1(use_bv_c) + BV1(use_bv_u.centers(), use_a);
        kairn::neg(use_bv_c, use_bv_m);
        kairn::add(use_bv_u, use_bv_c, use_bv_v);
        kairn::sub(kairn::sequential, use_bv_u, use_bv_v, use_bv_m);
        kairn::scale(use_bv_c, use_a, use_bv_v);
        kairn::ldexp(use_bv_u, -3, use_bv_m);
        kairn::half(kairn::sequential, use_bv_v, use_bv_v);
        kairn::axpy(use_a, use_bv_u, use_bv_c, use_bv_v);
        use_bv_w = -use_bv_w + use_bv_w * use_b;
        const auto use_bv_p = kairn::convolution(use_bv_u, use_bv_v);
        const auto use_bv_q = kairn::convolution(kairn::sequential, use_bv_w, use_bv_w);
        use_add(use_bv_v.radius() + use_bv_m.radius() + use_bv_p.entry(1).radius() + use_bv_q.center(4).limb[1] +
                kairn::norm_upper(use_bv_w) + kairn::norm_upper(kairn::sequential, use_bv_c) +
                double(BV2::whole().is_whole()) + double(use_bv_c.is_finite()) + use_bv_c.limb(0)[1]);
    }

    // Constants from fractions: rational and integer, in constant evaluation and at run time, and
    // the checker.
    constexpr kairn::Constant<E2> use_third = kairn::rational<E2>(1, 3);
    const kairn::Constant<E1> use_int = kairn::integer<E1>(static_cast<long long>(use_a));
    const kairn::Constant<UseT> use_tenth = kairn::rational<UseT>(-1, 10);
    use_add(use_third.value.limb[1] + use_third.error + use_third.exact + use_int.value.limb[0] + use_tenth.value);
    use_add(kairn::is_rational_result(use_int, static_cast<long long>(use_a), 1) +
            kairn::is_rational_result(use_third, 1, 3));
    return use_sum;
}

// Every public operation of kairn/upward.hpp once: the constructors and conversions, the scopes,
// the operators with an interval and with a number, the compound assignments, the members, the
// comparisons, the relations, pass() of each type, the functions on arrays, the self-check.
template <class UseT>
double use_upward(UseT use_a, UseT use_b) {
    using UseI = kairn::upward::Interval<UseT>;
    using kairn::unverified;
    double use_sum = 0;
    const UseT use_p[2] = {use_b, -use_a};
    UseI use_x = UseI::from_limbs(use_p), use_y(unverified(use_a), use_b), use_w(use_a, use_b), use_v(use_a);
    UseI use_z = UseI::from_bounds(unverified(use_a), use_b);
    use_z = UseI::from_bounds(use_a, use_b);
    use_z = UseI(unverified(kairn::Interval<UseT, 1>::from_bounds(use_a, use_b)));
    use_z = UseI(kairn::Interval<UseT, 1>::from_bounds(use_a, use_b));
    use_z = UseI(unverified(use_a));
    use_z = UseI::empty();
    use_z = UseI::whole();
    {
        kairn::upward::Scope use_s;
        use_z = unverified(use_x) + use_y;
        use_z = unverified(use_x) - use_y;
        use_z = unverified(use_x) * use_y;
        use_z = use_x + use_y - use_w * use_v;
        use_z = unverified(use_x) + use_a;
        use_z = use_a - unverified(use_x);
        use_z = unverified(use_x) - use_a;
        use_z = use_a * unverified(use_x);
        use_z = use_x + use_a + (use_a + use_x) - (use_x - use_a) - (use_a - use_x) + use_x * use_a + use_a * use_x;
        use_z += unverified(use_y);
        use_z -= unverified(use_a);
        use_z *= unverified(use_y);
        use_z += use_y;
        use_z -= use_y;
        use_z *= use_y;
        use_z += use_a;
        use_z -= use_a;
        use_z *= use_a;
        kairn::upward::NearestScope use_n;
        use_sum += kairn::upward::pass(use_a) + kairn::upward::pass(kairn::Interval<UseT, 1>(use_b)).lower().limb[0];
    }
    use_z = -unverified(use_x);
    use_z = -use_x;
    use_z = use_x.hull(unverified(use_y));
    use_z = use_x.hull(use_y);
    use_z = use_x.intersection(unverified(use_y));
    use_z = use_x.intersection(use_y);
    use_z = kairn::upward::pass(use_z);
    use_sum += unverified(use_z).lower() + unverified(use_z).upper() + use_z.lower() + use_z.upper();
    use_sum += unverified(use_z).to_interval().lower().limb[0] + use_z.to_interval().upper().limb[0];
    use_sum += unverified(use_z).is_empty() + use_z.is_empty() + unverified(use_z).is_whole() + use_z.is_whole();
    use_sum += use_z.is_finite();
    use_sum += unverified(use_z).certainly_positive() + use_z.certainly_positive();
    use_sum += unverified(use_z).certainly_negative() + use_z.certainly_negative();
    use_sum += unverified(use_z).certainly_zero() + use_z.certainly_zero();
    use_sum += use_z.contains(unverified(use_a)) + use_z.contains(use_a);
    use_sum += use_z.contains(unverified(use_x)) + use_z.contains(use_x);
    use_sum += kairn::certainly(kairn::upward::less(unverified(use_x), use_y)) + kairn::certainly(kairn::upward::less(use_x, use_y));
    use_sum += kairn::certainly(kairn::upward::less_equal(unverified(use_x), use_y)) +
               kairn::certainly(kairn::upward::less_equal(use_x, use_y));
    use_sum += kairn::certainly(kairn::upward::greater(unverified(use_x), use_y)) +
               kairn::certainly(kairn::upward::greater(use_x, use_y));
    use_sum += kairn::certainly(kairn::upward::greater_equal(unverified(use_x), use_y)) +
               kairn::certainly(kairn::upward::greater_equal(use_x, use_y));
    use_sum += kairn::certainly(kairn::upward::equal(unverified(use_x), use_y)) + kairn::certainly(kairn::upward::equal(use_x, use_y));
    use_sum += kairn::certainly(kairn::upward::not_equal(unverified(use_x), use_y)) +
               kairn::certainly(kairn::upward::not_equal(use_x, use_y));
    use_sum += kairn::certainly(kairn::upward::member(unverified(use_a), use_x)) + kairn::certainly(kairn::upward::member(use_a, use_x));
    use_sum += kairn::upward::ieee1788::equal(unverified(use_x), use_y) + kairn::upward::ieee1788::equal(use_x, use_y);
    use_sum += kairn::upward::ieee1788::subset(unverified(use_x), use_y) + kairn::upward::ieee1788::subset(use_x, use_y);
    use_sum += kairn::upward::ieee1788::interior(unverified(use_x), use_y) + kairn::upward::ieee1788::interior(use_x, use_y);
    use_sum += kairn::upward::ieee1788::disjoint(unverified(use_x), use_y) + kairn::upward::ieee1788::disjoint(use_x, use_y);
    UseT use_u[3] = {use_b, use_b, use_b}, use_m[3] = {-use_a, -use_a, -use_a};
    const kairn::upward::View<UseT> use_vw(use_u, use_m, 3);
    const kairn::upward::View<const UseT> use_r(use_vw);
    kairn::upward::add(use_vw, unverified(use_r), use_r);
    kairn::upward::sub(use_vw, unverified(use_r), use_r);
    kairn::upward::mul(use_vw, unverified(use_r), use_r);
    kairn::upward::neg(use_vw, unverified(use_r));
    kairn::upward::add(use_vw, unverified(use_r), use_a);
    kairn::upward::mul(use_vw, unverified(use_r), use_a);
    kairn::upward::add(use_vw, use_r, use_r);
    kairn::upward::sub(use_vw, use_r, use_r);
    kairn::upward::mul(use_vw, use_r, use_r);
    kairn::upward::neg(use_vw, use_r);
    kairn::upward::add(use_vw, use_r, use_a);
    kairn::upward::mul(use_vw, use_r, use_a);
    use_z.to_limbs(use_u);
    return use_sum + use_u[0];
}

#if defined(KAIRN_TEST_UPWARD2)
// Every public operation of kairn/upward2.hpp once, each marked form beside the unmarked one where
// the kernel is proved: the constructors and conversions, the operators with an interval and with a
// number, the compound assignments, the members, the square, the width and the radius, the
// functions on arrays. A template on the limb type, double and float as for one limb, so that the
// unmarked forms are tried only where their kernel is proved (the requires-expressions depend on
// UseT).
template <class UseT>
double use_upward2(UseT use_a, UseT use_b) {
    using U2 = kairn::upward::Interval<UseT, 2>;
    using kairn::unverified;
    double use_sum = 0;
    U2 use_x(use_a), use_y(use_a, use_b), use_z;
    {
        kairn::upward::Scope use_s;
        use_z = U2::from_bounds(use_a, use_b);
        use_z = U2(unverified(use_a)) + U2(unverified(use_a), use_b) + U2::from_bounds(unverified(use_a), use_b);
        use_z = U2(kairn::upward::Interval<UseT>(use_a)) + U2(unverified(kairn::upward::Interval<UseT>(use_b)));
        use_z = U2::empty() + U2::whole();
        use_z = unverified(use_x) + use_y;
        use_z = unverified(use_x) - use_y;
        use_z = unverified(use_x) * use_y;
        use_z = unverified(use_x) + use_a;
        use_z = use_a + unverified(use_x);
        use_z = unverified(use_x) - use_a;
        use_z = use_a - unverified(use_x);
        use_z = unverified(use_x) * use_a;
        use_z = use_a * unverified(use_x);
        use_z = -unverified(use_x);
        use_z += unverified(use_y);
        use_z -= unverified(use_y);
        use_z *= unverified(use_y);
        use_z += unverified(use_a);
        use_z -= unverified(use_a);
        use_z *= unverified(use_a);
        use_z = kairn::upward::sqr(unverified(use_z));
        use_sum += kairn::upward::width(unverified(use_z)) + kairn::upward::radius(unverified(use_z));
        use_z = kairn::upward::from_interval(unverified(kairn::Interval<UseT, 2>(use_a)));
        if constexpr (requires { kairn::upward::from_interval(kairn::Interval<UseT, 2>(use_b)); })
            use_z = kairn::upward::from_interval(kairn::Interval<UseT, 2>(use_b));
        if constexpr (requires { use_x + use_y; }) use_z = use_x + use_y;
        if constexpr (requires { use_x - use_y; }) use_z = use_x - use_y;
        if constexpr (requires { use_x * use_y; }) use_z = use_x * use_y;
        if constexpr (requires { use_x + use_a; }) use_z = use_x + use_a;
        if constexpr (requires { use_x * use_a; }) use_z = use_x * use_a;
        if constexpr (requires { -use_x; }) use_z = -use_x;
        if constexpr (requires { kairn::upward::sqr(use_x); }) use_z = kairn::upward::sqr(use_x);
        if constexpr (requires { kairn::upward::width(use_x); }) use_sum += kairn::upward::width(use_x);
        if constexpr (requires { kairn::upward::radius(use_x); }) use_sum += kairn::upward::radius(use_x);
    }
    use_sum += use_z.lower() + use_z.upper() + use_z.is_empty() + use_z.is_finite() + use_z.certainly_positive() +
               use_z.certainly_negative() + use_z.contains_zero();
    use_sum += kairn::upward::to_interval(unverified(use_z)).lower().limb[0];
    if constexpr (requires { kairn::upward::to_interval(use_z); })
        use_sum += kairn::upward::to_interval(use_z).upper().limb[0];
    const kairn::upward::Interval<UseT> use_one(use_z);
    use_sum += use_one.upper();
    UseT use_p[4];
    use_z.to_limbs(use_p);
    use_z = U2::from_limbs(use_p);
    UseT use_uh[3] = {use_b, use_b, use_b}, use_ul[3] = {0, 0, 0}, use_nh[3] = {-use_a, -use_a, -use_a},
         use_nl[3] = {0, 0, 0};
    const kairn::upward::View<UseT, 2> use_vw(use_uh, use_ul, use_nh, use_nl, 3);
    const kairn::upward::View<const UseT, 2> use_r(use_vw);
    kairn::upward::add(use_vw, unverified(use_r), use_r);
    kairn::upward::sub(use_vw, unverified(use_r), use_r);
    kairn::upward::mul(use_vw, unverified(use_r), use_r);
    if constexpr (requires { kairn::upward::add(use_vw, use_r, use_r); }) kairn::upward::add(use_vw, use_r, use_r);
    if constexpr (requires { kairn::upward::sub(use_vw, use_r, use_r); }) kairn::upward::sub(use_vw, use_r, use_r);
    if constexpr (requires { kairn::upward::mul(use_vw, use_r, use_r); }) kairn::upward::mul(use_vw, use_r, use_r);
    return use_sum + use_p[0] + use_uh[0];
}
#endif

}  // namespace use_test

int main() {
    const kairn::Status use_status = kairn::self_test();
    const kairn::Status use_upward_status = kairn::upward::self_test();
    double use_upward_total = use_test::use_upward<double>(1.0, 2.0) + use_test::use_upward<float>(1.0f, 2.0f);
#if defined(KAIRN_TEST_UPWARD2)
    use_upward_total += use_test::use_upward2<double>(1.0, 2.0) + use_test::use_upward2<float>(1.0f, 2.0f);
#endif
    const double use_total = use_test::use_every_operation<double>(1.5, 0x1p-60) +
                             use_test::use_every_operation<float>(1.5f, 0x1p-30f);
    return use_status.ok() && use_upward_status.ok() && kairn::environment_ok() && use_total == use_total &&
                   use_upward_total == use_upward_total
               ? 0
               : 1;
}

// With KAIRN_TEST_DEFINITIONS (and KAIRN_ENCLOSURE_CODE_EXTERNAL), the definitions of the
// operations of Ball, which a program compiles in one of its translation units.
#if defined(KAIRN_TEST_DEFINITIONS)
#include <kairn/definitions.hpp>
#endif
