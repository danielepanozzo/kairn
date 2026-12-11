// The round-up intervals of two and four limbs in float and in double, by one template
// (include/kairn/upward2.hpp, include/kairn/upward4.hpp; bench/x4_data.hpp): the backends xf2 and xd2,
// kairn::upward::Interval<float, 2> and Interval<double, 2>, and xf4 and xd4, Interval<float, 4> and
// Interval<double, 4>, each with the functions of bench/x4_unit.hpp (variant native: the type's
// operators); and xf2a, xd2a, xf4a, xd4a, their functions on arrays (add, sub, mul) on 2 K plain
// arrays, variant native, and the loop of the type's operators over the same arrays inside one Scope,
// variant loop, as the backend x4a of x4_type.cpp. The time of a float type over that of the double
// type of the same number of limbs, within one run, is what float costs or saves (version 0.8.0): the
// four instances are one template, so that only the format differs. xd4 is the backend x4 again (the
// same functions), and xd2 the two-limb type through this template (x2_type.cpp has loops of its own).
//
// The operands are those of every unit of x4_data.hpp, the two-limb benchmark's (x2::ops()), so that
// x4_check.cpp checks every result against the same exact values. A double type converts them as
// x2_type.cpp and x4_type.cpp do, exactly. A float type rounds them outward, outside the timed
// functions: each bound, a sum of two doubles, is split exactly into six floats (every double of the
// benchmark's magnitudes is the exact sum of three floats), and the type's own sum of those six
// points, under a Scope, encloses it; the operand's upper limbs are those of the enclosure of the upper
// bound, its negated lower limbs those of the lower bound's, a canonical state. A point (the points of
// the determinant, the arguments and coefficients of Horner) is likewise the type's sum of its three
// floats: the point itself or a narrow interval around it.
//
// Requires the rounding mode upward set by kairn::upward::Scope and the options of
// docs/concepts/upward.md (GCC and Clang -frounding-math): bench/CMakeLists.txt compiles this file with
// the option of the target kairn::upward (and the flags of packed code), and every timed function here
// holds one Scope around its loop or chain.
#include <kairn/upward4.hpp>

#include <cstring>
#include <string>
#include <vector>

#include "x4_unit.hpp"

namespace {

namespace x4 = kairn_bench::x4;
namespace up = kairn_bench::up;
namespace ku = kairn::upward;
using kairn_bench::m2::kN;

// The type's operators (every kernel proved for both formats: no marker).
template <class T, int K>
struct Native {
    using U = ku::Interval<T, K>;
    static KB_X2_INLINE U add(const U& a, const U& b) { return a + b; }
    static KB_X2_INLINE U sub(const U& a, const U& b) { return a - b; }
    static KB_X2_INLINE U mul(const U& a, const U& b) { return a * b; }
    static KB_X2_INLINE U sqr(const U& a) { return ku::sqr(a); }
    static KB_X2_INLINE U zero() { return U(); }
    static KB_X2_INLINE U one() { return U(T(1)); }
};

// --- The operands ------------------------------------------------------------------------------------------

// d as the exact sum of three floats s[0] + s[1] + s[2], rounding to nearest: s[0] is d to 24 bits, the
// rest d - s[0] (exact, Sterbenz), whose 29 bits are s[1] and the 5 after it s[2]. Exact for every
// double whose last bit is within float's range, as every number of the benchmark's data is.
void split3(double d, float* s) {
    s[0] = float(d);
    const double r = d - double(s[0]);
    s[1] = float(r);
    s[2] = float(r - double(s[1]));
}
// The type's sum of the floats of the n doubles d[0..n), under a Scope: an interval of K float limbs
// that contains d[0] + ... + d[n - 1].
template <int K>
ku::Interval<float, K> enclose(const double* d, int n) {
    using U = ku::Interval<float, K>;
    float s[6];
    for (int j = 0; j < n; ++j) split3(d[j], s + 3 * j);
    ku::Scope scope;
    U r(s[0]);
    for (int j = 1; j < 3 * n; ++j) r = r + U(s[j]);
    return r;
}

// The conversions of an interval p = (l0, l1, h0, h1) of two doubles and of a double t to the type.
template <class T, int K>
struct Convert;
template <int K>
struct Convert<float, K> {
    using U = ku::Interval<float, K>;
    static U interval(const double* p) {
        const U lo = enclose<K>(p, 2), hi = enclose<K>(p + 2, 2);
        float a[2 * K], b[2 * K], c[2 * K];   // the limbs u0 n0 u1 n1 ...
        lo.to_limbs(a);
        hi.to_limbs(b);
        for (int i = 0; i < K; ++i) {
            c[2 * i] = b[2 * i];
            c[2 * i + 1] = a[2 * i + 1];
        }
        return U::from_limbs(c);
    }
    static U point(double t) { return enclose<K>(&t, 1); }
};
template <>
struct Convert<double, 2> {
    using U = ku::Interval<double, 2>;
    static U interval(const double* p) {
        const kairn::Interval<double, 2> k = kairn::Interval<double, 2>::from_limbs(p);   // before the scope
        ku::Scope scope;
        return ku::from_interval(k);
    }
    static U point(double t) { return U(t); }
};
template <>
struct Convert<double, 4> {
    using U = ku::Interval<double, 4>;
    static U interval(const double* p) {
        const kairn::Interval<double, 2> k = kairn::Interval<double, 2>::from_limbs(p);   // before the scope
        ku::Scope scope;
        return ku::from_interval<4>(k);
    }
    static U point(double t) { return U(t); }
};

// The limbs u0 n0 u1 n1 ... of v as 8 numbers: lower -(n0 + ...), upper u0 + ... (unused numbers zero).
template <class T, int K>
void put(const ku::Interval<T, K>& v, double* o) {
    T p[2 * K];
    v.to_limbs(p);
    for (int i = 0; i < 4; ++i) {
        o[i] = i < K ? -double(p[2 * i + 1]) : 0.0;
        o[4 + i] = i < K ? double(p[2 * i]) : 0.0;
    }
}

// --- The type: backends xf2, xd2, xf4, xd4 ----------------------------------------------------------------

template <class T, int K>
struct Type {
    using U = ku::Interval<T, K>;
    using Ops = Native<T, K>;
    static inline x4::Data<U>* g = nullptr;

    static void fill() {
        if (!g) g = new x4::Data<U>();
        x4::fill(*g, Convert<T, K>::interval, Convert<T, K>::point);
    }
    static void clear() { x4::clear_results(*g); }
    static int read(const char* name, double* out) { return x4::read_results(x4::parse(name).kernel, *g, put<T, K>, out); }
    static int reference(const char* name, double* out) {
        {
            const x4::Local<U> d = x4::local(*g);
            ku::Scope scope;
            x4::run<U, Ops>(x4::parse(name).kernel, d, x4::VRead{});
        }
        return read(name, out);
    }
    static bool step(const char* name, const double* before, int k, double* after) {
        const x4::Name n = x4::parse(name);
        T p[2 * K];
        for (int i = 0; i < K; ++i) {
            p[2 * i] = T(before[4 + i]);   // exact: limbs of T
            p[2 * i + 1] = T(-before[i]);
        }
        const U s = U::from_limbs(p);
        U r;
        {
            ku::Scope scope;
            if (n.kernel == x4::K_SUM) r = Ops::add(s, g->x[k]);
            else r = Ops::mul(s, n.kernel == x4::K_PRODRAND ? g->fr[k] : g->f[k]);
        }
        put<T, K>(r, after);
        return true;
    }
};

// The timed function of kernel KN of the type.
template <class T, int K, int KN>
KB_NOINLINE void timed(void*) {
    using S = Type<T, K>;
    const x4::Local<typename S::U> d = x4::local(*S::g);
    ku::Scope scope;
    x4::run<typename S::U, typename S::Ops>(KN, d, x4::Id{});
}

x4::Unit uf2{"xf2", nullptr, true, Type<float, 2>::fill, Type<float, 2>::clear, Type<float, 2>::read,
             Type<float, 2>::reference, Type<float, 2>::step, nullptr};
x4::Unit ud2{"xd2", nullptr, true, Type<double, 2>::fill, Type<double, 2>::clear, Type<double, 2>::read,
             Type<double, 2>::reference, Type<double, 2>::step, nullptr};
x4::Unit uf4{"xf4", nullptr, true, Type<float, 4>::fill, Type<float, 4>::clear, Type<float, 4>::read,
             Type<float, 4>::reference, Type<float, 4>::step, nullptr};
x4::Unit ud4{"xd4", nullptr, true, Type<double, 4>::fill, Type<double, 4>::clear, Type<double, 4>::read,
             Type<double, 4>::reference, Type<double, 4>::step, nullptr};

// --- The functions on arrays: backends xf2a, xd2a, xf4a, xd4a ----------------------------------------------

template <class T, int K>
struct Arrays {
    using U = ku::Interval<T, K>;
    using Ops = Native<T, K>;
    using CV = ku::View<const T, K>;
    using MV = ku::View<T, K>;
    struct Data {
        up::Placed a{kN * sizeof(T)}, b{kN * sizeof(T)}, c{kN * sizeof(T)};
        T* x[2 * K];   // u0 .. u(K-1), n0 .. n(K-1)
        T* y[2 * K];
        T* z[2 * K];
        Data() {
            for (int k = 0; k < 2 * K; ++k) {
                x[k] = a.at<T>(k);
                y[k] = b.at<T>(k);
                z[k] = c.at<T>(k);
            }
        }
    };
    static inline Data* g = nullptr;

    static CV cv(T* const* p) {
        if constexpr (K == 2) return CV(p[0], p[1], p[2], p[3], std::size_t(kN));
        else return CV(p[0], p[1], p[2], p[3], p[4], p[5], p[6], p[7], std::size_t(kN));
    }
    static MV mv(T* const* p) {
        if constexpr (K == 2) return MV(p[0], p[1], p[2], p[3], std::size_t(kN));
        else return MV(p[0], p[1], p[2], p[3], p[4], p[5], p[6], p[7], std::size_t(kN));
    }
    static void fill_one(const double* d, T* const* p, int i) {
        T q[2 * K];
        Convert<T, K>::interval(d).to_limbs(q);   // u0 n0 u1 n1 ...
        for (int j = 0; j < K; ++j) {
            p[j][i] = q[2 * j];
            p[K + j][i] = q[2 * j + 1];
        }
    }
    static void fill() {
        if (!g) g = new Data();
        const kairn_bench::x2::Ops& o = kairn_bench::x2::ops();
        for (int i = 0; i < kN; ++i) {
            fill_one(o.x + 4 * i, g->x, i);
            fill_one(o.y + 4 * i, g->y, i);
        }
    }
    static void clear() {
        for (T* p : g->z) std::memset(static_cast<void*>(p), 0xff, kN * sizeof(T));
    }
    // Element i of 2 K arrays as 8 numbers, as put() writes them.
    static void aput(T* const* p, int i, double* o) {
        for (int j = 0; j < 4; ++j) {
            o[j] = j < K ? -double(p[K + j][i]) : 0.0;
            o[4 + j] = j < K ? double(p[j][i]) : 0.0;
        }
    }
    static int read(const char*, double* out) {
        for (int i = 0; i < kN; ++i) aput(g->z, i, out + 8 * i);
        return kN;
    }
    static KB_X2_INLINE U element(T* const* p, std::size_t k) {
        T q[2 * K];
        for (int j = 0; j < K; ++j) {
            q[2 * j] = p[j][k];
            q[2 * j + 1] = p[K + j][k];
        }
        return U::from_limbs(q);
    }
    static KB_X2_INLINE void store(T* const* p, std::size_t k, const U& v) {
        T q[2 * K];
        v.to_limbs(q);
        for (int j = 0; j < K; ++j) {
            p[j][k] = q[2 * j];
            p[K + j][k] = q[2 * j + 1];
        }
    }
    // The loop of the type's operators over the arrays, element by element, inside one Scope.
    template <int KN>
    static KB_X2_INLINE void loop_ops(T* const* z, T* const* x, T* const* y) {
        ku::Scope scope;
        for (std::size_t k = 0; k < std::size_t(kN); ++k) {
            const U p = element(x, k), q = element(y, k);
            store(z, k, KN == x4::K_ADD ? Ops::add(p, q) : KN == x4::K_SUB ? Ops::sub(p, q) : Ops::mul(p, q));
        }
    }
    // The function on arrays (each holds its own scope, called from code that rounds to nearest).
    template <int KN>
    static KB_X2_INLINE void native(T* const* z, T* const* x, T* const* y) {
        if constexpr (KN == x4::K_ADD) ku::add(mv(z), cv(x), cv(y));
        else if constexpr (KN == x4::K_SUB) ku::sub(mv(z), cv(x), cv(y));
        else ku::mul(mv(z), cv(x), cv(y));
    }
    template <int KN>
    static void run(const std::string& variant, T* const* z, T* const* x, T* const* y) {
        if (variant == "loop") loop_ops<KN>(z, x, y);
        else native<KN>(z, x, y);
    }
    static int reference(const char* name, double* out) {
        std::vector<T> buf(6 * K * std::size_t(kN));
        T* xs[2 * K];
        T* ys[2 * K];
        T* zs[2 * K];
        for (int k = 0; k < 2 * K; ++k) {
            xs[k] = buf.data() + k * kN;
            ys[k] = buf.data() + (2 * K + k) * kN;
            zs[k] = buf.data() + (4 * K + k) * kN;
            const volatile T* vx = g->x[k];
            const volatile T* vy = g->y[k];
            for (int i = 0; i < kN; ++i) {
                xs[k][i] = vx[i];
                ys[k][i] = vy[i];
            }
        }
        const x4::Name n = x4::parse(name);
        if (n.kernel == x4::K_ADD) run<x4::K_ADD>(n.variant, zs, xs, ys);
        else if (n.kernel == x4::K_SUB) run<x4::K_SUB>(n.variant, zs, xs, ys);
        else run<x4::K_MUL>(n.variant, zs, xs, ys);
        for (int i = 0; i < kN; ++i) aput(zs, i, out + 8 * i);
        return kN;
    }
};

template <class T, int K, int KN>
KB_NOINLINE void timed_native(void*) {
    using A = Arrays<T, K>;
    A::template native<KN>(A::g->z, A::g->x, A::g->y);
}
template <class T, int K, int KN>
KB_NOINLINE void timed_loop(void*) {
    using A = Arrays<T, K>;
    A::template loop_ops<KN>(A::g->z, A::g->x, A::g->y);
}

x4::Unit af2{"xf2a", nullptr, true, Arrays<float, 2>::fill, Arrays<float, 2>::clear, Arrays<float, 2>::read,
             Arrays<float, 2>::reference, nullptr, nullptr};
x4::Unit ad2{"xd2a", nullptr, true, Arrays<double, 2>::fill, Arrays<double, 2>::clear, Arrays<double, 2>::read,
             Arrays<double, 2>::reference, nullptr, nullptr};
x4::Unit af4{"xf4a", nullptr, true, Arrays<float, 4>::fill, Arrays<float, 4>::clear, Arrays<float, 4>::read,
             Arrays<float, 4>::reference, nullptr, nullptr};
x4::Unit ad4{"xd4a", nullptr, true, Arrays<double, 4>::fill, Arrays<double, 4>::clear, Arrays<double, 4>::read,
             Arrays<double, 4>::reference, nullptr, nullptr};
[[maybe_unused]] const bool units_registered = [] {
    for (x4::Unit* u : {&uf2, &ud2, &uf4, &ud4, &af2, &ad2, &af4, &ad4}) {
        u->next = x4::units;
        x4::units = u;
    }
    return true;
}();

// --- The table ---------------------------------------------------------------------------------------------

#define KB_XF_TYPE(B, T, K)                                                                                    \
    {B "/tp/add/native", timed<T, K, x4::K_ADD>, 64, 1, kN, 0, 0, x4::check},                                  \
    {B "/tp/sub/native", timed<T, K, x4::K_SUB>, 64, 1, kN, 0, 0, x4::check},                                  \
    {B "/tp/mul/native", timed<T, K, x4::K_MUL>, 64, 1, kN, 0, 0, x4::check},                                  \
    {B "/tp/mulpos/native", timed<T, K, x4::K_MULPOS>, 64, 1, kN, 0, 0, x4::check},                            \
    {B "/tp/mulzero/native", timed<T, K, x4::K_MULZERO>, 64, 1, kN, 0, 0, x4::check},                          \
    {B "/tp/mulrand/native", timed<T, K, x4::K_MULRAND>, 64, 1, x4::kRand, 0, 0, x4::check},                   \
    {B "/tp/sqr/native", timed<T, K, x4::K_SQR>, 64, 1, kN, 0, 0, x4::check},                                  \
    {B "/tp/sqrrand/native", timed<T, K, x4::K_SQRRAND>, 64, 1, x4::kRand, 0, 0, x4::check},                   \
    {B "/sum/add/native", timed<T, K, x4::K_SUM>, 64, 1, kN, 0, 0, x4::check},                                 \
    {B "/prod/mul/native", timed<T, K, x4::K_PROD>, 64, 1, kN, 0, 0, x4::check},                               \
    {B "/prod/mulrand/native", timed<T, K, x4::K_PRODRAND>, 64, 1, x4::kRand, 0, 0, x4::check},                \
    {B "/tp/det3pt/native", timed<T, K, x4::K_DET>, 64, 1, kN, 0, 0, x4::check},                               \
    {B "/tp/horner_pt/native", timed<T, K, x4::K_HORNER_PT>, 64, 1, kN, 0, 0, x4::check},                      \
    {B "/tp/horner_i/native", timed<T, K, x4::K_HORNER_I>, 64, 1, kN, 0, 0, x4::check},
#define KB_XF_ARRAYS(B, T, K)                                                                                  \
    {B "/tp/add/native", timed_native<T, K, x4::K_ADD>, 64, 1, kN, 0, 0, x4::check},                           \
    {B "/tp/sub/native", timed_native<T, K, x4::K_SUB>, 64, 1, kN, 0, 0, x4::check},                           \
    {B "/tp/mul/native", timed_native<T, K, x4::K_MUL>, 64, 1, kN, 0, 0, x4::check},                           \
    {B "/tp/add/loop", timed_loop<T, K, x4::K_ADD>, 64, 1, kN, 0, 0, x4::check},                               \
    {B "/tp/sub/loop", timed_loop<T, K, x4::K_SUB>, 64, 1, kN, 0, 0, x4::check},                               \
    {B "/tp/mul/loop", timed_loop<T, K, x4::K_MUL>, 64, 1, kN, 0, 0, x4::check},

const kairn_bench::m2::Entry table[] = {
    KB_XF_TYPE("xf2", float, 2)
    KB_XF_TYPE("xd2", double, 2)
    KB_XF_TYPE("xf4", float, 4)
    KB_XF_TYPE("xd4", double, 4)
    KB_XF_ARRAYS("xf2a", float, 2)
    KB_XF_ARRAYS("xd2a", double, 2)
    KB_XF_ARRAYS("xf4a", float, 4)
    KB_XF_ARRAYS("xd4a", double, 4)
    {nullptr, nullptr, 0, 0, 0, 0, 0, nullptr},
};
kairn_bench::m2::TableLink link{table, nullptr};
[[maybe_unused]] const bool registered =
    (link.next = kairn_bench::m2::m2_extra_tables, kairn_bench::m2::m2_extra_tables = &link, true);

}  // namespace
