// The round-up interval of K limbs (include/kairn/upward_k.hpp, the generic kernels; bench/x4_data.hpp)
// for K = 3 and 5 to 8, in float and in double, beside the shipped types of two and four limbs that
// xf_type.cpp times in the same program (xf2, xd2, xf4, xd4): the backends xd3, xd5, ..., xd8 and
// xf3, xf5, ..., xf8, kairn::upward::Interval<double, K> and Interval<float, K>, each with the
// functions of bench/x4_unit.hpp (variant native: the type's operators); and xd3a, ..., xf8a, their
// functions on arrays (add, sub, mul) on 2 K plain arrays, variant native, and the loop of the type's
// operators over the same arrays inside one Scope, variant loop, as xf_type.cpp's. The time of a type
// of K limbs over that of the shipped type of two or four limbs of the same format, within one run,
// is what a limb count costs (step G5 of docs/developer/design/upward-k.md).
//
// The operands are those of every unit of x4_data.hpp, so that x4_check.cpp checks every result
// against the same exact values: a double type converts them with from_interval<K> (exact), a float
// type rounds them outward as xf_type.cpp does (each bound, a sum of two doubles, split into six
// floats and summed by the type under a Scope). A result is read as four limbs (x4_data.hpp's eight
// numbers): at K = 3 its limbs and a zero, at K >= 5 the narrowest interval of four limbs around it
// (the explicit conversion, outward), which contains what the K limbs contain; the chains of products
// are not stepped at K >= 5 (their state cannot be rebuilt from four limbs), only their results
// checked.
//
// Requires the rounding mode upward set by kairn::upward::Scope and the options of
// docs/concepts/upward.md (GCC and Clang -frounding-math): bench/CMakeLists.txt compiles this file with
// the option of the target kairn::upward (and the flags of packed code), and every timed function here
// holds one Scope around its loop or chain.
#include <kairn/upward_k.hpp>

#include <array>
#include <cstring>
#include <string>
#include <vector>

#include "x4_unit.hpp"

namespace {

namespace x4 = kairn_bench::x4;
namespace up = kairn_bench::up;
namespace ku = kairn::upward;
using kairn_bench::m2::kN;

// The type's operators (the generic kernels' statuses proved for these K: no marker).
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

// --- The operands (as xf_type.cpp) ------------------------------------------------------------------------

void split3(double d, float* s) {
    s[0] = float(d);
    const double r = d - double(s[0]);
    s[1] = float(r);
    s[2] = float(r - double(s[1]));
}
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
template <int K>
struct Convert<double, K> {
    using U = ku::Interval<double, K>;
    static U interval(const double* p) {
        const kairn::Interval<double, 2> k = kairn::Interval<double, 2>::from_limbs(p);   // before the scope
        ku::Scope scope;
        return ku::from_interval<K>(k);
    }
    static U point(double t) { return U(t); }
};

// v as 8 numbers, lower -(n0 + ...), upper u0 + ...: at K = 3 its limbs and a zero, at K >= 5 those of
// the narrowest interval of four limbs around it.
template <class T, int K>
void put(const ku::Interval<T, K>& v, double* o) {
    if constexpr (K > 4) {
        put<T, 4>(ku::Interval<T, 4>(v), o);
    } else {
        T p[2 * K];
        v.to_limbs(p);
        for (int i = 0; i < 4; ++i) {
            o[i] = i < K ? -double(p[2 * i + 1]) : 0.0;
            o[4 + i] = i < K ? double(p[2 * i]) : 0.0;
        }
    }
}

// --- The type: backends xdK, xfK ----------------------------------------------------------------------------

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
    // At K = 3 the state is its four numbers' first three limbs; at K >= 5 it cannot be rebuilt.
    static bool step(const char* name, const double* before, int k, double* after) {
        if constexpr (K > 4) {
            (void)name, (void)before, (void)k, (void)after;
            return false;
        } else {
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
    }
};

template <class T, int K, int KN>
KB_NOINLINE void timed(void*) {
    using S = Type<T, K>;
    const x4::Local<typename S::U> d = x4::local(*S::g);
    ku::Scope scope;
    x4::run<typename S::U, typename S::Ops>(KN, d, x4::Id{});
}

template <class T, int K>
x4::Unit type_unit(const char* name) {
    return {name, nullptr, true, Type<T, K>::fill, Type<T, K>::clear, Type<T, K>::read, Type<T, K>::reference,
            Type<T, K>::step, nullptr};
}
x4::Unit ud3 = type_unit<double, 3>("xd3"), ud5 = type_unit<double, 5>("xd5"), ud6 = type_unit<double, 6>("xd6"),
         ud7 = type_unit<double, 7>("xd7"), ud8 = type_unit<double, 8>("xd8");
x4::Unit uf3 = type_unit<float, 3>("xf3"), uf5 = type_unit<float, 5>("xf5"), uf6 = type_unit<float, 6>("xf6"),
         uf7 = type_unit<float, 7>("xf7"), uf8 = type_unit<float, 8>("xf8");

// --- The functions on arrays: backends xdKa, xfKa ----------------------------------------------------------

template <class T, int K>
struct Arrays {
    using U = ku::Interval<T, K>;
    using Ops = Native<T, K>;
    using CV = ku::View<const T, K>;
    using MV = ku::View<T, K>;
    // The 2 K arrays of each operand, eight to a placed block (up::Placed has up::kSlots slots, fewer
    // than 2 K from K = 6).
    static constexpr int kBlocks = (2 * K + 7) / 8;
    struct Data {
        std::vector<up::Placed> a, b, c;
        T* x[2 * K];   // u0 .. u(K-1), n0 .. n(K-1)
        T* y[2 * K];
        T* z[2 * K];
        Data() {
            for (int i = 0; i < kBlocks; ++i) {
                a.emplace_back(kN * sizeof(T));
                b.emplace_back(kN * sizeof(T));
                c.emplace_back(kN * sizeof(T));
            }
            for (int k = 0; k < 2 * K; ++k) {
                x[k] = a[std::size_t(k / 8)].template at<T>(k % 8);
                y[k] = b[std::size_t(k / 8)].template at<T>(k % 8);
                z[k] = c[std::size_t(k / 8)].template at<T>(k % 8);
            }
        }
    };
    static inline Data* g = nullptr;

    static CV cv(T* const* p) {
        std::array<const T*, K> u, n;
        for (std::size_t j = 0; j < std::size_t(K); ++j) {
            u[j] = p[j];
            n[j] = p[std::size_t(K) + j];
        }
        return CV(u, n, std::size_t(kN));
    }
    static MV mv(T* const* p) {
        std::array<T*, K> u, n;
        for (std::size_t j = 0; j < std::size_t(K); ++j) {
            u[j] = p[j];
            n[j] = p[std::size_t(K) + j];
        }
        return MV(u, n, std::size_t(kN));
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
    static int read(const char*, double* out) {
        for (int i = 0; i < kN; ++i) put<T, K>(element(g->z, std::size_t(i)), out + 8 * i);
        return kN;
    }
    template <int KN>
    static KB_X2_INLINE void loop_ops(T* const* z, T* const* x, T* const* y) {
        ku::Scope scope;
        for (std::size_t k = 0; k < std::size_t(kN); ++k) {
            const U p = element(x, k), q = element(y, k);
            store(z, k, KN == x4::K_ADD ? Ops::add(p, q) : KN == x4::K_SUB ? Ops::sub(p, q) : Ops::mul(p, q));
        }
    }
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
        for (int i = 0; i < kN; ++i) put<T, K>(element(zs, std::size_t(i)), out + 8 * i);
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

template <class T, int K>
x4::Unit arrays_unit(const char* name) {
    return {name, nullptr, true, Arrays<T, K>::fill, Arrays<T, K>::clear, Arrays<T, K>::read, Arrays<T, K>::reference,
            nullptr, nullptr};
}
x4::Unit ad3 = arrays_unit<double, 3>("xd3a"), ad5 = arrays_unit<double, 5>("xd5a"),
         ad6 = arrays_unit<double, 6>("xd6a"), ad7 = arrays_unit<double, 7>("xd7a"),
         ad8 = arrays_unit<double, 8>("xd8a");
x4::Unit af3 = arrays_unit<float, 3>("xf3a"), af5 = arrays_unit<float, 5>("xf5a"), af6 = arrays_unit<float, 6>("xf6a"),
         af7 = arrays_unit<float, 7>("xf7a"), af8 = arrays_unit<float, 8>("xf8a");
[[maybe_unused]] const bool units_registered = [] {
    for (x4::Unit* u : {&ud3, &ud5, &ud6, &ud7, &ud8, &uf3, &uf5, &uf6, &uf7, &uf8, &ad3, &ad5, &ad6, &ad7, &ad8, &af3,
                        &af5, &af6, &af7, &af8}) {
        u->next = x4::units;
        x4::units = u;
    }
    return true;
}();

// --- The table ---------------------------------------------------------------------------------------------

#define KB_XK_TYPE(B, T, K)                                                                                    \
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
#define KB_XK_ARRAYS(B, T, K)                                                                                  \
    {B "/tp/add/native", timed_native<T, K, x4::K_ADD>, 64, 1, kN, 0, 0, x4::check},                           \
    {B "/tp/sub/native", timed_native<T, K, x4::K_SUB>, 64, 1, kN, 0, 0, x4::check},                           \
    {B "/tp/mul/native", timed_native<T, K, x4::K_MUL>, 64, 1, kN, 0, 0, x4::check},                           \
    {B "/tp/add/loop", timed_loop<T, K, x4::K_ADD>, 64, 1, kN, 0, 0, x4::check},                               \
    {B "/tp/sub/loop", timed_loop<T, K, x4::K_SUB>, 64, 1, kN, 0, 0, x4::check},                               \
    {B "/tp/mul/loop", timed_loop<T, K, x4::K_MUL>, 64, 1, kN, 0, 0, x4::check},

const kairn_bench::m2::Entry table[] = {
    KB_XK_TYPE("xd3", double, 3)
    KB_XK_TYPE("xd5", double, 5)
    KB_XK_TYPE("xd6", double, 6)
    KB_XK_TYPE("xd7", double, 7)
    KB_XK_TYPE("xd8", double, 8)
    KB_XK_TYPE("xf3", float, 3)
    KB_XK_TYPE("xf5", float, 5)
    KB_XK_TYPE("xf6", float, 6)
    KB_XK_TYPE("xf7", float, 7)
    KB_XK_TYPE("xf8", float, 8)
    KB_XK_ARRAYS("xd3a", double, 3)
    KB_XK_ARRAYS("xd5a", double, 5)
    KB_XK_ARRAYS("xd6a", double, 6)
    KB_XK_ARRAYS("xd7a", double, 7)
    KB_XK_ARRAYS("xd8a", double, 8)
    KB_XK_ARRAYS("xf3a", float, 3)
    KB_XK_ARRAYS("xf5a", float, 5)
    KB_XK_ARRAYS("xf6a", float, 6)
    KB_XK_ARRAYS("xf7a", float, 7)
    KB_XK_ARRAYS("xf8a", float, 8)
    {nullptr, nullptr, 0, 0, 0, 0, 0, nullptr},
};
kairn_bench::m2::TableLink link{table, nullptr};
[[maybe_unused]] const bool registered =
    (link.next = kairn_bench::m2::m2_extra_tables, kairn_bench::m2::m2_extra_tables = &link, true);

}  // namespace
