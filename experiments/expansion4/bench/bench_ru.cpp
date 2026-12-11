// The loops of the round-up number (ru4.hpp), compiled with -frounding-math: the mode set once per
// loop (kairn::upward::Scope), and the variant that sets and restores it around each operation.
// EXPERIMENT (experiments/expansion4/README.md, Part B).
#include "../cpp/ru4.hpp"
#include "loops.hpp"
#include "table.hpp"

namespace e4bench {
namespace {
struct NoGuard {};
template <class T>
struct RU {
    static void add4(const T* x, const T* y, T* z) { e4ru::add4(x, y, z); }
    static void sub4(const T* x, const T* y, T* z) { e4ru::sub4(x, y, z); }
    static void mul4(const T* x, const T* y, T* z) { e4ru::mul4(x, y, z); }
    static void sqr4(const T* x, T* z) { e4ru::sqr4(x, z); }
    static void neg4(const T* x, T* z) { e4ru::neg4(x, z); }
};
template <class T>
struct RUS {
    static void add4(const T* x, const T* y, T* z) {
        kairn::upward::Scope s;
        e4ru::add4(x, y, z);
    }
    static void sub4(const T* x, const T* y, T* z) {
        kairn::upward::Scope s;
        e4ru::sub4(x, y, z);
    }
    static void mul4(const T* x, const T* y, T* z) {
        kairn::upward::Scope s;
        e4ru::mul4(x, y, z);
    }
    static void sqr4(const T* x, T* z) {
        kairn::upward::Scope s;
        e4ru::sqr4(x, z);
    }
    static void neg4(const T* x, T* z) {
        kairn::upward::Scope s;
        e4ru::neg4(x, z);
    }
};
// the same with the library's register-only scope (kairn::upward::detail::RegisterScope, what its
// functions on arrays hold: MXCSR or FPCR only, not the C library's mode)
template <class T>
struct RUR {
    static void add4(const T* x, const T* y, T* z) {
        kairn::upward::detail::RegisterScope s;
        e4ru::add4(x, y, z);
    }
    static void sub4(const T* x, const T* y, T* z) {
        kairn::upward::detail::RegisterScope s;
        e4ru::sub4(x, y, z);
    }
    static void mul4(const T* x, const T* y, T* z) {
        kairn::upward::detail::RegisterScope s;
        e4ru::mul4(x, y, z);
    }
    static void sqr4(const T* x, T* z) {
        kairn::upward::detail::RegisterScope s;
        e4ru::sqr4(x, z);
    }
    static void neg4(const T* x, T* z) {
        kairn::upward::detail::RegisterScope s;
        e4ru::neg4(x, z);
    }
};
template <class T, class N, class G>
Table<T> make() {
    using L = Loops<T, N, G>;
    return {&L::add_tp, &L::mul_tp, &L::sqr_tp, &L::neg_tp, &L::add_lat, &L::mul_lat, &L::sqr_lat, &L::horner, &L::det3};
}
}  // namespace
Table<double> table_ru_double() { return make<double, RU<double>, kairn::upward::Scope>(); }
Table<float> table_ru_float() { return make<float, RU<float>, kairn::upward::Scope>(); }
Table<double> table_rus_double() { return make<double, RUS<double>, NoGuard>(); }
Table<float> table_rus_float() { return make<float, RUS<float>, NoGuard>(); }
Table<double> table_rur_double() { return make<double, RUR<double>, NoGuard>(); }
Table<float> table_rur_float() { return make<float, RUR<float>, NoGuard>(); }
}  // namespace e4bench
