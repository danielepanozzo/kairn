// The loops of the nearest number (rn4.hpp), compiled without -frounding-math. EXPERIMENT
// (experiments/expansion4/README.md, Part B).
#include "../cpp/rn4.hpp"
#include "loops.hpp"
#include "table.hpp"

namespace e4bench {
namespace {
struct NoGuard {};
template <class T>
struct RN {
    static void add4(const T* x, const T* y, T* z) { e4rn::add4(x, y, z); }
    static void sub4(const T* x, const T* y, T* z) { e4rn::sub4(x, y, z); }
    static void mul4(const T* x, const T* y, T* z) { e4rn::mul4(x, y, z); }
    static void sqr4(const T* x, T* z) { e4rn::sqr4(x, z); }
    static void neg4(const T* x, T* z) { e4rn::neg4(x, z); }
};
template <class T>
Table<T> make() {
    using L = Loops<T, RN<T>, NoGuard>;
    return {&L::add_tp, &L::mul_tp, &L::sqr_tp, &L::neg_tp, &L::add_lat, &L::mul_lat, &L::sqr_lat, &L::horner, &L::det3};
}
}  // namespace
Table<double> table_rn_double() { return make<double>(); }
Table<float> table_rn_float() { return make<float>(); }
}  // namespace e4bench
