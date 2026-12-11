// The loops of the speed measurement of Part B (experiments/expansion4/README.md): each takes arrays of
// four-limb numbers (4 consecutive T per number) and is instantiated for one number type in a file of
// its own, compiled with that type's options (bench_rn.cpp without -frounding-math, bench_ru.cpp with
// it). EXPERIMENT.
#pragma once

namespace e4bench {

// N: a number type of four limbs (static add4, sub4, mul4, sqr4, neg4 on arrays of T); Guard: the object
// that holds the rounding mode for the duration of a loop (nothing for nearest, kairn::upward::Scope
// for round-up, nothing for the variant that switches per operation).
template <class T, class N, class Guard>
struct Loops {
    // throughput: n independent operations
    static void add_tp(const T* x, const T* y, T* z, int n) {
        Guard g;
        for (int i = 0; i < n; ++i) N::add4(x + 4 * i, y + 4 * i, z + 4 * i);
    }
    static void mul_tp(const T* x, const T* y, T* z, int n) {
        Guard g;
        for (int i = 0; i < n; ++i) N::mul4(x + 4 * i, y + 4 * i, z + 4 * i);
    }
    static void neg_tp(const T* x, const T*, T* z, int n) {
        Guard g;
        for (int i = 0; i < n; ++i) N::neg4(x + 4 * i, z + 4 * i);
    }
    static void sqr_tp(const T* x, const T*, T* z, int n) {
        Guard g;
        for (int i = 0; i < n; ++i) N::sqr4(x + 4 * i, z + 4 * i);
    }
    // latency: a chain of n dependent operations, the accumulator in z[0..3]
    static void add_lat(const T* x, const T*, T* z, int n) {
        Guard g;
        T a[4] = {z[0], z[1], z[2], z[3]}, t[4];
        for (int i = 0; i < n; ++i) {
            N::add4(a, x + 4 * i, t);
            a[0] = t[0], a[1] = t[1], a[2] = t[2], a[3] = t[3];
        }
        z[0] = a[0], z[1] = a[1], z[2] = a[2], z[3] = a[3];
    }
    static void mul_lat(const T* x, const T*, T* z, int n) {
        Guard g;
        T a[4] = {z[0], z[1], z[2], z[3]}, t[4];
        for (int i = 0; i < n; ++i) {
            N::mul4(a, x + 4 * i, t);
            a[0] = t[0], a[1] = t[1], a[2] = t[2], a[3] = t[3];
        }
        z[0] = a[0], z[1] = a[1], z[2] = a[2], z[3] = a[3];
    }
    static void sqr_lat(const T*, const T*, T* z, int n) {
        Guard g;
        T a[4] = {z[0], z[1], z[2], z[3]}, t[4];
        for (int i = 0; i < n; ++i) {
            N::sqr4(a, t);
            a[0] = t[0], a[1] = t[1], a[2] = t[2], a[3] = t[3];
        }
        z[0] = a[0], z[1] = a[1], z[2] = a[2], z[3] = a[3];
    }
    // Horner: n evaluations of the polynomial of degree 8 with coefficients c (9 numbers) at x[i]
    static void horner(const T* x, const T* c, T* z, int n) {
        Guard g;
        for (int i = 0; i < n; ++i) {
            T a[4] = {c[0], c[1], c[2], c[3]}, t[4];
            for (int k = 1; k <= 8; ++k) {
                N::mul4(a, x + 4 * i, t);
                N::add4(t, c + 4 * k, a);
            }
            z[4 * i] = a[0], z[4 * i + 1] = a[1], z[4 * i + 2] = a[2], z[4 * i + 3] = a[3];
        }
    }
    // the determinant of n matrices 3 x 3 (9 numbers each, by rows in x): a (e i - f h) - b (d i - f g)
    // + c (d h - e g), 9 products and 5 sums or differences
    static void det3(const T* x, const T*, T* z, int n) {
        Guard g;
        for (int i = 0; i < n; ++i) {
            const T* m = x + 36 * i;
            const T *a = m, *b = m + 4, *c = m + 8, *d = m + 12, *e = m + 16, *f = m + 20, *gg = m + 24,
                    *h = m + 28, *k = m + 32;
            T p1[4], p2[4], m1[4], m2[4], m3[4], s[4], t[4];
            N::mul4(e, k, p1);
            N::mul4(f, h, p2);
            N::sub4(p1, p2, m1);
            N::mul4(d, k, p1);
            N::mul4(f, gg, p2);
            N::sub4(p1, p2, m2);
            N::mul4(d, h, p1);
            N::mul4(e, gg, p2);
            N::sub4(p1, p2, m3);
            N::mul4(a, m1, p1);
            N::mul4(b, m2, p2);
            N::sub4(p1, p2, s);
            N::mul4(c, m3, p1);
            N::add4(s, p1, t);
            z[4 * i] = t[0], z[4 * i + 1] = t[1], z[4 * i + 2] = t[2], z[4 * i + 3] = t[3];
        }
    }
};

using LoopFn = void (*)(const void*, const void*, void*, int);

}  // namespace e4bench
