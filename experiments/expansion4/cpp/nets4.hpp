// The four-limb networks of rounding to nearest, in the form Kairn's rules ask: the sum, the product
// (two forms) and the square of two strongly nonoverlapping expansions of four limbs
// (x_i = RN(x_i + x_(i+1)), i = 0, 1, 2). EXPERIMENT (experiments/expansion4/README.md): nothing here
// is part of the library, and no bound of these networks is proved.
//
// Source of the networks: the branch-free floating-point accumulation networks of D. K. Zhang and
// A. Aiken (SC'25; D. K. Zhang, PhD thesis, Stanford University, 2025, chapter 5), as implemented in
// MultiFloats.jl (src/mfadd.jl, src/mfmul.jl, src/mfsqr.jl, the methods for four limbs; commit
// 39cebe5f) and checked by FPANVerifier (examples/add444.fpan, examples/mul444.fpan; commit
// 20f327dc). Both are under the MIT licence, whose notice follows; the networks were re-typed here gate
// by gate from those files, in this file's notation, and the README says where they differ.
//
//   MIT License. Copyright (c) 2019-2026 David K. Zhang (MultiFloats.jl);
//   Copyright (c) 2025-2026 David K. Zhang (FPANVerifier).
//   Permission is hereby granted, free of charge, to any person obtaining a copy of this software
//   and associated documentation files (the "Software"), to deal in the Software without
//   restriction, including without limitation the rights to use, copy, modify, merge, publish,
//   distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the
//   Software is furnished to do so, subject to the following conditions: The above copyright notice
//   and this permission notice shall be included in all copies or substantial portions of the
//   Software. THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED,
//   INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE
//   AND NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM,
//   DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
//   OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
//
// Kairn's form (docs/developer/design/phase0/environment.md, "The rule: no product feeds an
// addition"; gen/kairn_gen/rules.py):
//   - R1: no plain multiplication. A rounded product is prod(a, b), an FMA with a zero addend
//     (RN(ab), the sign of a zero aside); TwoProd is (prod(a, b), fms(a, b, p)), the error an FMS so
//     that no negation of a fused result appears (rule "negated fused result").
//   - The doubling rule: no a + a (the square's "twice"); a doubling is prod(a, 2), exact.
//   - TwoSum is the library's six operations (gen/kernels/two_sum.kernel), Fast2Sum its three
//     (fast_two_sum.kernel).
// The operations type O supplies add, sub, prod, fma, fms on its value type V, each one rounding to
// nearest: the integer emulation of small formats (emu.hpp) or the hardware (hw4.cpp, rn4.hpp).
#pragma once

namespace e4 {

template <class O, class V>
inline void two_sum(const O& o, V a, V b, V& s, V& e) {
    s = o.add(a, b);
    const V bb = o.sub(s, a);
    const V t0 = o.sub(s, bb);
    const V t1 = o.sub(a, t0);
    const V t2 = o.sub(b, bb);
    e = o.add(t1, t2);
}
template <class O, class V>
inline void fast_two_sum(const O& o, V a, V b, V& s, V& e) {
    s = o.add(a, b);
    const V z = o.sub(s, a);
    e = o.sub(b, z);
}
// A sum whose rounding error the network drops (FPANVerifier's Fast2Sum or TwoSum gates whose error
// output no later gate reads). Kept apart so that the instrumented runs of exh4.cpp can see each one.
template <class O, class V>
inline V plain(const O& o, V a, V b) {
    return o.add(a, b);
}
template <class O, class V>
inline void two_prod(const O& o, V a, V b, V& p, V& e) {
    p = o.prod(a, b);
    e = o.fms(a, b, p);
}

// The sum: 13 TwoSum, 14 Fast2Sum and 4 sums (124 operations). FPANVerifier's add444.fpan has the same
// 31 gates with Fast2Sum in place of the 4 sums (b + h, e + f, e + g, d + e), whose error outputs no
// later gate reads: the four limbs computed are the same.
template <class O, class V>
inline void add44(const O& o, const V* x, const V* y, V* z) {
    V a, b, c, d, e, f, g, h;
    two_sum(o, x[0], y[0], a, b);
    two_sum(o, x[1], y[1], c, d);
    two_sum(o, x[2], y[2], e, f);
    two_sum(o, x[3], y[3], g, h);
    fast_two_sum(o, a, c, a, c);
    b = plain(o, b, h);
    two_sum(o, d, e, d, e);
    two_sum(o, f, g, f, g);
    two_sum(o, b, g, b, g);
    fast_two_sum(o, c, d, c, d);
    two_sum(o, e, f, e, f);
    fast_two_sum(o, a, c, a, c);
    fast_two_sum(o, d, e, d, e);
    two_sum(o, b, d, b, d);
    fast_two_sum(o, c, g, c, g);
    e = plain(o, e, f);
    two_sum(o, b, c, b, c);
    two_sum(o, d, e, d, e);
    fast_two_sum(o, a, b, a, b);
    two_sum(o, c, d, c, d);
    e = plain(o, e, g);
    fast_two_sum(o, b, c, b, c);
    two_sum(o, d, e, d, e);
    fast_two_sum(o, a, b, a, b);
    fast_two_sum(o, c, d, c, d);
    fast_two_sum(o, b, c, b, c);
    d = plain(o, d, e);
    fast_two_sum(o, a, b, a, b);
    fast_two_sum(o, c, d, c, d);
    fast_two_sum(o, b, c, b, c);
    fast_two_sum(o, c, d, c, d);
    z[0] = a;
    z[1] = b;
    z[2] = c;
    z[3] = d;
}

// The product. Form 1 (FUSED = false): MultiFloats.jl's, its four plain products of level 3 written
// prod(a, b) (the same values) and summed by the same two sums and one sum. Form 2 (FUSED = true):
// those four products and three sums replaced by one chain of FMAs, prod(x2, y1) then fma(x1, y2, .),
// fma(x3, y0, .), fma(x0, y3, .) (the pattern of the two-limb product mul_2_2), four operations instead
// of seven and three roundings fewer. Then 11 TwoSum, 10 Fast2Sum and 9 (form 1: 12) sums.
// FPANVerifier's mul444.fpan computes all ten products by TwoProd and every gate as TwoSum or
// Fast2Sum; MultiFloats.jl drops the errors of the four level-3 products and of twelve gates, which
// the .fpan file bounds (its "bound" lines) or does not compute (the products' errors).
template <bool FUSED, class O, class V>
inline void mul44(const O& o, const V* x, const V* y, V* z) {
    V p00, e00, p01, e01, p10, e10, p02, e02, p11, e11, p20, e20, p03;
    two_prod(o, x[0], y[0], p00, e00);
    two_prod(o, x[0], y[1], p01, e01);
    two_prod(o, x[1], y[0], p10, e10);
    two_prod(o, x[0], y[2], p02, e02);
    two_prod(o, x[1], y[1], p11, e11);
    two_prod(o, x[2], y[0], p20, e20);
    V p12, p21, p30;
    if constexpr (FUSED) {
        const V c1 = o.prod(x[2], y[1]);
        const V c2 = o.fma(x[1], y[2], c1);
        const V c3 = o.fma(x[3], y[0], c2);
        p03 = o.fma(x[0], y[3], c3);
    } else {
        p03 = o.prod(x[0], y[3]);
        p12 = o.prod(x[1], y[2]);
        p21 = o.prod(x[2], y[1]);
        p30 = o.prod(x[3], y[0]);
    }
    two_sum(o, p01, p10, p01, p10);
    two_sum(o, e01, e10, e01, e10);
    two_sum(o, p02, p20, p02, p20);
    e02 = plain(o, e02, e20);
    if constexpr (!FUSED) {
        p03 = plain(o, p03, p30);
        p12 = plain(o, p12, p21);
    }
    two_sum(o, e00, p01, e00, p01);
    two_sum(o, e01, p11, e01, p11);
    e10 = plain(o, e10, e02);
    p20 = plain(o, p20, e11);
    if constexpr (!FUSED) p03 = plain(o, p03, p12);
    fast_two_sum(o, p00, e00, p00, e00);
    fast_two_sum(o, p01, p10, p01, p10);
    two_sum(o, e01, p02, e01, p02);
    e10 = plain(o, e10, p03);
    p11 = plain(o, p11, p20);
    two_sum(o, p01, e01, p01, e01);
    p10 = plain(o, p10, p11);
    e10 = plain(o, e10, p02);
    p10 = plain(o, p10, e01);
    two_sum(o, p01, p10, p01, p10);
    two_sum(o, e00, p01, e00, p01);
    p10 = plain(o, p10, e10);
    fast_two_sum(o, p00, e00, p00, e00);
    two_sum(o, p01, p10, p01, p10);
    two_sum(o, e00, p01, e00, p01);
    fast_two_sum(o, p00, e00, p00, e00);
    fast_two_sum(o, p01, p10, p01, p10);
    fast_two_sum(o, e00, p01, e00, p01);
    fast_two_sum(o, p00, e00, p00, e00);
    fast_two_sum(o, p01, p10, p01, p10);
    fast_two_sum(o, e00, p01, e00, p01);
    fast_two_sum(o, p01, p10, p01, p10);
    z[0] = p00;
    z[1] = e00;
    z[2] = p01;
    z[3] = p10;
}

// The square: MultiFloats.jl's mfsqr for four limbs (no published bound), its doublings x + x written
// prod(x, 2) and its plain product of level 3 prod(x1, 2 x2), the FMA kept.
template <class O, class V>
inline void sqr4(const O& o, const V* x, V* z) {
    const V two = o.two();
    const V d1 = o.prod(x[1], two), d2 = o.prod(x[2], two), d3 = o.prod(x[3], two);
    V p00, e00, p01, e01, p02, e02, p11, e11, p10;
    two_prod(o, x[0], x[0], p00, e00);
    two_prod(o, x[0], d1, p01, e01);
    two_prod(o, x[0], d2, p02, e02);
    two_prod(o, x[1], x[1], p11, e11);
    two_sum(o, e00, p01, e00, p01);
    two_sum(o, e01, p11, e01, p11);
    fast_two_sum(o, p00, e00, p00, e00);
    two_sum(o, e01, p02, e01, p02);
    p11 = plain(o, p11, e11);
    two_sum(o, p01, e01, p01, e01);
    two_sum(o, p01, plain(o, p11, e01), p01, p10);
    two_sum(o, e00, p01, e00, p01);
    const V l3 = o.fma(x[0], d3, o.prod(x[1], d2));
    p10 = plain(o, p10, plain(o, plain(o, e02, l3), p02));
    fast_two_sum(o, p00, e00, p00, e00);
    two_sum(o, p01, p10, p01, p10);
    two_sum(o, e00, p01, e00, p01);
    fast_two_sum(o, p00, e00, p00, e00);
    fast_two_sum(o, p01, p10, p01, p10);
    fast_two_sum(o, e00, p01, e00, p01);
    fast_two_sum(o, p00, e00, p00, e00);
    fast_two_sum(o, p01, p10, p01, p10);
    fast_two_sum(o, e00, p01, e00, p01);
    fast_two_sum(o, p01, p10, p01, p10);
    z[0] = p00;
    z[1] = e00;
    z[2] = p01;
    z[3] = p10;
}

}  // namespace e4
