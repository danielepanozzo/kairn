// Hybrids of the experimental four-limb product qmul and the probe's generic mul_k at k = 4, to find
// which part of the generic network costs accuracy. Three parts, each taken from one or the other:
//   L2: the gathering of level 2   (Q: qmul's, products first then errors then one two_sum;
//                                   G: mul_k's, the non-positive terms first, then p1 q1 by two_sum)
//   L3: the sum of level 3          (Q: qmul's tree with the chain split c3 | c4;
//                                   G: mul_k's left-to-right sum, errors, carries, one chain)
//   RN: the renormalization        (Q: renorm4_mul without its tests; G: mul_k's renorm)
// variant bits: 1 = L2 from G, 2 = L3 from G, 4 = RN from G. 0 is qmul, 7 is mul_k (checked equal).
#pragma once
#include "toy.hpp"

namespace upk {

inline V renorm_q(const Ops& o, I c0, I c1, I c2, I c3) {
    I v, w3, y, k, z0, w1, k3, z1, k2, z2, z3;
    two_sum(o, c2, c3, v, w3);
    const I s1 = o.add(c1, v), r = o.sub(c1, s1);
    fast_two_sum(o, r, v, y, k);
    fast_two_sum(o, c0, s1, z0, w1);
    two_sum_nonpos(o, y, w3, v, k3);
    two_sum_nonpos(o, w1, v, z1, k2);
    two_sum_nonpos(o, k2, o.add(k3, k), z2, z3);
    return V{z0, z1, z2, z3};
}

inline V hybrid4(const Ops& o, const V& a, const V& b, int variant) {
    const bool g2 = variant & 1, g3 = variant & 2, gr = variant & 4;
    const I p = o.mul(a[0], b[0]), e00 = o.fms(a[0], b[0], p);
    const I m01 = o.mul(a[0], b[1]), e01 = o.fms(a[0], b[1], m01);
    const I m10 = o.mul(a[1], b[0]), e10 = o.fms(a[1], b[0], m10);
    const I m02 = o.mul(a[0], b[2]), e02 = o.fms(a[0], b[2], m02);
    const I m11 = o.mul(a[1], b[1]), e11 = o.fms(a[1], b[1], m11);
    const I m20 = o.mul(a[2], b[0]), e20 = o.fms(a[2], b[0], m20);
    // level 1 (the same in both: the probe's two_sum_nonpos and qmul's two_sum agree on these operands)
    I t1, f1, f2;
    two_sum_nonpos(o, m01, m10, t1, f1);
    two_sum_nonpos(o, t1, e00, t1, f2);
    I t2;
    V carries;
    if (g2) {   // mul_k: m02, m20, e01, e10, f1, f2 by two_sum_nonpos, then m11 by two_sum
        const I L[6] = {m02, m20, e01, e10, f1, f2};
        I acc = L[0];
        for (int i = 1; i < 6; ++i) {
            I e;
            two_sum_nonpos(o, acc, L[i], acc, e);
            carries.push_back(e);
        }
        I e;
        two_sum(o, acc, m11, acc, e);
        carries.push_back(e);
        t2 = acc;
    } else {    // qmul
        I u, g1, g2_, kk, h1, h2, h3, g3;
        two_sum(o, m02, m20, u, g1);
        two_sum(o, u, m11, u, g2_);
        two_sum_nonpos(o, e01, e10, kk, h1);
        two_sum_nonpos(o, kk, f1, kk, h2);
        two_sum_nonpos(o, kk, f2, kk, h3);
        two_sum(o, u, kk, t2, g3);
        carries = {g1, g2_, g3, h1, h2, h3};
    }
    I t3;
    if (g3) {   // mul_k: one chain over levels 6..3, then the left-to-right sum es, carries, chain
        const int pr[10][2] = {{3, 3}, {3, 2}, {2, 3}, {3, 1}, {2, 2}, {1, 3}, {3, 0}, {2, 1}, {1, 2}, {0, 3}};
        I chain = o.mul(a[pr[0][0]], b[pr[0][1]]);
        for (int n = 1; n < 10; ++n) chain = o.fma(a[pr[n][0]], b[pr[n][1]], chain);
        V L{e02, e11, e20};
        L.insert(L.end(), carries.begin(), carries.end());
        L.push_back(chain);
        t3 = rusum_left(o, L);
    } else {    // qmul: c3 (level 3), c4 (levels 4 to 6), the tree
        const I c3 = o.fma(a[0], b[3], o.fma(a[1], b[2], o.fma(a[2], b[1], o.mul(a[3], b[0]))));
        const I c4 = o.fma(a[1], b[3], o.fma(a[2], b[2], o.fma(a[3], b[1], o.fma(a[2], b[3], o.fma(a[3], b[2], o.mul(a[3], b[3]))))));
        // carries in qmul's order g1 g2 g3 h1 h2 h3 (for g2, the probe's six carries in their order)
        const V& c = carries;
        t3 = o.add(o.add(o.add(c[0], c[1]), o.add(c[2], c[3])),
                   o.add(o.add(c[4], c[5]), o.add(o.add(e02, e11), o.add(e20, o.add(c3, c4)))));
    }
    if (gr) return renorm(o, V{p, t1, t2, t3}, 4, FAST_TWO_SUM, TWO_SUM, 1);
    return renorm_q(o, p, t1, t2, t3);
}

}  // namespace upk
