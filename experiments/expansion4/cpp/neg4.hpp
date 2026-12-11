// A negation network for upper expansions of four limbs, rounding upward: the "negation that rounds"
// of Part B (experiments/expansion4/README.md). EXPERIMENT: designed here, checked by negru.cpp
// (exhaustive at small precisions, random in binary32 and binary64), not proved.
//
// An upper expansion x = x0 + x1 + x2 + x3 has x_i = RU(x_i + x_(i+1)) and tails x1, x2, x3 <= 0; its
// negation has tails >= 0, so it is not an upper expansion: the interval never meets this (it stores
// both lanes), a number of one lane does, for the difference and for the products and squares of
// negative operands (experiments/upward-k/README.md, section 9). The network below returns an upper
// expansion z of value >= -x, close to it.
//
// The remainder -x - (z0 + ... + z_(k-1)) is kept exactly as a <= 0 plus the positive terms p1 >= p2
// >= p3 (initially a = -x0, p_i = -x_i). Before each limb, the positive terms are folded into a for
// as long as a + p1 is exact (tested as RU(a + p1) = -RU(-a - p1), that is RU = RD), the terms
// moving up; the limb is then z_k = RU(a + RU(p1 + RU(p2 + p3))), which is RU of the remainder (after
// the folds |p1| < |a|/2, so the roundings nest), and a := a - z_k is exact (Sterbenz's lemma). So z
// is the greedy upper expansion of -x: z_k = RU(remainder), an upper expansion, of value >= -x within
// the last limb's unit. At most 3 folds happen in all; written without branches, 3 after each of the
// first three limbs. Every operation rounds upward.
#pragma once

namespace e4 {

// One fold: a := a + p1 where that sum is exact, the positive terms moving up.
template <class O, class V>
inline void negru4_fold(const O& o, V& a, V& p1, V& p2, V& p3) {
    const V f = o.add(a, p1);
    const V g = o.sub(o.neg(a), p1);   // RU(-a - p1) = -RD(a + p1)
    const bool exact = o.eq(f, o.neg(g));
    a = o.sel(exact, f, a);
    p1 = o.sel(exact, p2, p1);
    p2 = o.sel(exact, p3, p2);
    p3 = o.sel(exact, o.zero(), p3);
}

// O: add(a, b) = RU(a + b), sub(a, b) = RU(a - b), neg(a) = -a (exact), eq, sel, zero.
template <class O, class V>
inline void negru4(const O& o, const V* x, V* z) {
    V a = o.neg(x[0]);
    V p1 = o.neg(x[1]), p2 = o.neg(x[2]), p3 = o.neg(x[3]);
    for (int k = 0; k < 4; ++k) {
        if (k > 0)
            for (int r = 0; r < 3; ++r) negru4_fold(o, a, p1, p2, p3);
        const V zk = o.add(a, o.add(p1, o.add(p2, p3)));
        z[k] = zk;
        a = o.sub(a, zk);
    }
}

}  // namespace e4
