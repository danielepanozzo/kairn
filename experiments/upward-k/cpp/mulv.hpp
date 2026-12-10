// Variants of the probe's generic product mul_k (toy.hpp), generic in k, to find and fix the cause of
// its accuracy gap against the experimental four-limb qmul. Flags:
//   1  ORDER: the levels 1..k-2 gathered "products first" (qmul's order): the products by a head (not
//      positive in either lane) by two_sum_nonpos, then the products of two tails (positive in the
//      first lane) by two_sum3_any (levels <= k-3) or two_sum (level k-2); separately the errors and
//      carries by two_sum_nonpos; then the two partial sums combined (two_sum_nonpos where the level
//      has no product of two tails, else two_sum3_any / two_sum). Without the flag: the probe's order
//      (every term not positive first, then the products of two tails).
//   2  TREE: the last level (k-1) summed as a balanced pairwise tree, rounded up at each node,
//      instead of left to right.
//   4  SPLIT: the chain of fused operations split in two, level k-1's products alone and the levels
//      below, each its own term of the last level (qmul's c3 and c4).
//   8  CHAINFIRST: the last level summed left to right in the order chain(s), errors, carries
//      (only meaningful without TREE).
//  16  PAIRS: the last level as qmul sums it: the chain(s) summed first, then the list carries + errors
//      added to it from its end, in pairs each summed first (an odd last term alone first).
//  32  NEGTREE: the last level as a balanced tree over carries + errors, then the chain(s) added.
// mul_kv(o, P, Q, 0) is mul_k(o, P, Q) bit for bit (checked by the driver's "same" mode); flags 9
// (ORDER and CHAINFIRST) is the repair the design page adopts (py/mulfix.py's REPAIRED; README,
// section 13).
#pragma once
#include "toy.hpp"

namespace upk {

inline I tree_sum(const Ops& o, V L) {
    while (L.size() > 1) {
        V next;
        for (size_t i = 0; i + 1 < L.size(); i += 2) next.push_back(o.add(L[i], L[i + 1]));
        if (L.size() % 2) next.push_back(L.back());
        L.swap(next);
    }
    return L[0];
}

inline V mul_kv(const Ops& o, const V& P, const V& Q, int flags) {
    const bool order = flags & 1, tree = flags & 2, split = flags & 4, chainfirst = flags & 8, pairs = flags & 16,
               negtree = flags & 32;
    const int k = (int)P.size();
    if (k == 1) return V{o.mul(P[0], Q[0])};
    const I p = o.mul(P[0], Q[0]);
    std::vector<V> ms(k + 1), ps(k + 1), es(k + 1);
    es[1].push_back(o.fms(P[0], Q[0], p));
    for (int j = 1; j <= k - 2; ++j)
        for (int i = 0; i <= j; ++i) {
            const I m_ = o.mul(P[i], Q[j - i]);
            (0 < i && i < j ? ps[j] : ms[j]).push_back(m_);
            es[j + 1].push_back(o.fms(P[i], Q[j - i], m_));
        }
    // the chain(s) over i + j >= k - 1, from the lowest level up, within a level i descending
    auto chain_of = [&](int lev_lo, int lev_hi) {
        std::vector<std::pair<int, int>> pairs;
        for (int lev = lev_hi; lev >= lev_lo; --lev)
            for (int i = k - 1; i >= 0; --i) {
                const int j = lev - i;
                if (j >= 0 && j < k) pairs.push_back({i, j});
            }
        I c = o.mul(P[pairs[0].first], Q[pairs[0].second]);
        for (size_t n = 1; n < pairs.size(); ++n) c = o.fma(P[pairs[n].first], Q[pairs[n].second], c);
        return c;
    };
    V chains;
    if (split && k >= 3) {
        chains.push_back(chain_of(k - 1, k - 1));
        chains.push_back(chain_of(k, 2 * (k - 1)));
    } else {
        chains.push_back(chain_of(k - 1, 2 * (k - 1)));
    }
    V carries, t(k);
    for (int j = 1; j < k; ++j) {
        if (j <= k - 2) {
            V nc;
            if (!order) {
                V L = ms[j];
                L.insert(L.end(), es[j].begin(), es[j].end());
                L.insert(L.end(), carries.begin(), carries.end());
                I acc = L[0];
                for (size_t i = 1; i < L.size(); ++i) {
                    I err;
                    two_sum_nonpos(o, acc, L[i], acc, err);
                    nc.push_back(err);
                }
                for (I term : ps[j]) {
                    I err;
                    if (j <= k - 3) {
                        I y;
                        two_sum3_any(o, acc, term, acc, y, err);
                        nc.push_back(y);
                    } else {
                        two_sum(o, acc, term, acc, err);
                    }
                    nc.push_back(err);
                }
                t[j] = acc;
            } else {
                // products: by a head (not positive in either lane) first, then the products of two tails
                I pa = ms[j][0];
                for (size_t i = 1; i < ms[j].size(); ++i) {
                    I err;
                    two_sum_nonpos(o, pa, ms[j][i], pa, err);
                    nc.push_back(err);
                }
                for (I term : ps[j]) {
                    I err;
                    if (j <= k - 3) {
                        I y;
                        two_sum3_any(o, pa, term, pa, y, err);
                        nc.push_back(y);
                    } else {
                        two_sum(o, pa, term, pa, err);
                    }
                    nc.push_back(err);
                }
                // errors and carries (not positive)
                V L = es[j];
                L.insert(L.end(), carries.begin(), carries.end());
                I ea = L[0];
                for (size_t i = 1; i < L.size(); ++i) {
                    I err;
                    two_sum_nonpos(o, ea, L[i], ea, err);
                    nc.push_back(err);
                }
                I acc, err;
                if (ps[j].empty()) {
                    two_sum_nonpos(o, pa, ea, acc, err);
                } else if (j <= k - 3) {
                    I y;
                    two_sum3_any(o, pa, ea, acc, y, err);
                    nc.push_back(y);
                } else {
                    two_sum(o, pa, ea, acc, err);
                }
                nc.push_back(err);
                t[j] = acc;
            }
            carries.swap(nc);
        } else {
            if (pairs || negtree) {
                V L = carries;
                L.insert(L.end(), es[j].begin(), es[j].end());
                I c = chains[0];
                for (size_t n = 1; n < chains.size(); ++n) c = o.add(c, chains[n]);
                if (negtree) {
                    t[j] = L.empty() ? c : o.add(tree_sum(o, L), c);
                } else {
                    size_t n = L.size();
                    if (n % 2) c = o.add(L[--n], c);
                    while (n >= 2) {
                        c = o.add(o.add(L[n - 2], L[n - 1]), c);
                        n -= 2;
                    }
                    t[j] = c;
                }
                continue;
            }
            V L;
            if (chainfirst) {
                L = chains;
                L.insert(L.end(), es[j].begin(), es[j].end());
                L.insert(L.end(), carries.begin(), carries.end());
            } else if (tree) {
                L = carries;
                L.insert(L.end(), es[j].begin(), es[j].end());
                L.insert(L.end(), chains.begin(), chains.end());
            } else {
                L = ms[j];
                L.insert(L.end(), es[j].begin(), es[j].end());
                L.insert(L.end(), carries.begin(), carries.end());
                L.insert(L.end(), ps[j].begin(), ps[j].end());
                L.insert(L.end(), chains.begin(), chains.end());
            }
            t[j] = tree ? tree_sum(o, L) : rusum_left(o, L);
        }
    }
    V b{p};
    for (int j = 1; j < k; ++j) b.push_back(t[j]);
    return renorm(o, b, k, FAST_TWO_SUM, TWO_SUM, k - 3);
}

}  // namespace upk
