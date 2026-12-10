// Round-up expansions of k limbs on small formats, in exact fixed point: a port of
// experiments/upward-k/py/upk.py (the reference; py/crosscheck.py compares the two) for the
// exhaustive runs. A value is an __int128 count of units 2^(2 emin), so that every number of the
// format, every sum of two and every product of two is exact; RU rounds such a count up to a
// number of the format of precision p with gradual underflow below 2^emin and no overflow (the
// callers keep the magnitudes far below 2^127 units). Nothing here is shipped.
#pragma once
#include <algorithm>
#include <cstdint>
#include <vector>

namespace upk {

using I = __int128;

struct Fmt {
    int p = 4, emin = -16;
};
inline Fmt F;

inline int msb(I a) {   // a > 0
    unsigned long long hi = (unsigned long long)(a >> 64), lo = (unsigned long long)a;
    return hi ? 127 - __builtin_clzll(hi) : 63 - __builtin_clzll(lo);
}
inline I absI(I a) { return a < 0 ? -a : a; }

#ifdef UPK_TRACK
// (wide.cpp only) the least magnitude of a nonzero exact argument of a rounding since the last reset,
// 0 if none: a run where every such argument is at least 2^(emin + p) never rounds near underflow
inline thread_local I track_min = 0;
inline void track(I a) {   // a > 0
    if (track_min == 0 || a < track_min) track_min = a;
}
#else
inline void track(I) {}
#endif

// RU of the exact count x
inline I ru(I x) {
    if (x == 0) return 0;
    const I a = absI(x);
    track(a);
    const int eabs = msb(a) + 2 * F.emin;   // floor(log2 |x|) of the value
    const int q = std::max(eabs - F.p + 1, F.emin);
    const int s = q - 2 * F.emin;          // >= -emin >= 0
    if (x > 0) return ((a + (((I)1 << s) - 1)) >> s) << s;
    return -((a >> s) << s);
}
inline bool isnum(I x) { return ru(x) == x; }
inline I one() { return (I)1 << (-2 * F.emin); }   // the value 1, when emin <= 0
inline I eta() { return (I)1 << (-F.emin); }

struct Ops {
    I add(I a, I b) const { return ru(a + b); }
    I sub(I a, I b) const { return ru(a - b); }
    // a product of two counts is in units 2^(4 emin): divide back by 2^(-2 emin) exactly
    // (the product of two numbers of the format is a multiple of 2^(2 emin), so of one unit)
    static I prod(I a, I b) { return (a >> (-F.emin)) * (b >> (-F.emin)); }
    I mul(I a, I b) const { return ru(prod(a, b)); }
    I fma(I a, I b, I c) const { return ru(prod(a, b) + c); }
    I fms(I a, I b, I c) const { return ru(prod(a, b) - c); }
};

using V = std::vector<I>;
inline I val(const V& z) {
    I s = 0;
    for (I a : z) s += a;
    return s;
}

inline void two_sum(const Ops& o, I a, I b, I& s, I& t) {
    s = o.add(a, b);
    const I t1 = o.add(o.sub(a, s), b), t2 = o.add(o.sub(b, s), a);
    t = std::min(t1, t2);
}
inline void fast_two_sum(const Ops& o, I a, I b, I& s, I& t) {
    s = o.add(a, b);
    t = o.add(o.sub(a, s), b);
}
inline void two_sum_nonpos(const Ops& o, I a, I b, I& s, I& t) {
    fast_two_sum(o, std::min(a, b), std::max(a, b), s, t);
}
// a + b = s + y + k (the experimental product's idiom): exact for b of either sign not far below a - s
inline void two_sum3(const Ops& o, I a, I b, I& s, I& y, I& k) {
    s = o.add(a, b);
    const I r = o.sub(a, s);
    fast_two_sum(o, r, b, y, k);
}
// two_sum3 after ordering the operands by magnitude
inline void two_sum3_any(const Ops& o, I a, I b, I& s, I& y, I& k) {
    if (absI(a) >= absI(b)) two_sum3(o, a, b, s, y, k);
    else two_sum3(o, b, a, s, y, k);
}
inline I rusum_left(const Ops& o, const V& L) {
    I acc = L[0];
    for (size_t i = 1; i < L.size(); ++i) acc = o.add(acc, L[i]);
    return acc;
}
inline I rusum_bottom(const Ops& o, const V& L) {
    I acc = L.back();
    for (size_t i = L.size() - 1; i-- > 0;) acc = o.add(acc, L[i]);
    return acc;
}

enum Top { TWO_SUM, FAST_TWO_SUM, TWO_SUM_NONPOS };
inline void top_step(const Ops& o, Top t, I a, I b, I& s, I& e) {
    if (t == TWO_SUM) two_sum(o, a, b, s, e);
    else if (t == FAST_TWO_SUM) fast_two_sum(o, a, b, s, e);
    else two_sum_nonpos(o, a, b, s, e);
}

inline void heads(const Ops& o, I x0, I y0, int m, I& s, V& cs) {
    I c1;
    two_sum(o, x0, y0, s, c1);
    cs.assign(1, c1);
    if (m >= 2) {
        const bool big = absI(x0) >= absI(y0);
        const I a = big ? x0 : y0, b = big ? y0 : x0;
        I n = o.sub(a, s), prev = c1;
        for (int j = 2; j <= m; ++j) {
            n = o.sub(n, prev);
            prev = o.add(b, n);
            cs.push_back(prev);
        }
    }
}

// lower: the first pass's lower steps (two_sum_nonpos for the sum, two_sum for the product)
inline V renorm(const Ops& o, const V& b, int k, Top top = TWO_SUM, Top lower = TWO_SUM_NONPOS, int exact3 = 0) {
    if (k == 1) return V{rusum_bottom(o, b)};
    if (b.size() == 1) {
        V z(k, 0);
        z[0] = b[0];
        return z;
    }
    if (k == 2) {
        const I w = rusum_bottom(o, V(b.begin() + 1, b.end()));
        I z0, z1;
        top_step(o, top, b[0], w, z0, z1);
        return V{z0, z1};
    }
    I v = b.back();
    V errs;
    for (size_t i = b.size() - 1; i-- > 1;) {
        if ((int)i <= exact3) {
            I y, kk;
            two_sum3_any(o, b[i], v, v, y, kk);
            errs.push_back(kk);
            errs.push_back(y);
            continue;
        }
        I w;
        top_step(o, lower, b[i], v, v, w);
        errs.push_back(w);
    }
    I z0, w1;
    top_step(o, top, b[0], v, z0, w1);
    errs.push_back(w1);
    std::reverse(errs.begin(), errs.end());
    V rest = renorm(o, errs, k - 1, TWO_SUM_NONPOS);
    V z{z0};
    z.insert(z.end(), rest.begin(), rest.end());
    return z;
}

inline V add_k(const Ops& o, const V& x, const V& y, int m = -1) {
    const int k = (int)x.size();
    if (m < 0) m = k - 1;
    if (k == 1) return V{o.add(x[0], y[0])};
    I s0;
    V cs;
    heads(o, x[0], y[0], k - 1, s0, cs);
    V S(k), E(k);
    for (int i = 1; i < k; ++i) two_sum_nonpos(o, x[i], y[i], S[i], E[i]);
    V carries, t(k + 1);
    for (int j = 1; j < k; ++j) {
        V L{cs[j - 1], S[j]};
        if (j >= 2) L.push_back(E[j - 1]);
        L.insert(L.end(), carries.begin(), carries.end());
        carries.clear();
        if (j <= m) {
            I acc = L[0];
            for (size_t i = 1; i < L.size(); ++i) {
                I err;
                two_sum_nonpos(o, acc, L[i], acc, err);
                carries.push_back(err);
            }
            t[j] = acc;
        } else {
            t[j] = rusum_left(o, L);
        }
    }
    V Lk{E[k - 1]};
    Lk.insert(Lk.end(), carries.begin(), carries.end());
    t[k] = rusum_left(o, Lk);
    I v, g;
    two_sum(o, s0, t[1], v, g);
    V b{v, g};
    for (int j = 2; j <= k; ++j) b.push_back(t[j]);
    return renorm(o, b, k);
}

inline V mul_k(const Ops& o, const V& P, const V& Q) {
    const int k = (int)P.size();
    if (k == 1) return V{o.mul(P[0], Q[0])};
    const I p = o.mul(P[0], Q[0]);
    std::vector<V> ms(k + 1), ps(k + 1), es(k + 1);   // ps: products of two tails (positive in lane 1)
    es[1].push_back(o.fms(P[0], Q[0], p));
    for (int j = 1; j <= k - 2; ++j)
        for (int i = 0; i <= j; ++i) {
            const I m_ = o.mul(P[i], Q[j - i]);
            (0 < i && i < j ? ps[j] : ms[j]).push_back(m_);
            es[j + 1].push_back(o.fms(P[i], Q[j - i], m_));
        }
    // the chain over i + j >= k - 1, from the lowest level up, within a level i descending
    std::vector<std::pair<int, int>> pairs;
    for (int lev = 2 * (k - 1); lev >= k - 1; --lev)
        for (int i = k - 1; i >= 0; --i) {
            const int j = lev - i;
            if (j >= 0 && j < k) pairs.push_back({i, j});
        }
    I chain = o.mul(P[pairs[0].first], Q[pairs[0].second]);
    for (size_t n = 1; n < pairs.size(); ++n) chain = o.fma(P[pairs[n].first], Q[pairs[n].second], chain);
    V carries, t(k);
    for (int j = 1; j < k; ++j) {
        V L = ms[j];
        L.insert(L.end(), es[j].begin(), es[j].end());
        L.insert(L.end(), carries.begin(), carries.end());
        carries.clear();
        if (j <= k - 2) {
            // as upk.mul_k: the terms not positive in either lane by two_sum_nonpos, then the
            // products of two tails by two_sum3 (levels <= k - 3) or two_sum (level k - 2)
            I acc = L[0];
            for (size_t i = 1; i < L.size(); ++i) {
                I err;
                two_sum_nonpos(o, acc, L[i], acc, err);
                carries.push_back(err);
            }
            for (I term : ps[j]) {
                I err;
                if (j <= k - 3) {
                    I y;
                    two_sum3_any(o, acc, term, acc, y, err);
                    carries.push_back(y);
                } else {
                    two_sum(o, acc, term, acc, err);
                }
                carries.push_back(err);
            }
            t[j] = acc;
        } else {
            L.insert(L.end(), ps[j].begin(), ps[j].end());
            L.push_back(chain);
            t[j] = rusum_left(o, L);
        }
    }
    V b{p};
    for (int j = 1; j < k; ++j) b.push_back(t[j]);
    return renorm(o, b, k, FAST_TWO_SUM, TWO_SUM, k - 3);
}

inline bool canonical(const V& z) {
    for (I a : z)
        if (!isnum(a)) return false;
    for (size_t i = 0; i + 1 < z.size(); ++i)
        if (ru(z[i] + z[i + 1]) != z[i]) return false;
    return true;
}

inline V fallback_two(const Ops& o, const V& z) {
    const int k = (int)z.size();
    if (k == 1) return z;
    I h, l;
    two_sum(o, z[0], rusum_bottom(o, V(z.begin() + 1, z.end())), h, l);
    V r(k, 0);
    r[0] = h;
    r[1] = l;
    return r;
}

// F-A, generic: path 1 the network's result, 2 renormalized once more, 3 the two-limb normalization
// as upk.safe: renormalize again up to k - 2 times (passes = 1 is the four-limb design's F-A), then
// the two-limb normalization
inline V safe(const Ops& o, const V& z, int& path, int passes = -1) {
    if (canonical(z)) {
        path = 1;
        return z;
    }
    const int k = (int)z.size();
    if (passes < 0) passes = std::max(1, k - 2);
    V z2 = z;
    for (int n = 0; n < passes; ++n) {
        z2 = renorm(o, z2, k);
        if (canonical(z2)) {
            path = 2;
            return z2;
        }
    }
    path = 3;
    return fallback_two(o, z2);
}

// --- The experimental four-limb networks (include/kairn/experimental/upward4.hpp) -------------------
inline V qadd_accurate(const Ops& o, const V& x, const V& y) {
    const bool big = absI(x[0]) >= absI(y[0]);
    const I a = big ? x[0] : y[0], b = big ? y[0] : x[0];
    I s0 = o.add(x[0], y[0]);
    const I r = o.sub(a, s0), c1 = o.add(r, b), n1 = o.sub(r, c1), c2 = o.add(b, n1), n2 = o.sub(n1, c2),
            c3 = o.add(b, n2);
    I s1, e1, s2, e2, s3, e3, t1, f1, u, g1, g2, g3, t2, h1, h2, h3, t3;
    two_sum_nonpos(o, x[1], y[1], s1, e1);
    two_sum_nonpos(o, x[2], y[2], s2, e2);
    two_sum_nonpos(o, x[3], y[3], s3, e3);
    two_sum_nonpos(o, s1, c1, t1, f1);
    two_sum(o, s0, t1, s0, t1);
    two_sum_nonpos(o, s2, e1, u, g1);
    two_sum_nonpos(o, u, f1, u, g2);
    two_sum_nonpos(o, u, c2, t2, g3);
    two_sum_nonpos(o, s3, e2, u, h1);
    two_sum_nonpos(o, u, g1, u, h2);
    two_sum_nonpos(o, u, g2, t3, h3);
    const I t4 = o.add(o.add(c3, g3), o.add(e3, o.add(h1, o.add(h2, h3))));
    I v, w1, w2, w3, w4, k2, k3, k4, j3, j4, z0, z1, z2;
    two_sum_nonpos(o, t3, t4, v, w4);
    two_sum_nonpos(o, t2, v, v, w3);
    two_sum_nonpos(o, t1, v, v, w2);
    two_sum(o, s0, v, z0, w1);
    two_sum_nonpos(o, w3, w4, v, k4);
    two_sum_nonpos(o, w2, v, v, k3);
    two_sum_nonpos(o, w1, v, z1, k2);
    two_sum_nonpos(o, k3, k4, v, j4);
    two_sum_nonpos(o, k2, v, z2, j3);
    return V{z0, z1, z2, o.add(j3, j4)};
}

inline V qmul(const Ops& o, const V& a, const V& b) {
    const I p = o.mul(a[0], b[0]), e00 = o.fms(a[0], b[0], p);
    const I m01 = o.mul(a[0], b[1]), m10 = o.mul(a[1], b[0]);
    const I e01 = o.fms(a[0], b[1], m01), e10 = o.fms(a[1], b[0], m10);
    const I m02 = o.mul(a[0], b[2]), m11 = o.mul(a[1], b[1]), m20 = o.mul(a[2], b[0]);
    const I e02 = o.fms(a[0], b[2], m02), e11 = o.fms(a[1], b[1], m11), e20 = o.fms(a[2], b[0], m20);
    const I c3 = o.fma(a[0], b[3], o.fma(a[1], b[2], o.fma(a[2], b[1], o.mul(a[3], b[0]))));
    const I c4 = o.fma(a[1], b[3], o.fma(a[2], b[2], o.fma(a[3], b[1], o.fma(a[2], b[3], o.fma(a[3], b[2], o.mul(a[3], b[3]))))));
    I t1, f1, f2, u, g1, g2, kk, h1, h2, h3, t2, g3;
    two_sum(o, m01, m10, t1, f1);
    two_sum(o, t1, e00, t1, f2);
    two_sum(o, m02, m20, u, g1);
    two_sum(o, u, m11, u, g2);
    two_sum_nonpos(o, e01, e10, kk, h1);
    two_sum_nonpos(o, kk, f1, kk, h2);
    two_sum_nonpos(o, kk, f2, kk, h3);
    two_sum(o, u, kk, t2, g3);
    const I t3 = o.add(o.add(o.add(g1, g2), o.add(g3, h1)), o.add(o.add(h2, h3), o.add(o.add(e02, e11), o.add(e20, o.add(c3, c4)))));
    // renorm4_mul without its tests
    I v, w3, y, k, z0, w1, k3, z1, k2, z2, z3;
    two_sum(o, t2, t3, v, w3);
    const I s1 = o.add(t1, v), r = o.sub(t1, s1);
    fast_two_sum(o, r, v, y, k);
    fast_two_sum(o, p, s1, z0, w1);
    two_sum_nonpos(o, y, w3, v, k3);
    two_sum_nonpos(o, w1, v, z1, k2);
    two_sum_nonpos(o, k2, o.add(k3, k), z2, z3);
    return V{z0, z1, z2, z3};
}

}  // namespace upk
