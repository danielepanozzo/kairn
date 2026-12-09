"""The generic product's accuracy gap, and its repair (README, section 13).

mul_kv(o, P, Q, flags) is the probe's mul_k (upk.py) with changes that can be switched on one at a
time, to find which part of the network makes it less accurate than the experimental four-limb
qmul, and to repair it for every k. flags = 0 is mul_k, operation for operation (checked by main()
below and, exhaustively, by cpp/exhaustive.cpp's mode "same"); cpp/mulv.hpp is the same in C++.

  1  ORDER: the levels 1..k-2 gathered "products first", qmul's order: the products by a head
     (not positive in either lane) by two_sum_nonpos, then the products of two tails (positive in
     the first lane) by two_sum3 (levels <= k-3) or two_sum (level k-2); apart, the errors of the
     products and the carries from the level above (not positive) by two_sum_nonpos; then the two
     partial sums combined (two_sum_nonpos where the level has no product of two tails, else
     two_sum3 or two_sum). mul_k gathers every term that is not positive first, then the products
     of two tails, so its partial sums reach the size of the cancelling products before the
     positive product cancels them, and its carries are that large.
  2  TREE: the last level k-1 summed as a balanced tree, each node rounded up (the same number of
     additions as from left to right), its terms in the order carries, errors, chains.
  4  SPLIT: the chain of fused operations split in two (for k >= 3): the products of level k-1
     alone and the levels below, each its own term of the last level (qmul's c3 and c4).
  8  CHAINFIRST: the last level summed from left to right in the order chain(s), errors of the
     level, carries (mul_k: errors, carries, chain), so that the chain, which holds the positive
     products of two tails of level k-1 in the first lane, meets the errors (not positive) before
     their partial sums grow. Without TREE and PAIRS only.
 16  PAIRS: the last level as qmul sums it: the chain(s) first, then the list carries + errors added
     from its end, two at a time, each pair summed first (an odd last term alone first).

REPAIRED = ORDER | CHAINFIRST (9) is the repaired network the design page adopts: as accurate as
qmul or more in every measurement at k = 4 (README, section 13), the same number of operations as
ORDER alone, and the simplest last level (one sum from left to right). At k = 2 the flags change
nothing that matters (the levels 1..k-2 are empty, the last level has two terms, SPLIT is not
applied), so mul_kv(o, P, Q, REPAIRED) has the two-limb pair_mul's operations and values there (its
last sum's two operands in the other order).
"""
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from upk import (Fmt, Ops, Q, add_k, mul_k, qmul, two_sum, two_sum_nonpos, two_sum3_any,  # noqa: E402
                 rusum_left, renorm, pair_mul)

ORDER, TREE, SPLIT, CHAINFIRST, PAIRS = 1, 2, 4, 8, 16
REPAIRED = ORDER | CHAINFIRST


def tree_sum(o, L):
    """Pairwise: RU(L0 + L1), RU(L2 + L3), ..., then the same on the results, an odd last term
    carried up as it is."""
    L = list(L)
    while len(L) > 1:
        nxt = [o.add(L[i], L[i + 1]) for i in range(0, len(L) - 1, 2)]
        if len(L) % 2:
            nxt.append(L[-1])
        L = nxt
    return L[0]


def mul_kv(o, P, Q_, flags=REPAIRED):
    order, tree, split = bool(flags & ORDER), bool(flags & TREE), bool(flags & SPLIT)
    pairs, chainfirst = bool(flags & PAIRS), bool(flags & CHAINFIRST)
    k = len(P)
    if k == 1:
        return [o.mul(P[0], Q_[0])]
    p = o.mul(P[0], Q_[0])
    ms = {j: [] for j in range(1, k + 1)}
    ps = {j: [] for j in range(1, k + 1)}
    es = {j: [] for j in range(1, k + 1)}
    es[1].append(o.fms(P[0], Q_[0], p))
    for j in range(1, k - 1):
        for i in range(0, j + 1):
            m_ = o.mul(P[i], Q_[j - i])
            (ps if 0 < i < j else ms)[j].append(m_)
            es[j + 1].append(o.fms(P[i], Q_[j - i], m_))

    def chain_of(lo, hi):
        pairs = [(i, lev - i) for lev in range(hi, lo - 1, -1) for i in range(k - 1, -1, -1)
                 if 0 <= lev - i < k]
        i, j = pairs[0]
        c = o.mul(P[i], Q_[j])
        for (i, j) in pairs[1:]:
            c = o.fma(P[i], Q_[j], c)
        return c

    if split and k >= 3:
        chains = [chain_of(k - 1, k - 1), chain_of(k, 2 * (k - 1))]
    else:
        chains = [chain_of(k - 1, 2 * (k - 1))]
    carries = []
    t = [None] * k
    for j in range(1, k):
        if j <= k - 2:
            nc = []
            if not order:
                L = ms[j] + es[j] + carries
                acc = L[0]
                for term in L[1:]:
                    acc, err = two_sum_nonpos(o, acc, term)
                    nc.append(err)
                for term in ps[j]:
                    if j <= k - 3:
                        acc, y_, k_ = two_sum3_any(o, acc, term)
                        nc += [y_, k_]
                    else:
                        acc, err = two_sum(o, acc, term)
                        nc.append(err)
            else:
                pa = ms[j][0]
                for term in ms[j][1:]:
                    pa, err = two_sum_nonpos(o, pa, term)
                    nc.append(err)
                for term in ps[j]:
                    if j <= k - 3:
                        pa, y_, k_ = two_sum3_any(o, pa, term)
                        nc += [y_, k_]
                    else:
                        pa, err = two_sum(o, pa, term)
                        nc.append(err)
                L = es[j] + carries
                ea = L[0]
                for term in L[1:]:
                    ea, err = two_sum_nonpos(o, ea, term)
                    nc.append(err)
                if not ps[j]:
                    acc, err = two_sum_nonpos(o, pa, ea)
                    nc.append(err)
                elif j <= k - 3:
                    acc, y_, k_ = two_sum3_any(o, pa, ea)
                    nc += [y_, k_]
                else:
                    acc, err = two_sum(o, pa, ea)
                    nc.append(err)
            t[j] = acc
            carries = nc
        else:
            if pairs:
                L = carries + es[j]
                c = chains[0]
                for t_ in chains[1:]:
                    c = o.add(c, t_)
                n = len(L)
                if n % 2:
                    n -= 1
                    c = o.add(L[n], c)
                while n >= 2:
                    c = o.add(o.add(L[n - 2], L[n - 1]), c)
                    n -= 2
                t[j] = c
            elif chainfirst:
                t[j] = rusum_left(o, chains + es[j] + carries)
            elif tree:
                t[j] = tree_sum(o, carries + es[j] + chains)
            else:
                t[j] = rusum_left(o, ms[j] + es[j] + carries + ps[j] + chains)
    return renorm(o, [p] + t[1:], k, top='fast_two_sum', lower='two_sum', exact3=k - 3)


class Sym:
    """An interface of operations that only names its results and records, for each, the size of the
    term it stands for with every intermediate result inlined (a leaf counts 1): the measure that the
    probe found to govern the time of the per-k link by conversion (README, section 6)."""

    def __init__(self):
        self.size = {}
        self.count = 0

    def _let(self, *args):
        self.count += 1
        name = 'v%d' % self.count
        self.size[name] = 1 + sum(self.size.get(a, 1) for a in args)
        return name

    def add(self, a, b): return self._let(a, b)
    def sub(self, a, b): return self._let(a, b)
    def mul(self, a, b): return self._let(a, b)
    def fma(self, a, b, c): return self._let(a, b, c)
    def fms(self, a, b, c): return self._let(a, b, c)
    def min(self, a, b): return self._let(a, b)
    def max(self, a, b): return self._let(a, b)
    def ge_abs(self, a, b): return self._let(a, b)
    def sel(self, m, a, b): return self._let(m, a, b)
    def test(self, v=True): return v
    def neg(self, a): return self._let(a)


def inlined_size(net, k):
    o = Sym()
    z = net(o, ['x%d' % i for i in range(k)], ['y%d' % i for i in range(k)])
    return sum(o.size.get(a, 1) for a in z)


def main():
    """The identities: mul_kv(0) is mul_k at every k; mul_kv(REPAIRED) is pair_mul at k = 2; the
    operation counts per lane; and the inlined term sizes."""
    rng = random.Random(7)
    f = Fmt(53, -1074)

    def canon(V, k):
        z, r = [], Q(V)
        for _ in range(k):
            h = f.ru(r)
            z.append(h)
            r -= h
        return z

    def rq():
        return Q(rng.randint(2 ** 300, 2 ** 301)) * Q(2) ** (rng.randint(-20, 20) - 300)

    bad = 0
    for k in (2, 3, 4, 5, 6):
        for _ in range(200):
            P, Q2 = canon(rq(), k), canon(rq(), k)
            if mul_kv(Ops(f), P, Q2, 0) != mul_k(Ops(f), P, Q2):
                bad += 1
            if k == 2 and mul_kv(Ops(f), P, Q2, REPAIRED) != list(pair_mul(Ops(f), P[0], P[1], Q2[0], Q2[1])):
                bad += 1
    print("identities: %d differences (mul_kv(0) = mul_k for k = 2..6; mul_kv(%d) = pair_mul at k = 2)"
          % (bad, REPAIRED))
    print()
    print("Operations per lane:")
    print("| k | mul_k | flags 1 | flags 9 (repaired) | flags 17 | flags 21 | qmul |")
    print("|---|---|---|---|---|---|---|")
    for k in (2, 3, 4, 5, 6, 8):
        P, Q2 = canon(rq(), k), canon(rq(), k)
        row = []
        for fl in (0, 1, 9, 17, 21):
            o = Ops(f)
            mul_kv(o, P, Q2, fl)
            row.append(str(o.total()))
        q = '-'
        if k == 4:
            o3 = Ops(f)
            qmul(o3, P, Q2)
            q = str(o3.total())
        print("| %d | %s | %s |" % (k, ' | '.join(row), q))
    print()
    print("Term size with every intermediate result inlined (the per-k link by conversion):")
    print("| k | add_k, m = k-1 | mul_k | repaired | qmul |")
    print("|---|---|---|---|---|")
    for k in (2, 3, 4, 5):
        sa = inlined_size(lambda o, x, y: add_k(o, x, y, k - 1), k)
        sm = inlined_size(mul_k, k)
        sr = inlined_size(lambda o, x, y: mul_kv(o, x, y, REPAIRED), k)
        sq = '%.3g' % inlined_size(qmul, k) if k == 4 else '-'
        print("| %d | %.3g | %.3g | %.3g | %s |" % (k, sa, sm, sr, sq))
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main())
