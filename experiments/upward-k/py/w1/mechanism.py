"""Why the deep-cancellation excess of k = 3 and 4 has no analogue at k = 2: counts on the network.

    python3 mechanism.py [N per configuration] [seed]

add_k(x, y, m) rounds (without keeping the error) in two places only: the levels j > m (one rounded
sum each, the bottom level k always among them) and the renormalization (its last sum; under
cancellation its other steps are exact). Every other step is exact (two_sum_nonpos) or keeps an
upper bound of its error. This script re-runs the network's levels step by step (checked equal to
upk.add_k) on deep cancellations (b64_sample.gen_walk) and counts, per cancellation depth
d = floor(log2(S/|v|)/p): the cases where the heads' two_sum is exact (its error c_1 = 0, the
cascade then zero), and for each rounded level the number of its nonzero terms and whether its sum
was exact. At k = 2 (m = 0: level 1 = RU(c_1 + s_1) and level 2 = e_1; m = 1: level 1 gathered,
level 2 = RU(e_1 + carry)) every rounded level has at most one nonzero term once the heads cancel
exactly; at k = 3 the bottom level holds e_2 and the carry of gathering s_2 + e_1, both made by the
tails, so it rounds two nonzero terms whatever the heads do.

First it traces the all-ones family of counterexamples.py at k = 3 and 4 (p = 2, 4, 8, 53) and
checks that the heads cancel exactly, every rounded level above the bottom one is exact, and the
whole excess E of the guarded result is the bottom level's rounding error, (2^(p(k-2)) - 1) v.
Exits 1 if a check fails.
"""
import random
import sys
from fractions import Fraction as Q

import b64_sample
import upk
import wk


def levels(o, x, y, m):
    """The network's levels as upk.add_k computes them; returns (c1, [(j, terms, rounded?, t_j)], result)."""
    k = len(x)
    s0, cs = upk.heads(o, x[0], y[0], k - 1)
    S, E = [None] * k, [None] * k
    for i in range(1, k):
        S[i], E[i] = upk.two_sum_nonpos(o, x[i], y[i])
    carries = []
    t = [None] * (k + 1)
    out = []
    for j in range(1, k):
        L = [cs[j - 1], S[j]] + ([E[j - 1]] if j >= 2 else []) + carries
        if j <= m:
            acc = L[0]
            carries = []
            for term in L[1:]:
                acc, err = upk.two_sum_nonpos(o, acc, term)
                carries.append(err)
            t[j] = acc
        else:
            t[j] = upk.rusum_left(o, L)
            carries = []
            out.append((j, L, t[j]))
    Lk = [E[k - 1]] + carries
    t[k] = upk.rusum_left(o, Lk)
    out.append((k, Lk, t[k]))
    v, g = upk.two_sum(o, s0, t[1])
    z = upk.renorm(o, [v, g] + t[2:k + 1], k)
    return cs[0], out, z


def ones(k, p):
    """The all-ones family of counterexamples.py (U = 2^p), unscaled (far from underflow at emin = -1074)."""
    U = Q(2) ** p
    if k == 3:
        return ([(U - 1) * U ** 4, -(U - 1) * U ** 2, -(U - 1)],
                [-(U - 2) * U ** 4, -(U - 1) * U ** 3, -(U - 1) * U])
    return ([(U - 1) * U ** 8, -(U - 1) * U ** 4, -(U - 1) * U ** 3, -(U - 1) * U ** 2],
            [-(U - 2) * U ** 8, -(U - 1) * U ** 7, -(U - 1) * U ** 6, -(U - 1) * U ** 5])


def trace_ones():
    """On the all-ones family: the heads cancel exactly, every rounded level but the bottom one is exact,
    and the whole excess E of the guarded result is the bottom level's rounding error (U - 1 at k = 3,
    U^4 - U^2 at k = 4), which exceeds |v| (1, resp. U^2) by the factor 2^p - 1 (2^(2p) - 1)."""
    bad = 0
    for k in (3, 4):
        for p in (2, 4, 8, 53):
            fm = upk.Fmt(p, -1074)
            x, y = ones(k, p)
            c1, rounded, z = levels(upk.Ops(fm), x, y, k - 1)
            r = wk.run_sum(wk.TFmt(p, -1074), x, y, k - 1)
            errs = [tj - sum(L) for (_, L, tj) in rounded]
            ok = (c1 == 0 and z == r['z'] and all(e == 0 for e in errs[:-1]) and errs[-1] == r['E']
                  and r['far'] and r['E'] == (2 ** (p * (k - 2)) - 1) * r['v'])
            bad += not ok
            if p == 4:
                print('ones%d, p = 4 (units of 2^0): x = %s, y = %s, v = %s' % (k, wk.shows(x), wk.shows(y), wk.show(r['v'])))
                for (j, L, tj) in rounded:
                    print('  level %d rounded: terms %s -> %s (error %s)' % (j, wk.shows(L), wk.show(tj), wk.show(tj - sum(L))))
                print('  network %s, guarded %s (path %d), E = %s' % (wk.shows(r['z']), wk.shows(r['zs']), r['path'], wk.show(r['E'])))
            print('ones%d, p = %2d: c_1 = 0, the rounded levels above the bottom exact, E = the bottom '
                  'level\'s rounding error = (2^(p(k-2)) - 1) v: %s' % (k, p, 'yes' if ok else 'NO'))
    return bad


def main():
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
    random.seed(int(sys.argv[2]) if len(sys.argv) > 2 else 7)
    bad = trace_ones()
    for (k, m) in ((2, 0), (2, 1), (3, 2), (4, 3)):
        for p in (8, 53):
            fm = upk.Fmt(p, -1074)
            stats = {}
            n = 0
            while n < N:
                x, y = b64_sample.gen_walk(fm, k)
                if not (upk.canonical(fm, x) and upk.canonical(fm, y)):
                    continue
                n += 1
                o = upk.Ops(fm)
                c1, rounded, z = levels(o, x, y, m)
                if z != upk.add_k(upk.Ops(fm), x, y, m):
                    bad += 1
                    continue
                v = upk.val(x) + upk.val(y)
                if v == 0:
                    continue
                S = abs(upk.val(x)) + abs(upk.val(y))
                d = min(wk.depth(S, v, p), 3)
                r = wk.run_sum(wk.TFmt(p, -1074), x, y, m)
                st = stats.setdefault(d, dict(n=0, c1zero=0, multi=0, inexact=0, inexact_multi=0, E0=0, maxops=0.0))
                st['n'] += 1
                st['c1zero'] += c1 == 0
                multi = any(sum(1 for a in L if a != 0) >= 2 for (_, L, _) in rounded)
                inexact = any(sum(L) != tj for (_, L, tj) in rounded)
                st['multi'] += multi
                st['inexact'] += inexact
                st['inexact_multi'] += inexact and multi
                st['E0'] += r['E'] == 0
                st['maxops'] = max(st['maxops'], float(r['E'] / (Q(1, 2 ** p) ** (k + 1) * S)))
                if inexact and not multi:
                    bad += 1   # a rounded sum of at most one nonzero term is exact: cannot happen
            print('k = %d, m = %d, p = %d (%d walks):' % (k, m, p, N))
            for d in sorted(stats):
                st = stats[d]
                print('  depth %s: %6d cases; heads exact (c_1 = 0) %6d; a rounded level with >= 2 nonzero terms %6d; '
                      'a rounded level inexact %6d; E = 0 %6d; max E/(u^(k+1) S) %.4g'
                      % ('%d' % d if d < 3 else '3+', st['n'], st['c1zero'], st['multi'], st['inexact'], st['E0'], st['maxops']))
    print('exit %d' % (1 if bad else 0))
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
