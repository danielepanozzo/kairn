"""Cross-check of cpp/wide.cpp (the C++ of the wide-format runs) against the exact model ../upk.py.

    python3 wide_crosscheck.py <path to the built wide> [N per configuration] [seed]

Random canonical operands in wide formats (random and deep cancellations, dense and sparse limbs),
the sum add_k (m = k - 1 and k - 2) and the product mul_k, each with the guard; the C++ (wide file)
must give the same network result, guarded result, path and far flag as wk.py on every case.
Exits 1 on a difference.
"""
import random
import subprocess
import sys
from fractions import Fraction as Q

import wk
import upk


def rand_num(fm, e_lo, e_hi):
    """A random positive number of the format with exponent in [e_lo, e_hi]."""
    e = random.randint(e_lo, e_hi)
    m = random.randint(2 ** (fm.p - 1), 2 ** fm.p - 1)
    return Q(m) * Q(2) ** (e - fm.p + 1)


def rand_canon(fm, k, head, sparse):
    z = [head]
    for _ in range(1, k):
        g = fm.gap_below(z[-1]) if z[-1] != 0 else 0
        if g <= fm.eta or random.random() < 0.1:
            z.append(Q(0))
            continue
        ge = g.numerator.bit_length() - g.denominator.bit_length()   # about log2(gap)
        lo = max(fm.emin + fm.p, ge - (3 * fm.p if sparse else fm.p + 2))
        hi = ge - 1
        if lo > hi:
            z.append(Q(0))
            continue
        t = -rand_num(fm, lo, hi)
        if -t >= g:
            t = Q(0)
        z.append(t)
    return z


def gen(fm, k):
    sparse = random.random() < 0.4
    h = rand_num(fm, -1, 0) * random.choice([1, -1])
    x = rand_canon(fm, k, h, sparse)
    r = random.random()
    if r < 0.4:
        # a cancellation of the heads: y0 = -x0 + a few units
        y0 = fm.ru(-x[0] + random.randint(-4, 4) * Q(2) ** (fm.ulp_exp(x[0])))
        y = rand_canon(fm, k, y0, sparse) if y0 != 0 else [Q(0)] * k
    elif r < 0.7:
        # y peeled from -value(x) + delta, deep
        d = rand_num(fm, fm.emin + 4 * fm.p, -fm.p * random.randint(1, k + 2)) * random.choice([1, -1])
        R = -upk.val(x) + d
        y = []
        for _ in range(k):
            a = fm.ru(R)
            y.append(a)
            R -= a
    else:
        y = rand_canon(fm, k, rand_num(fm, -3 * fm.p, 0) * random.choice([1, -1]), sparse)
    return x, y


def main():
    exe = sys.argv[1]
    N = int(sys.argv[2]) if len(sys.argv) > 2 else 300
    random.seed(int(sys.argv[3]) if len(sys.argv) > 3 else 1)
    cases = []
    for (p, emin) in ((2, -40), (3, -48), (4, -56), (5, -60)):
        for k in (2, 3, 4):
            fm = upk.Fmt(p, emin)
            n = 0
            while n < N:
                x, y = gen(fm, k)
                if not (upk.canonical(fm, x) and upk.canonical(fm, y)):
                    continue
                if max(abs(upk.val(x)), abs(upk.val(y))) >= 2:
                    continue
                n += 1
                for m in (k - 1, k - 2):
                    if m >= 0:
                        cases.append(('sum', p, emin, k, m, x, y))
                for op in ('mul', 'mulr'):
                    if upk.val(x) >= 0 and upk.val(y) >= 0 and x[0] > 0 and y[0] > 0:
                        cases.append((op, p, emin, k, None, x, y))
                    if x[0] < 0 and y[0] < 0:
                        cases.append((op, p, emin, k, None, [-a for a in x], y))
    lines = []
    for (op, p, emin, k, m, x, y) in cases:
        unit = Q(2) ** (2 * emin)
        cnt = [str(int(a / unit)) for a in list(x) + list(y)]
        head = '%s %d %d %d' % (op, p, emin, k) + ('' if m is None else ' %d' % m)
        lines.append(head + ' ' + ' '.join(cnt))
    out = subprocess.run([exe, 'file'], input='\n'.join(lines) + '\n', capture_output=True, text=True, check=True).stdout.split('\n')
    bad = 0
    nP = [0, 0]   # sums with m = k - 1, k >= 3: results checked, P_hyp false
    for (op, p, emin, k, m, x, y), line in zip(cases, out):
        fm = wk.TFmt(p, emin)
        r = wk.run_sum(fm, x, y, m) if op == 'sum' else wk.run_mul(fm, x, y, repaired=(op == 'mulr'))
        unit = Q(2) ** (2 * emin)
        a, b, c = line.split('|')
        zc = [Q(int(t)) * unit for t in a.split()]
        zsc = [Q(int(t)) * unit for t in b.split()]
        pc, fc, hc = (int(t) for t in c.split())
        hp = int(wk.p_hyp(upk.Fmt(p, emin), r['z']))
        if op == 'sum' and k >= 3 and m == k - 1:
            nP[0] += 1
            nP[1] += 1 - hp
        if zc != r['z'] or zsc != r['zs'] or pc != r['path'] or fc != int(r['far']) or hc != hp:
            bad += 1
            if bad <= 5:
                print('DIFF', op, p, emin, k, m, wk.shows(x), wk.shows(y), line, wk.shows(r['z']), wk.shows(r['zs']), r['path'], r['far'])
    paths = {}
    for (op, p, emin, k, m, x, y), line in zip(cases, out):
        pth = int(line.split('|')[2].split()[0])
        paths[pth] = paths.get(pth, 0) + 1
    print('wide_crosscheck: %d cases (%d sums, %d products of each network), paths %s, far %d, differences %d'
          % (len(cases), sum(1 for c in cases if c[0] == 'sum'), sum(1 for c in cases if c[0] == 'mul'),
             dict(sorted(paths.items())), sum(int(l.split('|')[2].split()[1]) for l in out if l), bad))
    print('  P_hyp on add_k (m = k - 1, k = 3, 4) results: %d checked, %d false' % (nP[0], nP[1]))
    print('exit %d' % (1 if bad else 0))
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
