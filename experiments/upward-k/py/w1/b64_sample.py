"""Samples of the guarded k-limb sum and product in large precisions (binary64 by default), exact.

    python3 b64_sample.py OP K GEN N [--p 53] [--emin -1074] [--m M] [--procs 8] [--seed 1] [--iters 300]

OP: sum (add_k, m = k - 1 unless --m), mul (the probe's mul_k), mulr (the repaired mul_kv, flags 9).
GEN, for the sum:
  walk    deep cancellations built level by level: x_0 + y_0 = j ulp(x_0), then at each level limbs of
          x and y (each within its canonical range, at random alignments, sometimes zero) whose sum
          cancels most of the remainder; the cancellation depth is random, up to about k + 2 levels;
  family  randomized members of the cex3/cex4 families (their constants and offsets drawn at random);
  random  random canonical operands, dense or sparse tails, heads of random signs and ratio;
  climb   a hill climb from walk and family seeds: mutate one limb at a time (a few units of its
          last place, or a fresh value in its canonical range), keep the mutation if the operands stay
          canonical and the objective does not decrease; the objectives alternate between
          E/(u^(k+1) S) and E/(u^k |v|) (the latter restricted to |v| > u S, depth 0);
  climbv  the same climb on E/(u^k |v|) at any depth (the search for errors of order one in v);
for the products: random (heads in [1, 2), dense or sparse tails, both lanes), pow2 (heads at or just
below a power of two, sparse tails), full (every tail just below the largest its canonical range
allows, about one ulp of the limb above: the shape of the exhaustive worst cases; heads of few bits)
and climb (on E/(u^k |v|), from random seeds; climbf: from full seeds).
Every case runs through the exact model ../upk.py (wk.run_sum / wk.run_mul: the network, then the
guard), N cases in all (for climb: N seeds of --iters steps). Reported: as cpp/wide.cpp (the least
constants of each claim over the far cases, by depth, the guard's paths), with the worst cases.
"""
import argparse
import math
import multiprocessing as mp
import random
import sys
from fractions import Fraction as Q

import wk
import upk

ND = 12


def rnum(fm, e, sign=1):
    """A random number of the format in [2^e, 2^(e+1)) with the given sign."""
    m = random.randint(2 ** (fm.p - 1), 2 ** fm.p - 1)
    return sign * Q(m) * Q(2) ** (e - fm.p + 1)


def lg(a):
    a = abs(Q(a))
    return a.numerator.bit_length() - a.denominator.bit_length() - (1 if Q(2) ** (a.numerator.bit_length() - a.denominator.bit_length()) > a else 0)


def clip_tail(fm, prev, t):
    """t (<= 0) if it is in the canonical range below prev, else 0."""
    if t > 0:
        return Q(0)
    g = fm.gap_below(prev) if prev != 0 else 0
    return t if -t < g else Q(0)


def to_num(fm, a, up=None):
    if up is None:
        up = random.random() < 0.5
    return fm.ru(a) if up else fm.rd(a)


def gen_walk(fm, k):
    s = random.choice([1, -1])
    x0 = rnum(fm, -1, s)
    ul = Q(2) ** fm.ulp_exp(x0)
    j = random.choice([1, 1, 1, 2, 3, -1]) if random.random() < 0.9 else random.randint(1, 2 ** min(fm.p - 2, 6))
    y0 = fm.ru(-x0 + j * ul)
    x, y = [x0], [y0]
    R = x0 + y0
    for i in range(1, k):
        # choose which operand carries the bulk, the split and a residual at a random deeper scale
        r = random.random()
        if R > 0 and r < 0.8:
            alpha = Q(random.randint(1, 255), 256)
            a = clip_tail(fm, x[-1], to_num(fm, -R * alpha))
            # residual: up to a few levels down
            eps = Q(random.randint(-2 ** 10, 2 ** 10), 2 ** 10) * R * Q(2) ** (-fm.p * random.randint(1, 2) - random.randint(0, fm.p))
            b = clip_tail(fm, y[-1], to_num(fm, -R - a + eps))
            if random.random() < 0.5:
                a, b = clip_tail(fm, x[-1], b), clip_tail(fm, y[-1], a)
        else:
            # an unrelated limb: random within the canonical range (dense or sparse)
            def anyt(prev):
                if prev == 0 or random.random() < 0.15:
                    return Q(0)
                g = fm.gap_below(prev)
                e = lg(g) - 1 - random.choice([0, 0, 1, 2, fm.p, 2 * fm.p])
                return clip_tail(fm, prev, -rnum(fm, e))
            a, b = anyt(x[-1]), anyt(y[-1])
        x.append(a)
        y.append(b)
        R = R + a + b
    return x, y


def gen_family(fm, k):
    p = fm.p
    P = Q(2) ** p
    t = Q(2)
    a = random.randint(2 ** (p - 1), 2 ** p - 2)
    q = random.randint(2, min(p - 1, 8))
    rho = Q(random.randint(1, 2 ** q - 1), 2 ** q)
    c = [random.randint(-60, 60) for _ in range(4)]
    o = [random.randint(-3, 3) for _ in range(4)]
    if k == 3:
        x = [-a * t ** -p, -(2 + rho) * t ** (-2 * p), -(P - c[0]) * t ** (-4 * p - 2 + o[0])]
        y = [(a + 1) * t ** -p, -(P - c[1]) * t ** (-2 * p), -((1 - rho) * P - Q(c[2], 4)) * t ** (-3 * p + o[1])]
    else:
        x = [-a * t ** -p, -(2 + rho) * t ** (-2 * p), -(P + c[0]) * t ** (-4 * p - 3 + o[0]), -(P - c[3]) * t ** (-5 * p - 3 + o[2])]
        y = [(a + 1) * t ** -p, -(P - c[1]) * t ** (-2 * p), -((1 - rho) * P - Q(c[2], 4)) * t ** (-3 * p + o[1]),
             -(P - 5 + c[3] // 4) * t ** (-4 * p - 3 + o[3])]
    x = [to_num(fm, b, True) for b in x]
    y = [to_num(fm, b, True) for b in y]
    if random.random() < 0.5:
        x, y = [-b for b in x], [-b for b in y]   # not canonical in general (tails >= 0): filtered
    return x, y


def gen_random(fm, k):
    def one(head_e):
        z = [rnum(fm, head_e, random.choice([1, -1]))]
        sparse = random.random() < 0.4
        for _ in range(1, k):
            if random.random() < 0.1:
                z.append(Q(0))
                continue
            g = fm.gap_below(z[-1]) if z[-1] != 0 else 0
            if g == 0:
                z.append(Q(0))
                continue
            e = lg(g) - 1 - (random.randint(0, 2 * fm.p) if sparse else random.randint(0, 2))
            z.append(clip_tail(fm, z[-1], -rnum(fm, e)))
        return z
    return one(0), one(-random.randint(0, 3 * fm.p))


def gen_mul(fm, k, kind):
    def one(sign):
        if kind == 'pow2':
            h = Q(1) if random.random() < 0.5 else Q(2) - Q(2) ** (1 - fm.p) * random.randint(1, 3)
        elif kind == 'full' and random.random() < 0.7:
            b = random.randint(1, 6)
            h = 1 + Q(random.randint(0, 2 ** b - 1), 2 ** b)
        else:
            h = rnum(fm, 0)
        z = [sign * h]
        sparse = kind == 'pow2' or (kind == 'random' and random.random() < 0.5)
        for _ in range(1, k):
            if kind != 'full' and random.random() < 0.1:
                z.append(Q(0))
                continue
            g = fm.gap_below(z[-1]) if z[-1] != 0 else 0
            if g == 0:
                z.append(Q(0))
                continue
            if kind == 'full':
                t = -fm.rd(g * (1 - Q(random.randint(1, 255), 2 ** random.randint(8, 3 * fm.p // 2 + 8))))
                z.append(clip_tail(fm, z[-1], t))
                continue
            e = lg(g) - 1 - (random.randint(0, 3 * fm.p) if sparse else random.randint(0, 2))
            z.append(clip_tail(fm, z[-1], -rnum(fm, e)))
        return z
    lane = random.randint(0, 1)
    if lane == 0:
        return one(1), one(1), 0
    x, y = one(-1), one(-1)
    return [-b for b in x], y, 1


class Stats:
    def __init__(self):
        self.n = self.far = self.bad = self.big = self.v0 = self.v0pos = 0
        self.paths = {}
        self.ndep = [0] * ND
        self.w = {}   # name -> (ratio, case)

    def see(self, name, r, case):
        if name not in self.w or r > self.w[name][0]:
            self.w[name] = (r, case)

    def merge(self, o):
        self.n += o.n; self.far += o.far; self.bad += o.bad; self.big += o.big; self.v0 += o.v0; self.v0pos += o.v0pos
        for kk, vv in o.paths.items():
            self.paths[kk] = self.paths.get(kk, 0) + vv
        for i in range(ND):
            self.ndep[i] += o.ndep[i]
        for kk, (r, c) in o.w.items():
            self.see(kk, r, c)


def record(st, fm, k, x, y, r, isprod, lane=0):
    st.n += 1
    st.paths[r['path']] = st.paths.get(r['path'], 0) + 1
    E, v, S = r['E'], r['v'], r['S']
    if E < 0 or not upk.canonical(fm, r['zs']):
        st.bad += 1
        return
    if not r['far']:
        return
    st.far += 1
    case = (x, y, v, r['z'], r['zs'], r['path'])
    u = Q(1, 2 ** fm.p)
    uk = u ** k
    if v == 0:
        st.v0 += 1
        st.v0pos += E > 0
        return
    rel = float(E / (uk * abs(v)))
    pre = ('lane %d: ' % lane) if isprod else ''
    st.see(pre + 'E/(u^k|v|)', rel, case)
    st.see(pre + 'E/|v|', float(E / abs(v)), case)
    if 8 * E >= abs(v):
        st.big += 1
    if not isprod:
        st.see('E/(u^k S)', float(E / (uk * S)), case)
        st.see('E/(u^k|v| + u^(k+1) S)', float(E / (uk * abs(v) + uk * u * S)), case)
        d = min(wk.depth(S, v, fm.p), ND - 1)
        st.ndep[d] += 1
        st.see('depth %2d: E/(u^k|v|)' % d, rel, case)
        st.see('depth %2d: E/(u^(k+1) S)' % d, float(E / (uk * u * S)), case)


def run_one(fm, op, x, y, m):
    if op == 'sum':
        return wk.run_sum(fm, x, y, m)
    return wk.run_mul(fm, x, y, repaired=(op == 'mulr'))


def objective(fm, k, r, which):
    E, v, S = r['E'], r['v'], r['S']
    u = Q(1, 2 ** fm.p)
    if v == 0 or not r['far']:
        return -1.0
    if which == 0:
        return float(E / (u ** (k + 1) * S))
    if which == 1 and abs(v) > u * S:
        return float(E / (u ** k * abs(v)))
    if which == 2:
        return float(E / (u ** k * abs(v)))
    return -1.0


def mutate(fm, z):
    z = list(z)
    i = random.randrange(len(z))
    if z[i] == 0 and i > 0:
        g = fm.gap_below(z[i - 1]) if z[i - 1] != 0 else 0
        if g:
            z[i] = clip_tail(fm, z[i - 1], -rnum(fm, lg(g) - 1 - random.randint(0, fm.p)))
        return z
    ul = Q(2) ** fm.ulp_exp(z[i]) if z[i] != 0 else fm.eta
    if random.random() < 0.8:
        z[i] = fm.ru(z[i] + random.randint(-3, 3) * ul)
    elif i > 0:
        g = fm.gap_below(z[i - 1]) if z[i - 1] != 0 else 0
        z[i] = clip_tail(fm, z[i - 1], -rnum(fm, lg(g) - 1 - random.randint(0, 2 * fm.p))) if g else Q(0)
    return z


def worker(args):
    op, k, gen, n, p, emin, m, seed, iters = args
    random.seed(seed)
    fm = wk.TFmt(p, emin)
    base = upk.Fmt(p, emin)
    st = Stats()
    isprod = op != 'sum'
    done = 0
    while done < n:
        lane = 0
        if isprod:
            x, y, lane = gen_mul(base, k, gen if gen in ('pow2', 'full') else 'full' if gen == 'climbf' else 'random')
        elif gen == 'walk' or (gen in ('climb', 'climbv') and (k not in (3, 4) or random.random() < 0.6)):
            x, y = gen_walk(base, k)
        elif gen in ('family', 'climb', 'climbv'):
            if k not in (3, 4):
                raise SystemExit('the families are for k = 3 and 4')
            x, y = gen_family(base, k)
        else:
            x, y = gen_random(base, k)
        assert len(x) == k and len(y) == k
        # the mirror lane's first operand is the negation of an upper expansion
        if not (upk.canonical(base, [-b for b in x] if lane == 1 else x) and upk.canonical(base, y)):
            continue
        if isprod and (upk.val(x) == 0 or upk.val(y) == 0):
            continue
        r = run_one(fm, op, x, y, m)
        done += 1
        record(st, base, k, x, y, r, isprod, lane)
        if gen not in ('climb', 'climbv', 'climbf'):
            continue
        which = 2 if (isprod or gen == 'climbv') else random.choice([0, 1])
        best = objective(base, k, r, which)
        for _ in range(iters):
            if random.random() < 0.5:
                if isprod and lane == 1:
                    x2, y2 = [-b for b in mutate(base, [-b for b in x])], y
                else:
                    x2, y2 = mutate(base, x), y
            else:
                x2, y2 = x, mutate(base, y)
            if isprod and lane == 1:
                # the mirror lane's first operand is the negation of an upper expansion
                if not (upk.canonical(base, [-b for b in x2]) and upk.canonical(base, y2)):
                    continue
            elif not (upk.canonical(base, x2) and upk.canonical(base, y2)):
                continue
            if isprod and (upk.val(x2) == 0 or upk.val(y2) == 0):
                continue
            r2 = run_one(fm, op, x2, y2, m)
            record(st, base, k, x2, y2, r2, isprod, lane)
            o2 = objective(base, k, r2, which)
            if o2 >= best:
                x, y, best = x2, y2, o2
    return st


def fmt_case(p, case):
    x, y, v, z, zs, path = case
    f = wk.hexs if p == 53 else wk.shows
    return 'x = %s  y = %s  v = %s  network z = %s  guarded = %s  path %d' % (f(x), f(y), wk.show(v), f(z), f(zs), path)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('op')
    ap.add_argument('k', type=int)
    ap.add_argument('gen')
    ap.add_argument('n', type=int)
    ap.add_argument('--p', type=int, default=53)
    ap.add_argument('--emin', type=int, default=-1074)
    ap.add_argument('--m', type=int, default=None)
    ap.add_argument('--procs', type=int, default=8)
    ap.add_argument('--seed', type=int, default=1)
    ap.add_argument('--iters', type=int, default=300)
    a = ap.parse_args()
    per = (a.n + a.procs - 1) // a.procs
    jobs = [(a.op, a.k, a.gen, per, a.p, a.emin, a.m, a.seed * 1000 + i, a.iters) for i in range(a.procs)]
    with mp.Pool(a.procs) as pool:
        parts = pool.map(worker, jobs)
    st = Stats()
    for s in parts:
        st.merge(s)
    m = a.m if a.m is not None else a.k - 1
    print('b64_sample: op %s k %d%s gen %s p %d emin %d: %d cases (%s), far %d, violations %d'
          % (a.op, a.k, (' m %d' % m) if a.op == 'sum' else '', a.gen, a.p, a.emin, st.n,
             '%d seeds of %d steps' % (a.n, a.iters) if a.gen in ('climb', 'climbv', 'climbf') else 'drawn', st.far, st.bad))
    print('  guard paths (0 canonical; n after n passes; %d the two-limb normalization): %s'
          % (max(1, a.k - 2) + 1, dict(sorted(st.paths.items()))))
    print('  far, v = 0: %d (E > 0: %d); far, E >= |v|/8: %d' % (st.v0, st.v0pos, st.big))
    if a.op == 'sum':
        print('  by depth d = floor(log2(S/|v|)/p), far cases: %s' % ', '.join('%d: %d' % (d, c) for d, c in enumerate(st.ndep) if c))
    for name in sorted(st.w):
        r, case = st.w[name]
        print('  %-28s %.6g  %s' % (name, r, fmt_case(a.p, case)))
    print('exit %d' % (1 if st.bad else 0))
    sys.exit(1 if st.bad else 0)


if __name__ == '__main__':
    main()
