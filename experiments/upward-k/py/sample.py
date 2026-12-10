"""Sampled measurements of the generic k-limb round-up sum and product, and of the two-lane ball,
in binary64 (p = 53, emin = -1074, no overflow) or another format, in exact rational arithmetic.

    python3 sample.py [--p 53 --emin -1074] [--n N] [--procs P] [--ks 2,3,4] [--seed S]

For each k and each class of operands, N samples: canonical operands (each limb the rounding up of
the rest of an exact rational, so the invariant holds), the network's result checked (an upper bound,
numbers of the format, later limbs not positive, the last pair upper-normalized), the invariant, the
fallback's path, and the excess E = value - exact as ratios to u^k |v| and u^k (|x| + |y|). For the
ball: the spread w of the two lanes, a bound of the centre's error, as w / (u^k |v|). Prints one table
row per (k, algorithm, class): the maxima, the 99th percentile and the count of results that are not
canonical.
"""
import argparse
import math
import os
import random
import sys
import zlib
from multiprocessing import Pool

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from upk import (Fmt, Ops, Q, add_k, mul_k, qadd_accurate, qmul, canonical, safe, val, neg_list,  # noqa: E402
                 spread, add_r, pair_mul)

ARGS = None  # the parsed arguments (main only; the workers get the format in each job)


def rnum(f, e, rng):
    m = rng.randint(2 ** (f.p - 1), 2 ** f.p - 1)
    return Q(m) * Q(2) ** (e - f.p + 1)


def rreal(f, e, rng, bits=None):
    """A random rational near 2^e with far more bits than k limbs hold (a random sign)."""
    bits = bits or 6 * f.p
    return rng.choice([-1, 1]) * Q(rng.randint(2 ** (bits - 1), 2 ** bits - 1)) * Q(2) ** (e - bits + 1)


def canon_of(f, V, k):
    z, r = [], Q(V)
    for _ in range(k):
        h = f.ru(r)
        z.append(h)
        r -= h
    return z


def draw(f, k, cls, rng):
    bits = max(6, k + 3) * f.p   # more bits than the k limbs hold
    """Two exact rationals (X, Y) of the class; the operands are their canonical expansions."""
    ex = rng.randint(-40, 40)
    X = rreal(f, ex, rng, bits)
    if cls == 'random':
        Y = rreal(f, ex + rng.randint(-20, 20), rng, bits)
    elif cls == 'far':                 # magnitudes far apart: the heads' error is not a number
        Y = rreal(f, ex - rng.randint(f.p + 2, 5 * f.p), rng, bits)
        if rng.random() < 0.5:
            X, Y = Y, X
    elif cls == 'cancel_partial':      # a cancellation of 1 to p - 1 bits
        Y = -X * (1 + Q(rng.choice([-1, 1]), 2 ** rng.randint(1, f.p - 1)) * Q(rng.randint(1, 2 ** 20), 2 ** 20))
    elif cls == 'cancel_1':            # the heads cancel: the result at level 1 of the operands
        Y = -X + X * Q(2) ** (-f.p - rng.randint(0, f.p // 2)) * Q(rng.randint(-2 ** 30, 2 ** 30), 2 ** 30)
    elif cls == 'cancel_deep':         # two levels or more cancel
        lv = rng.randint(2, max(2, k))
        Y = -X + X * Q(2) ** (-lv * f.p - rng.randint(0, f.p // 2)) * Q(rng.randint(-2 ** 30, 2 ** 30), 2 ** 30)
    elif cls == 'tiny':                # near the underflow threshold
        e = f.emin + f.p * k + rng.randint(-f.p, 2 * f.p)
        X = rreal(f, e, rng, bits)
        Y = rreal(f, e + rng.randint(-f.p, f.p), rng, bits)
    else:
        raise ValueError(cls)
    return X, Y


def one(job):
    k, cls, seed, n, prec, emin = job
    f = Fmt(prec, emin)
    rng = random.Random(seed)
    uk = f.u ** k
    # each algorithm: (name, function of (o, x, y) -> z, which operands); the operands are the
    # canonical expansions of X and Y ('xy'), of |X| and |Y| ('pos': the first lane of the interval
    # product), or -(expansion of -|X|) and the expansion of -|Y| ('neg': its second lane)
    algs = [('add_k', lambda o, x, y: add_k(o, x, y), 'xy'),
            ('add_k m=k-2', lambda o, x, y: add_k(o, x, y, k - 2), 'xy')]
    if k == 4:
        algs.append(('qadd_accurate', lambda o, x, y: qadd_accurate(o, x, y), 'xy'))
    algs += [('add_k(x, -y) naive', lambda o, x, y: add_k(o, x, neg_list(y)), 'xy'),
             ('mul_k lane 1', lambda o, x, y: mul_k(o, x, y), 'pos'),
             ('mul_k lane 2', lambda o, x, y: mul_k(o, x, y), 'neg'),
             ('mul_k any signs', lambda o, x, y: mul_k(o, x, y), 'xy')]
    if k == 4:
        algs.append(('qmul lane 1', lambda o, x, y: qmul(o, x, y), 'pos'))
    algs.append(('ball_B naive spread', None, 'xy'))
    if k == 1:
        algs = [a for a in algs if 'm=k-2' not in a[0]]
    out = {}
    T = Q(2) ** (f.emin + f.p * (k + 1))     # |v| at least this: far from underflow

    def fl(q):
        return float(q) if q < Q(10) ** 300 else float('inf')

    def record(name, E, exact, S, w=None):
        rec = out.setdefault(name, [[], [], 0, 0, 0, 0.0, 0.0])
        if abs(exact) >= T:
            rec[0].append(fl(E / (uk * abs(exact))))
        if S != 0:
            rec[1].append(fl(E / (uk * S)))
        rec[5] = max(rec[5], fl(E / (uk * abs(exact) + f.eta)))
        rec[6] = max(rec[6], rec[5])   # after the fallback (raised below when the fallback runs)
        return rec

    for _ in range(n):
        X, Y = draw(f, k, cls, rng)
        ops = {'xy': (canon_of(f, X, k), canon_of(f, Y, k)),
               'pos': (canon_of(f, abs(X), k), canon_of(f, abs(Y), k)),
               'neg': (neg_list(canon_of(f, -abs(X), k)), canon_of(f, -abs(Y), k))}
        for name, fn, which in algs:
            o = Ops(f)
            x, y = ops[which]
            if name == 'ball_B naive spread':
                z = add_k(o, x, y)
                nn = add_k(o, neg_list(x), neg_list(y))
                w = spread(o, z, nn)
                exact = val(x) + val(y)
                E = val(z) - exact
                assert w >= E >= 0
                record(name, w, exact, abs(val(x)) + abs(val(y)))
                continue
            z = fn(o, x, y)
            if 'mul' in name:
                exact = val(x) * val(y)
                S = abs(exact)
            elif 'naive' in name:
                exact = val(x) - val(y)
                S = abs(val(x)) + abs(val(y))
            else:
                exact = val(x) + val(y)
                S = abs(val(x)) + abs(val(y))
            ok = all(f.isnum(t) for t in z) and all(t <= 0 for t in z[1:]) and val(z) >= exact
            if name not in ('qadd_accurate', 'qmul lane 1') and k >= 2:
                ok = ok and f.ru(z[-2] + z[-1]) == z[-2]
            if not ok:
                out.setdefault(name, [[], [], 0, 0, 0, 0.0, 0.0])[4] += 1
                continue
            rec = record(name, val(z) - exact, exact, S)
            if not canonical(f, z):
                rec[2] += 1
                zs, path = safe(Ops(f), z)
                rec[3] += path == 3
                assert canonical(f, zs) and val(zs) >= exact
                rec[6] = max(rec[6], fl((val(zs) - exact) / (uk * abs(exact) + f.eta)))
    return (k, cls, out)


def pct(v, q):
    if not v:
        return float('nan')
    v = sorted(v)
    return v[min(len(v) - 1, int(math.ceil(q * len(v))) - 1)]


def main():
    global ARGS
    ap = argparse.ArgumentParser()
    ap.add_argument('--p', type=int, default=53)
    ap.add_argument('--emin', type=int, default=-1074)
    ap.add_argument('--n', type=int, default=2000)
    ap.add_argument('--procs', type=int, default=8)
    ap.add_argument('--ks', default='2,3,4')
    ap.add_argument('--classes', default='random,far,cancel_partial,cancel_1,cancel_deep,tiny')
    ap.add_argument('--seed', type=int, default=2026)
    ARGS = ap.parse_args()
    ks = [int(t) for t in ARGS.ks.split(',')]
    classes = ARGS.classes.split(',')
    chunk = max(1, ARGS.n // 50)
    jobs = []
    for k in ks:
        for cls in classes:
            for c in range(0, ARGS.n, chunk):
                seed = zlib.crc32(("%d %d %s %d" % (ARGS.seed, k, cls, c)).encode())
                jobs.append((k, cls, seed, min(chunk, ARGS.n - c), ARGS.p, ARGS.emin))
    agg = {}
    with Pool(ARGS.procs) as pool:
        for k, cls, out in pool.imap_unordered(one, jobs):
            for name, rec in out.items():
                a = agg.setdefault((k, name, cls), [[], [], 0, 0, 0, 0.0, 0.0])
                a[0] += rec[0]
                a[1] += rec[1]
                a[2] += rec[2]
                a[3] += rec[3]
                a[4] += rec[4]
                a[5] = max(a[5], rec[5])
                a[6] = max(a[6], rec[6])
    print("format p=%d emin=%d, %d samples per (k, class)" % (ARGS.p, ARGS.emin, ARGS.n))
    print("E: the excess of the result over the exact value (for the ball: the spread w, which bounds it);")
    print("E/(u^k|v|) over the samples with |v| >= 2^(emin + p(k+1)); E/(u^k|v| + eta) over all.")
    print("| k | algorithm | class | E/(u^k|v|) p99 | max | E/(u^k(|x|+|y|)) max | E/(u^k|v| + eta) max | not canonical | to two limbs | violations | after the fallback: E/(u^k|v| + eta) max |")
    print("|---|---|---|---|---|---|---|---|---|---|---|")
    for (k, name, cls) in sorted(agg, key=lambda t: (t[0], t[1], classes.index(t[2]))):
        a = agg[(k, name, cls)]
        print("| %d | %s | %s | %.3g | %.3g | %.3g | %.3g | %d | %d | %d | %.3g |" % (
            k, name, cls, pct(a[0], 0.99), max(a[0]) if a[0] else float('nan'), max(a[1]) if a[1] else float('nan'),
            a[5], a[2], a[3], a[4], a[6]))


if __name__ == '__main__':
    main()
