"""Sampled measurements of the generic product before and after its repair (README, section 13), in
binary64 (or another format), in exact rational arithmetic; the operands and classes of sample.py.

    python3 sample_mul.py [--p 53 --emin -1074] [--n N] [--procs P] [--ks 2,3,4,5,6,8] [--seed S]
                          [--flags F1,F2,...]

For each k, class and lane of the interval product (lane 1: both operands of nonnegative value,
tails not positive; lane 2: the mirror, as sample.py), the excess E = value - exact of mul_k and of
mul_kv with each of the given flags (mulfix.py; default: the repair, mulfix.REPAIRED), and at k = 4
of the experimental qmul, as E/(u^k|v|) over the
samples with |v| >= 2^(emin + p(k+1)): the 99th percentile and the largest. Every result is checked
to be an upper bound with numbers of the format, later limbs not positive and the last pair
upper-normalized (qmul: the first three only); the column "not canonical" counts the results the
invariant's test would send to the fallback.
"""
import argparse
import os
import random
import sys
import zlib
from multiprocessing import Pool

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from upk import Fmt, Ops, Q, mul_k, qmul, canonical, val, neg_list  # noqa: E402
from sample import draw, canon_of, pct  # noqa: E402
from mulfix import mul_kv, REPAIRED  # noqa: E402

CLASSES = ['random', 'far', 'cancel_partial', 'cancel_1', 'cancel_deep', 'tiny']


def one(job):
    k, cls, seed, n, prec, emin, flags = job
    f = Fmt(prec, emin)
    rng = random.Random(seed)
    uk = f.u ** k
    T = Q(2) ** (f.emin + f.p * (k + 1))
    algs = [('mul_k', lambda o, x, y: mul_k(o, x, y))]
    for fl in flags:
        algs.append(('flags %d' % fl, lambda o, x, y, fl=fl: mul_kv(o, x, y, fl)))
    if k == 4:
        algs.append(('qmul', lambda o, x, y: qmul(o, x, y)))
    out = {}
    for _ in range(n):
        X, Y = draw(f, k, cls, rng)
        lanes = {1: (canon_of(f, abs(X), k), canon_of(f, abs(Y), k)),
                 2: (neg_list(canon_of(f, -abs(X), k)), canon_of(f, -abs(Y), k))}
        for lane, (x, y) in lanes.items():
            exact = val(x) * val(y)
            for name, fn in algs:
                z = fn(Ops(f), x, y)
                rec = out.setdefault((name, lane), [[], 0, 0])
                ok = all(f.isnum(t) for t in z) and all(t <= 0 for t in z[1:]) and val(z) >= exact
                if name != 'qmul':
                    ok = ok and f.ru(z[-2] + z[-1]) == z[-2]
                if not ok:
                    rec[2] += 1
                    continue
                if not canonical(f, z):
                    rec[1] += 1
                if abs(exact) >= T:
                    rec[0].append(float((val(z) - exact) / (uk * abs(exact))))
    return (k, cls, out)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--p', type=int, default=53)
    ap.add_argument('--emin', type=int, default=-1074)
    ap.add_argument('--n', type=int, default=2000)
    ap.add_argument('--procs', type=int, default=8)
    ap.add_argument('--ks', default='2,3,4,5,6,8')
    ap.add_argument('--seed', type=int, default=2026)
    ap.add_argument('--flags', default=str(REPAIRED), help='the variants of mulfix.mul_kv, comma-separated')
    a = ap.parse_args()
    ks = [int(t) for t in a.ks.split(',')]
    flags = tuple(int(t) for t in a.flags.split(','))
    chunk = max(1, a.n // 50)
    jobs = []
    for k in ks:
        for cls in CLASSES:
            for c in range(0, a.n, chunk):
                seed = zlib.crc32(("mul %d %d %s %d" % (a.seed, k, cls, c)).encode())
                jobs.append((k, cls, seed, min(chunk, a.n - c), a.p, a.emin, flags))
    agg = {}
    with Pool(a.procs) as pool:
        for k, cls, out in pool.imap_unordered(one, jobs):
            for key, rec in out.items():
                r = agg.setdefault((k,) + key + (cls,), [[], 0, 0])
                r[0] += rec[0]
                r[1] += rec[1]
                r[2] += rec[2]
    print("format p=%d emin=%d, %d samples per (k, class), both lanes of the interval product" % (a.p, a.emin, a.n))
    print("E/(u^k|v|) over the samples with |v| >= 2^(emin + p(k+1)): 99th percentile, largest")
    print("| k | network | lane | class | p99 | max | not canonical | violations |")
    print("|---|---|---|---|---|---|---|---|")
    order = {'mul_k': -1, 'qmul': 1000}
    order.update({'flags %d' % fl: fl for fl in flags})
    for key in sorted(agg, key=lambda t: (t[0], order[t[1]], t[2], CLASSES.index(t[3]))):
        k, name, lane, cls = key
        v, nc, bad = agg[key]
        print("| %d | %s | %d | %s | %.3g | %.3g | %d | %d |" % (
            k, name, lane, cls, pct(v, 0.99), max(v) if v else float('nan'), nc, bad))
    print()
    print("The largest over the classes, per lane:")
    print("| k | network | lane 1 | lane 2 |")
    print("|---|---|---|---|")
    for k in ks:
        for name in sorted({t[1] for t in agg if t[0] == k}, key=lambda s: order[s]):
            cells = []
            for lane in (1, 2):
                vals = [x for key, r in agg.items() if key[:3] == (k, name, lane) for x in r[0]]
                cells.append("%.3g" % max(vals) if vals else "-")
            print("| %d | %s | %s | %s |" % (k, name, cells[0], cells[1]))


if __name__ == '__main__':
    main()
