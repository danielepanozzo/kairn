"""EXPERIMENT (step E3), a development aid: test the soundness of the clause set of e3gen.py. Runs the
network at a concrete precision on random normalized inputs, computes every variable, checks every
clause, and prints the violated rule tags with an example."""
# e3sound.py P SAMPLES [SEED]
import sys, random
from fractions import Fraction
from e3gen import build, NET
P = int(sys.argv[1]); NS = int(sys.argv[2]); seed = int(sys.argv[3]) if len(sys.argv) > 3 else 1
random.seed(seed)
K = 600
def mag(x): return abs(x).bit_length() - K
def vv(x): x = abs(x); return (x & -x).bit_length() - 1 - K
def rn(x):
    if x == 0: return 0
    M = mag(x); sh = M - P + K
    if sh <= 0: return x
    a = abs(x); q, r = a >> sh, a & ((1 << sh) - 1); half = 1 << (sh - 1)
    if r > half or (r == half and q & 1): q += 1
    return (q << sh) * (1 if x > 0 else -1)
def attrs(x):
    if x == 0: return {'Z': 1, 'S': 0, 'M': 0, 'V': 0, 'H': 0, 'N': 0, 'L': 0}
    M, V = mag(x), vv(x)
    pw = (M - 1 == V)
    H = M - 1 if pw else M
    q = (1 << (M + K)) - abs(x); N = q.bit_length() - 1 - K
    r = abs(x) - (1 << (M - 1 + K)); L = (V - 1) if r == 0 else r.bit_length() - K
    return {'Z': 0, 'S': 1 if x > 0 else 0, 'M': M, 'V': V, 'H': H, 'N': N, 'L': L}
def rand_fmt(e):
    m = random.randint(1 << (P - 1), (1 << P) - 1)
    k = random.random()
    if k < 0.15: m = 1 << (P - 1)
    elif k < 0.3: m = (1 << P) - 1
    elif k < 0.4: m = (1 << (P - 1)) + 1
    return random.choice((1, -1)) * (m << (e + K))
def expansion(e0):
    X = 0
    e = e0
    for i in range(5):
        X += rand_fmt(e)
        e -= P + random.choice((0, 0, 1, 2, 3, 5, P))
        if random.random() < 0.1: break
    xs = []
    for i in range(4):
        v = rn(X); xs.append(v); X -= v
    return xs
def normalized(xs):
    return all(rn(xs[i] + xs[i + 1]) == xs[i] for i in range(3)) and all(rn(v) == v for v in xs)
G, regs, info = build()
gidx = {n: i for i, n in enumerate(G.names)}
bad = {}
cnt = 0
while cnt < NS:
    xs = expansion(random.randint(-3, 3))
    k = random.random()
    if k < 0.3:
        ys = [-v for v in xs]
        j = random.randint(0, 3); ys[j] = rn(ys[j] + rand_fmt(mag(xs[j]) - 2 * P - random.randint(0, 2)) if xs[j] else 0)
        X = sum(ys); ys = []
        for i in range(4):
            v = rn(X); ys.append(v); X -= v
    elif k < 0.6:
        ys = expansion((mag(xs[0]) - P + random.randint(-3, 3)) if xs[0] else 0)
    else:
        ys = expansion(random.randint(-P - 3, 3))
    if random.random() < 0.1: ys = [0, 0, 0, 0]
    if not (normalized(xs) and normalized(ys)): continue
    cnt += 1
    vals = {}
    for i in range(4): vals['x%d' % i] = xs[i]; vals['y%d' % i] = ys[i]
    for (t, kd, a, b, c, s, e) in info:
        vals[c] = vals[a] + vals[b]; vals[s] = rn(vals[c]); vals[e] = vals[c] - vals[s]
    sig = [0] * len(G.names)
    for r, x in vals.items():
        at = attrs(x)
        for k2, v in at.items():
            n = k2 + r
            if n in gidx: sig[gidx[n]] = v
    for (tag, lits) in G.clauses:
        ok = False
        for l in lits:
            x, y, c0, c1 = G.alist[abs(l) - 1]
            tv = sig[x] - sig[y] <= c0 + c1 * P
            if (l > 0) == tv: ok = True; break
        if not ok:
            if tag not in bad:
                bad[tag] = (lits, {G.names[G.alist[abs(l)-1][0]] for l in lits} | {G.names[G.alist[abs(l)-1][1]] for l in lits})
            bad.setdefault(tag + '#', 0)
            bad[tag + '#'] = bad.get(tag + '#', 0) + 1
print('p=%d samples %d' % (P, cnt))
for k, v in sorted(bad.items()):
    if not k.endswith('#'): print(k, bad[k + '#'], sorted(v[1])[:12])
