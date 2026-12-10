# One-pass property: for c = [c0, c1..cn] (tail <= 0, numbers of F), P = renorm two_sum (.) (n+1):
#   GOOD(c): P(c) canonical, or (tail of P(c) canonical, head of P(c) a multiple of ulp(second),
#            and nz(P(c)) < nz(c)).
# Which classes of c satisfy it?  Also: renorm [v, 0, t2..tk] == renorm [v, t2..tk].
import os, sys, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from sim import *

def ulp(f, x):
    if x == 0: return 1
    return 1 << f.q(x)

def nz(z):
    n = len(z) - 1
    while n >= 1 and z[n] == 0: n -= 1
    return n   # index of the last nonzero tail limb (0 if the tail is all zero)

def good(f, c):
    k = len(c)
    z = renorm(f, c, k)
    if not failing(f, z): return True, 'canon'
    tail_ok = all(strong_ok(f, z[1:]))
    head_ok = z[0] % ulp(f, z[1]) == 0
    if tail_ok and head_ok and nz(z) < nz(c): return True, 'shift'
    return False, (tail_ok, head_ok, nz(z), nz(c))

seed = int(sys.argv[1]); p = int(sys.argv[2]); N = int(sys.argv[3])
random.seed(seed)
f = F(p)
res = {}
pad_bad = 0
for cls in ('arbitrary', 'head_mult', 'leveled', 'leveled_head_mult', 'addk'):
    bad = 0; tot = 0; ex = None
    for trial in range(N):
        k = random.randint(3, 6)
        if cls == 'addk':
            SC = 40 + p * (k + 3)
            X = random.randint(1 << (SC - 1), 1 << SC) * random.choice([1, -1])
            j = random.randint(0, k + 1)
            sh = SC - p * j - random.randint(-2, p + 2)
            D = random.randint(-(1 << max(sh, 0)), 1 << max(sh, 0)) if sh > 0 else random.randint(-3, 3)
            x = peel(f, X, k); y = peel(f, -X + D, k)
            s0, t, b = add_k_b(f, x, y)
            if b[1] != 0: continue
            c = [b[0]] + b[2:]
            if renorm(f, b, k) != renorm(f, c, k): pad_bad += 1
        else:
            top = 60
            if cls.startswith('leveled'):
                c1 = -rand_num(f, 20, top, sign=1)
                tail = [c1]
                for i in range(k - 2):
                    qq = ulp(f, tail[-1])
                    m = random.choice([1, 2, 3, 4, 8, 16])
                    tail.append(-rand_num(f, 0, max(0, (qq * m).bit_length() - 1), sign=1))
            else:
                tail = [-rand_num(f, 0, top, sign=1) for _ in range(k - 1)]
            c0 = rand_num(f, 0, top + 2)
            if cls.endswith('head_mult'):
                u1 = ulp(f, tail[0]); c0 = (c0 // u1) * u1
                if not f.isnum(c0): continue
            c = [c0] + tail
        tot += 1
        ok, why = good(f, c)
        if not ok:
            bad += 1
            if ex is None: ex = (c, renorm(f, c, len(c)), why)
    print('%-18s total %6d  not GOOD %6d' % (cls, tot, bad), ('example: %s -> %s %s' % ([lg(a) for a in ex[0]], [lg(a) for a in ex[1]], ex[2])) if ex else '')
print('padding identity failures:', pad_bad)
