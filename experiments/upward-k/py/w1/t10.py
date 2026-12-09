# Structural facts of the passes on add_k outputs:
#  (a) the tail z[1:] is canonical (strong) before every pass;
#  (b) at every failing pass, z0 + z1 is a number of F (the top two_sum has zero error);
#  (c) the number of trailing zeros grows by one at every failing pass;
#  (d) z^(0) (the network's result), when it fails, has a zero last limb.
import os, sys, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from sim import *

seed = int(sys.argv[1]); p = int(sys.argv[2]); k = int(sys.argv[3]); N = int(sys.argv[4])
random.seed(seed)
f = F(p)
SC = 40 + p * (k + 3)
cnt = dict(fail=0, a=0, b=0, c=0, d=0, passes_max=0)
def tz(z):
    n = 0
    for a in reversed(z[1:]):
        if a == 0: n += 1
        else: break
    return n
for trial in range(N):
    X = random.randint(1 << (SC - 1), 1 << SC) * random.choice([1, -1])
    j = random.randint(0, k + 1)
    sh = SC - p * j - random.randint(-2, p + 2)
    D = random.randint(-(1 << max(sh, 0)), 1 << max(sh, 0)) if sh > 0 else random.randint(-3, 3)
    if random.random() < 0.3:
        X = f.ru(X) + f.ru(random.randint(-(1 << (SC - p)), 1 << (SC - p)))
    x = peel(f, X, k); y = peel(f, -X + D, k)
    if random.random() < 0.5:
        # random canonical operands as well (not peeled from one real)
        x = rand_canonical(f, k, SC); y = [-a for a in x]
        y = peel(f, -sum(x) + random.randint(-(1 << max(1, sh)), 1 << max(1, sh)), k)
    z = add_k(f, x, y)
    if not failing(f, z): continue
    cnt['fail'] += 1
    if z[-1] != 0: cnt['d'] += 1
    n = 0
    while failing(f, z):
        if not all(strong_ok(f, z)[1:]): cnt['a'] += 1
        if not f.isnum(z[0] + z[1]): cnt['b'] += 1
        z2 = renorm(f, z, k)
        if failing(f, z2) and tz(z2) <= tz(z): cnt['c'] += 1
        z = z2; n += 1
    cnt['passes_max'] = max(cnt['passes_max'], n)
print('p', p, 'k', k, cnt)
