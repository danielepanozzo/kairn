# Where the excess of the counterexamples (cex_families.py) comes from: the network's steps in
# exact integer arithmetic (sim.py), at k = 3 and 4, p = 8 and 53. Printed, per case, as multiples
# of v: the cascade's excess over the heads' error (s0 + sum c - x0 - y0), the bottom level's
# rounding (RU-sum of its terms L minus their exact sum; the levels above it are exact,
# UpkPasses.levels_exact), the head step's (v, g = two_sum(s0, t1): v + g - s0 - t1), the first
# renormalization's (its result minus its input's sum), and the guard's passes (exact under the
# invariant, UpkPasses.pass_step). Exit 1 if the parts do not add up to the excess.
import os, sys
from fractions import Fraction as Q
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from sim import F, heads, two_sum, two_sum_nonpos, rusum_left, renorm, canonical
import cex_families

def network_parts(f, x, y):
    k = len(x)
    s0, cs = heads(f, x[0], y[0], k - 1)
    S, E = [None] * k, [None] * k
    for i in range(1, k):
        S[i], E[i] = two_sum_nonpos(f, x[i], y[i])
    carries = []
    t = [None] * (k + 1)
    for j in range(1, k):
        L = [cs[j - 1], S[j]] + ([E[j - 1]] if j >= 2 else []) + carries
        acc = L[0]; carries = []
        for term in L[1:]:
            acc, err = two_sum_nonpos(f, acc, term)
            carries.append(err)
        t[j] = acc
    Lk = [E[k - 1]] + carries
    t[k] = rusum_left(f, Lk)
    v, g = two_sum(f, s0, t[1])
    b = [v, g] + t[2:k + 1]
    z = renorm(f, b, k)
    return dict(cascade=s0 + sum(cs) - x[0] - y[0], bottom=t[k] - sum(Lk),
                head=v + g - s0 - t[1], renorm=sum(z) - sum(b), z=z)

ok = True
for k in (3, 4):
    for p in (8, 53):
        f = F(p)
        x, y, e = cex_families.as_counts(k, p)
        exact = sum(x) + sum(y)
        d = network_parts(f, x, y)
        z = d['z']
        w, n = z, 0
        while not canonical(f, w) and n < 4 * k:
            w = renorm(f, w, k, top=two_sum); n += 1
        parts = [d['cascade'], d['bottom'], d['head'], d['renorm'], sum(w) - sum(z)]
        print('k=%d p=%d: excess/v = %s = cascade %s + bottom level %s + head step %s + first renorm %s + %d pass(es) %s'
              % (k, p, Q(sum(w) - exact, exact), *[Q(c, exact) for c in parts[:4]], n, Q(parts[4], exact)))
        ok = ok and sum(parts) == sum(w) - exact
sys.exit(0 if ok else 1)
