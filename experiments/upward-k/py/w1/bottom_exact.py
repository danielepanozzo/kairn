# A candidate repair, measured only: gather the bottom level k exactly too (two_sum_nonpos, as
# levels 1..k-1), and give its sum AND its errors to the renormalization, which sums nonpositive
# terms exactly; the only roundings left are then the head step's error and the renormalization's
# own (its top two_sum and its last rounded sum, both below the result's leading limbs).
# Compared with add_k (m = k - 1) on deep cancellations (the directed generator of check_P.py) and
# on the counterexample families, after the guard's passes (no fallback was needed), as the worst
# E/(u^k |v|), E = value - v, over results with |v| far above the subnormal range.
#   python3 bottom_exact.py seed p trials
import os, sys, random
from fractions import Fraction as Q
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from sim import F, heads, two_sum, two_sum_nonpos, rusum_left, renorm, canonical, peel, add_k
import cex_families

def add_k_bottom_exact(f, x, y):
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
    L = [E[k - 1]] + carries
    acc = L[0]; errs = []
    for term in L[1:]:
        acc, err = two_sum_nonpos(f, acc, term)
        errs.append(err)
    v, g = two_sum(f, s0, t[1])
    return renorm(f, [v, g] + t[2:k] + [acc] + errs, k)

def guard(f, z, k):
    w, n = z, 0
    while not canonical(f, w) and n < k - 2:
        w = renorm(f, w, k, top=two_sum); n += 1
    return w, canonical(f, w)

def main():
    seed, p, N = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    random.seed(seed)
    f = F(p)
    for k in (3, 4, 5):
        worst = {'add_k': Q(0), 'bottom_exact': Q(0)}
        fallback = {'add_k': 0, 'bottom_exact': 0}
        cases = []
        for trial in range(N):
            SC = 60 + p * (k + 4)
            X = random.randint(1 << (SC - 1), 1 << SC) * random.choice([1, -1])
            j = random.randint(0, k + 2)
            sh = SC - p * j - random.randint(-2, p + 2)
            D = random.randint(-(1 << sh), 1 << sh) if sh > 0 else random.randint(-3, 3)
            cases.append((peel(f, X, k), peel(f, -X + D, k)))
        if k in (3, 4):
            x, y, e = cex_families.as_counts(k, p) if p >= 8 else (None, None, None)
            if x:
                cases.append((x, y))
        for x, y in cases:
            v = sum(x) + sum(y)
            if abs(v) < 1 << (p + 4):
                continue
            for name, net in (('add_k', add_k), ('bottom_exact', add_k_bottom_exact)):
                z = net(f, x, y)
                w, ok = guard(f, z, k)
                if not ok:
                    fallback[name] += 1
                    continue
                E = sum(w) - v
                assert E >= 0
                worst[name] = max(worst[name], Q(E, abs(v)) * Q(2) ** (p * k))
        print('p %d k %d (%d cases): worst E/(u^k |v|): add_k %.4g, bottom exact %.4g; '
              'two-limb fallback needed: %d, %d'
              % (p, k, len(cases), float(worst['add_k']), float(worst['bottom_exact']),
                 fallback['add_k'], fallback['bottom_exact']))

def families():
    for k in (3, 4):
        for p in (8, 53):
            f = F(p)
            x, y, e = cex_families.as_counts(k, p)
            v = sum(x) + sum(y)
            out = []
            for net in (add_k, add_k_bottom_exact):
                w, ok = guard(f, net(f, x, y), k)
                out.append(Q(sum(w) - v, v) if ok else 'fallback')
            print('family k=%d p=%d: E/v: add_k %s, bottom exact %s' % (k, p, out[0], out[1]))

if __name__ == '__main__':
    if sys.argv[1] == 'families':
        families()
    else:
        main()
