# Two candidate repairs of the accurate sum under deep cancellation, measured only (nothing here
# is designed or proved):
#   bottom_exact: gather the bottom level k exactly too (two_sum_nonpos, as levels 1..k-1), and
#       give its sum AND its errors to the renormalization (k limbs). The list it renormalizes
#       then has exactly the value v; the loss moves into the renormalization, whose bottom-up
#       vector sums round the low terms before the cancellation at the top is seen.
#   full: the same exact list of terms, renormalized by full passes (n = its length, every error
#       kept: renorm two_sum (.) n) until it is canonical, then truncated to its first k limbs (a
#       prefix of a canonical list is an upper bound of its value, UpkInvariant.truncate).
# Compared with add_k (m = k - 1), all three followed by the guard's passes (k - 2 at most; no
# result needed the two-limb fallback), on deep cancellations (the directed generator of
# check_P.py, one case in four a random pair instead) and on the counterexample families: the
# worst E/(u^k |v|) over |v| >= 2^(p+4) eta, and the worst E/(u^k (|x| + |y|)) over all cases.
#   python3 bottom_exact.py seed p trials
#   python3 bottom_exact.py families
import os, sys, random
from fractions import Fraction as Q
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from sim import F, heads, two_sum, two_sum_nonpos, renorm, canonical, peel, add_k
import cex_families

def exact_terms(f, x, y):
    """The network of add_k (m = k - 1) with the bottom level gathered exactly: its terms
    [v, g, t_2 .. t_{k-1}, t_k, errors of t_k], whose sum is the network's exact input."""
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
    return [v, g] + t[2:k] + [acc] + errs

def add_k_bottom_exact(f, x, y):
    return renorm(f, exact_terms(f, x, y), len(x))

PASSES = [0]   # the largest number of full passes taken by add_k_full

def add_k_full(f, x, y):
    b = exact_terms(f, x, y)
    n = len(b)
    w, m = renorm(f, b, n), 1
    while not canonical(f, w) and m < 4 * n:
        w = renorm(f, w, n, top=two_sum); m += 1
    assert canonical(f, w) and sum(w) == sum(b)   # the full passes were exact here
    PASSES[0] = max(PASSES[0], m)
    return w[:len(x)]

NETS = (('add_k', add_k), ('bottom_exact', add_k_bottom_exact), ('full', add_k_full))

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
        PASSES[0] = 0
        worst = {name: Q(0) for name, _ in NETS}
        worst_ops = {name: Q(0) for name, _ in NETS}
        fallback = {name: 0 for name, _ in NETS}
        cases = []
        for trial in range(N):
            SC = 60 + p * (k + 4)
            X = random.randint(1 << (SC - 1), 1 << SC) * random.choice([1, -1])
            if trial % 4 == 0:
                Y = random.randint(1 << (SC - 1 - random.randint(0, 3 * p)), 1 << SC) * random.choice([1, -1])
            else:
                j = random.randint(0, k + 2)
                sh = SC - p * j - random.randint(-2, p + 2)
                D = random.randint(-(1 << sh), 1 << sh) if sh > 0 else random.randint(-3, 3)
                Y = -X + D
            cases.append((peel(f, X, k), peel(f, Y, k)))
        if k in (3, 4) and p >= 8:
            x, y, e = cex_families.as_counts(k, p)
            cases.append((x, y))
        for x, y in cases:
            v = sum(x) + sum(y)
            ops = sum(abs(c) for c in x) + sum(abs(c) for c in y)
            for name, net in NETS:
                w, ok = guard(f, net(f, x, y), k)
                if not ok:
                    fallback[name] += 1
                    continue
                E = sum(w) - v
                assert E >= 0
                if abs(v) >= 1 << (p + 4):
                    worst[name] = max(worst[name], Q(E, abs(v)) * Q(2) ** (p * k))
                worst_ops[name] = max(worst_ops[name], Q(E, ops) * Q(2) ** (p * k))
        print('p %d k %d (%d cases): worst E/(u^k |v|): %s; worst E/(u^k (|x|+|y|)): %s; '
              'two-limb fallback needed: %s; full passes at most %d'
              % (p, k, len(cases), ', '.join('%s %.4g' % (n, float(worst[n])) for n, _ in NETS),
                 ', '.join('%s %.4g' % (n, float(worst_ops[n])) for n, _ in NETS),
                 ', '.join('%d' % fallback[n] for n, _ in NETS), PASSES[0]))

def families():
    for k in (3, 4):
        for p in (8, 53):
            f = F(p)
            x, y, e = cex_families.as_counts(k, p)
            v = sum(x) + sum(y)
            out = []
            for name, net in NETS:
                w, ok = guard(f, net(f, x, y), k)
                out.append('%s %s' % (name, Q(sum(w) - v, v) if ok else 'fallback'))
            print('family k=%d p=%d: E/v: %s' % (k, p, ', '.join(out)))

if __name__ == '__main__':
    if sys.argv[1] == 'families':
        families()
    else:
        main()
