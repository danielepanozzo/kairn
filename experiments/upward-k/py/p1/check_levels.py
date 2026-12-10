# Step P1: the intermediate claims of the proof of P_hyp (proofs/theories/UpwardKRealPasses*.v),
# measured where the proof's hypotheses on the precision hold and where they fail.
#
# UpwardKRealPassesNet.add_k_P proves P_hyp (add_k m x y) for canonical x, y of k >= 3 limbs,
# every m, under (4 <= p) and 2k + 1 <= 2^p. The proof goes through three claims on the network's
# levels t_1, ..., t_k and its head sum s0 (sim.add_k_b):
#   head:    s0 is a multiple of ulp(t_1)                                (head_mult, needs p >= 4)
#   lev_ok:  for j < k, the sum t_(j+1) + ... + t_k is more than -2^p ulp(t_j)
#            (gather_lev: more than -(n_j + 4) ulp(t_j), n_j <= 2k - 3 the carried errors,
#            whence 2k + 1 <= 2^p)
#   aligned: t_j is a multiple of the ulp of the vector sum of t_(j+1), ..., t_k (lev_aligned)
# and the conclusion P_hyp. This script counts the failures of each, the largest ratio
# -(t_(j+1) + ... + t_k) / ulp(t_j) met and the cases where it reaches 2 (much less than the
# proof's 2^p), on canonical operands: deep cancellations (x of value X, y the canonical
# expansion of -X + D for D small, as in ../w1/check_P.py; small D reaches the subnormal range)
# and random pairs.
# Exact integer arithmetic (../w1/sim.py, counts of eta; ulp(0) = eta).
#   python3 check_levels.py seed p trials kmax
import os, sys, random
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'w1'))
from sim import F, add_k_b, peel, canonical, renorm, two_sum, two_sum_nonpos


def ulp(f, x):
    return 1 if x == 0 else 1 << f.q(x)


def vsum(f, L):
    v = L[-1]
    for a in reversed(L[:-1]):
        v, _ = two_sum_nonpos(f, a, v)
    return v


def p_hyp(f, z):
    if canonical(f, z):
        return True
    a, t = z[0], z[1]
    inv = all(f.isnum(c) for c in z) and canonical(f, z[1:]) and t <= 0 and a % ulp(f, t) == 0
    return inv and z[-1] == 0


def operands(f, k, p, trial):
    SC = 40 + p * (k + 3)
    X = random.randint(1 << (SC - 1), 1 << SC) * random.choice([1, -1])
    kind = trial % 4
    if kind == 0:
        Y = random.randint(1 << (SC - 1 - random.randint(0, 3 * p)), 1 << SC) * random.choice([1, -1])
    else:
        j = random.randint(0, k + 1)
        sh = SC - p * j - random.randint(-2, p + 2)
        D = random.randint(-(1 << sh), 1 << sh) if sh > 0 else random.randint(-3, 3)
        Y = -X + D
    return peel(f, X, k), peel(f, Y, k)


def main():
    seed, p, N, kmax = (int(a) for a in sys.argv[1:5])
    random.seed(seed)
    f = F(p)
    bad = 0
    for k in range(3, kmax + 1):
        hyp = p >= 4 and 2 * k + 1 <= (1 << p)
        for m in sorted({0, 1, k - 2, k - 1}):
            cnt = dict(cases=0, P_hyp=0, head=0, lev_ok=0, aligned=0, two=0)
            worst = 0.0
            for trial in range(N):
                x, y = operands(f, k, p, trial)
                s0, t, b = add_k_b(f, x, y, m)
                z = renorm(f, b, k, top=two_sum)
                T = t[1:k + 1]
                cnt['cases'] += 1
                if not p_hyp(f, z):
                    cnt['P_hyp'] += 1
                if s0 % ulp(f, T[0]):
                    cnt['head'] += 1
                lev = ali = two = True
                for j in range(k - 1):
                    below = sum(T[j + 1:])
                    r = -below / ulp(f, T[j])
                    worst = max(worst, r)
                    if not (below > -(1 << p) * ulp(f, T[j])):
                        lev = False
                    if not (below > -2 * ulp(f, T[j])):
                        two = False
                    if T[j] % ulp(f, vsum(f, T[j + 1:])):
                        ali = False
                cnt['lev_ok'] += not lev
                cnt['aligned'] += not ali
                cnt['two'] += not two
            print('p %d k %d m %d  hypotheses %s  cases %d  false: P_hyp %d, head %d, lev_ok %d, '
                  'aligned %d  max -below/ulp(t_j) %.4f, at least 2: %d  (2^p = %d, 2k + 1 = %d)'
                  % (p, k, m, 'hold' if hyp else 'fail', cnt['cases'], cnt['P_hyp'], cnt['head'],
                     cnt['lev_ok'], cnt['aligned'], worst, cnt['two'], 1 << p, 2 * k + 1))
            sys.stdout.flush()
            bad += cnt['P_hyp'] + cnt['head'] + cnt['lev_ok'] + cnt['aligned'] + cnt['two']
    if bad:
        sys.exit(1)


main()
