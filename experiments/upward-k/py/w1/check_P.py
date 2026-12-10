# The hypothesis P_hyp of rocq/UpkPasses.v, measured on results of add_k (m = k - 1).
#
#   P_hyp z  :=  canonical z  \/  (inv z /\ the last limb of z is 0)
#   inv (a :: t :: ts)  :=  every limb a number of F, t :: ts canonical, t <= 0,
#                           a a multiple of ulp(t)   (ulp(0) = eta)
#
# UpkPasses.gadd_from_P proves: P_hyp (add_k m x y) implies that the guarded sum takes at most
# k - 2 passes, never its two-limb fallback, and that the passes are exact. This script checks
# P_hyp on deep cancellations (the directed generator of t12.py: x canonical of value X, y the
# canonical expansion of -X + D with D small) and on random pairs, in exact integer arithmetic
# (sim.py: counts of eta, no underflow concern at these magnitudes).
#   python3 check_P.py seed p trials
import os, sys, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from sim import F, add_k, peel, canonical, renorm, two_sum, failing

def ulp(f, x):
    return 1 if x == 0 else 1 << f.q(x)

def inv(f, z):
    a, t = z[0], z[1]
    return (all(f.isnum(c) for c in z) and canonical(f, z[1:]) and t <= 0
            and a % ulp(f, t) == 0)

def p_hyp(f, z):
    return canonical(f, z) or (inv(f, z) and z[-1] == 0)

def main():
    seed, p, N = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    random.seed(seed)
    f = F(p)
    for k in range(3, 7):
        tot = bad = failing_n = 0
        worst_passes = 0
        ex = None
        for trial in range(N):
            SC = 40 + p * (k + 3)
            X = random.randint(1 << (SC - 1), 1 << SC) * random.choice([1, -1])
            if trial % 4 == 0:
                Y = -random.randint(1 << (SC - 1), 1 << SC) * random.choice([1, -1])
            else:
                j = random.randint(0, k + 1)
                sh = SC - p * j - random.randint(-2, p + 2)
                D = random.randint(-(1 << sh), 1 << sh) if sh > 0 else random.randint(-3, 3)
                Y = -X + D
            x, y = peel(f, X, k), peel(f, Y, k)
            z = add_k(f, x, y)
            tot += 1
            if not canonical(f, z):
                failing_n += 1
                w, n = z, 0
                while not canonical(f, w) and n < 4 * k:
                    w = renorm(f, w, k, top=two_sum)
                    n += 1
                worst_passes = max(worst_passes, n)
            if not p_hyp(f, z):
                bad += 1
                if ex is None:
                    ex = (x, y, z)
        print('p %d k %d: results %d, not canonical %d (passes needed at most %d), P_hyp false %d%s'
              % (p, k, tot, failing_n, worst_passes, bad, (' e.g. x=%s y=%s z=%s' % ex) if ex else ''))
        if bad:
            sys.exit(1)

main()
