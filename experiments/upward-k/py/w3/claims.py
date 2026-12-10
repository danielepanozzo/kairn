# Step W3: the intermediate claims of the proof of the product's width bound (k = 3 and 4;
# proofs/theories/UpwardKRealMulExcess3.v and UpwardKRealMulExcess4.v), checked exactly on the
# network of net.py (mulfix.mul_kv with flags 9, operation for operation), in the three lanes of
# the case table (net.lanes): the first lane, both operands canonical of values >= 0; the two
# mirror lanes, every product but the heads' <= 0.
#
# With u = 2^-p, rho = 2u, eta = 2^emin, M = |a0 b0|, X = |a0 b1| + |a1 b0|, ae = |e00|:
#   k = 3, under eta <= rho^4 M and (tails' products <= 0 or X >= 16 eta):
#     |t1| >= 63/64 (63/64 (63/64 X - 2 eta) + ae), |t2| <= 23/20 (21/4 rho X + rho ae + 33/5 eta),
#     renorm3's hypotheses, the result canonical, 0 <= E <= 88 rho^3 M;
#   k = 4, under eta <= rho^5 M and (tails' products <= 0 or X >= 64 eta):
#     |pa| <= 52/25 rho X + 26/25 eta, |t2| <= 21/4 rho X + 26/25 rho ae + 27/25 eta,
#     |t3| <= 33/25 (201/10 rho^2 X + 51/25 rho^2 ae + 58/5 eta), in regime I t2, t3 <= 0 and
#     |t2| + |t3| <= 6 rho X + 2 rho ae, in regime II 2 |RU(t2 + t3)| <= |t1|, ulp(RU(t2 + t3)) <=
#     ulp(t1), renorm4's other hypotheses, the result canonical, 0 <= E <= 640 rho^4 M;
#   the lanes (guarded product, E relative to |v|): E <= 768 u^3 |v| (k = 3) when |v| >= 64 and
#     |v| >= 2^(emin + 4p); E <= 10752 u^4 |v| (k = 4) when |v| >= 1024 and |v| >= 2^(emin + 5p).
# Per (p, emin, k): the number of failures of each claim (none expected for p >= 7), the largest
# ratios, and the largest |v| where the excess exceeds 1000 u^k |v| (the bound's failure below the
# threshold). Exit status 1 if a proved claim failed.
#   python3 claims.py p emin k n seed
import sys, random
from net import *

FAIL = {}
WORST = {}
BIG = [None]


def claim(name, ok, info=None):
    if not ok:
        FAIL[name] = FAIL.get(name, 0) + 1
        if FAIL[name] <= 3:
            print('FAIL', name, info if info is not None else '')


def worst(name, r, v):
    if name not in WORST or r > WORST[name][0]:
        WORST[name] = (Q(r), abs(v))


def check_case(f, k, P, Qv):
    rho, eta = 2 * f.u, f.eta
    a, b = P, Qv
    v = upk.val(P) * upk.val(Qv)
    if v == 0:
        return
    z, d, ops = net(f, P, Qv)
    t, p = d['t'], d['p']
    M = abs(a[0] * b[0])
    X = abs(a[0] * b[1]) + abs(a[1] * b[0])
    ae = abs(d['e'][(0, 0)])
    heads_np = all(a[0] * b[j] <= 0 and a[j] * b[0] <= 0 for j in range(1, k))
    tails_np = all(a[i] * b[j] <= 0 for i in range(1, k) for j in range(1, k))
    claim('products by a head <= 0', heads_np, (P, Qv))
    E = upk.val(z) - v
    big = E > 1000 * f.u ** k * abs(v)
    if big and (BIG[0] is None or abs(v) > BIG[0][0]):
        BIG[0] = (abs(v), P, Qv)
    t1 = t[1]
    claim('|t1| lower bound',
          abs(t1) >= Q(63, 64) * (Q(63, 64) * (Q(63, 64) * X - 2 * eta) + ae), (P, Qv))
    if k == 3:
        core = eta <= rho ** 4 * M and (tails_np or X >= 16 * eta)
        t2 = t[2]
        claim('|t2| <= 23/20 (21/4 rho X + rho ae + 33/5 eta)',
              abs(t2) <= Q(23, 20) * (Q(21, 4) * rho * X + rho * ae + Q(33, 5) * eta), (P, Qv))
        if core:
            claim('core: t2 <= 0 or |t2| <= |t1|', t2 <= 0 or abs(t2) <= abs(t1), (P, Qv))
            claim('core: 8 (|t1| + |t2|) <= |p|', 8 * (abs(t1) + abs(t2)) <= abs(p), (P, Qv))
            claim('core: 2^(emin + p + 2) <= |p|', Q(2) ** (f.emin + f.p + 2) <= abs(p), (P, Qv))
            claim('core: canonical', upk.canonical(f, z), (P, Qv))
            claim('core: 0 <= E <= 88 rho^3 M', 0 <= E <= 88 * rho ** 3 * M, (P, Qv))
            worst('core: E / (rho^3 M)', E / (rho ** 3 * M), v)
    else:
        t2, t3, v1 = t[2], t[3], d['v1']
        core = eta <= rho ** 5 * M and (tails_np or X >= 64 * eta)
        claim('|pa| <= 52/25 rho X + 26/25 eta',
              abs(d['pa_2']) <= Q(52, 25) * rho * X + Q(26, 25) * eta, (P, Qv))
        claim('|t2| <= 21/4 rho X + 26/25 rho ae + 27/25 eta',
              abs(t2) <= Q(21, 4) * rho * X + Q(26, 25) * rho * ae + Q(27, 25) * eta, (P, Qv))
        claim('|t3| <= 33/25 (201/10 rho^2 X + 51/25 rho^2 ae + 58/5 eta)',
              abs(t3) <= Q(33, 25) * (Q(201, 10) * rho ** 2 * X + Q(51, 25) * rho ** 2 * ae
                                      + Q(58, 5) * eta), (P, Qv))
        if tails_np:
            claim('regime I: t2 <= 0 and t3 <= 0', t2 <= 0 and t3 <= 0, (P, Qv))
            claim('regime I: |t2| + |t3| <= 6 rho X + 2 rho ae',
                  abs(t2) + abs(t3) <= 6 * rho * X + 2 * rho * ae, (P, Qv))
        if core:
            if not tails_np:
                claim('core, regime II: 2 |v1| <= |t1|', 2 * abs(v1) <= abs(t1), (P, Qv))
            claim('core: ulp(v1) <= ulp(t1)', f.ulp_exp(v1) <= f.ulp_exp(t1), (P, Qv))
            claim('core: 8 (|t1| + |t2| + |t3|) <= |p|',
                  8 * (abs(t1) + abs(t2) + abs(t3)) <= abs(p), (P, Qv))
            claim('core: 2^(emin + p + 2) <= |p|', Q(2) ** (f.emin + f.p + 2) <= abs(p), (P, Qv))
            claim('core: canonical', upk.canonical(f, z), (P, Qv))
            claim('core: 0 <= E <= 640 rho^4 M', 0 <= E <= 640 * rho ** 4 * M, (P, Qv))
            worst('core: E / (rho^4 M)', E / (rho ** 4 * M), v)
    # the lanes: the guarded product relative to |v|
    zs, path, _, Eg = run(f, P, Qv)
    T = max(Q(64) if k == 3 else Q(1024), Q(2) ** (f.emin + (k + 1) * f.p))
    A = 768 if k == 3 else 10752
    if abs(v) >= T:
        claim('lane: 0 <= E <= A_k u^k |v| above the threshold',
              0 <= Eg <= A * f.u ** k * abs(v), (P, Qv))
        claim('lane: no pass above the threshold', path == 0, (P, Qv))
        worst('lane above the threshold: E / (u^k |v|)', Eg / (f.u ** k * abs(v)), v)


def main():
    p, emin, k, n, seed = (int(x) for x in sys.argv[1:6])
    f = upk.Fmt(p, emin)
    rng = random.Random(seed)
    for it in range(n):
        lo = rng.choice([-30, -12, -5, 0, 5, 10, 20, (emin + 4 * p) // 2, (emin + 6 * p) // 2])
        h1 = heads(f, rng, lo, lo + 12)
        h2 = heads(f, rng, lo - 6, lo + 12)
        A1 = operand(f, k, rng, h1)
        B1 = operand(f, k, rng, h2)
        for (_, P, Qv) in lanes(f, k, A1, B1):
            check_case(f, k, P, Qv)
    print('p %d emin %d k %d n %d seed %d' % (p, emin, k, n, seed))
    for name in sorted(FAIL):
        print('  FAIL %-62s %6d' % (name, FAIL[name]))
    for name in sorted(WORST):
        r, vv = WORST[name]
        print('  worst %-58s %.4g at |v| 2^%d' % (name, fl(r), lg(vv)))
    if BIG[0] is not None:
        print('  largest |v| with E > 1000 u^k |v| (no guard): 2^%d' % lg(BIG[0][0]))
    sys.exit(1 if FAIL else 0)


if __name__ == '__main__':
    main()
