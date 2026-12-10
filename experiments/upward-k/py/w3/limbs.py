# Step W3, follow-up: the product's width bound under a CONDITION ON THE LIMBS (no size threshold
# on the result), checked on the exact model before the proof (UpwardKRealMulExcessLimbs.v).
#
# The condition, on the operands P = (a0, a1, ...), Q = (b0, b1, ...) of one lane, with
# rho = 2u, eta = 2^emin, c = 16 at k = 3 and 64 at k = 4:
#   eta <= rho^(k+1) |a0 b0|   and   (a1 b1 <= 0  or  c eta <= |a0 b1| + |a1 b0|).
# In the two mirror lanes a1 b1 <= 0 always; in the first lane a1 b1 <= 0 means a zero second limb
# in one operand. The claim: the guarded product is the network's result unchanged (canonical, no
# pass) and 0 <= E <= A_k u^k |v|, A_3 = 768, A_4 = 10752, at every size of |v|.
#
# Operands: heads of three bits from 2^lo to 2^hi; second limbs 0, -c eta (c = 1 .. 6, 8, 10, 12,
# 16, 20, 24, 32, 40, 48, 64, 80) or a normal number, third limbs 0 or a few eta; and random
# canonical operands (net.operand) with heads down to the subnormals. Each pair in the three lanes.
# Printed per lane: the cases where the condition holds, the failures among them (none expected
# for p >= 7), the largest E/(u^k |v|) there and its |v|; where the condition fails, the largest
# E/(u^k |v|), the largest X/eta = (|a0 b1| + |a1 b0|)/eta among the cases with
# eta <= rho^(k+1) |a0 b0| and E > 1000 u^k |v| (how far the constant c is from the true
# boundary), and the operands P = Q = (0.875, -eta, 0..).
#   python3 limbs.py p emin k lo hi nrandom seed
import sys, random
from net import *

A = {3: 768, 4: 10752}
C = {3: 16, 4: 64}
CS = [1, 2, 3, 4, 5, 6, 8, 10, 12, 16, 20, 24, 32, 40, 48, 64, 80]


def cond(f, k, P, Qv):
    rho, eta = 2 * f.u, f.eta
    a0, a1, b0, b1 = P[0], P[1], Qv[0], Qv[1]
    X = abs(a0 * b1) + abs(a1 * b0)
    return eta <= rho ** (k + 1) * abs(a0 * b0) and (a1 * b1 <= 0 or C[k] * eta <= X)


def few_bit_heads(lo, hi):
    out = set()
    for e in range(lo, hi + 1):
        for m in range(4, 8):
            out.add(Q(m, 4) * Q(2) ** e)
    return sorted(out)


def tails(f, k, h):
    out = [[h] + [Q(0)] * (k - 1)]
    for c in CS:
        z = [h, -c * f.eta] + [Q(0)] * (k - 2)
        if upk.canonical(f, z):
            out.append(z)
    for e1 in (f.emin + f.p, f.emin + f.p + 3, lg(h) - f.p - 2):
        for c in (0, 1, 3):
            z = [h, -Q(2) ** e1, -c * f.eta] + [Q(0)] * (k - 3)
            if upk.canonical(f, z):
                out.append(z)
    return out


def main(p, emin, k, lo, hi, nrand, seed):
    f = upk.Fmt(p, emin)
    H = [f.ru(h) for h in few_bit_heads(lo, hi)]
    pairs = []
    for h in H:
        for g in H:
            if g < h:
                continue
            for P in tails(f, k, h):
                for Qv in tails(f, k, g):
                    pairs.append((P, Qv))
    rng = random.Random(seed)
    for it in range(nrand):
        l2 = rng.choice([emin // 2, emin // 2 + p, lo, 0, hi])
        pairs.append((operand(f, k, rng, heads(f, rng, l2 - 6, l2 + 6)),
                      operand(f, k, rng, heads(f, rng, l2 - 6, l2 + 6))))
    st = {}
    for (P0, Q0) in pairs:
        for (lane, P, Qv) in lanes(f, k, P0, Q0):
            zs, path, v, E = run(f, P, Qv)
            if v == 0:
                continue
            r = E / (f.u ** k * abs(v))
            s = st.setdefault(lane, {'n': 0, 'nc': 0, 'fail': 0, 'worst': (Q(-1), 0), 'nworst': (Q(-1), 0),
                                     'xmax': None, 'zero2': 0, 'zero2fail': 0})
            s['n'] += 1
            X = abs(P[0] * Qv[1]) + abs(P[1] * Qv[0])
            if cond(f, k, P, Qv):
                s['nc'] += 1
                ok = path == 0 and 0 <= E <= A[k] * f.u ** k * abs(v)
                if P[1] == 0 or Qv[1] == 0:
                    s['zero2'] += 1
                    if not ok:
                        s['zero2fail'] += 1
                if not ok:
                    s['fail'] += 1
                    if s['fail'] <= 3:
                        print('FAIL', lane, P, Qv, path, fl(r))
                if r > s['worst'][0]:
                    s['worst'] = (r, abs(v))
            else:
                if r > s['nworst'][0]:
                    s['nworst'] = (r, abs(v))
                eta_ok = f.eta <= (2 * f.u) ** (k + 1) * abs(P[0] * Qv[0])
                if eta_ok and r > 1000 and (s['xmax'] is None or X > s['xmax'][0]):
                    s['xmax'] = (X, abs(v), P, Qv)
    print('p %d emin %d k %d: heads 2^[%d, %d], %d pairs (%d random), the three lanes' % (
        p, emin, k, lo, hi, len(pairs), nrand))
    bad = 0
    for lane in ('first', 'mirror', 'oppl'):
        s = st[lane]
        bad += s['fail']
        print(' lane %-6s cases %7d, condition holds %7d (a zero second limb: %d), failures %d'
              % (lane, s['n'], s['nc'], s['zero2'], s['fail']))
        w, wv = s['worst']
        print('   condition holds: largest E/(u^k|v|) %.4g at |v| 2^%d' % (fl(w), lg(wv) if wv else 0))
        w, wv = s['nworst']
        if w >= 0:
            print('   condition fails: largest E/(u^k|v|) %.4g at |v| 2^%d' % (fl(w), lg(wv) if wv else 0))
        if s['xmax'] is not None:
            X, vv, P, Qv = s['xmax']
            print('   eta <= rho^(k+1)|a0 b0| but a1 b1 > 0 and X < %d eta, E > 1000 u^k|v|: '
                  'largest X/eta = %.4g at |v| 2^%d' % (C[k], fl(X / f.eta), lg(vv)))
    P = [f.ru(Q(7, 8)), -f.eta] + [Q(0)] * (k - 2)
    zs, path, v, E = run(f, P, P)
    print(' P = Q = (0.875, -eta, 0..): condition %s, E/(u^k|v|) = %.4g' % (
        cond(f, k, P, P), fl(E / (f.u ** k * abs(v)))))
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main(*(int(x) for x in sys.argv[1:8]))
