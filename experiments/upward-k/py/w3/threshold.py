# Step W3: where the product's width bound E <= A u^k |v| stops holding (the guarded product,
# k = 3 and 4, the three lanes of the case table; exact model, net.run).
#   python3 threshold.py binades p emin k n lo hi seed
#       the worst E/(u^k |v|) per binade of |v|, per lane, heads of exponents in [lo, hi], operands
#       with tails of every size down to eta (net.operand);
#   python3 threshold.py tiny p emin k lo hi
#       every pair of heads of three bits of exponents in [lo, hi] with tails of c eta (c = 1..6)
#       at the second limb, or a normal second limb and c eta at the third: the largest |v| where
#       E > 1000 u^k |v| (the products of the tails underflow and reach the head).
import sys, random
from net import *


def binades(p, emin, k, n, lo, hi, seed):
    f = upk.Fmt(p, emin)
    rng = random.Random(seed)
    worst = {}
    for it in range(n):
        A = operand(f, k, rng, heads(f, rng, lo, hi))
        B = operand(f, k, rng, heads(f, rng, lo, hi))
        for (lane, P, Qv) in lanes(f, k, A, B):
            zs, path, v, E = run(f, P, Qv)
            if E < 0:
                print('NOT AN UPPER BOUND', P, Qv)
            if v == 0:
                continue
            key = (lane, lg(v))
            r = E / (f.u ** k * abs(v))
            if key not in worst or r > worst[key]:
                worst[key] = r
    print('p %d emin %d k %d n %d heads 2^[%d, %d] seed %d' % (p, emin, k, n, lo, hi, seed))
    for lane in ('first', 'mirror', 'oppl'):
        print(' lane', lane)
        for (l2, b) in sorted(x for x in worst if x[0] == lane):
            print('  |v| in 2^%5d: worst E/(u^k|v|) = %.4g' % (b, fl(worst[(l2, b)])))


def few_bit_heads(lo, hi, nbits=3):
    out = set()
    for e in range(lo, hi + 1):
        for m in range(2 ** (nbits - 1), 2 ** nbits):
            out.add(Q(m, 2 ** (nbits - 1)) * Q(2) ** e)
    return sorted(out)


def tiny_tails(f, k, h):
    out = [[h] + [Q(0)] * (k - 1)]
    for c in range(1, 7):
        z = [h, -c * f.eta] + [Q(0)] * (k - 2)
        if upk.canonical(f, z):
            out.append(z)
    for e1 in (f.emin + f.p, f.emin + f.p + 3):
        for c in (1, 2, 3):
            z = [h, -Q(2) ** e1, -c * f.eta] + [Q(0)] * (k - 3)
            if upk.canonical(f, z):
                out.append(z)
    return out


def tiny(p, emin, k, lo, hi):
    f = upk.Fmt(p, emin)
    H = [f.ru(h) for h in few_bit_heads(lo, hi)]
    best = None
    n = 0
    worst = {}
    for h in H:
        for g in H:
            if g < h:
                continue
            for P in tiny_tails(f, k, h):
                for Qv in tiny_tails(f, k, g):
                    for (A, B) in ((P, Qv), (Qv, P)):
                        for (lane, X, Y) in lanes(f, k, A, B):
                            zs, path, v, E = run(f, X, Y)
                            n += 1
                            r = E / (f.u ** k * abs(v))
                            if r > 1000 and (best is None or abs(v) > best[0]):
                                best = (abs(v), r, lane, X, Y)
                            key = (lane, lg(v))
                            if key not in worst or r > worst[key]:
                                worst[key] = r
    print('p %d emin %d k %d: %d cases, heads 2^[%d, %d]' % (p, emin, k, n, lo, hi))
    if best:
        v, r, lane, X, Y = best
        print(' largest |v| with E > 1000 u^k |v|: %s (2^%d), %s lane, E/(u^k|v|) = %.3g' % (
            fl(v), lg(v), lane, fl(r)))
        show = lambda z: [fl(x) if x == 0 or lg(x) > f.emin + 2 * f.p else 'eta*%s' % (x / f.eta) for x in z]
        print('   P =', show(X))
        print('   Q =', show(Y))
    for lane in ('first', 'mirror', 'oppl'):
        print(' lane', lane, ' '.join('2^%d: %.3g' % (b, fl(worst[(l2, b)]))
                                     for (l2, b) in sorted(x for x in worst if x[0] == lane)))


if __name__ == '__main__':
    if sys.argv[1] == 'binades':
        binades(*(int(x) for x in sys.argv[2:9]))
    else:
        tiny(*(int(x) for x in sys.argv[2:7]))
