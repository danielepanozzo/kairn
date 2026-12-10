# Step W3: the repaired product mul_k (flags 9) at k = 3 and 4, written out as the Rocq definitions
# unfold (UpwardKReal.mul_k; UpwardKRealMulExcess3.mul3_net, UpwardKRealMulExcess4.mul4_net), every
# intermediate named, in exact rational arithmetic (../upk.py). Cross-checked against
# mulfix.mul_kv when run directly:
#   python3 net.py
# Also the helpers of the other scripts of this directory: operands, the guard, the printing.
import os, sys, random
from fractions import Fraction as Q
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..'))
sys.path.insert(0, os.path.join(HERE, '..', 'w1'))
import upk, mulfix
from upk import two_sum, fast_two_sum, two_sum_nonpos, two_sum3_any
from wk import guard


def lg(x):
    """floor(log2 |x|) of a nonzero rational."""
    x = Q(abs(x))
    e = x.numerator.bit_length() - x.denominator.bit_length()
    if Q(2) ** e > x:
        e -= 1
    return e


def fl(x):
    x = Q(x)
    if x == 0:
        return 0.0
    e = lg(x)
    if e > 1000:
        return float('inf')
    if e < -1000:
        return 0.0
    return float(x)


def chain_pairs(k):
    out = []
    for lev in range(2 * k - 2, k - 2, -1):
        for i in range(k - 1, -1, -1):
            if i <= lev and lev - i < k:
                out.append((i, lev - i))
    return out


def net(f, P, Qv):
    """The network: (result, dict of intermediates, list of (name, exact input, sum of outputs))."""
    o = upk.Ops(f)
    k = len(P)
    d = {}
    ops = []
    a, b = P, Qv

    def M(i, j):
        m = o.mul(a[i], b[j])
        e = o.fms(a[i], b[j], m)
        ops.append(('prod%d%d' % (i, j), a[i] * b[j], m + e))
        return m, e
    m = {}
    e = {}
    p, e00 = M(0, 0)
    d['p'] = p
    for j in range(1, k - 1):
        for i in range(0, j + 1):
            m[(i, j - i)], e[(i, j - i)] = M(i, j - i)
    e[(0, 0)] = e00
    cp = chain_pairs(k)
    (i0, j0) = cp[0]
    c = o.mul(a[i0], b[j0])
    ops.append(('ch_%d%d' % (i0, j0), a[i0] * b[j0], c))
    for (i, j) in cp[1:]:
        c2 = o.fma(a[i], b[j], c)
        ops.append(('ch_%d%d' % (i, j), a[i] * b[j] + c, c2))
        c = c2
    d['chain'] = c

    def tsn(x, y, name):
        s, w = two_sum_nonpos(o, x, y)
        ops.append((name, x + y, s + w))
        return s, w

    def ts(x, y, name):
        s, w = two_sum(o, x, y)
        ops.append((name, x + y, s + w))
        return s, w

    def ts3(x, y, name):
        s, yy, kk = two_sum3_any(o, x, y)
        ops.append((name, x + y, s + yy + kk))
        return s, yy, kk

    carries = []
    t = {}
    for j in range(1, k - 1):
        use3 = j <= k - 3
        pa0, c1 = tsn(m[(0, j)], m[(j, 0)], 'L%d_tsn_m' % j)
        ps = [m[(i, j - i)] for i in range(1, j)]
        pa = pa0
        c2 = []
        for x in ps:
            if use3:
                pa, yy, kk = ts3(pa, x, 'L%d_ts3_p' % j)
                c2 += [yy, kk]
            else:
                pa, w = ts(pa, x, 'L%d_ts_p' % j)
                c2 += [w]
        L = [e[(i, j - 1 - i)] for i in range(0, j)] + carries
        ea = L[0]
        c3 = []
        for x in L[1:]:
            ea, w = tsn(ea, x, 'L%d_tsn_e' % j)
            c3.append(w)
        if not ps:
            acc, w = tsn(pa, ea, 'L%d_comb_tsn' % j)
            c4 = [w]
        elif use3:
            acc, yy, kk = ts3(pa, ea, 'L%d_comb_ts3' % j)
            c4 = [yy, kk]
        else:
            acc, w = ts(pa, ea, 'L%d_comb_ts' % j)
            c4 = [w]
        t[j] = acc
        d['pa_%d' % j] = pa
        d['ea_%d' % j] = ea
        carries = [c1] + c2 + c3 + c4
    L = [d['chain']] + [e[(i, k - 2 - i)] for i in range(0, k - 1)] + carries
    acc = L[0]
    for x in L[1:]:
        acc2 = o.add(acc, x)
        ops.append(('tlast_add', acc + x, acc2))
        acc = acc2
    t[k - 1] = acc
    d['t'] = t
    if k == 3:
        V, w = ts(t[1], t[2], 'R_ts')
        es = [w]
        d['V'], d['w'] = V, w
    elif k == 4:
        v1, w = ts(t[2], t[3], 'R_ts')
        V, yy, kk = ts3(t[1], v1, 'R_ts3')
        es = [yy, kk, w]
        d['v1'], d['V'], d['y'], d['kk'], d['w'] = v1, V, yy, kk, w
    else:
        raise ValueError('k = 3 or 4')
    z0, w1 = fast_two_sum(o, p, V)
    ops.append(('R_top', p + V, z0 + w1))
    d['z0'], d['w1'], d['m'], d['e'] = z0, w1, m, e
    if k == 3:
        z1, z2 = tsn(w1, es[0], 'R2_tsn')
        rest = [z1, z2]
    else:
        vv0, g0 = tsn(es[1], es[2], 'R2_vs1')
        vv, g1 = tsn(es[0], vv0, 'R2_vs2')
        z1, w1b = tsn(w1, vv, 'R2_top')
        rb = o.add(g0, g1)
        ops.append(('R2_rb', g0 + g1, rb))
        z2, z3 = tsn(w1b, rb, 'R2_last')
        rest = [z1, z2, z3]
        d['vv0'], d['vv'], d['g0'], d['g1'], d['w1b'], d['rb'] = vv0, vv, g0, g1, w1b, rb
    return [z0] + rest, d, ops


def run(f, P, Qv):
    """The guarded product (the library's gmul): (result, guard path, v, excess E)."""
    o = upk.Ops(f)
    z = mulfix.mul_kv(o, P, Qv, mulfix.REPAIRED)
    zs, path = guard(o, z)
    v = upk.val(P) * upk.val(Qv)
    return zs, path, v, upk.val(zs) - v


def canon_of(f, V, k):
    """The canonical list of k limbs of the value V rounded upward limb by limb."""
    z, r = [], Q(V)
    for _ in range(k):
        h = f.ru(r)
        z.append(h)
        r -= h
    return z


def canon_rand(f, k, head, rng, kind='random'):
    """A canonical list with the given head: tails drawn below the gap of the limb above; kind
    random, tiny (tails of a few eta), full (largest tails)."""
    z = [head]
    for _ in range(k - 1):
        g = f.gap_below(z[-1]) if z[-1] != 0 else Q(0)
        if g == 0 or (kind == 'random' and rng.random() < 0.08):
            z.append(Q(0))
            continue
        if kind == 'tiny':
            c = rng.randint(1, 4)
            t = -min(c * f.eta, f.rd(g * Q(rng.randint(1, 1000), 1001)))
        elif kind == 'full':
            t = -f.rd(g * (1 - Q(rng.randint(1, 255), 2 ** rng.randint(8, 3 * f.p // 2 + 8))))
        else:
            ex = lg(g) - 1 - rng.randint(0, 3 * f.p)
            t = -f.rd(Q(rng.randint(2 ** (f.p - 1), 2 ** f.p - 1), 2 ** (f.p - 1)) * Q(2) ** ex)
        if t <= -g:
            t = -f.pred(g) if f.pred(g) > 0 else Q(0)
        if t != 0 and f.ru(z[-1] + t) != z[-1]:
            t = Q(0)
        z.append(t)
        if t == 0:
            z += [Q(0)] * (k - len(z))
            break
    assert upk.canonical(f, z), z
    return z


def heads(f, rng, lo, hi):
    """A head of a few bits or of p bits, of exponent in [lo, hi]."""
    ex = rng.randint(lo, hi)
    nb = rng.choice([1, 2, 3, rng.randint(1, f.p), f.p, f.p // 2])
    return f.ru(Q(rng.randint(2 ** (nb - 1), 2 ** nb - 1), 2 ** (nb - 1)) * Q(2) ** ex)


def operand(f, k, rng, head):
    """A canonical operand: tiny tails (a few eta), random, full, a tiny last tail, or no tail."""
    kind = rng.choice(['tiny', 'tiny', 'random', 'full', 'mixed', 'zero'])
    if kind == 'zero':
        return [head] + [Q(0)] * (k - 1)
    if kind == 'mixed':
        z = canon_rand(f, k, head, rng, 'random')
        for i in range(k - 1, 0, -1):
            if z[i] != 0:
                z[i] = -f.eta * rng.randint(1, 3)
                if f.ru(z[i - 1] + z[i]) != z[i - 1]:
                    z[i] = Q(0)
                for j in range(i + 1, k):
                    z[j] = Q(0)
                break
        if not upk.canonical(f, z):
            z = canon_rand(f, k, head, rng, 'tiny')
        return z
    return canon_rand(f, k, head, rng, kind)


def lanes(f, k, A, B):
    """The three lanes of the case table from two canonical operands of values >= 0: the first
    lane (A, B); the mirror lane (P, -Y), P and Y canonical of values -val(A), -val(B); the other
    mirror lane (-X, Q), X and Q canonical of values -val(A), -val(B)."""
    P = canon_of(f, -upk.val(A), k)
    Y = canon_of(f, -upk.val(B), k)
    return [('first', A, B), ('mirror', P, [-x for x in Y]), ('oppl', [-x for x in P], Y)]


if __name__ == '__main__':
    rng = random.Random(1)
    bad = n = 0
    for (p, emin) in [(53, -1074), (24, -149), (8, -60), (5, -40)]:
        f = upk.Fmt(p, emin)
        for k in (3, 4):
            for it in range(300):
                h1 = f.ru(Q(rng.randint(1, 2 ** 20), 2 ** 10) * Q(2) ** rng.randint(-30, 30))
                h2 = f.ru(Q(rng.randint(1, 2 ** 20), 2 ** 10) * Q(2) ** rng.randint(-30, 30))
                P = canon_rand(f, k, h1, rng, rng.choice(['random', 'tiny', 'full']))
                Qv = canon_rand(f, k, h2, rng, rng.choice(['random', 'tiny', 'full']))
                for (_, A, B) in lanes(f, k, P, Qv):
                    z, _, _ = net(f, A, B)
                    z2 = mulfix.mul_kv(upk.Ops(f), A, B, mulfix.REPAIRED)
                    n += 1
                    if z != z2:
                        bad += 1
                        print('MISMATCH', p, emin, k, A, B, z, z2)
    print('checked', n, 'mismatches', bad)
    sys.exit(1 if bad else 0)
