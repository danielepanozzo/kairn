"""Helpers of W1's measurements on top of the exact reference model ../upk.py (rationals).

- TFmt: upk.Fmt whose rounding records the least magnitude of a nonzero exact argument, so that a run
  of the networks can be checked FAR from underflow (every exact argument of every rounding zero or
  of magnitude >= 2^(emin + p)); every rounding of upk goes through Fmt.ru (the operations, the tests).
- guard(o, z): the guarded result, as upk.safe (the test, up to k - 2 renormalization passes, the
  two-limb normalization), returning also the path: 0 canonical as computed, n after n passes,
  passes + 1 the two-limb normalization; checked against upk.safe.
- parse/show of exact numbers written "m*2^e", hex floats ("0x1.8p-3") or integers.
- run_sum / run_mul: one case through the network and the guard, with v, E, S and the far flag.
"""
import os
import sys
from fractions import Fraction as Q

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import upk  # noqa: E402


class TFmt(upk.Fmt):
    def __init__(self, p, emin):
        super().__init__(p, emin)
        self.least = None

    def reset(self):
        self.least = None

    def ru(self, x):
        x = Q(x)
        if x != 0:
            a = abs(x)
            if self.least is None or a < self.least:
                self.least = a
        return super().ru(x)

    def far_bound(self):
        return Q(2) ** (self.emin + self.p)


def guard(o, z):
    """(result, path) with path 0 canonical, n after n passes, passes + 1 the two-limb normalization."""
    k = len(z)
    passes = max(1, k - 2)
    if upk.tested(o, z):
        return list(z), 0
    w = list(z)
    for n in range(1, passes + 1):
        w = upk.renorm(o, w, k)
        if upk.tested(o, w):
            return w, n
    return upk.fallback_two(o, w), passes + 1


def num(s):
    """An exact number from 'm*2^e', a hex float, a decimal integer or a fraction 'a/b'."""
    s = s.strip()
    if '*2^' in s:
        m, e = s.split('*2^')
        return Q(int(m)) * Q(2) ** int(e)
    if 'x' in s or 'p' in s or s in ('inf', '-inf', 'nan'):
        return Q(float.fromhex(s))
    return Q(s)


def show(a):
    """'m*2^e' with m odd (or '0')."""
    a = Q(a)
    if a == 0:
        return '0'
    e = 0
    while a.denominator != 1:
        a *= 2
        e -= 1
    n = a.numerator
    while n % 2 == 0:
        n //= 2
        e += 1
    return '%d*2^%d' % (n, e)


def shows(z):
    return '[' + ', '.join(show(a) for a in z) + ']'


def hexs(z):
    return '[' + ', '.join(float(a).hex() for a in z) + ']'


def _run(fm, op, x, y):
    fm.reset()
    o = upk.Ops(fm)
    z = op(o, x, y)
    zs, path = guard(o, z)
    far = (fm.least is None or fm.least >= fm.far_bound()) and all(a == 0 or abs(a) >= fm.far_bound() for a in list(x) + list(y))
    # the guard agrees with upk.safe (path 1 kept, 2 renormalized, 3 two limbs)
    zs2, path2 = upk.safe(upk.Ops(upk.Fmt(fm.p, fm.emin)), z)
    assert zs2 == zs and path2 == (1 if path == 0 else (3 if path == max(1, len(z) - 2) + 1 else 2)), (zs, zs2, path, path2)
    return z, zs, path, far


def run_sum(fm, x, y, m=None):
    """The guarded sum add_k(x, y, m) (m = k - 1 by default): a dict of the exact quantities."""
    z, zs, path, far = _run(fm, lambda o, a, b: upk.add_k(o, a, b, m), x, y)
    v = upk.val(x) + upk.val(y)
    return dict(z=z, zs=zs, path=path, far=far, v=v, E=upk.val(zs) - v, Enet=upk.val(z) - v,
                S=abs(upk.val(x)) + abs(upk.val(y)))


def run_mul(fm, x, y, repaired=False):
    """The guarded product: the probe's mul_k, or (repaired) ../mulfix.py's mul_kv with flags 9, the
    network the design page adopts."""
    if repaired:
        import mulfix
        op = lambda o, a, b: mulfix.mul_kv(o, a, b, mulfix.REPAIRED)  # noqa: E731
    else:
        op = upk.mul_k
    z, zs, path, far = _run(fm, op, x, y)
    v = upk.val(x) * upk.val(y)
    return dict(z=z, zs=zs, path=path, far=far, v=v, E=upk.val(zs) - v, Enet=upk.val(z) - v, S=abs(v))


def p_hyp(fm, z):
    """The hypothesis P_hyp of rocq/UpkPasses.v (check_P.py): z canonical, or (every limb a number,
    z_1.. canonical, z_1 <= 0, z_0 a multiple of ulp(z_1) (ulp(0) = eta), the last limb zero)."""
    if upk.canonical(fm, z):
        return True
    if not all(fm.isnum(a) for a in z) or not upk.canonical(fm, z[1:]) or z[1] > 0:
        return False
    ul = fm.eta if z[1] == 0 else Q(2) ** fm.ulp_exp(z[1])
    return (Q(z[0]) / ul).denominator == 1 and z[-1] == 0


def depth(S, v, p):
    """floor(log2(S/|v|) / p) for v != 0."""
    r = Q(S) / abs(Q(v))
    L = r.numerator.bit_length() - r.denominator.bit_length()
    if Q(2) ** L > r:
        L -= 1
    return max(L, 0) // p
