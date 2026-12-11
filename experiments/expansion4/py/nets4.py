"""The four-limb networks of rounding to nearest in exact arithmetic: a second transcription, written
from MultiFloats.jl (src/mfadd.jl, src/mfmul.jl, src/mfsqr.jl, four limbs; MIT licence, Copyright (c)
2019-2026 David K. Zhang; see ../cpp/nets4.hpp for the notice) independently of cpp/nets4.hpp, in
Kairn's form (products as prod, doublings as prod(x, 2)). EXPERIMENT: see ../README.md.

Values are the oracle's fixed values: integers N standing for N * eta of a format (oracle/kairn_oracle/
fmt.py), so that every rounding is exact integer arithmetic. `Exact(fmt)` rounds to nearest (ties to
even) with gradual underflow; overflow gives the oracle's infinity constants and stops the network
(an exception), which the callers report.
"""
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", "oracle"))
from kairn_oracle import fmt as F  # noqa: E402


class Overflow(Exception):
    pass


class Exact:
    """RN of the format, on fixed values (multiples of eta)."""

    def __init__(self, fmt):
        self.f = fmt
        self.q = fmt.qmin

    def _r(self, n, s):
        v = F.rn(self.f, n, s)
        if type(v) is not int:
            raise Overflow()
        return v

    def add(self, a, b):
        return self._r(a + b, self.q)

    def sub(self, a, b):
        return self._r(a - b, self.q)

    def prod(self, a, b):
        return self._r(a * b, 2 * self.q)

    def fma(self, a, b, c):
        # a b at scale 2 qmin, c at scale qmin
        return self._r(a * b + (c << -self.q) if self.q < 0 else a * b + c * (1 << -self.q), 2 * self.q)

    def fms(self, a, b, c):
        return self.fma(a, b, -c)

    def two(self):
        return 2 << -self.q if self.q < 0 else 2 >> self.q


def two_sum(o, a, b):
    s = o.add(a, b)
    bb = o.sub(s, a)
    return s, o.add(o.sub(a, o.sub(s, bb)), o.sub(b, bb))


def fast_two_sum(o, a, b):
    s = o.add(a, b)
    return s, o.sub(b, o.sub(s, a))


def two_prod(o, a, b):
    p = o.prod(a, b)
    return p, o.fms(a, b, p)


def add44(o, x, y):
    a, b = two_sum(o, x[0], y[0])
    c, d = two_sum(o, x[1], y[1])
    e, f = two_sum(o, x[2], y[2])
    g, h = two_sum(o, x[3], y[3])
    a, c = fast_two_sum(o, a, c)
    b = o.add(b, h)
    d, e = two_sum(o, d, e)
    f, g = two_sum(o, f, g)
    b, g = two_sum(o, b, g)
    c, d = fast_two_sum(o, c, d)
    e, f = two_sum(o, e, f)
    a, c = fast_two_sum(o, a, c)
    d, e = fast_two_sum(o, d, e)
    b, d = two_sum(o, b, d)
    c, g = fast_two_sum(o, c, g)
    e = o.add(e, f)
    b, c = two_sum(o, b, c)
    d, e = two_sum(o, d, e)
    a, b = fast_two_sum(o, a, b)
    c, d = two_sum(o, c, d)
    e = o.add(e, g)
    b, c = fast_two_sum(o, b, c)
    d, e = two_sum(o, d, e)
    a, b = fast_two_sum(o, a, b)
    c, d = fast_two_sum(o, c, d)
    b, c = fast_two_sum(o, b, c)
    d = o.add(d, e)
    a, b = fast_two_sum(o, a, b)
    c, d = fast_two_sum(o, c, d)
    b, c = fast_two_sum(o, b, c)
    c, d = fast_two_sum(o, c, d)
    return [a, b, c, d]


def mul44(o, x, y, fused=False):
    p00, e00 = two_prod(o, x[0], y[0])
    p01, e01 = two_prod(o, x[0], y[1])
    p10, e10 = two_prod(o, x[1], y[0])
    p02, e02 = two_prod(o, x[0], y[2])
    p11, e11 = two_prod(o, x[1], y[1])
    p20, e20 = two_prod(o, x[2], y[0])
    if fused:
        p03 = o.fma(x[0], y[3], o.fma(x[3], y[0], o.fma(x[1], y[2], o.prod(x[2], y[1]))))
    else:
        p03 = o.prod(x[0], y[3])
        p12 = o.prod(x[1], y[2])
        p21 = o.prod(x[2], y[1])
        p30 = o.prod(x[3], y[0])
    p01, p10 = two_sum(o, p01, p10)
    e01, e10 = two_sum(o, e01, e10)
    p02, p20 = two_sum(o, p02, p20)
    e02 = o.add(e02, e20)
    if not fused:
        p03 = o.add(p03, p30)
        p12 = o.add(p12, p21)
    e00, p01 = two_sum(o, e00, p01)
    e01, p11 = two_sum(o, e01, p11)
    e10 = o.add(e10, e02)
    p20 = o.add(p20, e11)
    if not fused:
        p03 = o.add(p03, p12)
    p00, e00 = fast_two_sum(o, p00, e00)
    p01, p10 = fast_two_sum(o, p01, p10)
    e01, p02 = two_sum(o, e01, p02)
    e10 = o.add(e10, p03)
    p11 = o.add(p11, p20)
    p01, e01 = two_sum(o, p01, e01)
    p10 = o.add(p10, p11)
    e10 = o.add(e10, p02)
    p10 = o.add(p10, e01)
    p01, p10 = two_sum(o, p01, p10)
    e00, p01 = two_sum(o, e00, p01)
    p10 = o.add(p10, e10)
    p00, e00 = fast_two_sum(o, p00, e00)
    p01, p10 = two_sum(o, p01, p10)
    e00, p01 = two_sum(o, e00, p01)
    p00, e00 = fast_two_sum(o, p00, e00)
    p01, p10 = fast_two_sum(o, p01, p10)
    e00, p01 = fast_two_sum(o, e00, p01)
    p00, e00 = fast_two_sum(o, p00, e00)
    p01, p10 = fast_two_sum(o, p01, p10)
    e00, p01 = fast_two_sum(o, e00, p01)
    p01, p10 = fast_two_sum(o, p01, p10)
    return [p00, e00, p01, p10]


def sqr4(o, x):
    two = o.two()
    t1, t2, t3 = o.prod(x[1], two), o.prod(x[2], two), o.prod(x[3], two)
    p00, e00 = two_prod(o, x[0], x[0])
    p01, e01 = two_prod(o, x[0], t1)
    p02, e02 = two_prod(o, x[0], t2)
    p11, e11 = two_prod(o, x[1], x[1])
    e00, p01 = two_sum(o, e00, p01)
    e01, p11 = two_sum(o, e01, p11)
    p00, e00 = fast_two_sum(o, p00, e00)
    e01, p02 = two_sum(o, e01, p02)
    p11 = o.add(p11, e11)
    p01, e01 = two_sum(o, p01, e01)
    p01, p10 = two_sum(o, p01, o.add(p11, e01))
    e00, p01 = two_sum(o, e00, p01)
    p10 = o.add(p10, o.add(o.add(e02, o.fma(x[0], t3, o.prod(x[1], t2))), p02))
    p00, e00 = fast_two_sum(o, p00, e00)
    p01, p10 = two_sum(o, p01, p10)
    e00, p01 = two_sum(o, e00, p01)
    p00, e00 = fast_two_sum(o, p00, e00)
    p01, p10 = fast_two_sum(o, p01, p10)
    e00, p01 = fast_two_sum(o, e00, p01)
    p00, e00 = fast_two_sum(o, p00, e00)
    p01, p10 = fast_two_sum(o, p01, p10)
    e00, p01 = fast_two_sum(o, e00, p01)
    p01, p10 = fast_two_sum(o, p01, p10)
    return [p00, e00, p01, p10]


KERNELS = {
    "add_4_4": (2, lambda o, a: add44(o, a[0:4], a[4:8])),
    "mul_4_4": (2, lambda o, a: mul44(o, a[0:4], a[4:8])),
    "mulf_4_4": (2, lambda o, a: mul44(o, a[0:4], a[4:8], fused=True)),
    "sqr_4": (1, lambda o, a: sqr4(o, a[0:4])),
}
