"""The reference runner's kernels of division and square root of two limbs: the listings of
docs/developer/design/divsqrt.md ("The kernels" and the fix-up listings of "IEEE-like results"),
one operation per statement, on IEEE values (refrun.Arith reads and writes the literals; finite
values are integers N meaning N * eta, the non-finite ones Python's inf and nan).  install() adds
them to refrun.Kernels and their variants to refrun.VARIANTS.

The two operations the page adds are computed here, from IEEE 754's rules and exact integers,
without the checker's code (divsqrt.py, which never rounds a quotient or a square root):

- div: a / b rounded to nearest, ties to even, from the two numbers of the format around the
  exact quotient: the smallest number not below |a/b| (refrun.Arith.round_up_fraction), the one
  before it, and the comparison of the two distances; +inf from Omega + ulp(Omega)/2 on; a NaN
  for 0/0, inf/inf and a NaN, the infinity of the signs' product for x/0 and inf/x, a zero for
  x/inf;
- sqrt: the square root rounded to nearest: c, the smallest number of the format whose square is
  not below the radicand (every number of the format is an integer multiple of eta, so c is the
  smallest one not below ceil(sqrt)), the one before it, and the side of their midpoint, decided
  by comparing (c + d)^2 with 4 times the radicand; a NaN below zero and for -inf.

Inside the cores a zero is one zero (the integer 0), as in every kernel of refrun: no claim of a
core is about the sign of a zero, and whether an output is finite does not depend on it.  The fix-up
of a full kernel takes t, the operation on the leading limbs, with the signs of zeros as the line
writes them (refrun.Kernels.tokens), and returns a zero t with its sign: x / -inf = -0,
sqrt(-0) = -0 (the design page's table).

Variants plant one fault each (VARIANTS below), for the selftest (selftest_div.py).  The fix-ups
also honour three of refrun's own: full-no-fixup, full-overflow-sign and full-nan-to-zero.
"""

import math
from fractions import Fraction

INF = math.inf
NINF = -math.inf
NAN = math.nan
NEG_ZERO = "-0x0p+0"

VARIANTS = {
    "div22-drop-tail": "div_2_2 and div_1_2 compute r = y th from y0 alone (mul_2_1(y0, 0, th)): "
                       "the divisor's second limb lost",
    "div21-drop-x1": "div_2_1 and div_2_1_entry compute d without x1",
    "sqrt-drop-correction": "sqrt_2 returns (sqrt(x0), 0) renormalized: the correction sl lost",
    "div-tl-flush": "the quotients' correction tl flushed to zero when it is subnormal",
    "full-div-zero-sign": "the fix-up of a quotient returns a zero t as +0 (x / -inf = +0)",
    "full-div-zero-nan": "the fix-up of a quotient without the selection of a zero t: x / inf is "
                         "a NaN (times_inf(0))",
    "full-sqrt-zero-sign": "the fix-up of a square root returns sqrt(-0) as +0",
}


def _finite(v):
    return type(v) is int


class DivKernels:
    """The kernels, as methods of refrun.Kernels (self.A its Arith, self.v the variant)."""

    # -- the two operations ----------------------------------------------------------------------
    def ds_div(self, a, b):
        """IEEE division rounded to nearest (one zero: the integer 0)."""
        A = self.A
        if _finite(a) and _finite(b):
            if b == 0:
                return NAN if a == 0 else (INF if a > 0 else NINF)
            if a == 0:
                return 0
            q = A.qmin
            f = Fraction(a << -q, b) if q < 0 else Fraction(a, b << q)
            return _nearest(A, f)
        if a != a or b != b:
            return NAN
        if not _finite(a) and not _finite(b):
            return NAN
        if not _finite(a):
            sb = b < 0
            return a if not sb else -a
        return 0                         # finite / inf

    def ds_sqrt(self, a):
        """IEEE square root rounded to nearest."""
        A = self.A
        if not _finite(a):
            return a if a == INF else NAN
        if a < 0:
            return NAN
        if a == 0:
            return 0
        q = A.qmin
        M = a << -q if q < 0 else a >> q if (a >> q) << q == a else None
        if M is None:
            raise ValueError("sqrt in a format with qmin > 0 and an odd radicand")
        g = math.isqrt(M)
        c = g if g * g == M else g + 1
        c = A.round_up_fraction(Fraction(c))
        if c == INF:
            return INF
        if c * c == M:
            return c
        d = A.next_down(c)
        s = (c + d) * (c + d)
        if s < 4 * M:
            return c
        if s > 4 * M:
            return d
        return d if A._canonical(d)[0] % 2 == 0 else c

    # -- the cores --------------------------------------------------------------------------------
    def div_2_2(self, x0, x1, y0, y1):
        A = self.A
        th = self.ds_div(x0, y0)
        rh, rl = self.mul_2_1(y0, 0 if self.v == "div22-drop-tail" else y1, th)
        ph = A.sub(x0, rh)
        dl = A.sub(x1, rl)
        d = A.add(ph, dl)
        tl = self._flush(self.ds_div(d, y0))
        return self.fast_two_sum(th, tl, "final")

    def div_2_1(self, x0, x1, a):
        A = self.A
        th = self.ds_div(x0, a)
        ph, pl = self.two_prod(th, a)
        dh = A.sub(x0, ph)
        dt = A.sub(dh, pl)
        d = dt if self.v == "div21-drop-x1" else A.add(dt, x1)
        tl = self._flush(self.ds_div(d, a))
        return self.fast_two_sum(th, tl, "final")

    def div_2_1_entry(self, x0, x1, a):
        return self.div_2_1(x0, x1, self.guard(a))

    def div_1_2(self, a, y0, y1):
        return self.div_2_2(self.guard(a), 0, y0, y1)

    def sqrt_2(self, x0, x1):
        A = self.A
        sh = self.ds_sqrt(x0)
        e = A.fms(sh, sh, x0)
        r = A.sub(x1, e)
        h2 = A.prod(sh, self._two())
        sl = self.ds_div(r, h2)
        if self.v == "sqrt-drop-correction":
            sl = 0
        return self.fast_two_sum(sh, sl, "final")

    def _two(self):
        q = self.A.qmin
        if q > 1:
            raise ValueError("2 is not a number of a format with qmin > 1")
        return 1 << (1 - q)

    def _flush(self, tl):
        if self.v == "div-tl-flush" and _finite(tl) and tl != 0 and abs(tl) < self.A.lam:
            return 0
        return tl

    # -- the full kernels -------------------------------------------------------------------------
    def _signed(self, i):
        """(value, negative) of input limb i as the line writes it: a zero's sign kept."""
        tok = self.tokens[i]
        v = self.A.read(tok)
        return v, (tok.startswith("-") if _finite(v) else v < 0 if v == v else False)

    def _t_div(self, i, j):
        """IEEE 754's x0 / y0 with signed zeros: (t, negative zero)."""
        a, sa = self._signed(i)
        b, sb = self._signed(j)
        s = sa != sb
        if a != a or b != b:
            return NAN, False
        if not _finite(a) and not _finite(b):
            return NAN, False
        if not _finite(a):
            return (NINF if s else INF), False
        if not _finite(b):
            return 0, s
        if b == 0:
            return (NAN, False) if a == 0 else ((NINF if s else INF), False)
        t = self.ds_div(a, b)
        return t, s if t == 0 else False

    def _t_sqrt(self, i):
        a, sa = self._signed(i)
        if _finite(a) and a == 0:
            return 0, sa
        return self.ds_sqrt(a), False

    def _fixup_div(self, z, t, tneg, fin):
        """The fix-up of a quotient: the core's result when its leading limb is finite, else the
        canonical form of t, a zero t kept (with its sign)."""
        A = self.A
        z0, z1 = z
        if self.v == "full-no-fixup":
            return z0, z1
        f = abs(z0) < INF
        r0 = A.times_inf(t)
        tz = _finite(t) and t == 0 and self.v != "full-div-zero-nan"
        s0 = t if tz else r0
        n = s0 == s0
        s1 = 0 if n else s0
        if not f and fin and self.v == "full-overflow-sign" and n and not tz:
            s0 = -s0
        if f:
            return z0, z1
        if self.v == "full-nan-to-zero" and not n:
            return 0, 0
        if tz and tneg and self.v != "full-div-zero-sign":
            return NEG_ZERO, s1
        return s0, s1

    def _fixup_sqrt(self, z, t, tneg):
        z0, z1 = z
        if abs(z0) < INF or self.v == "full-no-fixup":
            return z0, z1
        n = t == t
        if self.v == "full-nan-to-zero" and not n:
            return 0, 0
        r1 = 0 if n else t
        if _finite(t) and t == 0 and tneg and self.v != "full-sqrt-zero-sign":
            return NEG_ZERO, r1
        return t, r1

    def div_2_2_full(self, x0, x1, y0, y1):
        z = self.div_2_2(x0, x1, y0, y1)
        t, tneg = self._t_div(0, 2)
        return self._fixup_div(z, t, tneg, self._finite(x0, x1, y0, y1))

    def div_2_1_full(self, x0, x1, a):
        z = self.div_2_1(x0, x1, a)
        t, tneg = self._t_div(0, 2)
        return self._fixup_div(z, t, tneg, self._finite(x0, x1, a))

    def div_2_1_full_entry(self, x0, x1, a):
        z = self.div_2_1_entry(x0, x1, a)
        t, tneg = self._t_div(0, 2)
        return self._fixup_div(z, t, tneg, self._finite(x0, x1, a))

    def div_1_2_full(self, a, y0, y1):
        z = self.div_1_2(a, y0, y1)
        t, tneg = self._t_div(0, 1)
        return self._fixup_div(z, t, tneg, self._finite(a, y0, y1))

    def sqrt_2_full(self, x0, x1):
        z = self.sqrt_2(x0, x1)
        t, tneg = self._t_sqrt(0)
        return self._fixup_sqrt(z, t, tneg)


def _nearest(A, f):
    """The rational f (units of eta, nonzero) rounded to nearest, ties to even, +-inf from
    Omega + ulp(Omega)/2 on: the smallest number not below |f| and the one before it."""
    af = abs(f)
    up = A.round_up_fraction(af)
    if up == INF:
        half = Fraction(A.spacing_above(A.omega), 2)
        r = A.omega if af < A.omega + half else INF
    elif up == af:
        r = up
    else:
        down = A.next_down(up)
        below, above = af - down, up - af
        if below != above:
            r = down if below < above else up
        else:
            r = down if A._canonical(down)[0] % 2 == 0 else up
    if r == INF:
        return INF if f > 0 else NINF
    return r if f > 0 else -r


ARITY = {"div_2_2": 4, "div_2_1": 3, "div_2_1_entry": 3, "div_1_2": 3, "sqrt_2": 2,
         "div_2_2_full": 4, "div_2_1_full": 3, "div_2_1_full_entry": 3, "div_1_2_full": 3,
         "sqrt_2_full": 2}


def install(R):
    """Add the kernels to refrun.Kernels, their arities to refrun.ARITY and the variants to
    refrun.VARIANTS."""
    for name, fn in vars(DivKernels).items():
        if not callable(fn) or name.startswith("__"):
            continue
        if hasattr(R.Kernels, name):
            raise RuntimeError("refdiv: refrun.Kernels already has %s" % name)
        setattr(R.Kernels, name, fn)
    R.ARITY.update(ARITY)
    R.VARIANTS.update(VARIANTS)
