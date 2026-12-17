"""The oracle's own tests for the claims of stage S3 (architecture.md, "Claims of the division and
the square root of an interval"): the sets X/Y and sqrt(X) of encloses_interval, whose ranges are
over the domains of the functions (IEEE 1788), and the conditions dividend_large and
radicand_large of tight rounded (intervals.py).

As for the earlier waves, each test compares the oracle with something it does not share code
with: the ranges against the images of sample points of the operands (a divisor near 0 sampled at
+-2^-20 when it reaches 0, where a quotient of these operands is beyond 1 000 only when the range
is unbounded on that side); and hand-written lines whose verdicts are worked out by hand, a right
output passing and a wrong one failing in its statement. The claims are written here, in the shape
of gen/claims.json, for toy kernels named s3_*.
"""

import copy
from fractions import Fraction as Q

from . import expr as X
from . import intervals as IV
from .claims import Claims
from .selftest import test, expect, judge, totals
from .selftest_s1i import X1, XY1, IN1, INY1, OUTZ1, REQ_X, REQ_XY, _kernel, _l, I, NI, EMPTY

KERNELS = [
    _kernel("s3_div_1", INY1, OUTZ1, REQ_XY + ["format(wide)"],
            [{"kind": "encloses_interval", "lower": "zl", "upper": "zu", "set": "x/y",
              "intervals": XY1, "tight": {"kind": "rounded", "steps": 1, "when": "dividend_large"},
              "bounded_when": [{"abs_le": "x/y", "omega": True}], "bounded_exactly": True}]),
    _kernel("s3_sqrt_1", IN1, OUTZ1, REQ_X,
            [{"kind": "encloses_interval", "lower": "zl", "upper": "zu", "set": "sqrt(x)",
              "intervals": X1, "tight": {"kind": "rounded", "steps": 1, "when": "radicand_large"},
              "bounded_when": [{"abs_le": "sqrt(x)", "omega": True}], "bounded_exactly": True}]),
]


def claims_s3(ctx):
    if not hasattr(ctx, "claims_s3"):
        ctx.claims_s3 = Claims({"schema": 1, "kernels": copy.deepcopy(KERNELS)}, "<stage S3>")
    return ctx.claims_s3


# ---------------------------------------------------------------------------
# The ranges

EPS = Q(1, 1 << 20)
BIG = Q(1000)
SCALE = -24                     # the bounds are given at 2^-24: quarters are exact there


def _sticky_holds(v, s, want):
    """Whether the bound v of range_eval (scale s, a sticky bit: an even v is exact, an odd one
    stands for a number strictly between its neighbours) is the extended real number want; want
    may be ("sqrt", t), the square root of t >= 0."""
    if want in (I, NI):
        return v == (IV.INF if want == I else IV.NINF)
    if type(v) is not int:
        return False
    u = Q(2) ** s
    lo, hi = (v * u, v * u) if v % 2 == 0 else ((v - 1) * u, (v + 1) * u)
    if isinstance(want, tuple):
        t = want[1]
        if v % 2 == 0:
            return lo >= 0 and lo * lo == t
        return lo >= 0 and lo * lo < t < hi * hi
    return lo == want if v % 2 == 0 else lo < want < hi


def _range(text, env):
    tree = X.parse(text, quotients=True)
    r = IV.range_eval(tree, {n: tuple(v if v in (IV.INF, IV.NINF) else int(v * 2 ** -SCALE)
                                       for v in ab) + (SCALE,) for n, ab in env.items()})
    return r


def _points(a, b, zero=False):
    """Sample points of [a, b] (bounds Fractions or infinities): the finite bounds, the midpoint,
    1000 beyond a finite bound for an infinite one, and +-EPS beside 0 when 0 is a bound or
    inside."""
    fa = a if a != IV.NINF else None
    fb = b if b != IV.INF else None
    pts = [v for v in (fa, fb) if v is not None]
    if fa is not None and fb is not None:
        pts.append((fa + fb) / 2)
    if fa is None:
        pts.append((fb if fb is not None else 0) - 4 * BIG)
    if fb is None:
        pts.append((fa if fa is not None else 0) + 4 * BIG)
    if zero:
        for e in (EPS, -EPS):
            if (fa is None or fa <= e) and (fb is None or e <= fb):
                pts.append(e)
    return pts


@test
def s3i_range(ctx):
    """intervals.range_eval of X/Y and sqrt(X) against the images of sample points: every pair of
    intervals whose bounds are among -inf, -7/2, -1, -1/4, 0, 1/4, 1, 7/2, +inf (X/Y), and every
    interval of the quarters of [-7/2, 7/2] and the infinities (sqrt(X)). A bound of the range is
    infinite when a sample is beyond 1 000 on that side (the sample at +-2^-20 by a divisor that
    reaches 0, or at 1 000 beyond a finite bound), and is otherwise the least (greatest) image of
    the samples, attained at the bounds; the range is empty when no sample is in the domain."""
    vals = [IV.NINF] + [Q(v, 4) for v in (-14, -4, -1, 0, 1, 4, 14)] + [IV.INF]
    order = {v: i for i, v in enumerate(vals)}
    ivs = [(a, b) for a in vals for b in vals if order[a] <= order[b] and a != IV.INF
           and b != IV.NINF]
    n = 0
    for xa, xb in ivs:
        for ya, yb in ivs:
            img = [x / y for x in _points(xa, xb) for y in _points(ya, yb, True) if y != 0]
            r = _range("x/y", {"x": (xa, xb), "y": (ya, yb)})
            what = "[%s, %s] / [%s, %s]: %s" % (xa, xb, ya, yb, r)
            if not img:
                expect(r is None, what + ", wanted the empty set")
                n += 1
                continue
            expect(r is not None, what + ", wanted a range")
            lo, hi, s = r
            want_lo = NI if min(img) < -BIG else min(img)
            want_hi = I if max(img) > BIG else max(img)
            # x / y tends to 0 for y unbounded: 0 is then a bound without being an image.
            if ya == IV.NINF or yb == IV.INF:
                if want_lo != NI and want_lo > 0 and xa != IV.NINF and xa >= 0 and yb == IV.INF:
                    want_lo = Q(0)
                if want_hi != I and want_hi < 0 and xb != IV.INF and xb <= 0 and yb == IV.INF:
                    want_hi = Q(0)
                if want_lo != NI and want_lo > 0 and xb != IV.INF and xb <= 0 and ya == IV.NINF:
                    want_lo = Q(0)
                if want_hi != I and want_hi < 0 and xa != IV.NINF and xa >= 0 and ya == IV.NINF:
                    want_hi = Q(0)
            expect(_sticky_holds(lo, s, want_lo) and _sticky_holds(hi, s, want_hi),
                   what + ", wanted [%s, %s]" % (want_lo, want_hi))
            n += 1
    quarters = [IV.NINF] + [Q(v, 4) for v in range(-14, 15)] + [IV.INF]
    for i, a in enumerate(quarters):
        for b in quarters[i:]:
            if a == IV.INF or b == IV.NINF:
                continue
            r = _range("sqrt(x)", {"x": (a, b)})
            what = "sqrt([%s, %s]): %s" % (a, b, r)
            dom = [t for t in _points(a, b) if t >= 0] + ([Q(0)] if (a == IV.NINF or a <= 0)
                                                           and (b == IV.INF or b >= 0) else [])
            if not dom:
                expect(r is None, what + ", wanted the empty set")
                n += 1
                continue
            lo, hi, s = r
            want_hi = I if b == IV.INF else ("sqrt", max(dom))
            expect(_sticky_holds(lo, s, ("sqrt", min(dom))) and _sticky_holds(hi, s, want_hi),
                   what + ", wanted [sqrt(%s), %s]" % (min(dom), want_hi))
            n += 1
    # The sticky bit: sqrt(2) is not a multiple of 2^-24 and lies between its neighbours; sqrt(9/4)
    # is 3/2 exactly; 1/3 likewise.
    lo, hi, s = _range("sqrt(x)", {"x": (Q(2), Q(9, 4))})
    expect(lo % 2 == 1 and hi % 2 == 0 and Q(hi) * Q(2) ** s == Q(3, 2), "sqrt([2, 9/4])")
    lo, hi, s = _range("x/y", {"x": (Q(1), Q(1)), "y": (Q(3), Q(3))})
    expect(lo == hi and lo % 2 == 1 and (lo - 1) * Q(2) ** s < Q(1, 3) < (lo + 1) * Q(2) ** s,
           "[1, 1] / [3, 3]")
    return "%d ranges" % n


# ---------------------------------------------------------------------------
# Hand-written lines (binary64: T = 2^106 eta = 2^-968)

T = 2.0 ** -968
OMEGA = float.fromhex("0x1.fffffffffffffp+1023")
THIRD_DN = float.fromhex("0x1.5555555555555p-2")
THIRD_UP = float.fromhex("0x1.5555555555556p-2")
R2_DN = float.fromhex("0x1.6a09e667f3bccp+0")
R2_UP = float.fromhex("0x1.6a09e667f3bcdp+0")
HAND = [
    # The quotient: [1, 2] / [3, 3] is [1/3, 2/3] rounded outward; a bound not rounded fails I3.
    (_l("s3_div_1", (1, 2, 3, 3), (THIRD_DN, 2 * THIRD_UP)), ()),
    (_l("s3_div_1", (1, 2, 3, 3), (THIRD_UP, 2 * THIRD_UP)), ("I3",)),
    (_l("s3_div_1", (1, 2, 3, 3), (float.fromhex("0x1.5555555555554p-2"), 2 * THIRD_UP)),
     ("I4",)),
    # An exact quotient with a large dividend is exact (dividend_large); with a dividend below T
    # one step beyond it is allowed.
    (_l("s3_div_1", (6, 6, 3, 3), (2, 2)), ()),
    (_l("s3_div_1", (6, 6, 3, 3), (float.fromhex("0x1.fffffffffffffp+0"), 2)), ("I4",)),
    (_l("s3_div_1", (3 * T / 4, 3 * T / 4, 3, 3), (float.fromhex("0x1.fffffffffffffp-971"),
                                                   T / 4)), ()),
    # A divisor that reaches 0: [1, 2] / [0, 4] is [1/4, +inf]; [-1, 2] / [0, 4] the whole line;
    # [1, 2] / [-4, 0] is [-inf, -1/4]; [0, 0] / [-1, 4] is [0, 0]; [1, 2] / [0, 0] is empty.
    (_l("s3_div_1", (1, 2, 0, 4), (0.25, I)), ()),
    (_l("s3_div_1", (1, 2, 0, 4), (0.25, OMEGA)), ("I3",)),
    (_l("s3_div_1", (-1, 2, 0, 4), (NI, I)), ()),
    (_l("s3_div_1", (1, 2, -4, 0), (NI, -0.25)), ()),
    (_l("s3_div_1", (0, 0, -1, 4), (0, 0)), ()),
    (_l("s3_div_1", (0, 0, -1, 4), (NI, I)), ("I4",)),
    (_l("s3_div_1", (1, 2, 0, 0), EMPTY), ()),
    (_l("s3_div_1", (1, 2, 0, 0), (NI, I)), ("I2",)),
    # Unbounded operands: [1, +inf] / [1, +inf] is [0, +inf]; [1, 2] / [1, +inf] is [0, 2].
    (_l("s3_div_1", (1, I, 1, I), (0, I)), ()),
    (_l("s3_div_1", (1, 2, 1, I), (0, 2)), ()),
    (_l("s3_div_1", (1, 2, 1, I), (2.0 ** -1074, 2)), ("I3",)),
    # Beyond Omega: [2^1000, 2^1000] / [2^-100, 2^-100] has an unbounded result (I5).
    (_l("s3_div_1", (2.0 ** 1000, 2.0 ** 1000, 2.0 ** -100, 2.0 ** -100), (OMEGA, I)), ()),
    (_l("s3_div_1", (2.0 ** 1000, 2.0 ** 1000, 2.0 ** -100, 2.0 ** -100), (OMEGA, OMEGA)),
     ("I3",)),
    # The square root: the domain clips X, [-4, 2] gives [0, sqrt 2]; X below 0 the empty set.
    (_l("s3_sqrt_1", (-4, 2), (0, R2_UP)), ()),
    (_l("s3_sqrt_1", (-4, 2), (0, R2_DN)), ("I3",)),
    (_l("s3_sqrt_1", (2, 4), (R2_DN, 2)), ()),
    (_l("s3_sqrt_1", (2, 4), (R2_UP, 2)), ("I3",)),
    (_l("s3_sqrt_1", (4, 4), (float.fromhex("0x1.fffffffffffffp+0"), 2)), ("I4",)),
    (_l("s3_sqrt_1", (-3, -1), EMPTY), ()),
    (_l("s3_sqrt_1", (-3, -1), (0, 0)), ("I2",)),
    (_l("s3_sqrt_1", (NI, 0), (0, 0)), ()),
    (_l("s3_sqrt_1", (1, I), (1, I)), ()),
    (_l("s3_sqrt_1", (1, I), (1, OMEGA)), ("I3",)),
]


@test
def s3i_judge(ctx):
    """Hand-written lines judged as worked out by hand: a right output passes, a wrong one fails in
    the statement named, for X/Y (a divisor away from 0, touching it, containing it, [0, 0];
    unbounded operands; an exact quotient above and below T; a range beyond Omega) and sqrt(X)
    (the domain clipping X, X below 0, an exact root, an unbounded X)."""
    from .selftest_enc import failed_statements
    cl = claims_s3(ctx)
    n = 0
    for line, want in HAND:
        kernel = line.split()[0]
        s = judge([line], cl)
        t = totals(s)
        expect(t["invalid"] == 0 and t["judged"] == 1, "%s: not judged (%s)" % (line, t))
        got = failed_statements(s, kernel)
        if not want:
            expect(t["failed"] == 0, "%s failed: %s" % (line, sorted(got)))
        else:
            expect(t["failed"] == 1, "%s passed, wanted a failure of %s" % (line, list(want)))
            expect(all(any(g.startswith(w) for g in got) for w in want),
                   "%s: failed %s, not %s" % (line, sorted(got), list(want)))
        n += 1
    return "%d hand-written lines, %d of them failing" % (n, sum(1 for _l_, w in HAND if w))


@test
def s3i_reading(ctx):
    """The sets of stage S3 are read only as X/Y of two names and sqrt(X) of one, and the
    conditions only on their sets."""
    bad = [("x/x", XY1, "dividend_large"), ("(x/y)+x", XY1, "dividend_large"),
           ("sqrt(x)+y", XY1, "radicand_large"), ("x/y", XY1, "radicand_large"),
           ("sqrt(x)", X1, "dividend_large"), ("x*y", XY1, "dividend_large")]
    for text, ivs, when in bad:
        k = copy.deepcopy(KERNELS[0] if ivs is XY1 else KERNELS[1])
        e = k["ensures"][0]
        e.update(set=text, intervals=ivs)
        e["tight"]["when"] = when
        e["bounded_when"] = [{"abs_le": text, "omega": True}]
        c = Claims({"schema": 1, "kernels": [k]}, "<malformed>")
        expect(k["name"] in c.broken, "%s with when=%s was read" % (text, when))
    cl = claims_s3(ctx)
    expect(not cl.broken and len(cl.kernels) == len(KERNELS),
           "toy kernels of stage S3 set aside: %s" % cl.broken)
    return "%d malformed claims set aside" % len(bad)

