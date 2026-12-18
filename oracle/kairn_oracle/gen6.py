"""Random operands and enumerations for the interval kernels (architecture.md, "Claims of the
interval kernels" and "... two limbs and the enclosure interface"; milestone2.md, "Interval kernels"
and "One enclosure interface").

Each kernel gets a family from its claims, chosen before the families of the earlier waves:

    ivop       an encloses_interval entry (interval_neg_k, interval_add_k, interval_sub_k,
               interval_mul_k): operands are canonical intervals
    ivset      an interval_set entry (interval_hull_k, interval_intersection_k)
    ivmake     makes_interval, or makes_ball from the bounds of an interval (interval_make_k,
               ball_from_interval_2): the given bounds are any values
    ivmid      ball_of_interval or splits (interval_mid_rad_1, interval_to_ball_1,
               interval_split_1)
    ballbound  set_bound or interval_of_ball (ball_lower_as_k, ball_upper_as_k,
               ball_to_interval_1): a ball operand
    outward    outward, or encloses with no ball (add_ball_2_2, mul_ball_2_2, the bounds of two
               limbs add_down_2_2 ... mul_dir_2_2, and mul_ext_2_2 in the extended domain)
    dirmul     bound and rounded with zero_factor (mul_dir_1): the strata of gen4's dirprod for
               finite operands, and its own for infinite and zero ones (never a NaN: not_nan)
    ivnum      an interval_number entry (stage S1: the width, magnitude, mignitude of an interval)
    ivcancel   an interval_cancel entry (stage S1: the cancellative subtraction)

The ivop family also takes the sets of stage S1 (architecture.md, "Claims of the interval kernels
of stage S1"): a function of a name (abs, the roundings to an integer), min and max of two names,
and the square of a name, each with strata of its own.

ball_narrow_2_1, an encloses of a ball of the extended domain, keeps the family of gen3.py.

Every family has the strata every family has (uniform, underflow, overflow, zero, pow2,
extreme), read for its operands, and strata of its own, which come round twice per cycle:

    ivop       special    each operand the empty set, the whole line, a half-line on either
                          side, [0, 0], a point, or bounded (at least one of them special)
               point      points and intervals whose bounds are one step apart
               threshold  bounded operands whose exact range reaches the limit of bounded_when
                          (Omega, or 2^(qmax+p+E)) just inside or just outside, on either side
               cancel     (sums) bounds that nearly cancel: the bound of the range tiny
               zerosum    (sums) a bound of the range exactly zero (exact_when true)
               zeroinf    (products) [0, 0] or a zero bound against an unbounded operand
               aroundp    (products) products of bounds around P = 2^(2p-1) eta (product_large
                          true and false)
    ivset      special, point (equal intervals and points), disjoint, touch (one common point),
               nested
    ivmake     nanbound (a NaN bound, the other any value), reversed (lo > hi), infinities
               (each bound infinite or finite: half-lines, the whole line, equal infinities),
               point; for a ball from an interval also oddeta (bounds odd multiples of eta below
               2N, where halving is not exact) and top (bounds at and near +-Omega)
    ivmid      special, point, step (bounds one step apart), oddeta, top ([-Omega, Omega],
               [Omega, Omega] and their neighbours)
    ballbound  ballstates (the whole line and the empty set), radii (radii of every size against
               the center), cross (a radius about the magnitude of the center: c - r or c + r
               small, zero or of the other sign), beyond (c - r below -Omega or c + r above
               Omega), exactend (c - r and c + r numbers of the format, or not, by one bit)
    outward    sums: cancel, zerosum (x + y = 0 exactly, x - y = 0), close, apart, tiny (values
               near the underflow range, where the absolute term is most of the bound);
               products: close, tiny, aroundp, exactprod; in the extended domain also nonfinite
               (an infinite operand), zeroinf (a zero against an infinite operand) and edge
               (products near the overflow threshold)
    dirmul     gen4's aroundp, tiny, exactprod, beyond, and nonfinite (an infinite operand, the
               other finite, zero or infinite), zeroinf (a zero against an infinity), zerofactor
               (a zero against any number)

and those of stage S1:

    ivop       abs: special, point, straddle (an interval about 0, or with a bound 0); the
               roundings to an integer: special, point, integers (bounds at, halfway between and
               one step from integers, and beyond 2^p where every number is one); min, max:
               special, point, and ivset's disjoint, touch, nested; the square: special, point,
               straddle, threshold (a bound about the square root of the limit of bounded_when)
               and aroundp (bounds about the square root of P, product_large true and false)
    ivnum      special, point, step, straddle, top; for bounds of two limbs also beyond and
               threshold (ivmid's)
    ivcancel   special (each operand the empty set, a half-line, the whole line, ...), point,
               nested (one inside the other, either way), band (operands of widths equal or a
               few steps apart: xl - yl and xu - yu within a few ulps of each other, on either
               side), top (a minuend about [-Omega, Omega]: an inner difference beyond Omega)

Every case is checked against the requirements before it is written (valid6, written from the
definitions), and the selftest checks that no stratum produces an invalid case.  The enumeration
of a kernel of the extended domain (IvExhaustiveGen) takes an interval as one operand, as gen3
takes a ball: every canonical interval of its bounds (the empty set, the bounded intervals, the
half-lines and the whole line), restrictions on its lower and upper input applying to the finite
lower and upper bounds.
"""

from . import fmt as F
from . import gen as G
from . import gen2 as G2
from . import gen3 as G3
from . import gen4 as G4

INF, NINF, NAN = F.POS_INF, F.NEG_INF, F.NAN
COMMON = G2.COMMON

STRATA_OWN = {
    ("ivop", "+"): ("special", "point", "threshold", "cancel", "zerosum"),
    ("ivop", "-"): ("special", "point", "threshold", "cancel", "zerosum"),
    ("ivop", "*"): ("special", "point", "threshold", "zeroinf", "aroundp"),
    ("ivop", "neg"): ("special", "point"),
    ("ivset", None): ("special", "point", "disjoint", "touch", "nested"),
    ("ivmake", "interval"): ("nanbound", "reversed", "infinities", "point"),
    ("ivmake", "ball"): ("nanbound", "reversed", "infinities", "point", "oddeta", "top"),
    ("ivmid", None): ("special", "point", "step", "oddeta", "top"),
    ("ballbound", None): ("ballstates", "radii", "cross", "beyond", "exactend"),
    ("outward", "+"): ("cancel", "zerosum", "close", "apart", "tiny"),
    ("outward", "-"): ("cancel", "zerosum", "close", "apart", "tiny"),
    ("outward", "*"): ("close", "tiny", "aroundp", "exactprod"),
    ("dirmul", None): ("aroundp", "tiny", "exactprod", "beyond", "nonfinite", "zeroinf",
                       "zerofactor"),
    # The conversions of two limbs (architecture.md, "Claims of the enclosure interface: the
    # conversions of two limbs"): interval_mid_rad_2, interval_to_ball_2, interval_split_2 and
    # ball_to_interval_2 have the strata of their families and two more each: bounds of two limbs
    # beyond Omega (a half-line or a bounded interval whose bound is (+-Omega, +-t), or a ball
    # whose ends are) and bounds at the limit of finite_when or bounded_when, 2^(qmax+p-2), just
    # inside or outside; and for ball_to_interval_2 an end exactly zero (exact_when).
    ("ivmid", "two"): ("special", "point", "step", "oddeta", "top", "beyond", "threshold"),
    ("ballbound", "two"): ("ballstates", "radii", "cross", "beyond", "exactend", "threshold",
                           "zeroend"),
}
# Stage S1 (architecture.md, "Claims of the interval kernels of stage S1"): a function of a set of
# encloses_interval, ("ivop", the function) and ("ivop", "sqr") for X*X; interval_number (ivnum) and
# interval_cancel (ivcancel).
S1_INTEGERS = ("floor", "ceil", "trunc", "round_even", "round_away")
STRATA_OWN.update({("ivop", "abs"): ("special", "point", "straddle"),
                   ("ivop", "min"): ("special", "point", "disjoint", "touch", "nested"),
                   ("ivop", "max"): ("special", "point", "disjoint", "touch", "nested"),
                   ("ivop", "sqr"): ("special", "point", "straddle", "threshold", "aroundp"),
                   ("ivnum", None): ("special", "point", "step", "straddle", "top"),
                   ("ivnum", "two"): ("special", "point", "step", "straddle", "top", "beyond",
                                      "threshold"),
                   ("ivcancel", None): ("special", "point", "nested", "band", "top")})
STRATA_OWN.update({("ivop", f): ("special", "point", "integers") for f in S1_INTEGERS})
# Stage S3 (architecture.md, "Claims of the division and the square root of an interval"): X/Y and
# sqrt(X), whose ranges are over the domains of the functions.
STRATA_OWN.update({("ivop", "/"): ("special", "point", "threshold", "divzero", "aroundt",
                                   "exactq"),
                   ("ivop", "sqrt"): ("special", "point", "negative", "aroundt", "exactq")})
# The strata of the extended domain added to the outward family's for mul_ext_2_2.
OUTWARD_EXTENDED = ("nonfinite", "zeroinf", "edge")
FAMILIES = ("ivop", "ivset", "ivmake", "ivmid", "ballbound", "outward", "dirmul", "ivnum",
            "ivcancel")


def family_of(kernel):
    """The family of an interval kernel, or None."""
    kinds = {e.kind for e in kernel.ensures}
    if "encloses_interval" in kinds:
        return "ivop"
    if "interval_set" in kinds:
        return "ivset"
    if "interval_number" in kinds:
        return "ivnum"
    if "interval_cancel" in kinds:
        return "ivcancel"
    if "makes_interval" in kinds or any(e.kind == "makes_ball" and getattr(e, "iv", False)
                                        for e in kernel.ensures):
        return "ivmake"
    if kinds & {"ball_of_interval", "splits"}:
        return "ivmid"
    if kinds & {"set_bound", "interval_of_ball"}:
        return "ballbound"
    if "outward" in kinds or any(e.kind == "encloses" and not e.balls for e in kernel.ensures):
        return "outward"
    if any(getattr(e, "zero_factor", False) and e.kind in ("bound", "rounded")
           for e in kernel.ensures):
        return "dirmul"
    return None


def strata_of(family, op, extended):
    """(strata, schedule) of a family: the common strata, then those of its own twice."""
    own = STRATA_OWN[(family, op)]
    if family == "outward" and extended:
        own = own + OUTWARD_EXTENDED
    strata = COMMON + own
    schedule = ("uniform",) + tuple(s for s in own for _ in range(2)) + COMMON[1:]
    return strata, schedule


class Shape6:
    def __init__(self, kernel):
        self.kernel = kernel
        self.family = family_of(kernel)
        if self.family is None:
            raise G.GenError("%s: not an interval kernel" % kernel.name)
        self.names = [n for n, _ in kernel.inputs]
        self.limbs = dict(kernel.inputs)
        self.extended = kernel.extended
        self.not_nan = {r[1] for r in kernel.requires if r[0] == "not_nan"}
        self.intervals = list(kernel.interval_requires)
        self.balls = list(kernel.ball_requires)
        op = None
        fam = self.family
        if fam == "ivop":
            e = next(e for e in kernel.ensures if e.kind == "encloses_interval")
            self.ivnames = list(e.intervals)
            self.pairs = [e.intervals[n] for n in self.ivnames]
            t = e.set_tree
            op = "neg" if t[0] == "neg" else t[0]
            if t[0] == "*" and t[1] == t[2]:
                # Stage S1: the square of a name, one operand.
                op = "sqr"
                self.pairs = [e.intervals[t[1][1]]]
            elif t[0] == "sqrt":
                # Stage S3: the square root of a name, one operand.
                self.pairs = [e.intervals[t[1][1]]]
            elif t[0] in ("+", "-", "*", "min", "max", "/"):
                # The interval names in the order of the set (x then y).
                order = [t[1][1], t[2][1]] if t[1][0] == "name" and t[2][0] == "name" else None
                if order:
                    self.pairs = [e.intervals[n] for n in order]
            # (the conditions on the range; stage S3's on the dividend of X/Y, of two limbs, aside)
            self.bw = [b for b in e.bounded_when if b[0] != "operand"]
            self.k = self.limbs[self.pairs[0][0]]
        elif fam == "ivset":
            e = next(e for e in kernel.ensures if e.kind == "interval_set")
            self.pairs = list(e.intervals.values())
            self.k = self.limbs[self.pairs[0][0]]
        elif fam in ("ivnum", "ivcancel"):
            e = next(e for e in kernel.ensures if e.kind in ("interval_number", "interval_cancel"))
            self.pairs = list(e.intervals.values())
            self.k = self.limbs[self.pairs[0][0]]
            op = "two" if fam == "ivnum" and self.k == 2 else None
        elif fam == "ivmake":
            e = next(e for e in kernel.ensures if e.kind in ("makes_interval", "makes_ball"))
            self.given = (e.from_lower, e.from_upper)
            self.k = self.limbs[e.from_lower]
            op = "ball" if e.kind == "makes_ball" else "interval"
        elif fam == "ivmid":
            e = next(e for e in kernel.ensures if e.kind in ("ball_of_interval", "splits"))
            self.pairs = [e.from_pair]
            self.k = self.limbs[e.from_pair[0]]
            # Bounds of two limbs: the conversions of two limbs.
            op = "two" if self.k == 2 else None
        elif fam == "ballbound":
            (self.center, self.radius), = self.balls
            self.k = self.limbs[self.center]
            # interval_of_ball with bounds of two limbs (ball_to_interval_2); set_bound of a ball
            # of two limbs (ball_lower_as_2, ball_upper_as_2) keeps the strata of the family.
            if any(e.kind == "interval_of_ball" and getattr(e, "two", False)
                   for e in kernel.ensures):
                op = "two"
        elif fam == "outward":
            t = kernel.value_tree
            op = t[0]
            self.pair = (t[1][1], t[2][1])
            self.k = self.limbs[self.pair[0]]
        else:
            t = kernel.value_tree
            self.pair = (t[1][1], t[2][1])
            self.k = 1
            # A finite view for gen4's dirprod strata (finite operands, no requirement).
            view = _FiniteView(kernel)
            self.dirprod = G2.Shape2(view)
        self.op = op
        self.strata, self.schedule = strata_of(fam, op, self.extended)


class _FiniteView:
    """The kernel as gen2 and gen4 see its finite operands: no interval() or not_nan()."""

    def __init__(self, k):
        self.name = k.name
        self.inputs = k.inputs
        self.outputs = k.outputs
        self.masks = k.masks
        self.input_names = k.input_names
        self.value = k.value
        self.value_tree = k.value_tree
        self.requires = [r for r in k.requires if r[0] not in ("interval", "not_nan")]
        self.ensures = k.ensures


# ---------------------------------------------------------------------------
# Numbers and bounds

def _inf(k, sign):
    return [INF if sign > 0 else NINF] + [0] * (k - 1)


def _nan(k):
    return [NAN] * k


def _number(fmt, rng, k, stratum):
    """A finite number of k limbs for a common stratum (or uniform)."""
    s = stratum if stratum in COMMON else "uniform"
    if k == 1:
        return [G2.limb(fmt, rng, s)]
    return G2.expansion(fmt, rng, s)


def _value(v):
    """The value of a bound in the extended reals (fixed, or an infinity)."""
    if all(type(t) is int for t in v):
        return sum(v)
    return v[0]


def _key(v):
    x = _value(v)
    return (-1, 0) if x == NINF else (1, 0) if x == INF else (0, x)


def _sorted2(a, b):
    return (a, b) if _key(a) <= _key(b) else (b, a)


def _from_value(fmt, k, v):
    """The k-limb number nearest a fixed value v (for two limbs, its normalized pair when v is
    the sum of two numbers of the format), or None."""
    if k == 1:
        r = F.rn_fixed(fmt, v)
        return [r] if type(r) is int else None
    h = F.rn_fixed(fmt, v)
    if type(h) is not int:
        return None
    t = v - h
    if not F.is_member(fmt, t):
        t = F.rn_fixed(fmt, t)
        if type(t) is not int:
            return None
    pair = [h, t]
    return pair if F.normalized_limbs(fmt, pair) else [h, 0]


def _step(fmt, k, v, up):
    """A bound one step above (up) or below v: the next number for one limb; for two, the second
    limb moved by its unit (eta at least), renormalized."""
    if k == 1:
        n = F.succ(fmt, v[0]) if up else F.pred(fmt, v[0])
        return [n] if type(n) is int else None
    u = max(F.ulp(fmt, v[1]) if v[1] else 1, 1)
    cand = _from_value(fmt, 2, sum(v) + (u if up else -u))
    return cand


def _interval(fmt, rng, k, stratum):
    """A bounded interval of two numbers of a common stratum, sorted."""
    a = _number(fmt, rng, k, stratum)
    b = _number(fmt, rng, k, stratum) if not (stratum == "zero" and rng.bits(1)) else [0] * k
    return _sorted2(a, b)


SPECIALS = ("empty", "whole", "below", "above", "zero", "point", "bounded")


def _special(fmt, rng, k, kind=None):
    kind = kind or SPECIALS[rng.below(len(SPECIALS))]
    if kind == "empty":
        return _inf(k, 1), _inf(k, -1)
    if kind == "whole":
        return _inf(k, -1), _inf(k, 1)
    if kind == "below":
        return _inf(k, -1), _number(fmt, rng, k, ("uniform", "zero", "extreme")[rng.below(3)])
    if kind == "above":
        return _number(fmt, rng, k, ("uniform", "zero", "extreme")[rng.below(3)]), _inf(k, 1)
    if kind == "zero":
        return [0] * k, [0] * k
    if kind == "point":
        a = _number(fmt, rng, k, "uniform")
        return a, list(a)
    return _interval(fmt, rng, k, "uniform")


def _point(fmt, rng, k):
    """A point, an interval whose bounds are one step apart, or [0, 0], or [-eta, eta]-like."""
    j = rng.below(4)
    a = _number(fmt, rng, k, ("uniform", "underflow", "extreme", "pow2")[rng.below(4)])
    if j == 0:
        return a, list(a)
    if j == 1:
        b = _step(fmt, k, a, True)
        return (a, b) if b else (a, list(a))
    if j == 2:
        return [0] * k, [0] * k
    one = [1] + [0] * (k - 1)
    return [-1] + [0] * (k - 1), one


def _near(fmt, rng, v):
    """v (fixed, positive) or a neighbour, one to three steps away."""
    for _ in range(rng.below(4)):
        n = F.succ(fmt, v) if rng.bits(1) else F.pred(fmt, v)
        if type(n) is int and n > 0:
            v = n
    return v


# ---------------------------------------------------------------------------
# ivop

def _limit_fixed(fmt, kind, e):
    """The limit of a bounded_when condition as a fixed value (it may exceed Omega)."""
    if kind == "omega":
        return fmt.omega
    t = fmt.qmax + fmt.p + e - fmt.qmin
    return 1 << t if t >= 0 else 1


def _threshold_pair(fmt, rng, sh):
    """Bounded operands of x op y whose range reaches the limit of bounded_when just inside or
    just outside, on the side of the upper bound or of the lower bound."""
    k = sh.k
    kind, e = sh.bw[rng.below(len(sh.bw))] if sh.bw else ("omega", None)
    T = _limit_fixed(fmt, kind, e)
    inside = rng.bits(1)
    # The target magnitude: the limit, or one unit of the format beyond it either way.
    t = T if rng.bits(1) else (T - F.ulp(fmt, min(T, fmt.omega)) if inside else
                               T + F.ulp(fmt, min(T, fmt.omega)))
    neg = rng.bits(1)
    op = sh.op
    xs, ys = [], []
    def inner(v, toward):
        # The other bound of an interval whose outer bound is v: on the side `toward` of it (a
        # number of the other sign, zero, or v itself).
        j = rng.below(3)
        if j == 0:
            return list(v)
        if j == 1:
            return [0] * k
        w = _number(fmt, rng, k, "uniform")
        return w if toward * w[0] >= 0 else [-t for t in w]

    if op in ("+", "-"):
        a = rng.between(t // 4 + 1, max(t // 4 + 1, min(fmt.omega, t - 1)))
        av = _from_value(fmt, k, min(a, fmt.omega))
        if av is None:
            return None
        bv = _from_value(fmt, k, max(min(t - sum(av), fmt.omega), 0))
        if bv is None:
            return None
        # The outer bounds: x + y, the upper bounds (or minus the lower bounds) summing to about
        # t; x - y, x's upper bound minus y's lower bound (or x's lower minus y's upper).
        s = -1 if neg else 1
        hx = [s * v for v in av]
        hy = [s * v for v in bv] if op == "+" else [-s * v for v in bv]
        x = (hx, inner(hx, -s))
        y = (hy, inner(hy, -s if op == "+" else s))
        x, y = _sorted2(*x), _sorted2(*y)
        return x, y
    # x * y: the product of two bounds about t.
    ea = rng.between(max(fmt.qmin, fmt.binade(min(t, fmt.omega)) - fmt.emax),
                     min(fmt.emax, fmt.binade(min(t, fmt.omega)) - fmt.qmin))
    a = G.in_binade(fmt, rng, ea)
    # b about t / a, at the scale of fixed values: t eta / (a eta) -> (t / a) units of eta^0...
    num = t << (-fmt.qmin) if fmt.qmin < 0 else t >> fmt.qmin
    b = F.rdir(fmt, max(num // a, 1), fmt.qmin, False) if num // a else 1
    b = min(max(_near(fmt, rng, b), 1), fmt.omega)
    av, bv = _from_value(fmt, k, a), _from_value(fmt, k, b)
    if av is None or bv is None:
        return None
    if neg:
        bv = [-v for v in bv]
    x = _sorted2(av, _number(fmt, rng, k, "underflow") if rng.bits(1) else [0] * k)
    y = _sorted2(bv, _number(fmt, rng, k, "underflow") if rng.bits(1) else [0] * k)
    return x, y


def _ivop(fmt, sh, rng, stratum):
    k = sh.k
    n = len(sh.pairs)
    if stratum in COMMON:
        ivs = [_interval(fmt, rng, k, stratum) for _ in range(n)]
        if stratum == "overflow" and n == 2 and sh.op in ("+", "-", "*") and rng.bits(1):
            # Bounds of one sign in the top binades: the range beyond Omega.
            s = rng.sign()
            for j in range(2):
                a = [s * abs(G2._top(fmt, rng))] + [0] * (k - 1)
                b = _number(fmt, rng, k, "overflow")
                ivs[j] = _sorted2(a, b)
        return ivs
    if stratum in ("threshold", "aroundp") and sh.op == "sqr":
        return [_sqrt_interval(fmt, rng, sh, stratum)]
    if sh.op in ("/", "sqrt") and stratum in ("threshold", "divzero", "aroundt", "exactq",
                                              "negative"):
        return _divsqrt_case(fmt, rng, sh, stratum)
    if stratum == "special":
        ivs = [_special(fmt, rng, k) if rng.bits(1) else _interval(fmt, rng, k, "uniform")
               for _ in range(n)]
        j = rng.below(n)
        ivs[j] = _special(fmt, rng, k, SPECIALS[rng.below(len(SPECIALS) - 1)])
        return ivs
    if stratum == "point":
        return [_point(fmt, rng, k) if rng.chance(3, 4) else _interval(fmt, rng, k, "uniform")
                for _ in range(n)]
    if stratum == "threshold":
        r = _threshold_pair(fmt, rng, sh) if n == 2 else None
        return list(r) if r else [_interval(fmt, rng, k, "overflow") for _ in range(n)]
    if stratum in ("cancel", "zerosum"):
        x = _interval(fmt, rng, k, "uniform" if rng.bits(1) else "extreme")
        y = list(_interval(fmt, rng, k, "uniform"))
        s = -1 if sh.op == "+" else 1
        # x + y: yl about -xl and yu about -xu; x - y: yu about xl, yl about xu.
        sides = [(0, 0), (1, 1)] if sh.op == "+" else [(1, 0), (0, 1)]
        for jy, jx in sides:
            if not rng.chance(3, 4):
                continue
            v = [s * t for t in x[jx]]
            if stratum == "cancel":
                st = _step(fmt, k, v, rng.bits(1))
                v = st or v
                if k == 2 and rng.bits(1):
                    # The leading limbs cancel, the tails do not.
                    v = [v[0], G.tail_for(fmt, rng, v[0], "near")]
                    if not F.normalized_limbs(fmt, v):
                        v = [v[0], 0]
            y[jy] = v
        lo, hi = y
        if _key(lo) > _key(hi):
            lo, hi = hi, lo
        return [x, (lo, hi)]
    if stratum == "zeroinf":
        z = [0] * k
        zero = rng.below(3)
        if zero == 0:
            a = (list(z), list(z))
        elif zero == 1:
            a = (list(z), _number(fmt, rng, k, "uniform"))
            a = _sorted2(*a)
        else:
            a = _sorted2(list(z), [-abs(_number(fmt, rng, k, "uniform")[0])] + [0] * (k - 1))
        b = _special(fmt, rng, k, ("whole", "below", "above")[rng.below(3)])
        return [a, b] if rng.bits(1) else [b, a]
    if stratum == "aroundp":
        A, B = G4._prod_operands(fmt, rng, "aroundp")
        av, bv = [A] + [0] * (k - 1), [B] + [0] * (k - 1)
        x = _sorted2(av, _number(fmt, rng, k, "underflow") if rng.bits(1) else list(av))
        y = _sorted2(bv, _number(fmt, rng, k, "underflow") if rng.bits(1) else list(bv))
        return [x, y]
    if stratum == "straddle":
        return [_straddle(fmt, rng, k) for _ in range(n)]
    if stratum == "integers":
        return [_sorted2(_integer_near(fmt, rng, k), _integer_near(fmt, rng, k)) for _ in range(n)]
    if stratum in ("disjoint", "touch", "nested"):
        return _ivset(fmt, sh, rng, stratum)
    raise G.GenError("unknown stratum %r" % stratum)


# Stage S3: the strata of X/Y and sqrt(X).

def _signed(v, neg):
    return [-t for t in v] if neg else list(v)


def _short(fmt, rng, lo_e, hi_e):
    """A positive number of one limb with one to three set bits, its leading bit's exponent in
    [lo_e, hi_e] (clipped to the format)."""
    lo_e, hi_e = max(lo_e, fmt.qmin), min(hi_e, fmt.emax)
    if lo_e > hi_e:
        lo_e = hi_e
    return G.in_binade(fmt, rng, rng.between(lo_e, hi_e), "short")


def _exact_multiple(fmt, rng, y):
    """A number of the format that is y times a number of the format (an exact quotient by y), or
    None: y times a short odd factor and a power of two."""
    for _ in range(8):
        m = (1, 3, 5, 7)[rng.below(4)]
        j = rng.between(-fmt.p - 2, fmt.p + 2)
        v = y * m
        if j >= 0:
            v <<= j
        elif v % (1 << -j):
            continue
        else:
            v >>= -j
        if v and F.is_member(fmt, v) and v <= fmt.omega:
            return v
    return None


def _around(fmt, rng, t):
    """A number of the format about the fixed value t > 0, zero to three steps from its rounding."""
    v = F.rn_fixed(fmt, t)
    if type(v) is not int:
        v = fmt.omega
    return max(min(_near(fmt, rng, max(v, 1)), fmt.omega), 1)


def _divsqrt_case(fmt, rng, sh, stratum):
    k = sh.k
    z = [0] * k
    T = 1 << (2 * fmt.p)          # dividend_large and radicand_large: 2^(2p) eta
    if sh.op == "sqrt":
        if stratum == "negative":
            # Below 0, touching it, or about it: the domain clips the operand.
            a = [-abs(_number(fmt, rng, k, ("uniform", "underflow", "extreme")[rng.below(3)])[0])]
            b = [-abs(_number(fmt, rng, k, ("uniform", "underflow")[rng.below(2)])[0])]
            a, b = _sorted2(a + z[1:], b + z[1:])
            j = rng.below(4)
            if j == 1:
                b = list(z)
            elif j == 2:
                b = _number(fmt, rng, k, "uniform")
                b = _signed(b, b[0] < 0)
            elif j == 3:
                a = _inf(k, -1)
            return [(a, b)]
        if stratum == "aroundt":
            # Bounds about T, where radicand_large changes.
            a = [_around(fmt, rng, T)] + z[1:]
            b = [_around(fmt, rng, T)] + z[1:]
            a, b = _sorted2(a, b)
            j = rng.below(3)
            if j == 1:
                a = _signed(_number(fmt, rng, k, ("uniform", "underflow")[rng.below(2)]), True)
            elif j == 2:
                b = _inf(k, 1)
            return [_sorted2(a, b) if type(a[0]) is int and type(b[0]) is int else (a, b)]
        # exactq: bounds that are squares of numbers of the format (exact roots), large and small.
        out = []
        for _ in range(2):
            v = None
            for _ in range(8):
                r = _short(fmt, rng, (fmt.qmin + fmt.p) // 2, fmt.emax // 2)
                sq = r * r
                if fmt.qmin <= 0 and sq % (1 << -fmt.qmin) == 0:
                    sq >>= -fmt.qmin
                    if F.is_member(fmt, sq) and sq <= fmt.omega:
                        v = sq
                        break
            out.append([v] + z[1:] if v else _number(fmt, rng, k, "uniform"))
        a, b = out
        a = a if rng.chance(3, 4) else list(z)
        a, b = [abs(a[0])] + a[1:], [abs(b[0])] + b[1:]
        return [_sorted2(a, b)]
    if stratum == "divzero":
        # A divisor that touches or contains 0 (or is [0, 0]); a dividend of every kind.
        j = rng.below(6)
        d = _number(fmt, rng, k, ("uniform", "underflow", "extreme")[rng.below(3)])
        d = [abs(d[0])] + d[1:]
        if j == 0:
            y = (list(z), list(z))
        elif j == 1:
            y = (list(z), d)
        elif j == 2:
            y = (_signed(d, True), list(z))
        elif j == 3:
            y = (_signed(_number(fmt, rng, k, "uniform"), True), d)
            y = (y[0] if y[0][0] < 0 else _signed(y[0], True), y[1])
        elif j == 4:
            y = (list(z), _inf(k, 1))
        else:
            y = (_inf(k, -1), list(z))
        x = (_special(fmt, rng, k) if rng.bits(1) else
             _straddle(fmt, rng, k) if rng.bits(1) else _interval(fmt, rng, k, "uniform"))
        return [x, y]
    if stratum == "threshold":
        # A quotient of bounds about the limit of bounded_when (Omega): a divisor below 1 and a
        # dividend about the limit times it, or the other way round.
        kind, e = sh.bw[rng.below(len(sh.bw))] if sh.bw else ("omega", None)
        lim = min(_limit_fixed(fmt, kind, e), fmt.omega)
        y = _short(fmt, rng, fmt.qmin + fmt.p, -1) if rng.bits(1) else \
            G.in_binade(fmt, rng, rng.between(max(fmt.qmin + fmt.p, -fmt.p), -1))
        # x = lim * y (y in units of eta: lim * (y eta)), about it.
        t = (lim * y) >> -fmt.qmin if fmt.qmin < 0 else (lim * y) << fmt.qmin
        x = _around(fmt, rng, max(t, 1))
        neg = rng.bits(1)
        xs = _sorted2(_signed([x] + z[1:], neg), _signed(_number(fmt, rng, k, "underflow"), neg)
                      if rng.bits(1) else list(z))
        yl = [y] + z[1:]
        ys = _sorted2(yl, [F.succ(fmt, y)] + z[1:] if rng.bits(1) and type(F.succ(fmt, y)) is int
                      else list(yl))
        if rng.bits(1):
            ys = _sorted2(_signed(ys[0], True), _signed(ys[1], True))
        return [xs, ys]
    if stratum == "aroundt":
        # Dividend bounds about T, where dividend_large changes; a divisor of either sign.
        a = _signed([_around(fmt, rng, T)] + z[1:], rng.bits(1))
        b = _signed([_around(fmt, rng, T)] + z[1:], rng.bits(1)) if rng.bits(1) else list(z)
        x = _sorted2(a, b)
        y = _interval(fmt, rng, k, "uniform") if rng.bits(1) else _point(fmt, rng, k)
        if y[0][0] == 0 and y[1][0] == 0:
            y = (list(z), [1] + z[1:])
        return [x, y]
    # exactq: quotients of bounds that are numbers of the format (r = 0), the dividend large or
    # small: xl / yu and xu / yl for a positive divisor and dividend.
    y1 = _short(fmt, rng, fmt.qmin, fmt.emax)
    y2 = _short(fmt, rng, fmt.qmin, fmt.emax) if rng.bits(1) else y1
    y1, y2 = min(y1, y2), max(y1, y2)
    x1 = _exact_multiple(fmt, rng, y2)
    x2 = _exact_multiple(fmt, rng, y1)
    if x1 is None or x2 is None:
        return [_interval(fmt, rng, k, "uniform"), _interval(fmt, rng, k, "uniform")]
    x = _sorted2([x1] + z[1:], [x2] + z[1:])
    y = ([y1] + z[1:], [y2] + z[1:])
    if rng.bits(1):
        x = (_signed(x[1], True), _signed(x[0], True))
    if rng.bits(1):
        y = (_signed(y[1], True), _signed(y[0], True))
    return [x, y]


# Stage S1: the strata of the functions of a set, of interval_number and of interval_cancel.

def _straddle(fmt, rng, k):
    """An interval about 0 (a negative and a positive bound), or with a bound 0, or one of a sign."""
    a = _number(fmt, rng, k, ("uniform", "underflow", "extreme")[rng.below(3)])
    b = _number(fmt, rng, k, ("uniform", "underflow", "extreme")[rng.below(3)])
    a = a if a[0] <= 0 else [-t for t in a]
    b = b if b[0] >= 0 else [-t for t in b]
    j = rng.below(5)
    if j == 0:
        a = [0] * k
    elif j == 1:
        b = [0] * k
    elif j == 2:
        a = [-t for t in b] if rng.bits(1) else a
    return _sorted2(a, b)


def _integer_near(fmt, rng, k):
    """A bound at an integer, halfway between two, or a step from one (a tail for two limbs), or a
    number beyond 2^p, where every number is an integer."""
    if rng.chance(1, 6):
        return _number(fmt, rng, k, ("overflow", "extreme")[rng.below(2)])
    e = rng.between(0, fmt.p + 1)
    m = rng.between(0, 1 << e)
    half = rng.bits(1)
    # (2m + half) / 2 at the scale of fixed values (2^qmin).
    v = ((2 * m + half) << (-fmt.qmin - 1)) if fmt.qmin < 0 else (2 * m + half) >> (fmt.qmin + 1)
    v = rng.sign() * v
    r = _from_value(fmt, k, v)
    if r is None:
        return _number(fmt, rng, k, "uniform")
    if rng.chance(1, 3):
        st = _step(fmt, k, r, rng.bits(1))
        r = st or r
    if k == 2 and r[1] == 0 and rng.bits(1) and r[0]:
        t = G.tail_for(fmt, rng, r[0], ("near", "eta")[rng.below(2)])
        cand = [r[0], t if rng.bits(1) else -t]
        r = cand if F.normalized_limbs(fmt, cand) else r
    return r


def _isqrt_fixed(fmt, v):
    """The fixed value nearest the square root of the fixed value v > 0 (sqrt(v 2^qmin) / 2^qmin)."""
    import math
    q = fmt.qmin
    return max(math.isqrt(v << -q) if q <= 0 else math.isqrt(v >> q), 1)


def _sqrt_interval(fmt, rng, sh, stratum):
    """An interval whose bound of largest magnitude b has b^2 about the limit of bounded_when
    (threshold) or about P = 2^(2p-1) eta, where product_large changes (aroundp): b one to three
    steps away, of either sign, the other bound any number of smaller magnitude."""
    k = sh.k
    if stratum == "threshold":
        kind, e = sh.bw[rng.below(len(sh.bw))] if sh.bw else ("omega", None)
        T = _limit_fixed(fmt, kind, e)
    else:
        T = 1 << (2 * fmt.p - 1)
    b = min(_near(fmt, rng, F.rn_fixed(fmt, _isqrt_fixed(fmt, T))), fmt.omega)
    bv = _from_value(fmt, k, b) or _number(fmt, rng, k, "uniform")
    if rng.bits(1):
        bv = [-t for t in bv]
    other = _number(fmt, rng, k, ("uniform", "underflow")[rng.below(2)])
    if abs(_value(other)) > abs(_value(bv)):
        other = [0] * k
    if rng.bits(1):
        other = [-t for t in other]
    return _sorted2(bv, other)


def _ivnum(fmt, sh, rng, stratum):
    k = sh.k
    if stratum == "straddle":
        return [_straddle(fmt, rng, k)]
    return _ivmid(fmt, sh, rng, stratum)


def _ivcancel(fmt, sh, rng, stratum):
    k = sh.k
    if stratum in COMMON:
        return [_interval(fmt, rng, k, stratum) for _ in range(2)]
    if stratum == "special":
        ivs = [_special(fmt, rng, k) if rng.bits(1) else _interval(fmt, rng, k, "uniform")
               for _ in range(2)]
        ivs[rng.below(2)] = _special(fmt, rng, k, SPECIALS[rng.below(4)])
        return ivs
    if stratum == "point":
        x = _point(fmt, rng, k)
        y = _point(fmt, rng, k) if rng.bits(1) else _interval(fmt, rng, k, "uniform")
        return [x, y] if rng.bits(1) else [y, x]
    if stratum == "nested":
        a, b, c, d = sorted((_number(fmt, rng, k, "uniform") for _ in range(4)), key=_key)
        return [(a, d), (b, c)] if rng.chance(2, 3) else [(b, c), (a, d)]
    if stratum == "band":
        return _band(fmt, rng)
    if stratum == "top":
        om = fmt.omega
        if fmt.qmax > fmt.qmin and rng.bits(1):
            # Widths near Omega whose roundings have the same leading number: X = [-(Omega - i u),
            # -m u/2] and Y = [-(Omega - j u), -n u/2], u the unit in the last place of Omega's
            # binade, so that the error of a width is reached through an intermediate sum at or
            # beyond Omega + u/2 (TwoSum's s - a); mirrored half of the time. Every n has at most
            # two significant bits, a number of every format of two bits or more.
            h = 1 << (fmt.qmax - fmt.qmin - 1)
            x = ([-(om - 2 * h * rng.below(3))], [-h * rng.below(4)])
            y = ([-(om - 2 * h * rng.below(3))], [-h * (1, 2, 3, 4, 6)[rng.below(5)]])
            if rng.bits(1):
                x, y = ([-x[1][0]], [-x[0][0]]), ([-y[1][0]], [-y[0][0]])
            return [x, y]
        cands = [om, F.pred(fmt, om), abs(G2._top(fmt, rng))]
        x = ([-cands[rng.below(3)]], [cands[rng.below(3)]])
        y = _interval(fmt, rng, k, ("uniform", "overflow", "extreme")[rng.below(3)])
        return [x, y]
    raise G.GenError("unknown stratum %r" % stratum)


def _band(fmt, rng):
    """One-limb operands with yl = xl - s and yu = xu - s + j U: every number a multiple of a unit
    U below 2^p U, s in the top binade of those multiples, so that xl - yl = s and xu - yu = s - jU
    exactly, j from -3 to 3: the inner difference empty (j > 0) or not, within a few ulps."""
    P = 1 << fmt.p
    U = 1 << rng.between(0, max(fmt.qmax - fmt.qmin, 0))
    ms = rng.between(P // 2, P - 1) * rng.sign()
    lo_m, hi_m = -P + 1 - min(ms, 0), P - 1 - max(ms, 0)
    yl = rng.between(lo_m, hi_m)
    yu = rng.between(yl, hi_m)
    j = rng.between(-3, 3)
    yu2 = min(max(yu + j, yl), hi_m)
    x = ([(yl + ms) * U], [(yu + ms) * U])
    y = ([yl * U], [yu2 * U])
    return [x, y]


# ---------------------------------------------------------------------------
# ivset

def _ivset(fmt, sh, rng, stratum):
    k = sh.k
    if stratum in COMMON:
        return [_interval(fmt, rng, k, stratum) for _ in range(2)]
    if stratum == "special":
        if rng.chance(1, 8):
            # Both empty: the union of two empty sets.
            return [_special(fmt, rng, k, "empty"), _special(fmt, rng, k, "empty")]
        return [_special(fmt, rng, k) for _ in range(2)]
    if stratum == "point":
        x = _point(fmt, rng, k) if rng.bits(1) else _interval(fmt, rng, k, "uniform")
        return [x, (list(x[0]), list(x[1]))] if rng.bits(1) else [x, _point(fmt, rng, k)]
    a, b, c, d = sorted((_number(fmt, rng, k, "uniform") for _ in range(4)), key=_key)
    if stratum == "disjoint":
        ivs = [(a, b), (c, d)] if _key(b) < _key(c) else [(a, a), (d, d)]
    elif stratum == "touch":
        ivs = [(a, b), (list(b), d)]
    else:
        ivs = [(a, d), (b, c)]
    if rng.bits(1):
        ivs.reverse()
    return ivs


# ---------------------------------------------------------------------------
# ivmake

def _any_bound(fmt, rng, k, finite_stratum="uniform"):
    j = rng.below(6)
    if j == 0:
        return _nan(k)
    if j == 1:
        return _inf(k, 1)
    if j == 2:
        return _inf(k, -1)
    return _number(fmt, rng, k, finite_stratum)


def _odd_low(fmt, rng, k):
    """A number that is an odd multiple of eta below 2N (its half is not a number), or one that
    is not."""
    v = 2 * rng.below(fmt.lam) + 1
    v = rng.sign() * min(v, 2 * fmt.lam - 1)
    return [v] + [0] * (k - 1)


def _ivmake(fmt, sh, rng, stratum):
    k = sh.k
    if stratum in COMMON:
        a, b = _number(fmt, rng, k, stratum), _number(fmt, rng, k, stratum)
        return [a, b]
    if stratum == "nanbound":
        a = _nan(k)
        b = _any_bound(fmt, rng, k)
        return [a, b] if rng.bits(1) else [b, a]
    if stratum == "reversed":
        j = rng.below(3)
        if j == 0:
            a, b = _sorted2(_number(fmt, rng, k, "uniform"), _number(fmt, rng, k, "uniform"))
            if a == b:
                b = _step(fmt, k, a, True) or b
            return [b, a]
        if j == 1:
            return [_inf(k, 1), _number(fmt, rng, k, "uniform")]
        return [_number(fmt, rng, k, "uniform"), _inf(k, -1)]
    if stratum == "infinities":
        a = _inf(k, rng.sign()) if rng.chance(2, 3) else _number(fmt, rng, k, "uniform")
        b = _inf(k, rng.sign()) if rng.chance(2, 3) else _number(fmt, rng, k, "uniform")
        return [a, b]
    if stratum == "point":
        a = _number(fmt, rng, k, ("uniform", "zero", "extreme", "underflow")[rng.below(4)])
        return [a, list(a)]
    if stratum == "oddeta":
        a = _odd_low(fmt, rng, k) if rng.chance(3, 4) else _number(fmt, rng, k, "underflow")
        b = _odd_low(fmt, rng, k) if rng.chance(3, 4) else _number(fmt, rng, k, "uniform")
        return list(_sorted2(a, b)) if rng.chance(7, 8) else [b, a]
    if stratum == "top":
        om = fmt.omega
        cands = [om, F.pred(fmt, om), -om, -F.pred(fmt, om), abs(G2._top(fmt, rng))]
        a = [cands[rng.below(len(cands))]] + [0] * (k - 1)
        b = [cands[rng.below(len(cands))]] + [0] * (k - 1)
        return list(_sorted2(a, b)) if rng.chance(7, 8) else [b, a]
    raise G.GenError("unknown stratum %r" % stratum)


# ---------------------------------------------------------------------------
# ivmid

def _ivmid(fmt, sh, rng, stratum):
    k = sh.k
    if stratum in COMMON:
        return [_interval(fmt, rng, k, stratum)]
    if stratum == "special":
        return [_special(fmt, rng, k)]
    if stratum == "point":
        return [_point(fmt, rng, k)]
    if stratum == "step":
        a = _number(fmt, rng, k, ("uniform", "underflow", "pow2", "extreme")[rng.below(4)])
        b = _step(fmt, k, a, True)
        if b and rng.bits(1):
            b2 = _step(fmt, k, b, True)
            b = b2 or b
        return [(a, b) if b else (a, list(a))]
    if stratum == "oddeta":
        a = _odd_low(fmt, rng, k) if rng.chance(3, 4) else _number(fmt, rng, k, "underflow")
        b = _odd_low(fmt, rng, k) if rng.chance(3, 4) else _number(fmt, rng, k, "uniform")
        return [_sorted2(a, b)]
    if stratum == "top":
        om = fmt.omega
        pom = F.pred(fmt, om)
        c = [(-om, om), (om, om), (-om, -om), (pom, om), (-om, pom), (-om, -pom),
             (abs(G2._top(fmt, rng)), om), (-om, G2.limb(fmt, rng, "uniform"))]
        lo, hi = c[rng.below(len(c))]
        return [_sorted2([lo] + [0] * (k - 1), [hi] + [0] * (k - 1))]
    if stratum == "beyond":
        return [_beyond_interval(fmt, rng, k)]
    if stratum == "threshold":
        return [_threshold_interval(fmt, rng, k)]
    raise G.GenError("unknown stratum %r" % stratum)


# The conversions of two limbs: bounds beyond Omega, and at the limit 2^(qmax+p-2) of finite_when
# and bounded_when.

def _omega_tail(fmt, rng, sign):
    """(+-Omega, +-t): a pair beyond Omega (t of the sign of Omega), or (+-Omega, -+t) below it."""
    om = fmt.omega
    t = abs(G.tail_for(fmt, rng, om, ("near", "any", "max", "eta")[rng.below(4)])) or 1
    while t > 1 and not F.normalized_limbs(fmt, [om, t]):
        t >>= 1
    if rng.chance(1, 4):
        t = -t
    pair = [om, t]
    if not F.normalized_limbs(fmt, pair):
        pair = [om, 0]
    return [sign * v for v in pair]


def _beyond_interval(fmt, rng, k):
    """An interval of two limbs with a bound (+-Omega, +-t): a half-line, a point, or bounded."""
    if k == 1:
        return _special(fmt, rng, k, ("above", "below")[rng.below(2)])
    up, dn = _omega_tail(fmt, rng, 1), _omega_tail(fmt, rng, -1)
    j = rng.below(6)
    if j == 0:
        return up, _inf(k, 1)
    if j == 1:
        return _inf(k, -1), dn
    if j == 2:
        return dn, up
    if j == 3:
        return _sorted2(_number(fmt, rng, k, "uniform"), up)
    if j == 4:
        return _sorted2(dn, _number(fmt, rng, k, "uniform"))
    return up, list(up)


def _at_threshold(fmt, rng, k, sign):
    """A bound of magnitude about 2^(qmax+p-2): the power of two itself, a neighbour, or (for two
    limbs) the power of two with a small tail of either sign."""
    T = 1 << (fmt.qmax + fmt.p - 2 - fmt.qmin)
    j = rng.below(4)
    if j == 0:
        v = [T] + [0] * (k - 1)
    elif j == 1:
        v = [F.pred(fmt, T)] + [0] * (k - 1)
    elif j == 2:
        n = F.succ(fmt, T)
        v = [n if type(n) is int else T] + [0] * (k - 1)
    else:
        v = [T] + [0] * (k - 1)
        if k == 2:
            t = G.tail_for(fmt, rng, T, ("near", "eta", "max")[rng.below(3)]) or 1
            t = t if rng.bits(1) else -t
            if F.normalized_limbs(fmt, [T, t]):
                v = [T, t]
    return [sign * x for x in v]


def _threshold_interval(fmt, rng, k):
    """A bounded interval with a bound at the limit of finite_when, inside or just outside."""
    a = _at_threshold(fmt, rng, k, 1 if rng.bits(1) else -1)
    j = rng.below(3)
    b = _number(fmt, rng, k, "uniform") if j == 0 else \
        _at_threshold(fmt, rng, k, -1 if a[0] > 0 else 1) if j == 1 else list(a)
    return _sorted2(a, b)


def _ballbound_two(fmt, rng, sh, stratum):
    """ball_to_interval_2: a ball at the limit of bounded_when (|c| + r about 2^(qmax+p-2)), or
    with an end exactly zero (c = +-r)."""
    k = sh.k
    cn, rn = sh.center, sh.radius
    if stratum == "threshold":
        T = 1 << (fmt.qmax + fmt.p - 2 - fmt.qmin)
        h = T >> 1
        j = rng.below(4)
        s = 1 if rng.bits(1) else -1
        if j == 0:
            c, r = [s * h], h
        elif j == 1:
            c, r = [s * h], _near(fmt, rng, h)
        elif j == 2:
            c, r = _at_threshold(fmt, rng, k, s), rng.below(3)
        else:
            c, r = [0], _near(fmt, rng, T)
        c = (c + [0] * k)[:k]
        return {cn: c, rn: [min(r, fmt.omega)]}
    # zeroend: c - r = 0 or c + r = 0 exactly.
    a = abs(_number(fmt, rng, 1, ("uniform", "underflow", "extreme")[rng.below(3)])[0]) or 1
    s = 1 if rng.bits(1) else -1
    c = [s * a] + [0] * (k - 1)
    return {cn: c, rn: [a]}


# ---------------------------------------------------------------------------
# ballbound

def _ball_center(fmt, rng, k, stratum):
    return _number(fmt, rng, k, stratum)


def _ballbound(fmt, sh, rng, stratum):
    k = sh.k
    cn, rn = sh.center, sh.radius
    if stratum in ("threshold", "zeroend"):
        return _ballbound_two(fmt, rng, sh, stratum)
    if stratum in COMMON:
        c = _ball_center(fmt, rng, k, stratum)
        mode = {"underflow": ("zero", "eta", "subnormal", "tiny", "ulp"),
                "overflow": ("huge", "comparable", "wide", "zero"),
                "zero": ("zero", "eta", "uniform")}.get(stratum, G2.RADIUS_MODES)
        r = G2.radius(fmt, rng, c[0], mode[rng.below(len(mode))])
        return {cn: c, rn: [r]}
    if stratum == "ballstates":
        if rng.bits(1):
            return {cn: [0] * k, rn: [INF]}
        return {cn: _nan(k), rn: [NAN]}
    if stratum == "radii":
        c = _ball_center(fmt, rng, k, "uniform" if rng.bits(1) else "extreme")
        r = G2.radius(fmt, rng, c[0], G2.RADIUS_MODES[rng.below(len(G2.RADIUS_MODES))])
        return {cn: c, rn: [r]}
    if stratum in ("cross", "exactend"):
        c = _ball_center(fmt, rng, k, "uniform")
        a = abs(c[0]) or 1
        if stratum == "cross":
            # r about |c|: c - r (or c + r) small, zero or of the other sign.
            r = _near(fmt, rng, a)
        else:
            # A radius with few bits at the exponent of c, so that c +- r is exact, or one with a
            # bit below the last place of c.
            e = fmt.binade(a) - rng.between(0, fmt.p)
            r = G.in_binade(fmt, rng, max(fmt.qmin, e), "short" if rng.bits(1) else "uniform")
        return {cn: c, rn: [min(r, fmt.omega)]}
    if stratum == "beyond":
        s = rng.sign()
        c0 = s * abs(G2._top(fmt, rng)) if rng.chance(3, 4) else G2.limb(fmt, rng, "uniform")
        c = [c0] if k == 1 else G2._x2_even(fmt, rng, c0, ("near", "zero", "max")[rng.below(3)])
        r = abs(G2._top(fmt, rng)) >> rng.below(2)
        return {cn: c, rn: [r]}
    raise G.GenError("unknown stratum %r" % stratum)


# ---------------------------------------------------------------------------
# outward

def _outward(fmt, sh, rng, stratum):
    k = sh.k
    a, b = sh.pair
    op = sh.op
    if stratum in COMMON:
        x, y = G2.expansion(fmt, rng, stratum), G2.expansion(fmt, rng, stratum)
        if stratum == "overflow" and op == "*" and rng.bits(1):
            e = fmt.emax - fmt.binade(x[0] or 1) + rng.between(-1, 0)
            y0 = rng.sign() * G.in_binade(fmt, rng, max(fmt.qmin, min(fmt.emax, e)), "high")
            y = G2._x2(fmt, rng, y0, "near")
        return {a: x, b: y}
    if stratum in ("cancel", "zerosum"):
        x = G2.expansion(fmt, rng, "uniform" if rng.bits(1) else "extreme")
        s = -1 if op == "+" else 1
        y = [s * t for t in x]
        if stratum == "cancel":
            j = rng.below(3)
            if j == 0:
                y = [y[0], G.tail_for(fmt, rng, y[0], "near")]
            elif j == 1:
                st = _step(fmt, 2, y, rng.bits(1))
                y = st or y
            else:
                n = F.succ(fmt, y[0]) if rng.bits(1) else F.pred(fmt, y[0])
                y = [n, G.tail_for(fmt, rng, n, "near")] if type(n) is int else y
            if not F.normalized_limbs(fmt, y):
                y = [y[0], 0]
        return {a: x, b: y}
    if stratum in ("close", "apart"):
        lo, hi = G._mid(fmt, 2 * fmt.p + 2, 2)
        e = rng.between(lo, hi)
        d = rng.between(0, fmt.p + 2) if stratum == "close" else rng.between(fmt.p + 1, 3 * fmt.p)
        e2 = max(fmt.qmin, min(fmt.emax, e - d if rng.bits(1) else e + d))
        if op == "*":
            e2 = max(fmt.qmin, min(fmt.emax, rng.between(-fmt.p, fmt.p)))
        x = G2._x2(fmt, rng, G2._limb(fmt, rng, e), "near")
        y = G2._x2(fmt, rng, G2._limb(fmt, rng, e2), "near")
        return {a: x, b: y}
    if stratum == "tiny":
        # Values near and below the smallest normal number, where the absolute term is most of
        # the bound.
        if op == "*":
            A, B = G4._prod_operands(fmt, rng, "underflow")
            x = G2._x2(fmt, rng, A, "near") if A else [0, 0]
            y = G2._x2(fmt, rng, B, "near") if B else [0, 0]
        else:
            x = G2.expansion(fmt, rng, "underflow")
            y = G2.expansion(fmt, rng, "underflow")
        return {a: x, b: y}
    if stratum in ("aroundp", "exactprod"):
        A, B = G4._prod_operands(fmt, rng, stratum)
        x = G2._x2(fmt, rng, A, ("near", "zero", "tiny")[rng.below(3)]) if A else [0, 0]
        y = G2._x2(fmt, rng, B, ("near", "zero", "tiny")[rng.below(3)]) if B else [0, 0]
        return {a: x, b: y}
    if stratum == "nonfinite":
        x = G2.expansion(fmt, rng, "uniform")
        y = _inf(k, rng.sign())
        if rng.chance(1, 3):
            x = _inf(k, rng.sign())
        return {a: x, b: y} if rng.bits(1) else {a: y, b: x}
    if stratum == "zeroinf":
        return {a: [0] * k, b: _inf(k, rng.sign())} if rng.bits(1) else \
            {a: _inf(k, rng.sign()), b: [0] * k}
    if stratum == "edge":
        A, B = G4._prod_operands(fmt, rng, "beyond" if rng.bits(1) else "overflow")
        return {a: G2._x2(fmt, rng, A, "near") if A else [0, 0],
                b: G2._x2(fmt, rng, B, "near") if B else [0, 0]}
    raise G.GenError("unknown stratum %r" % stratum)


# ---------------------------------------------------------------------------
# dirmul

def _dirmul(fmt, sh, rng, stratum):
    a, b = sh.pair
    if stratum in sh.dirprod.strata:
        vals, _ = G2.make_case(fmt, sh.dirprod, rng, stratum)
        return {a: vals[a], b: vals[b]}
    if stratum == "nonfinite":
        x = [INF if rng.bits(1) else NINF]
        j = rng.below(3)
        y = [G2.limb(fmt, rng, "uniform")] if j == 0 else [0] if j == 1 else \
            [INF if rng.bits(1) else NINF]
        return {a: x, b: y} if rng.bits(1) else {a: y, b: x}
    if stratum == "zeroinf":
        x = [INF if rng.bits(1) else NINF]
        return {a: x, b: [0]} if rng.bits(1) else {a: [0], b: x}
    if stratum == "zerofactor":
        y = [G2.limb(fmt, rng, ("uniform", "overflow", "underflow", "extreme")[rng.below(4)])]
        return {a: [0], b: y} if rng.bits(1) else {a: y, b: [0]}
    raise G.GenError("unknown stratum %r" % stratum)


# ---------------------------------------------------------------------------

def make_case(fmt, sh, rng, stratum):
    """Operand limbs {name: [fixed or non-finite, ...]} and the set of (name, limb) that are -0."""
    fam = sh.family
    vals = {}
    if fam in ("ivop", "ivset", "ivmid", "ivnum", "ivcancel"):
        maker = {"ivop": _ivop, "ivset": _ivset, "ivmid": _ivmid, "ivnum": _ivnum,
                 "ivcancel": _ivcancel}[fam]
        ivs = maker(fmt, sh, rng, stratum)
        for (lo, hi), (L, U) in zip(sh.pairs, ivs):
            vals[lo], vals[hi] = list(L), list(U)
    elif fam == "ivmake":
        L, U = _ivmake(fmt, sh, rng, stratum)
        vals[sh.given[0]], vals[sh.given[1]] = list(L), list(U)
    elif fam == "ballbound":
        vals = _ballbound(fmt, sh, rng, stratum)
    elif fam == "outward":
        vals = _outward(fmt, sh, rng, stratum)
    else:
        vals = _dirmul(fmt, sh, rng, stratum)
    for n in sh.names:
        if n not in vals:
            vals[n] = [rng.bits(1)] if n in sh.kernel.masks else [0] * sh.limbs[n]
    negz = set()
    for n, limbs in vals.items():
        if n in sh.kernel.masks:
            continue
        for i, v in enumerate(limbs):
            if v == 0 and rng.bits(1):
                negz.add((n, i))
    return vals, negz


# ---------------------------------------------------------------------------
# Validity, written from the definitions (the checker has its own)

def _bound(fmt, v):
    """The value of a bound: fixed, an infinity, NAN, or None when not canonical."""
    if len(v) == 1:
        return v[0]
    if all(type(t) is int for t in v):
        return sum(v) if F.normalized_limbs(fmt, v) else None
    if v[0] == NAN:
        return NAN if all(t == NAN for t in v) else None
    return v[0] if v[0] in (INF, NINF) and all(t == 0 for t in v[1:]) else None


def _canonical_interval(fmt, lo, hi):
    L, U = _bound(fmt, lo), _bound(fmt, hi)
    if L is None or U is None or NAN in (L, U):
        return False
    if L == INF and U == NINF:
        return True
    if L == INF or U == NINF:
        return False
    if L == NINF or U == INF:
        return True
    return L <= U


def valid6(fmt, kernel, vals):
    for name, limbs in vals.items():
        if name in kernel.masks:
            if limbs not in ([0], [1]):
                return False
            continue
        if len(limbs) != dict(kernel.inputs)[name]:
            return False
        for v in limbs:
            if type(v) is int:
                if not F.is_member(fmt, v):
                    return False
            elif not kernel.extended or v not in (INF, NINF, NAN):
                return False
    for r in kernel.requires:
        if r[0] == "interval":
            if not _canonical_interval(fmt, vals[r[1]], vals[r[2]]):
                return False
        elif r[0] == "not_nan":
            if vals[r[1]][0] == NAN:
                return False
        elif r[0] == "normalized":
            if not F.normalized_limbs(fmt, vals[r[1]]):
                return False
        elif r[0] in ("canonical", "ball", "nonneg", "power_of_two"):
            if not G3.valid_ext(fmt, _Only(kernel, r), vals):
                return False
        else:
            return False
    return True


class _Only:
    """A kernel with one requirement, for gen3.valid_ext."""

    def __init__(self, k, r):
        self.masks = k.masks
        self.inputs = k.inputs
        self.requires = [r]


# ---------------------------------------------------------------------------
# Exhaustive enumeration of the kernels of the extended domain

def enumerates(kernel):
    """The kernels of the extended domain whose enumeration is IvExhaustiveGen's: an interval()
    or not_nan() requirement."""
    return kernel.extended and any(r[0] in ("interval", "not_nan") for r in kernel.requires)


class IvExhaustiveGen(G.ExhaustiveGen):
    """Every operand combination of an interval kernel of the extended domain.  An interval (its
    two bounds) is one operand, as a ball is (its center and radius); a restriction on its lower
    (upper) input keeps the finite lower (upper) bounds whose leading limb it keeps, and the
    infinite bounds and the empty set are always enumerated."""

    def __init__(self, kernel, fmt, restrictions=(), index_tags=True):
        self.kernel = kernel
        self.fmt = fmt
        self.restrictions = [G.Restriction(r) if isinstance(r, str) else r for r in restrictions]
        names = [n for n, _ in kernel.inputs]
        for r in self.restrictions:
            if r.name not in names:
                raise G.GenError("restriction on %r, which is not an input of %s"
                                 % (r.name, kernel.name))
        limbs = dict(kernel.inputs)
        for n, l in kernel.inputs:
            if l > 2:
                raise G.GenError("%s: exhaustive mode supports operands of at most two limbs"
                                 % kernel.name)
        req = kernel.requires
        not_nan = {r[1] for r in req if r[0] == "not_nan"}
        balls = {c: r for c, r in kernel.ball_requires}
        radii = set(balls.values())
        ivs = {lo: hi for lo, hi in kernel.interval_requires}
        uppers = set(ivs.values())

        def keep(nm):
            rs = [r for r in self.restrictions if r.name == nm]
            return lambda t: type(t[0]) is not int or all(r.keep(fmt, t[0]) for r in rs)

        self.slots = []
        for n, l in kernel.inputs:
            if n in radii or n in uppers:
                continue
            if n in kernel.masks:
                self.slots.append(((n,), [(0,), (1,)]))
                continue
            fin = G3._finite_domain(fmt, l)
            if n in ivs:
                hn = ivs[n]
                lows = [t for t in fin if keep(n)(t)]
                highs = [t for t in fin if keep(hn)(t)]
                ninf, pinf = (NINF,) + (0,) * (l - 1), (INF,) + (0,) * (l - 1)
                dom = [pinf + ninf]
                lows_v = [(t, sum(t)) for t in lows]
                highs_v = [(t, sum(t)) for t in highs]
                for lo_t, lo_v in [(ninf, None)] + lows_v:
                    for hi_t, hi_v in highs_v + [(pinf, None)]:
                        if lo_v is None or hi_v is None or lo_v <= hi_v:
                            dom.append(lo_t + hi_t)
                self.slots.append(((n, hn), dom))
                continue
            if n in balls:
                rn = balls[n]
                centers = [t for t in fin if keep(n)(t)]
                rads = [t for t in G3._finite_domain(fmt, 1) if t[0] >= 0 and keep(rn)(t)]
                dom = [c + r for c in centers for r in rads]
                dom.append((0,) * l + (INF,))
                dom.append((NAN,) * l + (NAN,))
                self.slots.append(((n, rn), dom))
                continue
            dom = [t for t in fin if keep(n)(t)]
            if l == 2:
                dom += [(INF, 0), (NINF, 0)] + ([] if n in not_nan else [(NAN, NAN)])
            else:
                dom += [(INF,), (NINF,)] + ([] if n in not_nan else [(NAN,)])
            self.slots.append(((n,), dom))
        self.doms = [d for _, d in self.slots]
        self.texts = []
        for nms, dom in self.slots:
            widths = [limbs[m] for m in nms]
            txt = []
            for t in dom:
                parts, i = [], 0
                for w in widths:
                    parts.append(t[i:i + w])
                    i += w
                txt.append([" ".join(G3._text(fmt, v) for v in p) for p in parts])
            self.texts.append(txt)
        self.total = 1
        for d in self.doms:
            self.total *= len(d)
        self.coupled = []
        self.index_tags = index_tags
        self.restrict_text = ",".join(r.spec for r in self.restrictions) or "none"

    case = G3.ExtExhaustiveGen.case
