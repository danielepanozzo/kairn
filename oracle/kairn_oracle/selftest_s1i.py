"""The oracle's own tests for the claims of stage S1 (architecture.md, "Claims of the interval
kernels of stage S1"): a function of a set in encloses_interval (abs, the roundings to an integer,
min and max of two names, the square of a name), the relations singleton, common, less,
strict_less, precedes and strict_precedes of certain, and the kinds interval_number and
interval_cancel (intervals.py, enclosure.py).

As for the earlier waves, each test compares the oracle with something it does not share code
with: the relations against a brute-force reading of their definitions on sets of rationals; the
images of the functions against the images of sample points; and hand-written lines whose verdicts
are worked out by hand, a right output passing and a wrong one failing in its statement. The claims
are written here, in the shape of gen/claims.json, for toy kernels named s1_*: the oracle reads
them as it reads any kernel.
"""

import copy
import math
from fractions import Fraction as Q

from . import enclosure as EN
from . import expr as X
from . import fmt as F
from . import gen as G
from . import gen6 as G6
from . import intervals as IV
from .claims import Claims
from .selftest import test, expect, judge, totals

X1 = {"x": {"lower": "xl", "upper": "xu"}}
XY1 = dict(X1, y={"lower": "yl", "upper": "yu"})
IN1 = [{"name": "xl", "limbs": 1}, {"name": "xu", "limbs": 1}]
IN2 = [{"name": "xl", "limbs": 2}, {"name": "xu", "limbs": 2}]
INY1 = IN1 + [{"name": "yl", "limbs": 1}, {"name": "yu", "limbs": 1}]
OUTZ1 = [{"name": "zl", "limbs": 1}, {"name": "zu", "limbs": 1}]
OUTZ2 = [{"name": "zl", "limbs": 2}, {"name": "zu", "limbs": 2}]
REQ_X = ["interval(xl, xu)"]
REQ_XY = REQ_X + ["interval(yl, yu)"]
MASK = [{"name": "m", "limbs": 1, "type": "mask"}]


def _kernel(name, inputs, outputs, requires, ensures, min_precision=2):
    return {"name": name, "domain": "extended", "inputs": inputs, "outputs": outputs, "requires": requires,
            "ensures": ensures, "min_precision": min_precision}


def _enc(name, text, intervals, inputs=IN1, outputs=OUTZ1, tight=None, requires=REQ_X, bounded=None):
    e = {"kind": "encloses_interval", "lower": "zl", "upper": "zu", "set": text, "intervals": intervals,
         "tight": tight or {"kind": "exact"},
         "bounded_when": [bounded or {"abs_le": text, "omega": True}], "bounded_exactly": True}
    return _kernel(name, inputs, outputs, requires, [e])


def _rel(name, rel, args):
    two = len(args) == 2
    return _kernel(name, INY1 if two else IN1, MASK, REQ_XY if two else REQ_X,
                   [{"kind": "certain", "of": "m", "rel": rel, "args": args, "intervals": XY1 if two else X1,
                     "exact": True}], 1)


def _num(name, function, tight, inputs=IN1, limbs=1):
    return _kernel(name, inputs, [{"name": "w", "limbs": limbs}], REQ_X,
                   [{"kind": "interval_number", "of": "w", "function": function, "intervals": X1, "tight": tight}])


OUTWARD = {"kind": "outward", "rel": "4*u", "abs": "eta", "finite": -2}
KERNELS = [
    _enc("s1_floor_1", "floor(x)", X1),
    _enc("s1_ceil_1", "ceil(x)", X1),
    _enc("s1_trunc_1", "trunc(x)", X1),
    _enc("s1_round_even_1", "round_even(x)", X1),
    _enc("s1_round_away_1", "round_away(x)", X1),
    _enc("s1_abs_1", "abs(x)", X1),
    _enc("s1_abs_2", "abs(x)", X1, IN2, OUTZ2, bounded={"abs_le": "abs(x)", "exp": 0}),
    _enc("s1_min_1", "min(x,y)", XY1, INY1, requires=REQ_XY),
    _enc("s1_max_1", "max(x,y)", XY1, INY1, requires=REQ_XY),
    _enc("s1_sqr_1", "x*x", X1, tight={"kind": "rounded", "steps": 1, "when": "product_large"}),
    _rel("s1_singleton_1", "singleton", ["x"]),
    _rel("s1_common_1", "common", ["x"]),
    _rel("s1_less_1", "less", ["x", "y"]),
    _rel("s1_strict_less_1", "strict_less", ["x", "y"]),
    _rel("s1_precedes_1", "precedes", ["x", "y"]),
    _rel("s1_strict_precedes_1", "strict_precedes", ["x", "y"]),
    _num("s1_width_1", "width", {"kind": "rounded"}),
    _num("s1_magnitude_1", "magnitude", {"kind": "exact"}),
    _num("s1_mignitude_1", "mignitude", {"kind": "rounded"}),
    _num("s1_mignitude_2", "mignitude", {"kind": "exact"}, IN2, 2),
    _num("s1_width_2", "width", OUTWARD, IN2),
    _kernel("s1_cancel_1", INY1, OUTZ1, REQ_XY,
            [{"kind": "interval_cancel", "lower": "zl", "upper": "zu", "intervals": XY1,
              "tight": {"kind": "rounded"}}]),
]


def claims_s1(ctx):
    if not hasattr(ctx, "claims_s1"):
        ctx.claims_s1 = Claims({"schema": 1, "kernels": copy.deepcopy(KERNELS)}, "<stage S1>")
    return ctx.claims_s1


# ---------------------------------------------------------------------------
# Reading

def _changed(name, f):
    k = copy.deepcopy(next(x for x in KERNELS if x["name"] == name))
    f(k)
    return k


def _ens(field, value):
    def g(k):
        k["ensures"][0][field] = value
    return g


# (a change of a kernel's claims, what the reason must name)
MALFORMED = [
    (_changed("s1_min_1", _ens("set", "abs(x)+y")), "applies to names and is the whole set"),
    (_changed("s1_floor_1", _ens("set", "floor(floor(x))")), "applies to names and is the whole set"),
    (_changed("s1_floor_1", _ens("set", "floor(-x)")), "applies to names and is the whole set"),
    (_changed("s1_min_1", _ens("set", "min(x,x)")), "exactly once"),
    (_changed("s1_min_1", _ens("set", "min(x)")), "min"),
    (_changed("s1_singleton_1", _ens("args", ["x", "x"])), "argument"),
    (_changed("s1_less_1", _ens("args", ["x"])), "argument"),
    (_changed("s1_width_1", _ens("function", "radius")), "function must be one of"),
    (_changed("s1_width_1", _ens("tight", {"kind": "rounded", "steps": 1})), "no other field"),
    (_changed("s1_mignitude_2", _ens("tight", {"kind": "rounded"})), "an output of one limb"),
    (_changed("s1_width_2", _ens("tight", {"kind": "outward", "rel": "u", "abs": "eta"})), "finite"),
    (_changed("s1_width_2", _ens("tight", dict(OUTWARD, finite=1))), "at most 0"),
    (_changed("s1_width_2", _ens("function", "mignitude")), "a bound above"),
    (_changed("s1_width_1", _ens("tight", OUTWARD)), "bounds of two"),
    (_changed("s1_cancel_1", _ens("tight", {"kind": "exact"})), "rounded"),
    (_changed("s1_cancel_1", lambda k: k["ensures"][0]["intervals"].pop("y")), "interval"),
    (_changed("s1_cancel_1", lambda k: k.update(outputs=[{"name": "zl", "limbs": 2}, {"name": "zu", "limbs": 1}])),
     "one limb each"),
]


# A kernel of the round-up interval (gen/claims.json, upward_rel_disjoint_1): its sets are stored
# pairs, and the relations of stage S1 are not among its relations.
UPWARD = {"name": "upward_rel_disjoint_1", "domain": "extended", "rounding": "upward",
          "inputs": [{"name": "xu", "limbs": 1}, {"name": "xn", "limbs": 1}, {"name": "yu", "limbs": 1},
                     {"name": "yn", "limbs": 1}],
          "outputs": [{"name": "m", "limbs": 1, "type": "mask"}],
          "requires": ["upward(xu, xn)", "upward(yu, yn)"],
          "ensures": [{"kind": "certain", "of": "m", "rel": "disjoint", "args": ["x", "y"],
                       "intervals": {"x": {"upper": "xu", "nlower": "xn"}, "y": {"upper": "yu", "nlower": "yn"}},
                       "exact": True}], "min_precision": 1}


@test
def s1i_read(ctx):
    """The claims of stage S1 are read, every toy kernel; each malformed one is set aside with a
    reason that names what is wrong, and the others are still read."""
    cl = claims_s1(ctx)
    expect(not cl.broken, "toy kernels of stage S1 set aside: %s" % cl.broken)
    expect(len(cl.kernels) == len(KERNELS), "%d kernels read, not %d" % (len(cl.kernels), len(KERNELS)))
    n = 0
    for k, words in MALFORMED:
        good = copy.deepcopy([x for x in KERNELS if x["name"] != k["name"]])
        c = Claims({"schema": 1, "kernels": good + [k]}, "<malformed>")
        reason = c.broken.get(k["name"], "")
        expect(k["name"] in c.broken and words in reason,
               "%s %s: set aside? %r (wanted %r)" % (k["name"], k["ensures"][0], reason, words))
        expect(len(c.kernels) == len(KERNELS) - 1, "%s: the others not all read" % k["name"])
        n += 1
    # The round-up interval of one limb takes the relations of stage S1 too, over its stored pairs.
    c = Claims({"schema": 1, "kernels": [copy.deepcopy(UPWARD)]}, "<upward>")
    expect(not c.broken, "upward_rel_disjoint_1 set aside: %s" % c.broken)
    for rel, args in (("less", ["x", "y"]), ("strict_precedes", ["x", "y"]), ("singleton", ["x"]),
                      ("common", ["y"])):
        k = copy.deepcopy(UPWARD)
        e = k["ensures"][0]
        e.update(rel=rel, args=args)
        e["intervals"] = {a: e["intervals"][a] for a in args}     # a relation of one set names that set only
        c = Claims({"schema": 1, "kernels": [k]}, "<upward>")
        expect(not c.broken, "upward %s: set aside: %r" % (rel, c.broken.get(k["name"], "")))
    return "%d kernels read, %d malformed ones set aside" % (len(cl.kernels), n)


# ---------------------------------------------------------------------------
# The relations, against their definitions on sets of rationals

def _members(s, pts):
    if s is None:
        return []
    lo, hi = s
    return [p for p in pts if (lo is None or lo <= p) and (hi is None or p <= hi)]


def _brute(rel, sets):
    """The relation from its definition, the quantifiers over the points of PTS (halves within
    [-5, 5]) for the sets and of WIT (halves within [-6, 6]) for the witnesses: the bounds are
    within [-2, 2], so a set unbounded on a side has members of PTS beyond every bound, and a
    witness of WIT beyond each of them."""
    pts = [Q(n, 2) for n in range(-10, 11)]
    wit = [Q(n, 2) for n in range(-12, 13)]
    if rel == "singleton":
        return len(_members(sets[0], wit)) == 1
    if rel == "common":
        m = _members(sets[0], wit)
        return bool(m) and all(abs(p) <= 3 for p in m)
    X, Y = sets
    if rel in ("precedes", "strict_precedes"):
        op = (lambda a, b: a <= b) if rel == "precedes" else (lambda a, b: a < b)
        return all(op(z, w) for z in _members(X, wit) for w in _members(Y, wit))
    op = (lambda a, b: a <= b) if rel == "less" else (lambda a, b: a < b)
    # less: every member of X at most some member of Y, every member of Y at least some of X.
    return (all(any(op(z, w) for w in _members(Y, wit)) for z in _members(X, pts)) and
            all(any(op(z, w) for z in _members(X, wit)) for w in _members(Y, pts)))


def _as_set(s):
    if s is None:
        return EN.EMPTY
    lo, hi = s
    return ("nonempty", F.NEG_INF if lo is None else lo, F.POS_INF if hi is None else hi)


@test
def s1i_relations(ctx):
    """enclosure.relation on the relations of stage S1 against their definitions quantified over
    the members of the sets: every pair of sets of bounds among -inf, -2..2 and +inf and the empty
    set."""
    vals = [None] + list(range(-2, 3)) + ["+"]
    sets = [None]
    for lo in vals[:-1]:
        for hi in vals[1:]:
            if lo is None or hi == "+" or lo <= hi:
                sets.append((lo, None if hi == "+" else hi))
    n = 0
    for rel in ("singleton", "common"):
        for A in sets:
            got = EN.relation(rel, [_as_set(A)])
            want = (_brute(rel, [A]), None)      # (R, N): no reading of the negation, certain only
            expect(got == want, "%s(%s): %s, by the definition %s" % (rel, A, got, want))
            n += 1
    for rel in ("less", "strict_less", "precedes", "strict_precedes"):
        for A in sets:
            for B in sets:
                got = EN.relation(rel, [_as_set(A), _as_set(B)])
                want = (_brute(rel, [A, B]), None)
                expect(got == want, "%s(%s, %s): %s, by the definition %s" % (rel, A, B, got, want))
                n += 1
    return "%d relations of %d sets" % (n, len(sets))


# ---------------------------------------------------------------------------
# The images of the functions, against sample points

def _image(kind, a, b):
    """The least and greatest of kind over the points of [a, b] (finite rationals) at steps of 1/8,
    the bounds among them."""
    pts = [a + (b - a) * Q(i, 64) for i in range(65)]
    if kind == "abs":
        ys = [abs(p) for p in pts]
    elif kind == "sqr":
        ys = [p * p for p in pts]
    else:
        f = {"floor": math.floor, "ceil": math.ceil, "trunc": math.trunc}.get(kind)
        if f is None:
            def f(v):
                r = math.floor(v + Q(1, 2))
                if v + Q(1, 2) == r:            # a tie: even, or away from zero
                    if kind == "round_even":
                        r = r if r % 2 == 0 else r - 1
                    else:
                        r = r if v > 0 else r - 1
                return r
        ys = [Q(f(p)) for p in pts]
    if kind in ("abs", "sqr") and a < 0 < b:
        ys.append(Q(0))
    return min(ys), max(ys)


@test
def s1i_range(ctx):
    """intervals.range_eval of a function of a name against the image of points of the interval
    (bounds, and 63 points between, with 0 when it is inside): abs, the five roundings to an
    integer and the square of a name on every pair of bounds among the quarters of [-7/2, 7/2]; min
    and max of two names, against their values at the bounds and the midpoints."""
    n = 0
    bounds = [Q(v, 4) for v in range(-14, 15)]
    pairs = [(a, b) for i, a in enumerate(bounds) for b in bounds[i:]]
    for kind in ("abs", "floor", "ceil", "trunc", "round_even", "round_away", "sqr"):
        text = "x*x" if kind == "sqr" else "%s(x)" % kind
        for a, b in pairs:
            got = _range_of(text, {"x": (a, b)})
            want = _image(kind, a, b)
            expect(got == want, "%s on [%s, %s]: %s, by the points %s" % (text, a, b, got, want))
            n += 1
    few = pairs[::7]
    for kind in ("min", "max"):
        f = min if kind == "min" else max
        for a, b in few:
            for c, d in few:
                got = _range_of("%s(x,y)" % kind, {"x": (a, b), "y": (c, d)})
                ys = [f(s, t) for s in (a, b, (a + b) / 2) for t in (c, d, (c + d) / 2)]
                expect(got == (min(ys), max(ys)), "%s([%s, %s], [%s, %s]): %s" % (kind, a, b, c, d, got))
                n += 1
    return "%d images" % n


def _range_of(text, env):
    """The range of the set text by intervals.range_eval, the bounds Fractions given at the scale
    2^-2 and read back as Fractions."""
    tree = X.parse(text)
    r = IV.range_eval(tree, {name: (int(a * 4), int(b * 4), -2) for name, (a, b) in env.items()})
    lo, hi, s = r
    return Q(lo) * Q(2) ** s, Q(hi) * Q(2) ** s


# ---------------------------------------------------------------------------
# Hand-written lines

def _h(v):
    """A binary64 limb written as the oracle reads it."""
    if v in ("inf", "-inf", "nan"):
        return v
    return float(Q(v)).hex()


def _l(kernel, ins, outs):
    return "%s binary64 %s -> %s" % (kernel, " ".join(_h(v) for v in ins), " ".join(
        o if o in ("0", "1") else _h(o) for o in outs))


I, NI = "inf", "-inf"
EMPTY = (I, NI)
BIG = 2.0 ** 1023
OMEGA = float.fromhex("0x1.fffffffffffffp+1023")
HAND = [
    # A function of a set, exact: floor of [-5/2, 5/2] is [-3, 2]; the other roundings.
    (_l("s1_floor_1", (-2.5, 2.5), (-3, 2)), ()),
    (_l("s1_floor_1", (-2.5, 2.5), (-2, 2)), ("I4",)),
    (_l("s1_floor_1", (-2.5, 2.5), (-3, 1)), ("I3", "I4")),
    (_l("s1_floor_1", EMPTY, EMPTY), ()),
    (_l("s1_floor_1", EMPTY, (0, 0)), ("I2",)),
    (_l("s1_floor_1", (NI, 2.5), (NI, 2)), ()),
    (_l("s1_ceil_1", (-2.5, 2.5), (-2, 3)), ()),
    (_l("s1_ceil_1", (-2.5, 2.5), (-3, 3)), ("I4",)),
    (_l("s1_trunc_1", (-2.5, 2.5), (-2, 2)), ()),
    (_l("s1_trunc_1", (-2.5, 2.5), (-3, 2)), ("I4",)),
    (_l("s1_round_even_1", (-2.5, 3.5), (-2, 4)), ()),
    (_l("s1_round_even_1", (-2.5, 3.5), (-3, 4)), ("I4",)),
    (_l("s1_round_away_1", (-2.5, 3.5), (-3, 4)), ()),
    (_l("s1_round_away_1", (-2.5, 3.5), (-2, 4)), ("I4",)),
    # abs: [mig, mag]; of two limbs, the leading limbs and their tails.
    (_l("s1_abs_1", (-3, 2), (0, 3)), ()),
    (_l("s1_abs_1", (-3, 2), (2, 3)), ("I3", "I4")),
    (_l("s1_abs_1", (-3, -2), (2, 3)), ()),
    (_l("s1_abs_1", (NI, -2), (2, I)), ()),
    (_l("s1_abs_1", (NI, -2), (2, OMEGA)), ("I3", "I4")),
    (_l("s1_abs_2", (-3, 2.0 ** -60, -2, 2.0 ** -60), (2, -2.0 ** -60, 3, -2.0 ** -60)), ()),
    (_l("s1_abs_2", (-3, 2.0 ** -60, -2, 2.0 ** -60), (2, 0, 3, 0)), ("I3", "I4")),
    # min and max of two names, of the bounds.
    (_l("s1_min_1", (-1, 2, 0, 1), (-1, 1)), ()),
    (_l("s1_min_1", (-1, 2, 0, 1), (-1, 2)), ("I4",)),
    (_l("s1_max_1", (-1, 2, 0, 1), (0, 2)), ()),
    (_l("s1_max_1", (-1, 2, 0, 1), (-1, 2)), ("I4",)),
    (_l("s1_max_1", EMPTY + (0, 1), EMPTY), ()),
    # The square of a name, rounded: [-3, 2] gives [0, 9], not the [-6, 9] of the products.
    (_l("s1_sqr_1", (-3, 2), (0, 9)), ()),
    (_l("s1_sqr_1", (-3, 2), (-6, 9)), ("I4",)),
    (_l("s1_sqr_1", (2.0 ** 600, 2.0 ** 600), (OMEGA, I)), ()),
    (_l("s1_sqr_1", (2.0 ** 600, 2.0 ** 600), (BIG, I)), ("I4",)),
    # The relations of certain (exact).
    (_l("s1_singleton_1", (2, 2), ("1",)), ()),
    (_l("s1_singleton_1", (2, 2), ("0",)), ("exact",)),
    (_l("s1_singleton_1", (2, 3), ("1",)), ("sound",)),
    (_l("s1_singleton_1", EMPTY, ("0",)), ()),
    (_l("s1_common_1", (2, 3), ("1",)), ()),
    (_l("s1_common_1", (2, I), ("1",)), ("sound",)),
    (_l("s1_common_1", EMPTY, ("0",)), ()),
    (_l("s1_less_1", (-1, 2, 0, 3), ("1",)), ()),
    (_l("s1_less_1", (-1, 3, 0, 2), ("1",)), ("sound",)),
    (_l("s1_less_1", EMPTY + EMPTY, ("1",)), ()),
    (_l("s1_less_1", EMPTY + (0, 2), ("0",)), ()),
    (_l("s1_strict_less_1", (-1, 3, -1, 4), ("0",)), ()),
    (_l("s1_strict_less_1", (NI, 2, NI, 3), ("1",)), ()),
    (_l("s1_strict_less_1", (NI, 2, NI, 3), ("0",)), ("exact",)),
    (_l("s1_precedes_1", (-1, 2, 2, 3), ("1",)), ()),
    (_l("s1_precedes_1", EMPTY + (2, 3), ("1",)), ()),
    (_l("s1_precedes_1", (1, I, 2, 3), ("1",)), ("sound",)),
    (_l("s1_strict_precedes_1", (-1, 2, 2, 3), ("0",)), ()),
    (_l("s1_strict_precedes_1", (-1, 2, 2, 3), ("1",)), ("sound",)),
    (_l("s1_strict_precedes_1", (-1, 1, 2, 3), ("1",)), ()),
    # interval_number: the width rounded up; the magnitude exact; the mignitude rounded down, and
    # exact of two limbs; NaN for the empty set.
    (_l("s1_width_1", (0, 1 + 2.0 ** -52), (1 + 2.0 ** -52,)), ()),
    (_l("s1_width_1", (-2.0 ** -53, 1), (1 + 2.0 ** -52,)), ()),
    (_l("s1_width_1", (-2.0 ** -53, 1), (1,)), ("rounded",)),
    (_l("s1_width_1", (-OMEGA, OMEGA), (I,)), ()),
    (_l("s1_width_1", (-OMEGA, OMEGA), (OMEGA,)), ("rounded",)),
    (_l("s1_width_1", (NI, 0), (I,)), ()),
    (_l("s1_width_1", EMPTY, ("nan",)), ()),
    (_l("s1_width_1", EMPTY, (0,)), ("empty",)),
    (_l("s1_magnitude_1", (-3, 2), (3,)), ()),
    (_l("s1_magnitude_1", (-3, 2), (2,)), ("exact",)),
    (_l("s1_magnitude_1", (NI, 2), (I,)), ()),
    (_l("s1_mignitude_1", (-3, 2), (0,)), ()),
    (_l("s1_mignitude_1", (2, 3), (2,)), ()),
    (_l("s1_mignitude_1", (-3, -2), (2,)), ()),
    (_l("s1_mignitude_1", (-3, -2), (3,)), ("rounded",)),
    (_l("s1_mignitude_2", (2, 2.0 ** -60, 3, 0), (2, 2.0 ** -60)), ()),
    (_l("s1_mignitude_2", (2, 2.0 ** -60, 3, 0), (2, 0)), ("exact",)),
    # Outward (bounds of two limbs, finite=-2): at least the width, and close to it below 2^1022.
    (_l("s1_width_2", (0, 0, 1, 2.0 ** -60), (1 + 2.0 ** -52,)), ()),
    (_l("s1_width_2", (0, 0, 1, 2.0 ** -60), (1,)), ("side",)),
    (_l("s1_width_2", (0, 0, 1, 2.0 ** -60), (2,)), ("outward",)),
    (_l("s1_width_2", (0, 0, 1, 2.0 ** -60), (I,)), ("finite",)),
    (_l("s1_width_2", (-BIG, 0, BIG, 0), (I,)), ()),
    (_l("s1_width_2", (I, 0, NI, 0), ("nan",)), ()),
    (_l("s1_width_2", (I, 0, NI, 0), (0,)), ("empty",)),
    # interval_cancel: [-1, 6] - [0, 2] is [-1, 4]; a wider subtrahend gives the whole line; an
    # empty minuend and a bounded subtrahend the empty set; an inexact difference rounded outward.
    (_l("s1_cancel_1", (-1, 6, 0, 2), (-1, 4)), ()),
    (_l("s1_cancel_1", (-1, 6, 0, 2), (-1, 6)), ("cancel",)),
    (_l("s1_cancel_1", (-1, 2, 0, 6), (NI, I)), ()),
    (_l("s1_cancel_1", (-1, 2, 0, 6), (-1, -4)), ("canonical",)),
    (_l("s1_cancel_1", (-1, 2, 0, 6), (-1, 2)), ("cancel",)),
    (_l("s1_cancel_1", EMPTY + (0, 2), EMPTY), ()),
    (_l("s1_cancel_1", EMPTY + (0, 2), (NI, I)), ("cancel",)),
    (_l("s1_cancel_1", EMPTY + (0, I), (NI, I)), ()),
    (_l("s1_cancel_1", (-1, 2) + EMPTY, (NI, I)), ()),
    (_l("s1_cancel_1", (-1, I, 0, 2), (NI, I)), ()),
    (_l("s1_cancel_1", (1, 2, 2.0 ** -60, 2.0 ** -60), (1 - 2.0 ** -53, 2)), ()),
    (_l("s1_cancel_1", (1, 2, 2.0 ** -60, 2.0 ** -60), (1, 2)), ("cancel",)),
    # [-Omega, Omega] - [-Omega, -2^1023] is [0, Omega + 2^1023]: the upper bound overflows.
    (_l("s1_cancel_1", (-OMEGA, OMEGA, -OMEGA, -BIG), (0, I)), ()),
    (_l("s1_cancel_1", (-OMEGA, OMEGA, -OMEGA, -BIG), (0, OMEGA)), ("cancel",)),
]

# Lines outside the requirements: an operand that is not an interval.
INVALID = [
    _l("s1_floor_1", (2, 1), (2, 1)),
    _l("s1_cancel_1", (1, 2, "nan", 2), (NI, I)),
    _l("s1_width_2", (1, 1, 2, 0), (1,)),
]


@test
def s1i_judge(ctx):
    """Hand-written lines judged as worked out by hand: a right output passes, a wrong one fails in
    the statement named (a prefix of it), each function of a set, each relation, each tightness of
    interval_number and each case of interval_cancel; lines outside the requirements invalid."""
    # Imported here: selftest_enc imports selftest, which imports this module, so a worker process
    # of selftest_enc's pools would import this module while selftest_enc is half initialized.
    from .selftest_enc import failed_statements
    cl = claims_s1(ctx)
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
    for line in INVALID:
        t = totals(judge([line], cl))
        expect(t["invalid"] == 1, "%s: not invalid (%s)" % (line, t))
    return "%d hand-written lines, %d of them failing, %d invalid ones" % (
        n, sum(1 for _l_, w in HAND if w), len(INVALID))


# ---------------------------------------------------------------------------
# The request-line generator

def _inputs_of(kernel, fmt, line):
    """{input: [values]} of a request line."""
    toks = line.split("#")[0].split()[2:]
    out, i = {}, 0
    for n, l in kernel.inputs:
        out[n] = [F.parse_limb(fmt, t) for t in toks[i:i + l]]
        i += l
    return out


@test
def s1i_gen(ctx):
    """The generator's families of stage S1 (gen6.py): every stratum of the header has a case, in
    binary64 and a toy format, every case within the requirements (gen6.valid6, from the
    definitions); the band of interval_cancel reaches both sides of xl - yl = xu - yu within a few
    ulps, its top stratum widths whose TwoSum overflows on the way (s = RN(a + b) finite, s - a
    beyond Omega: the fault of a first interval_cancel_minus_1), and the threshold of the square
    bounds whose squares are within a factor 4 of Omega."""
    cl = claims_s1(ctx)
    # 400 cases in --quick too (0.3 s): with 150, binary64's top stratum of interval_cancel has no
    # case whose TwoSum spills beyond Omega, which the last check requires.
    n = 400
    sides = set()
    near = 0
    spills = set()
    for k in KERNELS:
        kern = cl.get(k["name"])
        for fname in ("binary64", "fp:4:-6:1"):
            fmt = F.parse_format(fname)
            g = G.RandomGen(kern, fmt, 5)
            body = list(g.lines(0, n))[1:-1]
            expect(len(body) == n, "%s: %d lines" % (k["name"], len(body)))
            tags = {ln.rsplit("#", 1)[1].split(":")[0] for ln in body}
            expect(tags == set(g.strata), "%s %s: strata %s, cases of %s" % (
                k["name"], fname, sorted(g.strata), sorted(tags)))
            for ln in body:
                vals = _inputs_of(kern, fmt, ln)
                expect(G6.valid6(fmt, kern, vals), "%s: an invalid case %s" % (k["name"], ln))
                tag = ln.rsplit("#", 1)[1].split(":")[0]
                if k["name"] == "s1_cancel_1" and tag == "band":
                    lo = vals["xl"][0] - vals["yl"][0]
                    hi = vals["xu"][0] - vals["yu"][0]
                    g_ = F.ulp(fmt, min(max(abs(lo), abs(hi), 1), fmt.omega))
                    if abs(lo - hi) <= 4 * g_:
                        sides.add((fname, lo <= hi))
                if k["name"] == "s1_cancel_1" and tag == "top":
                    pairs = ((vals["xu"][0], vals["xl"][0]), (vals["yu"][0], vals["yl"][0]))
                    for a, b in (p for p in pairs if all(type(v) is int for v in p)):
                        t = F.rn_fixed(fmt, a - b)
                        if type(t) is int and type(F.rn_fixed(fmt, t - a)) is not int:    # an infinity
                            spills.add(fname)
                if k["name"] == "s1_sqr_1" and tag == "threshold" and fname == "binary64":
                    b = max(abs(vals["xl"][0]), abs(vals["xu"][0]))
                    sq = Q(b) * b * Q(2) ** fmt.qmin
                    near += Q(fmt.omega, 4) <= sq <= 4 * fmt.omega
    expect(sides == {(f, s) for f in ("binary64", "fp:4:-6:1") for s in (True, False)},
           "the band of interval_cancel reached only %s" % sorted(sides))
    expect(near > 0, "no square near Omega in the threshold stratum")
    expect(spills == {"binary64", "fp:4:-6:1"}, "a TwoSum beyond Omega in the top stratum only in %s" % sorted(spills))
    return "%d kernels in two formats, %d squares near Omega" % (len(KERNELS), near)
