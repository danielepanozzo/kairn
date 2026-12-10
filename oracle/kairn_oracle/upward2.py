"""The claims of the two-limb round-up interval: their reading and their judges.

docs/developer/design/upward-multi.md, "Values" (two limbs), "Statements" and the generator's
claims of its kernels (gen/claims_upward2.json). A state of two limbs is stored as four one-limb
values, the heads (uh, nh) and the second limbs (ul, nl); the claims name it bound-major,
{"upper": [UH, UL], "nlower": [NH, NL]}, the two limbs of the upper bound and then those of the
lower bound negated:

- the empty set: uh and nh NaN, ul and nl each a NaN or a zero;
- a nonempty interval [a, b]: each of (uh, ul) and (nh, nl) an upper pair of value b and -a,
  (h, l) with finite limbs, h = RU(h + l) (rounded up in the format with no largest number) and
  l = 0 when |h| = Omega; or a bound (+inf, 0), unbounded on its side; and a <= b;
- every other quadruple is not canonical.

What this module adds to the vocabulary of upward.py:

- the requirement upward(UH, UL, NH, NL): the four one-limb inputs of a canonical state (read here,
  judged by intervals.requirement_violated);
- a set or an output named {"upper": [UH, UL], "nlower": [NH, NL]} (a Stored2), in the kinds
  encloses_interval, makes_interval, same_set and certain (and their readings on the state);
- in encloses_interval: tight outward with "when": "bounded_when" (the distance claimed only where
  the bounded_when of the entry holds: I4' of the design page, whose threshold is 2^(emax - 1),
  {"abs_le": SET, "exp": -1}), and "bounded_only_when" (I5': a bounded result has a range within
  the limit, Omega); the set may be x*x, the square (the range of t^2 over x, not of a product of
  two independent members); and tight none, with bounded_only_when and no bounded_when (the slow
  path of the products: I1 to I3 and I5', no distance to the exact range);
- the kind width: the width of a state rounded up, or with "half" its radius, against the exact
  width W: NaN for the empty set, +inf for an unbounded state; otherwise w >= W, and where
  W <= 2^(emax - 1), w <= RU(W + rel W + abs); with half, r = RU(w / 2) (claimed as W/2 <= r and,
  under the same threshold, r <= RU(RU(W + rel W + abs) / 2));
- in certain, the point 0 of member (0 is a member of the set: the header's contains_zero).

The four-limb round-up interval (docs/developer/design/upward-k.md, gen/claims_upward4.json, every
kernel proved since 0.7.0) is read and judged by the same code: a state of k limbs is {"upper": [U0, ..., U(k-1)],
"nlower": [N0, ..., N(k-1)]}, required upward(U0, ..., U(k-1), N0, ..., N(k-1)); it is canonical
when both heads are NaN and every later limb a NaN or a zero (the empty set), or when each bound is
an upper expansion (finite limbs, every adjacent pair an upper pair, zero later limbs after a head
of magnitude Omega) or +inf followed by zeros, and a <= b. Its conversion to two limbs claims tight
rounded of a result state of two limbs: each bound the least value of a bound of two limbs at
least the range's (round_up2). Its width may claim no bound of the excess (no rel, no abs).

Every value is an integer at scale qmin or one of the strings of fmt.py, as everywhere in the
oracle: no floating-point operation takes part in a verdict.
"""

import re
from fractions import Fraction

from . import directed as D
from . import extended as XT
from . import fmt as F
from . import intervals as IV

INF, NINF, NAN = F.POS_INF, F.NEG_INF, F.NAN
NAME = IV.NAME
UPWARD2_RE = re.compile(r"\s*upward\(\s*(%s)\s*,\s*(%s)\s*,\s*(%s)\s*,\s*(%s)\s*\)\s*\Z"
                        % (NAME, NAME, NAME, NAME))
# upward(U0, U1, U2, U3, N0, N1, N2, N3): a state of four limbs.
UPWARD4_RE = re.compile(r"\s*upward\(\s*%s\s*\)\s*\Z" % r"\s*,\s*".join(["(%s)" % NAME] * 8))
LIMBS = (2, 4)

KNOWN = {"width": {"kind", "of", "set", "intervals", "rel", "abs", "half"}}

# Count names.
DEFECT2_COUNT = "not canonical: %s"
WIDTH_EMPTY = "operand: empty"
WIDTH_UNBOUNDED = "operand: unbounded"
WIDTH_BOUNDED = "operand: bounded"
WIDTH_BELOW = "bounded: the width within 2^(emax-1)"
WIDTH_ABOVE = "bounded: the width beyond 2^(emax-1)"
WIDTH_RATIO = "(w - W) / (rel W + abs)"
WIDTH_EXACT = "w the rounding up of the width"
I4P_UNCLAIMED = "%s: the range beyond the limit of bounded_when: the distance not claimed"
I5P_HOLDS = "bounded result, range within the limit of bounded_only_when"


def _error(msg):
    from .claims import ClaimsError
    return ClaimsError(msg)


class Stored2(tuple):
    """A state of two limbs named bound-major: ((UH, UL), (NH, NL)), the names (or the slices) of
    the two limbs of its upper bound and of its lower bound negated; and likewise a state of four
    limbs, ((U0, U1, U2, U3), (N0, N1, N2, N3))."""
    __slots__ = ()


# ---------------------------------------------------------------------------
# States

def bound_k(fmt, limbs):
    """The value of one bound of a nonempty state of k limbs: an integer at scale qmin for an upper
    expansion (every adjacent pair an upper pair: finite, z_i = RU(z_i + z_(i+1)) in the format with
    no largest number, and z_(i+1) = 0 when |z_i| = Omega), INF for +inf followed by zeros; None for
    any other list."""
    h, rest = limbs[0], limbs[1:]
    if h == INF:
        return INF if all(v == 0 for v in rest) else None
    if any(type(v) is not int for v in limbs):
        return None
    for a, b in zip(limbs, rest):
        if F.rdir(fmt, a + b, fmt.qmin, True) != a or (abs(a) == fmt.omega and b != 0):
            return None
    return sum(limbs)


def bound2(fmt, h, l):
    """The value of one bound (h, l) of a nonempty state: an integer at scale qmin for an upper
    pair, INF for (+inf, 0); None for any other pair."""
    return bound_k(fmt, (h, l))


def state_k(fmt, U, N):
    """("empty", INF, NINF), ("nonempty", lo, hi), or None for bounds of k limbs U and N (lists of
    values) that are not a canonical state (upward-multi.md, "Values"; upward-k.md)."""
    if U[0] == NAN and N[0] == NAN:
        if all(v in (NAN, 0) for v in U[1:] + N[1:]):
            return ("empty", INF, NINF)
        return None
    u, n = bound_k(fmt, U), bound_k(fmt, N)
    if u is None or n is None:
        return None
    lo = XT.x_neg(n)
    if XT.x_cmp(lo, 0, u, 0) > 0:
        return None
    return ("nonempty", lo, u)


def state2(fmt, *vals):
    """The state of the values of a state, bound-major (uh, ul, nh, nl; or the eight of four
    limbs): state_k."""
    h = len(vals) // 2
    return state_k(fmt, list(vals[:h]), list(vals[h:]))


def _later(k):
    return "a second limb" if k == 2 else "a later limb"


def defect_k(fmt, U, N):
    """What makes a state of k limbs not canonical, or None."""
    k = len(U)
    if U[0] == NAN and N[0] == NAN:
        return None if all(v in (NAN, 0) for v in U[1:] + N[1:]) else \
            "an empty set with %s not NaN or 0" % _later(k)
    if NAN in (U[0], N[0]):
        return "one NaN head"
    for name, b in (("upper", U), ("negated lower", N)):
        if bound_k(fmt, b) is None:
            h, rest = b[0], b[1:]
            if h == NINF:
                return "a head -inf"
            if h == INF:
                return "the %s bound +inf with %s not 0" % (name, _later(k))
            if any(type(v) is not int for v in rest):
                return "the %s bound's %s not finite" % (name, "second limb" if k == 2 else "later limbs")
            if abs(h) == fmt.omega and any(v != 0 for v in rest):
                return "the %s bound's head +-Omega with %s not 0" % (name, _later(k))
            if k == 2:
                return "the %s bound's pair not upper-normalized (h != RU(h + l))" % name
            i = next(i for i, (a, c) in enumerate(zip(b, rest))
                     if F.rdir(fmt, a + c, fmt.qmin, True) != a or (abs(a) == fmt.omega and c != 0))
            return "the %s bound's limbs %d and %d not upper-normalized (z%d != RU(z%d + z%d))" % (
                name, i, i + 1, i, i, i + 1)
    return "crossed bounds (lower > upper)"


def defect2(fmt, *vals):
    """What makes a quadruple (or the eight values of four limbs) not canonical, or None."""
    h = len(vals) // 2
    return defect_k(fmt, list(vals[:h]), list(vals[h:]))


def state_of(fmt, x, s):
    """The state of a Stored2 of slices in the values x."""
    U, N = s
    return state_k(fmt, [x[v[0]] for v in U], [x[v[0]] for v in N])


def defect_text(fmt, es, z, s):
    """Why the Stored2 of slices s is not canonical in the values z, counted, as the end of a
    reason."""
    U, N = s
    vals = tuple(z[v[0]] for v in U) + tuple(z[v[0]] for v in N)
    d = defect2(fmt, *vals)
    if d is None:
        return ""
    es.count(DEFECT2_COUNT % d)
    return ": the state (%s) has %s" % (", ".join(F.fixed_hex(fmt, v) for v in vals), d)


def slices(sl, s):
    """A Stored2 of names as a Stored2 of slices."""
    U, N = s
    return Stored2((tuple(sl[v] for v in U), tuple(sl[v] for v in N)))


def names(s):
    """The names of a Stored2, in the order of the claims (uh, ul, nh, nl; u0..u3, n0..n3)."""
    U, N = s
    return list(U) + list(N)


def text(s):
    U, N = s
    return "(upper %s, nlower %s)" % ("+".join(U), "+".join(N))


def round_up2(fmt, v, s):
    """The least value of a bound of two limbs at least v (at scale s), at scale qmin (an integer)
    or INF: h = RU(v) in the format with overflow; h itself at +-Omega (whose second limb is 0);
    otherwise h + RU(v - h), the second limb the least number at least the rest (then
    RU(h + l) = h, since v > pred(h)). An infinity stays."""
    if type(v) is not int:
        return v
    q = fmt.qmin
    h = D.round_overflow(fmt, v, s, "up")
    if type(h) is not int or abs(h) == fmt.omega:
        return h
    m = min(s, q)
    rest = (v << (s - m)) - (h << (q - m))
    return h + F.rdir(fmt, rest, m, True)


# ---------------------------------------------------------------------------
# Reading

def is_spec(spec):
    """{"upper": [UH, UL], "nlower": [NH, NL]}: the form of a state of two limbs (or of four)."""
    return (isinstance(spec, dict) and set(spec) == {"upper", "nlower"}
            and isinstance(spec["upper"], list) and isinstance(spec["nlower"], list))


def _spec_names(spec, where, what):
    u, n = spec["upper"], spec["nlower"]
    if len(u) not in LIMBS or len(n) != len(u) or not all(isinstance(v, str) for v in u + n):
        raise _error("%s: %s: a state of two limbs is {\"upper\": [UH, UL], \"nlower\": [NH, NL]}, "
                     "one of four {\"upper\": [U0, U1, U2, U3], \"nlower\": [N0, N1, N2, N3]}"
                     % (where, what))
    s = Stored2((tuple(u), tuple(n)))
    if len(set(names(s))) != 2 * len(u):
        raise _error("%s: %s names a limb twice" % (where, what))
    return s


def read_requirement(kernel, r, limbs):
    """upward(UH, UL, NH, NL), of the extended domain: appended to kernel.requires as
    ("upward2", UH, UL, NH, NL) and to kernel.upward2_requires; True when r is one. Likewise
    upward(U0, U1, U2, U3, N0, N1, N2, N3), a state of four limbs, ("upward2", U0, ..., N3)."""
    m = UPWARD2_RE.match(r) or UPWARD4_RE.match(r)
    if m is None:
        return False
    ns = list(m.groups())
    for name in ns:
        if name not in kernel.input_names or name in kernel.masks:
            raise _error("%s: requirement %r: %s is not a limb input" % (kernel.name, r, name))
        if limbs[name] != 1:
            raise _error("%s: requirement %r: a state of %s limbs is %d inputs of one limb each"
                         % (kernel.name, r, "two" if len(ns) == 4 else "four", len(ns)))
    if not kernel.extended:
        raise _error("%s: requirement %r belongs to the extended domain" % (kernel.name, r))
    if len(set(ns)) != len(ns):
        raise _error("%s: requirement %r names an input twice" % (kernel.name, r))
    used = {x for t in kernel.upward2_requires for x in t} | {x for t in kernel.upward_requires for x in t}
    if used & set(ns):
        raise _error("%s: requirement %r shares an input with another state" % (kernel.name, r))
    kernel.requires.append(("upward2",) + tuple(ns))
    kernel.upward2_requires.append(tuple(ns))
    return True


def stored(kernel, spec, where, what):
    """The Stored2 of names of a set {"upper": [UH, UL], "nlower": [NH, NL]}, the inputs of an
    upward(UH, UL, NH, NL) requirement."""
    s = _spec_names(spec, where, what)
    if tuple(names(s)) not in kernel.upward2_requires:
        raise _error("%s: %s %s is not an upward() requirement of the kernel" % (where, what, text(s)))
    return s


def outputs(kernel, spec, where, what):
    """The Stored2 of names of an output state, each a one-limb output."""
    s = _spec_names(spec, where, what)
    for n in names(s):
        if IV._limb_output(kernel, n, where, what) != 1:
            raise _error("%s: %s: a state of k limbs is 2k outputs of one limb each" % (where, what))
    return s


# ---------------------------------------------------------------------------
# width

def read_width(e, kernel, raw, where):
    """width: of (a one-limb output), set (the name of the state), intervals (that state), rel and
    abs (constants; both, or neither for no bound of the excess: the four-limb width of stage 1),
    half (the radius)."""
    if not kernel.extended:
        raise _error("%s: width belongs to the extended domain" % where)
    IV._require(raw, ("of", "set", "intervals") + (("rel", "abs") if "rel" in raw or "abs" in raw else ()),
                where)
    e.iv = False          # planned by upward.plan_entry (check.Plan), not by intervals.py
    e.up = True
    e.consts = {}
    if IV._limb_output(kernel, raw["of"], where, "of") != 1:
        raise _error("%s: of is a one-limb output" % where)
    e.of = [raw["of"]]
    e.intervals = IV._interval_names(kernel, raw, where, count=1)
    e.set_name = raw["set"]
    if e.set_name not in e.intervals or not isinstance(e.intervals[e.set_name], Stored2):
        raise _error("%s: set is the name of the state of two limbs of intervals" % where)
    if "rel" in raw:
        IV._const_field(e, raw, "rel", where)
        IV._const_field(e, raw, "abs", where)
    e.half = IV._true_flag(raw, "half", where)
    e.label = "width(%s) of %s %s, %s%s" % (
        e.of[0], e.set_name, text(e.intervals[e.set_name]),
        ("rel %s, abs %s" % (e.consts["rel"][1], e.consts["abs"][1])) if e.consts else "no bound of the excess",
        ", half (the radius)" if e.half else "")


def plan_width(pl, e, claims):
    c = {"state": slices(pl.in_slices, e.intervals[e.set_name]), "out": pl.out_slices[e.of[0]][0],
         "half": e.half}
    if pl.in_scope and e.consts:
        c["consts"] = IV.constants(e, pl.fmt, claims)
    return c


def k_width(ck, pl, ep, i, c, es, st, x, z, fin, V, line, sus):
    """The width of the state rounded up (or the radius, half of it rounded up): NaN for the empty
    set, +inf for an unbounded state; at least the exact width W (W/2); within the limit
    2^(emax - 1), finite and at most RU(W + rel W + abs) (RU(RU(W + rel W + abs) / 2))."""
    fmt = pl.fmt
    q = fmt.qmin
    es.applicable += 1
    out = []
    fail = XT._failer(es, out)
    s = state_of(fmt, x, c["state"])
    w = z[c["out"]]
    half = c["half"]
    what = "the radius" if half else "the width"
    if s[0] == "empty":
        es.count(WIDTH_EMPTY)
        if w != NAN:
            fail("empty", "%s of the empty set is %s, not NaN" % (what, F.fixed_hex(fmt, w)))
        return out
    lo, hi = s[1], s[2]
    if type(lo) is not int or type(hi) is not int:
        es.count(WIDTH_UNBOUNDED)
        if w != INF:
            fail("unbounded", "%s of an unbounded state is %s, not +inf" % (what, F.fixed_hex(fmt, w)))
        return out
    es.count(WIDTH_BOUNDED)
    W = hi - lo                       # at scale q
    if w in (NAN, NINF) or (type(w) is int and (2 * w if half else w) < W):
        fail("below", "%s %s is below the exact one (W = %s%s)" % (
            what, F.fixed_hex(fmt, w), F.fixed_hex(fmt, W), ", halved" if half else ""))
        return out
    if "consts" not in c:
        return out
    if not _within(fmt, W):
        es.count(WIDTH_ABOVE)
        return out
    es.count(WIDTH_BELOW)
    if type(w) is not int:
        fail("finite", "%s of a bounded state of width within 2^(emax-1) is %s" % (what, F.fixed_hex(fmt, w)))
        return out
    rel, ab = c["consts"]["rel"], c["consts"]["abs"]
    extra = rel * W + ab * (Fraction(1 << -q) if q < 0 else Fraction(1, 1 << q))
    bound = W + extra
    top = F.rdir(fmt, -((-bound.numerator) // bound.denominator), q, True)
    if half:
        top = F.rdir(fmt, top, q - 1, True)
    if w > top:
        fail("width", "%s %s is above %s = %s" % (
            what, F.fixed_hex(fmt, w), "RU(RU(W + rel W + abs) / 2)" if half else "RU(W + rel W + abs)",
            F.fixed_hex(fmt, top)))
    if w == F.rdir(fmt, W, q - (1 if half else 0), True):
        es.count(WIDTH_EXACT)
    if extra:
        r = Fraction((2 * w if half else w) - W) / extra
        es.track_max(WIDTH_RATIO, (r.numerator, r.denominator), line)
    return out


def _within(fmt, W):
    """W <= 2^(emax - 1), W at scale qmin (the threshold of I4')."""
    e = fmt.qmax + fmt.p - 1 - fmt.qmin
    return e >= 0 and W <= (1 << e)


XT.KINDS["width"] = k_width
