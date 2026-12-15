"""The oracle's own tests for the division and the square root of two limbs
(docs/developer/design/divsqrt.md): the vocabulary they add (a value with / or sqrt( ), the
requirements nonzero, positive and format(roots), the error entry's tden and den, extends with lead
div and sqrt; divsqrt.py with the hooks in expr.py, claims.py, check.py and extended.py), the
generator's family (gendiv.py) and the reference runner's listings (refdiv.py).

As for the earlier waves, each test compares the oracle with something it does not share code with:

- the claims, against definitions computed here: in toy formats every output pair near the exact
  value, for operands of every stratum, is judged one line at a time and its verdict compared with
  the bound evaluated here with Fractions (a quotient) or with 120-digit decimals (a square root,
  where the margin is never closer than 10^-90 of the bound); the same with the scales of the square
  root's judge cut to one bit, where a case that is not decided must be reported undecided and a
  failure, never a pass;
- hand-written lines whose verdicts are worked out by hand: the term tden eta / |den| where it is
  the largest, every row of the design page's table of IEEE-like results with the result it gives
  and with wrong ones, F3 and F4 in a format of the statements and in one of no statement;
- the rounding of a quotient and of a square root of the reference runner against a walk over the
  sorted numbers of toy formats and against the hardware in binary64;
- the reference runner, the listings of the page, on random streams of every stratum and on every
  case of small formats; planted faults (refdiv.VARIANTS and three of refrun's fix-up faults) caught
  in the kernels they change, and in no other;
- the generator: every stratum valid and present, the special stratum on every row of the table, the
  threshold stratum on both sides of finite_when, the enumerations against brute-force counts.

The fixture, oracle/selftest/claims-divsqrt.json, holds the ten entries written from the page (its
table of claims, its fix-up listings, its condition of finite_when), not from gen/claims.json.
"""

import bisect
import copy
import json
import math
import os
import random
from decimal import Decimal, localcontext
from fractions import Fraction as Q

from . import check as C
from . import divsqrt as DS
from . import fmt as F
from . import gen as G
from . import gendiv as GD
from . import refdiv as RD
from . import refrun
from .claims import Claims, ClaimsError, load_claims
from .selftest import test, expect, judge, totals, py_run, BruteRN, ORACLE_DIR

FIXTURE = os.path.join(ORACLE_DIR, "selftest", "claims-divsqrt.json")
CORES = ("div_2_2", "div_2_1", "div_2_1_entry", "div_1_2", "sqrt_2")
FULL = ("div_2_2_full", "div_2_1_full", "div_2_1_full_entry", "div_1_2_full", "sqrt_2_full")
KERNELS = CORES + FULL
CORE_OF = dict(zip(FULL, CORES))
# Toy formats of the statements (q_max = 1, q_min = 2 - 2p: format(roots) holds) at each kernel's
# min_precision or above.
TOY = {"div_2_2": "fp:7:-12:1", "div_1_2": "fp:7:-12:1", "div_2_1": "fp:4:-6:1",
       "div_2_1_entry": "fp:4:-6:1", "sqrt_2": "fp:5:-8:1"}
TOY.update({f: TOY[c] for f, c in CORE_OF.items()})

# The claims of the page ("Claims"): c (a function of u), t and tden; k = 2.
BOUND = {"div_2_2": (lambda u: 15 + 56 * u, Q(1), Q(2)),
         "div_1_2": (lambda u: 15 + 56 * u, Q(1), Q(2)),
         "div_2_1": (lambda u: Q(3), Q(1), Q(2)),
         "div_2_1_entry": (lambda u: Q(3), Q(1), Q(2)),
         "sqrt_2": (lambda u: Q(25, 8), Q(1, 2), Q(1, 2))}
# The operands of each kernel, in order, with their limbs.
OPERANDS = {"div_2_2": (("x", 2), ("y", 2)), "div_2_1": (("x", 2), ("a", 1)),
            "div_2_1_entry": (("x", 2), ("a", 1)), "div_1_2": (("a", 1), ("y", 2)),
            "sqrt_2": (("x", 2),)}
OPERANDS.update({f: OPERANDS[c] for f, c in CORE_OF.items()})
INF, NINF, NAN = F.POS_INF, F.NEG_INF, F.NAN


def claims_ds(ctx):
    if not hasattr(ctx, "claims_ds"):
        ctx.claims_ds = load_claims(FIXTURE)
    return ctx.claims_ds


def raw_ds():
    with open(FIXTURE, encoding="utf-8") as fh:
        return json.load(fh)


def stream(ctx, kernel, fname, n, strata=None, seed="selftest-div"):
    g = G.RandomGen(claims_ds(ctx).get(kernel), F.parse_format(fname), seed, strata)
    return list(g.lines(0, n))


def per_line(claims, lines):
    """The statistics of each line judged alone (search.Judge's way)."""
    ck = C.Checker(claims, False, 3)
    out = []
    for ln in lines:
        ck.summary = C.Summary(3)
        ck.line(ln)
        sts = list(ck.summary.keys.values())
        out.append(sts[0] if sts else None)
    return out


def failures_of(s):
    return [ex for st in s.keys.values() for ex in st.examples["failure"]]


def counts_of(s, kernel=None, tag=None):
    """The counts of every entry, summed over the keys (kernel, format, tag) selected."""
    out = {}
    for (k, _f, t), st in s.keys.items():
        if (kernel is None or k == kernel) and (tag is None or t == tag):
            for e in st.entries:
                for name, n in e.counts.items():
                    out[name] = out.get(name, 0) + n
    return out


def requests(lines):
    return [ln for ln in lines if ln and not ln.startswith("#")]


def operand_values(fmt, kernel, line):
    """{name: [limb Fractions]} of a request line (finite operands)."""
    toks = [t for t in line.split(" -> ")[0].split()[2:] if not t.startswith("#")]
    out, i = {}, 0
    eta = Q(2) ** fmt.qmin
    for name, limbs in OPERANDS[kernel]:
        out[name] = [Q(F.parse_limb(fmt, toks[i + j])) * eta for j in range(limbs)]
        i += limbs
    return out, toks


# ---------------------------------------------------------------------------
# The bound, from the page, evaluated here

def _dec(fr):
    return Decimal(fr.numerator) / Decimal(fr.denominator)


def verdict_def(kernel, p, qmin, ops, z, bound=None):
    """True / False: |z - v| within the bound of the page (or the (c, t, tden) given); None when
    the margin is within 10^-90 of the bound (never, in practice: the values are numbers of small
    formats)."""
    c, t, tden = bound or BOUND[kernel]
    u = Q(1, 2 ** p)
    eta = Q(2) ** qmin
    rel = c(u) * u * u
    if kernel == "sqrt_2":
        x = sum(ops["x"])
        x0 = ops["x"][0]
        with localcontext() as ctx:
            ctx.prec = 120
            s = _dec(x).sqrt()
            r = _dec(x0).sqrt()
            err = abs(_dec(z) - s)
            allowed = _dec(rel) * s + _dec(t * eta) + _dec(tden * eta) / r
            margin = allowed - err
            if abs(margin) <= allowed * Decimal(10) ** -90:
                return None
            return margin >= 0
    num = sum(ops["x"] if "x" in ops else ops["a"])
    den = sum(ops["y"] if "y" in ops else ops["a"])
    d0 = (ops["y"] if "y" in ops else ops["a"])[0]
    v = num / den
    return abs(z - v) <= rel * abs(v) + t * eta + tden * eta / abs(d0)


def exact_value(kernel, ops):
    """The exact value as a Fraction (a square root to 60 digits, for choosing outputs)."""
    if kernel == "sqrt_2":
        x = sum(ops["x"])
        with localcontext() as ctx:
            ctx.prec = 60
            return Q(_dec(x).sqrt())
    num = sum(ops["x"] if "x" in ops else ops["a"])
    den = sum(ops["y"] if "y" in ops else ops["a"])
    return num / den


class Toy:
    """The numbers of a toy format in order, and its normalized pairs near a value."""

    def __init__(self, fname):
        self.fmt = F.parse_format(fname)
        self.br = BruteRN(*self.fmt.triple)
        self.vals = self.br.vals
        self.eta = Q(2) ** self.fmt.qmin

    def tok(self, v):
        return F.to_hex(int(v / self.eta), self.fmt.qmin)

    def near_pairs(self, v, spread=1):
        """Every normalized pair (z0, z1) with z0 within `spread` numbers of RN(v)."""
        vals = self.vals
        r = self.br(v)
        if type(r) is float:
            return []
        i = bisect.bisect_left(vals, r)
        out = []
        for z0 in vals[max(0, i - spread):i + spread + 1]:
            h = abs(z0) / 2 ** (self.fmt.p - 1) if z0 else self.eta
            lo, hi = bisect.bisect_left(vals, -h), bisect.bisect_right(vals, h)
            for z1 in vals[lo:hi]:
                if self.br(z0 + z1) == z0 and (z0 != 0 or z1 == 0):
                    out.append((z0, z1))
        return out


def boundary_lines(ctx, kernel, fname, n_ops, seed, strata=None):
    """Lines of the kernel in the toy format: operands of a random stream (of every stratum, or
    those given), each with every normalized output pair near its exact value; with the verdict of
    the definition."""
    toy = Toy(fname)
    fmt = toy.fmt
    out = []
    for ln in requests(stream(ctx, kernel, fname, n_ops, strata, seed=seed)):
        ops, toks = operand_values(fmt, kernel, ln)
        v = exact_value(kernel, ops)
        for z0, z1 in toy.near_pairs(v):
            want = verdict_def(kernel, fmt.p, fmt.qmin, ops, z0 + z1)
            out.append(("%s %s %s -> %s %s" % (kernel, fname, " ".join(toks), toy.tok(z0),
                                               toy.tok(z1)), want))
    return out


def edge_lines(fname, limit, bound=None, every_pair=False):
    """Lines of sqrt_2 in the toy format at the edges of the bound, where the term
    eta / (2 sqrt(x0)) is largest: for every radicand (x0, 0) with 0 < x0 < limit, and every
    normalized (x0, x1) there whose value is the square of a multiple of eta while x0 is not (the
    square root exact, the term's root not; with every_pair, every normalized (x0, x1) with x1 not
    zero), every normalized output pair near s - A and s + A (s the square root, A the bound); with
    the verdict of the definition."""
    toy = Toy(fname)
    fmt = toy.fmt
    c, t, tden = bound or BOUND["sqrt_2"]
    u = Q(1, 2 ** fmt.p)
    out = []
    rads = []
    for x0 in toy.vals:
        if not 0 < x0 < limit:
            continue
        rads.append((x0, Q(0)))
        h = x0 / 2 ** (fmt.p - 1)
        lo, hi = bisect.bisect_left(toy.vals, -h), bisect.bisect_right(toy.vals, h)
        for x1 in toy.vals[lo:hi]:
            m = (x0 + x1) / toy.eta ** 2
            square = m.denominator == 1 and math.isqrt(m.numerator) ** 2 == m.numerator
            if x1 != 0 and (square or every_pair) and toy.br(x0 + x1) == x0:
                rads.append((x0, x1))
    for x0, x1 in rads:
        ops = {"x": [x0, x1]}
        with localcontext() as ctx:
            ctx.prec = 60
            sq = _dec(x0 + x1).sqrt()
            a = (_dec(c(u) * u * u) * sq + _dec(t * toy.eta)
                 + _dec(tden * toy.eta) / _dec(x0).sqrt())
            ends = (Q(sq - a), Q(sq + a))
        toks = "%s %s" % (toy.tok(x0), toy.tok(x1))
        for end in ends:
            for z0, z1 in toy.near_pairs(end, spread=2):
                out.append(("sqrt_2 %s %s -> %s %s" % (fname, toks, toy.tok(z0), toy.tok(z1)),
                            verdict_def("sqrt_2", fmt.p, fmt.qmin, ops, z0 + z1, bound)))
    return out


def div_edge_lines(kernel, fname, bound=None):
    """Lines of a quotient by a pair (div_2_2, div_1_2) in the toy format at the edges of the
    bound, where the term tden eta / |y0| is largest: divisors (y0, y1) with y0 in the three
    binades above the smallest that has a second limb, of both signs, and every second limb that
    is not zero; a few small numerators; every normalized output pair near v - A and v + A (A the
    bound, over |y0|); with the verdict of the definition."""
    toy = Toy(fname)
    fmt = toy.fmt
    c, t, tden = bound or BOUND[kernel]
    u = Q(1, 2 ** fmt.p)
    eta = toy.eta
    base = eta * 2 ** fmt.p            # the smallest y0 with a second limb that is not zero
    divs = []
    for y0 in toy.vals:
        if not base <= abs(y0) < 8 * base or (abs(y0) / eta) % 11 != 0:
            continue
        h = abs(y0) / 2 ** (fmt.p - 1)
        lo, hi = bisect.bisect_left(toy.vals, -h), bisect.bisect_right(toy.vals, h)
        for y1 in toy.vals[lo:hi]:
            if y1 != 0 and toy.br(y0 + y1) == y0:
                divs.append((y0, y1))
    nums = [3 * eta, -101 * eta]
    out = []
    for y0, y1 in divs:
        for n in nums:
            ops = {"y": [y0, y1]}
            if kernel == "div_2_2":
                ops["x"] = [n, Q(0)]
            else:
                ops["a"] = [n]
            v = n / (y0 + y1)
            a = c(u) * u * u * abs(v) + t * eta + tden * eta / abs(y0)
            toks = " ".join(toy.tok(w) for w in ([n, 0] if kernel == "div_2_2" else [n])
                            + [y0, y1])
            for end in (v - a, v + a):
                for z0, z1 in toy.near_pairs(end, spread=1):
                    out.append(("%s %s %s -> %s %s" % (kernel, fname, toks, toy.tok(z0),
                                                       toy.tok(z1)),
                                verdict_def(kernel, fmt.p, fmt.qmin, ops, z0 + z1, bound)))
    return out


# ---------------------------------------------------------------------------
# Tests

@test
def ds_claims_reading(ctx):
    """The fixture reads; the vocabulary of the page is read and closed: a malformed entry is set
    aside with its reason."""
    c = claims_ds(ctx)
    c.check_instances()
    expect(set(c.kernels) == set(KERNELS), "fixture kernels: %s" % sorted(c.kernels))
    for k in CORES:
        f = c.get(k).divsqrt
        expect(f is not None and f.kind == ("sqrt" if k == "sqrt_2" else "div"), "%s: form" % k)
    for k in FULL:
        e = c.get(k).ensures[0]
        expect(e.kind == "extends" and e.core.name == CORE_OF[k], "%s: extends" % k)
    raw = raw_ds()

    def k(d, name):
        return next(x for x in d["kernels"] if x["name"] == name)

    def err(d, name):
        return next(e for e in k(d, name)["ensures"] if e["kind"] == "error")

    n = 0

    def must_fail(mutate, what, kernel, why):
        # Set aside with its reason (the full kernel whose core it is goes with it).
        nonlocal n
        d = copy.deepcopy(raw)
        mutate(d)
        try:
            cl = Claims(d)
        except ClaimsError as ex:
            expect(why in str(ex), "%s: %s" % (what, ex))
            n += 1
            return
        expect(kernel in cl.broken and cl.get(kernel) is None, "claims with %s accepted" % what)
        expect(why in cl.broken[kernel], "%s: set aside for %r" % (what, cl.broken[kernel]))
        expect(all(b in (kernel, kernel + "_full") for b in cl.broken),
               "%s: other kernels set aside: %s" % (what, sorted(cl.broken)))
        n += 1

    over = "the term is over the leading limb of the"
    must_fail(lambda d: err(d, "div_2_2").update(den="x0"), "den the numerator's limb", "div_2_2",
              over)
    must_fail(lambda d: err(d, "div_2_2").update(den="y1"), "den the divisor's second limb",
              "div_2_2", over)
    must_fail(lambda d: err(d, "div_2_2").update(den="sqrt(y0)"), "den sqrt( ) of a quotient",
              "div_2_2", over)
    must_fail(lambda d: err(d, "div_2_2").update(den="z0"), "den of no input", "div_2_2",
              "does not name one limb")
    must_fail(lambda d: err(d, "div_2_2").pop("den"), "tden without den", "div_2_2", "together")
    must_fail(lambda d: err(d, "div_2_2").pop("tden"), "den without tden", "div_2_2", "together")
    must_fail(lambda d: err(d, "div_2_2").update(tden="-1"), "a negative tden", "div_2_2",
              "negative")
    must_fail(lambda d: err(d, "sqrt_2").update(den="x0"), "den of a square root without sqrt",
              "sqrt_2", over)
    must_fail(lambda d: k(d, "div_2_2")["requires"].remove("nonzero(y)"),
              "a quotient without nonzero(divisor)", "div_2_2", "needs nonzero(y)")
    must_fail(lambda d: k(d, "div_2_1")["requires"].append("nonzero(a)"), "nonzero listed twice",
              "div_2_1", "twice")
    must_fail(lambda d: k(d, "sqrt_2")["requires"].remove("positive(x)"),
              "a square root without positive(radicand)", "sqrt_2", "needs positive(x)")
    must_fail(lambda d: k(d, "div_2_2").update(value="x/y/y"), "a quotient of a quotient",
              "div_2_2", "EXPR/NAME")
    must_fail(lambda d: k(d, "div_2_2").update(value="x/(y+x)"), "a divisor that is not a name",
              "div_2_2", "EXPR/NAME")
    must_fail(lambda d: k(d, "sqrt_2").update(value="sqrt(x)*x"), "a square root inside a product",
              "sqrt_2", "sqrt(NAME)")
    must_fail(lambda d: err(d, "div_2_2").update(form="A"), "an error of form A", "div_2_2",
              "form R")
    must_fail(lambda d: k(d, "div_2_2")["instances"]["binary64"].update(
        abs_den=k(d, "div_2_2")["instances"]["binary64"]["abs"]),
        "an instance whose abs_den is not tden eta", "div_2_2", "but tden=2 gives")
    must_fail(lambda d: k(d, "div_2_2")["instances"]["binary64"].pop("abs_den"),
              "an instance without abs_den", "div_2_2", "abs_den")
    must_fail(lambda d: k(d, "sqrt_2_full")["ensures"][0].update(
        finite_when=[{"abs_le": "x", "exp": -1}]), "a finite_when of lead sqrt", "sqrt_2_full",
        "no finite_when")

    def swapped(d):
        k(d, "div_2_2_full").update(value="y/x")
        k(d, "div_2_2_full")["ensures"][0]["finite_when"] = [{"abs_le": "y", "exp": -1},
                                                             {"abs_le": "y/x", "exp": -1}]
    must_fail(swapped, "operands out of order", "div_2_2_full", "is not div of the operands")
    must_fail(lambda d: k(d, "div_2_2_full")["ensures"][0].update(lead="sqrt"),
              "lead sqrt of a quotient", "div_2_2_full", "is not sqrt of the operand")
    must_fail(lambda d: k(d, "div_2_2_full")["ensures"][0].update(
        finite_when=[{"abs_le": "x/x", "exp": -1}]), "a condition over another quotient",
        "div_2_2_full", "a condition with / is EXPR/y")
    must_fail(lambda d: k(d, "div_2_2_full")["requires"].append("nonzero(y)"),
              "nonzero() in the extended domain", "div_2_2_full", "finite domain")
    must_fail(lambda d: k(d, "sqrt_2_full")["requires"].remove("format(roots)"),
              "a full kernel without its core's format(roots)", "sqrt_2_full", "format(roots)")
    return "fixture consistent; %d malformed variants set aside" % n


@test
def ds_boundary(ctx):
    """In toy formats of the statements, every normalized output pair near the exact value of
    operands of every stratum, and, for the quotients by a pair, near the ends of the bound where
    the term tden eta / |y0| is largest (divisors with a second limb, small numerators): the
    verdict of each line is the bound of the page evaluated here (Fractions for a quotient,
    120-digit decimals for a square root)."""
    claims = claims_ds(ctx)
    total = passed = 0
    scales = {}
    for kernel, fnames in (("div_2_2", ("fp:7:-12:1",)), ("div_1_2", ("fp:7:-12:1",)),
                           ("div_2_1", ("fp:4:-6:1", "fp:7:-12:1")),
                           ("div_2_1_entry", ("fp:4:-6:1",)),
                           ("sqrt_2", ("fp:5:-8:1", "fp:7:-12:1"))):
        for fname in fnames:
            cases = boundary_lines(ctx, kernel, fname, ctx.n(40, 10), "boundary")
            if kernel in ("div_2_2", "div_1_2"):
                cases += div_edge_lines(kernel, fname)
            sts = per_line(claims, [ln for ln, _ in cases])
            for (ln, want), st in zip(cases, sts):
                if want is None:
                    continue
                expect(st is not None and st.c["invalid"] == 0 and st.c["judged"] == 1,
                       "not judged: %s" % ln)
                got = st.c["failed"] == 0
                expect(got == want, "%s: the checker says %s, the definition %s"
                       % (ln, "pass" if got else "fail", "pass" if want else "fail"))
                total += 1
                passed += got
                for e in st.entries:
                    for name, n in e.counts.items():
                        if name.startswith("decided"):
                            scales[name] = scales.get(name, 0) + n
    expect(0 < passed < total, "boundary: %d of %d passed" % (passed, total))
    expect(any("exact square root" in s for s in scales), "no exact square root decided")
    return "%d lines, %d within the bound; square roots %s" % (
        total, passed, ", ".join("%s: %d" % kv for kv in sorted(scales.items())))


def _scaled_claims(c, tden):
    """The fixture with sqrt_2's c and tden replaced (instances to match)."""
    d = raw_ds()
    k = next(x for x in d["kernels"] if x["name"] == "sqrt_2")
    k["ensures"][1].update(c=str(c), tden=str(tden))
    for fname, inst in k["instances"].items():
        u = Q(1, 2 ** (53 if fname == "binary64" else 24))
        inst.update(rel=str(c * u * u), abs_den=str(Q(inst["abs"]) * 2 * tden))
    return Claims(d), (lambda u: Q(c), Q(1, 2), Q(tden))


@test
def ds_undecided(ctx):
    """With the square root's scales cut to one (2^-1, 2^-2, 2^-4 eta), a line the judge cannot
    decide is a failure reported as undecided, never a pass, and a line it decides gets the
    definition's verdict; at the default scales every line is decided.  Besides the page's claim,
    two of larger constants (c = 4096, and tden = 64), where the interval of the relative term or
    of the term's root weighs more than that of the square root: each must be taken at its least
    favourable end."""
    runs = [("the page's claim", claims_ds(ctx),
             [(ln, want) for ln, want in
              boundary_lines(ctx, "sqrt_2", "fp:5:-8:1", ctx.n(60, 20), "undecided")
              + edge_lines("fp:5:-8:1", Q(1, 2 ** ctx.n(2, 5))) if want is not None])]
    for c, tden in ((4096, Q(1, 2)), (Q(25, 8), 64)):
        cl, bound = _scaled_claims(c, tden)
        # With tden = 64, every pair (x0, x1) with x1 not zero below 1/2: the term's root over
        # x0 alone.
        big = tden == 64
        runs.append(("c = %s, tden = %s" % (c, tden), cl,
                     [(ln, want) for ln, want in
                      edge_lines("fp:5:-8:1", Q(1, 2) if big else Q(1, 2 ** ctx.n(2, 4)), bound,
                                 every_pair=big) if want is not None]))
    first, cap = DS.FIRST_BITS, DS.MAX_BITS
    res = []
    total_true = 0
    for k in (1, 2, 4):
        undecided = undecided_true = 0
        for what, cl, cases in runs:
            DS.FIRST_BITS = DS.MAX_BITS = k
            try:
                sts = per_line(cl, [ln for ln, _ in cases])
            finally:
                DS.FIRST_BITS, DS.MAX_BITS = first, cap
            for (ln, want), st in zip(cases, sts):
                cnt = {name: n for e in st.entries for name, n in e.counts.items()}
                if cnt.get("%s at 2^-%d eta" % (DS.UNDECIDED, k)):
                    undecided += 1
                    undecided_true += want
                    expect(st.c["failed"] == 1, "an undecided line passed (%s): %s" % (what, ln))
                    why = " ".join(w for _l, w in st.examples["failure"])
                    expect(DS.UNDECIDED in why, "an undecided failure without its reason: %s"
                           % why)
                else:
                    expect((st.c["failed"] == 0) == want, "decided at 2^-%d eta against the "
                           "definition (%s): %s" % (k, what, ln))
        total_true += undecided_true
        res.append("%d at 2^-%d eta (%d within the bound)" % (undecided, k, undecided_true))
    expect(total_true > 0, "no undecided line within the bound: %s" % res)
    for what, cl, cases in runs:
        for (ln, want), st in zip(cases, per_line(cl, [ln for ln, _ in cases])):
            expect((st.c["failed"] == 0) == want, "default scales against the definition (%s): %s"
                   % (what, ln))
    return "%s lines; undecided %s" % ("+".join(str(len(r[2])) for r in runs), ", ".join(res))


def _hex(fmt, v):
    return F.to_hex(v, fmt.qmin)


@test
def ds_tden(ctx):
    """The term tden eta / |den| where it is the largest term of the bound (binary64): a quotient by
    2^-10 of a subnormal numerator, the square root of eta; worked out by hand."""
    c = claims_ds(ctx)
    b = F.parse_format("binary64")
    lines = []
    # div_2_1: x = 5 2^10 eta, a = 2^-10, v = 5 2^20 eta; the bound 3 u^2 |v| + eta + 2 eta 2^10
    # is 2049 eta and a little more (3 u^2 |v| = 15 2^-86 eta): an error of 2049 eta passes, of
    # 2050 fails.
    v = 5 << 20
    for kernel, ops in (("div_2_1", "%s 0x0p+0 0x1p-10" % _hex(b, 5 << 10)),
                        ("div_2_1_entry", "%s 0x0p+0 0x1p-10" % _hex(b, 5 << 10)),
                        ("div_2_2", "%s 0x0p+0 0x1p-10 0x0p+0" % _hex(b, 5 << 10)),
                        ("div_1_2", "%s 0x1p-10 0x0p+0" % _hex(b, 5 << 10))):
        for d, ok in ((0, True), (2049, True), (-2049, True), (2050, False), (-2050, False)):
            lines.append(("%s binary64 %s -> %s 0x0p+0" % (kernel, ops, _hex(b, v + d)), ok))
    # sqrt_2: x = eta, s = 2^-537 exactly, and the bound 25/8 u^2 s + eta/2 + (1/2) eta / 2^-537
    # is 2^-538 and a little more: 1.5 2^-537 passes, the next number fails.
    s = 1 << 537
    for z0, ok in ((s, True), (s + (s >> 1), True), (s - (s >> 1), True),
                   (s + (s >> 1) + (1 << 485), False), (s - (s >> 1) - (1 << 484), False)):
        lines.append(("sqrt_2 binary64 0x1p-1074 0x0p+0 -> %s 0x0p+0" % _hex(b, z0), ok))
    sts = per_line(c, [ln for ln, _ in lines])
    for (ln, ok), st in zip(lines, sts):
        expect((st.c["failed"] == 0) == ok, "%s: expected %s" % (ln, "pass" if ok else "a failure"))
    st = sts[-1]
    cnt = {name: n for e in st.entries for name, n in e.counts.items()}
    expect(cnt.get("decided at 2^-%d eta, exact square root" % DS.FIRST_BITS) == 1,
           "an exact square root decided at another scale: %s" % cnt)
    # The statistics (b) and (c) of the report: (|err| - c u^2 |v| - tden eta / |den|)/eta at most
    # t, (|err| - c u^2 |v| - t eta) |den| / eta at most tden; both near 1 and 2 here.
    s = judge([ln for ln, ok in lines if ok and ln.startswith("div_2_1 ")], c)
    (es,) = [e for st in s.keys.values() for e in st.entries if e.kind == "error"]
    bmax = Q(*es.b_max)
    cmax = Q(*es.maxima[DS.C_LABEL][0])
    expect(Q(99, 100) < bmax <= 1 and Q(199, 100) < cmax <= 2, "(b) %s, (c) %s" % (bmax, cmax))
    return "%d lines; div_2_1: (b) %.6f, (c) %.6f" % (len(lines), bmax, cmax)


@test
def ds_requirements(ctx):
    """A zero divisor and a radicand that is not positive are outside the cores' requirements
    (invalid); the square root in a format without format(roots) is out of scope, with the reason,
    and the generator refuses that format."""
    c = claims_ds(ctx)
    bad = ["div_2_2 binary64 0x1p+0 0x0p+0 0x0p+0 0x0p+0 -> nan nan",
           "div_2_2 binary64 0x1p+0 0x0p+0 -0x0p+0 0x0p+0 -> -inf 0x0p+0",
           "div_2_1 binary64 0x1p+0 0x0p+0 0x0p+0 -> inf 0x0p+0",
           "div_1_2 binary32 0x1p+0 0x0p+0 0x0p+0 -> inf 0x0p+0",
           "sqrt_2 binary64 -0x1p+0 0x0p+0 -> nan nan",
           "sqrt_2 binary64 0x0p+0 0x0p+0 -> 0x0p+0 0x0p+0",
           "sqrt_2 binary32 -0x1p-149 0x0p+0 -> nan nan"]
    for ln, st in zip(bad, per_line(c, bad)):
        expect(st.c["invalid"] == 1 and st.c["passed"] == 0, "accepted: %s" % ln)
    oos = ["sqrt_2 fp:5:-4:2 0x1p+0 0x0p+0 -> 0x1p+0 0x0p+0",
           "sqrt_2_full fp:5:-4:2 0x1p+0 0x0p+0 -> 0x1p+0 0x0p+0"]
    s = judge(oos, c)
    t = totals(s)
    expect(t["out_of_scope"] == 2 and t["judged"] == 0, "format without roots: %r" % t)
    reasons = {r for st in s.keys.values() for r in st.reasons}
    expect(reasons == {"out of scope: the format does not have roots (format(roots))"},
           "reasons %s" % reasons)
    for k in ("sqrt_2", "sqrt_2_full"):
        try:
            G.RandomGen(c.get(k), F.parse_format("fp:5:-4:2"), "s")
            raise AssertionError("gen made %s in a format without roots" % k)
        except G.GenError:
            pass
        try:
            G.ExhaustiveGen(c.get(k), F.parse_format("fp:5:-4:2"))
            raise AssertionError("gen enumerated %s in a format without roots" % k)
        except G.GenError:
            pass
    # A format with roots exactly (q_min = 2 - 2p) is in scope.
    s = judge(["sqrt_2 fp:5:-8:1 0x1p+0 0x0p+0 -> 0x1p+0 0x0p+0"], c)
    expect(totals(s)["passed"] == 1, "sqrt(1) in fp:5:-8:1")
    return "%d invalid lines, %d out of scope" % (len(bad), len(oos))


# The rows of the page's table (IEEE-like results), as (x0, y0) leading limbs and the expected
# leading limb of the result; the tails are +0 for a finite or infinite limb, NaN for a NaN.
DIV_ROWS = (
    ("finite nonzero / +-0", [("0x1p+0", "0x0p+0", "inf"), ("0x1p+0", "-0x0p+0", "-inf"),
                              ("-0x1.8p-3", "0x0p+0", "-inf"), ("-0x1p+0", "-0x0p+0", "inf")]),
    ("0 / 0", [("0x0p+0", "0x0p+0", "nan"), ("-0x0p+0", "0x0p+0", "nan"),
               ("0x0p+0", "-0x0p+0", "nan"), ("-0x0p+0", "-0x0p+0", "nan")]),
    ("inf / inf", [("inf", "inf", "nan"), ("-inf", "inf", "nan"), ("inf", "-inf", "nan")]),
    ("finite / inf", [("0x1p+0", "inf", "0x0p+0"), ("0x1p+0", "-inf", "-0x0p+0"),
                      ("-0x1.8p+3", "inf", "-0x0p+0"), ("-0x1.8p+3", "-inf", "0x0p+0"),
                      ("0x0p+0", "-inf", "-0x0p+0"), ("-0x0p+0", "-inf", "0x0p+0"),
                      ("-0x0p+0", "inf", "-0x0p+0")]),
    ("inf / finite", [("inf", "0x1.8p+1", "inf"), ("inf", "-0x1p-3", "-inf"),
                      ("-inf", "0x1p+0", "-inf"), ("-inf", "-0x0p+0", "inf"),
                      ("inf", "0x0p+0", "inf"), ("inf", "-0x0p+0", "-inf")]),
    ("a NaN operand", [("nan", "0x1p+0", "nan"), ("0x1p+0", "nan", "nan"), ("nan", "inf", "nan"),
                       ("inf", "nan", "nan"), ("nan", "nan", "nan"), ("-0x0p+0", "nan", "nan")]),
)
SQRT_ROWS = (
    ("sqrt(+-0)", [("0x0p+0", "0x0p+0"), ("-0x0p+0", "-0x0p+0")]),
    ("sqrt(negative)", [("-0x1p+0", "nan"), ("-0x1p-126", "nan")]),
    ("sqrt(-inf)", [("-inf", "nan")]),
    ("sqrt(+inf)", [("inf", "inf")]),
    ("sqrt(NaN)", [("nan", "nan")]),
)


def _operand(tok, limbs):
    if limbs == 1:
        return tok
    return tok + (" nan" if tok == "nan" else " 0x0p+0")


def _result(w0):
    return "nan nan" if w0 == "nan" else w0 + " 0x0p+0"


def _wrong(w0):
    """Results that are not the canonical form of w0, with the statement each fails."""
    if w0 == "nan":
        return [("nan 0x0p+0", "F1"), ("0x0p+0 0x0p+0", "F5"), ("inf 0x0p+0", "F5")]
    if w0 in ("inf", "-inf"):
        other = "-inf" if w0 == "inf" else "inf"
        return [(other + " 0x0p+0", "F5"), (w0 + " nan", "F1"), (w0 + " 0x1p-126", "F1"),
                ("nan nan", "F5")]
    other = "0x0p+0" if w0.startswith("-") else "-0x0p+0"
    return [(other + " 0x0p+0", "F5"), ("0x1p-126 0x0p+0", "F5"), ("nan nan", "F5")]


def special_lines():
    """[(line, row, expected result, [(wrong result, statement)])] for every full kernel."""
    out = []
    for kernel in FULL:
        ops = OPERANDS[kernel]
        for fname in ("binary64", "binary32"):
            if kernel == "sqrt_2_full":
                for row, cases in SQRT_ROWS:
                    for x0, w0 in cases:
                        out.append(("%s %s %s" % (kernel, fname, _operand(x0, 2)), row, w0))
                continue
            for row, cases in DIV_ROWS:
                for x0, y0, w0 in cases:
                    out.append(("%s %s %s %s" % (kernel, fname, _operand(x0, ops[0][1]),
                                                 _operand(y0, ops[1][1])), row, w0))
    return out


@test
def ds_special_values(ctx):
    """Every row of the page's table of IEEE-like results, on every full kernel, binary64 and
    binary32: the result of the table passes and is the reference runner's; every other result
    tried fails in the statement it is about; the row is counted."""
    c = claims_ds(ctx)
    rows = special_lines()
    req = [r for r, _row, _w in rows]
    got = py_run(req)
    expect(len(got) == len(req), "refrun completed %d of %d lines" % (len(got), len(req)))
    lines, wrong = [], []
    for (r, row, w0), done in zip(rows, got):
        want = _result(w0)
        expect(done.split(" -> ")[1] == want, "refrun: %s, the table: %s" % (done, want))
        lines.append(r + " -> " + want)
        for res, stmt in _wrong(w0):
            wrong.append((r + " -> " + res, stmt))
    s = judge(lines, c)
    expect(not s.failed() and totals(s)["judged"] == len(lines),
           "the table's results: %s" % failures_of(s)[:3])
    seen = {name for name in counts_of(s) if name.startswith("not ordinary: ")}
    want_rows = {"not ordinary: " + row for row, _ in DIV_ROWS + SQRT_ROWS}
    expect(seen == want_rows, "rows counted %s, want %s" % (sorted(seen), sorted(want_rows)))
    for (ln, stmt), st in zip(wrong, per_line(c, [w for w, _ in wrong])):
        cnt = {name: n for e in st.entries for name, n in e.counts.items()}
        expect(st.c["failed"] == 1 and cnt.get("failed " + stmt),
               "%s: expected a failure of %s, got %s" % (ln, stmt, cnt))
    # A zero second limb written -0 is no failure (the sign of a zero is not claimed), counted.
    s = judge(["sqrt_2_full binary64 -0x0p+0 0x0p+0 -> -0x0p+0 -0x0p+0",
               "div_2_2_full binary64 0x1p+0 0x0p+0 -inf 0x0p+0 -> -0x0p+0 -0x0p+0"], c)
    expect(not s.failed() and counts_of(s).get(DS.SIGN_W1) == 2, "a -0 second limb: %s"
           % failures_of(s))
    return "%d lines of the table, %d wrong results caught" % (len(lines), len(wrong))


@test
def ds_overflow(ctx):
    """F2, F3 and F4 of the full divisions on finite operands, by hand: an overflow beyond
    finite_when is the infinity of the exact quotient's sign; within it, in a format of the
    statements, an infinity fails F3, and in a format of no statement F3 is not claimed; a square
    root that is not finite fails F2; a finite result has the core's claims."""
    c = claims_ds(ctx)
    om = "0x1.fffffffffffffp+1023"
    cases = [
        # Omega / (1/2): beyond Omega, and |x| beyond 2^1023: (+inf, 0); the other sign fails F4.
        ("div_2_2_full binary64 %s 0x0p+0 0x1p-1 0x0p+0 -> inf 0x0p+0" % om, None),
        ("div_2_2_full binary64 %s 0x0p+0 0x1p-1 0x0p+0 -> -inf 0x0p+0" % om, "F4"),
        ("div_2_2_full binary64 %s 0x0p+0 -0x1p-1 0x0p+0 -> -inf 0x0p+0" % om, None),
        ("div_2_2_full binary64 %s 0x0p+0 0x1p-1 0x0p+0 -> nan nan" % om, "F4"),
        ("div_1_2_full binary64 %s 0x1p-1 0x0p+0 -> inf 0x0p+0" % om, None),
        ("div_2_1_full binary64 -%s 0x0p+0 0x1p-1 -> -inf 0x0p+0" % om, None),
        ("div_2_1_full_entry binary64 -%s 0x0p+0 -0x1p-1 -> inf 0x0p+0" % om, None),
        # |x| <= 2^1023 and |x/y| = 1.5 2^1024 beyond it: F3 does not apply.
        ("div_2_1_full binary64 0x1.8p+1022 0x0p+0 0x1p-2 -> inf 0x0p+0", None),
        # 1/1: every condition holds; an infinity fails F3.
        ("div_2_2_full binary64 0x1p+0 0x0p+0 0x1p+0 0x0p+0 -> inf 0x0p+0", "F3"),
        ("div_2_1_full binary32 0x1p+0 0x0p+0 0x1p+0 -> inf 0x0p+0", "F3"),
        # A zero quotient that is not finite fails F4 (and F3).
        ("div_2_2_full binary64 0x0p+0 0x0p+0 0x1p+0 0x0p+0 -> inf 0x0p+0", "F4"),
        # A finite result on ordinary operands has the core's claims (F2).
        ("div_2_2_full binary64 0x1p+0 0x0p+0 0x1.8p+1 0x0p+0 -> 0x1p-1 0x0p+0", "F2"),
        ("div_2_2_full binary64 0x1.8p+1 0x0p+0 0x1p+0 0x0p+0 -> 0x1.8p+1 0x1p-51", "F1"),
        ("sqrt_2_full binary64 0x1p+2 0x0p+0 -> 0x1p+1 0x0p+0", None),
        ("sqrt_2_full binary64 0x1p+2 0x0p+0 -> 0x1.0000000000001p+1 0x0p+0", "F2"),
        ("sqrt_2_full binary64 %s 0x0p+0 -> inf 0x0p+0" % om, "F2"),
        # fp:7:-7:0 has q_max = 0, a format of no statement: F3 is not claimed, F4 is judged.
        ("div_2_2_full fp:7:-7:0 0x1p+0 0x0p+0 0x1p+0 0x0p+0 -> inf 0x0p+0", None),
        ("div_2_2_full fp:7:-7:0 0x1p+0 0x0p+0 0x1p+0 0x0p+0 -> -inf 0x0p+0", "F4"),
    ]
    sts = per_line(c, [ln for ln, _ in cases])
    for (ln, stmt), st in zip(cases, sts):
        cnt = {name: n for e in st.entries for name, n in e.counts.items()}
        if stmt is None:
            expect(st.c["failed"] == 0, "%s: %s" % (ln, st.examples["failure"]))
        else:
            expect(st.c["failed"] == 1 and cnt.get("failed " + stmt),
                   "%s: expected a failure of %s, got %s" % (ln, stmt, cnt))
    cnt = {name: n for e in sts[-2].entries for name, n in e.counts.items()}
    expect(cnt.get(DS.F3_NOT_CLAIMED) == 1, "F3 in a format of no statement: %s" % cnt)
    return "%d lines" % len(cases)


def _brute_sqrt(br, x):
    """RN(sqrt(x)) from the sorted numbers of the format: the largest number whose square is at
    most x and the next, the midpoint's square against x, ties to the even significand."""
    vals = br.vals
    lo_i, hi_i = bisect.bisect_left(vals, 0), len(vals) - 1
    while lo_i < hi_i:
        mid = (lo_i + hi_i + 1) // 2
        if vals[mid] * vals[mid] <= x:
            lo_i = mid
        else:
            hi_i = mid - 1
    lo = vals[lo_i]
    if lo * lo == x or lo_i + 1 == len(vals):
        return lo
    hi = vals[lo_i + 1]
    m = (lo + hi) / 2
    if m * m != x:
        return lo if m * m > x else hi
    from .selftest import brute_even
    return lo if brute_even(lo, br.p, br.qmin) else hi


@test
def ds_rounding(ctx):
    """The reference runner's quotient and square root rounded to nearest against a walk over the
    sorted numbers of toy formats, and against the hardware in binary64."""
    n = 0
    for triple in ((3, -3, 3), (4, -6, 1), (5, -8, 1)):
        br = BruteRN(*triple)
        K = refrun.Kernels(refrun.Arith(triple))
        eta = Q(2) ** triple[1]
        vals = br.vals
        step = 1 if len(vals) < 150 else 3
        for a in vals[::step]:
            for b in vals[::step]:
                if b == 0:
                    continue
                want = br(a / b)
                got = K.ds_div(int(a / eta), int(b / eta))
                got = got if type(got) is float else Q(got) * eta
                expect(got == want, "%s: %s / %s gives %s, want %s" % (triple, a, b, got, want))
                n += 1
        for a in vals:
            if a > 0:
                got = Q(K.ds_sqrt(int(a / eta))) * eta
                expect(got == _brute_sqrt(br, a), "%s: sqrt(%s) gives %s" % (triple, a, got))
                n += 1
    K = refrun.Kernels(refrun.Arith((53, -1074, 971)))
    rnd = random.Random(7)
    eta = Q(2) ** -1074
    for _ in range(ctx.n(20000, 4000)):
        # Significands in [1/2, 1) and exponents over the whole range, subnormals included; a
        # quotient beyond Omega is an infinity (Python's float division gives it too).
        a = math.ldexp(rnd.random() / 2 + 0.5, rnd.randint(-1073, 1024)) * rnd.choice((1, -1))
        b = math.ldexp(rnd.random() / 2 + 0.5, rnd.randint(-1073, 1024)) * rnd.choice((1, -1))
        if b == 0:
            continue
        ia, ib = int(Q(a) / eta), int(Q(b) / eta)
        hw = a / b
        got = K.ds_div(ia, ib)
        got = got if type(got) is float else float(Q(got) * eta)
        expect(got == hw, "binary64: %r / %r gives %r, hardware %r" % (a, b, got, hw))
        if a > 0:
            got = float(Q(K.ds_sqrt(ia)) * eta)
            expect(got == math.sqrt(a), "binary64: sqrt(%r)" % a)
        n += 1
    return "%d quotients and square roots" % n


def _expect_clean(s, what):
    t = totals(s)
    expect(t["failed"] == 0 and t["invalid"] == 0 and not s.stream_errors,
           "%s: %r %s" % (what, t, failures_of(s)[:2]))
    expect(t["judged"] > 0, "%s: nothing judged" % what)
    return t


@test
def ds_random_streams(ctx):
    """The correct reference runner on random streams of every stratum of every kernel, binary64,
    binary32 and a toy format of the statements: no failure, no invalid case, every stratum met;
    the full kernels count every row of the table in the special stratum, and the threshold
    stratum lies on both sides of finite_when."""
    c = claims_ds(ctx)
    n = 0
    for kernel in KERNELS:
        sh = GD.ShapeDs(c.get(kernel))
        for fname in ("binary64", "binary32", TOY[kernel]):
            lines = stream(ctx, kernel, fname, ctx.n(1500, 300))
            s = judge(py_run(lines), c)
            t = _expect_clean(s, "%s %s" % (kernel, fname))
            expect(t["suspicious"] == 0, "%s %s: suspicious %r" % (kernel, fname, t))
            tags = {k[2] for k in s.keys}
            expect(tags == set(sh.strata), "%s %s: strata %s" % (kernel, fname, sorted(tags)))
            n += t["cases"]
        if kernel in FULL:
            fname = "binary64"
            s = judge(py_run(stream(ctx, kernel, fname, ctx.n(600, 250), ["special"])), c)
            _expect_clean(s, "%s special" % kernel)
            rows = DIV_ROWS if sh.kind == "div" else SQRT_ROWS
            seen = {name[len("not ordinary: "):] for name in counts_of(s)
                    if name.startswith("not ordinary: ")}
            expect(seen == {r for r, _ in rows}, "%s: special rows %s" % (kernel, sorted(seen)))
            if sh.kind == "div":
                s = judge(py_run(stream(ctx, kernel, fname, ctx.n(400, 200), ["threshold"])), c)
                _expect_clean(s, "%s threshold" % kernel)
                cnt = counts_of(s)
                inside = cnt.get(DS.F3_APPLIES, 0)
                ordinary = cnt.get(DS.ORDINARY["div"], 0)
                expect(0 < inside < ordinary, "%s threshold: %d of %d within finite_when"
                       % (kernel, inside, ordinary))
    # The targeted strata: tiny operands below 2^(q_min + 2p), subnormal divisors.
    for kernel, stratum in (("div_2_2", "tiny"), ("div_2_1", "tiny"), ("sqrt_2", "tiny"),
                            ("div_2_2", "subdiv"), ("div_1_2", "subdiv"), ("div_2_1", "subdiv")):
        fmt = F.parse_format("binary64")
        for ln in requests(stream(ctx, kernel, "binary64", 200, [stratum])):
            ops, _ = operand_values(fmt, kernel, ln)
            if stratum == "tiny":
                num = sum(ops["x"] if "x" in ops else ops["a"])
                expect(abs(num) < Q(2) ** (fmt.qmin + 2 * fmt.p), "tiny: %s" % ln)
            else:
                d0 = (ops["y"] if "y" in ops else ops["a"])[0]
                expect(0 < abs(d0) < Q(2) ** fmt.emin_normal, "subdiv: %s" % ln)
    return "%d cases" % n


def _brute_pairs(br):
    return [(a, b) for a in br.vals for b in br.vals
            if br(a + b) == a and (a != 0 or b == 0)]


@test
def ds_exhaustive(ctx):
    """Every case of small formats: the enumerations against brute-force counts (the full kernels
    with -0 and the infinities and NaN of each operand), and the correct reference runner on every
    one of them, every row of the table met."""
    c = claims_ds(ctx)
    out = []
    br = BruteRN(4, -6, 1)
    pairs = _brute_pairs(br)
    nums = br.vals
    f = F.parse_format("fp:4:-6:1")
    want = {"div_2_1": len(pairs) * (len(nums) - 1),
            "div_2_1_full": (len(pairs) + 4) * (len(nums) + 4)}
    br5 = BruteRN(5, -8, 1)
    pairs5 = _brute_pairs(br5)
    f5 = F.parse_format("fp:5:-8:1")
    want5 = {"sqrt_2": sum(1 for a, b in pairs5 if a + b > 0), "sqrt_2_full": len(pairs5) + 4}
    for kernel, fmt, total in (("div_2_1", f, want["div_2_1"]),
                               ("div_2_1_full", f, want["div_2_1_full"]),
                               ("sqrt_2", f5, want5["sqrt_2"]),
                               ("sqrt_2_full", f5, want5["sqrt_2_full"])):
        g = G.ExhaustiveGen(c.get(kernel), fmt)
        expect(g.total == total, "%s %s: %d enumerated, %d by brute force"
               % (kernel, fmt.name, g.total, total))
        if ctx.quick and kernel.startswith("div"):
            continue
        lines = list(g.lines(0, g.total))
        reqs = requests(lines)
        expect(len(set(reqs)) == total, "%s: duplicate or missing lines" % kernel)
        if kernel.endswith("_full"):
            expect(any(" -0x0p+0 " in r + " " for r in reqs), "%s: no -0 operand" % kernel)
        s = judge(py_run(lines), c)
        _expect_clean(s, "%s %s" % (kernel, fmt.name))
        if kernel.endswith("_full"):
            seen = {name for name in counts_of(s) if name.startswith("not ordinary: ")}
            rows = DIV_ROWS if kernel.startswith("div") else SQRT_ROWS
            expect(seen == {"not ordinary: " + r for r, _ in rows}, "%s rows %s"
                   % (kernel, sorted(seen)))
        out.append("%s %s %d" % (kernel, fmt.name, total))
    # The divisions of two pairs, at precision 7, on a restricted domain.
    for kernel, restrict in (("div_2_2", ["x.in=0x1p+0/-0x1.04p+0", "y.in=0x1.7cp+0/-0x1.fcp+0"]),
                             ("div_1_2", ["a.lead=-1:0", "y.in=0x1p+0/-0x1.7cp+0"]),
                             ("div_2_2_full", ["x.in=0x0p+0/0x1p+0",
                                               "y.in=0x0p+0/-0x1.04p+0"]),
                             ("div_1_2_full", ["a.in=0x0p+0/-0x1.fcp+0", "y.lead=0:0"])):
        if ctx.quick and kernel.endswith("_full"):
            continue
        g = G.ExhaustiveGen(c.get(kernel), F.parse_format("fp:7:-12:1"), restrict)
        s = judge(py_run(g.lines(0, g.total)), c)
        _expect_clean(s, "%s fp:7:-12:1 %s" % (kernel, restrict))
        out.append("%s fp:7:-12:1 %d" % (kernel, g.total))
    return "; ".join(out)


# The planted faults: (variant, kernels it changes, the label part of the entry that must fail,
# strata). Every other kernel must pass under it.
PLANTED = (
    ("div22-drop-tail", ("div_2_2", "div_1_2", "div_2_2_full", "div_1_2_full"), None),
    ("div21-drop-x1", ("div_2_1", "div_2_1_entry", "div_2_1_full", "div_2_1_full_entry"), None),
    ("sqrt-drop-correction", ("sqrt_2", "sqrt_2_full"), None),
    ("div-tl-flush", ("div_2_2", "div_2_1", "div_2_1_entry", "div_1_2", "div_2_2_full",
                      "div_2_1_full", "div_2_1_full_entry", "div_1_2_full"),
     ["tiny", "underflow", "subdiv"]),
    ("full-div-zero-sign", ("div_2_2_full", "div_2_1_full", "div_2_1_full_entry",
                            "div_1_2_full"), ["special", "nonfinite"]),
    ("full-div-zero-nan", ("div_2_2_full", "div_2_1_full", "div_2_1_full_entry",
                           "div_1_2_full"), ["special", "nonfinite"]),
    ("full-sqrt-zero-sign", ("sqrt_2_full",), ["special"]),
    ("full-no-fixup", FULL, ["special", "nonfinite"]),
    ("full-overflow-sign", ("div_2_2_full", "div_2_1_full", "div_2_1_full_entry",
                            "div_1_2_full"), ["edge", "overflow"]),
    ("full-nan-to-zero", FULL, ["special", "nonfinite"]),
)
STATEMENT = {"div22-drop-tail": "F2", "div21-drop-x1": "F2", "sqrt-drop-correction": "F2",
             "div-tl-flush": "F2", "full-div-zero-sign": "F5", "full-div-zero-nan": "F5",
             "full-sqrt-zero-sign": "F5", "full-no-fixup": None, "full-overflow-sign": "F4",
             "full-nan-to-zero": "F5"}


@test
def ds_planted(ctx):
    """Each planted fault caught in every kernel it changes (a full kernel in the statement it is
    about), binary64 and binary32, and in no kernel it does not change."""
    c = claims_ds(ctx)
    expect(set(RD.VARIANTS) <= {v for v, _k, _s in PLANTED}, "planted faults without a test: %s"
           % sorted(set(RD.VARIANTS) - {v for v, _k, _s in PLANTED}))
    res = []
    for variant, kernels, strata in PLANTED:
        caught = 0
        for kernel in KERNELS:
            for fname in (("binary64", "binary32") if kernel in kernels else ("binary64",)):
                lines = stream(ctx, kernel, fname, ctx.n(1200, 400), strata if kernel in kernels
                               else None, seed="planted")
                s = judge(py_run(lines, variant), c)
                t = totals(s)
                if kernel not in kernels:
                    expect(t["failed"] == 0, "%s flagged on %s, which it does not change: %s"
                           % (variant, kernel, failures_of(s)[:1]))
                    continue
                expect(t["failed"] > 0, "%s not caught on %s %s" % (variant, kernel, fname))
                stmt = STATEMENT[variant]
                if kernel in FULL and stmt is not None:
                    cnt = counts_of(s)
                    expect(cnt.get("failed " + stmt), "%s on %s %s: not in %s: %s"
                           % (variant, kernel, fname, stmt, cnt))
                caught += t["failed"]
        res.append("%s %d" % (variant, caught))
    return "; ".join(res)
