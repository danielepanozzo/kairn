"""The division and the square root of two limbs (docs/developer/design/divsqrt.md): what their
claims add to the vocabulary, read here for claims.py, and how they are judged, for check.py (the
cores, of the finite domain) and extended.py (the full kernels, `extends` with lead div or sqrt).

The vocabulary (architecture.md, "Claims"; gen/README.md, the JSON shape):

- a value EXPR/NAME, a quotient by the input NAME (EXPR without / and sqrt), or sqrt(NAME);
- the requirements nonzero(NAME) and positive(NAME), of the finite domain (a full kernel takes a
  zero divisor or a negative radicand, which F5 judges), and format(roots), q_min <= 2 - 2p
  (check.format_has);
- the error entry's fields tden and den, the term tden eta / |den| of the bound: den is the leading
  limb of the divisor (NAME0 of a pair, NAME of one limb) or sqrt( ) of the radicand's; each
  instance then has abs_den = tden eta besides rel and abs (claims.Kernel.bound_den);
- `extends` with lead div or sqrt, the variant of F2 and F5 of milestone1.md for a quotient and a
  square root, and conditions of finite_when over a quotient, |EXPR/NAME| <= 2^(qmax + p + E).

A kernel whose value is a quotient or a square root has normalized and error entries (form R, no
condition) in the finite domain and one extends entry in the extended one: anything else is a
claims error, since nothing else of it would be judged.

Judging, with integers only.  Every value below is in units of eta = 2^q_min (fixed values, as in
fmt.py).  A quotient is rational: the claim |Z - V| <= rel |V| + T + B/|Y0| (T = t, B = tden eta
2^(-2 q_min), Y0 the divisor's leading limb) is multiplied by the denominators and compared exactly.
A square root is not: with S = sqrt(M) the value and R = sqrt(M0) the square root of the leading
limb (M and M0 the radicand and its leading limb times 2^(-q_min), integers), the claim
|Z - S| <= rel S + T + B/R is decided from integer square roots at the scale 2^-k:
a = isqrt(M 4^k), so a <= 2^k S <= a + 1 (= a when M 4^k is a square), and b likewise for R.  It
holds if max(|Z - s_lo|, |Z - s_hi|) <= rel s_lo + T + B/r_hi, and fails if the distance from Z to
[s_lo, s_hi] is above rel s_hi + T + B/r_lo; otherwise k is doubled, from FIRST_BITS up to MAX_BITS,
and a claim still undecided there is a failure of its own ("undecided"), never a pass
(divsqrt.md, "Judging the claims").  Exact square roots (both M and M0 squares) are decided at the
first scale.

The statistics of an error entry with tden (check.report): (a) |err|/(u^k |v|) by
D = floor(log2(u^k |v| min(1, |den|)/eta)), the distance from the range where the two eta terms
matter, so that D >= p is where they are below 2^-p of u^k |v|; (b) the largest
(|err| - c u^k |v| - tden eta/|den|)/eta, which is at most t; (c) the largest
(|err| - c u^k |v| - t eta) |den|/eta, which is at most tden.  A square root's are taken at the
scale that decided it: upper bounds of the exact ones, within 2^-k eta.
"""

import re
from fractions import Fraction

from . import expr as X
from . import fmt as F
from .claims import ClaimsError, parse_fraction

INF, NINF, NAN = F.POS_INF, F.NEG_INF, F.NAN

# The scales of the square root's judge: 2^-k eta, k = FIRST_BITS, doubled while undecided, up to
# MAX_BITS (a case still undecided there is a failure).
FIRST_BITS = 32
MAX_BITS = 1 << 14

LEADS = ("div", "sqrt")
REQUIREMENTS = ("nonzero", "positive")
_NAME = r"[A-Za-z_][A-Za-z0-9_]*"
_UNARY_RE = re.compile(r"\s*(nonzero|positive)\(\s*(%s)\s*\)\s*\Z" % _NAME)
_DEN_RE = re.compile(r"\s*(?:sqrt\s*\(\s*(%s)\s*\)|(%s))\s*\Z" % (_NAME, _NAME))

# The counts of the judge of extends with lead div or sqrt (besides the classes of extended.py).
ORDINARY = {"div": "ordinary: finite operands, divisor nonzero",
            "sqrt": "ordinary: finite positive radicand"}
F3_APPLIES = "F3 applies: finite operands, every finite_when condition holds"
F3_NOT_CLAIMED = ("finite_when holds in a format of no statement: F3 not claimed (architecture.md, "
                  "\"Number formats\")")
SQRT_NOT_CLAIMED = ("a square root that is not finite in a format of no statement: not claimed "
                    "(architecture.md, \"Number formats\")")
UNDECIDED = "undecided"
SIGN_W1 = "w1 written -0 (the sign of a zero is not claimed)"


# ---------------------------------------------------------------------------
# Reading (claims.py calls these)

class Form:
    """The value of a kernel of division or square root: kind div, num the tree of the
    numerator and den the name of the divisor; or kind sqrt, rad the name of the radicand."""

    def __init__(self, kind, num=None, den=None, rad=None):
        self.kind = kind
        self.num = num
        self.den = den
        self.rad = rad


def _plain(tree):
    return not X.uses(tree, "/") and not X.uses(tree, "sqrt")


def read_value(kernel):
    """The Form of the kernel's value, or None when it has neither / nor sqrt( )."""
    t = kernel.value_tree
    if _plain(t):
        return None
    if t[0] == "/" and t[2][0] == "name" and _plain(t[1]):
        return Form("div", num=t[1], den=t[2][1])
    if t[0] == "sqrt" and t[1][0] == "name":
        return Form("sqrt", rad=t[1][1])
    raise ClaimsError("%s: value %r: a value with / or sqrt( ) is EXPR/NAME (EXPR without / and "
                      "sqrt) or sqrt(NAME)" % (kernel.name, kernel.value_text))


def read_requirement(kernel, r, limbs):
    """nonzero(NAME) or positive(NAME): True when r is one, after reading it."""
    m = _UNARY_RE.match(r)
    if not m or m.group(2) not in kernel.input_names or m.group(2) in kernel.masks:
        return False
    if kernel.extended:
        raise ClaimsError("%s: requirement %r: nonzero() and positive() are read in the finite "
                          "domain (a full kernel takes every operand, F5)" % (kernel.name, r))
    if (m.group(1), m.group(2)) in kernel.requires:
        raise ClaimsError("%s: requirement %r is listed twice" % (kernel.name, r))
    kernel.requires.append((m.group(1), m.group(2)))
    return True


def finish_kernel(kernel):
    """The requirements of a kernel of division or square root, once read."""
    f = kernel.divsqrt
    kinds = {r[0] for r in kernel.requires}
    if f is None:
        if kinds & set(REQUIREMENTS):
            raise ClaimsError("%s: nonzero() and positive() are read for a value that is a quotient "
                              "or a square root" % kernel.name)
        return
    allowed = {"canonical"} if kernel.extended else {"normalized", "nonzero", "positive"}
    bad = sorted(kinds - allowed)
    if bad:
        raise ClaimsError("%s: a quotient or a square root takes the requirements %s, not %s()"
                          % (kernel.name, ", ".join("%s()" % a for a in sorted(allowed)), bad[0]))
    limbs = dict(kernel.inputs)
    op, req = (f.den, "nonzero") if f.kind == "div" else (f.rad, "positive")
    if not kernel.extended and (req, op) not in kernel.requires:
        raise ClaimsError("%s: the %s %s needs %s(%s)" % (
            kernel.name, "divisor" if f.kind == "div" else "radicand", op, req, op))
    for n, l in kernel.inputs:
        if l > 2 or n in kernel.masks:
            raise ClaimsError("%s: a quotient or a square root takes operands of one or two limbs"
                              % kernel.name)
        need = "canonical" if kernel.extended else "normalized"
        if l == 2 and (need, n) not in kernel.requires:
            raise ClaimsError("%s: the 2-limb operand %s needs %s(%s)" % (kernel.name, n, need, n))
    if f.kind == "div" and limbs[f.den] not in (1, 2):
        raise ClaimsError("%s: the divisor %s has %d limbs" % (kernel.name, f.den, limbs[f.den]))


def read_error(entry, kernel, raw, where):
    """The fields tden and den of an error entry: entry.tden (a Fraction, or None without the
    term), entry.den (input, limb, sqrt) and entry.den_text."""
    entry.tden = None
    entry.den = None
    entry.den_text = None
    f = getattr(kernel, "divsqrt", None)
    if f is not None:
        if entry.form != "R":
            raise ClaimsError("%s: the error of a quotient or a square root is of form R" % where)
        if entry.when is not None or entry.exact_when is not None or "exact_flag" in raw:
            raise ClaimsError("%s: the error of a quotient or a square root has no condition"
                              % where)
    has = [n for n in ("tden", "den") if n in raw]
    if not has:
        return
    if f is None:
        raise ClaimsError("%s: tden and den are read for a value that is a quotient or a square "
                          "root" % where)
    if len(has) != 2:
        raise ClaimsError("%s: tden and den come together" % where)
    entry.tden = parse_fraction(raw["tden"], where + " tden")
    if entry.tden < 0:
        raise ClaimsError("%s: tden is negative" % where)
    text = raw["den"]
    m = _DEN_RE.match(text) if isinstance(text, str) else None
    if m is None:
        raise ClaimsError("%s: den must be LIMB or sqrt(LIMB), got %r" % (where, text))
    root = m.group(1) is not None
    limb = m.group(1) or m.group(2)
    limbs = dict(kernel.inputs)
    found = []
    for n, l in kernel.inputs:
        if l == 1 and limb == n:
            found.append((n, 0))
        for i in range(l if l > 1 else 0):
            if limb == "%s%d" % (n, i):
                found.append((n, i))
    if len(found) != 1:
        raise ClaimsError("%s: den %r does not name one limb of an input" % (where, text))
    n, i = found[0]
    want = f.den if f.kind == "div" else f.rad
    if n != want or i != 0 or root != (f.kind == "sqrt"):
        raise ClaimsError("%s: den %r: the term is over the leading limb of the %s, %s" % (
            where, text, "divisor" if f.kind == "div" else "radicand",
            ("%s0" % want if limbs[want] > 1 else want) if f.kind == "div"
            else "sqrt(%s)" % ("%s0" % want if limbs[want] > 1 else want)))
    entry.den = (n, i, root)
    entry.den_text = text.strip()


def finish_entries(kernel):
    """The kinds a kernel of division or square root may have."""
    f = kernel.divsqrt
    if f is None:
        return
    allowed = ("extends",) if kernel.extended else ("normalized", "error")
    for e in kernel.ensures:
        if e.kind not in allowed:
            raise ClaimsError("%s: ensures entry %d (%s): a quotient or a square root has %s "
                              "entries only" % (kernel.name, e.index, e.kind, " and ".join(allowed)))


def read_extends(entry, kernel, where):
    """extends with lead div or sqrt: the value is the lead of the operands, in order; sets
    entry.lead_ops, the operands of lead (the dividend and the divisor, or the one radicand), as
    claims.Entry does for the other leads."""
    f = kernel.divsqrt
    ops = [n for n in kernel.input_names if n not in kernel.masks]
    if entry.lead == "div":
        if (f is None or f.kind != "div" or len(ops) != 2 or f.num != ("name", ops[0])
                or f.den != ops[1]):
            raise ClaimsError("%s: value %r is not div of the operands %s" % (
                where, kernel.value_text, ", ".join(ops)))
    else:
        if f is None or f.kind != "sqrt" or ops != [f.rad]:
            raise ClaimsError("%s: value %r is not sqrt of the operand %s" % (
                where, kernel.value_text, ", ".join(ops)))
        if entry.finite_when:
            raise ClaimsError("%s: lead sqrt has no finite_when (the square root of a finite "
                              "positive number is finite)" % where)
    entry.lead_ops = ops


def check_condition(kernel, tree, where):
    """A condition of finite_when of a kernel of division: EXPR, or EXPR/NAME with NAME the
    divisor (EXPR without / and sqrt)."""
    f = kernel.divsqrt
    if _plain(tree):
        return
    if (f is not None and f.kind == "div" and tree[0] == "/" and tree[2] == ("name", f.den)
            and _plain(tree[1])):
        return
    raise ClaimsError("%s: %s: a condition with / is EXPR/%s, EXPR without / and sqrt"
                      % (kernel.name, where, f.den if f is not None and f.kind == "div" else "NAME"))


def core_requires(kernel):
    """The requirements a core of extends has besides the full kernel's (normalized for
    canonical): nonzero of the divisor, positive of the radicand."""
    f = kernel.divsqrt
    if f is None or not kernel.extended:
        return set()
    return {("nonzero", f.den)} if f.kind == "div" else {("positive", f.rad)}


def same_value(a, b):
    """The values of kernels a and b (a quotient or a square root) are the same, inputs matched
    by position."""
    fa, fb = a.divsqrt, b.divsqrt
    if fa is None or fb is None or fa.kind != fb.kind:
        return False
    pos = {n: i for i, n in enumerate(b.input_names)}
    ren = {n: a.input_names[pos[n]] for n in b.input_names}

    def rename(t):
        if t[0] == "name":
            return ("name", ren[t[1]])
        return (t[0],) + tuple(rename(s) for s in t[1:])
    return rename(b.value_tree) == a.value_tree


# ---------------------------------------------------------------------------
# Integers

def flog2(n, d):
    """floor(log2(n/d)) for positive integers."""
    e = n.bit_length() - d.bit_length()
    if (n << max(-e, 0)) < (d << max(e, 0)):
        e -= 1
    return e


def isqrt_interval(m, k):
    """(a, ah): a = floor(2^k sqrt(m)), ah = a when 2^k sqrt(m) is an integer, else a + 1."""
    import math
    v = m << (2 * k)
    a = math.isqrt(v)
    return a, a if a * a == v else a + 1


def isqrt_root(m):
    """The square root of m when it is an integer, else None."""
    import math
    a = math.isqrt(m)
    return a if a * a == m else None


# ---------------------------------------------------------------------------
# Judging (check.py and extended.py call these)

class DsPlan:
    """What the judge of a quotient or a square root needs about one (kernel, format)."""

    def __init__(self, pl):
        k = pl.kernel
        f = k.divsqrt
        fmt = pl.fmt
        self.kind = f.kind
        self.q = fmt.qmin
        if f.kind == "div":
            src, self.sN = X.compile_tree(f.num, pl._leaf)
            self.num = X.make_function(["x"], src)
            self.dslice = pl.in_slices[f.den]
            self.dlead = self.dslice[0]
            # The quotient in units of eta is N 2^e1 / D, D the divisor at scale q.
            self.e1 = self.sN - 2 * self.q
        else:
            self.rslice = pl.in_slices[f.rad]
            self.rlead = self.rslice[0]
        q4 = fmt.omega
        self.q4 = q4

    def entry(self, kernel, fmt, e, c):
        """The constants of an error entry in a format: rel = rn/rd, T = t = tn/td (abs in units of
        eta, from check.py), B = bn/bd = abs_den 2^(-2 q_min) (0 without the term), and their
        products."""
        ad = kernel.bound_den(fmt, e)
        q = fmt.qmin
        B = ad * (Fraction(1 << (-2 * q)) if q < 0 else Fraction(1, 1 << (2 * q)))
        rn, rd = c["rel_n"], c["rel_d"]
        tn, td = c["abs_n"], c["abs_d"]
        bn, bd = B.numerator, B.denominator
        c.update(ds=True, bn=bn, bd=bd, cL=rd * td * bd, cR=rn * td * bd, cT=tn * rd * bd,
                 cB=bn * rd * td, kp=e.k * fmt.p)

    # -- the exact value ------------------------------------------------------------------------
    def quotient(self, x):
        """(N, D, e1): the quotient is N 2^e1 / D in units of eta (D != 0 on valid operands)."""
        lo, hi = self.dslice
        return self.num(x), sum(x[lo:hi]), self.e1

    def radicand(self, x):
        """(M, M0): the square root is sqrt(M) in units of eta, the den term's root sqrt(M0)."""
        lo, hi = self.rslice
        sh = -self.q
        return sum(x[lo:hi]) << sh, x[self.rlead] << sh

    def small(self, x):
        """|value| < Omega/4 (with the operands, the test of the suspicious cases)."""
        q4 = self.q4
        if self.kind == "div":
            N, D, e1 = self.quotient(x)
            if D == 0:
                return False
            a = 4 * abs(N)
            return ((a << e1) if e1 >= 0 else a) < (q4 * abs(D) << (-e1 if e1 < 0 else 0))
        M, _ = self.radicand(x)
        return M >= 0 and 16 * M < q4 * q4

    def ratio_value(self, x, T):
        """|value| / 2^T as a fraction (a quotient's; T the exponent of 2^(qmax + p))."""
        N, D, e1 = self.quotient(x)
        k = e1 + self.q - T            # |N| 2^(e1 + q) / |D| is the absolute value
        a, d = abs(N), abs(D)
        return (a << k, d) if k >= 0 else (a, d << -k)

    # -- the error ------------------------------------------------------------------------------
    def error(self, e, es, x, O, line, rec):
        """The reason the error entry fails on output value O (units of eta), or None; the
        statistics in es (rec records an extreme with its line)."""
        if self.kind == "div":
            return self._error_div(e, es, x, O, line, rec)
        return self._error_sqrt(e, es, x, O, line, rec)

    def _error_div(self, e, es, x, O, line, rec):
        N, D, e1 = self.quotient(x)
        Y0 = abs(x[self.dlead])
        m = min(e1, 0)
        E = abs(((O * D) << -m) - (N << (e1 - m)))
        Nn = abs(N) << (e1 - m)
        aD = abs(D)
        lhs = E * Y0 * e["cL"]
        rhs = e["cR"] * Nn * Y0 + ((e["cT"] * aD * Y0 + e["cB"] * aD) << -m)
        rec("ratio", (lhs, rhs))
        kp = e["kp"]
        q = self.q
        rn, rd = e["rel_n"], e["rel_d"]
        if Nn:
            # (a): |err| / (u^k |v|), keyed by floor(log2(u^k |v| min(1, |den|) / eta)).
            if q < 0 and Y0 < (1 << -q):
                key = flog2(Nn * Y0, aD) + m - kp + q
            else:
                key = flog2(Nn, aD) + m - kp
            rec("profile", (key, (E << kp, Nn)))
        lin = E * rd - rn * Nn
        bn, bd = e["bn"], e["bd"]
        tn, td = e["abs_n"], e["abs_d"]
        # (b): (|err| - rel |v| - B/|Y0|), units of eta.
        rec("b", ((lin * bd * Y0) - ((bn * rd * aD) << -m), (rd * bd * aD * Y0) << -m))
        # (c): (|err| - rel |v| - t eta) |den| / eta.
        cn = ((lin * td) - ((tn * rd * aD) << -m)) * Y0
        cd = (rd * td * aD) << -m
        rec("c", (cn << q, cd) if q >= 0 else (cn, cd << -q))
        if lhs > rhs:
            return "error above bound (%s)" % es.label
        return None

    def _error_sqrt(self, e, es, x, O, line, rec):
        M, M0 = self.radicand(x)
        cL, cR, cT, cB = e["cL"], e["cR"], e["cT"], e["cB"]
        k = FIRST_BITS
        while True:
            a, ah = isqrt_interval(M, k)
            b, bh = isqrt_interval(M0, k)
            Zk = O << k
            maxd = max(abs(Zk - a), abs(Zk - ah))
            lhs = maxd * bh * cL
            rhs = cR * a * bh + ((cT * bh) << k) + (cB << (2 * k))
            if lhs <= rhs:
                verdict = True
                break
            dist = max(a - Zk, Zk - ah, 0)
            lhs2 = dist * b * cL
            rhs2 = cR * ah * b + ((cT * b) << k) + (cB << (2 * k))
            if lhs2 > rhs2:
                verdict = False
                break
            if k >= MAX_BITS:
                es.count("%s at 2^-%d eta" % (UNDECIDED, k))
                return ("error %s at the scale 2^-%d eta: within the bound for some values of the "
                        "interval of the square root and beyond it for others (%s)"
                        % (UNDECIDED, k, es.label))
            k *= 2
        es.count("decided at 2^-%d eta%s" % (k, ", exact square root" if a == ah else ""))
        rec("ratio", (lhs, rhs) if verdict else (lhs2, rhs2))
        kp = e["kp"]
        q = self.q
        rn, rd = e["rel_n"], e["rel_d"]
        if a:
            if bh < (1 << (k - q)):
                key = flog2(a * bh, 1) - 2 * k + q - kp
            else:
                key = flog2(a, 1) - k - kp
            rec("profile", (key, (maxd << kp, a)))
        lin = maxd * rd - rn * a
        bn, bd = e["bn"], e["bd"]
        tn, td = e["abs_n"], e["abs_d"]
        rec("b", (lin * bd * bh - ((bn * rd) << (2 * k)), (rd * bd * bh) << k))
        cn = (lin * td - ((tn * rd) << k)) * bh
        cd = (rd * td) << (2 * k)
        rec("c", (cn << q, cd) if q >= 0 else (cn, cd << -q))
        if not verdict:
            return "error above bound (%s)" % es.label
        return None


def plan_entry(pl, e, c):
    """The constants of an error entry of a quotient or a square root (Plan.__init__)."""
    pl.ds.entry(pl.kernel, pl.fmt, e, c)


B_LABEL = "(b) largest (|err| - c u^k |v| - tden eta/|den|)/eta (at most t)"
C_LABEL = "(c) (|err| - c u^k |v| - t eta) |den|/eta (at most tden)"


_C = []


def _recorder(es, line):
    if not _C:
        from . import check
        _C.append(check)
    C = _C[0]

    def rec(what, r):
        if what == "ratio":
            num, den = r
            ratio = (num, den) if den else ((0, 1) if num == 0 else (1, 0))
            if es.max_ratio is None or C._gt(ratio, es.max_ratio):
                es.max_ratio, es.max_ratio_case = C._reduce(*ratio), C._case(line)
        elif what == "profile":
            dd, a = r
            cur = es.profile.get(dd)
            if cur is None or C._gt(a, cur[0]):
                es.profile[dd] = (C._reduce(*a), C._case(line))
        elif what == "b":
            if es.b_max is None or C._gt(r, es.b_max):
                es.b_max, es.b_case = C._reduce(*r), C._case(line)
        else:
            es.track_max(C_LABEL, r, line)
    return rec


def judge(ck, pl, ents, x, z, line):
    """The reasons of the failures of every entry (normalized, error) of a quotient or a square
    root on finite operands that satisfy the requirements and finite outputs that are numbers of
    the format, with the statistics in ents.  F2 of extends applies it to the core."""
    fmt = pl.fmt
    reasons = []
    for i, e in enumerate(pl.entries):
        es = ents[i]
        zz = []
        for lo, hi in e["ranges"]:
            zz.extend(z[lo:hi])
        es.applicable += 1
        if e["kind"] == "normalized":
            if not F.normalized_limbs(fmt, zz):
                es.failures += 1
                reasons.append("not normalized")
            continue
        why = pl.ds.error(e, es, x, sum(zz), line, _recorder(es, line))
        if why:
            es.failures += 1
            reasons.append(why)
    return reasons


def verdict(ck, pl, ents, x, z, line):
    """check.Checker.verdict for a quotient or a square root: ("fail", why) for an output that is
    not a number of the format, ("nonfinite", lead, beyond, small) for a non-finite output, or
    ("judged", reasons)."""
    fmt = pl.fmt
    if any(type(v) is not int for v in z):
        if any(v == F.OUTSIDE for v in z):
            return ("fail", "output limb not a number of the format")
        lead = type(z[pl.lead]) is not int
        q4 = fmt.omega
        small = (all(4 * abs(v) < q4 for v in x)
                 and all(4 * abs(sum(x[lo:hi])) < q4 for lo, hi in pl.groups)
                 and pl.ds.small(x))
        return ("nonfinite", lead, False, small)
    for v in z:
        if not F.is_member(fmt, v):
            return ("fail", "output limb not a number of the format")
    return ("judged", judge(ck, pl, ents, x, z, line))


# ---------------------------------------------------------------------------
# The extended domain: extends with lead div or sqrt

def condition(ep, tree, e):
    """A condition of finite_when over a quotient, |N/D| <= 2^(qmax + p + e), as a function of
    finite input limbs (false where D = 0)."""
    pl = ep.pl
    src, sN = X.compile_tree(tree[1], pl._leaf)
    fn = X.make_function(["x"], src)
    lo, hi = pl.in_slices[tree[2][1]]
    q = pl.fmt.qmin
    # |N| 2^sN <= 2^(T + e) |D| 2^q, with T = qmax + p.
    k = ep.T + e + q - sN

    def holds(x):
        d = abs(sum(x[lo:hi]))
        if d == 0:
            return False
        n = abs(fn(x))
        return n <= (d << k) if k >= 0 else (n << -k) <= d
    return holds


def ieee_lead(lead, vals, neg):
    """(t, negative zero) of IEEE 754's division of the two leading limbs or square root of the
    one, on operands that are not ordinary; vals are fixed values or the non-finite strings, neg
    the signs as written (a zero's included)."""
    if lead == "sqrt":
        a = vals[0]
        if a == NAN or a == NINF or (type(a) is int and a < 0):
            return NAN, False
        if a == INF:
            return INF, False
        return 0, neg[0]                     # sqrt(+-0) = +-0
    a, b = vals
    if a == NAN or b == NAN:
        return NAN, False
    sa = neg[0] if type(a) is int else a == NINF
    sb = neg[1] if type(b) is int else b == NINF
    s = sa != sb
    if type(a) is not int and type(b) is not int:
        return NAN, False                    # inf / inf
    if type(a) is not int:
        return (NINF if s else INF), False   # inf / finite, zero included
    if type(b) is not int:
        return 0, s                          # finite / inf
    if a == 0:
        return NAN, False                    # 0 / 0
    return (NINF if s else INF), False       # finite nonzero / +-0


def row(lead, vals):
    """The row of the design page's table of a case that is not ordinary."""
    if lead == "sqrt":
        a = vals[0]
        if a == NAN:
            return "sqrt(NaN)"
        if a == INF:
            return "sqrt(+inf)"
        if a == NINF:
            return "sqrt(-inf)"
        return "sqrt(+-0)" if a == 0 else "sqrt(negative)"
    a, b = vals
    if a == NAN or b == NAN:
        return "a NaN operand"
    if type(a) is not int and type(b) is not int:
        return "inf / inf"
    if type(a) is not int:
        return "inf / finite"
    if type(b) is not int:
        return "finite / inf"
    return "0 / 0" if a == 0 else "finite nonzero / +-0"


def k_extends(ck, pl, ep, i, c, es, st, x, z, fin, line, sus):
    """F1 to F5 for a quotient or a square root (milestone1.md, the variant of "IEEE-like
    results"): the operands are ordinary when the leading limbs are finite and the divisor's is not
    zero (the radicand's is positive); then a finite result has the core's claims (F2), F3 holds in
    the formats of the statements (finite_when), and a non-finite quotient is the infinity of the
    sign of the exact one (F4); a square root is finite.  Otherwise the result is the canonical form
    of t, the IEEE operation on the leading limbs, a zero followed by +0 with its sign (F5)."""
    from . import extended as XT
    from . import intervals as IV
    it = ep.items[i]
    fmt = pl.fmt
    ins, outs = ep.tokens
    lead = it["lead"]
    w = XT._gather(z, c["ranges"])
    w0_at = c["ranges"][0][0]
    es.applicable += 1
    out = []
    fail = XT._failer(es, out)
    if not XT.canonical(fmt, w):
        fail("F1", "the output is not canonical")
    w0 = w[0]
    if fin:
        es.count("class F2: finite operands, finite result" if type(w0) is int else
                 "class F4: finite operands, non-finite result")
    else:
        es.count("class F5: a non-finite operand")
    if any(v == 0 and outs[w0_at + j].startswith("-") for j, v in enumerate(w) if j):
        es.count(SIGN_W1)
    slots = it["lead_at"]
    vals = [x[j] for j in slots]
    neg = [ins[j].startswith("-") for j in slots]
    if lead == "div":
        ordinary = type(vals[0]) is int and type(vals[1]) is int and vals[1] != 0
    else:
        ordinary = type(vals[0]) is int and vals[0] > 0
    if not ordinary:
        es.count("not ordinary: " + row(lead, vals))
        t, tneg = ieee_lead(lead, vals, neg)
        if t == NAN:
            ok = all(v == NAN for v in w)
        else:
            ok = w[0] == t and all(v == 0 for v in w[1:])
        text = ("sqrt(%s)" % ins[slots[0]] if lead == "sqrt" else
                "%s / %s" % (ins[slots[0]], ins[slots[1]]))
        tt = ("-0" if tneg else "+0") if t == 0 else t
        if not ok:
            fail("F5", "the result is not the canonical form of %s = %s" % (text, tt))
        elif t == 0 and outs[w0_at].startswith("-") != tneg:
            fail("F5", "%s = %s, and the result's leading limb is a zero of the other sign"
                 % (text, tt))
        return out
    es.count(ORDINARY[lead])
    core = it["core"]
    claimed, beyond = IV.statement_format(fmt)
    holds = lead == "div" and bool(it["conds"]) and all(f(x) for f in it["conds"])
    if holds:
        # The class of the guards (crosscheck_guards.py) in every format; F3 is judged in the
        # formats of the statements only.
        es.count(F3_APPLIES)
        if not claimed:
            es.count(F3_NOT_CLAIMED)
    T = ep.T
    if type(w0) is int:
        if all(type(v) is int for v in z):
            off = it["offset"]
            for r in judge(ck, core, st.entries[off:off + len(core.entries)], x, z, line):
                fail("F2", "core %s: %s" % (it["core_name"], r))
        else:
            fail("F2", "a lower limb of a finite result is not finite")
        es.track_max("finite result on ordinary operands: max |leading limb| / 2^(qmax+p)",
                     ep.ratio_lead(x), line)
        if lead == "div":
            es.track_max("finite result on ordinary operands: |x/y| / 2^(qmax+p)",
                         core.ds.ratio_value(x, T), line)
        return out
    small = ep.small(x) and core.ds.small(x)
    if lead == "sqrt":
        if claimed:
            fail("F2", "the square root of a finite positive number is not finite" + beyond)
        else:
            es.count(SQRT_NOT_CLAIMED)
        if small:
            sus.append("a square root that is not finite, with operands and value below Omega/4")
        return out
    if holds and claimed:
        fail("F3", "the result is not finite although every finite_when condition holds" + beyond)
    N, D, _e1 = core.ds.quotient(x)
    if N == 0:
        fail("F4", "the result is not finite although the exact quotient is zero")
    else:
        want = INF if (N > 0) == (D > 0) else NINF
        if w0 != want or any(v != 0 for v in w[1:]):
            fail("F4", "the result is not (%s, 0), the infinity of the exact quotient's sign" % want)
    es.track_min("overflow on ordinary operands: max |leading limb| / 2^(qmax+p)",
                 ep.ratio_lead(x), line)
    es.track_min("overflow on ordinary operands: |x/y| / 2^(qmax+p)",
                 core.ds.ratio_value(x, T), line)
    if small:
        sus.append("F4: a non-finite result with operands and exact quotient below Omega/4")
    return out
