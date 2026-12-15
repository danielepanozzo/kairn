"""Operands for the division and the square root of two limbs (docs/developer/design/divsqrt.md):
the cores (div_2_2, div_2_1, div_2_1_entry, div_1_2, sqrt_2) and the full kernels.

A family of its own, chosen before every other (gen.RandomGen), for a kernel whose value is a
quotient NAME/NAME or a square root sqrt(NAME) (divsqrt.Form).  The strata of a quotient:

  uniform    numerator and divisor in random binades, the quotient in range;
  exact      x = q y exactly, q of a few bits (exact quotients, ties of the inner divisions);
  nearexact  the same moved by a unit of its last limb;
  tiny       |x| below 2^(q_min + 2p), where the term tden eta / |den| of the bound matters;
  subdiv     a subnormal divisor;
  underflow  a quotient in the subnormal range;
  overflow   a quotient near Omega, or a numerator in the top binade over a divisor near one
             (where the product inside the kernel can round above Omega);
  zero       a zero numerator (with either sign);
  pow2       a power of two as divisor or numerator;
  extreme    extreme leading limbs (Omega, lambda and its neighbours, eta, the top binade, one);
  tails      second limbs at the corners of the normalization (half a unit, its neighbours, eta).

and of a square root: uniform, square (x = s^2 exactly), nearsquare, tiny, underflow (a subnormal
radicand), overflow (the top binades), zero (a zero second limb), pow2 (even and odd exponents),
extreme, tails, binade (just below and above a power of two).  A core's operands satisfy its
requirements: a nonzero divisor, a positive radicand.

A full kernel has the strata of its core, whose operands are ordinary (finite, the divisor nonzero,
the radicand positive), and these:

  nonfinite  operands of a finite case replaced by infinities and NaN, the zeros of random sign;
  special    every row of the design page's table of IEEE-like results, zeros of both signs:
             x / +-0, +-0 / +-0, inf / inf, x / inf, inf / x, a NaN; sqrt(+-0), sqrt(x < 0),
             sqrt(-inf), sqrt(+inf), sqrt(NaN);
  edge       finite operands near overflow: the numerator in the top two binades, Omega over
             about one, quotients just below and above Omega;
  threshold  (division) operands at the conditions of finite_when, |x| = 2^(e_max - 1) and
             |x/y| = 2^(e_max - 1) (the threshold 2^(qmax + p - 1)), just inside and just outside.

Exhaustive mode: the cores enumerate every normalized operand that satisfies the requirements
(gen.domain); the full kernels (DsExhaustiveGen) every canonical operand, the infinities and NaN,
and the zeros of both signs.
"""

from . import fmt as F
from . import gen as G
from . import gen2 as G2
from . import gen3 as G3

INF, NINF, NAN = F.POS_INF, F.NEG_INF, F.NAN
NONFINITE = (INF, NINF, NAN)
TAILS = ("near", "any", "half+", "half-", "quarter-", "max", "eta", "tiny", "zero")

DIV_STRATA = ("uniform", "exact", "nearexact", "tiny", "subdiv", "underflow", "overflow", "zero",
              "pow2", "extreme", "tails")
DIV_SCHEDULE = ("uniform", "tails", "tiny", "exact", "uniform", "subdiv", "nearexact", "underflow",
                "tiny", "overflow", "uniform", "zero", "pow2", "extreme", "tails", "tiny")
SQRT_STRATA = ("uniform", "square", "nearsquare", "tiny", "underflow", "overflow", "zero", "pow2",
               "extreme", "tails", "binade")
SQRT_SCHEDULE = ("uniform", "tails", "tiny", "square", "uniform", "nearsquare", "underflow",
                 "binade", "tiny", "overflow", "zero", "pow2", "extreme", "uniform", "tails")
EXT_DIV = ("nonfinite", "special", "edge", "threshold")
EXT_SQRT = ("nonfinite", "special", "edge")


def family_of(kernel):
    """div or sqrt for a kernel whose value is a quotient or a square root, else None."""
    f = getattr(kernel, "divsqrt", None)
    return None if f is None else f.kind


class ShapeDs:
    def __init__(self, kernel):
        self.kernel = kernel
        f = kernel.divsqrt
        self.kind = f.kind
        self.extended = kernel.extended
        self.limbs = dict(kernel.inputs)
        if f.kind == "div":
            if f.num[0] != "name":
                raise G.GenError("%s: the generator handles a quotient NAME/NAME" % kernel.name)
            self.a, self.b = f.num[1], f.den
            if self.a == self.b:
                raise G.GenError("%s: numerator and divisor are the same input" % kernel.name)
            base, sched = DIV_STRATA, DIV_SCHEDULE
            ext = EXT_DIV
        else:
            self.a, self.b = f.rad, None
            base, sched = SQRT_STRATA, SQRT_SCHEDULE
            ext = EXT_SQRT
        self.fstrata = base
        self.conds = []
        if self.extended:
            for e in kernel.ensures:
                if e.kind == "extends":
                    self.conds = list(e.finite_when or [])
            if not self.conds:
                ext = tuple(s for s in ext if s != "threshold")
            self.strata = base + ext
            # Each stratum of this layer comes round twice in the schedule.
            self.schedule = sched + ext + ext
        else:
            self.strata = base
            self.schedule = sched


# ---------------------------------------------------------------------------
# Numbers

def _lead(fmt, rng, e, style="uniform"):
    return rng.sign() * G.in_binade(fmt, rng, e, style)


def _clamp(fmt, e):
    return max(fmt.qmin, min(fmt.emax, e))


def _op(fmt, rng, limbs, x0, mode=None):
    """An operand of one or two limbs with leading limb x0."""
    if limbs == 1:
        return [x0]
    mode = mode or ("near" if rng.bits(1) else "any")
    return G2._x2_even(fmt, rng, x0, mode)


def _tail_mode(rng):
    return TAILS[rng.below(len(TAILS))]


def _pair(fmt, V):
    """The operand of two limbs nearest the fixed value V: (RN(V), RN(V - RN(V))) when it is
    normalized, or None (beyond Omega, or a tie that is not)."""
    hi = F.rn_fixed(fmt, V)
    if type(hi) is not int:
        return None
    lo = F.rn_fixed(fmt, V - hi)
    if type(lo) is not int or not F.normalized_limbs(fmt, [hi, lo]):
        return None
    return [hi, lo]


def _as(fmt, limbs, V):
    """An operand of the given limbs whose value is V or near it, or None."""
    if limbs == 2:
        return _pair(fmt, V)
    r = F.rn_fixed(fmt, V)
    return [r] if type(r) is int else None


def _value(v):
    return sum(v)


# ---------------------------------------------------------------------------
# Quotients

def _div_uniform(fmt, sh, rng, eq=None, ed=None):
    """Numerator and divisor with the quotient in the binade eq (random when None)."""
    if ed is None:
        ed = rng.between(fmt.qmin, fmt.emax)
    if eq is None:
        eq = rng.between(fmt.qmin - 1, fmt.emax)
    en = _clamp(fmt, ed + eq)
    a = _op(fmt, rng, sh.limbs[sh.a], _lead(fmt, rng, en))
    b = _op(fmt, rng, sh.limbs[sh.b], _lead(fmt, rng, ed))
    return {sh.a: a, sh.b: b}


def _short(fmt, rng, e, bits):
    """A positive number of the binade e with at most `bits` significant bits."""
    e = _clamp(fmt, e)
    nb = fmt.p if e >= fmt.emin_normal else e - fmt.qmin + 1
    k = max(1, min(bits, nb))
    m = (1 << (k - 1)) | rng.bits(k - 1)
    v = m << (nb - k)
    if e >= fmt.emin_normal:
        return v << (e - fmt.p + 1 - fmt.qmin)
    return v


def _div_exact(fmt, sh, rng, nudge):
    """x = q y with q a number of a few bits, exactly when the limbs hold it."""
    half = max(1, fmt.p // 2)
    for _ in range(4):
        ed = rng.between(fmt.emin_normal, fmt.emax)
        eq = rng.between(fmt.qmin, fmt.emax)
        if not fmt.qmin <= ed + eq <= fmt.emax:
            continue
        lb = sh.limbs[sh.b]
        y0 = rng.sign() * _short(fmt, rng, ed, half if lb == 2 else fmt.p)
        b = [y0] if lb == 1 else (_op(fmt, rng, 2, y0, "zero") if rng.bits(1) else
                                  _op(fmt, rng, 2, y0, "near"))
        Q = rng.sign() * _short(fmt, rng, eq, rng.between(1, half))
        # The quotient Q eta times b: a fixed value at scale 2 qmin, brought back to qmin.
        V = Q * _value(b)
        q = fmt.qmin
        if q < 0:
            if V % (1 << -q):
                continue
            V >>= -q
        else:
            V <<= q
        a = _as(fmt, sh.limbs[sh.a], V)
        if a is None or _value(a) == 0:
            continue
        if nudge:
            j = len(a) - 1
            if a[j] != 0 or j == 0:
                n = F.succ(fmt, a[j]) if rng.bits(1) else F.pred(fmt, a[j])
                if type(n) is int:
                    c = list(a)
                    c[j] = n
                    if j == 0 or F.normalized_limbs(fmt, c):
                        a = c
        return {sh.a: a, sh.b: b}
    return _div_uniform(fmt, sh, rng)


def _div_tiny(fmt, sh, rng):
    """|x| below 2^(q_min + 2p): the term tden eta / |den| of the bound matters."""
    en = rng.between(fmt.qmin, min(fmt.emax, fmt.qmin + 2 * fmt.p - 1))
    ed = rng.between(max(fmt.qmin, en - fmt.emax), min(fmt.emax, en - fmt.qmin + 2))
    a = _op(fmt, rng, sh.limbs[sh.a], _lead(fmt, rng, en))
    b = _op(fmt, rng, sh.limbs[sh.b], _lead(fmt, rng, ed))
    return {sh.a: a, sh.b: b}


def _div_subdiv(fmt, sh, rng):
    """A subnormal divisor."""
    ed = rng.between(fmt.qmin, max(fmt.qmin, fmt.emin_normal - 1))
    en = rng.between(fmt.qmin, _clamp(fmt, ed + fmt.emax))
    a = _op(fmt, rng, sh.limbs[sh.a], _lead(fmt, rng, en))
    b = _op(fmt, rng, sh.limbs[sh.b], _lead(fmt, rng, ed, "short" if rng.bits(1) else "uniform"))
    return {sh.a: a, sh.b: b}


def _div_underflow(fmt, sh, rng):
    """A quotient in the subnormal range."""
    eq = rng.between(fmt.qmin - 1, fmt.emin_normal)
    ed = rng.between(max(fmt.qmin, fmt.qmin - eq), min(fmt.emax, fmt.emax - eq))
    return _div_uniform(fmt, sh, rng, eq, ed)


def _div_overflow(fmt, sh, rng):
    """A quotient near Omega, or a numerator in the top binade over a divisor near one."""
    if rng.bits(1):
        eq = rng.between(fmt.emax - 2, fmt.emax + 1)
        ed = rng.between(max(fmt.qmin, fmt.qmin - eq), min(fmt.emax, fmt.emax - eq))
        return _div_uniform(fmt, sh, rng, eq, ed)
    x0 = G2._top(fmt, rng)
    ed = rng.between(-2, 1)
    a = _op(fmt, rng, sh.limbs[sh.a], x0)
    b = _op(fmt, rng, sh.limbs[sh.b], _lead(fmt, rng, _clamp(fmt, ed), "high" if rng.bits(1)
                                            else "uniform"))
    return {sh.a: a, sh.b: b}


def _div_zero(fmt, sh, rng):
    vals = _div_uniform(fmt, sh, rng)
    vals[sh.a] = [0] * sh.limbs[sh.a]
    return vals


def _div_pow2(fmt, sh, rng):
    vals = _div_uniform(fmt, sh, rng)
    name = sh.b if rng.bits(1) else sh.a
    e = rng.between(fmt.qmin, fmt.emax)
    vals[name] = [rng.sign() * G2._pow2(fmt, e)] + [0] * (sh.limbs[name] - 1)
    return vals


def _div_extreme(fmt, sh, rng):
    vals = _div_uniform(fmt, sh, rng)
    for name in (sh.a, sh.b):
        if rng.chance(2, 3):
            vals[name] = _op(fmt, rng, sh.limbs[name], G.extreme_lead(fmt, rng), _tail_mode(rng))
    return vals


def _div_tails(fmt, sh, rng):
    vals = _div_uniform(fmt, sh, rng)
    for name in (sh.a, sh.b):
        if sh.limbs[name] == 2:
            vals[name] = _op(fmt, rng, 2, vals[name][0], _tail_mode(rng))
    return vals


# ---------------------------------------------------------------------------
# Square roots

def _sq_uniform(fmt, sh, rng, e=None, mode=None):
    if e is None:
        e = rng.between(fmt.qmin, fmt.emax)
    return {sh.a: _op(fmt, rng, sh.limbs[sh.a], G.in_binade(fmt, rng, _clamp(fmt, e)), mode)}


def _sq_square(fmt, sh, rng, nudge):
    """x = s^2 exactly, s of at most p bits (two limbs hold 2p), or moved by a unit of x1."""
    for _ in range(4):
        # s^2 in the normal range of the radicand.
        lo = (fmt.emin_normal + 1) // 2 + 1
        hi = fmt.emax // 2
        if lo > hi:
            break
        es = rng.between(lo, hi)
        bits = fmt.p if sh.limbs[sh.a] == 2 else max(1, fmt.p // 2)
        s = _short(fmt, rng, es, rng.between(1, bits))
        q = fmt.qmin
        V = s * s
        if q < 0:
            if V % (1 << -q):
                continue
            V >>= -q
        else:
            V <<= q
        x = _as(fmt, sh.limbs[sh.a], V)
        if x is None or _value(x) <= 0 or _value(x) != V:
            continue
        if nudge:
            j = len(x) - 1
            n = F.succ(fmt, x[j]) if rng.bits(1) else F.pred(fmt, x[j])
            if type(n) is int:
                c = list(x)
                c[j] = n
                if _value(c) > 0 and (j == 0 or F.normalized_limbs(fmt, c)):
                    x = c
        return {sh.a: x}
    return _sq_uniform(fmt, sh, rng)


def _sq_binade(fmt, sh, rng):
    """Just below, at and just above a power of two (even and odd exponents)."""
    e = rng.between(fmt.emin_normal, fmt.emax)
    p2 = G2._pow2(fmt, e)
    k = rng.below(3)
    x0 = p2 if k == 0 else F.pred(fmt, p2) if k == 1 else F.succ(fmt, p2)
    if type(x0) is not int or x0 <= 0:
        x0 = p2
    return {sh.a: _op(fmt, rng, sh.limbs[sh.a], x0, _tail_mode(rng))}


def _sqrt_case(fmt, sh, rng, stratum):
    n = sh.limbs[sh.a]
    if stratum == "uniform":
        return _sq_uniform(fmt, sh, rng)
    if stratum == "square":
        return _sq_square(fmt, sh, rng, False)
    if stratum == "nearsquare":
        return _sq_square(fmt, sh, rng, True)
    if stratum == "tiny":
        return _sq_uniform(fmt, sh, rng, rng.between(fmt.qmin, fmt.qmin + 2 * fmt.p - 1))
    if stratum == "underflow":
        return _sq_uniform(fmt, sh, rng, rng.between(fmt.qmin, max(fmt.qmin, fmt.emin_normal - 1)))
    if stratum == "overflow":
        x0 = abs(G2._top(fmt, rng))
        return {sh.a: _op(fmt, rng, n, x0)}
    if stratum == "zero":
        return _sq_uniform(fmt, sh, rng, mode="zero")
    if stratum == "pow2":
        e = rng.between(fmt.qmin, fmt.emax)
        return {sh.a: [G2._pow2(fmt, e)] + [0] * (n - 1)}
    if stratum == "extreme":
        return {sh.a: _op(fmt, rng, n, abs(G.extreme_lead(fmt, rng)), _tail_mode(rng))}
    if stratum == "tails":
        return _sq_uniform(fmt, sh, rng, mode=_tail_mode(rng))
    if stratum == "binade":
        return _sq_binade(fmt, sh, rng)
    raise G.GenError("unknown stratum %r" % stratum)


def _div_case(fmt, sh, rng, stratum):
    if stratum == "uniform":
        return _div_uniform(fmt, sh, rng)
    if stratum == "exact":
        return _div_exact(fmt, sh, rng, False)
    if stratum == "nearexact":
        return _div_exact(fmt, sh, rng, True)
    if stratum == "tiny":
        return _div_tiny(fmt, sh, rng)
    if stratum == "subdiv":
        return _div_subdiv(fmt, sh, rng)
    if stratum == "underflow":
        return _div_underflow(fmt, sh, rng)
    if stratum == "overflow":
        return _div_overflow(fmt, sh, rng)
    if stratum == "zero":
        return _div_zero(fmt, sh, rng)
    if stratum == "pow2":
        return _div_pow2(fmt, sh, rng)
    if stratum == "extreme":
        return _div_extreme(fmt, sh, rng)
    if stratum == "tails":
        return _div_tails(fmt, sh, rng)
    raise G.GenError("unknown stratum %r" % stratum)


def _finite(fmt, sh, rng, stratum):
    """A finite case of a stratum of the core, made valid for it: a zero divisor is replaced,
    a radicand made positive."""
    if sh.kind == "div":
        vals = _div_case(fmt, sh, rng, stratum)
        if _value(vals[sh.b]) == 0:
            vals[sh.b] = _op(fmt, rng, sh.limbs[sh.b], _lead(fmt, rng, rng.between(fmt.qmin,
                                                                                  fmt.emax)))
    else:
        vals = _sqrt_case(fmt, sh, rng, stratum)
        x = vals[sh.a]
        if x[0] < 0:
            vals[sh.a] = [-v for v in x]
        if x[0] == 0:
            vals[sh.a] = [G.in_binade(fmt, rng, rng.between(fmt.qmin, fmt.emax))] + [0] * (len(x) - 1)
    return vals


# ---------------------------------------------------------------------------
# The full kernels

def _nonfinite_value(rng, limbs):
    v = NONFINITE[rng.below(3)]
    if limbs == 1:
        return [v]
    return [v, NAN] if v == NAN else [v, 0]


def _negz(rng, vals, names):
    return G3._random_negz(rng, vals, names)


def _special(fmt, sh, rng):
    """A row of the design page's table, zeros of both signs."""
    names = [sh.a] if sh.kind == "sqrt" else [sh.a, sh.b]
    base = _finite(fmt, sh, rng, "uniform")
    k = rng.below(7)

    def zero(n):
        return [0] * sh.limbs[n]

    def inf(n, v=None):
        v = v or (INF if rng.bits(1) else NINF)
        return [v] + [0] * (sh.limbs[n] - 1)

    def nan(n):
        return [NAN] * sh.limbs[n]
    if sh.kind == "sqrt":
        a = sh.a
        if k == 0:
            base[a] = zero(a)
        elif k == 1:
            base[a] = [-v for v in base[a]]               # x < 0, finite
        elif k == 2:
            base[a] = inf(a, NINF)
        elif k == 3:
            base[a] = inf(a, INF)
        elif k == 4:
            base[a] = nan(a)
        elif k == 5:
            # The smallest positive radicands, and eta as the leading limb.
            base[a] = [1 << rng.below(3)] + [0] * (sh.limbs[a] - 1)
        else:
            base[a] = [-(1 << rng.below(3))] + [0] * (sh.limbs[a] - 1)
        return base, _negz(rng, base, [a])
    a, b = sh.a, sh.b
    if k == 0:
        base[b] = zero(b)                                 # x / +-0, x finite nonzero
        if _value(base[a]) == 0:
            base[a] = _op(fmt, rng, sh.limbs[a], _lead(fmt, rng, rng.between(fmt.qmin, fmt.emax)))
    elif k == 1:
        base[a], base[b] = zero(a), zero(b)               # 0 / 0
    elif k == 2:
        base[a], base[b] = inf(a), inf(b)                 # inf / inf
    elif k == 3:
        base[b] = inf(b)                                  # x / inf, x finite (zero included)
        if rng.chance(1, 4):
            base[a] = zero(a)
    elif k == 4:
        base[a] = inf(a)                                  # inf / x, x finite (zero included)
        if rng.chance(1, 3):
            base[b] = zero(b)
    elif k == 5:
        n = a if rng.bits(1) else b                       # a NaN
        base[n] = nan(n)
        if rng.bits(1):
            m = b if n == a else a
            base[m] = inf(m) if rng.bits(1) else zero(m)
    else:
        base[a] = zero(a)                                 # +-0 / y, y finite nonzero: ordinary
    return base, _negz(rng, base, [a, b])


def _nonfinite(fmt, sh, rng):
    names = [sh.a] if sh.kind == "sqrt" else [sh.a, sh.b]
    vals = _finite(fmt, sh, rng, sh.fstrata[rng.below(len(sh.fstrata))])
    pick = [n for n in names if rng.bits(1)] or [names[rng.below(len(names))]]
    for n in pick:
        vals[n] = _nonfinite_value(rng, sh.limbs[n])
    return vals, _negz(rng, vals, names)


def _edge(fmt, sh, rng):
    """Finite operands near overflow."""
    if sh.kind == "sqrt":
        x0 = abs(G2._top(fmt, rng))
        return {sh.a: _op(fmt, rng, sh.limbs[sh.a], x0, _tail_mode(rng))}, set()
    a, b = sh.a, sh.b
    k = rng.below(4)
    if k == 0:
        # Omega over about one, and the top two binades over divisors near one.
        x0 = fmt.omega if rng.bits(1) else G2._top(fmt, rng)
        y0 = _lead(fmt, rng, rng.between(-1, 1), "high" if rng.bits(1) else "short")
        if rng.chance(1, 4):
            y0 = F.succ(fmt, G2._pow2(fmt, 1))           # Omega / succ(2) (divsqrt.md)
        vals = {a: _op(fmt, rng, sh.limbs[a], rng.sign() * abs(x0)),
                b: _op(fmt, rng, sh.limbs[b], rng.sign() * abs(y0))}
    elif k == 1:
        # Quotients just below and just above Omega.
        vals = _div_uniform(fmt, sh, rng, rng.between(fmt.emax - 1, fmt.emax + 1),
                            rng.between(fmt.qmin, max(fmt.qmin, -1)))
    elif k == 2:
        # A huge numerator over a tiny divisor: overflow beyond doubt.
        vals = {a: _op(fmt, rng, sh.limbs[a], _lead(fmt, rng, rng.between(fmt.emax - 2,
                                                                         fmt.emax))),
                b: _op(fmt, rng, sh.limbs[b], _lead(fmt, rng, rng.between(fmt.qmin,
                                                                         fmt.qmin + 2)))}
    else:
        vals = _div_overflow(fmt, sh, rng)
    if _value(vals[b]) == 0:
        vals[b] = [rng.sign() * G2._pow2(fmt, 0)] + [0] * (sh.limbs[b] - 1)
    return vals, set()


def _near(fmt, rng, limbs, V, inside):
    """An operand of value V (exactly when the limbs hold it), moved toward zero (inside) or
    away from it by a unit of its last limb, at random."""
    x = _as(fmt, limbs, V)
    if x is None:
        return None
    if rng.bits(1):
        return x
    j = len(x) - 1
    s = 1 if _value(x) > 0 else -1
    toward = (s > 0) == (not inside)
    n = F.succ(fmt, x[j]) if toward else F.pred(fmt, x[j])
    if type(n) is not int:
        return x
    c = list(x)
    c[j] = n
    return c if j == 0 or F.normalized_limbs(fmt, c) else x


def _threshold(fmt, sh, rng):
    """Operands at the conditions of finite_when, |x| <= 2^T and |x/y| <= 2^T (T = qmax + p + E),
    each just inside, and a quarter of the time one just outside."""
    a, b = sh.a, sh.b
    T = fmt.qmax + fmt.p
    out_at = rng.below(2) if rng.chance(1, 4) else -1
    exps = {}
    for tree, _text, e in sh.conds:
        exps["x/y" if tree[0] == "/" else "x"] = T + e
    Tx = exps.get("x", T - 1)
    Tq = exps.get("x/y", T - 1)
    for _ in range(4):
        if rng.bits(1):
            # |x/y| at its threshold: y with |y| <= 2^(Tx - Tq), so |x| <= 2^Tx too.
            ey = rng.between(max(fmt.qmin, Tx - Tq - 3), Tx - Tq - 1)
            bv = _op(fmt, rng, sh.limbs[b], _lead(fmt, rng, _clamp(fmt, ey)))
            Y = _value(bv)
            V = Y << Tq if Tq >= 0 else None
            if V is None:
                continue
            av = _near(fmt, rng, sh.limbs[a], V, out_at != 1)
        else:
            # |x| at its threshold, the quotient well inside.
            V = rng.sign() * (1 << (Tx - fmt.qmin))
            av = _near(fmt, rng, sh.limbs[a], V, out_at != 0)
            ey = rng.between(Tx - Tq + 1, min(fmt.emax, Tx - Tq + 4))
            bv = _op(fmt, rng, sh.limbs[b], _lead(fmt, rng, _clamp(fmt, ey)))
        if av is None or _value(bv) == 0:
            continue
        return {a: av, b: bv}, set()
    return _edge(fmt, sh, rng)


def make_case(fmt, sh, rng, stratum):
    """Operand limbs {name: [fixed or non-finite, ...]} and the (name, limb) written -0."""
    if stratum in sh.fstrata:
        vals = _finite(fmt, sh, rng, stratum)
        names = [sh.a] if sh.kind == "sqrt" else [sh.a, sh.b]
        # Zeros of random sign; in a core only where no requirement reads them (a zero
        # numerator, a zero second limb).
        return vals, _negz(rng, vals, names)
    if stratum == "nonfinite":
        return _nonfinite(fmt, sh, rng)
    if stratum == "special":
        return _special(fmt, sh, rng)
    if stratum == "edge":
        return _edge(fmt, sh, rng)
    if stratum == "threshold":
        return _threshold(fmt, sh, rng)
    raise G.GenError("unknown stratum %r" % stratum)


def valid_ds(fmt, kernel, vals):
    """The requirements of the kernel (normalized, nonzero, positive; canonical in the extended
    domain) and every limb a number of the format."""
    if kernel.extended:
        return G3.valid_ext(fmt, kernel, vals)
    return G.valid(fmt, kernel, vals)


# ---------------------------------------------------------------------------
# Exhaustive mode of the full kernels

class DsExhaustiveGen(G3.ExtExhaustiveGen):
    """gen3's enumeration (every canonical operand, the infinities and NaN) with the zeros of
    both signs: -0 for a one-limb operand, (-0, 0) for a pair."""

    def __init__(self, kernel, fmt, restrictions=(), index_tags=True):
        G.check_format(kernel, fmt)
        super().__init__(kernel, fmt, restrictions, index_tags)
        limbs = dict(kernel.inputs)
        for (nms, dom), txt in zip(self.slots, self.texts):
            if len(nms) != 1 or nms[0] in kernel.masks:
                continue
            n = nms[0]
            if not any(t[0] == 0 for t in dom):
                continue                 # a restriction left no zero
            z = (0,) * limbs[n]
            dom.append(z)
            txt.append([" ".join(["-0x0p+0"] + ["0x0p+0"] * (limbs[n] - 1))])
        self.total = 1
        for d in self.doms:
            self.total *= len(d)
