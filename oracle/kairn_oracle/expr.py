"""Expressions of the claims: `value`, the arguments of a `predicate`, the `set` of an
`encloses` entry, the conditions of `finite_when` and `exact_when`.

Grammar (architecture.md, "Claims of the second wave"): names, binary `+`, `-`, `*`, unary
minus, `abs( )` and parentheses; in the conditions of `exact_when` only ("Claims of
Milestone 2"), `NAME[I]`, limb I of the input NAME; in the value of an exact operation ("Claims
of the exact operations"), the roundings to an integer `floor( )`, `ceil( )`, `trunc( )`,
`round_even( )` (to nearest, ties to even) and `round_away( )` (to nearest, ties away from
zero), and `min( , )` and `max( , )`; and in a value and the conditions of `finite_when` only
(the division and the square root, docs/developer/design/divsqrt.md), binary `/` and
`sqrt( )`, which divsqrt.py judges: compile_tree refuses them, since neither has a value at a
scale known in advance.  An expression is compiled, once per format,
into Python source over integers: every leaf is an integer N standing for N * 2^s with a scale s
known before any operand is seen (the format's qmin for a limb sum), a product adds scales and a
sum aligns its operands to the smaller scale with a constant shift.  The exact value of the
expression is then the returned integer times 2^scale, so no verdict needs Fraction.
"""

import re


class ExprError(ValueError):
    pass


_TOKEN = re.compile(r"\s*(?:([A-Za-z_][A-Za-z0-9_]*)|([-+*(),]))")
# With limb references: NAME[I] as one token.
_TOKEN_LIMBS = re.compile(r"\s*(?:([A-Za-z_][A-Za-z0-9_]*)(?:\s*\[\s*(\d+)\s*\])?|([-+*(),]))")
# With quotients: `/` as one more operator.
_TOKEN_QUOTIENTS = re.compile(r"\s*(?:([A-Za-z_][A-Za-z0-9_]*)|([-+*/(),]))")
# The roundings to an integer, of one argument, and the extremes, of two.
INTEGERS = ("floor", "ceil", "trunc", "round_even", "round_away")
EXTREMES = ("min", "max")
FUNCTIONS = ("abs",) + INTEGERS + EXTREMES
# The functions of a value read with quotients: those above and sqrt (divsqrt.py).
QUOTIENT_FUNCTIONS = FUNCTIONS + ("sqrt",)


def parse(text, limbs=False, quotients=False):
    """The syntax tree: ("name", n), ("neg", a), ("abs", a), (f, a) for f in INTEGERS,
    ("min", a, b), ("max", a, b), ("+", a, b), ("-", a, b) or ("*", a, b); with limbs=True also
    ("limb", n, i) for NAME[I]; with quotients=True also ("/", a, b) and ("sqrt", a)."""
    if limbs and quotients:
        raise ExprError("limb references and quotients are not read together")
    functions = QUOTIENT_FUNCTIONS if quotients else FUNCTIONS
    if not isinstance(text, str):
        raise ExprError("expression %r is not a string" % (text,))
    toks = []
    s = text.rstrip()
    pos = 0
    rx = _TOKEN_LIMBS if limbs else _TOKEN_QUOTIENTS if quotients else _TOKEN
    while pos < len(s):
        m = rx.match(s, pos)
        if m is None or m.end() == pos:
            raise ExprError("cannot read expression %r at %r" % (text, s[pos:]))
        pos = m.end()
        if not limbs:
            toks.append(("name", m.group(1)) if m.group(1) else ("op", m.group(2)))
        elif m.group(1) and m.group(2) is not None:
            if m.group(1) in functions:
                raise ExprError("%s is not an input in %r" % (m.group(1), text))
            toks.append(("limb", (m.group(1), int(m.group(2)))))
        else:
            toks.append(("name", m.group(1)) if m.group(1) else ("op", m.group(3)))
    toks.append(("end", None))
    i = [0]

    def peek():
        return toks[i[0]]

    def take():
        t = toks[i[0]]
        i[0] += 1
        return t

    def sum_():
        a = prod_()
        while peek() in (("op", "+"), ("op", "-")):
            op = take()[1]
            a = (op, a, prod_())
        return a

    def prod_():
        a = unary_()
        while peek() in (("op", "*"), ("op", "/")):
            op = take()[1]
            a = (op, a, unary_())
        return a

    def unary_():
        if peek() == ("op", "-"):
            take()
            return ("neg", unary_())
        return atom_()

    def atom_():
        t = take()
        if t[0] == "limb":
            return ("limb", t[1][0], t[1][1])
        if t[0] == "name":
            if t[1] in functions:
                if take() != ("op", "("):
                    raise ExprError("%s must be followed by '(' in %r" % (t[1], text))
                a = sum_()
                if t[1] in EXTREMES:
                    if take() != ("op", ","):
                        raise ExprError("%s takes two arguments in %r" % (t[1], text))
                    b = sum_()
                if take() != ("op", ")"):
                    raise ExprError("unbalanced parentheses in %r" % text)
                return (t[1], a, b) if t[1] in EXTREMES else (t[1], a)
            return ("name", t[1])
        if t == ("op", "("):
            a = sum_()
            if take() != ("op", ")"):
                raise ExprError("unbalanced parentheses in %r" % text)
            return a
        raise ExprError("unexpected %r in %r" % (t[1] if t[1] is not None else "end", text))

    if peek()[0] == "end":
        raise ExprError("empty expression")
    tree = sum_()
    if peek()[0] != "end":
        raise ExprError("trailing input in %r" % text)
    return tree


def names(tree, out=None):
    """The names of a tree in order of appearance, with repetitions (the input of a limb
    reference NAME[I] among them)."""
    out = [] if out is None else out
    if tree[0] in ("name", "limb"):
        out.append(tree[1])
    else:
        for sub in tree[1:]:
            names(sub, out)
    return out


def limb_refs(tree, out=None):
    """The limb references (NAME, I) of a tree."""
    out = [] if out is None else out
    if tree[0] == "limb":
        out.append((tree[1], tree[2]))
    elif tree[0] != "name":
        for sub in tree[1:]:
            limb_refs(sub, out)
    return out


def uses(tree, kind):
    if tree[0] == kind:
        return True
    return tree[0] not in ("name", "limb") and any(uses(t, kind) for t in tree[1:])


def to_text(tree):
    k = tree[0]
    if k == "name":
        return tree[1]
    if k == "limb":
        return "%s[%d]" % (tree[1], tree[2])
    if k == "neg":
        return "-(%s)" % to_text(tree[1])
    if k in ("abs", "sqrt") + INTEGERS:
        return "%s(%s)" % (k, to_text(tree[1]))
    if k in EXTREMES:
        return "%s(%s, %s)" % (k, to_text(tree[1]), to_text(tree[2]))
    return "(%s %s %s)" % (to_text(tree[1]), k, to_text(tree[2]))


def compile_tree(tree, leaf):
    """(source, scale): Python source of an integer whose value times 2^scale is the exact
    value of the tree.  leaf(name) gives the (source, scale) of a name, and leaf((name, i)) that
    of limb i of the input name."""
    k = tree[0]
    if k == "name":
        return leaf(tree[1])
    if k == "limb":
        return leaf((tree[1], tree[2]))
    if k == "neg":
        c, s = compile_tree(tree[1], leaf)
        return "(-%s)" % c, s
    if k == "abs":
        c, s = compile_tree(tree[1], leaf)
        return "abs(%s)" % c, s
    if k in INTEGERS:
        # An integer at the scale of the argument: the scale of a value is fixed before any
        # operand is seen, so the rounding keeps it (an integer at scale s >= 0 is itself).
        c, s = compile_tree(tree[1], leaf)
        return "_%s(%s,%d)" % (k, c, -s), s
    if k in ("/", "sqrt"):
        raise ExprError("%s has no value at a scale known in advance (divsqrt.py judges it)"
                        % to_text(tree))
    a, sa = compile_tree(tree[1], leaf)
    b, sb = compile_tree(tree[2], leaf)
    if k == "*":
        return "(%s*%s)" % (a, b), sa + sb
    s = min(sa, sb)
    if sa > s:
        a = "(%s<<%d)" % (a, sa - s)
    if sb > s:
        b = "(%s<<%d)" % (b, sb - s)
    if k in EXTREMES:
        return "%s(%s,%s)" % (k, a, b), s
    return "(%s%s%s)" % (a, k, b), s


def rounded_integer(kind, v, k):
    """The value v at scale -k (that is, v / 2^k) rounded to an integer by `kind` (INTEGERS),
    at the same scale: an integer times 2^k.  k <= 0: v / 2^k is an integer already."""
    if k <= 0:
        return v
    f = v >> k                      # floor(v / 2^k)
    r = v - (f << k)                # in [0, 2^k)
    if kind == "floor":
        n = f
    elif kind == "ceil":
        n = f + (r != 0)
    elif kind == "trunc":
        n = f + (r != 0 and v < 0)
    else:
        half = 1 << (k - 1)
        if r != half:
            n = f + (r > half)
        elif kind == "round_even":
            n = f + (f & 1)
        else:                       # round_away: the halfway case away from zero
            n = f + (v > 0)
    return n << k


_HELPERS = {"_%s" % kind: (lambda kind: lambda v, k: rounded_integer(kind, v, k))(kind)
            for kind in INTEGERS}


def make_function(params, source):
    """A Python function of `params` computing `source` (generated by compile_tree from a
    parsed tree, so it holds only integer constants, subscripts and arithmetic)."""
    env = {"__builtins__": {}, "abs": abs, "min": min, "max": max}
    env.update(_HELPERS)
    return eval("lambda %s: %s" % (", ".join(params), source), env)
