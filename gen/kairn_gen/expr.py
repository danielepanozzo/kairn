"""Rational expressions: the `c` and `t` of an error claim, a kernel's `value`, the EXPR of a
constant `up(EXPR)`, and the expressions of a condition `exact_when`.

A small explicit parser, so that no claim text is ever evaluated as Python:

    expr  := term (('+' | '-') term)*
    term  := unary (('*' | '/') unary)*
    unary := '-' unary | power
    power := atom ('^' ['-'] INTEGER)?
    atom  := INTEGER | 'abs' '(' expr ')' | 'sqrt' '(' expr ')' | 'up' '(' expr ')'
           | ('unit' | 'tiny') '(' NAME ')' | INTEGERS '(' expr ')' | EXTREMES '(' expr ',' expr ')'
           | NAME '[' INTEGER ']' | NAME | '(' expr ')'

The result is a tree of tuples: ('int', n), ('name', s), ('limb', s, i) for limb i of the input
group s (0 the leading limb), ('neg', a), ('abs', a), ('sqrt', a) (the value of sqrt_2: not a
rational, so `evaluate` refuses it), ('pow', a, n) with an integer n, ('call', f,
K) for unit(K) and tiny(K), ('up', a) for a constant up(EXPR) named inside an expression of a
claim (the constants rel and abs of outward, Milestone 2), (f, a) for f in INTEGERS, the roundings
to an integer (floor, ceil, trunc, round_even: to nearest, ties to even, round_away: to nearest,
ties away from zero), (f, a, b) for f in EXTREMES (min, max), and (op, a, b) for op in add, sub,
mul, div. Where each kind of tree may appear is the rules' business: only constants up(EXPR) and
the constants of a claim have powers and calls, only the latter up( ), only the conditions of
exact_when name a limb, and only the value of a kernel of the exact operations rounds to an
integer or takes a minimum or a maximum.
"""
import math
import re
from fractions import Fraction

# Every character that is not white space is part of some token (the last group catches the rest).
_TOKEN = re.compile(r'\s*(?:([0-9]+)|([A-Za-z][A-Za-z0-9_]*)|(\S))')


# The functions of a constant up(EXPR): unit(K) = c u^k and tiny(K) = t eta of K's error claim.
CALLS = ('unit', 'tiny')

# The functions of a value of the exact operations: the roundings to an integer, of one argument,
# and the minimum and the maximum, of two.
INTEGERS = ('floor', 'ceil', 'trunc', 'round_even', 'round_away')
EXTREMES = ('min', 'max')


class ExprError(Exception):
    pass


def parse(text):
    tokens = []
    for m in _TOKEN.finditer(text):
        if m.group(1):
            tokens.append(('int', int(m.group(1))))
        elif m.group(2):
            tokens.append(('name', m.group(2)))
        elif m.group(3):
            if m.group(3) not in '+-*/()^[],':
                raise ExprError(f'unexpected character {m.group(3)!r} in {text!r}')
            tokens.append(('op', m.group(3)))
    pos = 0

    def peek():
        return tokens[pos] if pos < len(tokens) else (None, None)

    def take(op):
        nonlocal pos
        if peek() == ('op', op):
            pos += 1
            return True
        return False

    def expr():
        a = term()
        while True:
            if take('+'):
                a = ('add', a, term())
            elif take('-'):
                a = ('sub', a, term())
            else:
                return a

    def term():
        a = unary()
        while True:
            if take('*'):
                a = ('mul', a, unary())
            elif take('/'):
                a = ('div', a, unary())
            else:
                return a

    def unary():
        return ('neg', unary()) if take('-') else power()

    def power():
        nonlocal pos
        a = atom()
        if not take('^'):
            return a
        sign = -1 if take('-') else 1
        kind, val = peek()
        if kind != 'int':
            raise ExprError(f'an exponent is an integer, in {text!r}')
        pos += 1
        return ('pow', a, sign * val)

    def atom():
        nonlocal pos
        kind, val = peek()
        if kind == 'name' and val in CALLS and pos + 1 < len(tokens) and tokens[pos + 1] == ('op', '('):
            if pos + 3 >= len(tokens) or tokens[pos + 2][0] != 'name' or tokens[pos + 3] != ('op', ')'):
                raise ExprError(f'{val}( ) takes the name of a kernel, in {text!r}')
            pos += 4
            return ('call', val, tokens[pos - 2][1])
        if (val in ('abs', 'sqrt', 'up') + INTEGERS + EXTREMES and kind == 'name' and pos + 1 < len(tokens)
                and tokens[pos + 1] == ('op', '(')):
            pos += 2
            a = expr()
            if val in EXTREMES:
                if not take(','):
                    raise ExprError(f'{val}( ) takes two arguments, in {text!r}')
                b = expr()
            if not take(')'):
                raise ExprError(f'missing ")" in {text!r}')
            return (val, a, b) if val in EXTREMES else (val, a)
        if kind == 'name' and pos + 1 < len(tokens) and tokens[pos + 1] == ('op', '['):
            if pos + 3 >= len(tokens) or tokens[pos + 2][0] != 'int' or tokens[pos + 3] != ('op', ']'):
                raise ExprError(f'{val}[ ] takes the index of a limb, in {text!r}')
            pos += 4
            return ('limb', val, tokens[pos - 2][1])
        if kind in ('int', 'name'):
            pos += 1
            return (kind, val)
        if take('('):
            a = expr()
            if not take(')'):
                raise ExprError(f'missing ")" in {text!r}')
            return a
        raise ExprError(f'expected a number, a name or "(" in {text!r}')

    tree = expr()
    if pos != len(tokens):
        raise ExprError(f'unexpected {tokens[pos][1]!r} in {text!r}')
    return tree


def names(tree):
    """The names a tree uses; a limb counts as the name of its group."""
    if tree[0] in ('name', 'limb'):
        return {tree[1]}
    if tree[0] in ('int', 'call'):
        return set()
    return set().union(*(names(t) for t in tree[1:] if isinstance(t, tuple)))


def uses_any(tree, kinds):
    """Whether a tree has a node of one of the kinds."""
    return tree[0] in kinds or any(uses_any(t, kinds) for t in tree[1:] if isinstance(t, tuple))


def limbs(tree):
    """The (group, index) of every limb a tree names."""
    if tree[0] == 'limb':
        return {tree[1:]}
    return set().union(*(limbs(t) for t in tree[1:] if isinstance(t, tuple)))


def limb_key(name, i):
    """The key of limb i of group `name` in the environment of `evaluate`."""
    return f'{name}[{i}]'


def calls(tree):
    """The (f, K) of every unit(K) and tiny(K) in a tree."""
    if tree[0] == 'call':
        return {tree[1:]}
    return set().union(*(calls(t) for t in tree[1:] if isinstance(t, tuple)))


def evaluate(tree, env, up=None):
    """The exact value of a tree, with each name bound to a Fraction in env (limb i of group s
    under limb_key(s, i)); `up` rounds up to the format, for a constant up(EXPR) inside an
    expression of a claim."""
    kind = tree[0]
    if kind == 'int':
        return Fraction(tree[1])
    if kind == 'name':
        if tree[1] not in env:
            raise ExprError(f'unknown name {tree[1]!r}')
        return env[tree[1]]
    if kind == 'limb':
        key = limb_key(tree[1], tree[2])
        if key not in env:
            raise ExprError(f'unknown limb {key!r}')
        return env[key]
    if kind == 'neg':
        return -evaluate(tree[1], env, up)
    if kind == 'abs':
        return abs(evaluate(tree[1], env, up))
    if kind == 'sqrt':
        raise ExprError('sqrt( ) is not a rational function: the callers bound it')
    if kind == 'up':
        if up is None:
            raise ExprError('up( ) is a constant of a format, and none is given')
        return up(evaluate(tree[1], env, up))
    if kind == 'call':
        key = f'{tree[1]}({tree[2]})'
        if key not in env:
            raise ExprError(f'unknown {key}')
        return env[key]
    if kind in INTEGERS:
        return Fraction(rounding(kind, evaluate(tree[1], env, up)))
    if kind in EXTREMES:
        a, b = evaluate(tree[1], env, up), evaluate(tree[2], env, up)
        return min(a, b) if kind == 'min' else max(a, b)
    if kind == 'pow':
        base = evaluate(tree[1], env, up)
        if base == 0 and tree[2] < 0:
            raise ExprError('division by zero')
        return base ** tree[2]
    a, b = evaluate(tree[1], env, up), evaluate(tree[2], env, up)
    if kind == 'add':
        return a + b
    if kind == 'sub':
        return a - b
    if kind == 'mul':
        return a * b
    if b == 0:
        raise ExprError('division by zero')
    return a / b


def rounding(kind, v):
    """The integer that the rounding `kind` of INTEGERS makes of the rational v."""
    if kind == 'floor':
        return math.floor(v)
    if kind == 'ceil':
        return math.ceil(v)
    if kind == 'trunc':
        return math.trunc(v)
    f = math.floor(v)
    d = v - f                       # in [0, 1)
    if d != Fraction(1, 2):
        return f + 1 if d > Fraction(1, 2) else f
    if kind == 'round_even':
        return f if f % 2 == 0 else f + 1
    return f + 1 if v > 0 else f    # round_away: the halfway case away from zero
