"""The description language of the generic kernels (experiments/upward-generic/GENERATOR.md): a
small subset of Gallina that the generator reads, checks and prints twice, as Rocq Fixpoints and as
a C++ template whose loops are expanded at compile time (glang_cpp.py).

The subset is a fixed set of constructs, each with one meaning in Rocq and one in C++ (the design
note lists them, to be audited once):
- definitions: Definition and Fixpoint with typed binders, in sections with list variables
  (Section, Variables, End), and Kernel: a definition on the two lanes of an interval, whose binders
  and lets name a pair and its two lanes, X{XU,XN};
- expressions: variables, applications, let (of a name or of a tuple pattern), if, match on lists,
  on nats and on tuples (with nested patterns, `as`, several scrutinees), fun, tuples, list
  literals, the infix ::, ++, - (on nats) and && (on static booleans), and %nat;
- the operations of the IEEE model (add_ru ... le0, pzero ... cnan, OPS below), the booleans
  (andb, orb, negb, true, false), the nats (O, S, numerals, Nat.pred, Nat.max, Nat.leb, Nat.ltb,
  -), and the lists (length, repeat, map, flat_map, seq, rev, fold_left, nth, hd, tl, combine, fst,
  snd);
- in a Kernel only: mk, swap, bcast0, bcast1 (pairs of lanes), all and any (both lanes' booleans).

Nothing else parses. A Kernel is printed to Rocq lane by lane (each pair becomes its two lanes, an
operation on pairs one operation per lane), which is the only translation that is not a
pretty-printing; the proofs of the kernels are proved on the printed model (proofs/gen/UpwardKModel.v,
upward_generic_proofs.py), and the tests check that it parses back to the projection.

The module has three parts: the parser (tokens, the AST), the type checker (types, and the three
kinds of booleans: static ones on nats, masks on floats, a kernel's scalars), and the Rocq printer.
"""
import re
from dataclasses import dataclass, field


class GlangError(Exception):
    pass


# ---------------------------------------------------------------------------------------------
# Tokens

_TOKEN = re.compile(r"""
    (?P<ws>\s+)
  | (?P<comment>\(\*)
  | (?P<num>[0-9]+)
  | (?P<id>[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*)
  | (?P<sym>:=|=>|::|\+\+|&&|->|'\(|[()\[\];,:|.%*{}@=<>!+-])
""", re.VERBOSE)


@dataclass
class Tok:
    kind: str      # 'id', 'num', 'sym', 'comment', 'eof'
    text: str
    line: int


def tokens(text, path='<description>'):
    out, i, line = [], 0, 1
    while i < len(text):
        m = _TOKEN.match(text, i)
        if not m:
            raise GlangError(f'{path}:{line}: unexpected character {text[i]!r}')
        kind = m.lastgroup
        if kind == 'comment':
            depth, j = 1, m.end()
            while depth:
                if j >= len(text):
                    raise GlangError(f'{path}:{line}: unterminated comment')
                if text.startswith('(*', j):
                    depth, j = depth + 1, j + 2
                elif text.startswith('*)', j):
                    depth, j = depth - 1, j + 2
                else:
                    j += 1
            out.append(Tok('comment', text[i:j], line))
            line += text.count('\n', i, j)
            i = j
            continue
        if kind != 'ws':
            out.append(Tok(kind, m.group(), line))
        line += m.group().count('\n')
        i = m.end()
    out.append(Tok('eof', '', line))
    return out


# ---------------------------------------------------------------------------------------------
# The AST. Nodes compare by structure (the tests compare the printed model, parsed again, with the
# projection so); the types the checker finds are kept apart (Checker.types, by id of node).

@dataclass(eq=True)
class Var:
    name: str


@dataclass(eq=True)
class Num:
    n: int


@dataclass(eq=True)
class App:
    fn: object
    args: list


@dataclass(eq=True)
class Let:
    pat: object        # PVar, PPair or (with tuple=True) PTuple
    val: object
    body: object
    tuple: bool = False


@dataclass(eq=True)
class If:
    cond: object
    then: object
    els: object


@dataclass(eq=True)
class Match:
    scruts: list
    clauses: list      # [(patterns, body)]


@dataclass(eq=True)
class Fun:
    params: list       # [(name, type or None)]
    body: object


@dataclass(eq=True)
class Tuple:
    items: list


@dataclass(eq=True)
class ListLit:
    items: list


@dataclass(eq=True)
class Infix:
    op: str            # '::', '++', '-', '&&'
    left: object
    right: object


@dataclass(eq=True)
class Scope:
    expr: object
    scope: str


# Patterns
@dataclass(eq=True)
class PVar:
    name: str


@dataclass(eq=True)
class PWild:
    pass


@dataclass(eq=True)
class PTuple:
    items: list


@dataclass(eq=True)
class PCons:
    head: object
    tail: object


@dataclass(eq=True)
class PList:
    items: list


@dataclass(eq=True)
class PCtor:
    name: str          # 'O' or 'S'
    args: list


@dataclass(eq=True)
class PAs:
    pat: object
    name: str


@dataclass(eq=True)
class PPair:
    name: str          # the pair (C++), its lanes (Rocq)
    u: str
    n: str


# Types
@dataclass(eq=True, frozen=True)
class TName:
    name: str          # float, bool, nat, state


@dataclass(eq=True, frozen=True)
class TList:
    elem: object


@dataclass(eq=True, frozen=True)
class TProd:
    items: tuple


@dataclass(eq=True, frozen=True)
class TArrow:
    args: tuple
    ret: object


@dataclass(eq=True, frozen=True)
class TPairOf:
    elem: object       # `pair T` in a Kernel's binders


# Declarations
@dataclass(eq=True)
class Binder:
    names: list        # names, or PPair in a Kernel
    type: object


@dataclass(eq=True)
class Decl:
    kind: str          # 'Definition', 'Fixpoint', 'Kernel'
    name: str
    binders: list
    ret: object
    body: object
    annots: list = field(default_factory=list)
    line: int = field(default=0, compare=False)


@dataclass(eq=True)
class SectionStart:
    name: str


@dataclass(eq=True)
class SectionEnd:
    name: str


@dataclass(eq=True)
class Variables:
    names: list
    type: object


@dataclass(eq=True)
class Comment:
    text: str


KEYWORDS = {'let', 'in', 'if', 'then', 'else', 'match', 'with', 'end', 'fun', 'as', 'Definition',
            'Fixpoint', 'Kernel', 'Section', 'End', 'Variables', 'Variable'}


# ---------------------------------------------------------------------------------------------
# The parser

class Parser:
    def __init__(self, text, path='<description>', lenient=False):
        self.toks = tokens(text, path)
        self.i = 0
        self.path = path
        self.lenient = lenient     # skip the sentences outside the subset (a hand-written model's header)

    # Tokens
    def peek(self, k=0):
        j, n = self.i, -1
        while True:
            t = self.toks[j]
            if t.kind != 'comment':
                n += 1
                if n == k:
                    return t
            if t.kind == 'eof':
                return t
            j += 1

    def next(self):
        while self.toks[self.i].kind == 'comment':
            self.i += 1
        t = self.toks[self.i]
        if t.kind != 'eof':
            self.i += 1
        return t

    def error(self, msg, tok=None):
        tok = tok or self.peek()
        raise GlangError(f'{self.path}:{tok.line}: {msg} (at {tok.text!r})')

    def at(self, text):
        t = self.peek()
        return t.kind in ('sym', 'id') and t.text == text

    def eat(self, text):
        if not self.at(text):
            self.error(f'expected {text!r}')
        return self.next()

    def ident(self):
        t = self.peek()
        if t.kind != 'id' or t.text in KEYWORDS:
            self.error('expected an identifier')
        return self.next().text

    # Sentences
    def file(self):
        items, annots = [], []
        while True:
            t = self.toks[self.i]
            if t.kind == 'eof':
                break
            if t.kind == 'comment':
                items.append(Comment(t.text))
                self.i += 1
                continue
            if self.at('@'):
                self.next()
                annots.append(self.ident())
                continue
            if self.at('Definition') or self.at('Fixpoint') or self.at('Kernel'):
                items.append(self.decl(annots))
                annots = []
            elif self.at('Section'):
                self.next()
                items.append(SectionStart(self.ident()))
                self.eat('.')
            elif self.at('End'):
                self.next()
                items.append(SectionEnd(self.ident()))
                self.eat('.')
            elif self.at('Variables'):
                self.next()
                names = []
                while not self.at(':'):
                    names.append(self.ident())
                self.eat(':')
                ty = self.type_()
                self.eat('.')
                items.append(Variables(names, ty))
            elif self.lenient:
                while not self.at('.'):
                    if self.peek().kind == 'eof':
                        self.error('unterminated sentence')
                    self.next()
                self.next()
            else:
                self.error('expected a definition, Section, End or Variables')
        if annots:
            self.error('annotation without a definition')
        return items

    def decl(self, annots):
        line = self.peek().line
        kind = self.next().text
        name = self.ident()
        binders = []
        while self.at('('):
            self.next()
            names = []
            while not self.at(':'):
                n = self.ident()
                if self.at('{'):
                    self.next()
                    u = self.ident()
                    self.eat(',')
                    v = self.ident()
                    self.eat('}')
                    names.append(PPair(n, u, v))
                else:
                    names.append(n)
            self.eat(':')
            ty = self.type_()
            self.eat(')')
            binders.append(Binder(names, ty))
        self.eat(':')
        ret = self.type_()
        self.eat(':=')
        body = self.expr()
        self.eat('.')
        return Decl(kind, name, binders, ret, body, list(annots), line)

    # Types: arrows (right), products (flat as written), list, pair, atoms
    def type_(self):
        t = self.type_prod()
        if self.at('->'):
            args = [t]
            while self.at('->'):
                self.next()
                args.append(self.type_prod())
            return TArrow(tuple(args[:-1]), args[-1])
        return t

    def type_prod(self):
        items = [self.type_app()]
        while self.at('*'):
            self.next()
            items.append(self.type_app())
        return items[0] if len(items) == 1 else TProd(tuple(items))

    def type_app(self):
        if self.at('list'):
            self.next()
            return TList(self.type_atom())
        if self.at('pair'):
            self.next()
            return TPairOf(self.type_atom())
        return self.type_atom()

    def type_atom(self):
        if self.at('('):
            self.next()
            t = self.type_()
            self.eat(')')
            return t
        name = self.ident()
        if name not in ('float', 'bool', 'nat', 'state'):
            self.error(f'unknown type {name}')
        return TName(name)

    # Expressions
    def expr(self):
        if self.at('let'):
            return self.let_()
        if self.at('if'):
            self.next()
            c = self.expr()
            self.eat('then')
            a = self.expr()
            self.eat('else')
            b = self.expr()
            return If(c, a, b)
        if self.at('fun'):
            self.next()
            params = []
            while not self.at('=>'):
                if self.at('('):
                    self.next()
                    names = []
                    while not self.at(':'):
                        names.append(self.ident())
                    self.eat(':')
                    ty = self.type_()
                    self.eat(')')
                    params += [(n, ty) for n in names]
                else:
                    params.append((self.ident(), None))
            self.eat('=>')
            return Fun(params, self.expr())
        return self.level60()

    def let_(self):
        self.eat('let')
        if self.at("'("):
            self.next()
            pat = PTuple(self.pat_items(')'))
            self.eat(')')
            self.eat(':=')
            val = self.expr()
            self.eat('in')
            return Let(pat, val, self.expr(), tuple=True)
        name = self.ident()
        if self.at('{'):
            self.next()
            u = self.ident()
            self.eat(',')
            v = self.ident()
            self.eat('}')
            pat = PPair(name, u, v)
        else:
            pat = PVar(name)
        self.eat(':=')
        val = self.expr()
        self.eat('in')
        return Let(pat, val, self.expr())

    def operand(self, parse):
        """An operand of an infix: let, if, match and fun extend as far right as they can."""
        if self.at('let') or self.at('if') or self.at('fun'):
            return self.expr()
        return parse()

    def level60(self):
        left = self.operand(self.level50)
        if self.at('::') or self.at('++'):
            op = self.next().text
            return Infix(op, left, self.operand(self.level60))
        return left

    def level50(self):
        left = self.operand(self.level40)
        while self.at('-'):
            self.next()
            left = Infix('-', left, self.operand(self.level40))
        return left

    def level40(self):
        left = self.operand(self.app)
        while self.at('&&'):
            self.next()
            left = Infix('&&', left, self.operand(self.app))
        return left

    def starts_atom(self):
        t = self.peek()
        if t.kind == 'num':
            return True
        if t.kind == 'id':
            return t.text not in KEYWORDS or t.text == 'match'
        return t.kind == 'sym' and t.text in ('(', '[')

    def app(self):
        f = self.atom()
        args = []
        while self.starts_atom():
            args.append(self.atom())
        return App(f, args) if args else f

    def atom(self):
        t = self.peek()
        if t.kind == 'num':
            self.next()
            e = Num(int(t.text))
        elif self.at('match'):
            e = self.match_()
        elif t.kind == 'id':
            e = Var(self.ident())
        elif self.at('('):
            self.next()
            items = [self.expr()]
            while self.at(','):
                self.next()
                items.append(self.expr())
            self.eat(')')
            e = items[0] if len(items) == 1 else Tuple(items)
            if len(items) == 1 and self.at('%'):
                self.next()
                e = Scope(e, self.ident())
        elif self.at('['):
            self.next()
            items = []
            if not self.at(']'):
                items.append(self.expr())
                while self.at(';'):
                    self.next()
                    items.append(self.expr())
            self.eat(']')
            e = ListLit(items)
        else:
            self.error('expected an expression')
        return e

    def match_(self):
        self.eat('match')
        scruts = [self.expr()]
        while self.at(','):
            self.next()
            scruts.append(self.expr())
        self.eat('with')
        clauses = []
        if not self.at('|'):
            self.error("expected '|'")
        while self.at('|'):
            self.next()
            pats = self.pat_items('=>')
            if len(pats) != len(scruts):
                self.error(f'{len(pats)} patterns for {len(scruts)} scrutinees')
            self.eat('=>')
            clauses.append((pats, self.expr()))
        self.eat('end')
        return Match(scruts, clauses)

    # Patterns
    def pat_items(self, stop):
        items = [self.pattern()]
        while self.at(','):
            self.next()
            items.append(self.pattern())
        return items

    def pattern(self):
        return self.pat60()

    def pat60(self):
        h = self.pat_app()
        if self.at('::'):
            self.next()
            return PCons(h, self.pat60())
        return h

    # `as` binds as in Rocq (its pattern10): tighter than ::, so that a :: b :: _ as z is
    # a :: b :: (_ as z), and S n as m is (S n) as m (checked with Rocq 9.0).
    def pat_app(self):
        if self.at('S'):
            self.next()
            p = PCtor('S', [self.pat_atom()])
        else:
            p = self.pat_atom()
        while self.at('as'):
            self.next()
            p = PAs(p, self.ident())
        return p

    def pat_atom(self):
        t = self.peek()
        if self.at('_'):
            self.next()
            return PWild()
        if self.at('O'):
            self.next()
            return PCtor('O', [])
        if t.kind == 'id':
            name = self.ident()
            if self.at('{'):
                self.next()
                u = self.ident()
                self.eat(',')
                v = self.ident()
                self.eat('}')
                return PPair(name, u, v)
            return PVar(name)
        if self.at('('):
            self.next()
            items = self.pat_items(')')
            self.eat(')')
            return items[0] if len(items) == 1 else PTuple(items)
        if self.at('['):
            self.next()
            items = []
            if not self.at(']'):
                items.append(self.pattern())
                while self.at(';'):
                    self.next()
                    items.append(self.pattern())
            self.eat(']')
            return PList(items)
        self.error('expected a pattern')


def parse(text, path='<description>', lenient=False):
    return Parser(text, path, lenient).file()


def definitions(items):
    """(the section path, the declaration) of each definition, and (section, Variables) of each
    section variable, in order: what the comparison of two models compares."""
    out, path = [], []
    for it in items:
        if isinstance(it, SectionStart):
            path.append(it.name)
        elif isinstance(it, SectionEnd):
            if not path or path[-1] != it.name:
                raise GlangError(f'End {it.name} closes no open section')
            path.pop()
        elif isinstance(it, (Decl, Variables)):
            out.append((tuple(path), it))
    return out


# ---------------------------------------------------------------------------------------------
# Types of the checker. A bool is of one of three kinds: 's' static (computed from nats: an
# `if constexpr` in C++), 'm' a mask (from floats, per lane: a select), 'k' a kernel's scalar (one
# boolean for both lanes: a branch).

@dataclass(eq=True, frozen=True)
class T:
    k: str             # 'float', 'nat', 'bool', 'list', 'tuple', 'fun', 'pair'
    a: object = None   # bool: kind; list, pair: element; tuple: items; fun: (args, ret)


FLOAT = T('float')
NAT = T('nat')
BS, BM, BK = T('bool', 's'), T('bool', 'm'), T('bool', 'k')


def tlist(t):
    return T('list', t)


def ttuple(items):
    return T('tuple', tuple(items))


def tfun(args, ret):
    return T('fun', (tuple(args), ret))


def tpair(t):
    return T('pair', t)


def incomplete(t):
    if t is None:
        return True
    if t.k in ('list', 'pair'):
        return incomplete(t.a)
    if t.k == 'tuple':
        return any(incomplete(x) for x in t.a)
    return False


def is_static(t):
    if t.k in ('nat',):
        return True
    if t.k == 'bool':
        return t.a == 's'
    if t.k == 'list':
        return is_static(t.a)
    if t.k == 'tuple':
        return all(is_static(x) for x in t.a)
    return False


def has_pair(t):
    if t.k == 'pair':
        return True
    if t.k == 'tuple':
        return any(has_pair(x) for x in t.a)
    return False


def show(t):
    if t.k == 'bool':
        return {'s': 'bool(static)', 'm': 'bool(mask)', 'k': 'bool(scalar)', None: 'bool'}[t.a]
    if t.k == 'list':
        return f'list {show(t.a)}'
    if t.k == 'tuple':
        return '(' + ' * '.join(show(x) for x in t.a) + ')'
    if t.k == 'fun':
        return '(' + ' -> '.join(show(x) for x in t.a[0] + (t.a[1],)) + ')'
    if t.k == 'pair':
        return f'pair {show(t.a)}'
    return t.k


# The operations of the IEEE model: name -> (arity, result: 'float' or 'mask'). Their meaning is
# the Notation of the Rocq model (upward_generic_proofs.NOTATIONS) and the policy's function of the C++
# prelude (glang_cpp.OPS): the design note's table, audited once.
OPS = {
    'add_ru': (2, 'float'), 'sub_ru': (2, 'float'), 'mul_ru': (2, 'float'),
    'fma_ru': (3, 'float'), 'fms_ru': (3, 'float'),
    'min_nl': (2, 'float'), 'max_nl': (2, 'float'),
    'fabs': (1, 'float'), 'fneg': (1, 'float'),
    'fle': (2, 'mask'), 'flt': (2, 'mask'), 'feq': (2, 'mask'), 'unord': (2, 'mask'), 'le0': (1, 'mask'),
}
CONSTS = {'pzero', 'pinf', 'cmax', 'cnan'}
PAIR_OPS = {'mk', 'swap', 'bcast0', 'bcast1', 'all', 'any'}
LIST_FUNS = {'length', 'repeat', 'map', 'flat_map', 'seq', 'rev', 'fold_left', 'nth', 'hd', 'tl', 'combine',
             'fst', 'snd'}
BOOL_FUNS = {'andb', 'orb', 'negb'}
ARITY = {'length': 1, 'repeat': 2, 'hd': 2, 'nth': 3, 'tl': 1, 'rev': 1, 'combine': 2, 'fst': 1, 'snd': 1,
         'seq': 2}
NAT_FUNS = {'S', 'Nat.pred', 'Nat.max', 'Nat.leb', 'Nat.ltb'}
BUILTINS = set(OPS) | CONSTS | PAIR_OPS | LIST_FUNS | BOOL_FUNS | NAT_FUNS | {'O', 'true', 'false'}


def resolve_type(ty, kernel, binder=False):
    """The checker's type of a written type. bool: a mask in a lane function, a kernel's scalar in a
    Kernel. state: pair (list float). `pair T`: a pair of T (a Kernel's binders)."""
    if isinstance(ty, TName):
        if ty.name == 'float':
            return FLOAT
        if ty.name == 'nat':
            return NAT
        if ty.name == 'bool':
            return BK if kernel else BM
        if ty.name == 'state':
            if not kernel:
                raise GlangError('state outside a Kernel')
            return tpair(tlist(FLOAT))
    if isinstance(ty, TList):
        return tlist(resolve_type(ty.elem, kernel))
    if isinstance(ty, TProd):
        return ttuple([resolve_type(x, kernel) for x in ty.items])
    if isinstance(ty, TArrow):
        return tfun([resolve_type(x, False) for x in ty.args], resolve_type(ty.ret, False))
    if isinstance(ty, TPairOf):
        if not kernel:
            raise GlangError('pair outside a Kernel')
        return tpair(resolve_type(ty.elem, kernel))
    raise GlangError(f'unknown type {ty!r}')


def lane(t):
    """The type of one lane of a value of type t (a pair: its element; a tuple: lane by lane)."""
    if t.k == 'pair':
        return t.a
    if t.k == 'tuple':
        return ttuple([lane(x) for x in t.a])
    return t


def lift(t):
    """The type of an operation's result applied lane by lane to pairs."""
    if t.k == 'tuple':
        return ttuple([lift(x) for x in t.a])
    return tpair(t)


# ---------------------------------------------------------------------------------------------
# The checker

@dataclass
class FunInfo:
    name: str
    params: list       # types, section variables first
    ret: object
    kernel: bool
    section: tuple     # the section variables it takes (names), in order
    decl: object


class Checker:
    """Types every node of the description (self.types, by id of node) and the functions
    (self.funs). Refuses what the printers cannot print with the meaning the design note gives."""

    def __init__(self, items):
        self.items = items
        self.types = {}            # id(node) -> T
        self.funs = {}             # name -> FunInfo
        self.lane_names = {}       # id(Var node) -> (pair name, lane index) for a lane of a pair
        self.calls = {}            # id(App node) -> 'lifted', 'kernel', 'lane', 'local', 'builtin'
        self.binder_names = {}     # id(Decl) -> [(name, T)] in order (section variables excluded)
        self.section_vars = {}     # section name -> [(name, T)]
        self.decl_section = {}     # id(Decl) -> section name or None
        self.check_all()

    def error(self, msg, decl=None):
        decl = decl if decl is not None else getattr(self, 'cur', None)
        where = f'line {decl.line}, {decl.name}: ' if decl is not None else ''
        raise GlangError(where + msg)

    def check_all(self):
        path = []
        for it in self.items:
            if isinstance(it, SectionStart):
                path.append(it.name)
                self.section_vars.setdefault(it.name, [])
            elif isinstance(it, SectionEnd):
                path.pop()
            elif isinstance(it, Variables):
                if not path:
                    raise GlangError('Variables outside a section')
                t = resolve_type(it.type, False)
                self.section_vars[path[-1]] += [(n, t) for n in it.names]
            elif isinstance(it, Decl):
                self.check_decl(it, path[-1] if path else None)

    def check_decl(self, d, section):
        kernel = d.kind == 'Kernel'
        if d.name in self.funs or d.name in BUILTINS:
            self.error('defined twice, or the name of a builtin', d)
        for a in d.annots:
            if a not in ('cold',):
                self.error(f'unknown annotation @{a}', d)
        env = {}
        svars = self.section_vars.get(section, []) if section else []
        for n, t in svars:
            env[n] = t
        params = []
        for b in d.binders:
            t = resolve_type(b.type, kernel)
            for n in b.names:
                if isinstance(n, PPair):
                    if t.k != 'pair':
                        self.error(f'{n.name}{{..}} names a pair, of type {show(t)}', d)
                    env[n.name] = t
                    env[n.u] = ('lane', n.name, 0, t.a)
                    env[n.n] = ('lane', n.name, 1, t.a)
                    params.append((n.name, t))
                else:
                    if t.k == 'pair':
                        self.error(f'{n}: a pair binder names its lanes, {n}{{..,..}}', d)
                    env[n] = t
                    params.append((n, t))
        ret = resolve_type(d.ret, kernel)
        self.binder_names[id(d)] = params
        self.decl_section[id(d)] = section
        # Section variables taken: those used, directly or through the section's earlier functions
        # (Rocq's rule), in their order.
        info = FunInfo(d.name, [t for _, t in params], ret, kernel, (), d)
        if d.kind == 'Fixpoint':
            self.funs[d.name] = info
        self.cur = d
        self.kernel = kernel
        self.used_svars = set()
        self.svar_names = {n for n, _ in svars}
        body_t = self.check(d.body, env, ret)
        if not self.compatible(body_t, ret):
            self.error(f'the body is of type {show(body_t)}, not {show(ret)}', d)
        taken = tuple(n for n, _ in svars if n in self.used_svars)
        svar_types = dict(svars)
        info.section = taken
        info.params = [svar_types[n] for n in taken] + [t for _, t in params]
        self.funs[d.name] = info
        self.cur = None

    # The values a type accepts: a mono value where a pair is expected (both lanes the same), and
    # a mask where a scalar is expected in a Kernel (a mono comparison: one value of both lanes).
    def compatible(self, got, want):
        if got == want:
            return True
        if got.k == 'list' and want.k == 'list' and got.a is None:
            return True
        if got.k == 'bool' and want.k == 'bool' and want.a is None:
            return True
        if want.k == 'pair' and got.k != 'pair':
            return self.compatible(got, want.a)
        if got.k == 'list' and want.k == 'list':
            return self.compatible(got.a, want.a)
        if got.k == 'tuple' and want.k == 'tuple' and len(got.a) == len(want.a):
            return all(self.compatible(g, w) for g, w in zip(got.a, want.a))
        if got.k == 'fun' and want.k == 'fun':
            return got == want
        return False

    def record(self, node, t):
        self.types[id(node)] = t
        return t

    def check(self, e, env, want=None):
        return self.record(e, self._check(e, env, want))

    def var_type(self, e, env):
        name = e.name
        if name in env:
            t = env[name]
            if isinstance(t, tuple):              # a lane of a pair: a mono value
                self.lane_names[id(e)] = (t[1], t[2])
                return t[3]
            if name in self.svar_names:
                self.used_svars.add(name)
            return t
        if name in CONSTS:
            return FLOAT
        if name == 'O':
            return NAT
        if name in self.funs:
            f = self.funs[name]
            self.note_call(f)
            if f.section:
                self.error(f'{name} takes the section variables {f.section}: apply it')
            return tfun(f.params, f.ret)
        if name in OPS:
            n, r = OPS[name]
            return tfun([FLOAT] * n, BM if r == 'mask' else FLOAT)
        self.error(f'unknown name {name}', self.cur)

    def note_call(self, f):
        sec = self.decl_section.get(id(self.cur))
        fsec = self.decl_section.get(id(f.decl))
        if f.section and sec is not None and sec == fsec:
            self.used_svars.update(f.section)

    def _check(self, e, env, want):
        if isinstance(e, Var):
            if e.name in ('true', 'false'):
                if want is not None and want.k == 'bool' and want.a is not None:
                    return want
                if want is not None and want.k == 'pair' and want.a.k == 'bool':
                    return want.a
                return BS
            return self.var_type(e, env)
        if isinstance(e, Num):
            return NAT
        if isinstance(e, Scope):
            if e.scope != 'nat':
                self.error(f'scope %{e.scope}')
            t = self.check(e.expr, env, NAT)
            if t != NAT:
                self.error('%nat on a value that is not a nat')
            return t
        if isinstance(e, Let):
            vt = self.check(e.val, env, None)
            env2 = dict(env)
            self.bind(e.pat, vt, env2)
            return self.check(e.body, env2, want)
        if isinstance(e, If):
            ct = self.check(e.cond, env, None)
            if ct.k == 'pair' and ct.a.k == 'bool':
                kind = 'pairmask'
            elif ct.k == 'bool':
                kind = ct.a
                if self.kernel and kind == 'm':
                    self.error('a mask in a Kernel: compare monos (a scalar) or pairs (all, any)')
            else:
                self.error(f'if on {show(ct)}')
            at = self.check(e.then, env, want)
            bt = self.check(e.els, env, want if want is not None else at)
            t = self.join(at, bt)
            if t is None:
                self.error(f'if: the branches are of types {show(at)} and {show(bt)}')
            if at != t and not incomplete(t):
                self.check(e.then, env, t)
            if kind == 'pairmask' and t.k != 'pair':
                t = tpair(t)
            if kind == 'pairmask':
                self.check_sel(t.a)
            elif kind == 'm':
                self.check_sel(t)
            return t
        if isinstance(e, Match):
            sts = [self.check(s, env, None) for s in e.scruts]
            out = None
            for pats, body in e.clauses:
                env2 = dict(env)
                for p, st in zip(pats, sts):
                    if st.k == 'pair' or st.k == 'fun' or (st.k == 'bool'):
                        self.error(f'match on {show(st)}')
                    self.bind(p, st, env2)
                bt = self.check(body, env2, want if want is not None else out)
                j = bt if out is None else self.join(out, bt)
                if j is None:
                    self.error(f'match: clauses of types {show(out)} and {show(bt)}')
                out = j
            if incomplete(out):
                return out
            for pats, body in e.clauses:
                if self.types.get(id(body)) != out:
                    env2 = dict(env)
                    for p, st in zip(pats, sts):
                        self.bind(p, st, env2)
                    self.check(body, env2, out)
            return out
        if isinstance(e, Fun):
            if want is not None and want.k == 'fun' and len(want.a[0]) == len(e.params):
                ptys = list(want.a[0])
            else:
                ptys = [None] * len(e.params)
            env2 = dict(env)
            args = []
            for (n, ty), pt in zip(e.params, ptys):
                t = resolve_type(ty, False) if ty is not None else pt
                if t is None:
                    self.error(f'fun: the type of {n} is not known here')
                env2[n] = t
                args.append(t)
            saved = self.kernel
            self.kernel = False                    # a fun is a lane function, in a Kernel too
            rt = self.check(e.body, env2, want.a[1] if want is not None and want.k == 'fun' else None)
            self.kernel = saved
            return tfun(args, rt)
        if isinstance(e, Tuple):
            wants = want.a if want is not None and want.k == 'tuple' and len(want.a) == len(e.items) else \
                [None] * len(e.items)
            return ttuple([self.check(x, env, w) for x, w in zip(e.items, wants)])
        if isinstance(e, ListLit):
            el = None
            if want is not None:
                w = want.a if want.k == 'pair' else want
                if w.k == 'list':
                    el = w.a
            ts = [self.check(x, env, el) for x in e.items]
            for t in ts:
                el = t if el is None else self.join(el, t)
                if el is None:
                    self.error('a list of values of different types')
            if any(t.k == 'pair' for t in ts):
                self.error('a list literal of pairs: write it per lane with mk')
            return tlist(el)
        if isinstance(e, Infix):
            return self.check_infix(e, env, want)
        if isinstance(e, App):
            return self.check_app(e, env, want)
        self.error(f'unknown node {e!r}')

    def check_sel(self, t):
        """A select (on a mask) chooses between values of the lanes: floats, lists, tuples of
        them; not statics, functions or scalars."""
        if t.k in ('float',):
            return
        if t.k == 'list' and not is_static(t):
            return self.check_sel(t.a)
        if t.k == 'tuple':
            for x in t.a:
                self.check_sel(x)
            return
        self.error(f'a select on a mask between values of type {show(t)}')

    def join(self, a, b):
        if a == b:
            return a
        if a.k == 'list' and b.k == 'list' and (a.a is None or b.a is None):
            return a if b.a is None else b
        if a.k == 'pair' and b.k != 'pair' and self.compatible(b, a.a):
            return a
        if b.k == 'pair' and a.k != 'pair' and self.compatible(a, b.a):
            return b
        if a.k == 'tuple' and b.k == 'tuple' and len(a.a) == len(b.a):
            items = [self.join(x, y) for x, y in zip(a.a, b.a)]
            return None if None in items else ttuple(items)
        return None

    def bind(self, p, t, env):
        if isinstance(p, PVar):
            if t.k == 'pair':
                self.error(f'{p.name} binds a pair: name its lanes, {p.name}{{..,..}}')
            env[p.name] = t
        elif isinstance(p, PPair):
            if t.k != 'pair':
                self.error(f'{p.name}{{..}} binds a value of type {show(t)}, not a pair')
            env[p.name] = t
            env[p.u] = ('lane', p.name, 0, t.a)
            env[p.n] = ('lane', p.name, 1, t.a)
        elif isinstance(p, PWild):
            pass
        elif isinstance(p, PTuple):
            if t.k != 'tuple' or len(t.a) != len(p.items):
                self.error(f'a pattern of {len(p.items)} items on {show(t)}')
            for q, x in zip(p.items, t.a):
                self.bind(q, x, env)
        elif isinstance(p, PCons):
            if t.k != 'list':
                self.error(f':: on {show(t)}')
            self.bind(p.head, t.a, env)
            self.bind(p.tail, t, env)
        elif isinstance(p, PList):
            if t.k != 'list':
                self.error(f'a list pattern on {show(t)}')
            for q in p.items:
                self.bind(q, t.a, env)
        elif isinstance(p, PCtor):
            if t != NAT:
                self.error(f'{p.name} on {show(t)}')
            for q in p.args:
                self.bind(q, NAT, env)
        elif isinstance(p, PAs):
            self.bind(p.pat, t, env)
            env[p.name] = t
        else:
            self.error(f'unknown pattern {p!r}')

    def check_infix(self, e, env, want):
        if e.op in ('::', '++'):
            wl = want
            if e.op == '::':
                hw = None
                if want is not None:
                    w = want.a if want.k == 'pair' else want
                    hw = w.a if w.k == 'list' else None
                ht = self.check(e.left, env, hw)
                tt = self.check(e.right, env, want if want is not None else None)
                lh, lt = lane(ht), lane(tt)
                if lt.k != 'list' or not self.compatible(lh, lt.a) and not self.compatible(lt.a, lh):
                    self.error(f':: of {show(ht)} on {show(tt)}')
                res = tlist(self.join(lh, lt.a) or lh)
            else:
                at = self.check(e.left, env, wl)
                bt = self.check(e.right, env, wl)
                la, lb = lane(at), lane(bt)
                j = self.join(la, lb)
                if la.k != 'list' or j is None:
                    self.error(f'++ of {show(at)} and {show(bt)}')
                res = j
                ht, tt = at, bt
            if ht.k == 'pair' or tt.k == 'pair':
                if not self.kernel:
                    self.error('pairs outside a Kernel')
                self.calls[id(e)] = 'lifted'
                return tpair(res)
            return res
        if e.op == '-':
            a = self.check(e.left, env, NAT)
            b = self.check(e.right, env, NAT)
            if a != NAT or b != NAT:
                self.error('- on values that are not nats')
            return NAT
        if e.op == '&&':
            a = self.check(e.left, env, BS)
            b = self.check(e.right, env, BS)
            if a != BS or b != BS:
                self.error('&& on booleans that are not static (andb is the operation on masks)')
            return BS
        self.error(f'unknown infix {e.op}')

    def check_app(self, e, env, want):
        if not isinstance(e.fn, Var):
            self.error('an application of an expression that is not a name')
        name = e.fn.name
        args = e.args
        local = name in env and not isinstance(env[name], tuple) and env[name].k == 'fun'
        if not local and name not in BUILTINS and name not in self.funs:
            self.error(f'unknown function {name}', self.cur)
        self.record(e.fn, T('fun', None))
        if name in PAIR_OPS and not local:
            if not self.kernel:
                self.error(f'{name} outside a Kernel')
            self.calls[id(e)] = 'builtin'
            ts = [self.check(a, env, None) for a in args]
            if name == 'mk':
                if len(ts) != 2 or any(t.k == 'pair' for t in ts) or self.join(ts[0], ts[1]) is None:
                    self.error('mk takes two mono values of one type')
                return tpair(self.join(ts[0], ts[1]))
            if len(ts) != 1 or ts[0].k != 'pair':
                self.error(f'{name} takes a pair')
            if name in ('all', 'any'):
                if ts[0].a.k != 'bool':
                    self.error(f'{name} takes a pair of booleans')
                return BK
            return ts[0]
        # Higher-order builtins: their functions' parameter types come from the other arguments.
        if name in ('map', 'flat_map', 'fold_left') and not local:
            return self.check_hof(e, name, env)
        if local:
            ft = env[name]
            ptys, rt = ft.a
            kind = 'local'
        elif name in self.funs:
            f = self.funs[name]
            self.note_call(f)
            ptys, rt = f.params, f.ret
            kind = 'kernel' if f.kernel else 'lane'
            sec = self.decl_section.get(id(self.cur))
            fsec = self.decl_section.get(id(f.decl))
            if f.section and sec == fsec and sec is not None:
                ptys = ptys[len(f.section):]     # inside the section: implicit
            if f.kernel and not self.kernel:
                self.error(f'{name} is a Kernel, called from a lane function')
        else:
            if name in ARITY and len(args) != ARITY[name]:
                self.error(f'{name} takes {ARITY[name]} arguments, here {len(args)}', self.cur)
            ptys, rt = self.builtin_sig(name, args, env)
            kind = 'builtin'
        if len(args) != len(ptys):
            self.error(f'{name} takes {len(ptys)} arguments, here {len(args)}', self.cur)
        ts = [self.check(a, env, p) for a, p in zip(args, ptys)]
        if kind == 'builtin' and name in ('repeat', 'hd', 'nth', 'tl', 'length', 'rev', 'combine', 'fst',
                                          'snd'):
            ptys, rt = self.builtin_sig(name, args, env, ts)
        if kind == 'kernel':
            for t, p in zip(ts, ptys):
                if not self.compatible(t, p):
                    self.error(f'{name}: an argument of type {show(t)} for {show(p)}', self.cur)
            self.calls[id(e)] = 'kernel'
            return rt
        if any(t.k == 'pair' for t in ts):
            if not self.kernel:
                self.error(f'{name}: pairs outside a Kernel')
            for t, p in zip(ts, ptys):
                if not self.compatible(lane(t), p):
                    self.error(f'{name}: an argument of type {show(t)} for {show(p)}', self.cur)
            self.calls[id(e)] = 'lifted'
            if rt.k == 'bool' and rt.a is None:
                rt = BM
            return lift(rt)
        for t, p in zip(ts, ptys):
            if not self.compatible(t, p) and not (p.k == 'bool' and t.k == 'bool'):
                self.error(f'{name}: an argument of type {show(t)} for {show(p)}', self.cur)
        self.calls[id(e)] = kind
        if self.kernel and rt.k == 'bool' and rt.a == 'm':
            return BK                         # a comparison of monos in a Kernel: one scalar
        if rt.k == 'bool' and rt.a is None:
            kinds = {t.a for t in ts if t.k == 'bool'}
            if len(kinds) != 1:
                self.error(f'{name} on booleans of kinds {kinds}')
            k = kinds.pop()
            if self.kernel and k == 'm':
                k = 'k'
            return T('bool', k)
        return rt

    def builtin_sig(self, name, args, env, ts=None):
        if name in OPS:
            n, r = OPS[name]
            return [FLOAT] * n, (BM if r == 'mask' else FLOAT)
        if name in ('andb', 'orb'):
            return [T('bool'), T('bool')], T('bool')
        if name == 'negb':
            return [T('bool')], T('bool')
        if name == 'S' or name == 'Nat.pred':
            return [NAT], NAT
        if name == 'Nat.max':
            return [NAT, NAT], NAT
        if name in ('Nat.leb', 'Nat.ltb'):
            return [NAT, NAT], BS
        if name == 'seq':
            return [NAT, NAT], tlist(NAT)
        if ts is None:      # first pass: the types of the arguments, then the signature
            return [None] * len(args), None
        lt = [lane(t) for t in ts]
        if name == 'length':
            return [lt[0]], NAT
        if name == 'repeat':
            return [lt[0], NAT], tlist(lt[0])
        if name == 'hd':
            return [lt[0], tlist(lt[0])], lt[0]
        if name == 'nth':
            return [NAT, lt[1], lt[1].a], lt[1].a
        if name == 'tl' or name == 'rev':
            return [lt[0]], lt[0]
        if name == 'combine':
            return [lt[0], lt[1]], tlist(ttuple([lt[0].a, lt[1].a]))
        if name == 'fst':
            return [lt[0]], lt[0].a[0]
        if name == 'snd':
            return [lt[0]], lt[0].a[1]
        self.error(f'unknown builtin {name}')

    def check_hof(self, e, name, env):
        args = e.args
        self.calls[id(e)] = 'builtin'
        if name in ('map', 'flat_map'):
            if len(args) != 2:
                self.error(f'{name} takes 2 arguments')
            lt = self.check(args[1], env, None)
            el = lane(lt)
            if el.k != 'list':
                self.error(f'{name} on {show(lt)}')
            ft = self.check(args[0], env, tfun([el.a], None))
            if ft.k != 'fun' or len(ft.a[0]) != 1:
                self.error(f'{name} of {show(ft)}')
            rt = ft.a[1]
            if self.kernel and rt.k == 'bool' and rt.a == 'm' and lt.k != 'pair':
                self.error(f'{name}: a list of masks in a Kernel')
            res = tlist(rt) if name == 'map' else rt
            if name == 'flat_map' and rt.k != 'list':
                self.error('flat_map of a function that does not return a list')
            if lt.k == 'pair':
                self.calls[id(e)] = 'lifted'
                return tpair(res)
            return res
        # fold_left f l init
        if len(args) != 3:
            self.error('fold_left takes 3 arguments')
        lt = self.check(args[1], env, None)
        it = self.check(args[2], env, None)
        if lt.k == 'pair' or it.k == 'pair':
            self.error('fold_left on pairs: write it in a lane function')
        if lt.k != 'list':
            self.error(f'fold_left on {show(lt)}')
        ft = self.check(args[0], env, tfun([it, lt.a], it))
        if ft.k != 'fun' or ft.a[1] != it:
            self.error(f'fold_left of {show(ft)}')
        return it


def check(items):
    return Checker(items)


# ---------------------------------------------------------------------------------------------
# The projection of a Kernel onto its lanes: the Kernel as the Definition the Rocq model has, two
# lanes per pair. The only translation of the Rocq side that is not a pretty-printing, one rule
# per construct:
# - a binder or a let X{XU,XN} of a pair is two binders or lets, XU and XN (a let of a Kernel's
#   result, which is a Rocq pair: one let of the pattern (XU, XN));
# - an operation applied to pairs (a lifted call) is the operation on lane 0, then on lane 1, each
#   with the lane's operands (a mono value is the same in both lanes);
# - mk a b is the lanes a and b; swap X is XN, XU; bcast0 X is XU, XU; bcast1 X is XN, XN;
# - all m is andb m_u m_n, any m is orb m_u m_n;
# - an if on a scalar of pairs is an if per lane on that scalar; an if on a pair of masks is, in
#   lane i, an if on the mask's lane i;
# - a Kernel called with a pair takes its two lanes as two arguments (a mono value twice);
# - a Kernel's result of type `pair T` is the Rocq pair (lane 0, lane 1).

def proj_type(ty):
    if isinstance(ty, TName) and ty.name == 'state':
        return TProd((TList(TName('float')), TList(TName('float'))))
    if isinstance(ty, TPairOf):
        e = proj_type(ty.elem)
        return TProd((e, e))
    if isinstance(ty, TProd):
        return TProd(tuple(proj_type(x) for x in ty.items))
    if isinstance(ty, TList):
        return TList(proj_type(ty.elem))
    return ty


def lane_type(ty):
    """The Rocq type of one lane of a pair binder's type."""
    if isinstance(ty, TName) and ty.name == 'state':
        return TList(TName('float'))
    if isinstance(ty, TPairOf):
        return ty.elem
    return ty


class Projector:
    def __init__(self, checker):
        self.c = checker
        self.lanes_of = {}

    def ty(self, e):
        return self.c.types[id(e)]

    def decl(self, d):
        if d.kind != 'Kernel':
            return d
        self.lanes_of = {}
        binders = []
        for b in d.binders:
            names = []
            for n in b.names:
                if isinstance(n, PPair):
                    names += [n.u, n.n]
                    self.lanes_of[n.name] = (n.u, n.n)
                else:
                    names.append(n)
            binders.append(Binder(names, lane_type(b.type)))
        return Decl('Definition', d.name, binders, proj_type(d.ret), self.result(d.body), [], d.line)

    def pat_lane(self, p, i):
        if isinstance(p, PPair):
            return PVar((p.u, p.n)[i])
        if isinstance(p, PTuple):
            return PTuple([self.pat_lane(q, i) for q in p.items])
        return p

    def pat_packed(self, p):
        if isinstance(p, PPair):
            self.lanes_of[p.name] = (p.u, p.n)
            return PTuple([PVar(p.u), PVar(p.n)])
        if isinstance(p, PTuple):
            return PTuple([self.pat_packed(q) for q in p.items])
        return p

    def note_pairs(self, p):
        if isinstance(p, PPair):
            self.lanes_of[p.name] = (p.u, p.n)
        elif isinstance(p, PTuple):
            for q in p.items:
                self.note_pairs(q)

    def is_kernel_call(self, e):
        return isinstance(e, App) and self.c.calls.get(id(e)) == 'kernel'

    def result(self, e):
        """A Kernel's body: its let spine, then its result (a pair as the Rocq pair)."""
        if isinstance(e, Let):
            vt = self.ty(e.val)
            if not has_pair(vt):
                return Let(e.pat, self.mono(e.val), self.result(e.body), e.tuple)
            if self.is_kernel_call(e.val):
                pat = self.pat_packed(e.pat)
                return Let(pat, self.mono(e.val), self.result(e.body), True)
            self.note_pairs(e.pat)
            if isinstance(e.pat, PPair):
                u, n = self.lanes(e.val)
                return Let(PVar(e.pat.u), u, Let(PVar(e.pat.n), n, self.result(e.body)))
            if isinstance(e.pat, PTuple) and isinstance(e.val, App) and self.c.calls.get(id(e.val)) == 'lifted':
                u, n = self.lanes(e.val)
                return Let(self.pat_lane(e.pat, 0), u, Let(self.pat_lane(e.pat, 1), n, self.result(e.body), True),
                           True)
            raise GlangError(f'a let of {show(vt)} that is not a lifted call or a Kernel')
        return self.packed(e)

    def packed(self, e):
        """An expression whose value is a Rocq value: a pair as the Rocq pair (u, n)."""
        t = self.ty(e)
        if not has_pair(t):
            return self.mono(e)
        if self.is_kernel_call(e):
            return self.mono(e)
        if t.k == 'pair':
            u, n = self.lanes(e)
            return Tuple([u, n])
        if isinstance(e, Tuple):
            return Tuple([self.packed(x) for x in e.items])
        raise GlangError(f'a value of {show(t)} that is not a tuple, a pair or a Kernel\'s call')

    def lane_of(self, e, i):
        if self.ty(e).k == 'pair':
            return self.lanes(e)[i]
        return self.mono(e)

    def lanes(self, e):
        """(lane 0, lane 1) of a pair-valued expression."""
        t = self.ty(e)
        if not has_pair(t):
            m = self.mono(e)
            return m, m
        if isinstance(e, Var):
            u, n = self.lanes_of[e.name]
            return Var(u), Var(n)
        kind = self.c.calls.get(id(e))
        if isinstance(e, App) and kind == 'builtin' and e.fn.name in PAIR_OPS:
            f = e.fn.name
            if f == 'mk':
                return self.mono(e.args[0]), self.mono(e.args[1])
            u, n = self.lanes(e.args[0])
            return {'swap': (n, u), 'bcast0': (u, u), 'bcast1': (n, n)}[f]
        if isinstance(e, App) and kind == 'lifted':
            return tuple(App(Var(e.fn.name), [self.lane_of(a, i) for a in e.args]) for i in (0, 1))
        if isinstance(e, Infix) and self.c.calls.get(id(e)) == 'lifted':
            return tuple(Infix(e.op, self.lane_of(e.left, i), self.lane_of(e.right, i)) for i in (0, 1))
        if isinstance(e, If):
            ct = self.ty(e.cond)
            if ct.k == 'pair':
                cu, cn = self.lanes(e.cond)
                return (If(cu, self.lane_of(e.then, 0), self.lane_of(e.els, 0)),
                        If(cn, self.lane_of(e.then, 1), self.lane_of(e.els, 1)))
            c = self.mono(e.cond)
            return tuple(If(c, self.lane_of(e.then, i), self.lane_of(e.els, i)) for i in (0, 1))
        raise GlangError(f'the lanes of {e!r}: let-bind a Kernel\'s result first')

    def mono(self, e):
        """A mono expression, its pairs projected where it calls a Kernel or tests both lanes."""
        if isinstance(e, (Var, Num)):
            return e
        if isinstance(e, App):
            kind = self.c.calls.get(id(e))
            if kind == 'kernel':
                f = self.c.funs[e.fn.name]
                args = []
                for a, p in zip(e.args, f.params[len(f.section):]):
                    if p.k == 'pair':
                        args += list(self.lanes(a))
                    else:
                        args.append(self.mono(a))
                return App(Var(e.fn.name), args)
            if kind == 'builtin' and e.fn.name in ('all', 'any'):
                u, n = self.lanes(e.args[0])
                return App(Var('andb' if e.fn.name == 'all' else 'orb'), [u, n])
            if kind == 'lifted' or (kind == 'builtin' and e.fn.name in PAIR_OPS):
                raise GlangError(f'{e.fn.name}: a pair where a mono value is needed')
            return App(e.fn, [self.mono(a) for a in e.args])
        if isinstance(e, Let):
            if has_pair(self.ty(e.val)):
                raise GlangError('a let of a pair inside an expression')
            return Let(e.pat, self.mono(e.val), self.mono(e.body), e.tuple)
        if isinstance(e, If):
            return If(self.mono(e.cond), self.mono(e.then), self.mono(e.els))
        if isinstance(e, Match):
            return Match([self.mono(s) for s in e.scruts], [(p, self.mono(b)) for p, b in e.clauses])
        if isinstance(e, Fun):
            return Fun(e.params, self.mono(e.body))
        if isinstance(e, Tuple):
            return Tuple([self.mono(x) for x in e.items])
        if isinstance(e, ListLit):
            return ListLit([self.mono(x) for x in e.items])
        if isinstance(e, Infix):
            if self.c.calls.get(id(e)) == 'lifted':
                raise GlangError(f'{e.op} of pairs where a mono value is needed')
            return Infix(e.op, self.mono(e.left), self.mono(e.right))
        if isinstance(e, Scope):
            return Scope(self.mono(e.expr), e.scope)
        raise GlangError(f'unknown node {e!r}')


def project(items, checker):
    """The description with every Kernel projected onto its lanes: the Rocq model's items."""
    p = Projector(checker)
    return [p.decl(it) if isinstance(it, Decl) else it for it in items]


# ---------------------------------------------------------------------------------------------
# The Rocq printer: a pretty-printer of the projected items (layout only: the tests parse what it
# prints and compare the AST with the description's projection).

LEVEL = {'::': 60, '++': 60, '-': 50, '&&': 40}
RIGHT = {'::', '++'}


def pr_type(t, level=200):
    if isinstance(t, TName):
        return t.name
    if isinstance(t, TList):
        return f'list {pr_type(t.elem, 0)}'
    if isinstance(t, TProd):
        s = ' * '.join(pr_type(x, 39) for x in t.items)
        return f'({s})' if level < 40 else s
    if isinstance(t, TArrow):
        s = ' -> '.join(pr_type(x, 99) for x in t.args + (t.ret,))
        return f'({s})' if level < 100 else s
    if isinstance(t, TPairOf):
        return f'pair {pr_type(t.elem, 0)}'
    raise GlangError(f'unknown type {t!r}')


def pr_pat(p, level=200):
    if isinstance(p, PVar):
        return p.name
    if isinstance(p, PWild):
        return '_'
    if isinstance(p, PPair):
        return f'{p.name}{{{p.u},{p.n}}}'
    if isinstance(p, PTuple):
        return '(' + ', '.join(pr_pat(q) for q in p.items) + ')'
    if isinstance(p, PList):
        return '[' + '; '.join(pr_pat(q) for q in p.items) + ']'
    if isinstance(p, PCons):
        s = f'{pr_pat(p.head, 59)} :: {pr_pat(p.tail, 60)}'
        return f'({s})' if level < 60 else s
    if isinstance(p, PCtor):
        if not p.args:
            return p.name
        s = p.name + ' ' + ' '.join(pr_pat(q, 0) for q in p.args)
        return f'({s})' if level < 10 else s
    if isinstance(p, PAs):
        # the pattern named in parentheses unless it is atomic, and the whole in parentheses unless
        # it stands alone: (S k as m), a :: ((b :: _) as z), never a reading that depends on the
        # level of `as`
        s = f'{pr_pat(p.pat, 0)} as {p.name}'
        return f'({s})' if level < 200 else s
    raise GlangError(f'unknown pattern {p!r}')


def simple(e):
    """Printed on one line: no let and no match inside (a fun or an if of such is too)."""
    if isinstance(e, (Let, Match)):
        return False
    if isinstance(e, (Var, Num)):
        return True
    if isinstance(e, App):
        return simple(e.fn) and all(simple(a) for a in e.args)
    if isinstance(e, If):
        return simple(e.cond) and simple(e.then) and simple(e.els)
    if isinstance(e, Fun):
        return simple(e.body)
    if isinstance(e, (Tuple, ListLit)):
        return all(simple(x) for x in e.items)
    if isinstance(e, Infix):
        return simple(e.left) and simple(e.right)
    if isinstance(e, Scope):
        return simple(e.expr)
    return True


def pr(e, level=200):
    """One line."""
    if isinstance(e, Var):
        return e.name
    if isinstance(e, Num):
        return str(e.n)
    if isinstance(e, App):
        s = pr(e.fn, 9) + ' ' + ' '.join(pr(a, 9) for a in e.args)
        return f'({s})' if level < 10 else s
    if isinstance(e, Infix):
        lv = LEVEL[e.op]
        if e.op in RIGHT:
            s = f'{pr(e.left, lv - 1)} {e.op} {pr(e.right, lv)}'
        else:
            s = f'{pr(e.left, lv)} {e.op} {pr(e.right, lv - 1)}'
        return f'({s})' if level < lv else s
    if isinstance(e, Scope):
        return f'({pr(e.expr)})%{e.scope}'
    if isinstance(e, Tuple):
        return '(' + ', '.join(pr(x) for x in e.items) + ')'
    if isinstance(e, ListLit):
        return '[' + '; '.join(pr(x) for x in e.items) + ']'
    if isinstance(e, If):
        s = f'if {pr(e.cond)} then {pr(e.then)} else {pr(e.els)}'
    elif isinstance(e, Fun):
        s = f'fun {pr_params(e.params)} => {pr(e.body)}'
    elif isinstance(e, Let):
        s = f'let {pr_letpat(e)} := {pr(e.val)} in {pr(e.body)}'
    elif isinstance(e, Match):
        s = 'match ' + ', '.join(pr(x) for x in e.scruts) + ' with ' + ' '.join(
            '| ' + ', '.join(pr_pat(p) for p in pats) + ' => ' + pr(b) for pats, b in e.clauses) + ' end'
    else:
        raise GlangError(f'unknown node {e!r}')
    return f'({s})' if level < 200 else s


def pr_params(params):
    out, i = [], 0
    while i < len(params):
        n, ty = params[i]
        if ty is None:
            out.append(n)
            i += 1
            continue
        names = [n]
        while i + 1 < len(params) and params[i + 1][1] == ty:
            i += 1
            names.append(params[i][0])
        out.append(f'({" ".join(names)} : {pr_type(ty)})')
        i += 1
    return ' '.join(out)


def pr_letpat(e):
    return "'" + pr_pat(e.pat) if e.tuple else pr_pat(e.pat)


def block(e, ind):
    """Lines of e at indentation ind (the first line not indented: the caller places it)."""
    sp = ' ' * ind
    if simple(e) and not (isinstance(e, Tuple) and len(pr(e)) + ind > 96):
        return [pr(e)]
    if isinstance(e, Let):
        if simple(e.val):
            head = [f'let {pr_letpat(e)} := {pr(e.val)} in']
        else:
            v = block(e.val, ind + 2)
            head = [f'let {pr_letpat(e)} :=', ' ' * (ind + 2) + v[0]] + v[1:]
            head[-1] += ' in'
        rest = block(e.body, ind)
        return head + [sp + rest[0]] + rest[1:]
    if isinstance(e, Match):
        lines = ['match ' + ', '.join(pr(x) for x in e.scruts) + ' with']
        for pats, b in e.clauses:
            pat = ', '.join(pr_pat(p) for p in pats)
            if simple(b):
                lines.append(f'{sp}| {pat} => {pr(b)}')
            else:
                bl = block(b, ind + 4)
                lines.append(f'{sp}| {pat} =>')
                lines.append(' ' * (ind + 4) + bl[0])
                lines += bl[1:]
        lines.append(sp + 'end')
        return lines
    if isinstance(e, If):
        a, b = block(e.then, ind + 2), block(e.els, ind + 2)
        return ([f'if {pr(e.cond)} then', ' ' * (ind + 2) + a[0]] + a[1:] + [sp + 'else', ' ' * (ind + 2) + b[0]]
                + b[1:])
    if isinstance(e, Fun):
        b = block(e.body, ind + 2)
        return [f'fun {pr_params(e.params)} =>', ' ' * (ind + 2) + b[0]] + b[1:]
    if isinstance(e, Tuple) and all(simple(x) for x in e.items):
        # a Kernel's result: one lane per line
        items = [pr(x) for x in e.items]
        return ['(' + items[0] + ','] + [f'{sp} {x},' for x in items[1:-1]] + [f'{sp} {items[-1]})']
    return [pr(e)]


def pr_binders(binders):
    out = []
    for b in binders:
        names = ' '.join(n if isinstance(n, str) else f'{n.name}{{{n.u},{n.n}}}' for n in b.names)
        out.append(f'({names} : {pr_type(b.type)})')
    return ' '.join(out)


def pr_decl(d):
    head = f'{d.kind} {d.name}'
    if d.binders:
        head += ' ' + pr_binders(d.binders)
    head += f' : {pr_type(d.ret)} :='
    body = block(d.body, 2)
    body[-1] += '.'
    if len(body) == 1 and len(head) + 1 + len(body[0]) <= 100:
        return [f'{head} {body[0]}']
    return [head, '  ' + body[0]] + body[1:]


def print_rocq(items):
    """The lines of the projected items, as Rocq sentences; comments as written."""
    out = []
    for it in items:
        if isinstance(it, Comment):
            out += it.text.split('\n')
        elif isinstance(it, SectionStart):
            out.append(f'Section {it.name}.')
        elif isinstance(it, SectionEnd):
            out.append(f'End {it.name}.')
            out.append('')
        elif isinstance(it, Variables):
            out.append(f'Variables {" ".join(it.names)} : {pr_type(it.type)}.')
            out.append('')
        elif isinstance(it, Decl):
            if it.kind == 'Kernel':
                raise GlangError(f'{it.name}: project the Kernels before printing')
            for a in it.annots:
                out.append(f'(* @{a} *)')
            out += pr_decl(it)
            out.append('')
    return out
