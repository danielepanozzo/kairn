"""The C++ printer of the description language (glang.py): the description as a C++20 template over
a policy of operations Ops (upward_generic_prelude.hpp), every loop of the model expanded at compile
time (a recursion on a list is a recursion on the array's length, a template argument; a map, a fold
or a list built is a pack expansion), with no loop left to the compiler.

Each construct has one translation (the design note experiments/upward-generic/GENERATOR.md lists
them, to be audited with the prelude):
- a definition is a static member function of Net<Ops>, every parameter `const auto&` (a template;
  a cold function's by value, pinned); a section's variables that it uses are its first
  parameters, as in Rocq;
- float is Ops::V (the two lanes of a pair: both lanes run each lane function); list float is
  std::array<V, N>, N fixed by the types; nat, the static booleans and the lists and tuples of nats
  are empty objects whose type is their value (upward_generic::nat, sbool, slist);
- let is a local; let '(...) a local and its fields; match on a list, a nat or a static list is an
  `if constexpr` chain on the lengths and values (the clauses in order, the first that matches); a
  name bound to a part of a value (a field, an element, a parameter) is a const reference to it,
  never a copy (no value is ever modified: the same values; GCC copies arrays through memory
  otherwise, GENERATOR.md, "Compile time");
- if on a static boolean is `if constexpr`; on a mask (a comparison of floats), a select of the two
  values, both computed (upward_generic::sel); on a Kernel's scalar, a branch, only the branch taken computed;
- fun is a lambda; a function name as a value is a lambda that calls it;
- the IEEE operations are the policy's (OPS below); mul_ru carries an opaque barrier (no
  contraction), fneg a barrier, and fabs one unless it is directly the operand of a comparison;
- a Kernel computes each let at its first use, on the path that uses it (pure values: the same
  values as computed in order), and an if on a conjunction or a disjunction whose second operand
  needs a value not yet computed is two branches (the second operand computed only where needed);
- @cold: never inlined, a barrier on its inputs and its outputs.
"""
import re

from . import glang
from .glang import (App, Fun, If, Infix, Let, ListLit, Match, Num, PAs, PCons, PCtor, PList, PPair, PTuple,
                    PVar, PWild, Scope, Tuple, Var, GlangError, BK, BM, BS, NAT, FLOAT)

# The IEEE operations: the policy's function of each (the design note's table). The sign changes
# carry a barrier (rule U4': each sign change that reaches a rounded operation): fneg always,
# fabs unless it is directly an operand of a comparison (COMPARISONS, in app()).
OPS = {
    'add_ru': 'Ops::add', 'sub_ru': 'Ops::sub', 'mul_ru': 'Ops::mulo', 'fma_ru': 'Ops::fma', 'fms_ru': 'Ops::fms',
    'min_nl': 'Ops::min', 'max_nl': 'Ops::max', 'fabs': 'Ops::abs_bar', 'fneg': 'Ops::neg',
    'fle': 'Ops::le', 'flt': 'Ops::lt', 'feq': 'Ops::eq', 'unord': 'Ops::unord', 'le0': 'Ops::le0',
}
COMPARISONS = ('fle', 'flt', 'feq', 'unord', 'le0')
CONSTS = {'pzero': 'Ops::zero()', 'pinf': 'Ops::inf()', 'cmax': 'Ops::cmax()', 'cnan': 'Ops::nan()'}

CXX_KEYWORDS = {
    'alignas', 'alignof', 'and', 'and_eq', 'asm', 'auto', 'bitand', 'bitor', 'bool', 'break', 'case', 'catch',
    'char', 'class', 'compl', 'concept', 'const', 'consteval', 'constexpr', 'constinit', 'const_cast', 'continue',
    'co_await', 'co_return', 'co_yield', 'decltype', 'default', 'delete', 'do', 'double', 'dynamic_cast', 'else',
    'enum', 'explicit', 'export', 'extern', 'false', 'float', 'for', 'friend', 'goto', 'if', 'inline', 'int',
    'long', 'mutable', 'namespace', 'new', 'noexcept', 'not', 'not_eq', 'nullptr', 'operator', 'or', 'or_eq',
    'private', 'protected', 'public', 'register', 'reinterpret_cast', 'requires', 'return', 'short', 'signed',
    'sizeof', 'static', 'static_assert', 'static_cast', 'struct', 'switch', 'template', 'this', 'thread_local',
    'throw', 'true', 'try', 'typedef', 'typeid', 'typename', 'union', 'unsigned', 'using', 'virtual', 'void',
    'volatile', 'wchar_t', 'while', 'xor', 'xor_eq', 'Ops', 'V_', 'M_', 'S_', 'K', 'upward_generic', 'kairn', 'std'}


def cname(n):
    c = n.replace("'", '_')
    return c + '_' if c in CXX_KEYWORDS else c


def free_vars(e, bound=frozenset()):
    """The names e uses that it does not bind."""
    out = set()

    def pat_names(p):
        if isinstance(p, PVar):
            return {p.name}
        if isinstance(p, PPair):
            return {p.name, p.u, p.n}
        if isinstance(p, (PTuple, PList)):
            return set().union(*[pat_names(q) for q in p.items]) if p.items else set()
        if isinstance(p, PCons):
            return pat_names(p.head) | pat_names(p.tail)
        if isinstance(p, PCtor):
            return set().union(*[pat_names(q) for q in p.args]) if p.args else set()
        if isinstance(p, PAs):
            return pat_names(p.pat) | {p.name}
        return set()

    def go(e, bound):
        if isinstance(e, Var):
            if e.name not in bound:
                out.add(e.name)
        elif isinstance(e, Num):
            pass
        elif isinstance(e, App):
            go(e.fn, bound)
            for a in e.args:
                go(a, bound)
        elif isinstance(e, Let):
            go(e.val, bound)
            go(e.body, bound | pat_names(e.pat))
        elif isinstance(e, If):
            go(e.cond, bound)
            go(e.then, bound)
            go(e.els, bound)
        elif isinstance(e, Match):
            for s in e.scruts:
                go(s, bound)
            for pats, b in e.clauses:
                go(b, bound | set().union(*[pat_names(p) for p in pats]))
        elif isinstance(e, Fun):
            go(e.body, bound | {n for n, _ in e.params})
        elif isinstance(e, (Tuple, ListLit)):
            for x in e.items:
                go(x, bound)
        elif isinstance(e, Infix):
            go(e.left, bound)
            go(e.right, bound)
        elif isinstance(e, Scope):
            go(e.expr, bound)
    go(e, set(bound))
    return out


class Out:
    def __init__(self):
        self.lines = []
        self.ind = 2

    def __call__(self, s):
        self.lines.append(' ' * (4 * self.ind) + s)


class Printer:
    def __init__(self, items, checker, namespace='upward_generic'):
        self.items = items
        self.c = checker
        self.tmp = 0

    def ty(self, e):
        return self.c.types[id(e)]

    def fresh(self, stem):
        self.tmp += 1
        return f'ug_{stem}{self.tmp}'

    # The names: a Rocq name bound in a function is a C++ local of the same name, renamed (x_1, x_2,
    # ...) where it would shadow a local of the function or hide a member (Rocq shadows freely; C++
    # warns, -Wshadow, and a local named as a member hides it). env: the types of the names in scope;
    # names: their C++ names; lane_of: a lane's name -> (its pair's C++ name, the lane).

    def bind(self, n, t):
        c = cname(n)
        if c in self.used:
            i = 1
            while f'{c}_{i}' in self.used:
                i += 1
            c = f'{c}_{i}'
        self.used.add(c)
        self.names[n] = c
        self.env[n] = t
        return c

    def bind_lanes(self, p):
        if isinstance(p, PPair):
            self.lane_of[p.u] = (self.names[p.name], 0)
            self.lane_of[p.n] = (self.names[p.name], 1)

    def fork(self):
        """Enters a scope: what restore() returns to (the C++ names declared in it are free again
        after it)."""
        st = (self.env, self.names, self.lane_of, self.used)
        self.env, self.names = dict(self.env), dict(self.names)
        self.lane_of, self.used = dict(self.lane_of), set(self.used)
        return st

    def restore(self, st):
        self.env, self.names, self.lane_of, self.used = st

    # C++ types of values (for an empty list and for the result type of a map)
    def ctype(self, t):
        if t.k == 'float':
            return 'V_'
        if t.k == 'bool' and t.a == 'm':
            return 'M_'
        if t.k == 'bool' and t.a == 'k':
            return 'bool'
        if t.k == 'tuple':
            return f'upward_generic::T{len(t.a)}<' + ', '.join(self.ctype(x) for x in t.a) + '>'
        if t.k == 'pair':
            return self.ctype(t.a)
        raise GlangError(f'no C++ type for a list element of type {glang.show(t)}')

    # ------------------------------------------------------------------------------------------
    # Definitions

    def program(self, names):
        """The members of Net<Ops> for the definitions NAMES (and what they call)."""
        decls = {it.name: it for it in self.items if isinstance(it, glang.Decl)}
        need, todo = set(), list(names)
        while todo:
            n = todo.pop()
            if n in need:
                continue
            need.add(n)
            d = decls[n]
            for v in free_vars(d.body):
                if v in decls and v not in need:
                    todo.append(v)
        out = []
        self.members = {cname(n) for n in need}
        for it in self.items:
            if isinstance(it, glang.Decl) and it.name in need:
                out += self.decl(it)
                out.append('')
        return out

    def decl(self, d):
        info = self.c.funs[d.name]
        self.cur = d
        self.section = info.section
        self.kernel = d.kind == 'Kernel'
        self.env, self.names, self.lane_of = {}, {}, {}
        self.used = set(self.members)
        params = [self.bind(n, t) for n, t in zip(info.section, info.params)]
        params += [self.bind(n, t) for n, t in self.c.binder_names[id(d)]]
        for b in d.binders:
            for n in b.names:
                self.bind_lanes(n)
        o = Out()
        cold = 'cold' in d.annots
        head = f'static {"KAIRN_DETAIL_UG_COLD" if cold else "KAIRN_DETAIL_UG_INLINE"} auto {cname(d.name)}(' + \
            ', '.join(f'auto {p}' if cold else f'const auto& {p}' for p in params) + ') {'
        lines = [' ' * 4 + head]
        o.ind = 2
        if cold:
            for n, t in self.c.binder_names[id(d)]:
                if not glang.is_static(t):
                    o(f'upward_generic::bar<Ops>({self.names[n]});')
            o('auto ug_r = [&]() KAIRN_DETAIL_UG_LAMBDA {')
            o.ind += 1
        if self.kernel:
            KernelBody(self, o).body(d.body)
        else:
            self.tail(d.body, o)
        if cold:
            o.ind -= 1
            o('}();')
            o('upward_generic::bar<Ops>(ug_r);')
            o('return ug_r;')
        lines += o.lines
        lines.append(' ' * 4 + '}')
        return lines

    # ------------------------------------------------------------------------------------------
    # Lane code: statements (tail) and expressions (expr)

    def bind_pat(self, p, t, cexpr, o):
        """Declares the names of an irrefutable pattern (a name, a tuple) on the value cexpr."""
        if isinstance(p, (PVar, PPair)):
            c = self.bind(p.name, t)
            o(f'{decl_of(cexpr)} {c} = {cexpr};')
            self.bind_lanes(p)
        elif isinstance(p, PWild):
            pass
        elif isinstance(p, PTuple):
            if isinstance(cexpr, str) and cexpr.isidentifier():
                base = cexpr
            else:
                base = self.fresh('t')
                o(f'auto {base} = {cexpr};')
            for i, (q, x) in enumerate(zip(p.items, t.a)):
                self.bind_pat(q, x, f'{base}._{i}', o)
        else:
            raise GlangError(f'a let of a refutable pattern {p!r}')

    def tail(self, e, o):
        """Statements that return the value of e."""
        if isinstance(e, Let):
            cx = self.expr(e.val)
            st = self.fork()
            self.bind_pat(e.pat, self.ty(e.val), cx, o)
            self.tail(e.body, o)
            self.restore(st)
            return
        if isinstance(e, If) and self.ty(e.cond) == BS:
            o(f'if constexpr ({self.static_val(e.cond)}) {{')
            o.ind += 1
            self.tail(e.then, o)
            o.ind -= 1
            o('} else {')
            o.ind += 1
            self.tail(e.els, o)
            o.ind -= 1
            o('}')
            return
        if isinstance(e, Match):
            self.match(e, o)
            return
        o(f'return {self.expr(e)};')

    def iife(self, e):
        o = Out()
        o.ind = 0
        st = self.fork()
        self.tail(e, o)
        self.restore(st)
        return '[&]() KAIRN_DETAIL_UG_LAMBDA { ' + ' '.join(x.strip() for x in o.lines) + ' }()'

    def static_val(self, e):
        return f'KAIRN_DETAIL_UG_V({self.expr(e)})'

    def expr(self, e):
        t = self.ty(e)
        if isinstance(e, Var):
            return self.var(e, t)
        if isinstance(e, Num):
            return f'upward_generic::nat<{e.n}>{{}}'
        if isinstance(e, Scope):
            return self.expr(e.expr)
        if isinstance(e, (Let, Match)):
            return self.iife(e)
        if isinstance(e, If):
            ct = self.ty(e.cond)
            if ct == BS:
                return self.iife(e)
            if ct.k == 'pair' or ct == BM:
                return f'upward_generic::sel<Ops>({self.expr(e.cond)}, {self.expr(e.then)}, {self.expr(e.els)})'
            return f'({self.expr(e.cond)} ? {self.expr(e.then)} : {self.expr(e.els)})'
        if isinstance(e, Fun):
            st = self.fork()
            cparams = [self.bind(n, pt) for (n, _), pt in zip(e.params, t.a[0])]
            o = Out()
            o.ind = 0
            self.tail(e.body, o)
            self.restore(st)
            params = ', '.join(f'auto {c}' for c in cparams)
            return f'[&]({params}) KAIRN_DETAIL_UG_LAMBDA {{ ' + ' '.join(x.strip() for x in o.lines) + ' }'
        if isinstance(e, Tuple):
            return f'upward_generic::T{len(e.items)}{{' + ', '.join(self.expr(x) for x in e.items) + '}'
        if isinstance(e, ListLit):
            el = glang.lane(t).a
            if glang.is_static(glang.lane(t)):
                return 'upward_generic::slist_of(' + ', '.join(self.expr(x) for x in e.items) + ')'
            items = ', '.join(self.expr(x) for x in e.items)
            return f'std::array<{self.ctype(el)}, {len(e.items)}>{{{items}}}'
        if isinstance(e, Infix):
            static = glang.is_static(glang.lane(t))
            a, b = self.expr(e.left), self.expr(e.right)
            if e.op == '::':
                return f'upward_generic::scons({a}, {b})' if static else f'upward_generic::cons({a}, {b})'
            if e.op == '++':
                return f'upward_generic::scat({a}, {b})' if static else f'upward_generic::cat({a}, {b})'
            if e.op == '-':
                return f'upward_generic::sub({a}, {b})'
            if e.op == '&&':
                return f'upward_generic::sand({a}, {b})'
        if isinstance(e, App):
            return self.app(e, t)
        raise GlangError(f'unknown node {e!r}')

    def var(self, e, t):
        n = e.name
        if n in self.lane_of and n not in self.env:
            pair, i = self.lane_of[n]
            return f'upward_generic::pbcast{i}<Ops>({pair})'
        if n in self.env:
            return self.names[n]
        if n in CONSTS:
            return CONSTS[n]
        if n in ('true', 'false'):
            if t == BS:
                return f'upward_generic::sbool<{n}>{{}}'
            if t == BM:
                return 'Ops::mtrue()' if n == 'true' else 'Ops::mfalse()'
            return n
        if n == 'O':
            return 'upward_generic::nat<0>{}'
        if n in self.c.funs:
            return f'KAIRN_DETAIL_UG_FN({cname(n)})'
        if n in OPS:
            return f'[](auto... a) KAIRN_DETAIL_UG_LAMBDA {{ return {OPS[n]}(a...); }}'
        raise GlangError(f'{self.cur.name}: unknown name {n}')

    def app(self, e, t):
        f = e.fn.name
        args = e.args
        a = [self.expr(x) for x in args]
        kind = self.c.calls.get(id(e))
        if f in self.env and self.env[f].k == 'fun':
            return f'{self.names[f]}({", ".join(a)})'
        if f == 'length' and isinstance(args[0], Var) and args[0].name in self.lane_of and args[0].name not in self.env:
            return f'upward_generic::len({self.lane_of[args[0].name][0]})'   # a lane's length: its pair's
        if f in self.c.funs:
            info = self.c.funs[f]
            sec = self.c.decl_section.get(id(self.cur))
            fsec = self.c.decl_section.get(id(info.decl))
            pre = [self.names[n] for n in info.section] if (info.section and sec == fsec and sec is not None) else []
            call = f'{cname(f)}({", ".join(pre + a)})'
            return self.scalar_of(call, e, t, info.ret)
        if f in OPS:
            if f in COMPARISONS:
                # an absolute value only compared is no sign change that reaches a rounded
                # operation: the plain one (every other fabs carries the barrier, OPS)
                a = [f'Ops::abs({self.expr(x.args[0])})' if isinstance(x, App) and x.fn.name == 'fabs'
                     else s for x, s in zip(args, a)]
            call = f'{OPS[f]}({", ".join(a)})'
            return self.scalar_of(call, e, t, BM if glang.OPS[f][1] == 'mask' else FLOAT)
        if f in ('andb', 'orb', 'negb'):
            lt = glang.lane(t)
            if lt.k == 'bool' and lt.a == 'm' or (t.k == 'pair'):
                return {'andb': f'Ops::and_({a[0]}, {a[1]})' if len(a) == 2 else None,
                        'orb': f'Ops::or_({a[0]}, {a[1]})' if len(a) == 2 else None,
                        'negb': f'Ops::not_({a[0]})'}[f]
            if t == BK:
                return {'andb': f'({a[0]} && {a[1]})' if len(a) == 2 else None,
                        'orb': f'({a[0]} || {a[1]})' if len(a) == 2 else None, 'negb': f'(!{a[0]})'}[f]
            return {'andb': f'upward_generic::sand({a[0]}, {a[1]})' if len(a) == 2 else None,
                    'orb': f'upward_generic::sor({a[0]}, {a[1]})' if len(a) == 2 else None, 'negb': f'upward_generic::snot({a[0]})'}[f]
        simple = {'S': 'upward_generic::succ', 'Nat.pred': 'upward_generic::pred', 'Nat.max': 'upward_generic::nmax', 'Nat.leb': 'upward_generic::leb',
                  'Nat.ltb': 'upward_generic::ltb', 'length': 'upward_generic::len', 'repeat': 'upward_generic::repeat', 'seq': 'upward_generic::seq',
                  'nth': 'upward_generic::nth', 'hd': 'upward_generic::hd', 'tl': 'upward_generic::tl', 'combine': 'upward_generic::combine', 'fst': 'upward_generic::fst',
                  'snd': 'upward_generic::snd'}
        if f in simple:
            return f'{simple[f]}({", ".join(a)})'
        if f == 'rev':
            return f'upward_generic::srev({a[0]})' if glang.is_static(self.ty(args[0])) else f'upward_generic::rev({a[0]})'
        if f == 'map':
            lt = glang.lane(self.ty(args[1]))
            rt = glang.lane(t).a
            if glang.is_static(lt):
                if glang.is_static(rt):
                    return f'upward_generic::smap_s({a[0]}, {a[1]})'
                return f'upward_generic::smap_v<{self.ctype(rt)}>({a[0]}, {a[1]})'
            return f'upward_generic::map<{self.ctype(rt)}>({a[0]}, {a[1]})'
        if f == 'flat_map':
            if not glang.is_static(glang.lane(t)):
                raise GlangError('flat_map of values: only static lists')
            return f'upward_generic::sflat_map({a[0]}, {a[1]})'
        if f == 'fold_left':
            if glang.is_static(self.ty(args[1])):
                return f'upward_generic::sfold({a[0]}, {a[1]}, {a[2]})'
            return f'upward_generic::fold({a[0]}, {a[1]}, {a[2]})'
        if f == 'mk':
            return f'upward_generic::pmk<Ops>({a[0]}, {a[1]})'
        if f in ('swap', 'bcast0', 'bcast1'):
            return f'upward_generic::p{f}<Ops>({a[0]})'
        if f == 'all':
            return f'Ops::all({a[0]})'
        if f == 'any':
            return f'Ops::any({a[0]})'
        raise GlangError(f'{self.cur.name}: no C++ for {f}')

    def scalar_of(self, call, e, t, ret):
        """In a Kernel, a comparison of monos (or a lane function's mask on monos) is one scalar: the
        mask's lane 0 (both lanes are the same)."""
        if t == BK and ret.k == 'bool' and ret.a == 'm':
            return f'Ops::lane0({call})'
        return call

    # ------------------------------------------------------------------------------------------
    # match: an if-constexpr chain, the clauses in order

    def match(self, e, o):
        bases = []
        for s in e.scruts:
            st = self.ty(s)
            if isinstance(s, Var) and s.name in self.env:
                bases.append((self.names[s.name], st))
            else:
                b = self.fresh('s')
                o(f'auto {b} = {self.expr(s)};')
                bases.append((b, st))
        first = True
        for k, (pats, body) in enumerate(e.clauses):
            conds, binds = [], []
            for p, (b, st) in zip(pats, bases):
                self.pattern(p, st, ('whole', b), conds, binds)
            last = k == len(e.clauses) - 1
            cond = ' && '.join(conds)
            if first:
                o(f'if constexpr ({cond or "true"}) {{')
            elif cond:
                o(f'}} else if constexpr ({cond}) {{')
            else:
                o('} else {')
            first = False
            o.ind += 1
            st = self.fork()
            for n, t, cx in binds:
                o(f'[[maybe_unused]] {decl_of(cx)} {self.bind(n, t)} = {cx};')
            self.tail(body, o)
            self.restore(st)
            o.ind -= 1
            if last:
                if cond:
                    o('} else {')
                    o(f'    static_assert(upward_generic::never<decltype({bases[0][0]})>, "a match with no clause");')
                o('}')

    def pattern(self, p, t, path, conds, binds):
        """The conditions and the bindings of pattern p on the part `path` of a scrutinee of type t.
        path: ('whole', cexpr), ('suffix', base, off) of a list, ('minus', base, off) of a nat."""
        def value():
            if path[0] == 'whole':
                return path[1]
            if path[0] == 'suffix':
                _, b, off = path
                if off == 0:
                    return b
                return f'upward_generic::sdrop<{off}>({b})' if glang.is_static(t) else f'upward_generic::drop<{off}>({b})'
            _, b, off = path
            return b if off == 0 else f'upward_generic::nat<KAIRN_DETAIL_UG_V({b}) - {off}>{{}}'

        def as_list():
            if path[0] == 'whole':
                return path[1], 0
            if path[0] == 'suffix':
                return path[1], path[2]
            raise GlangError('a list pattern on a nat')

        if isinstance(p, PWild):
            return
        if isinstance(p, PVar):
            binds.append((p.name, t, value()))
            return
        if isinstance(p, PAs):
            binds.append((p.name, t, value()))
            self.pattern(p.pat, t, path, conds, binds)
            return
        if isinstance(p, PTuple):
            v = value()
            for i, (q, x) in enumerate(zip(p.items, t.a)):
                self.pattern(q, x, ('whole', f'{v}._{i}'), conds, binds)
            return
        if isinstance(p, PCons):
            b, off = as_list()
            conds.append(f'KAIRN_DETAIL_UG_LEN({b}) >= {off + 1}')
            el = f'upward_generic::sat<{off}>({b})' if glang.is_static(t) else f'{b}[{off}]'
            self.pattern(p.head, t.a, ('whole', el), conds, binds)
            self.pattern(p.tail, t, ('suffix', b, off + 1), conds, binds)
            return
        if isinstance(p, PList):
            b, off = as_list()
            conds.append(f'KAIRN_DETAIL_UG_LEN({b}) == {off + len(p.items)}')
            for i, q in enumerate(p.items):
                el = f'upward_generic::sat<{off + i}>({b})' if glang.is_static(t) else f'{b}[{off + i}]'
                self.pattern(q, t.a, ('whole', el), conds, binds)
            return
        if isinstance(p, PCtor):
            if path[0] == 'whole':
                b, off = path[1], 0
            elif path[0] == 'minus':
                b, off = path[1], path[2]
            else:
                raise GlangError('a nat pattern on a list')
            if p.name == 'O':
                conds.append(f'KAIRN_DETAIL_UG_V({b}) == {off}')
            else:
                conds.append(f'KAIRN_DETAIL_UG_V({b}) >= {off + 1}')
                self.pattern(p.args[0], NAT, ('minus', b, off + 1), conds, binds)
            return
        raise GlangError(f'unknown pattern {p!r}')


class KernelBody:
    """A Kernel's let spine, each let computed at its first use on the path that uses it."""

    def __init__(self, printer, o):
        self.p = printer
        self.o = o
        self.binds = []            # (pattern, value)
        self.owner = {}            # name -> index of its binding
        self.avail = [set()]       # the bindings computed, per scope
        self.known = [{}]          # the scalars the branches taken fix, per scope: name -> bool

    def pat_names(self, p):
        if isinstance(p, PVar):
            return [p.name]
        if isinstance(p, PPair):
            return [p.name, p.u, p.n]
        if isinstance(p, PTuple):
            return [n for q in p.items for n in self.pat_names(q)]
        if isinstance(p, PWild):
            return []
        raise GlangError(f'a let of {p!r} in a Kernel')

    def body(self, e):
        while isinstance(e, Let):
            i = len(self.binds)
            self.binds.append((e.pat, e.val))
            for n in self.pat_names(e.pat):
                if n in self.owner or n in self.p.env:
                    raise GlangError(f'{self.p.cur.name}: {n} bound twice in a Kernel')
                self.owner[n] = i
            e = e.body
        self.ret(e)

    def calls_network(self, e):
        """e calls a function of the description (a network or a Kernel): work worth a branch, where
        the builtins, the operations and the selects of the inputs are not."""
        if isinstance(e, App):
            if isinstance(e.fn, Var) and e.fn.name in self.p.c.funs:
                return True
            return any(self.calls_network(a) for a in e.args)
        if isinstance(e, (Let,)):
            return self.calls_network(e.val) or self.calls_network(e.body)
        if isinstance(e, If):
            return any(self.calls_network(x) for x in (e.cond, e.then, e.els))
        if isinstance(e, Match):
            return any(self.calls_network(x) for x in e.scruts) or any(self.calls_network(b) for _, b in e.clauses)
        if isinstance(e, Fun):
            return self.calls_network(e.body)
        if isinstance(e, (Tuple, ListLit)):
            return any(self.calls_network(x) for x in e.items)
        if isinstance(e, Infix):
            return self.calls_network(e.left) or self.calls_network(e.right)
        if isinstance(e, Scope):
            return self.calls_network(e.expr)
        return False

    def heavy_binding(self, i):
        return self.calls_network(self.binds[i][1])

    def pending(self, e):
        """The bindings e needs that are not computed, transitively."""
        out, todo = set(), [e]
        while todo:
            x = todo.pop()
            for v in free_vars(x):
                i = self.owner.get(v)
                if i is not None and i not in self.avail[-1] and i not in out:
                    out.add(i)
                    todo.append(self.binds[i][1])
        return out

    def heavy(self, e):
        return self.calls_network(e) or any(self.heavy_binding(i) for i in self.pending(e))

    def ensure(self, e):
        """Computes the lets e needs, in the order of the description."""
        for i in sorted(self.pending(e)):
            if i not in self.avail[-1]:
                self.emit(i)

    def emit(self, i):
        pat, val = self.binds[i]
        p = self.p
        if isinstance(val, If) and p.ty(val.cond) == BK and (self.heavy(val.then) or self.heavy(val.els)):
            # a value of two branches, each computing only what it needs: a lambda called at once
            self.ensure(val.cond)
            named = isinstance(pat, (PVar, PPair))
            tmp = p.bind(pat.name, p.ty(val)) if named else p.fresh('t')
            self.o(f'auto {tmp} = [&]() KAIRN_DETAIL_UG_LAMBDA {{')
            self.o.ind += 1
            self.scope(lambda: self.branch(val.cond, lambda: self.ret(val.then), lambda: self.ret(val.els)))
            self.o.ind -= 1
            self.o('}();')
            if named:
                p.bind_lanes(pat)
                self.avail[-1].add(i)
                return
            cx = tmp
        else:
            self.ensure(val)
            cx = self.cexpr(val)
        p.bind_pat(pat, p.ty(val), cx, self.o)
        self.avail[-1].add(i)

    def cexpr(self, e):
        return self.p.expr(e)

    def scope(self, f, fact=None):
        """f() in a scope of its own; fact (c, v): the scalar c has the value v there."""
        self.avail.append(set(self.avail[-1]))
        self.known.append(dict(self.known[-1]))
        st = self.p.fork()
        if fact is not None:
            self.assume(*fact)
        f()
        self.p.restore(st)
        self.known.pop()
        self.avail.pop()

    def inline_step(self, e):
        """A scalar named by a let not yet computed, of a connective or a name: its definition."""
        if not isinstance(e, Var):
            return e
        i = self.owner.get(e.name)
        if i is None or i in self.avail[-1]:
            return e
        pat, val = self.binds[i]
        if not isinstance(pat, PVar) or self.p.ty(val) != BK:
            return e
        if not (isinstance(val, App) and val.fn.name in ('andb', 'orb', 'negb')) and not isinstance(val, Var):
            return e
        return val

    def inline(self, e):
        while True:
            d = self.inline_step(e)
            if d is e:
                return e
            e = d

    # The path facts: in the branch where the scalar c is v, so are the names it implies (c a name,
    # its negation, a conjunction that holds, a disjunction that does not); a later branch on a
    # scalar they fix is no branch (its other side is dead code on this path, which the C++ compiler
    # would only find after inlining both sides).

    def assume(self, c, v):
        while isinstance(c, Var):
            self.known[-1][c.name] = v
            d = self.inline_step(c)
            if d is c:
                return
            c = d
        if isinstance(c, App) and c.fn.name == 'negb':
            self.assume(c.args[0], not v)
        elif isinstance(c, App) and c.fn.name == ('andb' if v else 'orb'):
            for a in c.args:
                self.assume(a, v)

    def known_value(self, c):
        """c's value where the path facts fix it, else None."""
        while isinstance(c, Var):
            if c.name in self.known[-1]:
                return self.known[-1][c.name]
            d = self.inline_step(c)
            if d is c:
                return None
            c = d
        if isinstance(c, App) and c.fn.name == 'negb':
            v = self.known_value(c.args[0])
            return None if v is None else not v
        if isinstance(c, App) and c.fn.name in ('andb', 'orb'):
            unit = c.fn.name == 'andb'           # andb: true its unit, false absorbs
            vs = [self.known_value(a) for a in c.args]
            if (not unit) in vs:
                return not unit
            if all(v == unit for v in vs):
                return unit
        return None

    def simplify(self, c):
        """c with the operands of its connective that the path facts fix to the unit left out."""
        c = self.inline(c)
        if isinstance(c, App) and c.fn.name in ('andb', 'orb'):
            unit = c.fn.name == 'andb'
            a, b = c.args
            if self.known_value(a) == unit:
                return self.simplify(b)
            if self.known_value(b) == unit:
                return self.simplify(a)
        return c

    def jumps(self, c):
        c = self.inline(c)
        if isinstance(c, App) and c.fn.name == 'negb':
            return self.jumps(c.args[0])
        if isinstance(c, App) and c.fn.name in ('andb', 'orb'):
            return not self.heavy(c.args[0]) and self.heavy(c.args[1])
        return False

    def branch(self, c, then, els):
        """if c then (then()) else (els()), c a scalar; a conjunction or a disjunction whose second
        operand needs a value not computed is two branches; a scalar the path facts fix, no branch."""
        v = self.known_value(c)
        if v is not None:
            (then if v else els)()
            return
        c = self.simplify(c)
        o = self.o
        if isinstance(c, App) and c.fn.name == 'negb' and self.jumps(c.args[0]):
            return self.branch(c.args[0], els, then)
        if isinstance(c, App) and c.fn.name in ('andb', 'orb') and self.jumps(c):
            a, b = c.args
            self.ensure(a)
            o(f'if ({unparen(self.cexpr(a))}) {{')
            o.ind += 1
            if c.fn.name == 'andb':
                self.scope(lambda: self.branch(b, then, els), (a, True))
            else:
                self.scope(then, (a, True))
            o.ind -= 1
            o('} else {')
            o.ind += 1
            if c.fn.name == 'andb':
                self.scope(els, (a, False))
            else:
                self.scope(lambda: self.branch(b, then, els), (a, False))
            o.ind -= 1
            o('}')
            return
        self.ensure(c)
        o(f'if ({unparen(self.cexpr(c))}) {{')
        o.ind += 1
        self.scope(then, (c, True))
        o.ind -= 1
        o('} else {')
        o.ind += 1
        self.scope(els, (c, False))
        o.ind -= 1
        o('}')

    def ret(self, e):
        """Statements that return e's value."""
        p = self.p
        while isinstance(e, Var):
            i = self.owner.get(e.name)
            if i is None or i in self.avail[-1]:
                break
            pat, val = self.binds[i]
            if isinstance(pat, (PVar, PPair)) and isinstance(val, If) and p.ty(val.cond) == BK and \
                    (self.heavy(val.then) or self.heavy(val.els)):
                e = val
            else:
                break
        if isinstance(e, If) and p.ty(e.cond) == BK:
            self.branch(e.cond, lambda: self.ret(e.then), lambda: self.ret(e.els))
            return
        self.ensure(e)
        self.o(f'return {self.cexpr(e)};')


LVALUE = re.compile(r'[A-Za-z_]\w*(\[\d+\]|\._\d+)*')


def decl_of(cexpr):
    """The declaration of a local bound to cexpr: a reference where cexpr names a part of a value
    that outlives it (a parameter, a local, a field of a tuple, an element of a list), so that no
    array is copied; a value otherwise (a new value, constructed in place)."""
    return 'const auto&' if LVALUE.fullmatch(cexpr) else 'auto'


def unparen(s):
    """s without its outer parentheses, where they enclose all of it."""
    if not (s.startswith('(') and s.endswith(')')):
        return s
    depth = 0
    for i, ch in enumerate(s):
        depth += ch == '('
        depth -= ch == ')'
        if depth == 0 and i < len(s) - 1:
            return s
    return s[1:-1]
