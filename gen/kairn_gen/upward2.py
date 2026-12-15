"""The Rocq printer of the two-limb round-up interval: proofs/gen/Upward2Model.v, Upward2Statements.v
and Upward2Audit.v (docs/developer/design/upward-multi.md, "Statements").

The two-limb kernels (named upward_*_2, ir.KernelSet.upward2) have generated files of their own, so
that every file of the other kernels and of the one-limb family stays what it was. Upward2Model.v
defines each kernel over Flocq's binary_float prec emax, with the operations of
proofs/theories/IeeeUpwardOperations.v (add_ru, sub_ru, mul_ru, fma_ru, fms_ru: Flocq's Bplus,
Bminus, Bmult and Bfma with mode_UP, one rounding each; unord; the constant Omega) and of
IeeeOperations.v (neg, abs, the comparisons, the constants; add and sub rounded to nearest, for the
conversion to the default type), in a section whose variables are the NaN functions of those
operations and the operations specified by a property only: min_nl and max_nl (min_nl_ok,
max_nl_ok), the sign tests le0 and lt0 (each with sign_ok, a property of one test) and the test of
equal bits same (same_ok), so that one listing and one statement cover every machine form ("The
minimum and the tests of bits"). The names are those of IeeeUpwardOperations.v: the constant Omega
is cmax there.
Closing the section abstracts each definition over the variables it uses, in the section's order
(NANS, then FUNCTIONS). A pair line is printed as its two statements, lane 0 first; a call stays a
call.

The arguments are bound-major, as the vocabulary has them (IeeeUpwardVocabulary2.v): a state of two
limbs is the two limbs of its upper bound, then those of its lower bound negated (uh, ul, nh, nl),
not the memory order of the listings (uh, nh, ul, nl). The printer permutes the inputs of every
state required `upward UH UL NH NL`, and the outputs of the state a claim names, into that order,
and the arguments and the results of a call by the callee's permutation; every other input or
output keeps its place.

Upward2Statements.v has one statement K_spec per kernel, from its claims, in the shapes of the
design page (I1 to I3, I4' and I5' for the sums, the products, the numbers and the conversion from
the default type; I1 to I3 and I5' for the slow path of the products, tight none; I1 to I5 for the
exact and the rounded ones; the width; same_set; the
constructor; the predicates); Upward2Audit.v checks the theorem of each kernel whose ieee_status is
proved against its statement and prints its assumptions. Like the other Rocq printers, this one is
trusted.
"""
from . import expr, ir, rocq

THEORIES_PATH = 'Kairn'
GEN_PATH = 'Kairn.Gen'
HEADER = rocq.HEADER

FLOAT = 'binary_float prec emax'
# The NaN functions of the section of Upward2Model.v, in order, and their types in the statements.
NANS = (('nan_plus', 'nan2'), ('nan_minus', 'nan2'), ('nan_mult', 'nan2'), ('nan_fma', 'nan3'),
        ('nan_opp', 'nan1'), ('nan_abs', 'nan1'), ('nan_const', None))
CONST_NAN_TYPE = f'{{x : {FLOAT} | is_nan prec emax x = true}}'
# The operations given by a property, after the NaN functions: their types and the property each
# statement assumes of them. sign_ok is a property of one test: le0 and lt0 have it each.
FUNCTIONS = ('min_nl', 'max_nl', 'le0', 'lt0', 'same')
FUNCTION_TYPE = {'min_nl': f'{FLOAT} -> {FLOAT} -> {FLOAT}', 'max_nl': f'{FLOAT} -> {FLOAT} -> {FLOAT}',
                 'le0': f'{FLOAT} -> bool', 'lt0': f'{FLOAT} -> bool', 'same': f'{FLOAT} -> {FLOAT} -> bool'}
MODEL_TYPE = {'min_nl': 'float -> float -> float', 'max_nl': 'float -> float -> float',
              'le0': 'float -> bool', 'lt0': 'float -> bool', 'same': 'float -> float -> bool'}
# The variables each operation takes.
OP_VARIABLES = {'add_ru': ('nan_plus',), 'sub_ru': ('nan_minus',), 'mul_ru': ('nan_mult',),
                'fma_ru': ('nan_fma',), 'fms_ru': ('nan_opp', 'nan_fma'), 'add': ('nan_plus',),
                'sub': ('nan_minus',), 'neg': ('nan_opp',), 'abs': ('nan_abs',), 'min_nl': ('min_nl',),
                'max_nl': ('max_nl',), 'le0': ('le0',), 'lt0': ('lt0',), 'same': ('same',)}
# Each operation as a term of the model, over the section's local notations.
SPELL = {
    'add_ru': 'add_ru {0} {1}', 'sub_ru': 'sub_ru {0} {1}', 'mul_ru': 'mul_ru {0} {1}',
    'fma_ru': 'fma_ru {0} {1} {2}', 'fms_ru': 'fms_ru {0} {1} {2}', 'add': 'add {0} {1}', 'sub': 'sub {0} {1}',
    'unord': 'unord {0} {1}', 'min_nl': 'min_nl {0} {1}', 'max_nl': 'max_nl {0} {1}', 'le0': 'le0 {0}',
    'lt0': 'lt0 {0}', 'same': 'same {0} {1}', 'neg': 'neg {0}', 'abs': 'abs {0}', 'lt': 'lt {0} {1}',
    'le': 'le {0} {1}', 'eq': 'eq {0} {1}', 'and': 'andb {0} {1}', 'or': 'orb {0} {1}', 'not': 'negb {0}',
    'select': 'if {0} then {1} else {2}', 'copy': '{0}',
}
# The constants up(EXPR) of the family (rule U1'), each a definition of the model.
UP_NAMES = {'1/2': 'up_half'}
# Names the model and the statements give a meaning to: no value of a two-limb kernel may have one
# (rules.py checks it). The binders of the statements are checked for each statement (_bound).
RESERVED = frozenset({'pzero', 'pinf', 'cmax', 'cnan', 'neg', 'abs', 'lt', 'le', 'eq', 'add', 'sub',
                      'unord', 'float', 'xval', 'xopp', 'xreal', 'nan', 'finite', 'val', 'omega', 'infinity',
                      'zero', 'upper', 'pair', 'same'}) | frozenset(UP_NAMES.values()) | frozenset(FUNCTIONS)


class PrintError(Exception):
    pass


def _kernels(kernels):
    """The kernels of the family: the set's `upward2` (a plain dict of them is taken as it is)."""
    return getattr(kernels, 'upward2', kernels)


# ---------------------------------------------------------------------------------------------
# The bound-major order

def _input_states(k):
    """The states of two limbs among k's inputs: the requirements upward(UH, UL, NH, NL)."""
    return [r[1:] for r in k.requires if r[0] == ir.UPWARD and len(r) == 5]


def _output_state(k):
    """The state of two limbs among k's outputs, (UH, UL, NH, NL), or None: the result its claim
    names."""
    if not k.ensures:
        return None
    e = k.ensures[0]
    for res in (e, e.get('of')):
        if isinstance(res, dict) and isinstance(res.get('upper'), list) and isinstance(res.get('nlower'), list):
            return tuple(res['upper']) + tuple(res['nlower'])
    return None


def _order(names, states):
    """The names in model order: each state of `states` in bound-major order at the place of the
    first of its limbs; every other name keeps its place."""
    out, done = [], set()
    for n in names:
        if n in done:
            continue
        st = next((s for s in states if n in s), None)
        if st is None:
            out.append(n)
        else:
            out.extend(st)
            done.update(st)
    return out


def model_inputs(k):
    """The inputs of k's definition, bound-major."""
    return _order(k.input_limbs, _input_states(k))


def model_outputs(k):
    """The outputs of k's definition, bound-major."""
    st = _output_state(k)
    return _order(k.output_limbs, [st] if st else [])


def _permute(k, values, names, order):
    """values given in the order of names, in the order `order` (a permutation of names)."""
    where = {n: i for i, n in enumerate(names)}
    return [values[where[n]] for n in order]


# ---------------------------------------------------------------------------------------------
# The variables

def _variables(k, family):
    """The variables of the section that the closed definition of k takes, in section order."""
    used = set()
    for p in ir.prims(k, family):
        if p.op not in SPELL:
            raise PrintError(f'kernel {k.name}: the model of the two-limb round-up interval has no {p.op}')
        used.update(OP_VARIABLES.get(p.op, ()))
        for a in p.args:
            if a.const and a.name == 'nan':
                used.add('nan_const')
    return [n for n, _ in NANS if n in used] + [f for f in FUNCTIONS if f in used]


def _binders(names, assumes=()):
    """(nan_plus nan_minus : nan2 prec emax) ... and on a line of their own the operations given by a
    property, each with its property: (min_nl max_nl : ...) (min_nl_ok_ : ...) (max_nl_ok_ : ...)
    (le0 lt0 : ...) (le0_ok_ : sign_ok ... le0) (lt0_ok_ : sign_ok ... lt0) (same : ...) (same_ok_ : ...).
    Consecutive variables of one type share a binder; a statement binds only the tests its kernel
    uses, each with sign_ok (IeeeUpwardOperations.v: a property of one test). Each property of
    `assumes` (the kernel's `assumes:`, ir.UPWARD2_ASSUMES) is a binder on a line of its own after
    those of its operation: (max_nl_nan_ok_ : max_nl_nan_ok prec emax max_nl)."""
    types = dict(NANS)
    out = []
    for n in names:
        if n in FUNCTIONS:
            continue
        t = f'{types[n]} prec emax' if types[n] else CONST_NAN_TYPE
        if out and out[-1][1] == t:
            out[-1][0].append(n)
        else:
            out.append(([n], t))
    lines = []
    for ns, t in out:          # at most 100 columns after the indentation of 9
        b = f'({" ".join(ns)} : {t})'
        if lines and len(lines[-1]) + 1 + len(b) <= 91:
            lines[-1] += ' ' + b
        else:
            lines.append(b)
    def extra(fs):
        return [f'({p}_ : {p} prec emax {f})' for f in fs for p in assumes if ir.UPWARD2_ASSUMES[p] == f]
    mins = [f for f in ('min_nl', 'max_nl') if f in names]
    if mins:
        lines += [f'({" ".join(mins)} : {FUNCTION_TYPE[mins[0]]})',
                  ' '.join(f'({f}_ok_ : {f}_ok prec emax {f})' for f in mins)] + extra(mins)
    signs = [f for f in ('le0', 'lt0') if f in names]
    if signs:
        decl = f'({" ".join(signs)} : {FUNCTION_TYPE["le0"]})'
        oks = ' '.join(f'({f}_ok_ : sign_ok prec emax {f})' for f in signs)
        lines += ([f'{decl} {oks}'] if len(decl) + 1 + len(oks) <= 91 else [decl, oks]) + extra(signs)
    if 'same' in names:
        lines.append(f'(same : {FUNCTION_TYPE["same"]}) (same_ok_ : same_ok prec emax same)')
        lines += extra(['same'])
    return lines


# ---------------------------------------------------------------------------------------------
# Upward2Model.v

def _operand(a):
    if not a.const:
        return a.name
    if a.name == ir.ZERO:
        return 'pzero'
    if a.name == 'inf':
        return 'pinf'
    if a.name == 'nan':
        return 'cnan'
    if a.name == ir.MAX:
        return 'cmax'
    if ir.up(a.name) in UP_NAMES:
        return UP_NAMES[ir.up(a.name)]
    raise PrintError(f'const {a.name} is no constant of the two-limb round-up interval')


def _type(kind):
    return 'bool' if kind == ir.MASK else 'float'


def _params(names, kinds):
    out = []
    for v, kind in zip(names, kinds):
        if out and out[-1][1] == kind:
            out[-1][0].append(v)
        else:
            out.append(([v], kind))
    return ''.join(f' ({" ".join(vs)} : {_type(kind)})' for vs, kind in out)


def _pattern(names):
    return names[0] if len(names) == 1 else "'(" + ', '.join(names) + ')'


def definition(k, family):
    """One kernel as a Rocq definition: each statement a let, a pair line its two statements; the
    inputs and the outputs bound-major, a call's arguments and results by the callee's order."""
    ins = model_inputs(k)
    kinds = dict(zip(k.input_limbs, k.input_kinds))
    okinds = dict(zip(k.output_limbs, k.output_kinds))
    outs = model_outputs(k)
    lines = [f'(* {k.name}: {k.source or "no source given"}. *)',
             f'Definition {k.name}{_params(ins, [kinds[v] for v in ins])} : '
             f'{" * ".join(_type(okinds[v]) for v in outs)} :=']
    for st in k.body:
        args = [_operand(a) for a in st.args]
        if st.is_call:
            callee = family[st.op]
            cargs = _permute(callee, args, callee.input_limbs, model_inputs(callee))
            cdsts = _permute(callee, list(st.dsts), callee.output_limbs, model_outputs(callee))
            lines.append(f'  let {_pattern(cdsts)} := {" ".join([st.op] + cargs)} in')
        else:
            if st.op not in SPELL:
                raise PrintError(f'kernel {k.name}: the model of the two-limb round-up interval has no {st.op}')
            lines.append(f'  let {st.dsts[0]} := {SPELL[st.op].format(*args)} in')
    lines.append(f'  {outs[0]}.' if len(outs) == 1 else f'  ({", ".join(outs)}).')
    return lines


def model(kernels):
    family = _kernels(kernels)
    lines = [HEADER, '',
             '(* The IEEE model of the two-limb kernels of the round-up interval',
             '   (docs/developer/design/upward-multi.md, "Statements"): one function per kernel over Flocq\'s',
             '   binary_float prec emax, with the operations of IeeeUpwardOperations.v (add_ru, sub_ru, mul_ru,',
             '   fma_ru, fms_ru rounded toward +infinity, one rounding each; unord; Omega, cmax) and those of',
             '   IeeeOperations.v (neg, abs, the comparisons, the constants; add and sub rounded to nearest, for',
             '   the conversion to the default type), in a section whose variables are the NaN functions of',
             '   those operations and the operations given by a property only: min_nl and max_nl, the sign',
             '   tests le0 and lt0 and the test of equal bits same, variables since the statements are about',
             '   every such function with its property, which every machine form has. Closing the section',
             '   abstracts each definition over the variables it uses. The inputs and the outputs are',
             '   bound-major: a state of two limbs is uh ul nh nl. A pair line is its two statements, lane 0',
             '   first; a call stays a call; the names of the values are those of the kernel descriptions. *)',
             'From Stdlib Require Import Reals ZArith.',
             'From Flocq Require Import Core Binary.',
             f'From {THEORIES_PATH} Require IeeeOperations IeeeUpwardOperations.',
             '',
             'Section Upward2Kernels.',
             'Variable prec emax : Z.',
             'Context {prec_gt_0_ : Prec_gt_0 prec}.',
             'Context {prec_lt_emax_ : BinarySingleNaN.Prec_lt_emax prec emax}.',
             '',
             'Notation float := (binary_float prec emax).',
             'Notation nan_of := {x : float | is_nan prec emax x = true}.',
             '',
             'Variable nan_plus : float -> float -> nan_of.',
             'Variable nan_minus : float -> float -> nan_of.',
             'Variable nan_mult : float -> float -> nan_of.',
             'Variable nan_fma : float -> float -> float -> nan_of.',
             'Variable nan_opp : float -> nan_of.',
             'Variable nan_abs : float -> nan_of.',
             'Variable nan_const : nan_of.']
    lines += [f'Variable {f} : {MODEL_TYPE[f]}.' for f in FUNCTIONS]
    lines += ['',
              '(* The operations, applied to the variables of this section. *)',
              'Local Notation pzero := (IeeeOperations.pzero prec emax).',
              'Local Notation pinf := (IeeeOperations.pinf prec emax).',
              'Local Notation cnan := (IeeeOperations.cnan prec emax nan_const).',
              'Local Notation cmax := (IeeeUpwardOperations.cmax prec emax).',
              'Local Notation neg := (IeeeOperations.neg prec emax nan_opp).',
              'Local Notation abs := (IeeeOperations.abs prec emax nan_abs).',
              'Local Notation lt := (IeeeOperations.lt prec emax).',
              'Local Notation le := (IeeeOperations.le prec emax).',
              'Local Notation eq := (IeeeOperations.eq prec emax).',
              'Local Notation add := (IeeeOperations.add prec emax nan_plus).',
              'Local Notation sub := (IeeeOperations.sub prec emax nan_minus).',
              'Local Notation add_ru := (IeeeUpwardOperations.add_ru prec emax nan_plus).',
              'Local Notation sub_ru := (IeeeUpwardOperations.sub_ru prec emax nan_minus).',
              'Local Notation mul_ru := (IeeeUpwardOperations.mul_ru prec emax nan_mult).',
              'Local Notation fma_ru := (IeeeUpwardOperations.fma_ru prec emax nan_fma).',
              'Local Notation fms_ru := (IeeeUpwardOperations.fms_ru prec emax nan_opp nan_fma).',
              'Local Notation unord := (IeeeUpwardOperations.unord prec emax).']
    ups = sorted({ir.up(a.name) for k in family.values() for st in k.body for a in st.args
                  if a.const and ir.up(a.name) is not None})
    for u in ups:
        if u not in UP_NAMES:
            raise PrintError(f'const up({u}) is no constant of the two-limb round-up interval')
        term = rocq.up_term(f'up({u})', {}, 'bpow radix2 (- prec)', 'bpow radix2 (3 - emax - prec)')
        lines += ['', f'(* up({u}), as a number of the format: {u} rounded up. *)',
                  f'Definition {UP_NAMES[u]} : float :=',
                  f'  IeeeOperations.const_of prec emax (round radix2 (FLT_exp (3 - emax - prec) prec) Zceil '
                  f'{rocq._paren(term)}).']
    for k in family.values():
        lines += [''] + definition(k, family)
    lines += ['', 'End Upward2Kernels.']
    return '\n'.join(lines) + '\n'


# ---------------------------------------------------------------------------------------------
# Upward2Statements.v

def _comment(k):
    return f'{k.name}: {k.source or "no source given"}. IEEE-model status: {k.ieee_status or "unverified"}.'


def _statement(k, lines):
    return [f'(* {_comment(k)} *)', f'Definition {k.name}_spec : Prop :='] + lines


def _head(k, family):
    """The binders of every statement: the format and its instances, the variables of the kernel's
    definition (and the property of each operation given by one), the precision when its minimum is
    above 1, the inputs bound-major; and the properties the kernel's `assumes:` adds."""
    names = _variables(k, family)
    for p in k.assumes:
        if ir.UPWARD2_ASSUMES[p] not in names:
            raise PrintError(f'kernel {k.name}: assumes {p}, a property of {ir.UPWARD2_ASSUMES[p]}, which the '
                             'kernel does not use')
    binders = _binders(names, k.assumes)
    lines = ['  forall (prec emax : Z) (prec_gt_0_ : Prec_gt_0 prec)',
             '         (prec_lt_emax_ : BinarySingleNaN.Prec_lt_emax prec emax)' + ('' if binders else ',')]
    for i, b in enumerate(binders):
        lines.append(f'         {b}' + (',' if i == len(binders) - 1 else ''))
    if (k.min_precision or 1) > 1:
        lines.append(f'  ({k.min_precision} <= prec)%Z ->')
    kinds = dict(zip(k.input_limbs, k.input_kinds))
    ins = model_inputs(k)
    limbs = [v for v in ins if kinds[v] == ir.LIMB]
    masks = [v for v in ins if kinds[v] == ir.MASK]
    lines.append(f'  forall {" ".join(limbs)} : {FLOAT},')
    if masks:
        lines.append(f'  forall {" ".join(masks)} : bool,')
    return lines


def _hypotheses(k):
    lines = []
    for r in k.requires:
        if r[0] == ir.UPWARD and len(r) == 5:
            lines.append(f'  upward_2 {" ".join(r[1:])} ->')
        elif r[0] == ir.UPWARD:
            lines.append(f'  upward_1 {r[1]} {r[2]} ->')
        elif r[0] == 'interval':
            groups = {g.name: g for g in k.inputs}
            lo, hi = groups[r[1]], groups[r[2]]
            n = len(lo.limbs)
            if n != len(hi.limbs) or n not in (1, 2):
                raise PrintError(f'kernel {k.name}: interval {r[1]} {r[2]}: two bounds of one limb or two each')
            lines.append(f'  interval_{n} {" ".join(lo.limbs + hi.limbs)} ->')
        else:
            raise PrintError(f'kernel {k.name}: no reading of the requirement {r[0]} in the two-limb round-up '
                             'interval')
    return lines


def _let(k, family):
    call = ' '.join([f'Upward2Model.{k.name} prec emax'] + _variables(k, family))
    return [f'  let {_pattern(model_outputs(k))} :=', f'    {call}', f'      {" ".join(model_inputs(k))} in']


def _bound(k, names):
    """The names a statement binds must be no input or output of the kernel."""
    taken = set(k.input_limbs) | set(k.output_limbs)
    if taken & set(names):
        raise PrintError(f'kernel {k.name}: {", ".join(sorted(taken & set(names)))} is bound in its statement, '
                         'and is a name of an input or an output')


class _Set:
    """A set of the claims, in the vocabulary of the statements: a state of two limbs
    {upper: [UH, UL], nlower: [NH, NL]}, a state of one limb {upper, nlower}, or a default interval
    {lower, upper} of bounds of one limb or of two (the limbs of a group)."""

    def __init__(self, k, names):
        groups = {g.name: g for g in k.inputs + k.outputs}
        if 'nlower' in names and isinstance(names['upper'], list):
            self.kind, self.n = 'upward', 2
            self.limbs = tuple(names['upper']) + tuple(names['nlower'])
        elif 'nlower' in names:
            self.kind, self.n = 'upward', 1
            self.limbs = (names['upper'], names['nlower'])
        else:
            lo, hi = names['lower'], names['upper']
            lo = groups[lo].limbs if lo in groups else (lo,)
            hi = groups[hi].limbs if hi in groups else (hi,)
            self.kind, self.n = 'interval', len(lo)
            self.limbs = tuple(lo) + tuple(hi)

    @property
    def args(self):
        return ' '.join(self.limbs)

    def canonical(self):
        return f'{self.kind}_{self.n} {self.args}'

    def empty(self):
        return f'{self.kind}_empty_{self.n} {self.args}'

    def nonempty(self):
        return f'{self.kind}_nonempty_{self.n} {self.args}'

    def bounded(self):
        return f'{self.kind}_bounded_{self.n} {self.args}'

    def member(self, z=None):
        text = f'in_{self.kind}_{self.n} {self.args}'
        return f'{text} {z}' if z else text

    def _x(self, limbs):
        return f'xval_2 {" ".join(limbs)}' if len(limbs) == 2 else f'xval {limbs[0]}'

    def lower(self):
        h = len(self.limbs) // 2
        if self.kind == 'upward':
            return f'xopp ({self._x(self.limbs[h:])})'
        return self._x(self.limbs[:h])

    def upper(self):
        h = len(self.limbs) // 2
        return self._x(self.limbs[:h]) if self.kind == 'upward' else self._x(self.limbs[h:])

    def values(self):
        """The real values of the bounds of a state of two limbs: - (nh + nl) and uh + ul."""
        uh, ul, nh, nl = self.limbs
        return f'(- (val {nh} + val {nl}))', f'(val {uh} + val {ul})'


def _strip(term):
    """A term without its outer parentheses, when they enclose all of it."""
    if term.startswith('(') and term.endswith(')'):
        depth = 0
        for i, ch in enumerate(term):
            depth += {'(': 1, ')': -1}.get(ch, 0)
            if depth == 0 and i < len(term) - 1:
                return term
        return term[1:-1]
    return term


def _constant(k, text):
    """A constant of a claim (rel, abs) as a term over R: u = 2^-prec, eta = 2^emin."""
    try:
        tree = expr.parse(text)
    except expr.ExprError as x:
        raise PrintError(f'kernel {k.name}: constant {text!r}: {x}')
    if expr.names(tree) - {'u', 'eta'}:
        raise PrintError(f'kernel {k.name}: constant {text!r} is over u and eta')
    # The shapes of the claims, as the design page writes them: N * u^2 and N * eta.
    if tree[0] == 'mul' and tree[1][0] == 'int' and tree[2] in (('pow', ('name', 'u'), 2), ('name', 'eta')):
        unit = '(bpow radix2 (- prec)) ^ 2' if tree[2][0] == 'pow' else 'bpow radix2 (ieee_emin prec emax)'
        return f'{tree[1][1]} * {unit}'
    return _strip(rocq._term(tree, lambda n: {'u': '(bpow radix2 (- prec))',
                                              'eta': 'bpow radix2 (ieee_emin prec emax)'}[n]))


R_FUNCTIONS = {'add': 'Rplus', 'sub': 'Rminus', 'mul': 'Rmult'}


def _function(tree, used, real):
    """The function of a set over its operands, in their order: Rplus, Rminus, Rmult, Ropp for an
    operation of the operands in that order, a fun otherwise."""
    names = [('name', n) for n in used]
    if tree[0] in R_FUNCTIONS and len(tree) == 3 and list(tree[1:]) == names:
        return R_FUNCTIONS[tree[0]]
    if tree[0] == 'neg' and len(names) == 1 and tree[1] == names[0]:
        return 'Ropp'
    body = _strip(rocq._term(tree, lambda n: real[n]))
    return f'(fun {" ".join(real[n] for n in used)} : R => {body})'


def _interval_spec(k, family, e):
    """encloses_interval. With tight outward (the sums, the products, the numbers, the conversion
    from the default type): I1, I2, I3, I4' and I5' of the design page, "Two limbs: I1 to I5". With
    tight none (the slow path of the products): I1, I2, I3 and I5', no distance. With tight exact or
    rounded (the negation, the bounds, the conversion to one limb): I1 to I3, the bounds of a
    nonempty result exactly those of the range, or their roundings, and I5, bounded exactly when the
    range is within Omega."""
    if 'nlower' in e:
        z = _Set(k, {'upper': e['upper'], 'nlower': e['nlower']})
    else:
        z = _Set(k, {'lower': e['lower'], 'upper': e['upper']})
    sets = {x: _Set(k, b) for x, b in e['intervals'].items()}
    numbers = list(e.get('numbers', []))
    tree = expr.parse(e['set'])
    used = [n for n in list(sets) + numbers if n in expr.names(tree)]
    if len(used) not in (1, 2) or len(used) != len(sets) + len(numbers):
        raise PrintError(f'kernel {k.name}: a set over {len(used)} names has no range_N in the vocabulary')
    real = {n: (f"{n}'" if n in numbers else n) for n in used}
    big = {n: n.upper() for n in used}
    _bound(k, list(real.values()) + ['lo', 'hi', 'z', 'A', 'B'] + list(big.values()))
    S = f'range_{len(used)} {_function(tree, used, real)} {" ".join(big[n] for n in used)}'
    lines = _head(k, family) + _hypotheses(k) + _let(k, family)
    for n in used:
        lines.append(f'  let {big[n]} := {sets[n].member() if n in sets else f"in_number_1 {n}"} in')
    tight = e['tight']
    outward = tight['kind'] == 'outward'
    if outward:
        if not (isinstance(z.limbs, tuple) and len(z.limbs) == 4 and z.kind == 'upward'):
            raise PrintError(f'kernel {k.name}: tight outward is claimed of a state of two limbs')
        lines += [f'  let A := {_constant(k, tight["rel"])} in', f'  let B := {_constant(k, tight["abs"])} in']
    empties = ' \\/ '.join(sets[x].empty() for x in sets)
    body = rocq._term(tree, lambda n: real[n])
    claims = [z.canonical(), f'({z.empty()} <->\n   {empties})',
              f'(forall {" ".join(real[n] for n in used)} : R, ' +
              ' '.join(f'{big[n]} {real[n]} ->' for n in used) + f' {z.member(body)})']
    bounded = ' '.join([f'{sets[x].bounded()} ->' for x in sets] + [f'finite {n} ->' for n in numbers])
    if outward:
        if tight.get('when') != 'bounded_when' or [c.get('exp') for c in e['bounded_when']] != [-1] \
                or [c.get('omega') for c in e.get('bounded_only_when', [])] != [True]:
            raise PrintError(f'kernel {k.name}: the two-limb round-up interval claims I4\' as tight outward with '
                             'when=bounded_when, bounded_when=abs_le(SET,-1), and I5\' as '
                             'bounded_only_when=abs_le(SET,omega)')
        lo, hi = z.values()
        claims.append(f'({bounded}\n   forall lo hi : R,\n   range_lower ({S}) (XFin lo) ->\n'
                      f'   range_upper ({S}) (XFin hi) ->\n'
                      f'   Rabs lo <= bpow radix2 (emax - 1) -> Rabs hi <= bpow radix2 (emax - 1) ->\n'
                      f'   {z.bounded()} /\\\n   lo - {lo} <= A * Rabs lo + B /\\\n'
                      f'   {hi} - hi <= A * Rabs hi + B)')
        claims.append(f'({z.bounded()} ->\n   forall z : R, {S} z -> Rabs z <= omega prec emax)')
    elif tight['kind'] == 'none':
        # The slow path of the products (upward-multi.md, decision 9): I1 to I3 and I5', no distance.
        if not (z.kind == 'upward' and z.n == 2) or set(tight) != {'kind'} or e['bounded_when'] \
                or [c.get('omega') for c in e.get('bounded_only_when', [])] != [True]:
            raise PrintError(f'kernel {k.name}: tight none is claimed of a state of two limbs, with I5\' as '
                             'bounded_only_when=abs_le(SET,omega) and no bounded_when')
        claims.append(f'({z.bounded()} ->\n   forall z : R, {S} z -> Rabs z <= omega prec emax)')
    else:
        nonempty = ' '.join(f'{sets[x].nonempty()} ->' for x in sets)
        if tight['kind'] == 'exact':
            bounds = f'{z.lower()} = lo /\\ {z.upper()} = hi'
        elif tight['kind'] == 'rounded' and set(tight) == {'kind'}:
            bounds = f'{z.lower()} = xrd prec emax lo /\\ {z.upper()} = xru prec emax hi'
        else:
            raise PrintError(f'kernel {k.name}: the tightness of the two-limb round-up interval is outward, exact '
                             'or rounded')
        claims.append(f'({nonempty}\n   forall lo hi : xreal,\n   range_lower ({S}) lo ->\n'
                      f'   range_upper ({S}) hi ->\n   {bounds})')
        if not e.get('bounded_exactly') or [c.get('omega') for c in e['bounded_when']] != [True]:
            raise PrintError(f'kernel {k.name}: the two-limb round-up interval claims I5 as '
                             'bounded_when=abs_le(SET,omega) bounded_exactly')
        claims.append(f'({bounded}\n   ({z.bounded()} <->\n    forall z : R,\n    {S} z ->\n'
                      f'    Rabs z <= omega prec emax))')
    lines.append('  ' + ' /\\\n  '.join(claims) + '.')
    return _statement(k, lines)


def _makes_interval_spec(k, family, e):
    """makes_interval: the constructor: canonical; the interval of the two values when they describe
    a nonempty one (zero second limbs); the whole line (+inf, 0, +inf, 0) for a NaN and for the same
    infinity twice; the empty set for reversed bounds."""
    z = _Set(k, {'upper': e['upper'], 'nlower': e['nlower']})
    lo, hi = e['from']['lower'], e['from']['upper']
    _bound(k, ['s'])
    uh, ul, nh, nl = z.limbs
    lines = _head(k, family) + _hypotheses(k) + _let(k, family)
    claims = [z.canonical(),
              f'(xnonempty (xval {lo}) (xval {hi}) ->\n   {z.lower()} = xval {lo} /\\ {z.upper()} = xval {hi} /\\ '
              f'zero {ul} /\\ zero {nl})',
              f'(nan {lo} \\/ nan {hi} \\/ (exists s : bool, xval {lo} = XInf s /\\ xval {hi} = XInf s) ->\n'
              f'   {uh} = infinity prec emax false /\\ {nh} = infinity prec emax false /\\ zero {ul} /\\ zero {nl})',
              f'(xlt (xval {hi}) (xval {lo}) = true -> {z.empty()})']
    lines.append('  ' + ' /\\\n  '.join(claims) + '.')
    return _statement(k, lines)


def _same_set_spec(k, family, e):
    """same_set: the output (of) is canonical, empty exactly when the input (from) is, has the same
    members, and for a nonempty input the same bounds as extended real numbers."""
    of, src = _Set(k, e['of']), _Set(k, e['from'])
    _bound(k, ['z'])
    lines = _head(k, family) + _hypotheses(k) + _let(k, family)
    claims = [of.canonical(), f'({of.empty()} <-> {src.empty()})',
              f'(forall z : R, {of.member("z")} <-> {src.member("z")})',
              f'({src.nonempty()} ->\n   {of.lower()} = {src.lower()} /\\ {of.upper()} = {src.upper()})']
    lines.append('  ' + ' /\\\n  '.join(claims) + '.')
    return _statement(k, lines)


def _width_spec(k, family, e):
    """width: NaN for the empty set, +inf for an unbounded state; for a bounded one of width W, at
    least W, and within the threshold 2^(emax - 1) finite and at most RU(W + A W + B). With half (the
    radius): the same of W/2, at most RU(RU(W + A W + B) / 2)."""
    x = _Set(k, e['intervals'][e['set']])
    w = e['of']
    half = e.get('half', False)
    _bound(k, ['A', 'B', 'W'])
    lines = _head(k, family) + _hypotheses(k) + _let(k, family)
    lines += [f'  let A := {_constant(k, e["rel"])} in', f'  let B := {_constant(k, e["abs"])} in']
    lo, hi = x.values()
    least = '(W / 2)' if half else 'W'
    top = 'ru_real prec emax (W + A * W + B)'
    if half:
        top = f'ru_real prec emax ({top} / 2)'
    claims = [f'({x.empty()} -> nan {w})',
              f'({x.nonempty()} -> ~ {x.bounded()} -> {w} = infinity prec emax false)',
              f'({x.nonempty()} -> {x.bounded()} ->\n   let W := {hi} + {lo[3:-1]} in\n'
              f'   xle (XFin {least}) (xval {w}) = true /\\\n'
              f'   (W <= bpow radix2 (emax - 1) -> finite {w} /\\ val {w} <= {top}))']
    lines.append('  ' + ' /\\\n  '.join(claims) + '.')
    return _statement(k, lines)


REL = {'lt': '<', 'le': '<=', 'eq': '='}


def _holds(k, e, sets):
    """The relation of a certain entry as a proposition, as the one-limb printer states it
    (upward._holds), over states of two limbs; member 0 is the point 0."""
    rel, args = e['rel'], e['args']
    if rel in REL:
        names = [a for a in args if a != ir.ZERO]
        body = f'{args[0]} {REL[rel]} {args[1]}'
        ne = ' /\\ '.join(sets[x].nonempty() for x in names)
        return (f'{ne} /\\\n    (forall {" ".join(names)} : R, ' + ' '.join(f'{sets[x].member(x)} ->' for x in names) +
                f' {body})')
    if rel == 'member':
        p, s = args
        if p == ir.ZERO:
            return sets[s].member('0')
        return f'finite {p} /\\ {sets[s].member(f"(val {p})")}'
    x = args[0]
    if rel == 'empty':
        return sets[x].empty()
    if rel == 'entire':
        return f'(forall z : R, {sets[x].member("z")})'
    text = s1_relation(rel, args, sets)
    if text is None:
        raise PrintError(f'kernel {k.name}: no reading of the relation {rel} in the two-limb round-up interval')
    return text


def s1_relation(rel, args, sets):
    """Stage S1: the relations of IEEE 1788 that the one-limb printer states
    (upward._holds), in the same words over states of two or four limbs (sets: _Set of this module
    or of upward4.py): common, a member and every member within some bound; less, every member of x
    at most some member of y and every member of y at least some member of x (strictly for
    strict_less). None for another relation."""
    x = args[0]
    if rel == 'common':
        return (f'((exists z : R, {sets[x].member("z")}) /\\\n    '
                f'(exists d : R, forall z : R, {sets[x].member("z")} -> Rabs z <= d))')
    if rel in ('less', 'strict_less'):
        y = args[1]
        op = '<=' if rel == 'less' else '<'
        return (f'((forall z : R, {sets[x].member("z")} -> exists w : R, {sets[y].member("w")} /\\ z {op} w) /\\\n'
                f'    (forall w : R, {sets[y].member("w")} -> exists z : R, {sets[x].member("z")} /\\ z {op} w))')
    return None


def _predicate_spec(k, family, e):
    """certain, exact: the mask true exactly when the relation holds."""
    if not e.get('exact') or e['kind'] != 'certain':
        raise PrintError(f'kernel {k.name}: the predicates of the two-limb round-up interval are certain and exact')
    sets = {x: _Set(k, b) for x, b in e['intervals'].items()}
    _bound(k, list(sets) + ['z', 'w', 'd'])
    lines = _head(k, family) + _hypotheses(k) + _let(k, family)
    lines.append(f'  ({e["of"]} = true <->\n    {_holds(k, e, sets)}).')
    return _statement(k, lines)


PRINTERS = {'encloses_interval': _interval_spec, 'makes_interval': _makes_interval_spec,
            'same_set': _same_set_spec, 'width': _width_spec, 'certain': _predicate_spec}


def kernel_statement(k, kernels):
    """The statement K_spec of one two-limb kernel, as a list of lines."""
    family = _kernels(kernels)
    if len(k.ensures) != 1 or k.ensures[0]['kind'] not in PRINTERS:
        raise PrintError(f'kernel {k.name}: a two-limb kernel of the round-up interval has one claim, of the kinds '
                         f'{", ".join(PRINTERS)}')
    e = k.ensures[0]
    return PRINTERS[e['kind']](k, family, e)


def statements(kernels):
    family = _kernels(kernels)
    lines = [HEADER, '',
             '(* The statements about the IEEE model of the two-limb round-up interval (Upward2Model.v), built',
             '   from the claims in the shapes of docs/developer/design/upward-multi.md, "Statements", in the',
             '   vocabulary of IeeeUpwardVocabulary2.v, IeeeUpwardVocabulary.v, IeeeIntervalVocabulary.v and',
             '   IeeeVocabulary.v: for all precisions from the kernel\'s minimum on and all emax with',
             '   prec < emax, for every choice of the NaN each operation returns and every min_nl, max_nl,',
             '   le0, lt0 and same with their properties (IeeeUpwardOperations.v); the sums and the products',
             '   are rounded toward +infinity, and emin = 3 - emax - prec. A state of two limbs is written',
             '   bound-major, uh ul nh nl. A hand-written proof of statement S is a theorem whose type is',
             '   exactly S. The formats of the C++ types are instances: binary64 (`double`, prec = 53,',
             '   emax = 1024) and binary32 (`float`, prec = 24, emax = 128), each at or above every kernel\'s',
             '   minimum precision; Upward2Audit.v checks every theorem at both. *)',
             'From Stdlib Require Import Reals ZArith.',
             'From Flocq Require Import Core Binary.',
             f'From {THEORIES_PATH} Require Import IeeeVocabulary IeeeIntervalVocabulary IeeeUpwardOperations '
             'IeeeUpwardVocabulary IeeeUpwardVocabulary2.',
             f'From {GEN_PATH} Require Upward2Model.',
             'Open Scope R_scope.']
    for k in family.values():
        lines += [''] + kernel_statement(k, family)
    return '\n'.join(lines) + '\n'


# ---------------------------------------------------------------------------------------------
# Upward2Audit.v

def audit(kernels):
    """For every two-limb kernel whose ieee_status is proved, the check that its ieee_theorem has
    exactly the generated statement as its type, and its assumptions; then the theorem at each
    format of FORMATS (instances) and its assumptions. Nothing else is printed."""
    family = _kernels(kernels)
    verified = [k for k in family.values() if k.ieee_theorem and k.ieee_status == 'proved']
    lines = [HEADER, '',
             '(* For every statement of the two-limb round-up interval whose theorem is named',
             '   (ieee_theorem): the theorem has exactly the generated statement as its type, and the axioms',
             '   it depends on are printed, for the audit script to compare with the allow-list. Then the',
             '   theorem at each format of the C++ types the library compiles the kernels for,',
             f'   {INSTANCES_TEXT}, and its axioms.',
             '   Nothing else is printed. *)',
             'From Stdlib Require Import ZArith.',
             f'From {GEN_PATH} Require Import Upward2Statements.']
    for m in sorted({rocq.theory_module(k.ieee_theorem[0]) for k in verified}):
        lines.append(f'From {THEORIES_PATH} Require Import {m}.')
    if not verified:
        lines += ['', '(* No statement of the two-limb round-up interval has a theorem yet. *)']
    for k in verified:
        lines += ['', f'Definition {k.name}_audit : {k.name}_spec := {k.ieee_theorem[1]}.',
                  f'Print Assumptions {k.ieee_theorem[1]}.']
        lines += instances(k, k.ieee_theorem[1], _binders(_variables(k, family), k.assumes))
    return '\n'.join(lines) + '\n'


# The formats of the C++ types the library compiles the kernels for, each an instance of every
# statement (prec < emax, and prec at least the kernel's minimum precision): binary64 is `double`,
# binary32 is `float`. Each audit applies the theorem to the format's prec and emax, to the proofs of
# 0 < prec and prec < emax (eq_refl: they compute) and, where the statement has one, to a proof of
# its minimum precision (Z.leb_le: it computes), and prints the assumptions of the result.
FORMATS = (('binary64', 53, 1024), ('binary32', 24, 128))
INSTANCES_TEXT = ' and '.join(f'{n} (prec = {p}, emax = {e})' for n, p, e in FORMATS)


def binder_names(binders):
    """The names the binder lines of _binders bind, in order."""
    out = []
    for line in binders:
        depth, start = 0, None
        for i, c in enumerate(line):
            if c == '(':
                if depth == 0:
                    start = i + 1
                depth += 1
            elif c == ')':
                depth -= 1
                if depth == 0:
                    out += line[start:i].split(' : ', 1)[0].split()
    return out


def _wrapped(head, words, indent, tail=''):
    """head and the words, then tail, in lines of at most 100 columns, the later ones indented."""
    lines = [head]
    for w in words + ([tail] if tail else []):
        if len(lines[-1]) + 1 + len(w) > 100:
            lines.append(indent + w)
        else:
            lines[-1] += ' ' + w
    return lines


def instances(k, theorem, binders):
    """The theorem of kernel k at each format of FORMATS, K_binary64 and K_binary32, and the
    `Print Assumptions` of each. A statement is `forall prec emax (Prec_gt_0 prec)
    (Prec_lt_emax prec emax) BINDERS, (m <= prec)%Z -> ...` when its minimum precision m is above 1:
    the instance takes BINDERS and passes them on, then the proof of m <= prec."""
    m = k.min_precision or 1
    names = binder_names(binders)
    out = []
    for fmt, p, emax in FORMATS:
        if p < m:
            raise PrintError(f'kernel {k.name}: its minimum precision {m} is above that of {fmt}')
        name = f'{k.name}_{fmt}'
        term = f'{theorem} {p}%Z {emax}%Z eq_refl eq_refl'
        if m > 1:
            out += [''] + (_wrapped(f'Definition {name} :=', ['fun'] + names + ['=>'], '  ') if names
                           else [f'Definition {name} :='])
            out += _wrapped(f'  {term}', names + [f'(proj1 (Z.leb_le {m} {p}) eq_refl).'], '    ')
        else:
            out += ['', f'Definition {name} := {term}.']
        out.append(f'Print Assumptions {name}.')
    return out
