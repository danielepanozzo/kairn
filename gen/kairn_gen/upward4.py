"""The Rocq printer of the four-limb round-up interval: proofs/gen/Upward4Model.v, Upward4Statements.v
and Upward4Audit.v (docs/developer/design/upward-k.md, "Claims", "The vocabulary").

The four-limb kernels are UNVERIFIED except those whose ieee_status is proved, whose theorem the
audit checks (Upward4Audit.v); the statements are those that stage 1 of the design page proves (I1
to I3 and I5' for the sums, the products, the numbers and the square; NaN, +inf and at least the
exact width for the width and the radius; the two-limb claims of the exact kernels; I1 to I5' with
the outward tightness of the design page for the conversion from the default type).

The four-limb kernels (named upward_*_4, ir.KernelSet.upward4, written by upward_k.py) have generated
files of their own, as the two-limb ones do, so that every other generated file stays what it was.
The model is printed as the two-limb printer prints it (upward2.py): one Rocq definition per kernel
over Flocq's binary_float prec emax, in a section whose variables are the NaN functions and the
operations given by a property only (min_nl, max_nl, le0, lt0, same with min_nl_ok, max_nl_ok,
sign_ok, same_ok), each definition abstracted over those it uses; a pair line is its two statements,
lane 0 first; a call stays a call. One difference: each statement is a ulet (proofs/theories/Ulet.v)
where the two-limb model has a let, ulet E (fun x => ...) for let x := E in ...; ulet a f is f a by
definition, and the audit states that it is the let (ulet_let). The arguments are bound-major: a
state of four limbs is the four limbs of its upper bound, then those of its lower bound negated
(u0 u1 u2 u3 n0 n1 n2 n3), and a state of two limbs (the conversions) uh ul nh nl.

The statements apply the vocabulary over lists (proofs/theories/IeeeUpwardVocabularyK.v) to the lists
of their arguments: upward_k [u0; u1; u2; u3] [n0; n1; n2; n3], in_upward_k ..., xval_k ...; a state
of two limbs is in the two-limb words, one limb in the one-limb words. The hypotheses on the
operations given by a property are those the proved two-limb statements ended up with
(upward-multi.md, decisions 10 and 11): each statement binds the property of each operation it uses,
and a kernel's `assumes:` adds max_nl_nan_ok or same_refl_ok. Like the other Rocq printers, this
one is trusted.
"""
from . import expr, ir, rocq, upward2
from .upward2 import (FLOAT, PrintError, SPELL, UP_NAMES, _binders, _bound, _constant, _function, _operand,
                      _params, _pattern, _permute, _type, _order, REL)

THEORIES_PATH = upward2.THEORIES_PATH
GEN_PATH = upward2.GEN_PATH
HEADER = rocq.HEADER
NANS, FUNCTIONS, OP_VARIABLES, MODEL_TYPE = upward2.NANS, upward2.FUNCTIONS, upward2.OP_VARIABLES, upward2.MODEL_TYPE
K = 4


def _kernels(kernels):
    """The kernels of the family: the set's `upward4` (a plain dict of them is taken as it is)."""
    return getattr(kernels, 'upward4', kernels)


# ---------------------------------------------------------------------------------------------
# The bound-major order

def _input_states(k):
    """The states among k's inputs, bound-major: the requirements upward(U0..U3, N0..N3) and, in
    the conversion from two limbs, upward(UH, UL, NH, NL)."""
    return [r[1:] for r in k.requires if r[0] == ir.UPWARD and len(r) in (5, 1 + 2 * K)]


def _output_state(k):
    """The state of two or four limbs among k's outputs, bound-major, or None: the result its claim
    names."""
    return upward2._output_state(k)


def model_inputs(k):
    return _order(k.input_limbs, _input_states(k))


def model_outputs(k):
    st = _output_state(k)
    return _order(k.output_limbs, [st] if st else [])


def _variables(k, family):
    used = set()
    for p in ir.prims(k, family):
        if p.op not in SPELL:
            raise PrintError(f'kernel {k.name}: the model of the four-limb round-up interval has no {p.op}')
        used.update(OP_VARIABLES.get(p.op, ()))
        for a in p.args:
            if a.const and a.name == 'nan':
                used.add('nan_const')
    return [n for n, _ in NANS if n in used] + [f for f in FUNCTIONS if f in used]


# ---------------------------------------------------------------------------------------------
# Upward4Model.v

def _ulet(pattern, term):
    """One statement of a four-limb definition: ulet TERM (fun PATTERN =>, closed after the result.
    ulet a f is f a by definition (proofs/theories/Ulet.v: ulet_let, it is the let), a constant that
    Rocq's kernel does not unfold when it reduces a term to weak head normal form, so that its
    conversion compares the chain of statements as written instead of the term with every value
    inlined, which reaches 10^15 nodes in the four-limb listings."""
    if pattern == 'ulet' or 'ulet' in pattern.strip("'()").split(', '):
        raise PrintError('a value of a four-limb kernel is named ulet')
    return f'  ulet {"(" + term + ")" if " " in term else term} (fun {pattern} =>'


def definition(k, family):
    """One kernel as a Rocq definition: each statement a ulet (Ulet.v), a pair line its two
    statements; the inputs and the outputs bound-major, a call's arguments and results by the
    callee's order."""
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
            lines.append(_ulet(_pattern(cdsts), " ".join([st.op] + cargs)))
        else:
            if st.op not in SPELL:
                raise PrintError(f'kernel {k.name}: the model of the four-limb round-up interval has no {st.op}')
            lines.append(_ulet(st.dsts[0], SPELL[st.op].format(*args)))
    lines.append(f'  {outs[0]}' if len(outs) == 1 else f'  ({", ".join(outs)})')
    # the closing parentheses of the statements, at most 100 a line
    n = len(k.body)
    lines += ['  ' + ')' * min(100, n - i) for i in range(0, n, 100)]
    lines[-1] += '.'
    return lines


def model(kernels):
    family = _kernels(kernels)
    lines = [HEADER, '',
             '(* The IEEE model of the four-limb kernels of the round-up interval',
             '   (docs/developer/design/upward-k.md, "Claims"); Upward4Statements.v says the IEEE-model status',
             '   of each, and Upward4Audit.v checks the theorems of those proved.',
             '   One function per kernel over Flocq\'s binary_float prec emax, as Upward2Model.v writes the',
             '   two-limb ones: the operations of IeeeUpwardOperations.v (add_ru, sub_ru, mul_ru, fma_ru,',
             '   fms_ru rounded toward +infinity, one rounding each; unord; Omega, cmax) and of',
             '   IeeeOperations.v (neg, abs, the comparisons, the constants), in a section whose variables',
             '   are the NaN functions of those operations and the operations given by a property only',
             '   (min_nl, max_nl, le0, lt0, same). Closing the section abstracts each definition over the',
             '   variables it uses. The inputs and the outputs are bound-major: a state of four limbs is',
             '   u0 u1 u2 u3 n0 n1 n2 n3, one of two limbs uh ul nh nl. A pair line is its two statements,',
             '   lane 0 first; a call stays a call; the names of the values are those of the listings',
             '   (gen/kernels/upward_*_4.kernel, written by gen/kairn_gen/upward_k.py).',
             '   Each statement is written ulet E (fun x => ...) where Upward2Model.v writes',
             '   let x := E in ...: ulet a f is f a by definition, the let (Ulet.v, ulet_let, by',
             '   reflexivity), a constant so that Rocq\'s kernel compares these long chains as written and',
             '   not with every value inlined. *)',
             'From Stdlib Require Import Reals ZArith.',
             'From Flocq Require Import Core Binary.',
             f'From {THEORIES_PATH} Require IeeeOperations IeeeUpwardOperations.',
             f'From {THEORIES_PATH} Require Import Ulet.',
             '',
             'Section Upward4Kernels.',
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
            raise PrintError(f'const up({u}) is no constant of the four-limb round-up interval')
        term = rocq.up_term(f'up({u})', {}, 'bpow radix2 (- prec)', 'bpow radix2 (3 - emax - prec)')
        lines += ['', f'(* up({u}), as a number of the format: {u} rounded up. *)',
                  f'Definition {UP_NAMES[u]} : float :=',
                  f'  IeeeOperations.const_of prec emax (round radix2 (FLT_exp (3 - emax - prec) prec) Zceil '
                  f'{rocq._paren(term)}).']
    for k in family.values():
        lines += [''] + definition(k, family)
    lines += ['', 'End Upward4Kernels.']
    return '\n'.join(lines) + '\n'


# ---------------------------------------------------------------------------------------------
# Upward4Statements.v

def _comment(k):
    return f'{k.name}: {k.source or "no source given"}. IEEE-model status: {k.ieee_status or "unverified"}.'


def _statement(k, lines):
    return [f'(* {_comment(k)} *)', f'Definition {k.name}_spec : Prop :='] + lines


def _head(k, family):
    """The binders of every statement, as at two limbs (upward2._head): the format, the variables
    of the kernel's definition with the property of each operation given by one, and the properties
    of its `assumes:`; the precision when its minimum is above 1; the inputs bound-major."""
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


def _list(names):
    return '[' + '; '.join(names) + ']'


def _hypotheses(k):
    lines = []
    for r in k.requires:
        if r[0] == ir.UPWARD and len(r) == 1 + 2 * K:
            lines.append(f'  upward_k {_list(r[1:1 + K])} {_list(r[1 + K:])} ->')
        elif r[0] == ir.UPWARD and len(r) == 5:
            lines.append(f'  upward_2 {" ".join(r[1:])} ->')
        elif r[0] == ir.UPWARD and len(r) == 3:
            lines.append(f'  upward_1 {r[1]} {r[2]} ->')
        elif r[0] == 'interval':
            groups = {g.name: g for g in k.inputs}
            lo, hi = groups[r[1]], groups[r[2]]
            n = len(lo.limbs)
            if n != len(hi.limbs) or n not in (1, 2):
                raise PrintError(f'kernel {k.name}: interval {r[1]} {r[2]}: two bounds of one limb or two each')
            lines.append(f'  interval_{n} {" ".join(lo.limbs + hi.limbs)} ->')
        else:
            raise PrintError(f'kernel {k.name}: no reading of the requirement {" ".join(r)} in the four-limb '
                             'round-up interval')
    return lines


def _let(k, family):
    call = ' '.join([f'Upward4Model.{k.name} prec emax'] + _variables(k, family))
    return [f'  let {_pattern(model_outputs(k))} :=', f'    {call}', f'      {" ".join(model_inputs(k))} in']


class _Set:
    """A set of the claims: a state of four limbs {upper: [U0..U3], nlower: [N0..N3]} in the words
    over lists; a state of two limbs or of one in the two-limb and one-limb words; a default
    interval {lower, upper} of bounds of one limb or of two."""

    def __init__(self, k, names):
        groups = {g.name: g for g in k.inputs + k.outputs}
        if 'nlower' in names and isinstance(names['upper'], list):
            self.kind, self.n = 'upward', len(names['upper'])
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
    def lists(self):
        return self.kind == 'upward' and self.n == K

    @property
    def args(self):
        if self.lists:
            return f'{_list(self.limbs[:K])} {_list(self.limbs[K:])}'
        return ' '.join(self.limbs)

    def _word(self, word):
        if self.lists:
            return f'{word.format(kind=self.kind)}_k {self.args}'
        return f'{word.format(kind=self.kind)}_{self.n} {self.args}'

    def canonical(self):
        return self._word('{kind}')

    def empty(self):
        return self._word('{kind}_empty')

    def nonempty(self):
        return self._word('{kind}_nonempty')

    def bounded(self):
        return self._word('{kind}_bounded')

    def member(self, z=None):
        text = self._word('in_{kind}')
        return f'{text} {z}' if z else text

    def _x(self, limbs):
        if len(limbs) == K:
            return f'xval_k {_list(limbs)}'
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
        """The real values of the bounds of a state of four limbs: - val_k N and val_k U."""
        if not self.lists:
            raise PrintError('the values of the bounds are of a state of four limbs')
        return f'(- val_k {_list(self.limbs[K:])})', f'(val_k {_list(self.limbs[:K])})'


def _interval_spec(k, family, e):
    """encloses_interval. With tight none (the sums, the products, the numbers, the square, the slow
    path of the products): I1, I2, I3 and I5', no distance (stage 1 of the design page). With tight
    outward (the conversion from the default type): I1 to I3, I4' with the constants of the claim
    and I5'. With tight exact or rounded (the negation, the bounds, the conversions to fewer limbs):
    I1 to I3, the bounds of a nonempty result exactly those of the range or their roundings (to one
    limb, xrd and xru; to two limbs, ru_bound_2), and I5."""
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
        if not z.lists:
            raise PrintError(f'kernel {k.name}: tight outward is claimed of a state of four limbs')
        lines += [f'  let A := {_constant(k, tight["rel"])} in', f'  let B := {_constant(k, tight["abs"])} in']
    empties = ' \\/ '.join(sets[x].empty() for x in sets)
    body = rocq._term(tree, lambda n: real[n])
    claims = [z.canonical(), f'({z.empty()} <->\n   {empties})',
              f'(forall {" ".join(real[n] for n in used)} : R, ' +
              ' '.join(f'{big[n]} {real[n]} ->' for n in used) + f' {z.member(body)})']
    bounded = ' '.join([f'{sets[x].bounded()} ->' for x in sets] + [f'finite {n} ->' for n in numbers])
    i5p = f'({z.bounded()} ->\n   forall z : R, {S} z -> Rabs z <= omega prec emax)'
    if outward:
        if tight.get('when') != 'bounded_when' or [c.get('exp') for c in e['bounded_when']] != [-1] \
                or [c.get('omega') for c in e.get('bounded_only_when', [])] != [True]:
            raise PrintError(f'kernel {k.name}: the four-limb round-up interval claims I4\' as tight outward with '
                             'when=bounded_when, bounded_when=abs_le(SET,-1), and I5\' as '
                             'bounded_only_when=abs_le(SET,omega)')
        lo, hi = z.values()
        claims.append(f'({bounded}\n   forall lo hi : R,\n   range_lower ({S}) (XFin lo) ->\n'
                      f'   range_upper ({S}) (XFin hi) ->\n'
                      f'   Rabs lo <= bpow radix2 (emax - 1) -> Rabs hi <= bpow radix2 (emax - 1) ->\n'
                      f'   {z.bounded()} /\\\n   lo - {lo} <= A * Rabs lo + B /\\\n'
                      f'   {hi} - hi <= A * Rabs hi + B)')
        claims.append(i5p)
    elif tight['kind'] == 'none':
        if not z.lists or set(tight) != {'kind'} or e['bounded_when'] \
                or [c.get('omega') for c in e.get('bounded_only_when', [])] != [True]:
            raise PrintError(f'kernel {k.name}: tight none is claimed of a state of four limbs, with I5\' as '
                             'bounded_only_when=abs_le(SET,omega) and no bounded_when')
        claims.append(i5p)
    else:
        nonempty = ' '.join(f'{sets[x].nonempty()} ->' for x in sets)
        if tight['kind'] == 'exact':
            bounds = f'{z.lower()} = lo /\\ {z.upper()} = hi'
        elif tight['kind'] == 'rounded' and set(tight) == {'kind'} and z.kind == 'upward' and z.n == 2:
            uh, ul, nh, nl = z.limbs
            bounds = f'ru_bound_2 hi {uh} {ul} /\\ ru_bound_2 (xopp lo) {nh} {nl}'
        elif tight['kind'] == 'rounded' and set(tight) == {'kind'} and z.n == 1:
            bounds = f'{z.lower()} = xrd prec emax lo /\\ {z.upper()} = xru prec emax hi'
        else:
            raise PrintError(f'kernel {k.name}: the tightness of the four-limb round-up interval is none, outward, '
                             'exact, or rounded to one limb or two')
        claims.append(f'({nonempty}\n   forall lo hi : xreal,\n   range_lower ({S}) lo ->\n'
                      f'   range_upper ({S}) hi ->\n   {bounds})')
        if not e.get('bounded_exactly') or [c.get('omega') for c in e['bounded_when']] != [True]:
            raise PrintError(f'kernel {k.name}: the four-limb round-up interval claims I5 as '
                             'bounded_when=abs_le(SET,omega) bounded_exactly')
        claims.append(f'({bounded}\n   ({z.bounded()} <->\n    forall z : R,\n    {S} z ->\n'
                      f'    Rabs z <= omega prec emax))')
    lines.append('  ' + ' /\\\n  '.join(claims) + '.')
    return _statement(k, lines)


def _later_zero(z):
    """Every limb of a state of four limbs but the heads is a zero."""
    return ' /\\ '.join(f'zero {v}' for v in z.limbs[1:K] + z.limbs[K + 1:])


def _makes_interval_spec(k, family, e):
    """makes_interval: the constructor, as at two limbs: canonical; the interval of the two values
    when they describe a nonempty one (zero later limbs); the whole line (+inf, 0, 0, 0 twice) for a
    NaN and for the same infinity twice; the empty set for reversed bounds."""
    z = _Set(k, {'upper': e['upper'], 'nlower': e['nlower']})
    if not z.lists:
        raise PrintError(f'kernel {k.name}: makes_interval is claimed of a state of four limbs')
    lo, hi = e['from']['lower'], e['from']['upper']
    _bound(k, ['s'])
    u0, n0 = z.limbs[0], z.limbs[K]
    lines = _head(k, family) + _hypotheses(k) + _let(k, family)
    claims = [z.canonical(),
              f'(xnonempty (xval {lo}) (xval {hi}) ->\n   {z.lower()} = xval {lo} /\\ {z.upper()} = xval {hi} /\\\n'
              f'   {_later_zero(z)})',
              f'(nan {lo} \\/ nan {hi} \\/ (exists s : bool, xval {lo} = XInf s /\\ xval {hi} = XInf s) ->\n'
              f'   {u0} = infinity prec emax false /\\ {n0} = infinity prec emax false /\\\n   {_later_zero(z)})',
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
    """width, stage 1: NaN for the empty set, +inf for an unbounded state, at least the width W of a
    bounded one (with half, the radius: at least W/2). No bound of the excess (stage 2)."""
    if 'rel' in e or 'abs' in e:
        raise PrintError(f'kernel {k.name}: a four-limb width claims no bound of its excess in stage 1 (no rel=, abs=)')
    x = _Set(k, e['intervals'][e['set']])
    w = e['of']
    half = e.get('half', False)
    _bound(k, ['W'])
    lines = _head(k, family) + _hypotheses(k) + _let(k, family)
    lo, hi = x.values()
    least = '(W / 2)' if half else 'W'
    claims = [f'({x.empty()} -> nan {w})',
              f'({x.nonempty()} -> ~ {x.bounded()} -> {w} = infinity prec emax false)',
              f'({x.nonempty()} -> {x.bounded()} ->\n   let W := {hi} + {lo[3:-1]} in\n'
              f'   xle (XFin {least}) (xval {w}) = true)']
    lines.append('  ' + ' /\\\n  '.join(claims) + '.')
    return _statement(k, lines)


def _holds(k, e, sets):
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
    text = upward2.s1_relation(rel, args, sets)
    if text is None:
        raise PrintError(f'kernel {k.name}: no reading of the relation {rel} in the four-limb round-up interval')
    return text


def _predicate_spec(k, family, e):
    if not e.get('exact') or e['kind'] != 'certain':
        raise PrintError(f'kernel {k.name}: the predicates of the four-limb round-up interval are certain and exact')
    sets = {x: _Set(k, b) for x, b in e['intervals'].items()}
    _bound(k, list(sets) + ['z', 'w', 'd'])
    lines = _head(k, family) + _hypotheses(k) + _let(k, family)
    lines.append(f'  ({e["of"]} = true <->\n    {_holds(k, e, sets)}).')
    return _statement(k, lines)


PRINTERS = {'encloses_interval': _interval_spec, 'makes_interval': _makes_interval_spec,
            'same_set': _same_set_spec, 'width': _width_spec, 'certain': _predicate_spec}


def kernel_statement(k, kernels):
    family = _kernels(kernels)
    if len(k.ensures) != 1 or k.ensures[0]['kind'] not in PRINTERS:
        raise PrintError(f'kernel {k.name}: a four-limb kernel of the round-up interval has one claim, of the kinds '
                         f'{", ".join(PRINTERS)}')
    e = k.ensures[0]
    return PRINTERS[e['kind']](k, family, e)


def statements(kernels):
    family = _kernels(kernels)
    lines = [HEADER, '',
             '(* The statements about the IEEE model of the four-limb round-up interval (Upward4Model.v),',
             '   each with its IEEE-model status: those proved have their theorem checked in Upward4Audit.v,',
             '   the others are UNVERIFIED (stage 1 of docs/developer/design/upward-k.md, "Claims").',
             '   Built from the claims in the vocabulary over lists of IeeeUpwardVocabularyK.v (with',
             '   IeeeUpwardVocabulary2.v, IeeeUpwardVocabulary.v, IeeeIntervalVocabulary.v and',
             '   IeeeVocabulary.v): for all precisions from the kernel\'s minimum on and all emax with',
             '   prec < emax, for every choice of the NaN each operation returns and every min_nl, max_nl,',
             '   le0, lt0 and same with their properties (IeeeUpwardOperations.v); the sums and the products',
             '   are rounded toward +infinity, and emin = 3 - emax - prec. A state of four limbs is two lists,',
             '   [u0; u1; u2; u3] and [n0; n1; n2; n3]. A hand-written proof of statement S is a theorem whose',
             '   type is exactly S. The formats of the C++ types are instances: binary64 (`double`, prec = 53,',
             '   emax = 1024) and binary32 (`float`, prec = 24, emax = 128), each at or above every kernel\'s',
             '   minimum precision; Upward4Audit.v checks every proved theorem at both. *)',
             'From Stdlib Require Import Reals ZArith List.',
             'From Flocq Require Import Core Binary.',
             f'From {THEORIES_PATH} Require Import IeeeVocabulary IeeeIntervalVocabulary IeeeUpwardOperations '
             'IeeeUpwardVocabulary IeeeUpwardVocabulary2 IeeeUpwardVocabularyK.',
             f'From {GEN_PATH} Require Upward4Model.',
             'Import ListNotations.',
             'Open Scope R_scope.']
    for k in family.values():
        lines += [''] + kernel_statement(k, family)
    return '\n'.join(lines) + '\n'


# ---------------------------------------------------------------------------------------------
# Upward4Audit.v

def audit(kernels):
    """For every four-limb kernel whose ieee_status is proved, the check that its ieee_theorem has
    exactly the generated statement as its type, and its assumptions; then the theorem at each
    format of upward2.FORMATS (upward2.instances) and its assumptions."""
    family = _kernels(kernels)
    verified = [k for k in family.values() if k.ieee_theorem and k.ieee_status == 'proved']
    lines = [HEADER, '',
             '(* For every statement of the four-limb round-up interval whose theorem is named',
             '   (ieee_theorem): the theorem has exactly the generated statement as its type, and the axioms',
             '   it depends on are printed, for the audit script to compare with the allow-list. Then the',
             '   theorem at each format of the C++ types the library compiles the kernels for,',
             f'   {upward2.INSTANCES_TEXT}, and its axioms.',
             '   Nothing else is printed. *)',
             'From Stdlib Require Import ZArith.',
             f'From {GEN_PATH} Require Import Upward4Statements.',
             f'From {THEORIES_PATH} Require Ulet.']
    for m in sorted({rocq.theory_module(k.ieee_theorem[0]) for k in verified}):
        lines.append(f'From {THEORIES_PATH} Require Import {m}.')
    lines += ['',
              '(* The model (Upward4Model.v) writes each statement as Ulet.ulet E (fun x => ...): it is the',
              '   let x := E in ..., by reflexivity. *)',
              'Definition upward4_ulet_is_let :',
              '  forall (A B : Type) (a : A) (f : A -> B), Ulet.ulet a f = (let x := a in f x) :=',
              '  fun A B a f => eq_refl.']
    if not verified:
        lines += ['', '(* No statement of the four-limb round-up interval has a theorem yet. *)']
    for k in verified:
        lines += ['', f'Definition {k.name}_audit : {k.name}_spec := {k.ieee_theorem[1]}.',
                  f'Print Assumptions {k.ieee_theorem[1]}.']
        lines += upward2.instances(k, k.ieee_theorem[1], _binders(_variables(k, family), k.assumes))
    return '\n'.join(lines) + '\n'
