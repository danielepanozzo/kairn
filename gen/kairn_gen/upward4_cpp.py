"""The C++ printers of the round-up interval of four limbs: include/kairn/gen/upward4.hpp, the table of
its runner and the expectations of its object-code check (docs/developer/design/upward-k.md, "C++";
step G4 of its work breakdown).

Whether each kernel is proved is its description's IEEE-model status (gen/claims_upward4.json): the
header says so in its struct of namespace bounds, as the two-limb one does. Steps G5a and G5b of the
design page proved all 21 (stage 1: soundness; upward_mul_4 and upward_sqr_4 from precision 4).

The listings (ir.KernelSet.upward4, written by upward_k.py) are those of the two-limb family with four
limbs: a state is four pair inputs (u_i, n_i), lane 0 its upper bound and lane 1 its lower bound
negated, every operation one pair line. They are printed by the printers of two limbs
(upward2_cpp.py), whose forms, barriers and branches they keep, for each limb type of
upward2_cpp.TYPES, double and float (those of float after those of double in each form; the
statements are proved for every format from the kernel's minimum precision on, at most 4 bits, and
the audit checks them at binary64 and binary32):

- the one-register form, one register of two lanes per limb (x86-64 SSE2 with FMA, __m128d or
  __m128; arm64 NEON, float64x2_t or float32x2_t): four registers per state, the two bounds computed
  at once (the design page,
  "Forms and registers": no form puts the limbs of one bound across the lanes of a register);
- the two-number form (KAIRN_UPWARD_FORM_NUMBERS, any target);
- the array forms of the kernels the functions on arrays run (ARRAYS: the sum, the difference and,
  decision 17, the operator's product element by element): every value a register of W lanes (AVX2
  where the file has -mavx2, NEON on arm64) for the first W (n / W) elements, the rest by the
  one-register form; a loop of the one-register form elsewhere.

The barriers are rule U4' of the two-limb design page (decision 13) with _4 for _2: the pin on the
first pair input of a kernel that rounds, a barrier on every other input used and every output, on the
sign changes that reach an operation that rounds and on every product that feeds a sum (rule U8, the
products rules.contraction_products lists); none in a kernel that moves, compares and selects only;
none on the outputs of upward_make_4. Case splits and fix-ups as at two limbs, for the kernels of
BRANCHED.

One thing is new at four limbs, the guard (the design page, "The fallback", decision 16): from four
limbs a result's invariant is tested, and where the test fails in a lane the fallback renormalizes it
again (two passes, then the two-limb normalization). upward_k.guard writes it so that the fast path is
one select: a set of pair lines select(m, a_i, b_i), m one scalar mask, the and of the test of both
lanes, a_i the network's result and b_i the fallback's. Here (find_guards) such a set is a guard when
m is computed (not a test of the inputs, which a case split takes) and the values only the b_i need
(the fallback: its cold region) call no kernel. A guard is printed, in the one-register and the
two-number forms, as

    if (m) [[likely]] { the a_i } else { the cold function of the fallback, on what it reads }

the fallback a function of its own, never inlined and cold (KAIRN_DETAIL_COLD), as the design page
asks: its operations cost nothing where the test passes and are not inlined into every caller. Its
listing is the cold region's, printed straight in the same form as a kernel of its own (the pin on its
first register, barriers on its other inputs and its outputs); the fallbacks of every guard that are
the same listing up to the names of its values (the generic guard is one network) are one function,
named after the first (upward_fallback_4_cold). In the array forms a guard's mask is assumed true:
the fast path is computed with each guard's lines resolved to its first arms, and a pack of W elements
in which a lane of a guard's mask (or of a fix-up's) is false is taken again element by element by the
one-register form.

Linkage as at two limbs: the kernels that depend on the rounding mode, their cold functions, the
fallbacks and the array forms have internal linkage; the exact kernels are inline functions. The
header includes include/kairn/gen/upward2.hpp, whose helpers (detail::fma_up, any_lane, all_lanes) it
uses. Like the other C++ printers this one is trusted: it is tested bit for bit against the
interpreter in every form (gen/tests/test_upward4_cxx.py).

The self-check: the stored results of kairn::upward::self_test() for four limbs, as upward2_cpp.py
prints them for two (selftest_section): every kernel on fixed operands (canonical states of four
limbs of each kind, numbers, the narrower states of the conversions), its outputs computed by the
interpreter in both machine forms.
"""
import json
import math
from dataclasses import dataclass, field
from fractions import Fraction

from . import ir, upward, upward_cpp
from . import upward2_cpp as U2
from .upward2_cpp import Node, Options, PrintError, Resolution, Scope, Shape, _groups, _rounds

PATH = 'include/kairn/gen/upward4.hpp'
RUNNER_TABLE = 'gen/tests/upward4_kernels.inc'
OBJCODE = 'gen/objcode_upward4.json'
HEADER = ('// Generated by gen/kairn-gen from gen/kernels/upward_*_4.kernel. Do not edit: change the\n'
          '// descriptions (gen/kairn_gen/upward_k.py) or gen/kairn_gen/upward4_cpp.py, then run\n'
          '// python3 gen/kairn-gen build.')

# The kernels that the functions on arrays run (the design page, "The other kernels"; decision 17:
# the product element by element through the operator's listing).
ARRAYS = ('upward_add_4', 'upward_sub_4', 'upward_mul_4')
FORMS = U2.FORMS
OBJCODE_FORMS = U2.OBJCODE_FORMS
# The kernels printed with case splits and fix-ups: those of two limbs (upward2_cpp.BRANCHED, chosen
# there by the speed gate against the experimental two-limb header) with _4 for _2: the products and
# the square, which split the cases of the sign table and take the slow path behind a branch, and
# upward_add_num_4, upward_make_4 and upward_from_interval_4. (upward_to_interval_2 has no four-limb
# kernel; upward_mul_sel2_2 has none either, decision 17.) Every guard is printed as a branch whatever
# this set says.
BRANCHED = frozenset({'upward_mul_4', 'upward_mul_num_4', 'upward_sqr_4', 'upward_add_num_4', 'upward_make_4',
                      'upward_from_interval_4'})
FALLBACK = 'upward_fallback_4'


def _family(kernels):
    return getattr(kernels, 'upward4', kernels)


# ---------------------------------------------------------------------------------------------
# The guards.

@dataclass
class Guard:
    mask: str                  # the scalar mask m
    lines: list                # the pair nodes of its selects select(m, a_i, b_i), in listing order
    cold: list = field(default_factory=list)    # the nodes of the fallback (its cold region), in order
    free: list = field(default_factory=list)    # the values the fallback reads and does not compute
    selects: list = field(default_factory=list)  # the statements of its lines, (lane 0, lane 1) each
    fn: str = None             # the name of the fallback's function


def _select_lines(sh):
    """{scalar mask: [pair nodes]} of the pair lines select(m, a, b) | select(m, c, d) on one scalar
    mask m that is computed (not a test of the inputs) and is no output's."""
    out = {}
    for n in sh.nodes:
        if n.kind != 'pair':
            continue
        s0, s1 = n.stmts
        if s0.op != 'select' or s1.op != 'select':
            continue
        m0, m1 = s0.args[0], s1.args[0]
        if m0.const or m1.const or m0.name != m1.name:
            continue
        m = m0.name
        if m in sh.lane or sh.kind.get(m) != ir.MASK or m in sh.input_only:
            continue
        if any(d in sh.k.output_limbs for d in n.dsts):
            continue
        out.setdefault(m, []).append(n.index)
    return out


def _reach(sh, start, cut):
    """The nodes that compute the values `start`, through the operands of every statement but the
    second arms of the select lines in `cut` (a set of node indices)."""
    seen, stack = set(), [a for a in start if not a.const]
    while stack:
        a = stack.pop()
        i = sh.def_node.get(a.name)
        if i is None or i in seen:
            continue
        seen.add(i)
        n = sh.nodes[i]
        for st in n.stmts:
            args = st.args[:2] if i in cut else st.args
            stack += [x for x in args if not x.const]
    return seen


def find_guards(sh):
    """The guards of a listing (the module's docstring): each select set on a computed scalar mask
    whose cold region (the nodes that only its second arms need) is not empty and calls no kernel."""
    cands = _select_lines(sh)
    targets = [ir.Operand(v) for v in sh.k.output_limbs]
    while True:
        cut = {i for lines in cands.values() for i in lines}
        hot = _reach(sh, targets, cut)
        guards, bad = [], set()
        for m, lines in cands.items():
            seconds = [st.args[2] for i in lines for st in sh.nodes[i].stmts]
            cold = sorted(_reach(sh, seconds, cut) - hot)
            if not cold or any(sh.nodes[i].kind == 'call' or i in cut for i in cold):
                bad.add(m)
                continue
            guards.append(Guard(m, list(lines), cold))
        if not bad:
            break
        for m in bad:
            del cands[m]
    for g in guards:
        inside = {v for i in g.cold for v in sh.nodes[i].dsts}
        free = []
        for i in g.cold:
            for st in sh.nodes[i].stmts:
                for a in st.args:
                    if not a.const and a.name not in inside and a.name not in free:
                        free.append(a.name)
        for v in free:
            if v in sh.absorbed:
                raise PrintError(f'kernel {sh.k.name}: the fallback of the guard {g.mask} reads {v}, which the '
                                 'printer folds into another statement')
        g.free = free
        g.selects = [sh.nodes[i].stmts for i in g.lines]
        for i in g.lines:
            for st in sh.nodes[i].stmts:
                b = st.args[2]
                if b.const or b.name not in inside:
                    raise PrintError(f'kernel {sh.k.name}: the guard {g.mask}: a second arm {b} that its '
                                     'fallback does not compute')
    return sorted(guards, key=lambda g: g.lines[0])


def _registers(sh, values):
    """The values grouped into what a register form passes: ('reg', key) for a register of the
    listing (both lanes, in the order of the first lane seen), ('scalar', name) for a number or a
    mask that is no lane."""
    out = []
    for v in values:
        item = ('reg', sh.lane[v][0]) if v in sh.lane else ('scalar', v)
        if item not in out:
            out.append(item)
    # the registers of values first, then those of masks, then the scalars: the pin on a value
    rank = {('reg', False): 0, ('reg', True): 1, ('scalar', False): 2, ('scalar', True): 2}

    def kind(item):
        v = sh.pairs[item[1]][0] if item[0] == 'reg' else item[1]
        return rank[(item[0], sh.kind.get(v) == ir.MASK)]
    return sorted(out, key=kind)


def fallback_params(sh, g, numbers):
    """The parameters of the fallback of guard g: ('reg', key) for a register of the listing passed
    whole (a register form: every register it reads; the two-number form: those of values, as
    numbers<double>), ('scalar', name) for one value (a number, a mask, a lane of a register of masks
    in the two-number form)."""
    out = []
    for item in _registers(sh, g.free):
        if numbers and item[0] == 'reg' and sh.kind[sh.pairs[item[1]][0]] == ir.MASK:
            out += [('scalar', v) for v in sh.pairs[item[1]] if v in g.free]
        else:
            out.append(item)
    return out


def fallback_kernel(sh, g, numbers):
    """The fallback of guard g as a kernel of its own (ir.Kernel), to be printed straight: its inputs
    its parameters (fallback_params), its outputs the second arms of the guard's lines (a register
    form: one pair per line, named z0, z1, ...; the two-number form: each value), its body the cold
    region's statements."""
    body = [st for i in g.cold for st in sh.nodes[i].stmts]
    inputs, pair_inputs = [], {}
    for item in fallback_params(sh, g, numbers):
        if item[0] == 'reg':
            l0, l1 = sh.pairs[item[1]]
            inputs += [ir.Group(l0, (l0,), sh.kind[l0]), ir.Group(l1, (l1,), sh.kind[l1])]
            pair_inputs[sh.reg[item[1]]] = (l0, l1)
        else:
            inputs.append(ir.Group(item[1], (item[1],), sh.kind[item[1]]))
    outputs, pair_outputs = [], {}
    for j, stmts in enumerate(g.selects):
        b0, b1 = (st.args[2].name for st in stmts)
        outputs += [ir.Group(b0, (b0,)), ir.Group(b1, (b1,))]
        if not numbers:
            pair_outputs[f'z{j}'] = (b0, b1)
    return ir.Kernel(name=g.fn, path='', inputs=inputs, outputs=outputs, body=body, rounding=sh.k.rounding,
                     pair_inputs=pair_inputs, pair_outputs=pair_outputs,
                     source=f'the fallback of {sh.k.name} (the guard on {g.mask})')


def canonical(sh, g):
    """The fallback's listing with its values renamed by position: two guards whose fallbacks have
    the same text here are one function."""
    gk = fallback_kernel(sh, g, numbers=False)
    names, lines = {}, {}

    def name(v):
        if v not in names:
            names[v] = f'v{len(names)}'
        return names[v]
    for grp in gk.inputs:
        name(grp.name)
    text = [tuple((grp.kind, name(grp.name)) for grp in gk.inputs)]
    for st in gk.body:
        line = lines.setdefault(st.line, len(lines))
        args = tuple(('const', a.name) if a.const else name(a.name) for a in st.args)
        text.append((st.op, args, tuple(name(d) for d in st.dsts), st.lane, line))
    text.append(tuple(name(v) for v in gk.output_limbs))
    return repr(text)


_FALLBACKS = {}


def fallbacks(family):
    """{canonical text: function name} of every fallback of the family, in the order of the
    kernels: the first upward_fallback_4_cold, the others numbered."""
    memo = tuple(map(id, family.values()))
    got = _FALLBACKS.get(memo)
    if got is not None and all(a is b for a, b in zip(got[0], family.values())):
        return got[1]
    out = {}
    for k in family.values():
        sh = Shape(k, family)
        for g in find_guards(sh):
            key = canonical(sh, g)
            if key not in out:
                out[key] = f'{FALLBACK}_cold' if not out else f'{FALLBACK}_{len(out) + 1}_cold'
    _FALLBACKS[memo] = (list(family.values()), out)      # the kernels kept, so that no id is reused
    return out


class Shape4(Shape):
    """The shape of a four-limb listing (upward2_cpp.Shape) with its guards: the select lines of each
    guard one node of kind 'guard' (at the last line, the others left as 'guarded' nodes that nothing
    reads), which reads the mask, the first arms and what its fallback reads."""

    def __init__(self, k, family, names=None):
        super().__init__(k, family)
        names = fallbacks(family) if names is None else names
        self.guards = find_guards(self)
        for g in self.guards:
            g.fn = names[canonical(self, g)]
            first, last = g.lines[0], g.lines[-1]
            dsts = tuple(v for i in g.lines for v in self.nodes[i].dsts)
            for n in self.nodes[first:last]:
                if n.index not in g.lines and any(not a.const and a.name in dsts for st in n.stmts for a in st.args):
                    raise PrintError(f'kernel {k.name}: a statement between the select lines of the guard {g.mask} '
                                     'reads one of them')
            deps = [ir.Operand(g.mask)]
            for i in g.lines:
                deps += [st.args[1] for st in self.nodes[i].stmts]
            deps += [ir.Operand(v) for v in g.free]
            stmts = tuple(st for i in g.lines for st in self.nodes[i].stmts)
            for i in g.lines[:-1]:
                self.nodes[i] = Node(i, 'guarded', self.nodes[i].stmts, ())
            node = Node(last, 'guard', stmts, dsts, deps=tuple(deps))
            node.guard = g
            self.nodes[last] = node
            for v in dsts:
                self.def_node[v] = last
        self.after_call = set()
        for n in self.nodes:
            reads = n.deps if n.kind == 'guard' else [a for st in n.stmts for a in st.args]
            if n.kind == 'call' or any(not a.const and self.def_node.get(a.name) in self.after_call for a in reads):
                self.after_call.add(n.index)


def _guard_lines(sh, n):
    """[(register key, (lane-0 first arm, lane-1 first arm))] of the lines of a guard node."""
    out = []
    stmts = n.stmts
    for j in range(0, len(stmts), 2):
        s0, s1 = sorted(stmts[j:j + 2], key=lambda s: s.lane)
        out.append((sh.lane[s0.dsts[0]][0], (s0.args[1], s1.args[1])))
    return out


class RegPrinter4(U2.RegPrinter):
    """The one-register form, with the guards."""

    def node(self, n, res, scope, pad, cold):
        if n.kind == 'guard':
            return self.guard(n, res, scope, pad)
        return super().node(n, res, scope, pad, cold)

    def guard(self, n, res, scope, pad):
        R, sh, g = self.R, self.sh, n.guard
        lines = []
        pre, cond = self.cond(g.mask, res, scope, pad)
        lines += pre
        regs = _guard_lines(sh, n)
        for key, _ in regs:
            lines.append(f'{pad}{R.vec} {scope.name(sh.reg[key])}{{}};')
        lines.append(f'{pad}if ({cond}) [[likely]] {{')
        inner = scope.child()
        for key, (a0, a1) in regs:
            form = sh.operand(res.follow(a0), res.follow(a1))
            expr = self.materialize(form, False, inner, lines, pad + '    ')
            lines.append(f'{pad}    {sh.reg[key]} = {expr};')
        lines.append(f'{pad}}} else {{')
        inner = scope.child()
        args = []
        for item in fallback_params(sh, g, numbers=False):
            if item[0] == 'reg':
                l0, l1 = sh.pairs[item[1]]
                form = sh.operand(res.follow(ir.Operand(l0)), res.follow(ir.Operand(l1)))
                args.append(self.materialize(form, sh.kind[l0] == ir.MASK, inner, lines, pad + '    '))
            else:
                args.append(self.scalar(res.follow(ir.Operand(item[1])), inner, lines, pad + '    '))
        args += [sh.reg[key] for key, _ in regs]
        self.count('call:' + g.fn)
        lines.append(f'{pad}    {g.fn}({", ".join(args)});')
        lines.append(f'{pad}}}')
        return lines


class NumPrinter4(U2.NumPrinter):
    """The two-number form, with the guards."""

    def node(self, n, res, scope, pad, cold):
        if n.kind == 'guard':
            return self.guard(n, res, scope, pad)
        return super().node(n, res, scope, pad, cold)

    def guard(self, n, res, scope, pad):
        sh, g = self.sh, n.guard
        lines = []
        pre, cond = self.cond(g.mask, res, scope, pad)
        lines += pre
        regs = _guard_lines(sh, n)
        outs = []
        for key, _ in regs:
            for v in sh.pairs[key]:
                lines.append(f'{pad}{self.ctype} {scope.name(v)}{{}};')
                scope.extracted.add(v)
                outs.append(v)
        lines.append(f'{pad}if ({cond}) [[likely]] {{')
        inner = scope.child()
        for key, arms in regs:
            for v, a in zip(sh.pairs[key], arms):
                lines.append(f'{pad}    {v} = {self.scalar(res.follow(a), inner, lines, pad + "    ")};')
        lines.append(f'{pad}}} else {{')
        inner = scope.child()
        args = []
        for item in fallback_params(sh, g, numbers=True):
            if item[0] == 'reg':
                a, b = (self.scalar(res.follow(ir.Operand(v)), inner, lines, pad + '    ') for v in sh.pairs[item[1]])
                args.append(f'numbers<{self.ctype}>{{{a}, {b}}}')
            else:
                args.append(self.scalar(res.follow(ir.Operand(item[1])), inner, lines, pad + '    '))
        self.count('call:' + g.fn)
        lines.append(f'{pad}    {g.fn}({", ".join(args + outs)});')
        lines.append(f'{pad}}}')
        return lines


class FallbackRegPrinter(U2.RegPrinter):
    """A fallback's function in a register form: a register of masks passed as a register of masks."""

    def signature(self, inline):
        R, k = self.R, self.k
        ins, outs = [], []
        for g in _groups(k, 'input'):
            if g.name in k.pair_inputs:
                kind = self.sh.kind[k.pair_inputs[g.name][0]]
                ins.append(f'{R.mask if kind == ir.MASK else R.vec} {g.name}')
            else:
                ins.append(f'{self.vtype(g.kind)} {g.limbs[0]}')
        for g in _groups(k, 'output'):
            outs.append(f'{R.vec}& {g.name}_out')
        return f'{inline} void {k.name}({", ".join(ins + outs)}) noexcept {{'


def fallback_functions(sh, g, form, ctype='double'):
    """The fallback of guard g in one form and limb type: the lines of its function."""
    inline = 'inline KAIRN_DETAIL_COLD'
    if form == 'NUMBERS':
        gk = fallback_kernel(sh, g, numbers=True)
        P = U2.NumPrinter(Shape(gk, sh.family), ctype=ctype)
    else:
        gk = fallback_kernel(sh, g, numbers=False)
        P = FallbackRegPrinter(Shape(gk, sh.family), form, ctype)
    return U2.function(gk, sh.family, P, inline, Options())


def options_of(k):
    on = k.name in BRANCHED
    return Options(split=on, fixups=on)


_PRINTED = {}


def _printed(key, k, family, make):
    """The (lines, counts) of a function printed once per kernel, family and form: the header and the
    expectations of the object-code check print the same functions (copies returned, the kernels and
    the family kept with the result so that no id is reused)."""
    memo = (key, id(k), tuple(map(id, family.values())))
    got = _PRINTED.get(memo)
    if got is None or got[0] is not k or not all(a is b for a, b in zip(got[1], family.values())):
        got = (k, list(family.values()), make())
        _PRINTED[memo] = got
    lines, counts = got[2]
    return type(lines)(lines), type(counts)(counts)


def register_function(k, family, backend, inline='KAIRN_GEN_FORCEINLINE', opts=None, names=None, ctype='double'):
    def make():
        P = RegPrinter4(Shape4(k, family, names), backend, ctype)
        return U2.function(k, family, P, inline, opts or options_of(k)), P.counts
    if opts is not None or names is not None:
        return make()
    return _printed(('register', backend, inline, ctype), k, family, make)


def numbers_function(k, family, inline='KAIRN_GEN_FORCEINLINE', opts=None, names=None, ctype='double'):
    def make():
        P = NumPrinter4(Shape4(k, family, names), ctype=ctype)
        return U2.function(k, family, P, inline, opts or options_of(k)), P.counts
    if opts is not None or names is not None:
        return make()
    return _printed(('numbers', inline, ctype), k, family, make)


# ---------------------------------------------------------------------------------------------
# The array forms: every statement a register of W lanes, the pairing ignored; the guards' masks
# assumed true, a pack in which one is not taken again element by element.

MASK_CONSTANTS = {
    ('AVX2', 'double'): ('_mm256_castsi256_pd(_mm256_set1_epi64x(-1))', '_mm256_setzero_pd()'),
    ('NEON', 'double'): ('vdupq_n_u64(~std::uint64_t{0})', 'vdupq_n_u64(std::uint64_t{0})'),
    ('AVX2', 'float'): ('_mm256_castsi256_ps(_mm256_set1_epi32(-1))', '_mm256_setzero_ps()'),
    ('NEON', 'float'): ('vdupq_n_u32(~std::uint32_t{0})', 'vdupq_n_u32(std::uint32_t{0})'),
}


class PackedPrinter4(U2.PackedPrinter):
    """The packed statements of a listing under a resolution (known masks): a statement resolved away
    is not printed, and every operand is read through the resolution."""

    def __init__(self, shape, backend, ctype='double'):
        super().__init__(shape, backend, ctype)
        self.backend = backend

    def operand(self, a, scope, lines, pad):
        if a.const and a.name in ('#true', '#false'):
            key = ('const', a.name)
            got = scope.get_derived(key)
            if got is not None:
                return got
            name = scope.name(f'k_{a.name[1:]}')
            lines.append(f'{pad}const {self.P.mask} {name} = '
                         f'{MASK_CONSTANTS[self.backend, self.ctype][a.name != "#true"]};')
            scope.derived[key] = name
            return name
        return super().operand(a, scope, lines, pad)

    def resolved(self, st, res, scope, pad):
        sh, P, lines = self.sh, self.P, []
        d = st.dsts[0]
        f = res.follow(ir.Operand(d))
        if f.const or f.name != d:
            return lines            # resolved away: its readers read what it resolves to
        op = lambda a: self.operand(res.follow(a), scope, lines, pad)
        if d in sh.fused:
            x, c, negated = sh.fused[d]
            text = P.magnitude_test(op(x), c, negated)
        elif d in sh.flip:
            m, a, where, _ = sh.flip[d]
            text = P.flip_where(op(m), op(a), where)
        elif d in sh.zclear:
            x, negated, _, _ = sh.zclear[d]
            text = P.zero_clear(op(x), negated)
        else:
            args = [res.follow(a) for a in st.args]
            consts = [a.name if a.const else None for a in args]
            bits = not P.avx and st.op == 'eq' and consts[1] == 'inf'      # a test of bits: no register of inf
            names = [op(a) if not (bits and i == 1) else None for i, a in enumerate(args)]
            text = P.op(st.op, names, consts)
            self.counts[st.op] = self.counts.get(st.op, 0) + 1
        vtype = P.mask if sh.kind[d] == ir.MASK else P.vec
        if d in sh.signed or d in sh.u8:
            lines += [f'{pad}{vtype} {scope.name(d)} = {text};', f'{pad}KAIRN_DETAIL_UPWARD_BARRIER({d});']
        else:
            lines.append(f'{pad}const {vtype} {scope.name(d)} = {text};')
        return lines


def array_function(k, family, backend, ctype='double'):
    """The array form of k for a limb type: with backend AVX2 or NEON, the first W (n / W) elements in
    registers of W lanes, the guards' masks assumed true (and a fix-up's: its fast arm), a pack in
    which a lane of one of them is false taken again by the one-register form, and the rest by the
    one-register form; with backend None, every element by it."""
    lines = [f'inline void {k.name}_arrays({", ".join(U2._array_parameters(k, ctype))}) noexcept {{',
             '    std::size_t i_ = 0;']
    counts = {}
    if backend is not None:
        sh = Shape(k, family)
        pp = PackedPrinter4(sh, backend, ctype)
        P = pp.P
        scope = Scope()
        pad = '        '
        body = []
        for g in _groups(k, 'input'):
            if g.name in k.pair_inputs:
                pin = sh.rounds and g.name == sh.first
                for v in g.limbs:
                    if v in sh.used_inputs:
                        body += [f'{pad}{P.vec} {scope.name(v)} = {P.load(f"{v}_in + i_")};',
                                 f'{pad}KAIRN_DETAIL_UPWARD_{"PIN" if pin else "BARRIER"}({v});']
        targets = [ir.Operand(v) for v in k.output_limbs]
        res0 = Resolution(sh, {})
        fix = U2.fixup(sh, res0, targets, family)
        fast = targets
        tests = []
        if fix is not None:
            m, fast, second = fix
            if not any(sh.nodes[i].kind == 'call' for i in U2.needed(sh, res0, second, set(), True)):
                raise PrintError(f'kernel {k.name}: a fix-up of the array form whose other arm calls no kernel')
            tests.append(m)
        reached = set(U2.needed(sh, res0, fast, set(), True))
        tests += [g.mask for g in find_guards(sh) if set(g.lines) & reached]
        res1 = Resolution(sh, {m: True for m in tests})

        def compute(res, ts):
            out = []
            for i in U2.needed(sh, res, ts, scope.all_done(), True):
                n = sh.nodes[i]
                if n.kind == 'call':
                    raise PrintError(f'kernel {k.name}: the array form calls {n.stmts[0].op} on its fast path')
                for st in n.stmts:
                    if st.dsts[0] in sh.absorbed:
                        continue
                    out += pp.resolved(st, res, scope, pad)
                scope.done.add(i)
            return out

        def store(ts, p):
            out = []
            for v, t in zip(k.output_limbs, ts):
                name = f'{v}_o'
                out += [f'{p}{P.vec} {scope.name(name)} = {pp.operand(res1.follow(t), scope, out, p)};',
                        f'{p}KAIRN_DETAIL_UPWARD_BARRIER({name});', f'{p}{P.store(f"{v}_out + i_", name)};']
            return out

        if tests:
            body += compute(res0, [ir.Operand(m) for m in tests])
            body += compute(res1, fast)
            cond = ' && '.join(P.all(m) for m in tests)
            body.append(f'{pad}if ({cond}) [[likely]] {{')
            body += store(fast, pad + '    ')
            body.append(f'{pad}}} else {{')
            body += U2._element_loop(k, 'i_', f'i_ + {P.w}', pad + '    ', ctype)
            body.append(f'{pad}}}')
        else:
            body += compute(res0, targets)
            body += store(targets, pad)
        lines += [f'    for (; i_ + {P.w} <= n; i_ += {P.w}) {{'] + body + ['    }']
        counts = pp.counts
    lines += U2._element_loop(k, 'i_', 'n', '    ', ctype)
    return lines + ['}'], counts


# ---------------------------------------------------------------------------------------------
# The header.

def _description(k, family):
    def group(g):
        if g.name in k.pair_inputs or g.name in k.pair_outputs:
            return f'pair {g.name} = ({", ".join(g.limbs)})'
        return f'mask {g.name}' if g.kind == ir.MASK else g.name
    sig = f"{k.name}({', '.join(map(group, _groups(k, 'input')))}) -> {', '.join(map(group, _groups(k, 'output')))}"
    what = 'exact' if not _rounds(k) else 'rounds upward'
    how = 'branches (case splits, fix-ups)' if k.name in BRANCHED else 'straight'
    if find_guards(Shape(k, family)):
        how += ', its guard a branch to the fallback'
    return [f'// {sig}: {what}; printed {how}.',
            f'// {k.source or "no source given"}. Status: {k.ieee_status} (IEEE model only).']


def cold_callees(family):
    """The kernels that some kernel calls in a fix-up's path that calls: their cold functions."""
    out = []
    for k in family.values():
        if k.name not in BRANCHED:
            continue
        for st in k.body:
            if st.is_call and st.op not in out:
                out.append(st.op)
    return out


def fallback_section(family):
    """The fallbacks' functions in every form: one per listing (fallbacks), printed from its first
    guard."""
    names = fallbacks(family)
    first = {}
    for k in family.values():
        sh = Shape(k, family)
        for g in find_guards(sh):
            g.fn = names[canonical(sh, g)]
            first.setdefault(g.fn, (sh, g))
    lines = []
    for fn, (sh, g) in first.items():
        lines += ['', f'// {fn}: the fallback of the guard (decision 16), printed from that of {sh.k.name} on',
                  f'// {g.mask}: two renormalizations, each tested, then the two-limb normalization, lane by lane',
                  "// where the test of the network's result failed. Never inlined, cold: called where the test",
                  '// fails in a lane.']
        for form in FORMS:
            lines.append(f'#{"if" if form == "SSE2" else "elif"} {U2._form_cond(form)}')
            for ctype in U2.TYPES:
                lines += fallback_functions(sh, g, form, ctype)
        lines.append('#endif')
    return lines


def kernel_forms(k, family):
    """The three forms of one kernel's function, between #if lines, each for double then for float,
    and the counts of each form (of double: the same for float)."""
    out, counts = [], {}
    for form in FORMS:
        out.append(f'#{"if" if form == "SSE2" else "elif"} {U2._form_cond(form)}')
        for ctype in U2.TYPES:
            if form == 'NUMBERS':
                text, c = numbers_function(k, family, ctype=ctype)
            else:
                text, c = register_function(k, family, form, ctype=ctype)
            out += text
            counts.setdefault(form, c)
    out.append('#endif')
    return out, counts


# ---------------------------------------------------------------------------------------------
# The stored results of the self-check of four limbs (the two-limb one's, upward2_cpp.selftest_section).

_INF = float('inf')
_MAX, _ETA = U2._MAX, U2._ETA


def _expansion(v, ctype='double'):
    """The upper expansion of four limbs of the rational v in the format of ctype: each limb the
    rounding up of the rest (each at most zero after the head, and above the gap below the limb
    before); None when a limb is not finite, or the head is +-Omega with a rest."""
    F = U2._FMT[ctype]
    out, r = [], Fraction(v)
    for _ in range(4):
        h = F.up(r)
        if math.isinf(h):
            return None
        out.append(h)
        r -= Fraction(h)
    if abs(out[0]) == F.max and any(x != 0 for x in out[1:]):
        return None
    return out


def _bound(v, ctype='double'):
    return [_INF, 0.0, 0.0, 0.0] if v == _INF else _expansion(v, ctype)


def _four_limb(rng, neg, lo_e, hi_e, ctype='double'):
    """A rational of four limbs of full significands, each below the last bit of the one before by a
    few positions, so that its upper expansion has later limbs of any kind."""
    p = U2._FMT[ctype].p
    e = rng.pick(lo_e, hi_e) - (p - 1)
    v = Fraction(rng.bits(p - 1) | (1 << (p - 1))) * Fraction(2) ** e
    for _ in range(3):
        e -= p + rng.pick(1, 12)
        v += Fraction(rng.bits(p - 1) | (1 << (p - 1))) * Fraction(2) ** e
    return -v if neg else v


def _deep_pair(p=53):
    """The deep cancellation of the sum at precision p (gen/tests/test_upward4.py, deep_pair): the
    upper bounds x and y whose sum's network fails the test of the invariant, so that the fallback runs."""
    t = Fraction(2)
    P, a = t ** p, 2 ** (p - 1) + 47
    x = [-a * t ** -p, -(2 + Fraction(51, 64)) * t ** (-2 * p), -(P + 4) * t ** (-4 * p - 3), -(P - 17) * t ** (-5 * p - 3)]
    y = [(a + 1) * t ** -p, -(P - 3) * t ** (-2 * p), -(13 * P / 64 - Fraction(1, 4)) * t ** (-3 * p),
         -(P - 5) * t ** (-4 * p - 3)]
    return [float(c) for c in x], [float(c) for c in y]


def _selftest_operands(k, ctype='double'):
    """The operands of the self-check's cases of the four-limb kernel k for a limb type, Python floats
    (numbers of its format) in the kernel's input order: states of every kind (bounded with later limbs
    of any kind, of either sign and across zero; a half-line; [0, 0]; [-MAX, MAX]; the empty set; the
    whole line; the point 1 + 2u and its negation; a bound next to the gap below the head; subnormal
    bounds; for the sum and the difference the deep cancellation that takes the fallback), numbers of
    every kind, and the narrower states and default intervals of the conversions."""
    F = U2._FMT[ctype]
    P, MAX, ETA = F.p, F.max, F.eta
    rng = upward_cpp._Stream(f'{k.name}:{F.name}:four limbs')
    nan = float('nan')

    def four(neg, lo_e, hi_e):
        return _four_limb(rng, neg, lo_e, hi_e, ctype)

    def bounded(sign):
        while True:
            a = four(sign in ('-', '0') or (sign == '' and rng.bits(1) == 1), -3, 4)
            b = four(sign == '-' or (sign == '' and rng.bits(1) == 1), -3, 4)
            if a > b:
                a, b = b, a
            U, N = _bound(b, ctype), _bound(-a, ctype)
            if a < b and U is not None and N is not None:
                return U, N
    p = 1 + 2.0 ** (1 - P)
    zero, far = [0.0] * 4, [4.0, 0.0, 0.0, 0.0]          # far: the bound 4 (the lower bound -4 as N)
    dx, dy = _deep_pair(P)
    states = {
        'mixed': bounded('0'), 'mixed2': bounded(''), 'positive': bounded('+'), 'negative': bounded('-'),
        'half': ([_INF, 0.0, 0.0, 0.0], _bound(-(Fraction(1) + Fraction(2) ** -(P + 6) * 3), ctype)),
        'zero': (zero, zero),
        'big': ([MAX, 0.0, 0.0, 0.0], [MAX, 0.0, 0.0, 0.0]), 'empty': ([nan] * 4, [nan] * 4),
        'whole': ([_INF, 0.0, 0.0, 0.0], [_INF, 0.0, 0.0, 0.0]), 'p': ([p, 0.0, 0.0, 0.0], [-p, 0.0, 0.0, 0.0]),
        '-p': ([-p, 0.0, 0.0, 0.0], [p, 0.0, 0.0, 0.0]),
        'gap': (_bound(Fraction(2) - Fraction(2) ** -P - Fraction(3, 2 ** (P + 87)), ctype),
                _bound(Fraction(-1, 2), ctype)),
        'subnormal': ([7 * ETA, 0.0, 0.0, 0.0], [-3 * ETA, 0.0, 0.0, 0.0]),
        'deepx': (dx, far), 'deepy': (dy, far), 'deepy-': (far, dy),
    }
    t1 = F.near(four(rng.bits(1) == 1, -3, 3))
    unary = ['mixed', 'positive', 'negative', 'half', 'zero', 'big', 'empty', 'whole', 'p', 'gap', 'subnormal']
    binary = [('mixed', 'mixed2'), ('mixed2', 'positive'), ('positive', 'negative'), ('empty', 'mixed'),
              ('whole', 'positive'), ('half', 'negative'), ('zero', 'whole'), ('big', 'big'), ('mixed', 'mixed'),
              ('p', 'p'), ('-p', 'p'), ('gap', 'mixed'), ('subnormal', 'positive'), ('negative', 'mixed2')]
    if k.name == 'upward_add_4':
        binary.append(('deepx', 'deepy'))
    elif k.name == 'upward_sub_4':
        binary.append(('deepx', 'deepy-'))      # x - y: y's negated lower bound is the second upper bound
    numbers = [('mixed', t1), ('positive', _INF), ('negative', nan), ('zero', -_INF), ('empty', t1),
               ('whole', 0.0), ('big', MAX), ('mixed', -states['mixed'][1][0]), ('p', p), ('gap', 2.0 ** -70)]

    def with_states(names, rest=None):
        given = {}
        reqs = [r for r in k.requires if r[0] == ir.UPWARD]
        if len(reqs) != len(names):
            raise PrintError(f'{k.name}: {len(reqs)} states, not {len(names)}')
        for r, name in zip(reqs, names):
            U, N = states[name]
            given.update(zip(r[1:], U + N))
        for v in k.input_limbs:
            if v not in given:
                given[v] = rest
        return [given[v] for v in k.input_limbs]

    if k.name == 'upward_make_4':
        a, b = sorted(F.near(four(rng.bits(1) == 1, -3, 3)) for _ in range(2))
        return [[a, b], [b, a], [nan, b], [_INF, _INF], [-_INF, b], [a, a], [-_INF, _INF]]
    if k.name == 'upward_from_interval_4':
        def default_pair(neg):
            a = F.near(four(neg, -3, 4))
            small = F.ulp(a) * (rng.bits(20) / 2 ** 22)        # below a quarter of an ulp of a
            return (a, -small if rng.bits(1) else small)
        lo, hi = sorted((default_pair(rng.bits(1) == 1), default_pair(rng.bits(1) == 1)),
                        key=lambda q: Fraction(q[0]) + Fraction(q[1]))
        quarter = 2.0 ** (F.emax - P - 2)           # a quarter of an ulp of MAX
        return [[lo[0], lo[1], hi[0], hi[1]], [_INF, 0.0, -_INF, 0.0], [-_INF, 0.0, _INF, 0.0],
                [lo[0], lo[1], _INF, 0.0], [-_INF, 0.0, hi[0], hi[1]], [1.0, 0.0, MAX, quarter],
                [-MAX, -quarter, -1.0, 0.0], [0.0, 0.0, 0.0, 0.0], [hi[0], hi[1], hi[0], hi[1]]]
    if k.name == 'upward_from_upward1_4':
        a, b = sorted(F.near(four(rng.bits(1) == 1, -3, 3)) for _ in range(2))
        return [[b, -a], [nan, nan], [_INF, _INF], [_INF, -a], [b, _INF], [0.0, 0.0], [MAX, MAX], [p, -p]]
    if k.name == 'upward_from_upward2_4':
        while True:
            first = U2._state(U2._two_limb(rng, True, -3, 3, ctype), U2._two_limb(rng, False, -3, 3, ctype), ctype)
            if first is not None:
                break
        out = [list(first)]
        # (the second limb of -5 - 2^-(2p - 26) is a number: binary64 2^-80, binary32 2^-22)
        for lo, hi in ((-_INF, Fraction(3) - Fraction(2) ** -(P + 17)), (Fraction(-5) - Fraction(2) ** -(2 * P - 26), _INF),
                       (-_INF, _INF), (0, 0), (-MAX, MAX), (p, p)):
            st = U2._state(lo, hi, ctype)
            if st is None:
                raise PrintError(f'{k.name}: a two-limb operand of the self-check has no state')
            out.append(list(st))
        return out + [[nan] * 4]
    pairs = len(k.pair_inputs)
    if pairs == 8:
        return [with_states((x, y)) for x, y in binary]
    if pairs == 4 and len(k.input_limbs) == 9:
        return [with_states((x,), t) for x, t in numbers]
    if pairs == 4 and len(k.input_limbs) == 8:
        return [with_states((x,)) for x in unary]
    raise PrintError(f'{k.name}: no operands for the self-check of its inputs {k.input_limbs}')


def selftest_section(kernels):
    """The self-check's functions of the header: K_double and K_double_literal per kernel (every
    four-limb kernel rounds upward or is exact), then K_float and K_float_literal, and run_volatile_4()
    and run_literal_4(), which run them all inside an upward scope."""
    family = _family(kernels)
    lines = ['', "// --- The stored results of the self-check of four limbs (the two-limb one's of",
             '// include/kairn/gen/upward2.hpp, for four limbs): every kernel, for double, on fixed operands that',
             "// satisfy its requirements, against the outputs the generator's exact interpreter computes for",
             '// them (the same in every machine form but the sign of a zero and the bits of a NaN); the operands',
             '// read through volatile objects (K_double), and written as literals (K_double_literal), so that a',
             '// build that computes them while it compiles shows; then the same for float (K_float,',
             '// K_float_literal), on operands of its format. A zero of either sign is a zero and a NaN a',
             '// NaN. Each function returns the label of its first case that differs, or nullptr;',
             '// run_volatile_4() and run_literal_4() run them all, inside an upward scope.',
             'namespace selftest {',
             'namespace {']
    names = {}
    for ctype in U2.TYPES:
        for k in family.values():
            if k.rounding != ir.UPWARD:
                raise PrintError(f'{k.name}: a four-limb kernel that does not round upward')
            for literal in (False, True):
                lines += [''] + U2.selftest_function(k, kernels, literal, _selftest_operands, ctype)
                names.setdefault(literal, []).append(f'{k.name}_{ctype}{"_literal" if literal else ""}')
    for literal in (False, True):
        lines += ['', f'inline const char* run_{"literal" if literal else "volatile"}_4() noexcept {{',
                  '    using check = const char* (*)() noexcept;',
                  '    static constexpr check checks[] = {']
        lines += [f'        {n},' for n in names.get(literal, [])]
        lines += ['    };', '    for (check c : checks)', '        if (const char* failed = c()) return failed;',
                  '    return nullptr;', '}']
    lines += ['', '}  // namespace', '}  // namespace selftest']
    return lines


def header(kernels):
    family = _family(kernels)
    exact = [k for k in family.values() if not _rounds(k)]
    rounding = [k for k in family.values() if _rounds(k)]
    colds = cold_callees(family)
    lines = [HEADER,
             f'// {upward.MARK}',
             '//',
             '// The kernels of the round-up interval of four limbs (docs/developer/design/upward-k.md), the',
             '// operations of kairn::upward::Interval<double, 4> (include/kairn/upward4.hpp), each proved or',
             '// not as its struct of namespace bounds below says (gen/claims_upward4.json; the proofs page,',
             '// docs/proofs/index.md), for double and for float (the same listings, and statements proved for',
             '// every format from the kernel\'s minimum precision on: binary64 and binary32 among them, each',
             '// checked by the audit), each kernel a function of each limb type T. A state is four pairs of the',
             '// one-limb form, R_i = (u_i, n_i) for i = 0 to 3: the limbs of the upper bound',
             '// U = u_0 + u_1 + u_2 + u_3 in',
             '// lane 0, those of the negated lower bound N in lane 1, each pair a kairn::gen::upward::pair<T>',
             '// of include/kairn/gen/upward.hpp in the form KAIRN_UPWARD_FORM chooses there (one register of two',
             '// lanes, x86-64 SSE2 with FMA or arm64 NEON, or two numbers): the two bounds computed at once, as',
             '// for one and two limbs. A pair input is passed by value and an output returned by reference; a',
             '// number of the program is a T; a mask a bool. The kernels that the functions on arrays run',
             '// also have an array form, K_arrays, on two plain arrays per pair (eight per state): AVX2 or NEON',
             '// registers of W lanes for the first W (n / W) elements, the rest by the one-register form; a loop',
             '// of the one-register form where there is neither (KAIRN_UPWARD_ARRAYS).',
             '//',
             '// The operations, the barriers and the branches are those of include/kairn/gen/upward2.hpp (rule',
             "// U4' with _4 for _2: KAIRN_DETAIL_UPWARD_PIN on the first pair input of a kernel that rounds,",
             '// KAIRN_DETAIL_UPWARD_BARRIER on every other input and every output, on every sign change that',
             '// reaches an operation that rounds and on every product that feeds a sum, rule U8; none in a kernel',
             '// that moves, compares and selects only, none on the outputs of upward_make_4). New at four limbs,',
             "// the guard of a sum's or a product's result (decision 16): where the test of its invariant fails in",
             '// a lane, the fallback, a function of its own that is never inlined and is cold',
             '// (upward_fallback_4_cold), computes that lane again; the kernel branches to it, its fast path one',
             '// test. The array forms assume that the test passes and take a pack in which it fails again',
             '// element by element. gen/kairn_gen/upward4_cpp.py says how. The kernels that depend on the',
             '// rounding mode, their cold functions, the fallbacks and the array forms have internal linkage;',
             '// the exact kernels are inline functions.',
             '// Every operation that rounds upward needs the mode upward, set by kairn::upward::Scope (or the',
             '// scope of a function on arrays). This file sets nothing. Not constexpr. Included after',
             '// include/kairn/upward.hpp; it includes include/kairn/gen/upward2.hpp, whose helpers it uses. GCC',
             '// and Clang only. At the end, the stored results of the self-check of four limbs (namespace',
             '// selftest).',
             '#pragma once', '',
             '#if !defined(KAIRN_DETAIL_UPWARD_BARRIER) || !defined(KAIRN_DETAIL_UPWARD_PIN) || !defined(KAIRN_UPWARD_FORM)',
             '#error "kairn/gen/upward4.hpp is included after kairn/upward.hpp"',
             '#endif',
             '#if defined(_MSC_VER) && !defined(__clang__)',
             '#error "kairn/gen/upward4.hpp: the four-limb kernels are for GCC and Clang"',
             '#endif', '',
             '#include <cstddef>',
             '#include <cstdint>',
             '#include <limits>', '',
             '#include "upward2.hpp"', '',
             'KAIRN_GEN_PUSH_WARNINGS',
             'namespace kairn::gen::upward {']
    lines += ['', '// --- The exact kernels: the same result in every rounding mode and under every option.']
    for k in exact:
        text, _ = kernel_forms(k, family)
        lines += [''] + _description(k, family) + text
    lines += ['', '// --- The kernels that depend on the rounding mode: internal linkage, each file its own copy.',
              'namespace {']
    lines += fallback_section(family)
    for k in rounding:
        text, _ = kernel_forms(k, family)
        lines += [''] + _description(k, family) + text
        if k.name in colds:
            for ctype in U2.TYPES:
                lines += [''] + U2._cold_function(k, ctype)
    lines += ['', '}  // namespace']
    lines += ['', '// --- The array forms (K_arrays): two plain arrays per pair, xu0_in[i] and xn0_in[i] the heads',
              '// of element i, xu1_in[i] and xn1_in[i] its second limbs, and so on; the outputs likewise; the',
              '// length n. The arrays written may be the arrays read (in place) and must not overlap them',
              '// otherwise. The first W (n / W) elements in registers of W lanes (AVX2: 4 for double, 8 for',
              '// float; NEON: 2 and 4), the test of',
              "// each guard (and of the product's fast path) assumed to pass and checked: a pack in which one",
              '// fails in a lane is taken again by the one-register form, element by element, as are the',
              '// elements after the last pack; with KAIRN_UPWARD_ARRAYS_LOOP every element by it. They hold no',
              '// scope: the caller holds an upward one.',
              'namespace {']
    for name in ARRAYS:
        if name not in family:
            continue
        k = family[name]
        lines += ['', f'// {k.name}, on arrays.']
        for which, backend in (('AVX2', 'AVX2'), ('NEON', 'NEON'), ('LOOP', None)):
            lines.append(f'#{"if" if which == "AVX2" else "elif"} KAIRN_UPWARD_ARRAYS == KAIRN_UPWARD_ARRAYS_{which}')
            for ctype in U2.TYPES:
                text, _ = array_function(k, family, backend, ctype)
                lines += text
        lines.append('#endif')
    lines += ['', '}  // namespace']
    lines += ['', '// --- Whether each kernel is proved, for kairn::unverified: bounds::K<double>::proved is true',
              '// exactly when gen/claims_upward4.json gives K the IEEE-model status proved; bounds::K<float>',
              '// likewise, and the kernel\'s minimum precision at most the 24 bits of float (every one is).',
              'namespace bounds {']
    for k in family.values():
        lines += [f'template <class T> struct {k.name};',
                  f'template <> struct {k.name}<double> {{ static constexpr bool proved = '
                  f'{"true" if k.ieee_status == "proved" else "false"}; }};',
                  f'template <> struct {k.name}<float> {{ static constexpr bool proved = '
                  f'{"true" if U2.proved(k, "float") else "false"}; }};']
    lines += ['}  // namespace bounds']
    lines += selftest_section(kernels)
    lines += ['', '}  // namespace kairn::gen::upward', 'KAIRN_GEN_POP_WARNINGS']
    return '\n'.join(lines) + '\n'


# ---------------------------------------------------------------------------------------------
# The table of the runner.

def runner_table(kernels):
    """gen/tests/upward4_kernels.inc: the kernels of the family for gen/tests/upward4_runner.cpp, as
    upward2_cpp.runner_table writes those of two limbs: name, the kinds of the input and output values
    (l a limb, m a mask), and the call, in which in[i] and out[i] are the limbs and mi[i] and mo[i] the
    masks by position among the inputs and outputs, a pair made by pair_make and read by pair_upper and
    pair_nlower, P its type and T the limb type (the runner has a table of each limb type); then, for a
    runner that defines KAIRN_UPWARD4_ARRAY, the call of each array form, a[i] the arrays of the lanes
    of the pairs read, s[i] the numbers, w[i] the arrays written, n the length."""
    family = _family(kernels)
    lines = ['// Generated by gen/kairn-gen. Do not edit.',
             '// The kernels of the round-up interval of four limbs that gen/tests/upward4_runner.cpp runs:',
             '// name, input and output kinds (l: limb, m: mask), the call; then the array forms',
             '// (KAIRN_UPWARD4_ARRAY): name, the number of arrays read, of numbers and of arrays written, the',
             f'// call. T is the limb type and P its pair. {upward.MARK}']
    for k in family.values():
        pos = {v: i for i, v in enumerate(k.input_limbs)}
        args, body = [], []
        for g in _groups(k, 'input'):
            if g.name in k.pair_inputs:
                u, n = g.limbs
                args.append(f'pair_make(in[{pos[u]}], in[{pos[n]}])')
            else:
                args += [f'{"mi" if g.kind == ir.MASK else "in"}[{pos[v]}]' for v in g.limbs]
        opos = {v: i for i, v in enumerate(k.output_limbs)}
        stores = []
        for g in _groups(k, 'output'):
            if g.name in k.pair_outputs:
                u, n = g.limbs
                body.append(f'P {g.name}_;')
                args.append(f'{g.name}_')
                stores += [f'out[{opos[u]}] = pair_upper({g.name}_);', f'out[{opos[n]}] = pair_nlower({g.name}_);']
            else:
                for v in g.limbs:
                    t = 'bool' if g.kind == ir.MASK else 'T'
                    body.append(f'{t} {v}_;')
                    args.append(f'{v}_')
                    stores.append(f'{"mo" if g.kind == ir.MASK else "out"}[{opos[v]}] = {v}_;')
        kinds_in = ''.join('m' if kind == ir.MASK else 'l' for kind in k.input_kinds)
        kinds_out = ''.join('m' if kind == ir.MASK else 'l' for kind in k.output_kinds)
        call = ' '.join(body + [f'{k.name}({", ".join(args)});'] + stores)
        lines.append(f'KAIRN_UPWARD4_KERNEL({k.name}, "{kinds_in}", "{kinds_out}", \'u\', {call})')
    lines.append('#if defined(KAIRN_UPWARD4_ARRAY)')
    for name in ARRAYS:
        if name not in family:
            continue
        k = family[name]
        a = s = 0
        args = []
        for g in _groups(k, 'input'):
            if g.name in k.pair_inputs:
                args += [f'a[{a}]', f'a[{a + 1}]']
                a += 2
            else:
                args += [f's[{s + i}]' for i in range(len(g.limbs))]
                s += len(g.limbs)
        args += [f'w[{i}]' for i in range(len(k.output_limbs))] + ['n']
        lines.append(f'KAIRN_UPWARD4_ARRAY({k.name}, {a}, {s}, {len(k.output_limbs)}, '
                     f'{k.name}_arrays({", ".join(args)}))')
    lines.append('#endif')
    return '\n'.join(lines) + '\n'


# ---------------------------------------------------------------------------------------------
# The expectations of the object-code check (tests/objcode/objcode.py --upward4).

def _expected_counts(name, form, family, ctype=None):
    """{fused, mul} of a kernel in a form (sse2, neon, numbers), its callees forced inline counted at
    each call; None for a kernel printed with case splits or fix-ups or that calls one. A guard's
    fallback is a function of its own (never inlined): the kernel's counts are those of its fast path,
    which a sum's or a product's guard does not change (its listing has no product). Without ctype,
    those of double, which must be those of float (PrintError otherwise)."""
    if ctype is None:
        got = _expected_counts(name, form, family, 'double')
        if _expected_counts(name, form, family, 'float') != got:
            raise PrintError(f'{name}: the {form} form counts other products for float than for double')
        return got
    if name in BRANCHED:
        return None
    k = family[name]
    counts = (numbers_function(k, family, ctype=ctype) if form == 'numbers'
              else register_function(k, family, form.upper(), ctype=ctype))[1]
    total = {'fused': counts.get('fma_ru', 0) + counts.get('fms_ru', 0), 'mul': counts.get('mul_ru', 0)}
    for key, n in counts.items():
        if key.startswith('call:') and not key.startswith(f'call:{FALLBACK}'):
            sub = _expected_counts(key.split(':')[1], form, family, ctype)
            if sub is None:
                return None
            total = {c: total[c] + n * sub[c] for c in total}
    return total


def guarded(family):
    """The kernels whose code calls a guard's fallback, from their own listing or a callee's."""
    memo = {}

    def calls(name):
        if name not in memo:
            memo[name] = False
            counts = register_function(family[name], family, 'SSE2')[1]
            callees = [key.split(':')[1] for key in counts if key.startswith('call:')]
            memo[name] = any(c.startswith(FALLBACK) or (c in family and calls(c)) for c in callees)
        return memo[name]
    return [name for name in family if calls(name)]


def objcode(kernels):
    """gen/objcode_upward4.json: the kernels and array forms of tests/objcode/upward4_unit.cpp, and for
    each kernel printed without case splits and fix-ups (its fast path one path: a guard's fallback is a
    function apart), its callees too, the fused multiply-adds and multiplications of its listing in each
    form; null for the others, which the check judges by its rule of contraction alone (the counts under
    -ffp-contract=on and fast those under off). The fallbacks are listed apart (they compute no
    product), and the kernels that call one (guarded): the check finds the call in each, never inlined.
    The unit has the functions of each limb type of "types", and the counts are those of each."""
    family = kernels.upward4
    names = list(family)
    lines = ['{', ' "schema": 1,', f' "forms": {json.dumps(list(OBJCODE_FORMS))},',
             f' "types": {json.dumps(list(U2.TYPES))},',
             f' "arrays": {json.dumps([k for k in ARRAYS if k in family])},',
             f' "fallbacks": {json.dumps(list(fallbacks(family).values()))},',
             f' "guarded": {json.dumps(guarded(family))},', ' "kernels": {']
    for i, name in enumerate(names):
        comma = ',' if i + 1 < len(names) else ''
        got = {f: _expected_counts(name, f, family) for f in OBJCODE_FORMS}
        if all(got.values()):
            row = ', '.join(f'{json.dumps(f)}: {json.dumps(got[f])}' for f in OBJCODE_FORMS)
            lines.append(f'  {json.dumps(name)}: {{{row}}}{comma}')
        else:
            lines.append(f'  {json.dumps(name)}: null{comma}')
    lines += [' }', '}']
    return '\n'.join(lines) + '\n'
