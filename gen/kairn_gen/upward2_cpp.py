"""The C++ printers of the round-up interval of two limbs: include/kairn/gen/upward2.hpp and the
table of its runner (docs/developer/design/upward-multi.md, "Generated code and speed", "The rules"
U8; the one-limb family's printers, upward_cpp.py, whose forms these follow).

The listings of the family (ir.KernelSet.upward2) are scalar, their pair lines the two lanes of one
instruction, as in the one-limb family; a state is two pair inputs, the heads H = (uh, nh) and the
second limbs L = (ul, nl). From each listing, for each limb type of TYPES, double and float (the
one-limb family's two; the statements are proved for every format from the kernel's minimum
precision on, at most 7 bits, and the audit checks them at binary64 and binary32), this module
prints the functions below, those of float after those of double in each form, the same code with
the operations of float (single-precision instructions, __builtin_fmaf, float literals: nothing is
computed in double):

- the one-register form: every pair line one operation on a register of two lanes (x86-64 SSE2
  with FMA, __m128d, or __m128 whose lanes 2 and 3 are +0 as in the one-limb family, every
  constant of two lanes, a select of a NaN arm a blend there; arm64 NEON, float64x2_t or
  float32x2_t), an operand of a pair line the register of a pair in
  its order, swapped, a broadcast of one of its lanes, a broadcast of a scalar, two scalars made
  into a register, or two constants (rule P2); a scalar statement reads lanes of registers as
  numbers. The operations of the design page's table: x86 MINPD and MAXPD, comparisons with zero
  and equality; arm64 FMINNM and FMAXNM, and the sign tests and the equality as tests of the bits
  (le0 vclezq_s64, lt0 vcltzq_s64, same vceqq_u64), a scalar statement among them as the same test
  on the bits of the number;
- the two-number form: each pair line its two statements, each one C++ expression of one
  operation: a - b, fma_up(a, b, c) and fma_up(a, b, -c) (the hardware's fused multiply-add,
  __builtin_fma), min_nl as `a < b ? a : b` (MINPD's form, M4's interpreter `--min sel`) and max_nl
  as `a > b ? a : b`, the tests as IEEE comparisons;
- the array forms of the kernels the functions on arrays run (ARRAYS): the scalar listing, the
  pairing ignored, each value a register of W lanes (AVX2 where the file has -mavx2, NEON on arm64)
  for the first W (n / W) elements, the rest by the one-register form; elsewhere a loop of the
  one-register form.

Fused tests (the design page, "The printers", item 1): a pair line not(lt(abs(a), const c)) of an
abs and a comparison used nowhere else, c the largest number or +infinity, is one test of |a| (x86
_mm_cmpnlt_pd; arm64 an unsigned comparison of the magnitude's bits with c's), lt(abs(a), const c)
likewise, and eq(a, const inf) on arm64 an equality of bits; all exact on every input.

A call of another kernel of the family is a call of its function: the arguments grouped by the
callee's pair inputs (each an operand of rule P2), its outputs registers (or numbers) of their own.

Branches (the design page, "The printers", items 2 and 3; printed for the kernels of BRANCHED
only, the others straight, every select a blend): in the register and the two-number forms,
- a case split: a select of a pair line whose mask is one scalar mask in both lanes, computed from
  the inputs by tests and their and, or and not only (a test of lanes, the product's sign tests),
  becomes a branch on that mask, the selects resolved in each arm (the masks that the branch
  decides, forward and back through and, or and not, are constants there); the mask branched on
  is the one that gives the fewest arms in all, the first of the listing among equals;
- a fix-up: where every output is a select on one scalar mask (one that a computed value decides,
  the fast path's test of its leading products), the outputs are the first arms when it is true and
  the second ones otherwise, each path computing what it uses only; the path that calls a kernel is
  [[unlikely]], and its call is of the callee's cold function (K_cold: never inlined, cold),
  which calls the callee's ordinary function.
The array forms keep every select as a blend; a fix-up there (the arrays' product) is a test of
every lane of the mask, the W elements of a pack whose test fails taken again one by one by the
one-register form.

The barriers (the one-limb design page, "Barriers", and rule U8): KAIRN_DETAIL_UPWARD_PIN on the
first pair input of a kernel that rounds, KAIRN_DETAIL_UPWARD_BARRIER on every other input used and
on every output that is a number or a register; on every sign change (neg, abs, a pair line of a
sign change and a copy) that reaches an operand of an operation that rounds directly or through
select or copy; and on every product (mul_ru) that rules.contraction_products lists for the kernel
(a product that feeds a sum, so that no compiler contracts the two). A mask gets none. A kernel that
moves, compares and selects only (EXACT_OPS: no arithmetic, no sign change, no call) gets none at
all; a kernel that rounds nothing and calls nothing, and whose every sign change is a zero clear
(upward_make_2: its -lo, printed 0 - lo in a register and lo == 0 ? 0 : -lo in the two-number
form), keeps the barriers of its inputs (a program's product must not be contracted into its
0 - x) and gets none on its outputs. That is rule U4' of the two-limb design page
(docs/developer/design/upward-multi.md, "The rules"; proposed), which departs from the one-limb rule
U4 and says, for each barrier left out, which barrier after it serves its purpose: what such a
kernel computes is exact and the same rounding upward and to nearest, so no fold, merge or move can
change it; every kernel that reads its outputs has barriers on its inputs, behind which nothing is
fused into its first operation and no negation folded into its products; and what the program
computes from them is its own arithmetic. The compositions of gen/tests/upward2_compositions.inc
test it, bit for bit against the interpreter (test_upward2_cxx.py) and in the object code
(objcode.py --upward2). The barriers left out cost the throughput loops of the callers their
unrolling and their loads as operands, and on the joined outputs of upward_make_2's branches they
cost GCC the loads of its constants out of its callers' loops. The macros are
those of include/kairn/upward.hpp, which must be included first, with include/kairn/gen/upward.hpp
(its pair<double>, pair_make and helpers, its forms KAIRN_UPWARD_FORM and KAIRN_UPWARD_ARRAYS).

Linkage, as for one limb: the kernels that depend on the rounding mode (upward, or to nearest for
the conversion to the default type), their cold functions and the array forms have internal linkage;
the exact kernels are inline functions. Like the other C++ printers this one is trusted: it is tested
bit for bit against the interpreter in every form (gen/tests/test_upward2_cxx.py).

The self-check (selftest_section): the stored results of kairn::upward::self_test() in a file that
includes include/kairn/upward2.hpp, as upward_cpp.py prints them for one limb: every kernel on fixed
operands chosen here (canonical states of each kind: across zero, of one sign, half-lines, the empty
set, the whole line, points, two pairs one gap apart, subnormal second limbs; and the numbers and the
bounds of the kernels with other inputs), its outputs computed by the interpreter in both machine
forms (the selects of SSE2 and the numbers, the FMINNM and the bit tests of NEON), which must agree
up to the sign of a zero and the bits of a NaN, and printed as literals; one function per kernel
that runs it on operands read through volatile objects and one on literals, and four functions that
run them all: those that round upward or are exact (inside the upward scope of self_test()), and
upward_to_interval_2, which rounds to nearest (under its NearestScope).
"""
import json
import math
import re
from dataclasses import dataclass, field
from fractions import Fraction

from . import cpp, interp, ir, rules, upward, upward_cpp

PATH = 'include/kairn/gen/upward2.hpp'
RUNNER_TABLE = 'gen/tests/upward2_kernels.inc'
OBJCODE = 'gen/objcode_upward2.json'
HEADER = ('// Generated by gen/kairn-gen from gen/kernels/upward_*_2.kernel. Do not edit: change the\n'
          '// descriptions or gen/kairn_gen/upward2_cpp.py, then run python3 gen/kairn-gen build.')

# The kernels that the functions on arrays run (the design page, "The kernels"): their array forms.
ARRAYS = ('upward_add_2', 'upward_sub_2', 'upward_mul_sel2_2')
FORMS = ('SSE2', 'NEON', 'NUMBERS')
OBJCODE_FORMS = ('sse2', 'neon', 'numbers')
# The kernels printed with branches (case splits and fix-ups, the module's docstring): those whose
# straight print missed the speed gate against the experimental header (bench/x2_gen.cpp, removed
# with that header in step M8 of the design page: the
# generated kernel's time over the header operation's, an Apple M3 Max, Apple clang 21, -O2): the
# products, which compute every case of the sign table where the header branches, 4 to 9 times
# slower (upward_mul_2 8.1, upward_mul_sel2_2 5.0, upward_mul_num_2 6.6, upward_sqr_2 4.1);
# upward_make_2 1.41, upward_to_interval_2 1.35, upward_from_interval_2 1.22, upward_add_num_2 1.07
# (on an AMD EPYC 7452 with GCC 13: 1.19 and 1.20 straight, 1.03 to 1.15 branched). Every other
# kernel is printed straight.
BRANCHED = frozenset({'upward_mul_2', 'upward_mul_sel2_2', 'upward_mul_num_2', 'upward_sqr_2', 'upward_add_num_2',
                      'upward_make_2', 'upward_from_interval_2', 'upward_to_interval_2'})

# The operations whose result depends on the rounding mode.
ROUNDING = ir.ROUNDED_UP2 | {'add', 'sub'}
# The operations of a kernel printed with no barrier (the module's docstring, "The barriers").
EXACT_OPS = frozenset({'copy', 'select', 'and', 'or', 'not', 'lt', 'le', 'eq', 'le0', 'lt0', 'same', 'unord'})
BARRIER_LINE = re.compile(r'\s*KAIRN_DETAIL_UPWARD_(BARRIER|PIN)\((\w+)\);$')
# The comparisons a condition of a case split may write in place (cond_tree).
CONDITION_TESTS = frozenset({'lt', 'le', 'eq', 'unord', 'same', 'le0', 'lt0'})
# The products: a sum that reads one could be contracted with it.
PRODUCTS = frozenset(op for op in ir.OPS if op.startswith(('mul', 'fma', 'fms')))
SIGN_CHANGES = frozenset({'neg', 'abs'})
# The operand positions through which a value passes unchanged.
FORWARDING = {'select': (1, 2), 'copy': (0,)}
TESTS = frozenset({'le0', 'lt0', 'lt', 'le', 'eq', 'unord', 'same'})
BOOLEAN = frozenset({'and', 'or', 'not'})
# A known mask, in a resolved listing.
TRUE = ir.Operand('#true', True)
FALSE = ir.Operand('#false', True)
INF_BITS = '0x7ff0000000000000u'
MAX_BITS = '0x7fefffffffffffffu'
MAGNITUDE = '0x7fffffffffffffffu'

# The limb types, each a format of the statements (every kernel's minimum precision is at most 7, and
# float has 24 bits): every kernel is printed for each, in every form, as the one-limb family prints
# its kernels (upward_cpp.TYPES). Of each: its format, its literals of zero, the width of its bits,
# and its bits of the sign, of +infinity, of the largest number and of the magnitude.
TYPES = ('double', 'float')
FORMAT_OF = upward_cpp.FORMAT_OF


@dataclass(frozen=True)
class _Type:
    name: str
    zero: str
    nzero: str
    bits: int
    sign: str
    inf: str
    max: str
    magnitude: str


TYPE = {'double': _Type('double', '0.0', '-0.0', 64, '0x8000000000000000u', INF_BITS, MAX_BITS, MAGNITUDE),
        'float': _Type('float', '0.0f', '-0.0f', 32, '0x80000000u', '0x7f800000u', '0x7f7fffffu', '0x7fffffffu')}


class PrintError(Exception):
    pass


def _family(kernels):
    return getattr(kernels, 'upward2', kernels)


def _rounds(k):
    return any(st.op in ROUNDING for st in k.body if not st.is_call) or any(
        st.is_call for st in k.body)


def _groups(k, side):
    return upward_cpp._groups(k, side)


def _literal(name, family, ctype='double'):
    if name == ir.MAX:
        return f'std::numeric_limits<{ctype}>::max()'
    if name in ('#true', '#false'):
        return 'true' if name == '#true' else 'false'
    return cpp.literal(name, family, ctype)


def _constant_value(name):
    """The interpreter's value of a constant of binary64, for the folding of comparisons: 0, +inf and
    the largest number compare alike in every format."""
    if name == ir.ZERO:
        return (interp.NUM, False, 0, 0)
    if name == 'inf':
        return interp.INF, False
    if name == ir.MAX:
        return interp.largest(interp.parse_format('binary64'), False)
    raise PrintError(f'a comparison with the constant {name}, which the printer does not fold')


def _fold(st):
    """The value of a comparison (lt, le, eq) of two constants: exact, the same in every form."""
    a, b = (_constant_value(x.name) for x in st.args)
    return {'lt': interp.lt, 'le': interp.le, 'eq': interp.eq}[st.op](a, b)


# ---------------------------------------------------------------------------------------------
# The shape of a listing: its nodes (pair lines, scalar statements, calls), the registers of its
# pairs and the lane of every value in them.

@dataclass
class Node:
    index: int
    kind: str                 # 'pair', 'scalar' or 'call' (and 'guard', 'guarded': upward4_cpp.py)
    stmts: tuple              # (lane 0, lane 1), (statement,), (call,)
    dsts: tuple = ()
    key: tuple = None         # the register of a pair line
    keys: dict = field(default_factory=dict)   # a call: {callee output group: register key}
    deps: tuple = ()          # a guard (upward4_cpp.py): the values it reads, the operands of its call


class Shape:
    """What the printers read of one kernel: nodes in listing order, pairs, kinds, and the
    analyses that do not depend on a branch (fusions, barriers, the masks a case split may take)."""

    def __init__(self, k, family):
        self.k, self.family = k, family
        self.kind = dict(zip(k.input_limbs, k.input_kinds))
        self.pairs, self.reg, self.lane = {}, {}, {}
        self.nodes, self.def_node = [], {}
        for name, lanes in k.pair_inputs.items():
            self.pairs[('input', name)] = tuple(lanes)
            self.reg[('input', name)] = name
        pending = {}
        for st in k.body:
            if st.is_call:
                self._call(st)
            elif st.lane is None:
                self._add(Node(len(self.nodes), 'scalar', (st,), (st.dsts[0],)))
                self.kind[st.dsts[0]] = ir.OPS[st.op][1]
            else:
                pending.setdefault(st.line, []).append(st)
                self.kind[st.dsts[0]] = ir.OPS[st.op][1]
                if len(pending[st.line]) == 2:
                    s0, s1 = sorted(pending.pop(st.line), key=lambda s: s.lane)
                    key = ('line', st.line)
                    lanes = (s0.dsts[0], s1.dsts[0])
                    self.pairs[key] = lanes
                    self.reg[key] = f'{lanes[0]}_{lanes[1]}'
                    self._add(Node(len(self.nodes), 'pair', (s0, s1), lanes, key=key))
        if pending:
            raise PrintError(f'kernel {k.name}: a pair line with one statement')
        for key, lanes in self.pairs.items():
            for i, v in enumerate(lanes):
                self.lane[v] = (key, i)
        self.first = next(iter(k.pair_inputs), None)
        self.rounds = _rounds(k)
        self.uses = {}
        for n in self.nodes:
            for st in n.stmts:
                for a in st.args:
                    if not a.const:
                        self.uses.setdefault(a.name, []).append(n.index)
        self.used_inputs = {v for v in k.input_limbs if v in self.uses}
        self._input_only()
        self._barriers()
        self._fusions()
        self._flips()
        self._zero_clears()
        self._lane_tests()
        # A kernel that moves, compares and selects only: printed without barriers.
        self.exact = all(n.kind != 'call' and all(st.op in EXACT_OPS for st in n.stmts) for n in self.nodes)
        # A kernel that rounds nothing and calls nothing, whose every sign change is a zero clear
        # (printed 0 - x, a subtraction to the compiler, no negation): no barrier on its outputs.
        signs = {st.dsts[0] for n in self.nodes if n.kind != 'call' for st in n.stmts
                 if st.op in SIGN_CHANGES and not all(a.const for a in st.args)}
        self.bare_outputs = (not self.exact and not _rounds(k) and not self.flip
                             and signs <= self.absorbed and bool(signs))
        # The nodes that read a call's result, directly or through others.
        self.after_call = set()
        for n in self.nodes:
            if n.kind == 'call' or any(self.def_node.get(a.name) in self.after_call
                                       for st in n.stmts for a in st.args if not a.const):
                self.after_call.add(n.index)

    def _add(self, n):
        self.nodes.append(n)
        for v in n.dsts:
            self.def_node[v] = n.index

    def _call(self, st):
        callee = self.family.get(st.op)
        if callee is None:
            raise PrintError(f'kernel {self.k.name}: calls {st.op}, not a kernel of the family')
        n = Node(len(self.nodes), 'call', (st,), tuple(st.dsts))
        out = dict(zip(callee.output_limbs, st.dsts))
        for v, kind in zip(st.dsts, callee.output_kinds):
            self.kind[v] = kind
        for g, lanes in callee.pair_outputs.items():
            key = ('call', st.line, g)
            mine = (out[lanes[0]], out[lanes[1]])
            self.pairs[key] = mine
            self.reg[key] = f'{mine[0]}_{mine[1]}'
            n.keys[g] = key
        self._add(n)

    def call_args(self, st):
        """{callee input limb: argument operand} of a call."""
        callee = self.family[st.op]
        return callee, dict(zip(callee.input_limbs, st.args))

    def _input_only(self):
        """The values computed from the inputs by exact operations only (tests, sign changes,
        selects, and, or, not): the masks among them are the tests of lanes of a case split."""
        self.input_only = set(self.k.input_limbs)
        for n in self.nodes:
            if n.kind == 'call':
                continue
            for st in n.stmts:
                if st.op not in ROUNDING and all(a.const or a.name in self.input_only for a in st.args):
                    self.input_only.add(st.dsts[0])

    def eligible(self, v):
        return self.kind.get(v) == ir.MASK and v in self.input_only

    def _barriers(self):
        """The sign changes that reach an operand of an operation that rounds (directly, or
        through select or copy), and the products of rule U8."""
        reach = set()
        for n in self.nodes:
            if n.kind == 'call':
                continue
            for st in n.stmts:
                if st.op in ROUNDING:
                    reach |= {a.name for a in st.args if not a.const}
        changed = True
        while changed:
            changed = False
            for n in self.nodes:
                if n.kind == 'call':
                    continue
                for st in n.stmts:
                    if st.dsts[0] in reach and st.op in FORWARDING:
                        for i in FORWARDING[st.op]:
                            a = st.args[i]
                            if not a.const and a.name not in reach:
                                reach.add(a.name)
                                changed = True
        self.signed = set()
        for n in self.nodes:
            if n.kind == 'call':
                continue
            ops = {st.op for st in n.stmts}
            if ops & SIGN_CHANGES and set(n.dsts) & reach:
                self.signed |= set(n.dsts)
        own = {v for n in self.nodes if n.kind != 'call' for v in n.dsts}
        self.u8 = {p for p, _ in rules.contraction_products(self.k, self.family) if p in own}

    def _fusions(self):
        """{dst: (operand of the abs, constant, negated)} of the statements printed as one test of
        a magnitude, and the statements they absorb (each used by its fused test only)."""
        self.fused, self.absorbed = {}, set()
        defs = {st.dsts[0]: st for n in self.nodes if n.kind != 'call' for st in n.stmts}

        def single(v):
            return len(self.uses.get(v, ())) == 1 and v not in self.k.output_limbs

        lts = {}
        for v, st in defs.items():
            if st.op == 'lt' and not st.args[0].const and st.args[1].const and \
                    st.args[1].name in (ir.MAX, 'inf'):
                a = defs.get(st.args[0].name)
                if a is not None and a.op == 'abs' and single(a.dsts[0]):
                    lts[v] = (a.args[0], st.args[1].name, a.dsts[0])
        for v, st in defs.items():
            if st.op == 'not' and st.args[0].name in lts and single(st.args[0].name):
                x, c, a = lts[st.args[0].name]
                self.fused[v] = (x, c, True)
                self.absorbed |= {a, st.args[0].name}
        for v, (x, c, a) in lts.items():
            if v not in self.absorbed:
                self.fused[v] = (x, c, False)
                self.absorbed.add(a)
        # A pair line is fused, or absorbed, when both lanes are.
        for n in self.nodes:
            if n.kind == 'pair':
                f = [v in self.fused for v in n.dsts]
                b = [v in self.absorbed for v in n.dsts]
                if any(f) != all(f) or any(b) != all(b):
                    for v in n.dsts:
                        self.fused.pop(v, None)
                        self.absorbed.discard(v)

    def _flips(self):
        """{dst: (mask, operand, where)} of the selects of a value and its negation, select(m, neg(a), a)
        (where True) or select(m, a, neg(a)) (where False), the neg used by that select only: printed
        as one change of the sign bit where the mask says (a xor (m and -0)), exact like the select;
        the neg is absorbed. A pair line is a flip when both its lanes are, the same way round."""
        self.flip = {}
        defs = {st.dsts[0]: st for n in self.nodes if n.kind != 'call' for st in n.stmts}
        for v, st in defs.items():
            if st.op != 'select':
                continue
            m, a, b = st.args
            for where, (neg_arm, other) in ((True, (a, b)), (False, (b, a))):
                if neg_arm.const or other.const:
                    continue
                d = defs.get(neg_arm.name)
                if d is None or d.op != 'neg' or d.args[0] != other or len(self.uses.get(neg_arm.name, ())) != 1 \
                        or neg_arm.name in self.k.output_limbs or neg_arm.name in self.absorbed:
                    continue
                self.flip[v] = (m, other, where, neg_arm.name)
                break
        for n in self.nodes:
            if n.kind == 'pair':
                f = [self.flip.get(v) for v in n.dsts]
                if not all(f) or f[0][2] != f[1][2]:
                    for v in n.dsts:
                        self.flip.pop(v, None)
        for v, (_, _, _, neg) in self.flip.items():
            self.absorbed.add(neg)
            if neg in self.signed:
                self.signed.add(v)     # the sign change now made by the select: its barrier

    def _zero_clears(self):
        """{dst: (operand, negated)} of the selects select(eq(x, 0), 0, x) and select(eq(x, 0), 0, neg(x))
        (a zero of either sign made +0) of a kernel that runs rounding upward or to nearest: printed as
        x + 0 and 0 - x, which are exact and equal to the select in those two modes (-0 + +0 = +0 and
        0 - 0 = +0 unless the rounding is downward), one operation instead of a test and a choice. The
        test and the neg are absorbed where the select is their only use. x is not a product (no sum
        that a compiler could contract with it). A pair line is one when both its lanes are, the same way."""
        self.zclear = {}
        if self.k.rounding not in (ir.UPWARD, ir.NEAREST):
            return
        defs = {st.dsts[0]: st for n in self.nodes if n.kind != 'call' for st in n.stmts}

        def single(v):
            return len(self.uses.get(v, ())) == 1 and v not in self.k.output_limbs

        for v, st in defs.items():
            if st.op != 'select' or v in self.flip or v in self.fused:
                continue
            m, a, b = st.args
            if m.const or not a.const or a.name != ir.ZERO or b.const:
                continue
            t = defs.get(m.name)
            if t is None or t.op != 'eq':
                continue
            xs = [x for x in t.args if not x.const]
            if len(xs) != 1 or not any(c.const and c.name == ir.ZERO for c in t.args):
                continue
            x = xs[0]
            if b.name == x.name:
                negated = False
            else:
                nb = defs.get(b.name)
                if nb is None or nb.op != 'neg' or nb.args[0] != x or b.name in self.absorbed:
                    continue
                negated = True
            xd = defs.get(x.name)
            if xd is not None and xd.op in PRODUCTS:
                continue
            self.zclear[v] = (x, negated, m.name, b.name if negated else None)
        for n in self.nodes:
            if n.kind == 'pair':
                f = [self.zclear.get(v) for v in n.dsts]
                if not all(f) or f[0][1] != f[1][1]:
                    for v in n.dsts:
                        self.zclear.pop(v, None)
        for v, (_, negated, m, nb) in self.zclear.items():
            if single(m):
                self.absorbed.add(m)
            if negated and single(nb):
                self.absorbed.add(nb)
            if nb in self.signed:
                self.signed.add(v)

    def _lane_tests(self):
        """{dst: (op, register key, lane)} of the scalar tests le0 and lt0 of a lane of a register
        whose every use is a mask of both lanes of a pair line: the register form computes the test
        on the whole register and broadcasts the lane (no move to a general register)."""
        self.lane_test = {}
        for n in self.nodes:
            if n.kind != 'scalar':
                continue
            st = n.stmts[0]
            d = st.dsts[0]
            if st.op not in ('le0', 'lt0') or st.args[0].const or st.args[0].name not in self.lane:
                continue
            if d in self.k.output_limbs or not self.uses.get(d):
                continue
            ok = True
            for i in self.uses[d]:
                u = self.nodes[i]
                if u.kind != 'pair':
                    ok = False
                    break
                for x, y in zip(u.stmts[0].args, u.stmts[1].args):
                    if (not x.const and x.name == d) != (not y.const and y.name == d):
                        ok = False
            if ok:
                key, lane = self.lane[st.args[0].name]
                self.lane_test[d] = (st.op, key, lane)

    def operand(self, a, b):
        """The form of the operand position (a | b) of a pair line (rule P2), of resolved
        operands: ('reg', key), ('swap', key), ('bcast', key, lane), ('const', c0, c1),
        ('splat', s), ('make', a, b)."""
        if a.const and b.const:
            return ('const', a.name, b.name)
        if not a.const and not b.const and a.name in self.lane and b.name in self.lane:
            (ka, la), (kb, lb) = self.lane[a.name], self.lane[b.name]
            if ka != kb:
                raise PrintError(f'kernel {self.k.name}: ({a} | {b}) names two pairs (rule P2)')
            if (la, lb) == (0, 1):
                return ('reg', ka)
            if (la, lb) == (1, 0):
                return ('swap', ka)
            return ('bcast', ka, la)
        if (not a.const and a.name in self.lane) or (not b.const and b.name in self.lane):
            raise PrintError(f'kernel {self.k.name}: ({a} | {b}) puts a scalar beside a lane (rule P4)')
        if not a.const and not b.const and a.name == b.name:
            return ('splat', a)
        return ('make', a, b)

    def valid(self, a, b):
        try:
            self.operand(a, b)
            return True
        except PrintError:
            return False


# ---------------------------------------------------------------------------------------------
# A listing resolved under known masks (the arm of a case split).

class Resolution:
    """The values that known masks decide: masks that become constants, and selects (and and/or
    with one operand known) that become one of their operands."""

    def __init__(self, shape, given):
        self.shape = shape
        self.known = dict(given)
        self.alias = {}
        self._run()

    def follow(self, a):
        """The operand that a resolves to: a constant (TRUE, FALSE, a format's constant) or an
        unresolved value."""
        seen = 0
        while not a.const and a.name in self.alias:
            a = self.alias[a.name]
            seen += 1
            if seen > 10000:
                raise PrintError('a cycle of aliases')
        if not a.const and a.name in self.known:
            return TRUE if self.known[a.name] else FALSE
        return a

    def truth(self, a):
        a = self.follow(a)
        if a == TRUE:
            return True
        if a == FALSE:
            return False
        return None

    def _set(self, v, value):
        if v in self.known or v in self.alias:
            return False
        self.known[v] = value
        return True

    def _run(self):
        sh = self.shape
        changed = True
        while changed:
            changed = False
            for n in sh.nodes:
                if n.kind == 'scalar':
                    changed |= self._scalar(n.stmts[0])
                elif n.kind == 'pair':
                    changed |= self._pair(n)
            changed |= self._back()

    def _scalar(self, st):
        d = st.dsts[0]
        if d in self.known or d in self.alias:
            return False
        op = st.op
        if op == 'not':
            t = self.truth(st.args[0])
            return t is not None and self._set(d, not t)
        if op in ('and', 'or'):
            a, b = st.args
            ta, tb = self.truth(a), self.truth(b)
            absorbing = op == 'or'       # true decides an or, false an and
            if ta is absorbing or tb is absorbing:
                return self._set(d, absorbing)
            if ta is not None and tb is not None:
                return self._set(d, not absorbing)
            if ta is not None:
                self.alias[d] = b
                return True
            if tb is not None:
                self.alias[d] = a
                return True
            return False
        if op == 'select':
            t = self.truth(st.args[0])
            if t is None:
                return False
            self.alias[d] = st.args[1] if t else st.args[2]
            return True
        return False

    def _pair(self, n):
        s0, s1 = n.stmts
        if s0.op != 'select' or s1.op != 'select' or n.dsts[0] in self.alias:
            return False
        t0, t1 = self.truth(s0.args[0]), self.truth(s1.args[0])
        if t0 is None or t1 is None:
            return False
        a0 = self.follow(s0.args[1] if t0 else s0.args[2])
        a1 = self.follow(s1.args[1] if t1 else s1.args[2])
        if not self.shape.valid(a0, a1):
            return False
        self.alias[s0.dsts[0]], self.alias[s1.dsts[0]] = a0, a1
        return True

    def _back(self):
        """What a known and, or or not says of its operands."""
        changed = False
        for n in self.shape.nodes:
            if n.kind != 'scalar':
                continue
            st = n.stmts[0]
            d = st.dsts[0]
            if d not in self.known:
                continue
            value = self.known[d]
            if st.op == 'not':
                changed |= self._infer(st.args[0], not value)
            elif st.op in ('and', 'or'):
                a, b = st.args
                decisive = st.op == 'and'        # and true: both true; or false: both false
                if value == decisive:
                    changed |= self._infer(a, value)
                    changed |= self._infer(b, value)
                else:
                    ta, tb = self.truth(a), self.truth(b)
                    if ta == decisive:
                        changed |= self._infer(b, value)
                    if tb == decisive:
                        changed |= self._infer(a, value)
        return changed

    def _infer(self, a, value):
        a = self.follow(a)
        if a.const:
            return False
        return self._set(a.name, value)


def _deps(shape, res, n, fuse):
    """The values node n reads, resolved."""
    if n.kind == 'guard':
        return [res.follow(a) for a in n.deps]
    if n.kind != 'call' and fuse and n.dsts[0] in shape.flip:
        return [res.follow(a) for v in n.dsts for a in shape.flip[v][:2]]
    if n.kind != 'call' and fuse and n.dsts[0] in shape.zclear:
        return [res.follow(shape.zclear[v][0]) for v in n.dsts]
    if n.kind == 'pair' and fuse and n.dsts[0] in shape.fused:
        return [res.follow(shape.fused[v][0]) for v in n.dsts]
    if n.kind == 'scalar' and fuse and n.dsts[0] in shape.fused:
        return [res.follow(shape.fused[n.dsts[0]][0])]
    return [res.follow(a) for st in n.stmts for a in st.args]


def needed(shape, res, targets, done, fuse):
    """The nodes that compute the targets under res and are not in done, in listing order."""
    out, stack = set(), [res.follow(t) for t in targets]
    while stack:
        a = stack.pop()
        if a.const:
            continue
        i = shape.def_node.get(a.name)
        if i is None or i in out or i in done:
            continue
        out.add(i)
        stack += _deps(shape, res, shape.nodes[i], fuse)
    return sorted(out)


def _triggers(shape, res, targets, fuse):
    """The masks of a case split under res: the scalar masks, tests of lanes not yet known, that
    are the mask of both lanes of a select pair line the targets need."""
    out = []
    for i in needed(shape, res, targets, set(), fuse):
        n = shape.nodes[i]
        if n.kind != 'pair' or n.stmts[0].op != 'select' or n.stmts[1].op != 'select':
            continue
        m0, m1 = res.follow(n.stmts[0].args[0]), res.follow(n.stmts[1].args[0])
        if m0.const or m1.const or m0.name != m1.name:
            continue
        if shape.eligible(m0.name) and m0.name not in out:
            out.append(m0.name)
    return out


class Planner:
    """The case splits of one kernel: the mask to branch on under the masks known."""

    def __init__(self, shape, targets, fuse):
        self.shape, self.targets, self.fuse = shape, targets, fuse
        self.memo = {}

    def resolution(self, given):
        return Resolution(self.shape, given)

    def leaves(self, given):
        key = frozenset(given.items())
        if key in self.memo:
            return self.memo[key][0]
        res = self.resolution(given)
        trig = _triggers(self.shape, res, self.targets, self.fuse)
        if not trig:
            self.memo[key] = (1, None)
            return 1
        best = None
        for v in trig:
            if v in res.known:
                continue
            cost = self.leaves({**res.known, v: True}) + self.leaves({**res.known, v: False})
            if best is None or cost < best[0]:
                best = (cost, v)
        if best is None:
            self.memo[key] = (1, None)
            return 1
        self.memo[key] = best
        return best[0]

    def choice(self, given):
        self.leaves(given)
        return self.memo[frozenset(given.items())][1]


def fixup(shape, res, targets, family):
    """(mask, first arms, second arms) when every target is a select on one scalar mask that res
    does not know, or None."""
    masks, first, second = set(), [], []
    for t in targets:
        a = res.follow(t)
        if a.const:
            return None
        i = shape.def_node.get(a.name)
        if i is None:
            return None
        n = shape.nodes[i]
        if n.kind == 'call':
            return None
        st = n.stmts[0] if n.kind == 'scalar' else n.stmts[shape.lane[a.name][1]]
        if st.op != 'select':
            return None
        m = res.follow(st.args[0])
        if m.const:
            return None
        masks.add(m.name)
        first.append(st.args[1])
        second.append(st.args[2])
    if len(masks) != 1:
        return None
    m = masks.pop()
    if shape.kind.get(m) != ir.MASK or m in shape.lane:
        return None      # a scalar mask, not a lane of a mask register
    return m, first, second


# ---------------------------------------------------------------------------------------------
# Scopes: what a block of the function has computed, its own and its enclosing blocks'.

class Scope:
    def __init__(self, parent=None):
        self.parent = parent
        self.done, self.names, self.derived, self.extracted = set(), set(), {}, set()

    def child(self):
        return Scope(self)

    def has(self, attr, item):
        s = self
        while s is not None:
            if item in getattr(s, attr):
                return True
            s = s.parent
        return False

    def all_done(self):
        out, s = set(), self
        while s is not None:
            out |= s.done
            s = s.parent
        return out

    def get_derived(self, key):
        s = self
        while s is not None:
            if key in s.derived:
                return s.derived[key]
            s = s.parent
        return None

    def name(self, n):
        if self.has('names', n):
            raise PrintError(f'C++ name clash: {n}')
        self.names.add(n)
        return n


# ---------------------------------------------------------------------------------------------
# The spellings.

def _scalar_spell(op, args, bits, ctype='double'):
    """One scalar statement as a C++ expression of the limb type ctype: the IEEE comparisons, or
    (bits) arm64's tests of the bits for le0, lt0 and same, and FMINNM, FMAXNM for min_nl, max_nl.
    Every operation is of the limb type (float literals for float: nothing is computed in double)."""
    a = args
    t = TYPE[ctype]
    w = t.bits
    if op in ('add_ru', 'add'):
        return f'{a[0]} + {a[1]}'
    if op in ('sub_ru', 'sub'):
        return f'{a[0]} - {a[1]}'
    if op == 'mul_ru':
        return f'{a[0]} * {a[1]}'
    if op == 'fma_ru':
        return f'detail::fma_up({a[0]}, {a[1]}, {a[2]})'
    if op == 'fms_ru':
        return f'detail::fma_up({a[0]}, {a[1]}, -{a[2]})'
    if op == 'max_nl':
        if bits:
            return f'vget_lane_f{w}(vmaxnm_f{w}(vdup_n_f{w}({a[0]}), vdup_n_f{w}({a[1]})), 0)'
        return f'{a[0]} > {a[1]} ? {a[0]} : {a[1]}'
    if op == 'min_nl':
        if bits:
            return f'vget_lane_f{w}(vminnm_f{w}(vdup_n_f{w}({a[0]}), vdup_n_f{w}({a[1]})), 0)'
        return f'{a[1]} > {a[0]} ? {a[0]} : {a[1]}'
    if op == 'le0':
        return f'std::bit_cast<std::int{w}_t>({a[0]}) <= 0' if bits else f'{a[0]} <= {t.zero}'
    if op == 'lt0':
        return f'std::bit_cast<std::int{w}_t>({a[0]}) < 0' if bits else f'{a[0]} < {t.zero}'
    if op == 'same':
        if bits:
            return f'std::bit_cast<std::uint{w}_t>({a[0]}) == std::bit_cast<std::uint{w}_t>({a[1]})'
        return f'{a[0]} == {a[1]}'
    if op == 'unord':
        return f'{a[0]} != {a[0]}' if a[0] == a[1] else f'({a[0]} != {a[0]}) | ({a[1]} != {a[1]})'
    spell = {'neg': '-{0}', 'abs': 'abs_bits({0})', 'copy': '{0}', 'lt': '{1} > {0}', 'le': '{1} >= {0}',
             'eq': '{0} == {1}', 'and': '{0} & {1}', 'or': '{0} | {1}', 'not': '!{0}', 'select': '{0} ? {1} : {2}'}
    if op not in spell:
        raise PrintError(f'no scalar spelling of {op}')
    return spell[op].format(*a)


class _Neon:
    """The NEON spellings of a register of lanes of one limb type: q (a Q register, 128 bits) and the
    width of a lane (64: float64x2_t, uint64x2_t; 32: float32x2_t or, q, float32x4_t)."""

    def __init__(self, ctype, q):
        self.t = TYPE[ctype]
        w = self.t.bits
        self.q = 'q' if q else ''
        self.f, self.u, self.s = f'{self.q}_f{w}', f'{self.q}_u{w}', f'{self.q}_s{w}'
        n = (128 if q else 64) // w
        self.vec, self.mask = f'float{w}x{n}_t', f'uint{w}x{n}_t'

    def as_u(self, x):
        return f'vreinterpret{self.q}_u{self.t.bits}_f{self.t.bits}({x})'

    def as_f(self, x):
        return f'vreinterpret{self.q}_f{self.t.bits}_u{self.t.bits}({x})'

    def dup(self, c, mask=False):
        return f'vdup{self.q}_n_{"u" if mask else "f"}{self.t.bits}({c})'

    def zero_clear(self, x, negated):
        z = self.dup(self.t.zero)
        return f'vsub{self.f}({z}, {x})' if negated else f'vadd{self.f}({x}, {z})'

    def flip_where(self, m, a, where):
        sign = self.dup(self.t.sign, True)
        bits = f'vand{self.u}({m}, {sign})' if where else f'vbic{self.u}({sign}, {m})'
        return self.as_f(f'veor{self.u}({self.as_u(a)}, {bits})')

    def magnitude_test(self, x, c, negated):
        bits = self.t.max if c == ir.MAX else self.t.inf
        cmp = f'vcge{self.u}' if negated else f'vclt{self.u}'
        return f'{cmp}(vand{self.u}({self.as_u(x)}, {self.dup(self.t.magnitude, True)}), {self.dup(bits, True)})'

    def op(self, op, args, consts):
        f, u, s, w = self.f, self.u, self.s, self.t.bits
        if op == 'eq' and consts[1] == 'inf':
            return f'vceq{u}({self.as_u(args[0])}, {self.dup(self.t.inf, True)})'
        two = ', '.join(args)
        if op == 'unord':
            return f'detail::is_nan({args[0]})' if args[0] == args[1] else f'detail::unord({two})'
        if op == 'fms_ru':
            return f'vfma{f}(vneg{f}({args[2]}), {args[0]}, {args[1]})'
        if op == 'fma_ru':
            return f'vfma{f}({args[2]}, {args[0]}, {args[1]})'
        table = {
            'add_ru': f'vadd{f}({two})', 'add': f'vadd{f}({two})', 'sub_ru': f'vsub{f}({two})',
            'sub': f'vsub{f}({two})', 'mul_ru': f'vmul{f}({two})', 'max_nl': f'vmaxnm{f}({two})',
            'min_nl': f'vminnm{f}({two})', 'lt': f'vclt{f}({two})', 'le': f'vcle{f}({two})',
            'eq': f'vceq{f}({two})',
            'same': f'vceq{u}({self.as_u(args[0])}, {self.as_u(args[-1])})',
            'le0': f'vclez{s}(vreinterpret{self.q}_s{w}_f{w}({two}))',
            'lt0': f'vcltz{s}(vreinterpret{self.q}_s{w}_f{w}({two}))',
            'and': f'vand{u}({two})', 'or': f'vorr{u}({two})', 'not': f'detail::not_mask({two})',
            'neg': f'vneg{f}({two})', 'abs': f'vabs{f}({two})',
        }
        return table[op]

    def bits_op(self, op, value, mask):
        fn = {'and': f'vand{self.u}', 'andnot': f'vbic{self.u}', 'or': f'vorr{self.u}'}[op]
        return self.as_f(f'{fn}({self.as_u(value)}, {mask})')

    def blend(self, m, a, b):
        return f'vbsl{self.f}({m}, {a}, {b})'


class RegSpell:
    """The one-register form of a backend and a limb type: x86-64 SSE2 with FMA (__m128d; __m128, its
    lanes 2 and 3 +0 as in the one-limb family: every constant of two lanes, and no select by the bits
    of a mask whose lanes 2 and 3 may be set), or arm64 NEON (float64x2_t; float32x2_t)."""

    def __init__(self, backend, ctype='double'):
        self.backend = backend
        self.ctype = ctype
        self.t = TYPE[ctype]
        self.double = ctype == 'double'
        self.x86 = backend == 'SSE2'
        if self.x86:
            self.vec = self.mask = '__m128d' if self.double else '__m128'
            self.p = 'pd' if self.double else 'ps'
        else:
            self.neon = _Neon(ctype, self.double)
            self.vec, self.mask = self.neon.vec, self.neon.mask

    def set2(self, l0, l1):
        if self.x86:
            if not self.double:
                return '_mm_setzero_ps()' if l0 == l1 == '0.0f' else f'_mm_set_ps(0.0f, 0.0f, {l1}, {l0})'
            if l0 == l1:
                return '_mm_setzero_pd()' if l0 == '0.0' else f'_mm_set1_pd({l0})'
            return f'_mm_set_pd({l1}, {l0})'
        if l0 == l1:
            return self.neon.dup(l0)
        if not self.double:
            return f'vset_lane_f32({l1}, vdup_n_f32({l0}), 1)'
        return f'vcombine_f64(vdup_n_f64({l0}), vdup_n_f64({l1}))'

    def mask_const(self, b0, b1):
        if self.x86:
            if not self.double:
                return f'_mm_castsi128_ps(_mm_set_epi32(0, 0, {-1 if b1 else 0}, {-1 if b0 else 0}))'
            return f'_mm_castsi128_pd(_mm_set_epi64x({-1 if b1 else 0}, {-1 if b0 else 0}))'
        u = f'std::uint{self.t.bits}_t'
        w = lambda b: f'~{u}{{0}}' if b else f'{u}{{0}}'
        if b0 == b1:
            return self.neon.dup(w(b0), True)
        if not self.double:
            return f'vset_lane_u32({w(b1)}, vdup_n_u32({w(b0)}), 1)'
        return f'vcombine_u64(vcreate_u64({w(b0)}), vcreate_u64({w(b1)}))'

    def swap(self, r, mask):
        if self.x86:
            return f'_mm_shuffle_pd({r}, {r}, 1)' if self.double else f'_mm_shuffle_ps({r}, {r}, _MM_SHUFFLE(3, 2, 0, 1))'
        if not self.double:
            return f'vrev64_{"u" if mask else "f"}32({r})'
        return f'vextq_{"u" if mask else "f"}64({r}, {r}, 1)'

    def bcast(self, r, lane, mask):
        if self.x86:
            if not self.double:
                return f'_mm_shuffle_ps({r}, {r}, _MM_SHUFFLE(3, 2, {lane}, {lane}))'
            return f'_mm_unpack{"lo" if lane == 0 else "hi"}_pd({r}, {r})'
        if not self.double:
            return f'vdup_lane_{"u" if mask else "f"}32({r}, {lane})'
        return f'vdupq_laneq_{"u" if mask else "f"}64({r}, {lane})'

    def splat(self, s, mask):
        if mask:
            if self.x86:
                if not self.double:
                    return f'_mm_castsi128_ps(_mm_set_epi32(0, 0, -static_cast<int>({s}), -static_cast<int>({s})))'
                return f'_mm_castsi128_pd(_mm_set1_epi64x(-static_cast<long long>({s})))'
            u = f'std::uint{self.t.bits}_t'
            return self.neon.dup(f'{u}{{0}} - static_cast<{u}>({s})', True)
        if self.x86:
            return f'_mm_set1_pd({s})' if self.double else self.set2(s, s)
        return self.neon.dup(s)

    def make(self, s0, s1):
        if self.x86:
            return f'_mm_set_pd({s1}, {s0})' if self.double else f'_mm_set_ps(0.0f, 0.0f, {s1}, {s0})'
        if not self.double:
            return f'vset_lane_f32({s1}, vdup_n_f32({s0}), 1)'
        return f'vcombine_f64(vdup_n_f64({s0}), vdup_n_f64({s1}))'

    def lane_value(self, r, lane):
        if self.x86:
            if not self.double:
                return (f'_mm_cvtss_f32({r})' if lane == 0
                        else f'_mm_cvtss_f32(_mm_shuffle_ps({r}, {r}, _MM_SHUFFLE(1, 1, 1, 1)))')
            return f'_mm_cvtsd_f64({r})' if lane == 0 else f'_mm_cvtsd_f64(_mm_unpackhi_pd({r}, {r}))'
        return f'vgetq_lane_f64({r}, {lane})' if self.double else f'vget_lane_f32({r}, {lane})'

    def lane_mask(self, r, lane):
        if self.x86:
            return f'(_mm_movemask_{self.p}({r}) & {1 << lane}) != 0'
        return f'vgetq_lane_u64({r}, {lane}) != 0' if self.double else f'vget_lane_u32({r}, {lane}) != 0'

    def any(self, r):
        return f'detail::any_lane({r})'

    def all(self, r):
        return f'detail::all_lanes({r})'

    def sign(self, lanes):
        """The constant of two lanes whose bits are the sign bits of the lanes in `lanes` (0, 1)."""
        t = self.t
        return self.set2(t.nzero if 0 in lanes else t.zero, t.nzero if 1 in lanes else t.zero)

    def flip(self, r, lane):
        if self.x86:
            return f'_mm_xor_{self.p}({r}, {self.sign((lane,))})'
        return f'detail::flip{lane}({r})'

    def zero_clear(self, x, negated):
        """x + 0, or 0 - x (negated): x, or its negation, with a zero made +0."""
        if self.x86:
            p = self.p
            return f'_mm_sub_{p}(_mm_setzero_{p}(), {x})' if negated else f'_mm_add_{p}({x}, _mm_setzero_{p}())'
        return self.neon.zero_clear(x, negated)

    def flip_where(self, m, a, where):
        """a with its sign changed in the lanes where the mask m is set (where) or clear (not where)."""
        if self.x86:
            p = self.p
            sign = '_mm_set1_pd(-0.0)' if self.double else self.sign((0, 1))
            bits = f'_mm_and_{p}({m}, {sign})' if where else f'_mm_andnot_{p}({m}, {sign})'
            return f'_mm_xor_{p}({a}, {bits})'
        return self.neon.flip_where(m, a, where)

    def magnitude_test(self, x, c, negated):
        """not(lt(abs(x), c)) (negated) or lt(abs(x), c), c the largest number or +infinity."""
        if self.x86:
            p = self.p
            cmp = f'_mm_cmpnlt_{p}' if negated else f'_mm_cmplt_{p}'
            if self.double:
                return f'{cmp}(_mm_andnot_pd(_mm_set1_pd(-0.0), {x}), _mm_set1_pd({_literal(c, None)}))'
            k = _literal(c, None, 'float')
            return f'{cmp}(_mm_andnot_ps({self.sign((0, 1))}, {x}), {self.set2(k, k)})'
        return self.neon.magnitude_test(x, c, negated)

    def op(self, op, args, consts):
        """A pair line's operation on registers, operands materialized; consts: the constant
        operands' names (None for a register)."""
        if not self.x86:
            return self.neon.op(op, args, consts)
        two = ', '.join(args)
        p = self.p
        sign = '_mm_set1_pd(-0.0)' if self.double else self.sign((0, 1))
        table = {
            'add_ru': f'_mm_add_{p}({two})', 'add': f'_mm_add_{p}({two})',
            'sub_ru': f'_mm_sub_{p}({two})', 'sub': f'_mm_sub_{p}({two})',
            'mul_ru': f'_mm_mul_{p}({two})', 'max_nl': f'_mm_max_{p}({two})', 'min_nl': f'_mm_min_{p}({two})',
            'fma_ru': f'_mm_fmadd_{p}({two})', 'fms_ru': f'_mm_fmsub_{p}({two})',
            'unord': f'_mm_cmpunord_{p}({two})', 'lt': f'_mm_cmplt_{p}({two})', 'le': f'_mm_cmple_{p}({two})',
            'eq': f'_mm_cmpeq_{p}({two})', 'same': f'_mm_cmpeq_{p}({two})',
            'le0': f'_mm_cmple_{p}({two}, _mm_setzero_{p}())', 'lt0': f'_mm_cmplt_{p}({two}, _mm_setzero_{p}())',
            'and': f'_mm_and_{p}({two})', 'or': f'_mm_or_{p}({two})', 'not': f'detail::not_mask({two})',
            'neg': f'_mm_xor_{p}({two}, {sign})', 'abs': f'_mm_andnot_{p}({sign}, {two})',
        }
        return table[op]

    def bits_op(self, op, value, mask):
        if self.x86:
            p = self.p
            return {'and': f'_mm_and_{p}({mask}, {value})', 'andnot': f'_mm_andnot_{p}({mask}, {value})',
                    'or': f'_mm_or_{p}({value}, {mask})'}[op]
        return self.neon.bits_op(op, value, mask)

    def or_selects(self):
        """Whether a select whose first arm is a NaN may be the OR of its mask's bits: not on x86 for
        float, where lanes 2 and 3 of a mask may be set (a comparison of their zeros) and would make
        those of the result NaNs."""
        return not (self.x86 and not self.double)

    def blend(self, m, a, b):
        return f'detail::blend({m}, {a}, {b})' if self.x86 else self.neon.blend(m, a, b)


# ---------------------------------------------------------------------------------------------
# The function printers: the one-register form and the two-number form share the walk (emit);
# each says how a node, a branch's condition and the outputs print.

class _Printer:
    fuse = False
    joined = False

    def __init__(self, shape, cold_calls=False, ctype='double'):
        self.sh = shape
        self.k = shape.k
        self.family = shape.family
        self.counts = {}
        self.ctype = ctype
        self.t = TYPE[ctype]

    def count(self, op, n=1):
        self.counts[op] = self.counts.get(op, 0) + n

    def lit(self, name):
        return _literal(name, self.family, self.ctype)

    def vtype(self, kind):
        """The C++ type of a number (the limb type) or a mask (bool)."""
        return 'bool' if kind == ir.MASK else self.ctype


class _CondText:
    def cond_text(self, a, res, scope, lines, pad, tree, outer=None):
        """The condition a, the statements of tree spelled with && and || around their leaves."""
        a = res.follow(a)
        i = None if a.const else self.sh.def_node.get(a.name)
        if i in tree and tree[i].op in CONDITION_TESTS:
            st = tree[i]
            args = [self.scalar(res.follow(x), scope, lines, pad) for x in st.args]
            if st.op in ('lt', 'le'):      # in the order of the listing, as a test written by hand
                return f'({args[0]} {"<" if st.op == "lt" else "<="} {args[1]})'
            return f'({_scalar_spell(st.op, args, getattr(self, "bits", False))})'
        if i in tree:
            st = tree[i]
            e = (' && ' if st.op == 'and' else ' || ').join(
                self.cond_text(x, res, scope, lines, pad, tree, st.op) for x in st.args)
            return e if outer in (None, st.op) else f'({e})'
        return self.scalar(a, scope, lines, pad)


class RegPrinter(_CondText, _Printer):
    """The one-register form of one backend."""
    fuse = True

    def __init__(self, shape, backend, ctype='double'):
        super().__init__(shape, ctype=ctype)
        self.R = RegSpell(backend, ctype)
        self.bits = not self.R.x86

    def signature(self, inline):
        R, k = self.R, self.k
        ins, outs = [], []
        for g in _groups(k, 'input'):
            if g.name in k.pair_inputs:
                unused = not any(v in self.sh.used_inputs for v in g.limbs)
                ins.append(f'{"[[maybe_unused]] " if unused else ""}{R.vec} {g.name}')
            else:
                for v in g.limbs:
                    unused = v not in self.sh.used_inputs
                    ins.append(f'{"[[maybe_unused]] " if unused else ""}{self.vtype(g.kind)} {v}')
        for g in _groups(k, 'output'):
            if g.name in k.pair_outputs:
                outs.append(f'{R.vec}& {g.name}_out')
            else:
                for v in g.limbs:
                    outs.append(f'{self.vtype(g.kind)}& {v}_out')
        return f'{inline} void {k.name}({", ".join(ins + outs)}) noexcept {{'

    def prologue(self, scope, pad):
        sh, k, lines = self.sh, self.k, []
        for g in _groups(k, 'input'):
            scope.name(g.name) if g.name in k.pair_inputs else [scope.name(v) for v in g.limbs]
        for g in _groups(k, 'output'):
            if g.name in k.pair_outputs:
                scope.name(f'{g.name}_out')
            else:
                for v in g.limbs:
                    scope.name(f'{v}_out')
        for g in _groups(k, 'input'):
            if g.kind == ir.MASK:
                continue
            if g.name in k.pair_inputs:
                if not any(v in sh.used_inputs for v in g.limbs):
                    continue
                pin = sh.rounds and g.name == sh.first
                lines.append(f'{pad}KAIRN_DETAIL_UPWARD_{"PIN" if pin else "BARRIER"}({g.name});')
            else:
                for v in g.limbs:
                    if v in sh.used_inputs:
                        lines.append(f'{pad}KAIRN_DETAIL_UPWARD_BARRIER({v});')
        return lines

    # operands
    def materialize(self, form, mask, scope, lines, pad):
        R, sh = self.R, self.sh
        kind = form[0]
        if kind == 'reg':
            return sh.reg[form[1]]
        key = ('derived',) + tuple(str(x) for x in form) + (mask,)
        got = scope.get_derived(key)
        if got is not None:
            return got
        if kind == 'swap':
            r = sh.reg[form[1]]
            name, text = f'{r}_swap', R.swap(r, mask)
        elif kind == 'bcast':
            r = sh.reg[form[1]]
            name, text = f'{r}_lane{form[2]}', R.bcast(r, form[2], mask)
        elif kind == 'const':
            c0, c1 = form[1], form[2]
            if mask:
                if not {c0, c1} <= {'#true', '#false'}:
                    raise PrintError(f'kernel {self.k.name}: a mask of two constants {c0}, {c1}')
                name = f'mask_{c0[1]}{c1[1]}_k'
                text = R.mask_const(c0 == '#true', c1 == '#true')
            else:
                label = {'0': 'zero', 'inf': 'inf', 'nan': 'nan', ir.MAX: 'max'}
                tidy = lambda c: label.get(c, ''.join(ch if ch.isalnum() else '_' for ch in c))
                name = f'{tidy(c0)}_{tidy(c1)}_k'
                text = R.set2(self.lit(c0), self.lit(c1))
        elif kind == 'splat' and mask and form[1].name in sh.lane_test:
            op, rkey, lane = sh.lane_test[form[1].name]
            tkey = ('derived', 'lane_test', op, str(rkey))
            treg = scope.get_derived(tkey)
            if treg is None:
                treg = scope.name(f'{sh.reg[rkey]}_{op}')
                lines.append(f'{pad}const {R.mask} {treg} = {R.op(op, [sh.reg[rkey]], [None])};')
                scope.derived[tkey] = treg
            name, text = f'{form[1].name}_splat', R.bcast(treg, lane, True)
        elif kind == 'splat':
            s = form[1]
            name, text = f'{s.name}_splat', R.splat(self.scalar(s, scope, lines, pad), mask)
        else:
            a, b = form[1], form[2]
            if mask:
                raise PrintError(f'kernel {self.k.name}: a mask made of two scalar masks (rule P5)')
            na = a.name if not a.const else 'k' + ''.join(ch if ch.isalnum() else '_' for ch in a.name)
            nb = b.name if not b.const else 'k' + ''.join(ch if ch.isalnum() else '_' for ch in b.name)
            name = f'{na}_{nb}_make'
            text = R.make(self.scalar(a, scope, lines, pad), self.scalar(b, scope, lines, pad))
        lines.append(f'{pad}const {R.mask if mask else R.vec} {scope.name(name)} = {text};')
        scope.derived[key] = name
        return name

    def scalar(self, a, scope, lines, pad):
        """A scalar operand: a literal, a number, or a lane of a register read as a number; a lane test
        that only masks were to read, computed here when a branch or a statement reads it."""
        if a.const:
            return self.lit(a.name)
        v = a.name
        if v in self.sh.lane_test and not scope.has('extracted', v):
            st = self.sh.nodes[self.sh.def_node[v]].stmts[0]
            arg = self.scalar(st.args[0], scope, lines, pad)
            lines.append(f'{pad}const bool {scope.name(v)} = {_scalar_spell(st.op, [arg], self.bits, self.ctype)};')
            scope.extracted.add(v)
            return v
        if v in self.sh.lane and not scope.has('extracted', v):
            key, lane = self.sh.lane[v]
            r = self.sh.reg[key]
            if self.sh.kind.get(v) == ir.MASK:
                lines.append(f'{pad}const bool {scope.name(v)} = {self.R.lane_mask(r, lane)};')
            else:
                lines.append(f'{pad}const {self.ctype} {scope.name(v)} = {self.R.lane_value(r, lane)};')
            scope.extracted.add(v)
        return v

    def cond(self, v, res, scope, pad, tree=None):
        lines = []
        if tree:
            return lines, self.cond_text(ir.Operand(v), res, scope, lines, pad, tree)
        return lines, self.scalar(ir.Operand(v), scope, lines, pad)

    def node(self, n, res, scope, pad, cold):
        if n.kind == 'call':
            return self.call(n, res, scope, pad, cold)
        if n.kind == 'scalar':
            return self.scalar_node(n.stmts[0], res, scope, pad)
        return self.pair(n, res, scope, pad)

    def _anyall(self, st, res):
        """any or all of the two lanes of one mask register: or, and of its lanes 0 and 1."""
        if st.op not in ('and', 'or'):
            return None
        a, b = (res.follow(x) for x in st.args)
        if a.const or b.const or a.name not in self.sh.lane or b.name not in self.sh.lane:
            return None
        (ka, la), (kb, lb) = self.sh.lane[a.name], self.sh.lane[b.name]
        if ka != kb or {la, lb} != {0, 1}:
            return None
        r = self.sh.reg[ka]
        return self.R.any(r) if st.op == 'or' else self.R.all(r)

    def scalar_node(self, st, res, scope, pad):
        sh, lines = self.sh, []
        d = st.dsts[0]
        if d in sh.lane_test:
            return lines        # computed in a register where a mask reads it, as a number where one does
        vtype = self.vtype(sh.kind[d])
        if d in sh.flip:
            m, a, where, _ = sh.flip[d]
            m, a = (self.scalar(res.follow(x), scope, lines, pad) for x in (m, a))
            text = f'{m} ? -{a} : {a}' if where else f'{m} ? {a} : -{a}'
        elif d in sh.zclear:
            x, negated, _, _ = sh.zclear[d]
            x = self.scalar(res.follow(x), scope, lines, pad)
            text = f'{self.t.zero} - {x}' if negated else f'{x} + {self.t.zero}'
            self.count('zero_clear')
        elif d in sh.fused:
            x, c, negated = sh.fused[d]
            text = _scalar_spell('abs', [self.scalar(res.follow(x), scope, lines, pad)], self.bits, self.ctype)
            text = f'!({text} < {self.lit(c)})' if negated else f'{text} < {self.lit(c)}'
        else:
            text = self._anyall(st, res)
            if text is None:
                args = [self.scalar(res.follow(a), scope, lines, pad) for a in st.args]
                text = _scalar_spell(st.op, args, self.bits, self.ctype)
                self.count(st.op)
        if d in sh.signed or d in sh.u8:
            lines += [f'{pad}{vtype} {scope.name(d)} = {text};', f'{pad}KAIRN_DETAIL_UPWARD_BARRIER({d});']
        else:
            lines.append(f'{pad}const {vtype} {scope.name(d)} = {text};')
        scope.extracted.add(d)
        return lines

    def pair(self, n, res, scope, pad):
        R, sh, lines = self.R, self.sh, []
        s0, s1 = n.stmts
        r = sh.reg[n.key]
        mask = sh.kind[s0.dsts[0]] == ir.MASK
        forms = [sh.operand(res.follow(a), res.follow(b)) for a, b in zip(s0.args, s1.args)]
        in_kinds = ir.OPS[s0.op][0] if s0.op == s1.op else (ir.LIMB,)
        if s0.dsts[0] in sh.flip:
            (m0, a0, where, _), (m1, a1, _, _) = sh.flip[s0.dsts[0]], sh.flip[s1.dsts[0]]
            mf = sh.operand(res.follow(m0), res.follow(m1))
            af = sh.operand(res.follow(a0), res.follow(a1))
            text = R.flip_where(self.materialize(mf, True, scope, lines, pad),
                                self.materialize(af, False, scope, lines, pad), where)
            self.count('flip')
        elif s0.dsts[0] in sh.zclear:
            (x0, negated, _, _), (x1, _, _, _) = sh.zclear[s0.dsts[0]], sh.zclear[s1.dsts[0]]
            xf = sh.operand(res.follow(x0), res.follow(x1))
            text = R.zero_clear(self.materialize(xf, False, scope, lines, pad), negated)
            self.count('zero_clear')
        elif s0.dsts[0] in sh.fused:
            x, c, negated = sh.fused[s0.dsts[0]]
            x1 = sh.fused[s1.dsts[0]][0]
            xf = sh.operand(res.follow(x), res.follow(x1))
            text = R.magnitude_test(self.materialize(xf, False, scope, lines, pad), c, negated)
            self.count('magnitude_test')
        elif s0.op != s1.op:
            if {s0.op, s1.op} != {'neg', 'copy'}:
                raise PrintError(f'kernel {self.k.name}: line {s0.line} mixes {s0.op} and {s1.op} (rule P1)')
            text = R.flip(self.materialize(forms[0], False, scope, lines, pad), 0 if s0.op == 'neg' else 1)
        elif s0.op == 'copy':
            text = self.materialize(forms[0], False, scope, lines, pad)
        elif s0.op == 'select':
            m = self.materialize(forms[0], True, scope, lines, pad)
            arm_a, arm_b = forms[1], forms[2]
            if arm_a[0] == 'const' and arm_a[1:] == (ir.ZERO, ir.ZERO):
                text = R.bits_op('andnot', self.materialize(arm_b, False, scope, lines, pad), m)
            elif arm_b[0] == 'const' and arm_b[1:] == (ir.ZERO, ir.ZERO):
                text = R.bits_op('and', self.materialize(arm_a, False, scope, lines, pad), m)
            elif arm_a[0] == 'const' and arm_a[1:] == ('nan', 'nan') and R.or_selects():
                text = R.bits_op('or', self.materialize(arm_b, False, scope, lines, pad), m)
            else:
                text = R.blend(m, self.materialize(arm_a, False, scope, lines, pad),
                               self.materialize(arm_b, False, scope, lines, pad))
        elif s0.op in ('lt', 'le', 'eq') and all(f[0] == 'const' for f in forms):
            # a comparison of constants: a constant mask
            text = R.mask_const(*(_fold(st) for st in (s0, s1)))
        else:
            consts = [f[1] if f[0] == 'const' and f[1] == f[2] else None for f in forms]
            if not R.x86 and s0.op == 'eq' and consts[1] == 'inf':
                args = [self.materialize(forms[0], False, scope, lines, pad), None]    # a test of bits
            else:
                args = [self.materialize(f, kind == ir.MASK, scope, lines, pad) for f, kind in zip(forms, in_kinds)]
            text = R.op(s0.op, args, consts)
            self.count(s0.op)
        vtype = R.mask if mask else R.vec
        barrier = set(n.dsts) & (sh.signed | sh.u8)
        if barrier:
            lines += [f'{pad}{vtype} {scope.name(r)} = {text};', f'{pad}KAIRN_DETAIL_UPWARD_BARRIER({r});']
        else:
            lines.append(f'{pad}const {vtype} {scope.name(r)} = {text};')
        return lines

    def call(self, n, res, scope, pad, cold):
        R, sh, lines = self.R, self.sh, []
        st = n.stmts[0]
        callee, given = sh.call_args(st)
        args = []
        for g in _groups(callee, 'input'):
            if g.name in callee.pair_inputs:
                u, v = callee.pair_inputs[g.name]
                form = sh.operand(res.follow(given[u]), res.follow(given[v]))
                args.append(self.materialize(form, False, scope, lines, pad))
            else:
                for v in g.limbs:
                    args.append(self.scalar(res.follow(given[v]), scope, lines, pad))
        outs = dict(zip(callee.output_limbs, st.dsts))
        for g in _groups(callee, 'output'):
            if g.name in callee.pair_outputs:
                r = sh.reg[n.keys[g.name]]
                lines.append(f'{pad}{R.vec} {scope.name(r)};')
                args.append(r)
            else:
                for v in g.limbs:
                    lines.append(f'{pad}{self.vtype(g.kind)} {scope.name(outs[v])};')
                    scope.extracted.add(outs[v])
                    args.append(outs[v])
        self.count('call:' + callee.name + (':cold' if cold else ''))
        lines.append(f'{pad}{callee.name}{"_cold" if cold else ""}({", ".join(args)});')
        return lines

    def outputs(self, targets, res, scope, pad, trees=None):
        R, k, lines = self.R, self.k, []
        t = dict(zip(k.output_limbs, targets))
        for g in _groups(k, 'output'):
            if g.name in k.pair_outputs:
                u, v = k.pair_outputs[g.name]
                form = self.sh.operand(res.follow(t[u]), res.follow(t[v]))
                expr = self.materialize(form, False, scope, lines, pad)
                if self.joined:
                    lines.append(f'{pad}{g.name}_o = {expr};')
                else:
                    lines += [f'{pad}{R.vec} {scope.name(g.name + "_o")} = {expr};',
                              f'{pad}KAIRN_DETAIL_UPWARD_BARRIER({g.name}_o);', f'{pad}{g.name}_out = {g.name}_o;']
            else:
                for v in g.limbs:
                    if trees and v in trees:
                        expr = self.cond_text(res.follow(t[v]), res, scope, lines, pad, trees[v])
                    else:
                        expr = self.scalar(res.follow(t[v]), scope, lines, pad)
                    if g.kind == ir.MASK:
                        lines.append(f'{pad}{v}_out = {expr};')
                    elif self.joined:
                        lines.append(f'{pad}{v}_o = {expr};')
                    else:
                        lines += [f'{pad}{self.ctype} {scope.name(v + "_o")} = {expr};',
                                  f'{pad}KAIRN_DETAIL_UPWARD_BARRIER({v}_o);', f'{pad}{v}_out = {v}_o;']
        return lines

    def declare_outputs(self, scope, pad):
        lines = []
        for g in _groups(self.k, 'output'):
            if g.name in self.k.pair_outputs:
                lines.append(f'{pad}{self.R.vec} {scope.name(g.name + "_o")}{{}};')
            elif g.kind != ir.MASK:
                lines += [f'{pad}{self.ctype} {scope.name(v + "_o")}{{}};' for v in g.limbs]
        return lines

    def store_outputs(self, pad):
        lines = []
        for g in _groups(self.k, 'output'):
            if g.name in self.k.pair_outputs:
                lines += [f'{pad}KAIRN_DETAIL_UPWARD_BARRIER({g.name}_o);', f'{pad}{g.name}_out = {g.name}_o;']
            elif g.kind != ir.MASK:
                for v in g.limbs:
                    lines += [f'{pad}KAIRN_DETAIL_UPWARD_BARRIER({v}_o);', f'{pad}{v}_out = {v}_o;']
        return lines


class NumPrinter(_CondText, _Printer):
    """The two-number form: a pair a numbers<T> {u, n}, T the limb type, every statement scalar."""

    def signature(self, inline):
        k = self.k
        ins, outs = [], []
        for g in _groups(k, 'input'):
            if g.name in k.pair_inputs:
                unused = not any(v in self.sh.used_inputs for v in g.limbs)
                ins.append(f'{"[[maybe_unused]] " if unused else ""}numbers<{self.ctype}> {g.name}')
            else:
                for v in g.limbs:
                    unused = v not in self.sh.used_inputs
                    ins.append(f'{"[[maybe_unused]] " if unused else ""}{self.vtype(g.kind)} {v}')
        for g in _groups(k, 'output'):
            if g.name in k.pair_outputs:
                outs.append(f'numbers<{self.ctype}>& {g.name}_out')
            else:
                for v in g.limbs:
                    outs.append(f'{self.vtype(g.kind)}& {v}_out')
        return f'{inline} void {k.name}({", ".join(ins + outs)}) noexcept {{'

    def prologue(self, scope, pad):
        sh, k, lines = self.sh, self.k, []
        for g in _groups(k, 'input'):
            scope.name(g.name) if g.name in k.pair_inputs else [scope.name(v) for v in g.limbs]
        for g in _groups(k, 'output'):
            if g.name in k.pair_outputs:
                scope.name(f'{g.name}_out')
            else:
                for v in g.limbs:
                    scope.name(f'{v}_out')
        for g in _groups(k, 'input'):
            if g.kind == ir.MASK:
                continue
            pin = sh.rounds and g.name == sh.first
            if g.name in k.pair_inputs:
                for v, fld in zip(g.limbs, ('u', 'n')):
                    if v in sh.used_inputs:
                        lines += [f'{pad}{self.ctype} {scope.name(v)} = {g.name}.{fld};',
                                  f'{pad}KAIRN_DETAIL_UPWARD_{"PIN" if pin else "BARRIER"}({v});']
                        scope.extracted.add(v)
            else:
                for v in g.limbs:
                    if v in sh.used_inputs:
                        lines.append(f'{pad}KAIRN_DETAIL_UPWARD_BARRIER({v});')
                    scope.extracted.add(v)
        return lines

    def scalar(self, a, scope, lines, pad):
        if a.const:
            return self.lit(a.name)
        v = a.name
        if v in self.sh.lane and not scope.has('extracted', v):
            key, lane = self.sh.lane[v]
            lines.append(f'{pad}const {self.vtype(self.sh.kind[v])} {scope.name(v)} = '
                         f'{self.sh.reg[key]}.{"un"[lane]};')
            scope.extracted.add(v)
        return v

    def cond(self, v, res, scope, pad, tree=None):
        lines = []
        if tree:
            return lines, self.cond_text(ir.Operand(v), res, scope, lines, pad, tree)
        return lines, self.scalar(ir.Operand(v), scope, lines, pad)

    def node(self, n, res, scope, pad, cold):
        if n.kind == 'call':
            return self.call(n, res, scope, pad, cold)
        lines = []
        for st in n.stmts:
            a = res.follow(ir.Operand(st.dsts[0]))
            if a.const or a.name != st.dsts[0]:
                continue        # resolved away (a lane of a select pair line whose mask is known)
            lines += self.statement(st, res, scope, pad)
        return lines

    def statement(self, st, res, scope, pad):
        sh, lines = self.sh, []
        d = st.dsts[0]
        vtype = self.vtype(sh.kind[d])
        args = [self.scalar(res.follow(a), scope, lines, pad) for a in st.args]
        text = _scalar_spell(st.op, args, False, self.ctype)
        self.count(st.op)
        if d in sh.signed or d in sh.u8:
            lines += [f'{pad}{vtype} {scope.name(d)} = {text};', f'{pad}KAIRN_DETAIL_UPWARD_BARRIER({d});']
        else:
            lines.append(f'{pad}const {vtype} {scope.name(d)} = {text};')
        scope.extracted.add(d)
        return lines

    def call(self, n, res, scope, pad, cold):
        sh, lines = self.sh, []
        st = n.stmts[0]
        callee, given = sh.call_args(st)
        args = []
        for g in _groups(callee, 'input'):
            if g.name in callee.pair_inputs:
                u, v = callee.pair_inputs[g.name]
                a, b = (self.scalar(res.follow(given[x]), scope, lines, pad) for x in (u, v))
                args.append(f'numbers<{self.ctype}>{{{a}, {b}}}')
            else:
                for v in g.limbs:
                    args.append(self.scalar(res.follow(given[v]), scope, lines, pad))
        outs = dict(zip(callee.output_limbs, st.dsts))
        for g in _groups(callee, 'output'):
            if g.name in callee.pair_outputs:
                r = sh.reg[n.keys[g.name]]
                lines.append(f'{pad}numbers<{self.ctype}> {scope.name(r)};')
                args.append(r)
            else:
                for v in g.limbs:
                    lines.append(f'{pad}{self.vtype(g.kind)} {scope.name(outs[v])};')
                    scope.extracted.add(outs[v])
                    args.append(outs[v])
        self.count('call:' + callee.name + (':cold' if cold else ''))
        lines.append(f'{pad}{callee.name}{"_cold" if cold else ""}({", ".join(args)});')
        return lines

    def outputs(self, targets, res, scope, pad, trees=None):
        k, lines = self.k, []
        t = dict(zip(k.output_limbs, targets))
        for g in _groups(k, 'output'):
            if g.kind == ir.MASK:
                for v in g.limbs:
                    lines.append(f'{pad}{v}_out = {self.scalar(res.follow(t[v]), scope, lines, pad)};')
                continue
            names = []
            for v in g.limbs:
                expr = self.scalar(res.follow(t[v]), scope, lines, pad)
                if self.joined:
                    lines.append(f'{pad}{v}_o = {expr};')
                    continue
                lines += [f'{pad}{self.ctype} {scope.name(v + "_o")} = {expr};', f'{pad}KAIRN_DETAIL_UPWARD_BARRIER({v}_o);']
                names.append(f'{v}_o')
            if self.joined:
                continue
            if g.name in k.pair_outputs:
                lines.append(f'{pad}{g.name}_out = numbers<{self.ctype}>{{{names[0]}, {names[1]}}};')
            else:
                lines += [f'{pad}{v}_out = {v}_o;' for v in g.limbs]
        return lines

    def declare_outputs(self, scope, pad):
        return [f'{pad}{self.ctype} {scope.name(v + "_o")}{{}};'
                for g in _groups(self.k, 'output') if g.kind != ir.MASK for v in g.limbs]

    def store_outputs(self, pad):
        lines = []
        for g in _groups(self.k, 'output'):
            if g.kind == ir.MASK:
                continue
            lines += [f'{pad}KAIRN_DETAIL_UPWARD_BARRIER({v}_o);' for v in g.limbs]
            if g.name in self.k.pair_outputs:
                u, n = g.limbs
                lines.append(f'{pad}{g.name}_out = numbers<{self.ctype}>{{{u}_o, {n}_o}};')
            else:
                lines += [f'{pad}{v}_out = {v}_o;' for v in g.limbs]
        return lines


@dataclass
class Options:
    split: bool = False      # case splits
    fixups: bool = False     # fix-ups behind a branch


def cond_tree(sh, res, v, P):
    """The statements and, or of scalar masks that the condition v of a case split is made of: v,
    and those of its operands that v alone reads, recursively ({node index: statement}); and the
    other operands, the leaves. The condition is printed as one expression with && and ||, as a
    hand-written test of several conditions is (the compiler may then test them by branches)."""
    tree, leaves = {}, []

    def walk(a, root):
        a = res.follow(a)
        i = None if a.const else sh.def_node.get(a.name)
        if i is not None and sh.nodes[i].kind == 'scalar':
            st = sh.nodes[i].stmts[0]
            alone = len(sh.uses.get(a.name, ())) == 1 and a.name not in sh.k.output_limbs
            anyall = getattr(P, '_anyall', None)
            if st.op in ('and', 'or') and (root or alone) and not (anyall and anyall(st, res)):
                tree[i] = st
                for x in st.args:
                    walk(x, False)
                return
            # A comparison that only the condition reads: written in it, where the test reaches it.
            plain = a.name not in sh.fused and a.name not in sh.flip and a.name not in sh.zclear and \
                a.name not in sh.lane_test and a.name not in sh.signed and a.name not in sh.u8
            if st.op in CONDITION_TESTS and not root and alone and plain and tree:
                tree[i] = st
                leaves.extend(res.follow(x) for x in st.args)
                return
        leaves.append(a)

    walk(ir.Operand(v), True)
    return tree, leaves


def emit(sh, P, targets, given, scope, pad, opts, cold, planner):
    """The lines of one block: the outputs computed from targets under the masks given, with its
    case splits and fix-ups."""
    res = Resolution(sh, given)
    lines = []
    if opts.split and _triggers(sh, res, targets, P.fuse):
        v = planner.choice(given)
        if v is not None:
            tree, leaves = cond_tree(sh, res, v, P)
            for i in needed(sh, res, leaves, scope.all_done(), P.fuse):
                lines += P.node(sh.nodes[i], res, scope, pad, cold)
                scope.done.add(i)
            scope.done.update(tree)
            pre, cond = P.cond(v, res, scope, pad, tree)
            lines += pre
            lines.append(f'{pad}if ({cond}) {{')
            lines += emit(sh, P, targets, {**res.known, v: True}, scope.child(), pad + '    ', opts, cold, planner)
            lines.append(f'{pad}}} else {{')
            lines += emit(sh, P, targets, {**res.known, v: False}, scope.child(), pad + '    ', opts, cold, planner)
            lines.append(f'{pad}}}')
            return lines
    fix = fixup(sh, res, targets, sh.family) if opts.fixups else None
    if fix is not None:
        m, first, second = fix
        done = scope.all_done()
        for i in needed(sh, res, [ir.Operand(m)], done, P.fuse):
            lines += P.node(sh.nodes[i], res, scope, pad, cold)
            scope.done.add(i)
        done = scope.all_done()
        calls = [any(sh.nodes[i].kind == 'call' for i in needed(sh, res, arms, done, P.fuse))
                 for arms in (first, second)]
        if calls[0] != calls[1]:
            # The fast path (the arm that calls no kernel) computed before the branch, as far as it
            # does not read a call's result: the branch then only chooses the outputs, or takes the
            # slow path, and no mask of the fast path crosses it.
            fast = second if calls[0] else first
            for i in needed(sh, res, fast, done, P.fuse):
                if i not in sh.after_call:
                    lines += P.node(sh.nodes[i], res, scope, pad, cold)
                    scope.done.add(i)
        pre, cond = P.cond(m, res, scope, pad)
        lines += pre
        attr = ''
        if calls[0] != calls[1]:
            attr = ' [[unlikely]]' if calls[0] else ' [[likely]]'
        lines.append(f'{pad}if ({cond}){attr} {{')
        lines += emit(sh, P, first, dict(res.known), scope.child(), pad + '    ', opts, cold or calls[0] and not calls[1],
                      planner)
        lines.append(f'{pad}}} else {{')
        lines += emit(sh, P, second, dict(res.known), scope.child(), pad + '    ', opts,
                      cold or calls[1] and not calls[0], planner)
        lines.append(f'{pad}}}')
        return lines
    # A mask output made of and, or and tests (upward_zero_2): one C++ condition, as the header's
    # predicates are written (the compiler may then test by a branch, as for a hand-written one).
    trees, leaves = {}, []
    for v, t in zip(sh.k.output_limbs, targets):
        a = res.follow(t)
        if sh.kind[v] == ir.MASK and not a.const and P.fuse:
            tree, more = cond_tree(sh, res, a.name, P)
            if tree:
                trees[v] = tree
                leaves += more
                scope.done.update(tree)
    for i in needed(sh, res, list(targets) + leaves, scope.all_done(), P.fuse):
        lines += P.node(sh.nodes[i], res, scope, pad, cold)
        scope.done.add(i)
    lines += P.outputs(targets, res, scope, pad, trees)
    return lines


def function(k, family, P, inline, opts):
    """One kernel in the form of printer P (a RegPrinter or a NumPrinter)."""
    sh = P.sh
    scope = Scope()
    lines = [P.signature(inline)]
    lines += P.prologue(scope, '    ')
    targets = [ir.Operand(v) for v in k.output_limbs]
    planner = Planner(sh, targets, P.fuse)
    # With branches, every arm assigns the outputs, and their barriers and stores follow the
    # branches once (the arms then end at one join, as hand-written returns do).
    P.joined = opts.split or opts.fixups
    if P.joined:
        lines += P.declare_outputs(scope, '    ')
    lines += emit(sh, P, targets, {}, scope, '    ', opts, False, planner)
    if P.joined:
        lines += P.store_outputs('    ')
    if sh.exact:
        lines = [line for line in lines if not BARRIER_LINE.match(line)]
    elif sh.bare_outputs:
        outs = {f'{g.name}_o' for g in _groups(k, 'output')} | {f'{v}_o' for v in k.output_limbs}
        lines = [line for line in lines if not ((m := BARRIER_LINE.match(line)) and m.group(2) in outs)]
    return lines + ['}']


def options_of(k):
    on = k.name in BRANCHED
    return Options(split=on, fixups=on)


def register_function(k, family, backend, inline='KAIRN_GEN_FORCEINLINE', opts=None, ctype='double'):
    P = RegPrinter(Shape(k, family), backend, ctype)
    return function(k, family, P, inline, opts or options_of(k)), P.counts


def numbers_function(k, family, inline='KAIRN_GEN_FORCEINLINE', opts=None, ctype='double'):
    P = NumPrinter(Shape(k, family), ctype=ctype)
    return function(k, family, P, inline, opts or options_of(k)), P.counts


# ---------------------------------------------------------------------------------------------
# The array forms: every statement a register of W lanes, the pairing ignored.

class PackedSpell:
    """The array form's registers of W lanes of a limb type: AVX2 (__m256d, W = 4; __m256, W = 8) or
    NEON (float64x2_t, W = 2; float32x4_t, W = 4)."""

    def __init__(self, backend, ctype='double'):
        self.backend = backend
        self.ctype = ctype
        self.t = TYPE[ctype]
        self.double = ctype == 'double'
        self.avx = backend == 'AVX2'
        if self.avx:
            self.vec = self.mask = '__m256d' if self.double else '__m256'
            self.p = 'pd' if self.double else 'ps'
            self.w = 256 // self.t.bits
        else:
            self.neon = _Neon(ctype, True)
            self.vec, self.mask, self.w = self.neon.vec, self.neon.mask, 128 // self.t.bits

    def set1(self, c):
        if self.avx:
            return f'_mm256_setzero_{self.p}()' if c == self.t.zero else f'_mm256_set1_{self.p}({c})'
        return self.neon.dup(c)

    def load(self, p):
        return f'_mm256_loadu_{self.p}({p})' if self.avx else f'vld1q_f{self.t.bits}({p})'

    def store(self, p, v):
        return f'_mm256_storeu_{self.p}({p}, {v})' if self.avx else f'vst1q_f{self.t.bits}({p}, {v})'

    def all(self, m):
        return f'detail::all_lanes({m})'

    def flip_where(self, m, a, where):
        if self.avx:
            p = self.p
            sign = f'_mm256_set1_{p}({self.t.nzero})'
            bits = f'_mm256_and_{p}({m}, {sign})' if where else f'_mm256_andnot_{p}({m}, {sign})'
            return f'_mm256_xor_{p}({a}, {bits})'
        return self.neon.flip_where(m, a, where)

    def zero_clear(self, x, negated):
        if self.avx:
            p = self.p
            return f'_mm256_sub_{p}(_mm256_setzero_{p}(), {x})' if negated else f'_mm256_add_{p}({x}, _mm256_setzero_{p}())'
        return self.neon.zero_clear(x, negated)

    def magnitude_test(self, x, c, negated):
        if self.avx:
            p = self.p
            pred = '_CMP_NLT_UQ' if negated else '_CMP_LT_OQ'
            return (f'_mm256_cmp_{p}(_mm256_andnot_{p}(_mm256_set1_{p}({self.t.nzero}), {x}), '
                    f'_mm256_set1_{p}({_literal(c, None, self.ctype)}), {pred})')
        return self.neon.magnitude_test(x, c, negated)

    def op(self, op, args, consts):
        a = args
        if self.avx:
            p, nz = self.p, self.t.nzero
            cmp = lambda q: f'_mm256_cmp_{p}({a[0]}, {a[1]}, {q})'
            table = {
                'add_ru': f'_mm256_add_{p}({a[0]}, {a[-1]})', 'sub_ru': f'_mm256_sub_{p}({a[0]}, {a[-1]})',
                'mul_ru': f'_mm256_mul_{p}({a[0]}, {a[-1]})', 'max_nl': f'_mm256_max_{p}({a[0]}, {a[-1]})',
                'min_nl': f'_mm256_min_{p}({a[0]}, {a[-1]})',
                'neg': f'_mm256_xor_{p}({a[0]}, _mm256_set1_{p}({nz}))',
                'abs': f'_mm256_andnot_{p}(_mm256_set1_{p}({nz}), {a[0]})',
                'and': f'_mm256_and_{p}({a[0]}, {a[-1]})', 'or': f'_mm256_or_{p}({a[0]}, {a[-1]})',
                'not': f'detail::not_mask({a[0]})', 'copy': a[0],
                'le0': f'_mm256_cmp_{p}({a[0]}, _mm256_setzero_{p}(), _CMP_LE_OQ)',
                'lt0': f'_mm256_cmp_{p}({a[0]}, _mm256_setzero_{p}(), _CMP_LT_OQ)',
            }
            if op in ('fma_ru', 'fms_ru'):
                return f'_mm256_{"fmadd" if op == "fma_ru" else "fmsub"}_{p}({a[0]}, {a[1]}, {a[2]})'
            if op == 'select':
                return f'_mm256_blendv_{p}({a[2]}, {a[1]}, {a[0]})'
            if op in ('lt', 'le', 'eq', 'same', 'unord'):
                return cmp({'lt': '_CMP_LT_OQ', 'le': '_CMP_LE_OQ', 'eq': '_CMP_EQ_OQ', 'same': '_CMP_EQ_OQ',
                            'unord': '_CMP_UNORD_Q'}[op])
            return table[op]
        if op == 'select':
            return self.neon.blend(a[0], a[1], a[2])
        if op == 'copy':
            return a[0]
        return self.neon.op(op, args, consts)


class PackedPrinter:
    def __init__(self, shape, backend, ctype='double'):
        self.sh, self.k, self.family = shape, shape.k, shape.family
        self.ctype = ctype
        self.P = PackedSpell(backend, ctype)
        self.counts = {}

    def operand(self, a, scope, lines, pad):
        if not a.const:
            return a.name
        key = ('const', a.name)
        got = scope.get_derived(key)
        if got is not None:
            return got
        c = _literal(a.name, self.family, self.ctype)
        name = scope.name(f'k_{"".join(ch if ch.isalnum() else "_" for ch in a.name)}')
        lines.append(f'{pad}const {self.P.vec} {name} = {self.P.set1(c)};')
        scope.derived[key] = name
        return name

    def statement(self, st, scope, pad):
        sh, P, lines = self.sh, self.P, []
        d = st.dsts[0]
        if d in sh.fused:
            x, c, negated = sh.fused[d]
            text = P.magnitude_test(self.operand(x, scope, lines, pad), c, negated)
        elif d in sh.flip:
            m, a, where, _ = sh.flip[d]
            text = P.flip_where(self.operand(m, scope, lines, pad), self.operand(a, scope, lines, pad), where)
        elif d in sh.zclear:
            x, negated, _, _ = sh.zclear[d]
            text = P.zero_clear(self.operand(x, scope, lines, pad), negated)
        else:
            consts = [a.name if a.const else None for a in st.args]
            bits = not P.avx and st.op == 'eq' and consts[1] == 'inf'      # a test of bits: no register of inf
            args = [self.operand(a, scope, lines, pad) if not (bits and i == 1) else None
                    for i, a in enumerate(st.args)]
            text = P.op(st.op, args, consts)
            self.counts[st.op] = self.counts.get(st.op, 0) + 1
        vtype = P.mask if sh.kind[d] == ir.MASK else P.vec
        if d in sh.signed or d in sh.u8:
            lines += [f'{pad}{vtype} {scope.name(d)} = {text};', f'{pad}KAIRN_DETAIL_UPWARD_BARRIER({d});']
        else:
            lines.append(f'{pad}const {vtype} {scope.name(d)} = {text};')
        return lines


def _array_parameters(k, ctype='double'):
    ins = []
    for g in _groups(k, 'input'):
        if g.name in k.pair_inputs:
            ins += [f'const {ctype}* {v}_in' for v in g.limbs]
        else:
            ins += [f'{ctype} {v}' for v in g.limbs]
    outs = [f'{ctype}* {v}_out' for v in k.output_limbs]
    return ins + outs + ['std::size_t n']


def _element_loop(k, start, end, pad, ctype='double'):
    """The one-register form on the elements from start to end (the index i_ or j_)."""
    args = []
    for g in _groups(k, 'input'):
        if g.name in k.pair_inputs:
            u, n = g.limbs
            args.append(f'pair_make({u}_in[j_], {n}_in[j_])')
        else:
            args += list(g.limbs)
    names, stores = [], []
    for g in _groups(k, 'output'):
        u, n = g.limbs
        names.append(f'{g.name}_')
        stores += [f'{pad}    {u}_out[j_] = pair_upper({g.name}_);', f'{pad}    {n}_out[j_] = pair_nlower({g.name}_);']
    return ([f'{pad}for (std::size_t j_ = {start}; j_ < {end}; ++j_) {{',
             f'{pad}    pair<{ctype}> {", ".join(names)};',
             f'{pad}    {k.name}({", ".join(args + names)});'] + stores + [f'{pad}}}'])


def array_function(k, family, backend, ctype='double'):
    """The array form of k for the limb type ctype: with backend AVX2 or NEON, the first W (n / W)
    elements in registers of W lanes and the rest by the one-register form; with backend None, every
    element by it."""
    lines = [f'inline void {k.name}_arrays({", ".join(_array_parameters(k, ctype))}) noexcept {{',
             '    std::size_t i_ = 0;']
    counts = {}
    if backend is not None:
        sh = Shape(k, family)
        pp = PackedPrinter(sh, backend, ctype)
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
        res = Resolution(sh, {})
        fix = fixup(sh, res, targets, family)
        defs = {st.dsts[0]: st for n in sh.nodes if n.kind != 'call' for st in n.stmts}

        def compute(ts):
            out = []
            for i in needed(sh, res, ts, scope.all_done(), True):
                n = sh.nodes[i]
                if n.kind == 'call':
                    raise PrintError(f'kernel {k.name}: the array form calls {n.stmts[0].op} outside a fix-up')
                for st in n.stmts:
                    if st.dsts[0] in sh.absorbed:
                        continue
                    out += pp.statement(st, scope, pad)
                scope.done.add(i)
            return out

        def store(ts, p):
            out = []
            for v, t in zip(k.output_limbs, ts):
                name = f'{v}_o'
                out += [f'{p}{P.vec} {scope.name(name)} = {pp.operand(t, scope, out, p)};',
                        f'{p}KAIRN_DETAIL_UPWARD_BARRIER({name});', f'{p}{P.store(f"{v}_out + i_", name)};']
            return out

        if fix is not None:
            m, first, second = fix
            body += compute([ir.Operand(m)] + first)
            if not any(sh.nodes[i].kind == 'call' for i in needed(sh, res, second, scope.all_done(), True)):
                raise PrintError(f'kernel {k.name}: a fix-up of the array form whose other arm calls no kernel')
            body.append(f'{pad}if ({P.all(m)}) [[likely]] {{')
            body += store(first, pad + '    ')
            body.append(f'{pad}}} else {{')
            body += _element_loop(k, 'i_', f'i_ + {P.w}', pad + '    ', ctype)
            body.append(f'{pad}}}')
        else:
            body += compute(targets)
            body += store(targets, pad)
        del defs
        lines += [f'    for (; i_ + {P.w} <= n; i_ += {P.w}) {{'] + body + ['    }']
        counts = pp.counts
    lines += _element_loop(k, 'i_', 'n', '    ', ctype)
    return lines + ['}'], counts


# ---------------------------------------------------------------------------------------------
# The header.

def _description(k):
    def group(g):
        if g.name in k.pair_inputs or g.name in k.pair_outputs:
            return f'pair {g.name} = ({", ".join(g.limbs)})'
        return f'mask {g.name}' if g.kind == ir.MASK else g.name
    sig = f"{k.name}({', '.join(map(group, _groups(k, 'input')))}) -> {', '.join(map(group, _groups(k, 'output')))}"
    what = 'exact' if not _rounds(k) else 'rounds to nearest' if k.rounding == ir.NEAREST else 'rounds upward'
    how = 'branches (case splits, fix-ups)' if k.name in BRANCHED else 'straight'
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


_HELPERS = '''\
// a b + c with one rounding, in the current mode (the hardware's fused multiply-add: x86-64 FMA3,
// which the target needs, or arm64's).
KAIRN_GEN_FORCEINLINE double fma_up(double a, double b, double c) noexcept { return __builtin_fma(a, b, c); }
#if KAIRN_UPWARD_FORM == KAIRN_UPWARD_FORM_SSE2
// Whether any lane, or every lane, of a mask is set.
KAIRN_GEN_FORCEINLINE bool any_lane(__m128d m) noexcept { return _mm_movemask_pd(m) != 0; }
KAIRN_GEN_FORCEINLINE bool all_lanes(__m128d m) noexcept { return _mm_movemask_pd(m) == 3; }
#if KAIRN_UPWARD_ARRAYS == KAIRN_UPWARD_ARRAYS_AVX2
KAIRN_GEN_FORCEINLINE bool all_lanes(__m256d m) noexcept { return _mm256_movemask_pd(m) == 15; }
#endif
#elif KAIRN_UPWARD_FORM == KAIRN_UPWARD_FORM_NEON
// Whether any lane, or every lane, of a mask is set (its 32-bit halves are equal).
KAIRN_GEN_FORCEINLINE bool any_lane(uint64x2_t m) noexcept { return vmaxvq_u32(vreinterpretq_u32_u64(m)) != 0; }
KAIRN_GEN_FORCEINLINE bool all_lanes(uint64x2_t m) noexcept { return vminvq_u32(vreinterpretq_u32_u64(m)) != 0; }
#endif
// The same for float: fma_up with one rounding of float operands (the hardware's fused multiply-add
// of single precision; nothing is computed in double); a register of x86-64 has the pair in its
// lanes 0 and 1 (lanes 2 and 3 are +0, and a comparison may set them in a mask: only lanes 0 and 1
// are read), arm64 a register of two lanes (and of four in the array form).
KAIRN_GEN_FORCEINLINE float fma_up(float a, float b, float c) noexcept { return __builtin_fmaf(a, b, c); }
#if KAIRN_UPWARD_FORM == KAIRN_UPWARD_FORM_SSE2
KAIRN_GEN_FORCEINLINE bool any_lane(__m128 m) noexcept { return (_mm_movemask_ps(m) & 3) != 0; }
KAIRN_GEN_FORCEINLINE bool all_lanes(__m128 m) noexcept { return (_mm_movemask_ps(m) & 3) == 3; }
#if KAIRN_UPWARD_ARRAYS == KAIRN_UPWARD_ARRAYS_AVX2
KAIRN_GEN_FORCEINLINE bool all_lanes(__m256 m) noexcept { return _mm256_movemask_ps(m) == 255; }
#endif
#elif KAIRN_UPWARD_FORM == KAIRN_UPWARD_FORM_NEON
KAIRN_GEN_FORCEINLINE bool any_lane(uint32x2_t m) noexcept { return vmaxv_u32(m) != 0; }
KAIRN_GEN_FORCEINLINE bool all_lanes(uint32x2_t m) noexcept { return vminv_u32(m) != 0; }
KAIRN_GEN_FORCEINLINE bool all_lanes(uint32x4_t m) noexcept { return vminvq_u32(m) != 0; }
#endif'''


def _cold_function(k, ctype='double'):
    """The cold function of a kernel: never inlined, called on the slow path of a fix-up."""
    ins = []
    args = []
    for g in _groups(k, 'input'):
        if g.name in k.pair_inputs:
            ins.append(f'pair<{ctype}> {g.name}')
            args.append(g.name)
        else:
            for v in g.limbs:
                ins.append(f'{"bool" if g.kind == ir.MASK else ctype} {v}')
                args.append(v)
    for g in _groups(k, 'output'):
        if g.name in k.pair_outputs:
            ins.append(f'pair<{ctype}>& {g.name}_out')
            args.append(f'{g.name}_out')
        else:
            for v in g.limbs:
                ins.append(f'{"bool" if g.kind == ir.MASK else ctype}& {v}_out')
                args.append(f'{v}_out')
    return [f'// {k.name} on the slow path of a fix-up: a function of its own, cold and never inlined.',
            f'inline KAIRN_DETAIL_COLD void {k.name}_cold({", ".join(ins)}) noexcept {{ {k.name}({", ".join(args)}); }}']


def _form_cond(form):
    return f'KAIRN_UPWARD_FORM == KAIRN_UPWARD_FORM_{form}'


def proved(k, ctype):
    """Whether the kernel's statement is proved for the format of ctype: its IEEE-model status, and
    the format's precision at least the kernel's minimum (bounds::K<T>::proved)."""
    return k.ieee_status == 'proved' and (k.min_precision or 1) <= cpp.TYPES[ctype][0]


# ---------------------------------------------------------------------------------------------
# The stored results of the self-check (kairn::upward::self_test() in a file that includes
# include/kairn/upward2.hpp; the one-limb family's, upward_cpp.selftest_function, extended): every
# kernel of the family, on fixed operands that satisfy its requirements, against the outputs the
# exact interpreter computes for them in binary64.

# The interpreter's forms of the machine forms (gen/tests/test_upward2_cxx.py, MACHINE_FORMS): the
# results stored are those of every form, which must agree but in the sign of a zero and the bits
# of a NaN (the self-check's `same` compares neither); a case where they do not is refused.
SELFTEST_MACHINES = (dict(max_form='sel', min_form='sel', sign_form='cmp', same_form='cmp'),     # SSE2, two numbers
                     dict(max_form='nm', min_form='nm', sign_form='bits+', same_form='bits'))   # NEON
_INF = float('inf')


@dataclass(frozen=True)
class _Fmt:
    """A limb type's format for the self-check's operands: its precision, emax, largest number and
    smallest subnormal, all Python floats (binary32 values are binary64 values)."""
    name: str
    p: int
    emax: int

    @property
    def max(self):
        return float((2 - Fraction(2) ** (1 - self.p)) * Fraction(2) ** (self.emax - 1))

    @property
    def eta(self):
        return float(Fraction(2) ** (3 - self.emax - self.p))

    def exact(self, v):
        """Whether the rational v is a finite number of the format."""
        if v == 0:
            return True
        a = abs(Fraction(v))
        e = a.numerator.bit_length() - a.denominator.bit_length()
        if Fraction(2) ** e > a:
            e -= 1
        q = max(e - self.p + 1, 3 - self.emax - self.p)
        m = a / Fraction(2) ** q
        return m.denominator == 1 and m.numerator < 2 ** self.p and e < self.emax

    def up(self, v):
        """RU(v) in the format, a Python float (inf above the largest number)."""
        v = Fraction(v)
        if v == 0:
            return 0.0
        a = abs(v)
        e = a.numerator.bit_length() - a.denominator.bit_length()
        if Fraction(2) ** e > a:
            e -= 1
        q = Fraction(2) ** max(e - self.p + 1, 3 - self.emax - self.p)
        m = v / q
        r = Fraction(math.ceil(m)) * q
        return _INF if r > Fraction(self.max) else -self.max if r < -Fraction(self.max) else float(r)

    def near(self, v):
        """RN(v) in the format, ties to even, as float() rounds to binary64; an infinity where the
        rounding passes the largest number, as IEEE's overflow (the tests' sums near it; the
        operands of the self-check are far from it)."""
        v = Fraction(v)
        if v == 0:
            return 0.0
        a = abs(v)
        e = a.numerator.bit_length() - a.denominator.bit_length()
        if Fraction(2) ** e > a:
            e -= 1
        q = Fraction(2) ** max(e - self.p + 1, 3 - self.emax - self.p)
        r = Fraction(round(a / q)) * q
        if r > Fraction(self.max):
            return _INF if v > 0 else -_INF
        return float(r if v > 0 else -r)

    def ulp(self, x):
        a = abs(Fraction(x))
        e = a.numerator.bit_length() - a.denominator.bit_length()
        if Fraction(2) ** e > a:
            e -= 1
        return float(Fraction(2) ** max(e - self.p + 1, 3 - self.emax - self.p))


_FMT = {'double': _Fmt('binary64', 53, 1024), 'float': _Fmt('binary32', 24, 128)}
_MAX, _ETA = _FMT['double'].max, _FMT['double'].eta


def _upper_pair(v, ctype='double'):
    """The upper pair (h, l) of the rational v: h = RU(v), l = v - h, when l is a number of the
    format and h is finite, and not +-MAX with l != 0; else None."""
    F = _FMT[ctype]
    h = F.up(v)
    if math.isinf(h):
        return None
    rest = v - Fraction(h)
    if not F.exact(rest):
        return None
    lf = float(rest)
    if abs(h) == F.max and lf != 0:
        return None
    return (h, lf)


def _two_limb(rng, neg, lo_e, hi_e, ctype='double'):
    """A rational a + b, a a number of full significand (exponent from lo_e to hi_e) and b one below
    the last bit of a, so that its upper pair has a second limb of any kind."""
    p = _FMT[ctype].p
    m1 = rng.bits(p - 1) | (1 << (p - 1))
    e = rng.pick(lo_e, hi_e) - (p - 1)
    m2 = rng.bits(p - 1) | (1 << (p - 1))
    v = Fraction(m1) * Fraction(2) ** e + Fraction(m2) * Fraction(2) ** (e - p - rng.pick(1, 40))
    return -v if neg else v


def _state(lo, hi, ctype='double'):
    """The limbs (uh, nh, ul, nl), the kernels' input order, of [lo, hi], each bound a rational, an
    infinity or a pair already made; None when a bound has no upper pair."""
    u = (_INF, 0.0) if hi == _INF else hi if isinstance(hi, tuple) else _upper_pair(Fraction(hi), ctype)
    n = (_INF, 0.0) if lo == -_INF else lo if isinstance(lo, tuple) else _upper_pair(-Fraction(lo), ctype)
    if u is None or n is None:
        return None
    return (u[0], n[0], u[1], n[1])


def _selftest_operands(k, ctype='double'):
    """The operands of the self-check's cases of the two-limb kernel k for a limb type, Python floats
    (numbers of its format) in the kernel's input order: states of every kind (bounded with second
    limbs of any kind, of either sign and across zero; a half-line; [0, 0]; [-MAX, MAX]; the empty
    set; the whole line; the point 1 + 2u and its negation, whose products are exact in two limbs;
    second limbs next to the gap below the head; subnormal bounds), and numbers of every kind."""
    F = _FMT[ctype]
    P, MAX, ETA = F.p, F.max, F.eta
    rng = upward_cpp._Stream(f'{k.name}:{F.name}:two limbs')
    nan = float('nan')

    def two(neg, lo_e, hi_e):
        return _two_limb(rng, neg, lo_e, hi_e, ctype)

    def bounded(sign):
        """A bounded state: across zero (sign '0'), of random signs (''), positive or negative."""
        while True:
            a = two(sign in ('-', '0') or (sign == '' and rng.bits(1) == 1), -3, 4)
            b = two(sign == '-' or (sign == '' and rng.bits(1) == 1), -3, 4)
            if a > b:
                a, b = b, a
            st = _state(a, b, ctype) if a < b else None
            if st is not None:
                return st
    p = 1 + 2.0 ** (1 - P)
    gap2 = 2.0 ** (1 - P) - 2.0 ** (2 - 2 * P)      # just below the gap under 2
    states = {
        'mixed': bounded('0'), 'mixed2': bounded(''), 'positive': bounded('+'), 'negative': bounded('-'),
        'half': _state(Fraction(1) + Fraction(2) ** -(P + 6) * 3, _INF, ctype), 'zero': (0.0, 0.0, 0.0, 0.0),
        'big': (MAX, MAX, 0.0, 0.0), 'empty': (nan, nan, nan, nan), 'whole': (_INF, _INF, 0.0, 0.0),
        'p': (p, -p, 0.0, 0.0), '-p': (-p, p, 0.0, 0.0), 'gap': (2.0, -0.5, -gap2, 0.0),
        'subnormal': (7 * ETA, -3 * ETA, 0.0, 0.0),
    }
    unary = [states[n] for n in ('mixed', 'positive', 'negative', 'half', 'zero', 'big', 'empty', 'whole', 'p',
                                 'gap', 'subnormal')]
    binary = [('mixed', 'mixed2'), ('mixed2', 'positive'), ('positive', 'negative'), ('empty', 'mixed'),
              ('whole', 'positive'), ('half', 'negative'), ('zero', 'whole'), ('big', 'big'), ('mixed', 'mixed'),
              ('p', 'p'), ('-p', 'p'), ('gap', 'mixed'), ('subnormal', 'positive')]
    t1 = F.near(two(rng.bits(1) == 1, -3, 3))
    numbers = [('mixed', t1), ('positive', _INF), ('negative', nan), ('zero', -_INF), ('empty', t1),
               ('whole', 0.0), ('big', MAX), ('mixed', -float(Fraction(states['mixed'][1]))), ('p', p),
               ('gap', 2.0 ** -70)]
    if k.name == 'upward_make_2':
        a, b = sorted(F.near(two(rng.bits(1) == 1, -3, 3)) for _ in range(2))
        return [[a, b], [b, a], [nan, b], [_INF, _INF], [-_INF, b], [a, a], [-_INF, _INF]]
    if k.name == 'upward_from_interval_2':
        def default_pair(neg):
            a = F.near(two(neg, -3, 4))
            small = F.ulp(a) * (rng.bits(20) / 2 ** 22)        # below a quarter of an ulp of a
            return (a, -small if rng.bits(1) else small)
        lo, hi = sorted((default_pair(rng.bits(1) == 1), default_pair(rng.bits(1) == 1)),
                        key=lambda q: Fraction(q[0]) + Fraction(q[1]))
        quarter = 2.0 ** (F.emax - P - 2)           # a quarter of an ulp of MAX
        return [[lo[0], lo[1], hi[0], hi[1]], [_INF, 0.0, -_INF, 0.0], [-_INF, 0.0, _INF, 0.0],
                [lo[0], lo[1], _INF, 0.0], [-_INF, 0.0, hi[0], hi[1]], [1.0, 0.0, MAX, quarter],
                [-MAX, -quarter, -1.0, 0.0], [0.0, 0.0, 0.0, 0.0], [hi[0], hi[1], hi[0], hi[1]]]
    if k.name == 'upward_from_upward1_2':
        a, b = sorted(F.near(two(rng.bits(1) == 1, -3, 3)) for _ in range(2))
        return [[b, -a], [nan, nan], [_INF, _INF], [_INF, -a], [b, _INF], [0.0, 0.0], [MAX, MAX], [p, -p]]
    pairs = list(k.pair_inputs)
    if len(pairs) == 4:
        return [list(states[x]) + list(states[y]) for x, y in binary]
    if len(pairs) == 2 and len(k.input_limbs) == 5:
        return [list(states[x]) + [t] for x, t in numbers]
    if len(pairs) == 2 and len(k.input_limbs) == 4:
        return [list(s) for s in unary]
    raise PrintError(f'{k.name}: no operands for the self-check of its inputs {k.input_limbs}')


def _same_output(a, b):
    """The same output of two machine forms, as the self-check compares: a zero of either sign is a
    zero and a NaN a NaN."""
    if isinstance(a, bool) or isinstance(b, bool):
        return a == b
    if a[0] == interp.NAN or b[0] == interp.NAN:
        return a[0] == b[0]
    if a[0] == interp.NUM and b[0] == interp.NUM and a[2] == 0 and b[2] == 0:
        return True
    return a == b


def selftest_cases(k, kernels, operands=None, ctype='double'):
    """[(inputs, outputs)] of k for a limb type, the inputs interpreter values in its input order, the
    outputs the interpreter's in its format (every machine form's: PrintError when they differ but in
    the sign of a zero or the bits of a NaN). The operands are those of `operands(k, ctype)` (default:
    the two-limb ones), each a number of the format."""
    f = interp.parse_format(FORMAT_OF[ctype])
    machines = [interp.Machine(kernels, **forms) for forms in SELFTEST_MACHINES]
    out = []
    for i, ops in enumerate((operands or _selftest_operands)(k, ctype), 1):
        if not all(v != v or math.isinf(v) or _FMT[ctype].exact(v) for v in ops):
            raise PrintError(f'{k.name}: the self-check\'s case {i} has an operand that is no {ctype}: {ops}')
        ins = [interp.parse_limb(float.hex(v)) if v == v else interp.NaN for v in ops]
        results = [m.run(k.name, f, ins) for m in machines]
        for other in results[1:]:
            if len(other) != len(results[0]) or not all(map(_same_output, results[0], other)):
                raise PrintError(f'{k.name}: the self-check\'s case {i} differs between the machine forms: '
                                 f'{results}')
        out.append((ins, results[0]))
    return out


def selftest_function(k, kernels, literal, operands=None, ctype='double'):
    """The cases of k for a limb type as one function, K_double or K_float: the operands read through
    volatile objects or (literal) written as literals; the label of the first case whose result
    differs, or nullptr."""
    suffix = '_literal' if literal else ''
    lines = [f'inline const char* {k.name}_{ctype}{suffix}() noexcept {{']
    for i, (ins, outs) in enumerate(selftest_cases(k, kernels, operands, ctype), 1):
        lines.append('    {')
        vals = {}
        for j, (v, kind) in enumerate(zip(ins, k.input_kinds)):
            t = 'bool' if kind == ir.MASK else ctype
            if literal:
                vals[k.input_limbs[j]] = upward_cpp._value(v, ctype)
            else:
                lines.append(f'        volatile {t} i{j} = {upward_cpp._value(v, ctype)};')
                vals[k.input_limbs[j]] = f'i{j}'
        args = []
        for g in _groups(k, 'input'):
            if g.name in k.pair_inputs:
                u, n = g.limbs
                args.append(f'pair_make({vals[u]}, {vals[n]})')
            else:
                args += [vals[v] for v in g.limbs]
        checks = []
        out_vals = dict(zip(k.output_limbs, outs))
        for g in _groups(k, 'output'):
            if g.name in k.pair_outputs:
                lines.append(f'        pair<{ctype}> o_{g.name};')
                args.append(f'o_{g.name}')
                u, n = g.limbs
                checks += [f'!same(pair_upper(o_{g.name}), {upward_cpp._value(out_vals[u], ctype)})',
                           f'!same(pair_nlower(o_{g.name}), {upward_cpp._value(out_vals[n], ctype)})']
            else:
                for v in g.limbs:
                    t = 'bool' if g.kind == ir.MASK else ctype
                    lines.append(f'        {t} o_{v};')
                    args.append(f'o_{v}')
                    checks.append(f'!same(o_{v}, {upward_cpp._value(out_vals[v], ctype)})')
        lines.append(f'        {k.name}({", ".join(args)});')
        label = f'{k.name} ({ctype}{", literal operands" if literal else ""}) case {i}'
        lines.append(f'        if ({" || ".join(checks)}) return "{label}";')
        lines.append('    }')
    return lines + ['    return nullptr;', '}']


def selftest_section(kernels):
    """The self-check's functions of the header: K_double and K_double_literal per kernel, then
    K_float and K_float_literal, and the four that run them, run_volatile_2() and run_literal_2() for
    the kernels that round upward or are exact (inside an upward scope), run_nearest_volatile_2() and
    run_nearest_literal_2() for those that round to nearest (outside one)."""
    family = _family(kernels)
    lines = ['', '// --- The stored results of kairn::upward::self_test() in a file that includes kairn/upward2.hpp',
             '// (its section "The self-check"): every kernel, for double, on fixed operands that satisfy its',
             "// requirements, against the outputs the generator's exact interpreter computes for them (the same",
             '// in every machine form but the sign of a zero and the bits of a NaN); the operands read through',
             '// volatile objects (K_double), and written as literals (K_double_literal), so that a build that',
             '// computes them while it compiles shows; then the same for float (K_float, K_float_literal), on',
             '// operands of its format. A zero of either sign is a zero and a NaN a NaN (the',
             '// one-limb self-check\'s same(), of include/kairn/gen/upward.hpp). Each function returns the label',
             '// of its first case that differs, or nullptr; run_volatile_2() and run_literal_2() run those of the',
             '// kernels that round upward or are exact, inside an upward scope, run_nearest_volatile_2() and',
             '// run_nearest_literal_2() those of the kernels that round to nearest, outside one.',
             'namespace selftest {',
             'namespace {']
    names = {}
    for ctype in TYPES:
        for k in family.values():
            group = 'nearest' if k.rounding == ir.NEAREST else 'upward'
            for literal in (False, True):
                lines += [''] + selftest_function(k, kernels, literal, ctype=ctype)
                names.setdefault((group, literal), []).append(f'{k.name}_{ctype}{"_literal" if literal else ""}')
    for group in ('upward', 'nearest'):
        for literal in (False, True):
            which = f'{"nearest_" if group == "nearest" else ""}{"literal" if literal else "volatile"}'
            lines += ['', f'inline const char* run_{which}_2() noexcept {{',
                      '    using check = const char* (*)() noexcept;',
                      '    static constexpr check checks[] = {']
            lines += [f'        {n},' for n in names.get((group, literal), [])]
            lines += ['    };', '    for (check c : checks)', '        if (const char* failed = c()) return failed;',
                      '    return nullptr;', '}']
    lines += ['', '}  // namespace', '}  // namespace selftest']
    return lines


def kernel_forms(k, family):
    """The three forms of one kernel's function, between #if lines, each for double then for float,
    and the counts of each form (of double: the same for float)."""
    inline = 'KAIRN_GEN_FORCEINLINE'
    out, counts = [], {}
    for form in FORMS:
        out.append(f'#{"if" if form == "SSE2" else "elif"} {_form_cond(form)}')
        for ctype in TYPES:
            if form == 'NUMBERS':
                text, c = numbers_function(k, family, inline, ctype=ctype)
            else:
                text, c = register_function(k, family, form, inline, ctype=ctype)
            out += text
            counts.setdefault(form, c)
    out.append('#endif')
    return out, counts


def header(kernels):
    family = _family(kernels)
    exact = [k for k in family.values() if not _rounds(k)]
    rounding = [k for k in family.values() if _rounds(k)]
    colds = cold_callees(family)
    lines = [HEADER,
             f'// {upward.MARK}',
             '//',
             '// The kernels of the round-up interval of two limbs (docs/developer/design/upward-multi.md),',
             '// the operations of kairn::upward::Interval<double, 2> (include/kairn/upward2.hpp), each proved',
             '// or not as its struct of namespace bounds below says (gen/claims_upward2.json; the proofs page,',
             '// docs/proofs/index.md), for double and for float (the same listings, and statements proved for',
             '// every format from the kernel\'s minimum precision on: binary64 and binary32 among them, each',
             '// checked by the audit), each kernel a function of each limb type T: a state is two pairs of',
             '// the one-limb form, the heads H = (uh, nh) and the second limbs L = (ul, nl), each a',
             '// kairn::gen::upward::pair<T> of include/kairn/gen/upward.hpp in the form KAIRN_UPWARD_FORM',
             '// chooses there (one register of two lanes, x86-64 SSE2 with FMA or arm64 NEON, or two numbers);',
             '// a pair input is passed by value and an output returned by reference; a number of the program',
             '// is a T; a mask a bool. The kernels that the functions on arrays run also have an array',
             '// form, K_arrays, on two plain arrays per pair (four per state): AVX2 or NEON registers of W',
             '// lanes for the first W (n / W) elements, the rest by the one-register form; a loop of the',
             '// one-register form where there is neither (KAIRN_UPWARD_ARRAYS).',
             '//',
             '// The operations of the design page\'s table: x86 MINPD and MAXPD, comparisons; arm64 FMINNM and',
             '// FMAXNM, the sign tests and the equality as tests of the bits; two numbers a < b ? a : b and',
             '// a > b ? a : b, comparisons. Barriers (gen/kairn_gen/upward2_cpp.py): KAIRN_DETAIL_UPWARD_PIN on',
             '// the first pair input of a kernel that rounds, KAIRN_DETAIL_UPWARD_BARRIER on every other input',
             '// and on every output that is a number or a register, on every sign change that reaches an',
             '// operand of an operation that rounds, and on every product that feeds a sum (rule U8, so that',
             '// no compiler contracts the two); none in a kernel that moves, compares and selects only, and',
             '// none on the outputs of upward_make_2 (exact, its one sign change a zero clear 0 - lo): rule',
             '// U4\' of docs/developer/design/upward-multi.md, tested by the compositions of the kernels. The',
             '// kernels that depend on the rounding mode, their cold functions and the array forms have',
             '// internal linkage; the exact kernels are inline functions.',
             '// Every operation that rounds upward needs the mode upward, set by kairn::upward::Scope (or the',
             '// scope of a function on arrays); upward_to_interval_2 rounds to nearest, outside a scope. This',
             '// file sets nothing. Not constexpr. Included after include/kairn/upward.hpp (which includes',
             '// include/kairn/gen/upward.hpp after its barriers); GCC and Clang only (the barriers of MSVC',
             '// are not those of these kernels). At the end, the stored results of the self-check of two',
             '// limbs (namespace selftest).',
             '#pragma once', '',
             '#if !defined(KAIRN_DETAIL_UPWARD_BARRIER) || !defined(KAIRN_DETAIL_UPWARD_PIN) || !defined(KAIRN_UPWARD_FORM)',
             '#error "kairn/gen/upward2.hpp is included after kairn/upward.hpp"',
             '#endif',
             '#if defined(_MSC_VER) && !defined(__clang__)',
             '#error "kairn/gen/upward2.hpp: the two-limb kernels are for GCC and Clang"',
             '#endif', '',
             '#include <bit>',
             '#include <cstddef>',
             '#include <cstdint>',
             '#include <limits>', '',
             '#if KAIRN_UPWARD_FORM == KAIRN_UPWARD_FORM_SSE2',
             '#if !defined(__FMA__)',
             '#error "kairn/gen/upward2.hpp: the form SSE2 of the two-limb kernels needs FMA (-mfma); '
             'KAIRN_UPWARD_FORM_NUMBERS runs on any target"',
             '#endif',
             '#include <immintrin.h>',
             '#elif KAIRN_UPWARD_FORM == KAIRN_UPWARD_FORM_NEON',
             '#include <arm_neon.h>',
             '#endif', '',
             'KAIRN_GEN_PUSH_WARNINGS',
             'namespace kairn::gen::upward {', '',
             'namespace detail {', _HELPERS, '}  // namespace detail']
    lines += ['', '// --- The exact kernels: the same result in every rounding mode and under every option.']
    for k in exact:
        text, _ = kernel_forms(k, family)
        lines += [''] + _description(k) + text
    lines += ['', '// --- The kernels that depend on the rounding mode: internal linkage, each file its own copy.',
              'namespace {']
    for k in rounding:
        text, _ = kernel_forms(k, family)
        lines += [''] + _description(k) + text
        if k.name in colds:
            for ctype in TYPES:
                lines += [''] + _cold_function(k, ctype)
    lines += ['', '}  // namespace']
    lines += ['', '// --- The array forms (K_arrays): two plain arrays per pair, xuh_in[i] and xnh_in[i] the',
              '// heads of element i and xul_in[i], xnl_in[i] its second limbs; the outputs likewise; the',
              '// length n. The arrays written may be the arrays read (in place) and must not overlap them',
              '// otherwise. The first W (n / W) elements in registers of W lanes (AVX2: 4 for double, 8 for',
              '// float; NEON: 2 and 4), the rest',
              '// by the one-register form; with KAIRN_UPWARD_ARRAYS_LOOP every element by it. They hold no',
              '// scope: the caller holds an upward one.',
              'namespace {']
    for name in ARRAYS:
        if name not in family:
            continue        # a set of kernels without the family (the tests of the other files)
        k = family[name]
        lines += ['', f'// {k.name}, on arrays.']
        for which, backend in (('AVX2', 'AVX2'), ('NEON', 'NEON'), ('LOOP', None)):
            lines.append(f'#{"if" if which == "AVX2" else "elif"} KAIRN_UPWARD_ARRAYS == KAIRN_UPWARD_ARRAYS_{which}')
            for ctype in TYPES:
                text, _ = array_function(k, family, backend, ctype)
                lines += text
        lines.append('#endif')
    lines += ['', '}  // namespace']
    lines += ['', '// --- Whether each kernel is proved, for kairn::unverified: bounds::K<double>::proved is true',
              '// exactly when gen/claims_upward2.json gives K the IEEE-model status proved; bounds::K<float>',
              '// likewise, and the kernel\'s minimum precision at most the 24 bits of float (every one is).',
              'namespace bounds {']
    for k in family.values():
        lines += [f'template <class T> struct {k.name};',
                  f'template <> struct {k.name}<double> {{ static constexpr bool proved = '
                  f'{"true" if k.ieee_status == "proved" else "false"}; }};',
                  f'template <> struct {k.name}<float> {{ static constexpr bool proved = '
                  f'{"true" if proved(k, "float") else "false"}; }};']
    lines += ['}  // namespace bounds']
    lines += selftest_section(kernels)
    lines += ['', '}  // namespace kairn::gen::upward', 'KAIRN_GEN_POP_WARNINGS']
    return '\n'.join(lines) + '\n'


# ---------------------------------------------------------------------------------------------
# The table of the runner.

def runner_table(kernels):
    """gen/tests/upward2_kernels.inc: the kernels of the family for gen/tests/upward2_runner.cpp:
    name, the kinds of the input and output values (l a limb, m a mask), and the call, in which in[i]
    and out[i] are the limbs and mi[i] and mo[i] the masks by position among the inputs and outputs, a
    pair made by pair_make and read by pair_upper and pair_nlower, P its type and T the limb type (the
    runner has a table of each limb type); then, for a runner that defines KAIRN_UPWARD2_ARRAY, the
    call of each array form, a[i] the arrays of the lanes of the pairs read, s[i] the numbers, w[i] the
    arrays written, n the length."""
    family = _family(kernels)
    lines = ['// Generated by gen/kairn-gen. Do not edit.',
             '// The kernels of the round-up interval of two limbs that gen/tests/upward2_runner.cpp runs:',
             '// name, input and output kinds (l: limb, m: mask), the call; then the array forms',
             '// (KAIRN_UPWARD2_ARRAY): name, the number of arrays read, of numbers and of arrays written, the',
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
        nearest = 'n' if k.rounding == ir.NEAREST else 'u'
        lines.append(f'KAIRN_UPWARD2_KERNEL({k.name}, "{kinds_in}", "{kinds_out}", \'{nearest}\', {call})')
    lines.append('#if defined(KAIRN_UPWARD2_ARRAY)')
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
        lines.append(f'KAIRN_UPWARD2_ARRAY({k.name}, {a}, {s}, {len(k.output_limbs)}, '
                     f'{k.name}_arrays({", ".join(args)}))')
    lines.append('#endif')
    return '\n'.join(lines) + '\n'


# ---------------------------------------------------------------------------------------------
# The expectations of the object-code check (tests/objcode/objcode.py --upward2).

def _expected_counts(name, form, family, ctype=None):
    """{fused, mul} of a kernel in a form (sse2, neon, numbers), its callees forced inline counted
    at each call; None for a kernel printed with branches or that calls one. Without ctype, those of
    double, which must be those of float (PrintError otherwise): the object-code check judges the
    functions of both limb types by them."""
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
        if key.startswith('call:'):
            sub = _expected_counts(key.split(':')[1], form, family, ctype)
            if sub is None:
                return None
            total = {c: total[c] + n * sub[c] for c in total}
    return total


def objcode(kernels):
    """gen/objcode_upward2.json: the kernels and array forms of tests/objcode/upward2_unit.cpp, and
    for each kernel printed straight (without branches, so that every instruction is on the one
    path), its callees too, the fused multiply-adds and multiplications of its listing in each form;
    null for the others, which the check judges by its rule of contraction alone (the counts under
    -ffp-contract=on and fast those under off). The unit has the functions of each limb type of
    "types", and the counts are those of each."""
    family = kernels.upward2
    names = list(family)
    lines = ['{', ' "schema": 1,', f' "forms": {json.dumps(list(OBJCODE_FORMS))},',
             f' "types": {json.dumps(list(TYPES))},',
             f' "arrays": {json.dumps([k for k in ARRAYS if k in family])},', ' "kernels": {']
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
