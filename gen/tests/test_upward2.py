"""The two-limb round-up interval in the generator (docs/developer/design/upward-multi.md, step M4 of
"Work breakdown"): its 27 kernel descriptions (21, and the six exact operations of stage S1), the
rules U1' to U8, the interpreter's new operations (sub_ru, fma_ru and fms_ru rounded upward with one
rounding; the minimum and the tests of bits in each of their machine forms; the constant Omega), the
claims, the Rocq printer, and every kernel judged by the oracle in exact arithmetic. The kernels it tests require the rounding mode upward set by
kairn::upward::Scope and the options of docs/concepts/upward.md (GCC and Clang -frounding-math, MSVC
/fp:strict); this file runs the generator and its interpreter, which need neither.

The oracle's judgments (Oracle): the interpreter's lines on the formats of the statements, judged by
the oracle's command line (`kairn-oracle check --claims gen/claims_upward2.json`), in each machine
form of the operations a kernel computes (FORMS: max_nl and min_nl as x86's MAXPD and MINPD or as
arm64's FMAXNM and FMINNM, le0 and lt0 as IEEE comparisons or as tests of the sign bit with either
sign of a NaN, same as an IEEE comparison or as a test of equal bits). Two kinds of runs:

- every case (EVERY): every canonical state, every pair of them, every value of a number, where
  that is a run of reasonable time: every kernel on the formats of precision 1 and 2 (qmax 1 and
  2), the kernels of one state and of a state and a number to precision 3 or 4, the constructors to
  precision 8;
- samples (SAMPLED): seeded random cases of every kernel, the states drawn from every canonical
  state (the empty set in each of its forms, the unbounded bounds, the heads +-Omega, the second
  limbs of every magnitude), on the formats of precision 3 to 8 of the design page.

A format below a kernel's minimum precision (6 for the sums, the width and the radius, 7 for the
products), where the statements claim nothing, is judged with --ignore-min-precision: every claim
must hold there too but those of the constants of the page, I4', I5' and the width's distance
(UNCLAIMED_BELOW, which says where one fails). The quick suite runs the
formats of precision 1 and a few thousand samples a kernel; --full (and
$KAIRN_GEN_UPWARD2_SAMPLES) the larger runs, which are runs of the Linux machine.
"""
import dataclasses
import itertools
import json
import math
import os
import random
import re
import subprocess
import sys
import tempfile
import unittest
from bisect import bisect_left, bisect_right
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction

import common
import test_upward as U1
from kairn_gen import build, claims, interp, ir, rules, upward, upward2, upward_k

NAMES = sorted(f'upward_{n}_2' for n in (
    'add', 'sub', 'neg', 'mul', 'mul_special', 'mul_sel2', 'add_num', 'mul_num', 'sqr', 'make', 'from_interval',
    'to_interval', 'from_upward1', 'to_upward1', 'width', 'radius', 'bounds', 'empty', 'positive', 'negative',
    'zero',
    # Stage S1: the exact operations of stage S1 on two limbs (upward-multi.md, "The exact
    # operations of stage S1"), selections and lexicographic comparisons of the bounds.
    'abs', 'min', 'max', 'rel_less', 'rel_strict_less', 'common'))
PAGE = os.path.join(common.ROOT, 'docs', 'developer', 'design', 'upward-multi.md')
CLAIMS = os.path.join(common.GEN, 'claims_upward2.json')
INF, NUM, NAN = interp.INF, interp.NUM, interp.NAN
NaN = interp.NaN
PZERO, MZERO = (NUM, False, 0, 0), (NUM, True, 0, 0)
SUMS = ('upward_add_2', 'upward_sub_2', 'upward_add_num_2', 'upward_width_2', 'upward_radius_2')
PRODUCTS = ('upward_mul_2', 'upward_mul_special_2', 'upward_mul_sel2_2', 'upward_mul_num_2', 'upward_sqr_2')


def family():
    return common.kernels().upward2


# ---------------------------------------------------------------------------------------------
# The descriptions

class Descriptions(unittest.TestCase):
    def test_the_family(self):
        ks = common.kernels()
        self.assertEqual(sorted(ks.upward2), NAMES)
        self.assertFalse(set(ks.upward2) & (set(ks) | set(ks.upward)))
        for name, k in ks.upward2.items():
            # A kernel is proved with its theorem named (steps M6 and M7), or unverified without one.
            if k.ieee_theorem is None:
                self.assertEqual((k.status, k.ieee_status), ('unverified', 'unverified'), name)
            else:
                self.assertEqual((k.status, k.ieee_status), ('proved', 'proved'), name)
            self.assertTrue(k.extended and k.ieee_only and k.source and k.license, name)
            self.assertEqual(k.rounding, ir.NEAREST if name == 'upward_to_interval_2' else ir.UPWARD, name)
            self.assertEqual(len(k.ensures), 1, name)
        # The states: two pair inputs, the heads and the second limbs, in memory order.
        add = ks.upward2['upward_add_2']
        self.assertEqual(add.pair_inputs, {'xh': ('xuh', 'xnh'), 'xl': ('xul', 'xnl'),
                                           'yh': ('yuh', 'ynh'), 'yl': ('yul', 'ynl')})
        self.assertEqual(add.input_limbs, ['xuh', 'xnh', 'xul', 'xnl', 'yuh', 'ynh', 'yul', 'ynl'])
        self.assertEqual(add.requires, [('upward', 'xuh', 'xul', 'xnh', 'xnl'), ('upward', 'yuh', 'yul', 'ynh', 'ynl')])
        self.assertEqual(upward2.model_inputs(add), ['xuh', 'xul', 'xnh', 'xnl', 'yuh', 'yul', 'ynh', 'ynl'])
        self.assertEqual(upward2.model_outputs(add), ['zuh', 'zul', 'znh', 'znl'])

    def test_the_constants_of_the_page(self):
        # I4' of the design page: A = 64 u^2, B = 16 eta for the sums (precision 6 on), 40 u^2 and 8 eta
        # for the products (precision 7 on); the width and the radius with the sum's. The products'
        # slow path claims no distance (tight=none, decision 9), on every precision.
        for name, k in family().items():
            e = k.ensures[0]
            if name == 'upward_mul_special_2':
                self.assertEqual((e['tight'], e['bounded_when'], k.min_precision), ({'kind': 'none'}, [], 1))
                continue
            if name in SUMS:
                want = ('64*u^2', '16*eta', 6)
            elif name in PRODUCTS:
                want = ('40*u^2', '8*eta', 7)
            else:
                continue
            got = (e['rel'], e['abs']) if e['kind'] == 'width' else (e['tight']['rel'], e['tight']['abs'])
            self.assertEqual(got + (k.min_precision,), want, name)

    def test_the_slow_path_is_the_one_limb_product(self):
        # upward_mul_special_2 is upward_mul_1 statement for statement on the heads (decision 9 of the
        # design page), and then its second limbs +0; its model takes the one-limb model's variables,
        # so that step M7 proves it UpwardModel.upward_mul_1 on the heads, padded with +0.
        ks = common.kernels()
        one, two = ks.upward['upward_mul_1'], ks.upward2['upward_mul_special_2']
        heads = {'xu': 'xuh', 'xn': 'xnh', 'yu': 'yuh', 'yn': 'ynh', 'zu': 'zuh', 'zn': 'znh'}

        def text(s, names):
            return (tuple(names.get(d, d) for d in s.dsts), s.op,
                    tuple((a.name if a.const else names.get(a.name, a.name), a.const) for a in s.args), s.lane)
        self.assertEqual([text(s, {}) for s in two.body],
                         [text(s, heads) for s in one.body] +
                         [(('zul',), 'copy', ((ir.ZERO, True),), 0), (('znl',), 'copy', ((ir.ZERO, True),), 1)])
        self.assertEqual(upward2._variables(two, ks.upward2), U1.upward._variables(one, ks.upward))
        self.assertEqual(sorted(two.unused), ['xnl', 'xul', 'ynl', 'yul'])

    def test_the_mark(self):
        for name in NAMES:
            with open(os.path.join(common.GEN, 'kernels', f'{name}.kernel'), encoding='utf-8') as f:
                lines = f.read().split('\n')
            first = []
            for line in lines:
                if not line.startswith('#') or line.strip() == '#':
                    break
                first.append(line[1:].strip())
            text = ' '.join(first)
            if name == 'upward_to_interval_2':
                self.assertIn('rounding to nearest', text)
            else:
                self.assertIn(U1.upward.MARK, text, name)

    def test_the_table_of_the_page(self):
        # Every kernel of the design page's table of two limbs, and no other.
        with open(PAGE, encoding='utf-8') as f:
            text = f.read()
        table = text[text.index('### Two limbs\n\nEvery public operation'):text.index('### The sum, two limbs')]
        self.assertEqual(sorted(set(re.findall(r'`(upward_[a-z0-9_]+_2)`', table))), NAMES)


# ---------------------------------------------------------------------------------------------
# The refusals

HEAD = '''kernel:        upward_toy_2
rounding:      upward
input:         pair stored xh = xuh xnh
input:         pair stored xl = xul xnl
output:        pair zh = zuh znh
output:        pair zl = zul znl
requires:      upward xuh xul xnh xnl
ensures:       encloses_interval zuh,zul znh,znl -x x=xuh,xul,xnh,xnl tight=exact bounded_when=abs_le(-x,omega) bounded_exactly
min_precision: 1
status:        unverified
domain:        extended
ieee_only:     yes
ieee_status:   unverified
entry:         yes
cone_exempt:   each lane a bound of its own
'''
SWAP = 'zuh = copy(xnh) | znh = copy(xuh)\nzul = copy(xnl) | znl = copy(xul)\n'


def adding(s):
    """The negation with the scalar s added to each head, a broadcast."""
    return f'zuh = add_ru(xnh, {s}) | znh = add_ru(xuh, {s})\nzul = copy(xnl) | znl = copy(xul)\n'
ONE = U1.HEAD
DEFAULT = U1.DEFAULT


def refusals(*texts):
    """The refusals of the kernels given as descriptions, as strings, each in the set load_kernels
    puts it in."""
    ks = [ir.parse_kernel(t, f'{i}.kernel') for i, t in enumerate(texts)]
    every = ir.KernelSet({k.name: k for k in ks if not k.upward and not k.upward2},
                         upward={k.name: k for k in ks if k.upward and not k.upward2},
                         upward2={k.name: k for k in ks if k.upward2})
    return [str(e) for e in rules.check_all(every)]


class Refusals(unittest.TestCase):
    def refused(self, rule, value, *texts):
        errs = refusals(*texts)
        self.assertTrue(any(f'value {value}: {rule}' in e for e in errs), f'{rule} of {value} not in {errs}')
        return errs

    def test_the_accepted_forms(self):
        self.assertEqual(refusals(HEAD + SWAP), [])

    def test_u1_prime(self):
        # The new operations and the constant Omega in a two-limb kernel; nothing else that rounds to
        # nearest, no other constant but up(1/2).
        body = ('mu = lt(xuh, const max) | mn = lt(xnh, const max)\n'
                'au = select(mu, xuh, xnh) | an = select(mn, xnh, xuh)\n'
                'zuh = copy(au) | znh = copy(an)\nzul = copy(xnl) | znl = copy(xul)\n')
        self.assertTrue(all(rules.RULE_U1P not in e for e in refusals(HEAD + body)))
        self.refused(rules.RULE_U1P, 'zuh', HEAD + 'zuh = add(xnh, xnl) | znh = add(xuh, xul)\nzul = copy(xnl) | znl = copy(xul)\n')
        self.refused(rules.RULE_U1P, 'up(2)', HEAD + 'au = add_ru(xuh, const up(2)) | an = add_ru(xnh, const up(2))\n'
                     'zuh = copy(an) | znh = copy(au)\nzul = copy(xnl) | znl = copy(xul)\n')
        self.refused(rules.RULE_U1P, '-', HEAD.replace('ieee_only:     yes\n', '') + SWAP)
        # The new operations and the constant are refused in every other family: a default kernel and a
        # one-limb kernel of the round-up interval.
        for op in ('sub_ru(a, b)', 'fma_ru(a, b, a)', 'fms_ru(a, b, a)', 'min_nl(a, b)'):
            self.refused(rules.RULE_U1P, 's', DEFAULT + f's = {op}\n')
        self.refused(rules.RULE_U1P, 'max', DEFAULT + 's = add(a, const max)\n')
        self.refused(rules.RULE_U1P, 'm', DEFAULT.replace('output:        s', 'output:        mask m').replace(
            'value:         a+b\nensures:       rounded s nearest\n', '') + 'm = lt0(a)\nunused:        b no\n')
        self.refused(rules.RULE_U1P, 'zu', ONE + 'zu = sub_ru(xu, yn) | zn = sub_ru(xn, yu)\n')
        self.refused(rules.RULE_U1P, 'zu', ONE + 'zu = min_nl(xu, yu) | zn = min_nl(xn, yn)\n')
        self.refused(rules.RULE_U1P, 'max', ONE + 'm = lt(xu, const max)\nzu = select(m, xu, yu) | zn = add_ru(xn, yn)\n')
        # the vocabulary of the claims
        self.refused(rules.RULE_U1P, '-', ONE.replace('bounded_exactly', 'bounded_exactly bounded_only_when=abs_le(x+y,omega)')
                     + U1.SUM)
        # a call of a two-limb kernel from another family is no call of a kernel it knows
        errs = refusals(DEFAULT + '(r, q, p, o) = upward_toy_2(a, b, a, b)\ns = add(r, q)\n', HEAD + SWAP)
        self.assertTrue(any('unknown operation or kernel' in e for e in errs), errs)
        # a two-limb kernel calls only two-limb kernels
        self.refused(rules.RULE_U1, 'r', DEFAULT + 's = add(a, b)\n',
                     HEAD + 'r = toy_default(xuh, xnh)\n' + adding('r'))
        # the conversion to nearest uses only operations that round to nearest, and calls nothing
        near = HEAD.replace('rounding:      upward', 'rounding:      nearest').replace('kernel:        upward_toy_2',
                                                                                     'kernel:        upward_near_2')
        self.refused(rules.RULE_U1P, 'zuh', near + 'zuh = add_ru(xnh, xnl) | znh = add_ru(xuh, xul)\nzul = copy(xnl) | znl = copy(xul)\n')
        # rounding: nearest belongs to a two-limb kernel
        with self.assertRaises(ir.DescriptionError):
            ir.parse_kernel(ONE.replace('rounding:      upward', 'rounding:      nearest'), 'toy.kernel')

    def test_rule_1_calls(self):
        # A two-limb kernel may leave results of a call unused (the width is one head of a sum); a
        # value of its own it may not.
        callee = HEAD.replace('upward_toy_2', 'upward_callee_2') + SWAP
        caller = HEAD + '(au, an, bu, bn) = upward_callee_2(xuh, xnh, xul, xnl)\n' + SWAP.replace('copy(xnh)', 'copy(au)')
        self.assertEqual(refusals(callee, caller.replace('znh = copy(xuh)', 'znh = copy(an)')), [])
        self.refused(rules.RULE1, 'w', callee, HEAD + 'w = copy(xuh)\n' + SWAP)

    def test_u3_prime(self):
        # No negation of a result of the five operations that round, through min_nl too.
        for op in ('sub_ru(xuh, xnh)', 'fma_ru(xuh, xnh, xul)', 'fms_ru(xuh, xnh, xul)'):
            self.refused(rules.RULE_U3P, 'b', HEAD + f'a = {op}\nb = neg(a)\nzuh = add_ru(b, xnh) | znh = add_ru(xuh, b)\n'
                         'zul = copy(xnl) | znl = copy(xul)\n')
        self.refused(rules.RULE_U3P, 'b', HEAD + 'a = sub_ru(xuh, xnh)\nc = min_nl(a, xuh)\nb = neg(c)\n'
                     'zuh = add_ru(b, xnh) | znh = add_ru(xuh, b)\nzul = copy(xnl) | znl = copy(xul)\n')

    def test_u5_prime(self):
        # The operands of min_nl and max_nl: results of rounded operations or inputs, through select,
        # copy, neg, abs and the minimum and the maximum; not a constant NaN, not a comparison's
        # select of one.
        ok = HEAD + 'a = min_nl(xuh, xnh)\nb = neg(a)\nc = max_nl(b, xul)\n' + adding('c')
        self.assertEqual(refusals(ok), [])
        self.refused(rules.RULE_U5P, 'a', HEAD + 'a = min_nl(const nan, xnh)\n' + SWAP.replace('copy(xnh)', 'copy(a)'))
        self.refused(rules.RULE_U5P, 'a', HEAD + 'm = lt(xuh, xnh)\nc = select(m, const nan, xuh)\na = max_nl(c, xnh)\n'
                     + SWAP.replace('copy(xnh)', 'copy(a)'))

    def test_u6(self):
        # Every rounded operation depends on the first state (its heads or its second limbs).
        text = HEAD.replace('input:         pair stored xl = xul xnl\n',
                            'input:         pair stored xl = xul xnl\ninput:         t\n')
        self.refused(rules.RULE_U6, 'a', text + 'a = add_ru(t, t)\n' + adding('a'))
        self.assertEqual(refusals(HEAD + 'a = sub_ru(xul, xnl)\n' + adding('a')), [])

    def test_u7_and_p(self):
        self.refused(rules.RULE_U7, 'zh', HEAD + 'zuh = copy(xnh)\nznh = copy(xuh)\nzul = copy(xnl) | znl = copy(xul)\n')
        self.refused(rules.RULE_P1, 'zuh', HEAD + 'zuh = add_ru(xnh, xnl) | znh = sub_ru(xuh, xul)\n'
                     'zul = copy(xnl) | znl = copy(xul)\n')
        self.refused(rules.RULE_P2, 'zuh', HEAD + 'zuh = copy(xnh) | znh = copy(xul)\nzul = copy(xnl) | znl = copy(xuh)\n')

    def test_names(self):
        for name in ('cmax', 'up_half', 'same', 'zero'):
            self.refused(rules.WELL_FORMED, name, HEAD + f'{name} = copy(xuh)\n' +
                         SWAP.replace('znh = copy(xuh)', f'znh = copy({name})'))

    def test_claims(self):
        def claim(text):
            return any(rules.CLAIMS in e for e in refusals(text))
        self.assertFalse(claim(HEAD + SWAP))
        # the requirement names the heads and the second limbs of one state, bound-major
        self.assertTrue(claim(HEAD.replace('upward xuh xul xnh xnl', 'upward xuh xnh xul xnl') + SWAP))
        self.assertTrue(claim(HEAD.replace('requires:      upward xuh xul xnh xnl\n', '') + SWAP))
        # tight exact of the negation; outward needs its when, its threshold and I5'
        outward = HEAD.replace('tight=exact bounded_when=abs_le(-x,omega) bounded_exactly',
                               'tight=outward;rel=64*u^2;abs=16*eta;when=bounded_when bounded_when=abs_le(-x,-1) '
                               'bounded_only_when=abs_le(-x,omega)')
        self.assertFalse(claim(outward + SWAP))
        self.assertTrue(claim(outward.replace(';when=bounded_when', '') + SWAP))
        self.assertTrue(claim(outward.replace(' bounded_only_when=abs_le(-x,omega)', '') + SWAP))
        self.assertTrue(claim(outward.replace('abs_le(-x,-1)', 'abs_le(-x,omega)') + SWAP))
        self.assertTrue(claim(outward + 'value:         -x\n' + SWAP))
        # a set over a name twice is the square only: x*x, not x+x
        self.assertTrue(claim(outward.replace('-x', 'x+x') + SWAP))
        self.assertFalse(claim(outward.replace('-x', 'x*x') + SWAP))
        # tight none (the products' slow path): I1 to I3 and I5', no bounded_when, no fields
        none = HEAD.replace('tight=exact bounded_when=abs_le(-x,omega) bounded_exactly',
                            'tight=none bounded_only_when=abs_le(-x,omega)')
        self.assertFalse(claim(none + SWAP))
        self.assertTrue(claim(none.replace('tight=none', 'tight=none bounded_when=abs_le(-x,-1)') + SWAP))
        self.assertTrue(claim(none.replace(' bounded_only_when=abs_le(-x,omega)', '') + SWAP))
        self.assertTrue(claim(none.replace('abs_le(-x,omega)', 'abs_le(x,omega)') + SWAP))
        with self.assertRaises(ir.DescriptionError):
            ir.parse_kernel(none.replace('tight=none', 'tight=none;rel=8*u'), 'toy.kernel')
        # and only in the two-limb family
        self.refused(rules.RULE_U1P, '-', ONE.replace('tight=rounded bounded_when=abs_le(x+y,omega) bounded_exactly',
                                                      'tight=none bounded_only_when=abs_le(x+y,omega)') + U1.SUM)
        # the result of encloses_interval is a state of two limbs (heads one output pair, second limbs
        # another)
        self.assertTrue(claim(HEAD.replace('zuh,zul znh,znl', 'zuh,znh zul,znl') + SWAP))
        # width: a one-limb output, its set the state of the entry
        width = (HEAD.replace('output:        pair zh = zuh znh\noutput:        pair zl = zul znl\n', 'output:        w\n')
                 .replace('ensures:       encloses_interval zuh,zul znh,znl -x x=xuh,xul,xnh,xnl tight=exact '
                          'bounded_when=abs_le(-x,omega) bounded_exactly',
                          'ensures:       width w x x=xuh,xul,xnh,xnl rel=64*u^2 abs=16*eta'))
        body = 'unused:        xul no\nunused:        xnl no\nw = add_ru(xuh, xnh)\n'
        self.assertFalse(claim(width + body))
        self.assertTrue(claim(width.replace('rel=64*u^2', 'rel=64*v^2') + body))
        # member 0: the point 0 of a state
        pred = width.replace('output:        w', 'output:        mask m').replace(
            'width w x x=xuh,xul,xnh,xnl rel=64*u^2 abs=16*eta', 'certain m member 0 x x=xuh,xul,xnh,xnl exact')
        body = 'unused:        xul no\nunused:        xnl no\na = le(0, xnh)\nb = le(0, xuh)\nm = and(a, b)\n'
        self.assertFalse(claim(pred + body))
        self.assertTrue(claim(pred.replace(' exact', '') + body))

    def test_u8(self):
        # The products that feed a sum other than through fma_ru and fms_ru: a barrier each, in the C++
        # printers. Every two-sum of a product (fast_two_sum(p, w): h = p + w, r = p - h) and the
        # product by a number's add_ru(e, mul_ru(Pl, |t|)) are among them; no kernel without a product
        # has one, nor the slow path (the one-limb product sums no product, decision 9).
        fam = family()
        found = {n: rules.contraction_products(k, fam) for n, k in fam.items()}
        self.assertEqual(sorted(n for n, c in found.items() if c), sorted(CALLERS))
        self.assertEqual({len(c) for n, c in found.items() if n not in CALLERS}, {0})
        self.assertIn(('fpu', 'fhu'), found['upward_mul_2'])
        self.assertIn(('fpu', 'fru'), found['upward_mul_2'])
        self.assertIn(('cu', 'wu'), found['upward_mul_num_2'])
        self.assertEqual({n: len(c) for n, c in found.items() if c},
                         {'upward_mul_2': 12, 'upward_mul_num_2': 6, 'upward_mul_sel2_2': 20, 'upward_sqr_2': 4})


# ---------------------------------------------------------------------------------------------
# The interpreter's operations

def num(x):
    """A finite value of the interpreter from a Fraction."""
    from fractions import Fraction
    x = Fraction(x)
    if x == 0:
        return PZERO
    neg = x < 0
    x = abs(x)
    e = 0
    while x.denominator != 1:
        x *= 2
        e -= 1
    return interp.canon(neg, int(x), e)


class Operations(unittest.TestCase):
    F6 = interp.parse_format('fp:6:-14:2')

    def test_sub_ru(self):
        f = self.F6
        self.assertEqual(interp.sub_ru(f, num(1), num('1/1024')), num(1))                  # RU(1 - tiny) = 1
        self.assertEqual(interp.sub_ru(f, num(1), num(1)), PZERO)                          # x - x = +0
        self.assertEqual(interp.sub_ru(f, MZERO, PZERO), MZERO)                            # -0 - +0 = -0
        self.assertEqual(interp.sub_ru(f, (INF, False), (INF, False))[0], NAN)

    def test_fma_ru_one_rounding(self):
        f = self.F6
        a = num('33/32')                                    # 1 + 2^-5
        # a*a = 1 + 2^-4 + 2^-10: RU of the product alone is 1 + 2^-4 + 2^-5 (p = 6), and the sum
        # with -1 - 2^-4 is exactly 2^-10 with one rounding, 2^-5 with two.
        self.assertEqual(interp.fma_ru(f, a, a, num('-17/16')), num('1/1024'))
        self.assertEqual(interp.fms_ru(f, a, a, num('17/16')), num('1/1024'))
        p = interp.mul_ru(f, a, a)
        self.assertEqual(interp.add_ru(f, p, num('-17/16')), num('1/32'))
        # the error of a product rounded upward, exact: RU(ab - RU(ab)) = ab - RU(ab)
        self.assertEqual(interp.fms_ru(f, a, a, p), num('-31/1024'))
        # an exact zero: +0, unless both the product and the addend are zeros of the sign -
        self.assertEqual(interp.fma_ru(f, num(1), num(1), num(-1)), PZERO)
        self.assertEqual(interp.fma_ru(f, MZERO, num(1), MZERO), MZERO)
        self.assertEqual(interp.fma_ru(f, PZERO, num(1), MZERO), PZERO)
        # overflow as add_ru: +inf above, -Omega below
        om = interp.largest(f, False)
        self.assertEqual(interp.fma_ru(f, om, num(2), num(0)), (INF, False))
        self.assertEqual(interp.fma_ru(f, om, num(-2), num(0)), interp.largest(f, True))
        self.assertEqual(interp.fma_ru(f, (INF, False), PZERO, num(1))[0], NAN)
        self.assertEqual(interp.fma_ru(f, (INF, False), num(1), (INF, True))[0], NAN)

    def test_the_minimum(self):
        one, two = num(1), num(2)
        for form in ('sel', 'nm'):
            mn = interp.MIN_FORMS[form]
            self.assertEqual(mn(one, two), one)
            self.assertEqual(mn(two, one), one)
            self.assertEqual(mn(NaN, two), two)                         # a NaN first operand loses
        self.assertEqual(interp.MIN_FORMS['sel'](PZERO, MZERO), MZERO)     # MINPD: the second
        self.assertEqual(interp.MIN_FORMS['sel'](MZERO, PZERO), PZERO)
        self.assertEqual(interp.MIN_FORMS['nm'](PZERO, MZERO), MZERO)      # FMINNM: -0 is smaller
        self.assertEqual(interp.MIN_FORMS['nm'](MZERO, PZERO), MZERO)
        self.assertEqual(interp.MIN_FORMS['nm'](two, NaN), two)

    def test_the_tests_of_bits(self):
        neg_nan, pos_nan = NaN, NaN
        le_cmp, lt_cmp = interp.le0_of('cmp'), interp.lt0_of('cmp')
        self.assertEqual((le_cmp(MZERO), lt_cmp(MZERO), le_cmp(NaN), lt_cmp(NaN)), (True, False, False, False))
        for form in ('bits+', 'bits-'):
            le0, lt0 = interp.le0_of(form), interp.lt0_of(form)
            self.assertEqual((le0(MZERO), lt0(MZERO)), (True, True))       # -0 reads as negative
            self.assertEqual((le0(num(-1)), lt0(num(-1)), le0(num(1)), lt0(num(1))), (True, True, False, False))
            self.assertEqual(le0(PZERO), True)
            self.assertEqual(lt0(neg_nan), form == 'bits-')
        same_cmp, same_bits = interp.same_of('cmp'), interp.same_of('bits')
        self.assertEqual((same_cmp(PZERO, MZERO), same_bits(PZERO, MZERO)), (True, False))
        self.assertEqual((same_cmp(pos_nan, pos_nan), same_bits(pos_nan, pos_nan)), (False, True))

    def test_the_added_properties(self):
        # The properties that two statements assume besides those of every statement (upward-multi.md,
        # decisions 10 and 11) hold of each machine form the interpreter runs: max_nl_nan_ok, a NaN of
        # two NaNs (--max); same_refl_ok, true on one operand twice that is not a NaN, a zero included
        # (--same). The library proves them of its machine forms (IeeeUpwardMax.v, IeeeUpwardBits.v).
        self.assertEqual(set(ir.UPWARD2_ASSUMES), {'max_nl_nan_ok', 'same_refl_ok'})
        for form, mx in interp.MAX_FORMS.items():
            self.assertEqual(mx(NaN, NaN)[0], NAN, form)
        for form in interp.SAME_FORMS:
            same = interp.same_of(form)
            for f in (interp.parse_format('fp:2:-1:1'), self.F6):
                for a in U1.values(f):
                    if a[0] != NAN:
                        self.assertTrue(same(a, a), (form, a))

    def test_the_constant_max(self):
        f = self.F6
        m = interp.Machine(common.kernels())
        self.assertEqual(m._const(f, ir.MAX), interp.largest(f, False))

    def test_the_machine_forms(self):
        ks = common.kernels()
        with self.assertRaises(interp.InterpError):
            interp.Machine(ks, min_form='fmin')
        with self.assertRaises(interp.InterpError):
            interp.Machine(ks, sign_form='bits')
        with self.assertRaises(interp.InterpError):
            interp.Machine(ks, consteval=True).run('upward_add_2', self.F6, [PZERO] * 8)


# ---------------------------------------------------------------------------------------------
# Claims and the Rocq files

class ClaimsAndRocq(unittest.TestCase):
    def test_the_document(self):
        ks = common.kernels()
        doc = json.loads(claims.claims_upward2(ks))
        self.assertEqual([k['name'] for k in doc['kernels']], list(ks.upward2))
        for k in doc['kernels']:
            self.assertEqual(k['rounding'], 'nearest' if k['name'] == 'upward_to_interval_2' else 'upward')
            want = 'unverified' if k.get('ieee_theorem') is None else 'proved'
            self.assertEqual(k['status'], want)
            self.assertEqual(k.get('ieee_status'), want)
        add = next(k for k in doc['kernels'] if k['name'] == 'upward_add_2')
        self.assertEqual(add['requires'], ['upward(xuh, xul, xnh, xnl)', 'upward(yuh, yul, ynh, ynl)'])
        self.assertEqual(add['ensures'][0]['upper'], ['zuh', 'zul'])
        self.assertEqual(add['ensures'][0]['nlower'], ['znh', 'znl'])
        # The document of the other kernels is what it was: no two-limb kernel in it.
        self.assertNotIn('upward_add_2', claims.claims(ks))

    def test_the_oracle_reads_every_claim(self):
        sys.path.insert(0, os.path.join(common.ROOT, 'oracle'))
        from kairn_oracle.claims import load_claims
        c = load_claims(CLAIMS)
        self.assertEqual(c.broken, {})
        self.assertEqual(sorted(c.kernels), NAMES)

    def test_the_audit_is_empty(self):
        # The audit checks the theorem of every proved kernel, and of no other, and the theorem at
        # each format of the C++ types: binary64 (double) and binary32 (float), each at or above the
        # kernel's minimum precision (the premise m <= prec discharged by computation).
        text = upward2.audit(common.kernels())
        proved = sorted(k.ieee_theorem[1] for k in family().values() if k.ieee_theorem is not None)
        printed = sorted(re.findall(r'^Print Assumptions (\S+)\.$', text, re.M))
        formats = [name for name, _, _ in upward2.FORMATS]
        self.assertEqual(formats, ['binary64', 'binary32'])
        self.assertEqual(list(upward_k.IEEE_FORMATS), formats)
        instances = sorted(f'{k.name}_{fmt}' for k in family().values() if k.ieee_theorem is not None for fmt in formats)
        self.assertEqual(printed, sorted(proved + instances))
        for k in family().values():
            if k.ieee_theorem is None:
                continue
            m = k.min_precision or 1
            for name, prec, emax in upward2.FORMATS:
                self.assertGreaterEqual(prec, m, (k.name, name))
                head = f'Definition {k.name}_{name} := '
                self.assertIn(head, text, (k.name, name))
                line = text[text.index(head):].split('.\n')[0]
                self.assertIn(f'{k.ieee_theorem[1]} {prec}%Z {emax}%Z eq_refl eq_refl', line, (k.name, name))
                self.assertEqual(f'(proj1 (Z.leb_le {m} {prec}) eq_refl)' in line, m > 1, (k.name, name))
        if not proved:
            self.assertIn('No statement of the two-limb round-up interval has a theorem yet', text)

    def test_the_added_assumptions(self):
        # `assumes:` adds a binder to the statement of its kernel only: max_nl_nan_ok to the square's,
        # same_refl_ok to that of the form of the functions on arrays (upward-multi.md, decisions 10
        # and 11); every other statement is what it is without the line.
        ks = common.kernels()
        want = {'upward_sqr_2': ('max_nl_nan_ok',), 'upward_mul_sel2_2': ('same_refl_ok',)}
        binder = {'max_nl_nan_ok': '(max_nl_nan_ok_ : max_nl_nan_ok prec emax max_nl)',
                  'same_refl_ok': '(same_refl_ok_ : same_refl_ok prec emax same)'}
        for name, k in family().items():
            self.assertEqual(k.assumes, want.get(name, ()), name)
            lines = upward2.kernel_statement(k, ks)
            bare = upward2.kernel_statement(dataclasses.replace(k, assumes=()), ks)
            added = [f'         {binder[p]}' for p in k.assumes]
            # the binders end with a comma, which moves to an added binder printed last

            def strip(ls):
                return [ln.rstrip(',') for ln in ls]
            self.assertEqual([ln for ln in strip(lines) if ln not in added], strip(bare), name)
            self.assertEqual(len(lines), len(bare) + len(added), name)
            text = '\n'.join(lines)
            for p in ir.UPWARD2_ASSUMES:
                self.assertEqual(binder[p] in text, p in k.assumes, (name, p))
        # each is a property of the library, defined beside the property every statement assumes
        with open(os.path.join(common.ROOT, 'proofs', 'theories', 'IeeeUpwardOperations.v'), encoding='utf-8') as f:
            lib = f.read()
        for p, op in ir.UPWARD2_ASSUMES.items():
            self.assertRegex(lib, rf'Definition {p} \(\w+ : float -> float -> \w+\) : Prop :=', p)
        # of one limb (stage S1), the magnitude's statement only, max_nl_nan_ok: the maximum of the
        # empty set's two NaN lanes is a NaN, which max_nl_ok leaves free (upward.md, "The exact
        # operations of stage S1")
        for name, k in ks.upward.items():
            self.assertEqual(k.assumes, ('max_nl_nan_ok',) if name == 'upward_magnitude_1' else (), name)
            self.assertEqual(binder['max_nl_nan_ok'] in '\n'.join(upward.kernel_statement(k, ks)),
                             bool(k.assumes), name)
        # the line is refused outside the family, with a property it does not know, of one limb with a
        # property other than max_nl_nan_ok, and with a property of an operation the kernel does not
        # use (of one limb, when its statement is printed)
        with self.assertRaises(ir.DescriptionError):
            ir.parse_kernel(ONE + 'assumes:       same_refl_ok\n', 'toy.kernel')
        one = ir.parse_kernel(ONE + 'assumes:       max_nl_nan_ok\n', 'toy.kernel')
        with self.assertRaisesRegex(upward.PrintError, 'does not use'):
            upward.kernel_statement(one, ks)
        with self.assertRaises(ir.DescriptionError):
            ir.parse_kernel(HEAD + 'assumes:       min_nl_nan_ok\n' + SWAP, 'toy.kernel')
        with self.assertRaises(ir.DescriptionError):
            ir.parse_kernel(HEAD + 'assumes:       same_refl_ok same_refl_ok\n' + SWAP, 'toy.kernel')
        toy = ir.parse_kernel(HEAD + 'assumes:       max_nl_nan_ok\n' + SWAP, 'toy.kernel')
        upward2.kernel_statement(dataclasses.replace(toy, assumes=()), ks)
        with self.assertRaisesRegex(upward2.PrintError, 'does not use'):
            upward2.kernel_statement(toy, ks)

    def test_the_sum_is_the_page(self):
        # The statement of upward_add_2 is the design page's but for the comments: the same binders in
        # the same order (the NaN function of abs among them, which the sum's specials use:
        # |zh| < Omega), the same hypotheses and the same five claims.
        with open(PAGE, encoding='utf-8') as f:
            page = f.read()
        block = page[page.index('Definition upward_add_2_spec'):]
        block = block[:block.index('```')]
        block = re.sub(r'\(\* I[0-9]\S* \*\)', '', block)
        mine = '\n'.join(upward2.kernel_statement(family()['upward_add_2'], common.kernels())[1:])

        def norm(t):
            return re.sub(r'\s+', ' ', t).replace('( ', '(').replace(' )', ')').strip()
        self.assertEqual(norm(mine), norm(block))

    def test_no_existing_file_changes(self):
        # Every generated file of the other kernels and of the one-limb family is byte for byte what
        # build writes, and build writes the two-limb files of their own.
        ks = common.kernels()
        files = build.outputs(ks)
        self.assertEqual(build.compare(common.ROOT, files), [])
        for path in ('proofs/gen/Upward2Model.v', 'proofs/gen/Upward2Statements.v', 'proofs/gen/Upward2Audit.v',
                     'gen/claims_upward2.json'):
            self.assertIn(path, files)
        # without the two-limb kernels, every other file is the same (the four-limb family's too, which
        # calls no two-limb kernel)
        bare = ir.ordered(dict(ks), getattr(ks, 'folds', {}), ks.upward, {}, ks.upward4)
        other = build.outputs(bare)
        for path, text in other.items():
            if 'upward2' not in path.lower():     # the family's own files, of the proofs and of C++
                self.assertEqual(files[path], text, path)


# ---------------------------------------------------------------------------------------------
# The states of the small formats

def unbounded(f):
    """The format f with no overflow in sight: for the predecessors of the invariant (ru_real)."""
    return interp.Format('u', f.p, f.qmin, f.qmax + 64)


EMPTIES = [(NaN, a, NaN, b) for a in (NaN, PZERO, MZERO) for b in (NaN, PZERO, MZERO)]


class States:
    """The canonical values of a format, for the cases of the runs: the bounds of a state of two
    limbs (upward-multi.md, "Values": an upper pair, or +inf and a zero of either sign), the states
    (the empty set in each of its forms, and every two bounds of a nonempty interval), the
    canonical values of two limbs of the default type and its intervals, and the states of one
    limb."""

    def __init__(self, f):
        self.f = f
        self.g = g = unbounded(f)
        self.values = U1.values(f)
        self.fin = fin = sorted((v for v in self.values if v[0] == NUM), key=U1.exact)
        self.ex = ex = [U1.exact(v) for v in fin]
        omega = U1.exact(interp.largest(f, False))
        # upper pairs (h, l): l <= 0 and h + l > pred(h) in the format with no largest number (so
        # that RU(h + l) = h), and l zero at a head +-Omega
        self.lows = {}
        for h in fin:
            H = U1.exact(h)
            if abs(H) == omega:
                lo, hi = bisect_left(ex, 0), bisect_right(ex, 0)
            else:
                d = U1.exact(interp.pred(g, h)) - H
                lo, hi = bisect_right(ex, d), bisect_right(ex, 0)
            self.lows[h] = (lo, hi)
        self.bounds = [(h, fin[i]) for h in fin for i in range(*self.lows[h])]
        self.bounds += [((INF, False), PZERO), ((INF, False), MZERO)]
        self.bvals = [self.value(b) for b in self.bounds]
        self.sorted_bvals = sorted(self.bvals)

    def value(self, b):
        h, l = b
        return math.inf if h[0] == INF else U1.exact(h) + U1.exact(l)

    # The states, in slices: slice 0 the empty set, slice i the states of upper bound i - 1.
    def state_slices(self):
        return len(self.bounds) + 1

    def state_count(self):
        n = len(self.bounds)
        return len(EMPTIES) + sum(n - bisect_left(self.sorted_bvals, -uv) for uv in self.bvals)

    def states(self, lo=0, hi=None):
        for i in range(lo, self.state_slices() if hi is None else hi):
            if i == 0:
                yield from EMPTIES
                continue
            (uh, ul), uv = self.bounds[i - 1], self.bvals[i - 1]
            for (nh, nl), nv in zip(self.bounds, self.bvals):
                if -nv <= uv:
                    yield (uh, ul, nh, nl)

    def random_state(self, rnd):
        if rnd.random() < 0.02:
            return rnd.choice(EMPTIES)
        while True:
            u, n = self.random_bound(rnd), self.random_bound(rnd)
            if -self.value(n) <= self.value(u):
                return (u[0], u[1], n[0], n[1])

    def random_bound(self, rnd):
        r = rnd.random()
        if r < 0.03:
            return ((INF, False), rnd.choice((PZERO, MZERO)))
        if r < 0.06:
            h = interp.largest(self.f, rnd.random() < 0.5)
        elif r < 0.2:
            # a head near 1 or near a power of two: the second limbs of every magnitude below it
            h = rnd.choice(self.fin[len(self.fin) // 2 - 8:len(self.fin) // 2 + 8])
        else:
            h = rnd.choice(self.fin)
        lo, hi = self.lows[h]
        if rnd.random() < 0.15:
            return (h, rnd.choice((PZERO, MZERO)))
        return (h, self.fin[rnd.randrange(lo, hi)])

    def pairs(self):
        """The finite canonical values of two limbs of the default type: x0 = RN(x0 + x1)."""
        return [(a, b) for a in self.fin for b in self.fin if interp.eq(interp.add(self.g, a, b), a)]

    def default_intervals(self):
        """Every canonical default interval of two limbs: the empty set ((+inf, +0), (-inf, +0)) and
        [lo, hi] with lo <= hi, lo < +inf, hi > -inf, an infinity followed by +0 or -0."""
        vals = [(p, self.pair_value(p)) for p in self.pairs()]
        vals += [(((INF, neg), z), -math.inf if neg else math.inf) for neg in (False, True) for z in (PZERO, MZERO)]
        out = [(((INF, False), PZERO), ((INF, True), PZERO))]
        out += [(a, b) for a, av in vals for b, bv in vals if av <= bv and av != math.inf and bv != -math.inf]
        return out

    def random_default(self, rnd):
        if rnd.random() < 0.02:
            return (((INF, False), PZERO), ((INF, True), PZERO))
        while True:
            a, b = (self.random_pair(rnd) for _ in range(2))
            va, vb = (self.pair_value(p) for p in (a, b))
            if va <= vb and va != math.inf and vb != -math.inf:
                return (a, b)

    def random_pair(self, rnd):
        if rnd.random() < 0.04:
            return ((INF, rnd.random() < 0.5), rnd.choice((PZERO, MZERO)))
        a = rnd.choice(self.fin)
        if rnd.random() < 0.1:
            return (a, rnd.choice((PZERO, MZERO)))
        # a second limb at most about half an ulp of a: those of x0 = RN(x0 + x1), and the ties
        # beside them, of which the canonical form keeps those of an even x0
        bound = abs(U1.exact(a)) / 2 ** (self.f.p - 1)
        lo, hi = bisect_left(self.ex, -bound), bisect_right(self.ex, bound)
        while True:
            b = self.fin[rnd.randrange(lo, hi)]
            if interp.eq(interp.add(self.g, a, b), a):
                return (a, b)

    def one_limb_states(self):
        """Every canonical state of one limb (test_upward.states), computed once."""
        if not hasattr(self, '_one'):
            self._one = U1.states(self.f)
        return self._one

    @staticmethod
    def pair_value(p):
        h, l = p
        if h[0] == INF:
            return -math.inf if h[1] else math.inf
        return U1.exact(h) + U1.exact(l)


class Group:
    """The cases of some inputs of a kernel (names, a tuple), in slices: count the number of cases,
    slices the number of slices, cases(lo, hi) those of the slices lo to hi."""

    def __init__(self, names, slices, count, cases):
        self.names, self.slices, self.count, self.cases = names, slices, count, cases


def listed(names, items):
    items = list(items)
    return Group(names, len(items), len(items), lambda lo, hi: iter(items[lo:hi]))


def groups(k, S):
    """The inputs of k as groups of cases: a state of two limbs as its four inputs (uh, ul, nh, nl,
    the names of the requirement), a default interval of two limbs as its four, a state of one limb
    as its two, any other input every value of the format."""
    out, taken = [], set()
    for r in k.requires:
        if r[0] == ir.UPWARD and len(r) == 5:
            out.append(Group(r[1:], S.state_slices(), S.state_count(), S.states))
        elif r[0] == ir.UPWARD:
            out.append(listed(r[1:], S.one_limb_states()))
        elif r[0] == 'interval':
            gs = {g.name: g for g in k.inputs}
            names = tuple(gs[r[1]].limbs) + tuple(gs[r[2]].limbs)
            out.append(listed(names, (a + b for a, b in S.default_intervals())))
        taken |= set(out[-1].names)
    for v in k.input_limbs:
        if v not in taken:
            out.append(listed((v,), ((x,) for x in S.values)))
    return out


def random_case(k, S, rnd):
    """One random case of k: {input: value}, each group drawn as groups() lists them."""
    given = {}
    for r in k.requires:
        if r[0] == ir.UPWARD and len(r) == 5:
            given.update(zip(r[1:], S.random_state(rnd)))
        elif r[0] == ir.UPWARD:
            given.update(zip(r[1:], rnd.choice(S.one_limb_states())))
        elif r[0] == 'interval':
            gs = {g.name: g for g in k.inputs}
            a, b = S.random_default(rnd)
            given.update(zip(tuple(gs[r[1]].limbs) + tuple(gs[r[2]].limbs), a + b))
    for v in k.input_limbs:
        if v not in given:
            given[v] = rnd.choice(S.values)
    return given


def case_count(name, fmt):
    """The number of cases of every case of the kernel on the format, in one machine form."""
    gs = groups(common.kernels().upward2[name], states_of(fmt))
    return math.prod(g.count for g in gs)


# The machine forms (interp.Machine): max_nl and min_nl as MAXPD and MINPD (sel) or as FMAXNM and
# FMINNM (nm); le0 and lt0 as IEEE comparisons (cmp) or tests of the sign bit, a NaN read with
# either sign (bits+, bits-); same as an IEEE comparison (cmp) or a test of equal bits (bits).
FORMS = {'max': ('sel', 'nm'), 'min': ('sel', 'nm'), 'sign': interp.SIGN_FORMS, 'same': interp.SAME_FORMS}
OPS_OF_FORM = {'max': ('max_nl',), 'min': ('min_nl',), 'sign': ('le0', 'lt0'), 'same': ('same',)}


def forms_of(name):
    """Every combination of the machine forms of the operations the kernel computes (its calls
    included): [{'max': ..., 'min': ..., 'sign': ..., 'same': ...}]."""
    ks = common.kernels()
    ops = {p.op for p in ir.prims(ks.upward2[name], ks.upward2)}
    axes = [(key, FORMS[key] if set(OPS_OF_FORM[key]) & ops else FORMS[key][:1]) for key in FORMS]
    return [dict(zip([a for a, _ in axes], c)) for c in itertools.product(*(v for _, v in axes))]


def machine(form):
    return interp.Machine(common.kernels(), max_form=form['max'], min_form=form['min'], sign_form=form['sign'],
                          same_form=form['same'])


def form_text(form):
    return ' '.join(f'--{k} {v}' for k, v in form.items())


_states = {}


def states_of(fmt):
    if fmt not in _states:
        _states[fmt] = States(interp.parse_format(fmt))
    return _states[fmt]


def lines(job):
    """The interpreter's completed lines of a piece of a run, as `kairn-gen interp` writes them:
    every case (lo to hi of the first operand's cases, all the others), or `count` samples of the
    seed."""
    name, fmt, form, mode, a, b = job
    ks = common.kernels()
    k = ks.upward2[name]
    f = interp.parse_format(fmt)
    S = states_of(fmt)
    m = machine(form)
    text = {}

    def limb(v):
        if v not in text:
            text[v] = interp.format_limb(v)
        return text[v]
    kinds = k.output_kinds

    def line(given):
        args = [given[v] for v in k.input_limbs]
        out = m.run(name, f, args)
        return f'{name} {fmt} ' + ' '.join(limb(x) for x in args) + ' -> ' + ' '.join(
            interp.format_mask(v) if kind == ir.MASK else limb(v) for v, kind in zip(out, kinds))
    if mode == 'every':
        gs = groups(k, S)
        rest = [list(g.cases(0, g.slices)) for g in gs[1:]]
        for first in gs[0].cases(a, b):
            for others in itertools.product(*rest):
                given = {}
                for g, vals in zip(gs, (first,) + others):
                    given.update(zip(g.names, vals))
                yield line(given)
    else:
        rnd = random.Random(f'{name} {fmt} {a}')
        for _ in range(b):
            yield line(random_case(k, S, rnd))


ORACLE = os.path.join(common.ROOT, 'oracle', 'kairn-oracle')


def check_command(ignore_min_precision):
    return [sys.executable, ORACLE, 'check', '--claims', CLAIMS, '--fail-on-suspicious', '--expect-valid'] + \
        (['--ignore-min-precision'] if ignore_min_precision else [])


def piece(job):
    """One piece judged by the oracle's command line in a process of its own, in scope when the format
    is at the kernel's minimum precision, with --ignore-min-precision below: (lines, verdict, the
    oracle's report)."""
    name, fmt = job[:2]
    low = interp.parse_format(fmt).p < common.kernels().upward2[name].min_precision
    n, buf = 0, []
    with tempfile.TemporaryFile() as out:
        p = subprocess.Popen(check_command(low), stdin=subprocess.PIPE, stdout=out, stderr=subprocess.STDOUT)
        try:
            for ln in lines(job):
                buf.append(ln)
                n += 1
                if len(buf) == 4096:
                    p.stdin.write(('\n'.join(buf) + '\n').encode('ascii'))
                    buf.clear()
            if buf:
                p.stdin.write(('\n'.join(buf) + '\n').encode('ascii'))
            p.stdin.close()
        except BrokenPipeError:
            pass
        status = p.wait()
        out.seek(0)
        report = out.read().decode('ascii', 'replace')
    return n, verdict(status, report, low), report


# Below a kernel's minimum precision the statements claim nothing (their hypothesis on prec); the
# runs judge every claim there all the same, and fail on any failure but those of the constants of
# the page: I4' and I5' (the oracle's I4 and I5' of encloses_interval) and the width's distance
# (width), which are counted apart (UNCLAIMED). The products fail I4' there wherever an operand inside
# bounded_when reaches the slow path, of the one-limb product's accuracy (decision 9 of the design
# page; SlowPath counts those cases: on the formats of precision 1 and 2), the heads rounding up so
# far (a factor up to 1 + 2^(1-p)) that a leading product reaches Omega; upward_sqr_2 there takes
# the slow path's product of x and x, which does not know the two operands are one, and gives a
# lower bound below 0 (fp:2:-3:2, x = [-2.5, 0.5]: [-1.5, 12]). From precision 4 on the leading
# products stay below Omega wherever bounded_when holds (the argument above CALLERS).
UNCLAIMED_BELOW = {'I4', "I5'", 'width'}
FAILED_TAG = re.compile(r'^\s+\d+\s+failed (\S+)\s*$', re.M)
SUMMARY = re.compile(r' cases: \d+ passed, \d+ failed, (\d+) invalid, .*?\), (\d+) suspicious,')


def verdict(status, report, low):
    """'pass'; 'unclaimed', below the minimum precision, when the only failures are of
    UNCLAIMED_BELOW (none invalid, none suspicious); else 'fail'."""
    if status == 0:
        return 'pass'
    if not low or 'CLAIMS ERROR' in report:
        return 'fail'
    tags, sums = set(FAILED_TAG.findall(report)), SUMMARY.findall(report)
    if tags and tags <= UNCLAIMED_BELOW and sums and all(a == '0' and b == '0' for a, b in sums):
        return 'unclaimed'
    return 'fail'


_pool = None


def run(jobs):
    """The pieces side by side: {(kernel, format, form text): lines}, [the reports of failed pieces],
    [the reports of the pieces with failures UNCLAIMED_BELOW only]."""
    global _pool
    if _pool is None:
        _pool = ProcessPoolExecutor(max_workers=common.workers(2))
    out, failed, unclaimed = {}, [], []
    for job, (n, v, report) in zip(jobs, _pool.map(piece, jobs)):
        key = (job[0], job[1], form_text(job[2]))
        out[key] = out.get(key, 0) + n
        if v != 'pass':
            text = f'{job[0]} {job[1]} {form_text(job[2])} {job[3]} {job[4]}..{job[5]}: {v}\n' + report[-4000:]
            (failed if v == 'fail' else unclaimed).append(text)
    return out, failed, unclaimed


def every_jobs(cases, piece_lines=200_000):
    """The pieces of every case of each (kernel, format) of cases, in each machine form."""
    jobs = []
    for name, fmt in cases:
        gs = groups(common.kernels().upward2[name], states_of(fmt))
        total = math.prod(g.count for g in gs)
        step = max(1, gs[0].slices * piece_lines // max(1, total))
        for form in forms_of(name):
            jobs += [(name, fmt, form, 'every', lo, min(gs[0].slices, lo + step))
                     for lo in range(0, gs[0].slices, step)]
    return jobs


def sample_jobs(names, fmts, count, piece_lines=100_000):
    jobs = []
    for fmt in fmts:
        for name in names:
            forms = forms_of(name)
            per = max(1, count // len(forms))
            for i, form in enumerate(forms):
                for s in range(0, per, piece_lines):
                    jobs.append((name, fmt, form, 'sample', f'{i}:{s}', min(piece_lines, per - s)))
    return jobs


# Every case: the formats of the statements (qmax >= 1, qmin = 3 - qmax - 2p) where every case of the
# kernel in every machine form is a run of reasonable time (case_count): of precision 1 and 2 every
# kernel; of precision 2 (qmax 2), 3 and 4 the kernels of one state or of one state and a number;
# the constructors to precision 8. The quick suite runs the first format.
ONE_STATE = ('upward_neg_2', 'upward_sqr_2', 'upward_width_2', 'upward_radius_2', 'upward_bounds_2',
             'upward_empty_2', 'upward_positive_2', 'upward_negative_2', 'upward_zero_2', 'upward_to_interval_2',
             'upward_to_upward1_2',
             # Stage S1: the exact operations of one state.
             'upward_abs_2', 'upward_common_2')
NUMBER = ('upward_add_num_2', 'upward_mul_num_2', 'upward_from_interval_2')
MAKERS = ('upward_make_2', 'upward_from_upward1_2')
EVERY = ([(n, f) for f in U1.formats((1, 1), (1, 2), (2, 1)) for n in NAMES] +
         [(n, f) for f in U1.formats((2, 2), (3, 1)) for n in ONE_STATE + NUMBER + MAKERS] +
         [(n, f) for f in U1.formats((4, 1)) for n in ONE_STATE + MAKERS] +
         [(n, f) for f in U1.formats((5, 1), (6, 1), (7, 1), (8, 1)) for n in MAKERS])
EVERY_QUICK = [(n, f) for n, f in EVERY if f == U1.formats((1, 1))[0]]
# Samples: the formats of precision 3 to 8 of the design page, every kernel, the cases drawn from
# every canonical state (random_case); the quick suite two of them.
SAMPLED = U1.formats((3, 1), (4, 1), (5, 2), (6, 1), (6, 3), (7, 1), (7, 2), (8, 1), (8, 4))
SAMPLED_QUICK = U1.formats((6, 1), (7, 1))
SAMPLES = int(os.environ.get('KAIRN_GEN_UPWARD2_SAMPLES') or common.size(2_000, 300_000))


class Oracle(unittest.TestCase):
    """Every kernel through the interpreter, judged by the oracle in exact arithmetic: in scope from
    its minimum precision, and below it with --ignore-min-precision, where only the failures of the
    constants of the page (UNCLAIMED_BELOW) are not failures of the run."""

    def check(self, jobs):
        found, failed, _ = run(jobs)
        self.assertEqual(failed[:3], [], f'{len(failed)} pieces failed')
        return found

    def test_every_case(self):
        cases = EVERY if common.FULL else EVERY_QUICK
        found = self.check(every_jobs(cases))
        self.assertEqual({k[0] for k in found}, set(NAMES))
        for (name, fmt) in cases:
            self.assertEqual(sum(n for k, n in found.items() if k[:2] == (name, fmt)),
                             case_count(name, fmt) * len(forms_of(name)), (name, fmt))

    def test_samples(self):
        fmts = SAMPLED if common.FULL else SAMPLED_QUICK
        found = self.check(sample_jobs(NAMES, fmts, SAMPLES))
        self.assertEqual({k[0] for k in found}, set(NAMES))

    def test_the_lines_are_the_interpreters(self):
        # The pieces are what `kairn-gen interp` completes for the same requests, in its machine forms.
        name = 'upward_mul_2'
        form = {'max': 'nm', 'min': 'sel', 'sign': 'bits-', 'same': 'bits'}
        done = list(lines((name, 'fp:6:-10:1', form, 'sample', 'x', 300)))
        requests = '\n'.join(ln.split(' -> ')[0] for ln in done) + '\n'
        r = subprocess.run([sys.executable, os.path.join(common.GEN, 'kairn-gen'), 'interp'] + form_text(form).split(),
                           input=requests, capture_output=True, text=True)
        self.assertEqual(r.stdout, '\n'.join(done) + '\n', r.stderr)

    def test_the_oracle_catches_faults(self):
        # A result one step too narrow, a lower bound read without its negation, a second limb that
        # breaks the invariant, a width below the exact one: each fails.
        def judged(line, low=False):
            r = subprocess.run(check_command(low), input=line + '\n', capture_output=True, text=True)
            return r.returncode
        f = 'fp:6:-10:1'
        one = interp.format_limb(num(1))
        mone = interp.format_limb(num(-1))
        z = interp.format_limb(PZERO)
        # [1, 1] + [1, 1] = [2, 2]
        x = f'{one} {mone} {z} {z}'
        good = f'upward_add_2 {f} {x} {x} -> {interp.format_limb(num(2))} {interp.format_limb(num(-2))} {z} {z}'
        self.assertEqual(judged(good), 0)
        self.assertNotEqual(judged(good.replace(f'-> {interp.format_limb(num(2))}', f'-> {interp.format_limb(num("63/32"))}')), 0)
        self.assertNotEqual(judged(good.replace(f'{interp.format_limb(num(-2))} {z} {z}',
                                                f'{interp.format_limb(num(2))} {z} {z}')), 0)
        self.assertNotEqual(judged(good.replace(f'{interp.format_limb(num(-2))} {z} {z}',
                                                f'{interp.format_limb(num(-2))} {one} {z}')), 0)
        w = f'upward_width_2 {f} {interp.format_limb(num(2))} {mone} {z} {z} -> {interp.format_limb(num("1/2"))}'
        self.assertNotEqual(judged(w), 0)
        self.assertEqual(judged(w.replace(interp.format_limb(num('1/2')), one)), 0)

    def test_the_arrays_product_near_omega(self):
        # The fault of decision 12 of the design page, kept as a regression: on these operands of
        # fp:7:-12:1 (Omega = 254), x = [111/4 + 127/512, 28] and y = [71/8 + 127/1024, 9], the
        # candidate of the two lower bounds (both heads negative) rounds its head p + w to Omega with
        # the second limb -31/16, so the listing before its repair returned the upper bound (Omega,
        # -31/16), not a canonical pair (I1). In every machine form the repaired `ok` reads that head
        # (the leading products pass), the element takes the scalar product upward_mul_2, and the
        # oracle judges the result.
        name, fmt = 'upward_mul_sel2_2', 'fp:7:-12:1'
        f = interp.parse_format(fmt)
        k = family()[name]
        given = {'xuh': num(28), 'xul': PZERO, 'xnh': num(Fraction(-111, 4)), 'xnl': num(Fraction(-127, 512)),
                 'yuh': num(9), 'yul': PZERO, 'ynh': num(Fraction(-71, 8)), 'ynl': num(Fraction(-127, 1024))}
        args = [given[v] for v in k.input_limbs]
        omega = interp.largest(f, False)
        for form in forms_of(name):
            v = machine(form).values(name, f, args)
            # what the fast path computes: the upper bound (Omega, -31/16)
            self.assertEqual((v['fhu'], v['flu']), (omega, num(Fraction(-31, 16))), form)
            self.assertEqual((v['zmhu'], v['zmlu']), (omega, num(Fraction(-31, 16))), form)
            self.assertFalse(v['ou'] or v['on'], form)
            self.assertTrue(v['hu'], form)
            self.assertFalse(v['ok'], form)
            out = [v[n] for n in ('zuh', 'znh', 'zul', 'znl')]
            self.assertEqual(out, [v[n] for n in ('suh', 'snh', 'sul', 'snl')], form)
            self.assertEqual(out, [num(252), num(-250), PZERO, num(Fraction(-15, 8))], form)
            line = (f'{name} {fmt} ' + ' '.join(interp.format_limb(a) for a in args) + ' -> ' +
                    ' '.join(interp.format_limb(a) for a in out))
            r = subprocess.run(check_command(False), input=line + '\n', capture_output=True, text=True)
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)


# ---------------------------------------------------------------------------------------------
# The products' slow path inside the hypothesis of their I4'

# The products whose fix-up is upward_mul_special_2 (decision 9 of the design page: the one-limb
# product on the first limbs, I1 to I3 and I5' only, no distance to the exact range). Each keeps its
# I4' (tight outward, when=bounded_when) because no operand inside bounded_when reaches the slow
# path from precision 4 on: the fix-ups test only leading products, each a product of the heads of
# two bounds (of a number t), a head h of a bound v at most |v| (1 + 2^(1-p)) in magnitude, and
# bounded_when bounds every product of two bounds by 2^(emax-1); so |Ph Qh| <= 2^(emax-1) (1 +
# 2^(1-p))^2, which is at most pred(Omega) = 2^emax (1 - 2^(1-p)) when e = 2^(1-p) has e^2 + 4e <= 1,
# from precision 4 on (an argument, not a proof: the proof is step M7's). The test below counts the
# cases inside bounded_when that reach the slow path, per kernel and format, below precision 4 too.
#
# The arrays' product upward_mul_sel2_2 takes its fix-up upward_mul_2 also where the head of one of
# its four candidates is not below MAX in magnitude (decision 12 of the design page: near overflow a
# candidate of two negative heads can round its head to Omega with a nonzero second limb). Those
# heads read the second limbs: its decision is in two parts, the leading products' (ou, on, the
# heads only, judged per group of states as above) and the candidates' heads (hu, hn, judged case by
# case where a lane of the format can fail it: big_lanes). The test counts the cases inside
# bounded_when that take the fix-up on the candidates' heads alone; the same bound as above keeps a
# candidate's head, within a few units of the last place of the exact product, below MAX.
CALLERS = ('upward_mul_2', 'upward_mul_sel2_2', 'upward_sqr_2', 'upward_mul_num_2')
DECISIONS = {'upward_mul_2': ('ok', 'okz'), 'upward_mul_sel2_2': ('ou', 'on'), 'upward_sqr_2': ('ok',),
             'upward_mul_num_2': ('ok',)}
# The arrays' product: the tests of its candidates' heads, and each candidate as the names of its
# head, the head and the second limb of its bound of x, of its bound of y (or its negation).
HEADS = ('hu', 'hn')
CANDIDATES = (('fhu', 'pahu', 'palu', 'qahu', 'qalu'), ('fhn', 'pahn', 'paln', 'qahn', 'qaln'),
              ('khu', 'pbhu', 'pblu', 'qbhu', 'qblu'), ('khn', 'pbhn', 'pbln', 'qbhn', 'qbln'))


def cone(k, names):
    """The inputs and the operations the values names of k are computed from."""
    deps = {v: (frozenset([v]), frozenset()) for v in k.input_limbs}
    for s in k.body:
        ins, ops = set(), {s.op}
        for a in s.args:
            if not a.const:
                ins |= deps[a.name][0]
                ops |= deps[a.name][1]
        for t in s.dsts:
            deps[t] = (frozenset(ins), frozenset(ops))
    return (set().union(*(deps[n][0] for n in names)), set().union(*(deps[n][1] for n in names)))


def decision_forms(name):
    """Every combination of the machine forms of the operations the product's decisions are computed
    from (those of the upward_mul_2 that upward_mul_sel2_2 falls back on included)."""
    fam = family()
    ops = cone(fam[name], DECISIONS[name])[1]
    if name == 'upward_mul_sel2_2':
        ops |= cone(fam['upward_mul_2'], DECISIONS['upward_mul_2'])[1]
    axes = [(key, FORMS[key] if set(OPS_OF_FORM[key]) & ops else FORMS[key][:1]) for key in FORMS]
    return [dict(zip([a for a, _ in axes], c)) for c in itertools.product(*(v for _, v in axes))]


def magnitude(st):
    """max(|a|, |b|) of a bounded state (uh, ul, nh, nl) in the order of the requirement, None for the
    empty set and an unbounded state."""
    uh, ul, nh, nl = st
    if uh[0] != NUM or nh[0] != NUM:
        return None
    return max(abs(U1.exact(uh) + U1.exact(ul)), abs(U1.exact(nh) + U1.exact(nl)))


def head_groups(S):
    """The bounded states of the format by their heads (uh, nh), zeros of each sign apart: {heads:
    (the sorted magnitudes, a state of the least)}."""
    out = {}
    for st in S.states(1):
        mag = magnitude(st)
        if mag is not None:
            out.setdefault((st[0], st[2]), []).append((mag, st))
    return {h: ([m for m, _ in sorted(v, key=lambda e: e[0])], min(v, key=lambda e: e[0])[1]) for h, v in out.items()}


def threshold(f):
    """The limit of bounded_when=abs_le(SET,-1): 2^(emax-1) = 2^(qmax+p-1)."""
    return Fraction(2) ** (f.qmax + f.p - 1)


def within(mags, limit):
    """How many of the sorted magnitudes are at most limit (None: no limit)."""
    return len(mags) if limit is None else bisect_right(mags, limit)


def arguments(k, sts, t=None):
    """The inputs of the product k in the order of its input limbs: the states sts (each in the order
    of its requirement) and the number t."""
    given = {}
    for r, st in zip(k.requires, sts):
        given.update(zip(r[1:], st))
    for v in k.input_limbs:
        given.setdefault(v, t)
    return [given[v] for v in k.input_limbs]


def slow_path(m, name, f, args):
    """(fallback, special, heads) of a product on these inputs: whether its listing takes its fix-up,
    whether the case reaches upward_mul_special_2 (for the arrays' product through upward_mul_2, its
    fix-up), and whether the arrays' product takes its fix-up on its candidates' heads alone. The
    fix-ups: upward_mul_2 selects the slow path where neither `ok` (one candidate per lane, no
    leading product big) nor `okz` (both operands contain zero, no leading product of the two
    candidates big) holds; upward_mul_sel2_2 takes upward_mul_2 where `ok` fails (a leading product
    or a candidate's head big); upward_sqr_2 and upward_mul_num_2 take the slow path where `ok`
    fails. (Until step M8 of the design page, in upward2_compare.py, removed with the experimental
    header it compared.)"""
    if name == 'upward_mul_special_2':
        return True, True, False
    v = m.values(name, f, args)
    if name == 'upward_mul_2':
        s = not v['ok'] and not v['okz']
        return s, s, False
    if name == 'upward_mul_sel2_2':
        if v['ok']:
            return False, False, False
        return True, slow_path(m, 'upward_mul_2', f, args)[1], not (v['ou'] or v['on'])
    if name in ('upward_sqr_2', 'upward_mul_num_2'):
        return (not v['ok'],) * 2 + (False,)
    raise ValueError(f'{name} is no product')


def lane_head(f, ph, pl, qh, ql):
    """The head of a lane of the products on the pairs (ph, pl) and (qh, ql), as the listings compute
    it: RU(p + w), p = RU(ph qh), w = RU(RU(ph qh - p) + RU(ph ql + RU(pl qh + RU(pl ql))))."""
    p = interp.mul_ru(f, ph, qh)
    x = interp.fms_ru(f, ph, qh, p)
    c = interp.fma_ru(f, ph, ql, interp.fma_ru(f, pl, qh, interp.mul_ru(f, pl, ql)))
    return interp.add_ru(f, p, interp.add_ru(f, x, c))


_big_lanes = {}


def big_lanes(fmt):
    """The lanes of two bounds inside bounded_when whose head is not below MAX in magnitude:
    {(the head of the bound of x, the head of the bound of y)}, over every two finite bounds (h, l)
    of the format, the second negated or not, the product of whose values is at most 2^(emax-1) in
    magnitude. A candidate of the arrays' product on a case inside bounded_when is such a lane (a
    bound of each operand, the second negated or not, the product of their magnitudes at most the
    case's): the case can take the fix-up on its candidates' heads only if the heads of its operands
    are those of one of these lanes."""
    if fmt not in _big_lanes:
        f = interp.parse_format(fmt)
        S = states_of(fmt)
        T = threshold(f)
        big = interp.largest(f, False)
        fin = sorted(((b, abs(v)) for b, v in zip(S.bounds, S.bvals) if v != math.inf), key=lambda e: e[1])
        mags = [v for _, v in fin]
        out = set()
        for bx, vx in fin:
            for by, _ in fin[:within(mags, T / vx if vx else None)]:
                for qh, ql in (by, (interp.neg(by[0]), interp.neg(by[1]))):
                    if not interp.lt(interp.absolute(lane_head(f, bx[0], bx[1], qh, ql)), big):
                        out.add((bx[0], by[0]))
        _big_lanes[fmt] = out
    return _big_lanes[fmt]


_group_states = {}


def group_states(fmt):
    """The bounded states of the format by their heads (uh, nh): {heads: [(magnitude, state)]}."""
    if fmt not in _group_states:
        out = {}
        for st in states_of(fmt).states(1):
            mag = magnitude(st)
            if mag is not None:
                out.setdefault((st[0], st[2]), []).append((mag, st))
        _group_states[fmt] = out
    return _group_states[fmt]


def heads_cases(m, k, f, fmt, sx, sy):
    """The cases inside bounded_when of the operands of the heads of the states sx and sy on which
    the arrays' product takes its fix-up (its leading products passing, as they do for every case of
    those heads): every case where the heads are those of a lane of big_lanes, none elsewhere."""
    bad = big_lanes(fmt)
    if not any((hx, hy) in bad for hx in (sx[0], sx[2]) for hy in (sy[0], sy[2])):
        return 0
    T = threshold(f)
    gs = group_states(fmt)
    n = 0
    for mx, x in gs[(sx[0], sx[2])]:
        for my, y in gs[(sy[0], sy[2])]:
            if mx * my <= T and not m.values(k.name, f, arguments(k, [x, y]))['ok']:
                n += 1
    return n


def slow_cases(name, fmt, part=0, parts=1):
    """Every case of the product inside bounded_when on the format, through the heads its fix-ups
    read (SlowPath.test_the_fix_ups_read_the_heads: nothing else, but the candidates' heads of the
    arrays' product, heads_cases), in every machine form of the operations they read: {form text:
    (cases inside, cases that reach the slow path, cases that take the fix-up, cases that take it
    on the candidates' heads alone)}, the fix-up of upward_mul_sel2_2 its upward_mul_2. A case is inside
    bounded_when when its operands are bounded (its number finite) and every member of the exact
    range is at most 2^(emax-1) in magnitude: for x*y, max(|a|, |b|) of x times that of y; for x*x,
    its square; for x*t, that of x times |t|. Each group of states of the same heads is judged on
    one of them, the cases inside counted for all. Of `parts` parts, part `part`: the groups of the
    first operand of every parts-th place from the part-th (the cases inside counted in part 0)."""
    f = interp.parse_format(fmt)
    S = states_of(fmt)
    T = threshold(f)
    k = common.kernels().upward2[name]
    gs = sorted(head_groups(S).values(), key=lambda g: g[0][0])
    least = [g[0][0] for g in gs]
    every = sorted(v for mags, _ in gs for v in mags)
    ts = [t for t in S.values if t[0] == NUM]
    mine = gs[part::parts]
    out = {}
    for form in decision_forms(name):
        m = machine(form)
        slow, fall, heads = 0, 0, 0
        if name == 'upward_sqr_2':
            inside = sum(1 for v in every if v * v <= T)
            cases = (([st], None, sum(1 for v in mags if v * v <= T)) for mags, st in mine if mags[0] ** 2 <= T)
        elif name == 'upward_mul_num_2':
            inside = sum(within(every, T / abs(U1.exact(t)) if U1.exact(t) else None) for t in ts)
            cases = (([st], t, lambda mags=mags, t=t: within(mags, T / abs(U1.exact(t)) if U1.exact(t) else None))
                     for mags, st in mine for t in ts if mags[0] * abs(U1.exact(t)) <= T)
        else:
            inside = sum(within(every, T / v if v else None) for v in every)
            cases = (([sx, sy], None, lambda mx=mx, my=my: sum(within(my, T / v if v else None) for v in mx))
                     for mx, sx in mine for my, sy in gs[:within(least, T / mx[0] if mx[0] else None)])
        for sts, t, n in cases:
            args = arguments(k, sts, t)
            fb, sp, hd = slow_path(m, name, f, args)
            if hd:
                # the arrays' product on the candidates' heads of these states: judged case by case
                fb = sp = False
            if fb or sp:
                n = n() if callable(n) else n
                fall += n if fb else 0
                slow += n if sp else 0
            elif name == 'upward_mul_sel2_2':
                c = heads_cases(m, k, f, fmt, *sts)
                heads += c
                fall += c
                slow += c if slow_path(m, 'upward_mul_2', f, args)[1] else 0
        out[form_text(form)] = (inside if part == 0 else 0, slow, fall, heads)
    return out


def sorted_bounds(S):
    """The finite bounds of S (pairs (h, l)) sorted by value: (values, pairs)."""
    if not hasattr(S, '_sorted_bounds'):
        fin = sorted((v, b) for b, v in zip(S.bounds, S.bvals) if v != math.inf)
        S._sorted_bounds = ([v for v, _ in fin], [b for _, b in fin])
    return S._sorted_bounds


def near_state(S, limit, rnd):
    """A random bounded state of S (in the order of the requirement) of magnitude max(|a|, |b|) at
    most limit, most often close to it: its bound of the larger magnitude drawn from the bounds
    within limit / 2 and limit, the other from those the first allows."""
    vals, pairs = sorted_bounds(S)
    lo, hi = bisect_right(vals, limit / 2), bisect_right(vals, limit)
    if lo == hi or rnd.random() < 0.1:
        lo = bisect_left(vals, 0)
    i = rnd.randrange(lo, hi)
    v = vals[i]
    j = rnd.randrange(bisect_left(vals, -v), hi)
    big, other = pairs[i], pairs[j]
    if rnd.random() < 0.5:                  # the larger bound the upper one: b = v, -a = vals[j]
        return (big[0], big[1], other[0], other[1])
    return (other[0], other[1], big[0], big[1])


def near_case(name, S, rnd):
    """A random case of the product inside bounded_when, most often close to its limit 2^(emax-1):
    (states, number)."""
    T = threshold(S.f)
    pos = [v for v in S.ex if 0 < v <= T]
    if name == 'upward_sqr_2':
        return [near_state(S, Fraction(math.sqrt(T)), rnd)], None
    x = near_state(S, rnd.choice(pos), rnd)
    mx = magnitude(x)
    if name == 'upward_mul_num_2':
        lim = T / mx if mx else max(S.ex)
        lo, hi = bisect_right(S.ex, lim / 2), bisect_right(S.ex, lim)
        if lo == hi or rnd.random() < 0.1:
            lo = bisect_left(S.ex, 0)
        t = S.fin[rnd.randrange(lo, hi)]
        return [x], (interp.neg(t) if rnd.random() < 0.5 else t)
    return [x, near_state(S, T / mx if mx else max(S.ex), rnd)], None


def inside(name, f, sts, t):
    """Whether the case is inside bounded_when (slow_cases)."""
    ms = [magnitude(st) for st in sts]
    if None in ms:
        return False
    T = threshold(f)
    if name == 'upward_sqr_2':
        return ms[0] ** 2 <= T
    if name == 'upward_mul_num_2':
        return ms[0] * abs(U1.exact(t)) <= T
    return ms[0] * ms[1] <= T


def slow_samples(job):
    """Samples of the product close to the limit of bounded_when (near_case), in every machine form
    of its decisions: {form text: (cases inside, cases that reach the slow path, cases that take the
    fix-up, cases that take it on the candidates' heads alone)}."""
    name, fmt, count = job
    f = interp.parse_format(fmt)
    S = states_of(fmt)
    k = family()[name]
    rnd = random.Random(f'slow {name} {fmt}')
    cases = [near_case(name, S, rnd) for _ in range(count)]
    out = {}
    for form in decision_forms(name):
        m = machine(form)
        n, slow, fall, heads = 0, 0, 0, 0
        for sts, t in cases:
            if not inside(name, f, sts, t):
                continue
            n += 1
            fb, sp, hd = slow_path(m, name, f, arguments(k, sts, t))
            fall += fb
            slow += sp
            heads += hd
        out[form_text(form)] = (n, slow, fall, heads)
    return out


def slow_every(job):
    return slow_cases(*job)


def merged(jobs, results):
    """The results of the parts of each (kernel, format) added up, in the order of the jobs."""
    out = {}
    for job, r in zip(jobs, results):
        acc = out.setdefault(job[:2], {})
        for form, v in r.items():
            acc[form] = tuple(a + b for a, b in zip(acc.get(form, (0, 0, 0, 0)), v))
    return list(out), list(out.values())


# Every case: the products of two states on the formats of precision 1 to 3, the square and the
# product by a number to precision 4; the quick suite to precision 2 and 3. Samples close to the
# limit: the formats of SAMPLED.
TWO_STATES = ('upward_mul_2', 'upward_mul_sel2_2')
SLOW_EVERY = ([(n, f) for n in TWO_STATES for f in U1.formats((1, 1), (1, 2), (2, 1), (2, 2), (3, 1))] +
              [(n, f) for n in CALLERS if n not in TWO_STATES
               for f in U1.formats((1, 1), (1, 2), (2, 1), (2, 2), (3, 1), (3, 2), (4, 1))])
SLOW_EVERY_QUICK = ([(n, f) for n in TWO_STATES for f in U1.formats((1, 1), (1, 2), (2, 1))] +
                    [(n, f) for n in CALLERS if n not in TWO_STATES
                     for f in U1.formats((1, 1), (1, 2), (2, 1), (2, 2), (3, 1))])
SLOW_SAMPLES = int(os.environ.get('KAIRN_GEN_UPWARD2_SLOW_SAMPLES') or common.size(1_000, 50_000))


class SlowPath(unittest.TestCase):
    """How often the products reach their slow path inside bounded_when, per kernel and format
    (CALLERS, above), and how often the arrays' product takes its fix-up on its candidates' heads:
    never from precision 4 on, the argument above CALLERS; below, the counts are printed, cases
    that get the one-limb product's accuracy (or the scalar product's) where the statements claim
    nothing (their minimum precision is 7)."""

    def pool(self):
        global _pool
        if _pool is None:
            _pool = ProcessPoolExecutor(max_workers=common.workers(2))
        return _pool

    def report(self, title, jobs, results):
        """Print the counts, and fail on a case of the slow path, or of the arrays' product's fix-up
        on its candidates' heads, from precision 4 on."""
        out, bad = [title], []
        for job, r in zip(jobs, results):
            name, fmt = job[:2]
            slow = {form: v[1] for form, v in r.items() if v[1]}
            heads = {form: v[3] for form, v in r.items() if v[3]}
            out.append(f'  {name:<20} {fmt:<12} inside bounded_when {max(v[0] for v in r.values()):>10}  '
                       f'slow path {max(v[1] for v in r.values()):>8}  fix-up {max(v[2] for v in r.values()):>8}  '
                       f'on the heads {max(v[3] for v in r.values()):>6}  '
                       f'forms {len(r)}' + (f' ({len(slow)} of them reach it)' if slow else ''))
            if (slow or heads) and interp.parse_format(fmt).p >= 4:
                bad.append((name, fmt, slow, heads))
            self.assertTrue(all(v[0] for v in r.values()), (name, fmt, r))
        print('\n'.join(out), file=sys.stderr)
        self.assertEqual(bad, [])

    def test_the_fix_ups_read_the_heads(self):
        # The decisions of the fix-ups are computed from the heads (and the number) only, by the
        # operations of the format, no call: so slow_cases judges every case of a group of states of
        # the same heads on one of them, in the machine forms of those operations.
        fam = family()
        for name in CALLERS:
            k = fam[name]
            ins, ops = cone(k, DECISIONS[name])
            states = {v for r in k.requires for v in r[1:]}
            heads = {v for r in k.requires for v in (r[1], r[3])}
            self.assertLessEqual(ins, heads | (set(k.input_limbs) - states), name)
            self.assertLessEqual(ops, set(ir.OPS), name)
        self.assertEqual(len(decision_forms('upward_sqr_2')), 6)
        self.assertEqual(len(decision_forms('upward_mul_num_2')), 1)
        # The arrays' product: `ok` is its leading products' test and its candidates' heads' test
        # (which reads the second limbs too), on no operation whose machine form decision_forms
        # leaves out.
        k = fam['upward_mul_sel2_2']
        both = cone(k, DECISIONS['upward_mul_sel2_2'] + HEADS)
        self.assertEqual(cone(k, ('ok',))[0], set(k.input_limbs))
        self.assertEqual(cone(k, ('ok',))[0], both[0])
        self.assertLessEqual(cone(k, ('ok',))[1], both[1] | {'not', 'or'})
        self.assertEqual(both[1] & {o for key in FORMS for o in OPS_OF_FORM[key]},
                         cone(k, DECISIONS['upward_mul_sel2_2'])[1] & {o for key in FORMS for o in OPS_OF_FORM[key]})

    def test_the_candidates_are_lanes(self):
        # Each candidate of the arrays' product is lane_head on a bound of x and a bound of y or its
        # negation (what big_lanes enumerates), and ok fails exactly where a leading product or a
        # candidate's head is not below MAX in magnitude. On random cases of three formats, in each
        # machine form.
        k = family()['upward_mul_sel2_2']
        for fmt in U1.formats((2, 2), (6, 1), (7, 1)):
            f, S = interp.parse_format(fmt), states_of(fmt)
            big = interp.largest(f, False)
            rnd = random.Random(f'candidates {fmt}')
            for form in forms_of('upward_mul_sel2_2'):
                m = machine(form)
                for _ in range(300):
                    given = random_case(k, S, rnd)
                    v = m.values('upward_mul_sel2_2', f, [given[n] for n in k.input_limbs])
                    xs = [(given[h], given[l]) for h, l in (('xuh', 'xul'), ('xnh', 'xnl'))]
                    ys = [(given[h], given[l]) for h, l in (('yuh', 'yul'), ('ynh', 'ynl'))]
                    ys += [(interp.neg(h), interp.neg(l)) for h, l in ys]
                    heads_big = False
                    for h, ph, pl, qh, ql in CANDIDATES:
                        self.assertIn((v[ph], v[pl]), xs, (fmt, given))
                        self.assertIn((v[qh], v[ql]), ys, (fmt, given))
                        self.assertEqual(v[h], lane_head(f, v[ph], v[pl], v[qh], v[ql]), (fmt, given))
                        heads_big |= not interp.lt(interp.absolute(v[h]), big)
                    self.assertEqual(v['ok'], not (v['ou'] or v['on'] or heads_big), (fmt, given))

    def test_the_fix_up_is_the_call(self):
        # Where slow_path says a product takes its fix-up, its result is the call's (suh, snh, sul,
        # snl): upward_mul_special_2's, or for upward_mul_sel2_2 upward_mul_2's; elsewhere not
        # necessarily. On random cases of two formats, in each machine form.
        fam = family()
        for fmt in U1.formats((2, 2), (6, 1)):
            f, S = interp.parse_format(fmt), states_of(fmt)
            for name in CALLERS:
                k = fam[name]
                rnd = random.Random(f'fix-up {name} {fmt}')
                taken = 0
                for form in decision_forms(name):
                    m = machine(form)
                    for _ in range(300):
                        given = random_case(k, S, rnd)
                        args = [given[v] for v in k.input_limbs]
                        fb, sp, _ = slow_path(m, name, f, args)
                        if fb:
                            taken += 1
                            env = m.values(name, f, args)
                            self.assertEqual([env[v] for v in ('zuh', 'znh', 'zul', 'znl')],
                                             [env[v] for v in ('suh', 'snh', 'sul', 'snl')], (name, fmt, args))
                        self.assertTrue(fb or not sp)
                self.assertGreater(taken, 0, (name, fmt))

    def test_every_case(self):
        # The products of two states in parts that run side by side (a format of precision 3 is
        # some 10^9 cases a machine form).
        jobs = [(n, f, i, 16 if n in TWO_STATES else 1) for n, f in (SLOW_EVERY if common.FULL else SLOW_EVERY_QUICK)
                for i in range(16 if n in TWO_STATES else 1)]
        self.report('every case inside bounded_when that reaches the slow path upward_mul_special_2 (the largest '
                    'count of the machine forms):', *merged(jobs, list(self.pool().map(slow_every, jobs))))

    def test_samples(self):
        jobs = [(n, f, SLOW_SAMPLES) for f in (SAMPLED if common.FULL else SAMPLED_QUICK) for n in CALLERS]
        self.report(f'{SLOW_SAMPLES} samples close to the limit of bounded_when:', jobs,
                    list(self.pool().map(slow_samples, jobs)))


if __name__ == '__main__':
    unittest.main()
