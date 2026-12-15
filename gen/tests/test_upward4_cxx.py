"""The C++ of the round-up interval of four limbs (docs/developer/design/upward-k.md, "C++"; step G4 of
its work breakdown): include/kairn/gen/upward4.hpp, proved (stage 1), compiled in every form, bit for
bit the interpreter's. The kernels it tests require the rounding mode upward set by kairn::upward::Scope and
the options of docs/concepts/upward.md (GCC and Clang -frounding-math); the runner,
gen/tests/upward4_runner.cpp, holds a scope around each evaluation of a kernel (every four-limb kernel
rounds upward or is exact).

- The compiled runner, built as the two-limb one is (test_upward2_cxx.configurations: each compiler of
  $KAIRN_GEN_CXX at -O2 and -O3, with -ffp-contract=off, on and fast, with -frounding-math, in the form
  the target chooses and in the two-number form forced, on x86-64 with and without -mavx2; once at -O2
  without -frounding-math with Clang, the barriers alone, the compositions with the program's own
  products left out). Every build runs each request one by one and, with --arrays, the kernels that
  have an array form through it, in chunks of every length of a remainder, in place and not; its lines
  must be those of the interpreter in the build's machine forms, byte for byte. The requests: random
  cases of test_upward4.Gen (every kind of state of four limbs, of any magnitude), runs of states of
  moderate magnitude with every limb nonzero (so that packs of the array forms take their fast path,
  and the product's case of two operands containing zero), the deep cancellations of the sum, which
  take the guard's fallback, interleaved among them, the products' tiny tails, and the special operands
  of test_upward4.special_cases; each in binary64 (the kernels on double) and in binary32 (on float,
  the same listings). Every build also runs the stored results of the self-check of four limbs, of
  both types (--self-check).
- The guard (Guards): the requests take the fallback of every guard of the sums and products, run one
  by one and in packs that also hold elements that pass; the kernels branch on it and call the one
  cold fallback.
- The compositions (gen/tests/upward4_compositions.inc, COMPOSITIONS): several kernels forced inline
  into one function of the runner, the output of a kernel printed with no barrier on it, or a product
  of the program, given to a kernel that rounds; completed by the same builds and compared byte for
  byte with the interpreter run kernel by kernel: the test of the barriers the printers leave out (rule
  U4' with _4 for _2), with tests/objcode/objcode.py --upward4 on their object code.
- The printers: the pin and the barriers as at two limbs, in the kernels and in the fallback; a barrier
  on every product that feeds a sum (rule U8); the operations of the design page's table, and no FMIN
  or FMAX; the guard's branch and its cold function.
"""
import dataclasses
import math
import os
import random
import re
import unittest
from fractions import Fraction

import common
from kairn_gen import interp, ir, rules, upward, upward2_cpp, upward4_cpp, upward_k

import test_upward_cxx as U1C
import test_upward2_cxx as U2C
import test_upward4 as T4

COMPILERS = U2C.COMPILERS
X86, ARM = U2C.X86, U2C.ARM
RUNNER = os.path.join(common.TESTS, 'upward4_runner.cpp')
N = common.size(160, 3000)          # random requests per kernel, and as many of moderate magnitude
SPECIAL_MAX = common.size(500, 5000)    # special operands per kernel at most (a sample beyond)
MACHINE_FORMS = U2C.MACHINE_FORMS
F64 = interp.parse_format('binary64')
F32 = interp.parse_format('binary32')
FORMATS = (F64, F32)        # the requests of each, binary64 first
NaN, PZERO = interp.NaN, (interp.NUM, False, 0, 0)


def fmt_of(f):
    """The two-limb tests' format (test_upward2_cxx.Fmt, numbers as Python floats) of the format f."""
    return U2C.F64 if f.name == 'binary64' else U2C.F32


def family():
    return common.kernels().upward4


def text(v):
    return interp.format_mask(v) if isinstance(v, bool) else interp.format_limb(v)


def request(name, values, tag, f=F64):
    return ' '.join([name, f.name] + values) + f' #{tag}'


def of_case(k, given):
    return [text(given[v]) for v in k.input_limbs]


# ---------------------------------------------------------------------------------------------
# Operands of moderate magnitude: every limb nonzero, the full networks and the fast paths.

def expansion(v, k=4, f=F64):
    """The upper expansion of k limbs of the rational v in the format f (each limb the rounding up of
    the rest)."""
    F = fmt_of(f)
    out, r = [], Fraction(v)
    for _ in range(k):
        h = F.up(r)
        out.append(h)
        r -= Fraction(h)
    return out


# The exponents of the moderate values of each format, (of the states, of the numbers): binary64
# about 1, binary32 high enough that every limb of a state of four limbs stays a normal number (its
# terms span about 4 (p + 3) bits below the head).
MODERATE = {'binary64': ((-20, 20), (-6, 6)), 'binary32': ((20, 40), (20, 26))}


def moderate_value(rnd, lo=None, hi=None, f=F64):
    p = f.p
    if lo is None:
        lo, hi = MODERATE[f.name][0]
    e = rnd.randint(lo, hi)
    v = Fraction(rnd.getrandbits(p) | (1 << (p - 1))) * Fraction(2) ** (e - (p - 1))
    for i in range(1, 5):
        e -= p + rnd.randint(0, 6)
        v += Fraction(rnd.getrandbits(p) | (1 << (p - 1))) * Fraction(2) ** (e - (p - 1)) * rnd.choice((1, -1))
    return -v if rnd.random() < 0.5 else v


def moderate_number(rnd, f=F64):
    """A moderate number of the format f (rounded to nearest)."""
    return fmt_of(f).near(moderate_value(rnd, *MODERATE[f.name][1], f=f))


def lim(x):
    return interp.parse_limb(float.hex(x))


def moderate_state(rnd, k=4, f=F64):
    """(U, N) of a random bounded state of moderate magnitude, interpreter values."""
    a, b = sorted((moderate_value(rnd, f=f), moderate_value(rnd, f=f)))
    return [lim(x) for x in expansion(b, k, f)], [lim(x) for x in expansion(-a, k, f)]


def moderate_case(k, rnd, f=F64):
    """{input: value} of k on moderate operands; a default interval and the numbers moderate too."""
    F = fmt_of(f)
    given = {}
    for r in k.requires:
        if r[0] == ir.UPWARD:
            n = (len(r) - 1) // 2
            U, N_ = moderate_state(rnd, n, f)
            given.update(zip(r[1:], U + N_))
        elif r[0] == 'interval':
            gs = {g.name: g for g in k.inputs}
            a, b = sorted((moderate_value(rnd, f=f), moderate_value(rnd, f=f)))
            pa, pb = [], []
            for v, out in ((a, pa), (b, pb)):
                h = F.near(v)
                out += [lim(h), lim(F.near(v - Fraction(h)))]
            given.update(zip(tuple(gs[r[1]].limbs) + tuple(gs[r[2]].limbs), pa + pb))
    for v in k.input_limbs:
        if v not in given:
            given[v] = lim(moderate_number(rnd, f))
    if k.name == 'upward_make_4':
        lo, hi = sorted(F.near(moderate_value(rnd, f=f)) for _ in range(2))
        given = {'lo': lim(lo), 'hi': lim(hi)}
    return given


# ---------------------------------------------------------------------------------------------
# The requests.

def kernel_requests(name, seed, f=F64):
    k = family()[name]
    G = T4.Gen(f)
    F = fmt_of(f)
    rnd = random.Random(U2C.seeded(seed, F, name))
    lines = []
    for i in range(N):
        lines.append(request(name, of_case(k, T4.random_case(k, G, rnd)), f'random:{i}', f))
    deep = (T4.deep_cases(k, f, random.Random(U2C.seeded(seed, F, name, 'deep')), N)
            if name in ('upward_add_4', 'upward_sub_4') else [])
    for i in range(N):
        # runs of moderate cases, the deep cancellations (the fallback) among them now and then
        if deep and rnd.random() < 0.06:
            lines.append(request(name, of_case(k, deep[i]), f'deep:{i}', f))
        else:
            lines.append(request(name, of_case(k, moderate_case(k, rnd, f)), f'moderate:{i}', f))
    for i, given in enumerate(T4.tiny_cases(k, f, rnd, 40) if name in ('upward_mul_4', 'upward_sqr_4') else []):
        lines.append(request(name, of_case(k, given), f'tiny:{i}', f))
    specials = list(T4.special_cases(k, f))
    if len(specials) > SPECIAL_MAX:
        specials = random.Random(U2C.seeded(seed, F, name, 'special')).sample(specials, SPECIAL_MAX)
    for i, given in enumerate(specials):
        lines.append(request(name, of_case(k, given), f'special:{i}', f))
    return lines


# ---------------------------------------------------------------------------------------------
# Compositions (gen/tests/upward4_compositions.inc): as test_upward2_cxx's, for four limbs.

COMPOSITIONS_INC = os.path.join(common.TESTS, 'upward4_compositions.inc')
COMPOSITION = re.compile(r'^KAIRN_UPWARD4_COMPOSITION\((\w+),\s*"(\w+)",\s*"(\w+)",\s*\'(\w)\',\s*"([\w ]+)",\s*(\d+),\s*(\d+),',
                         re.M)
NC = common.size(100, 2000)         # random requests per composition
SPECIAL_COMBINATIONS = 200          # at most, per composition


def composition_table():
    with open(COMPOSITIONS_INC, encoding='utf-8') as f:
        src = f.read()
    return {m[0]: (m[1], m[2], m[3], m[4].split(), int(m[5]), int(m[6])) for m in COMPOSITION.findall(src)}


def _make_of(i):
    return lambda K, U, x: K('upward_make_4', [U.mul(x[i], x[i + 1]), U.mul(x[i + 2], x[i + 3])])


NEG, ADD, SUB, MUL, SQR = 'upward_neg_4', 'upward_add_4', 'upward_sub_4', 'upward_mul_4', 'upward_sqr_4'
MAKE, FROM1, FROM2, TO1, TO2 = 'upward_make_4', 'upward_from_upward1_4', 'upward_from_upward2_4', 'upward_to_upward1_4', \
    'upward_to_upward2_4'

# name: (operand groups, model). Groups: S a state of four limbs (its eight limbs as stored), T one of
# two limbs (four), O one of one limb (two), N a number, B the two bounds given to upward_make_4. The
# model runs the kernels one by one (K) and the program's own operations (U.mul, rounded in the
# composition's mode; U.neg).
COMPOSITIONS = {
    'compose_neg_add': ('SS', lambda K, U, x: K(ADD, K(NEG, x[0:8]) + x[8:16])),
    'compose_neg_sub': ('SS', lambda K, U, x: K(SUB, x[8:16] + K(NEG, x[0:8]))),
    'compose_neg_mul': ('SS', lambda K, U, x: K(MUL, K(NEG, x[0:8]) + x[8:16])),
    'compose_neg_mul_right': ('SS', lambda K, U, x: K(MUL, x[0:8] + K(NEG, x[8:16]))),
    'compose_neg_mul_special': ('SS', lambda K, U, x: K('upward_mul_special_4', K(NEG, x[0:8]) + x[8:16])),
    'compose_neg_sqr': ('S', lambda K, U, x: K(SQR, K(NEG, x[0:8]))),
    'compose_neg_add_num': ('SN', lambda K, U, x: K('upward_add_num_4', K(NEG, x[0:8]) + x[8:9])),
    'compose_neg_mul_num': ('SN', lambda K, U, x: K('upward_mul_num_4', K(NEG, x[0:8]) + x[8:9])),
    'compose_neg_width': ('S', lambda K, U, x: K('upward_width_4', K(NEG, x[0:8]))),
    'compose_neg_radius': ('S', lambda K, U, x: K('upward_radius_4', K(NEG, x[0:8]))),
    'compose_from1_add': ('OS', lambda K, U, x: K(ADD, K(FROM1, x[0:2]) + x[2:10])),
    'compose_from1_mul': ('SO', lambda K, U, x: K(MUL, x[0:8] + K(FROM1, x[8:10]))),
    'compose_from1_sqr': ('O', lambda K, U, x: K(SQR, K(FROM1, x[0:2]))),
    'compose_from1_mul_num': ('ON', lambda K, U, x: K('upward_mul_num_4', K(FROM1, x[0:2]) + x[2:3])),
    'compose_from2_add': ('TS', lambda K, U, x: K(ADD, K(FROM2, x[0:4]) + x[4:12])),
    'compose_from2_mul': ('ST', lambda K, U, x: K(MUL, x[0:8] + K(FROM2, x[8:12]))),
    'compose_from2_sqr': ('T', lambda K, U, x: K(SQR, K(FROM2, x[0:4]))),
    'compose_from2_mul_num': ('TN', lambda K, U, x: K('upward_mul_num_4', K(FROM2, x[0:4]) + x[4:5])),
    'compose_to1_from1_mul': ('SS', lambda K, U, x: K(MUL, K(FROM1, K(TO1, x[0:8])) + x[8:16])),
    'compose_to2_from2_mul': ('SS', lambda K, U, x: K(MUL, K(FROM2, K(TO2, x[0:8])) + x[8:16])),
    'compose_to2_to_interval': ('S', lambda K, U, x: K('upward_to_interval_2', K(TO2, x[0:8]))),
    'compose_neg_to2_to_interval': ('S', lambda K, U, x: K('upward_to_interval_2', K(TO2, K(NEG, x[0:8])))),
    'compose_make_add': ('BS', lambda K, U, x: K(ADD, K(MAKE, x[0:2]) + x[2:10])),
    'compose_make_sub': ('BS', lambda K, U, x: K(SUB, x[2:10] + K(MAKE, x[0:2]))),
    'compose_make_mul': ('BS', lambda K, U, x: K(MUL, K(MAKE, x[0:2]) + x[2:10])),
    'compose_make_mul_special': ('BS', lambda K, U, x: K('upward_mul_special_4', K(MAKE, x[0:2]) + x[2:10])),
    'compose_make_sqr': ('B', lambda K, U, x: K(SQR, K(MAKE, x[0:2]))),
    'compose_make_add_num': ('BN', lambda K, U, x: K('upward_add_num_4', K(MAKE, x[0:2]) + x[2:3])),
    'compose_make_mul_num': ('BN', lambda K, U, x: K('upward_mul_num_4', K(MAKE, x[0:2]) + x[2:3])),
    'compose_make_width': ('B', lambda K, U, x: K('upward_width_4', K(MAKE, x[0:2]))),
    'compose_make_radius': ('B', lambda K, U, x: K('upward_radius_4', K(MAKE, x[0:2]))),
    'compose_prod_make_add': ('NNNNS', lambda K, U, x: K(ADD, _make_of(0)(K, U, x) + x[4:12])),
    'compose_prod_make_mul': ('NNNNS', lambda K, U, x: K(MUL, _make_of(0)(K, U, x) + x[4:12])),
    'compose_prod_make_sqr': ('NNNN', lambda K, U, x: K(SQR, _make_of(0)(K, U, x))),
    'compose_negprod_make_mul': ('NNNNS', lambda K, U, x: K(MUL, K(MAKE, [U.neg(U.mul(x[0], x[1])), U.mul(x[2], x[3])])
                                                            + x[4:12])),
    'compose_prod_make_neg_mul': ('NNNNS', lambda K, U, x: K(MUL, K(NEG, _make_of(0)(K, U, x)) + x[4:12])),
    'compose_prod_from1_add': ('NNNNS', lambda K, U, x: K(ADD, K(FROM1, [U.mul(x[0], x[1]), U.mul(x[2], x[3])])
                                                          + x[4:12])),
    'compose_prod_from1_mul': ('NNNNS', lambda K, U, x: K(MUL, K(FROM1, [U.mul(x[0], x[1]), U.mul(x[2], x[3])])
                                                          + x[4:12])),
    'compose_prod_from2_mul': ('NNNNS', lambda K, U, x: K(MUL, K(FROM2, [U.mul(x[0], x[1]), U.mul(x[2], x[3]), PZERO,
                                                                       PZERO]) + x[4:12])),
    'compose_prod_add_num': ('SNN', lambda K, U, x: K('upward_add_num_4', x[0:8] + [U.mul(x[8], x[9])])),
    'compose_negprod_mul_num': ('SNN', lambda K, U, x: K('upward_mul_num_4', x[0:8] + [U.neg(U.mul(x[8], x[9]))])),
    'compose_negnum_mul_num': ('SN', lambda K, U, x: K('upward_mul_num_4', x[0:8] + [U.neg(x[8])])),
    'compose_make_prod': ('BN', lambda K, U, x: [U.mul(K(MAKE, x[0:2])[1], x[2])]),
    'compose_add_neg_mul': ('SS', lambda K, U, x: K(MUL, K(NEG, K(ADD, x[0:16])) + x[0:8])),
    'compose_mul_neg_add': ('SS', lambda K, U, x: K(ADD, K(NEG, K(MUL, x[0:16])) + x[8:16])),
    'compose_add_positive': ('SS', lambda K, U, x: K('upward_positive_4', K(ADD, x[0:16]))),
    'compose_sub_negative': ('SS', lambda K, U, x: K('upward_negative_4', K(SUB, x[0:16]))),
    'compose_mul_zero': ('SS', lambda K, U, x: K('upward_zero_4', K(MUL, x[0:16]))),
    'compose_sqr_empty': ('S', lambda K, U, x: K('upward_empty_4', K(SQR, x[0:8]))),
    'compose_mul_to1': ('SS', lambda K, U, x: K(TO1, K(MUL, x[0:16]))),
    'compose_add_to2': ('SS', lambda K, U, x: K(TO2, K(ADD, x[0:16]))),
    'compose_bounds_make_mul': ('SS', lambda K, U, x: K(MUL, K(MAKE, K('upward_bounds_4', x[0:8])) + x[8:16])),
    # Stage S1: abs and is_common, exact kernels without a barrier, on results that round.
    'compose_add_abs': ('SS', lambda K, U, x: K('upward_abs_4', K(ADD, x[0:16]))),
    'compose_mul_common': ('SS', lambda K, U, x: K('upward_common_4', K(MUL, x[0:16]))),
}


def run_composition(m, f, name, ins, table=None):
    """(outputs, the kernels called in order, the program's products, how many of them it negated)
    of a composition, kernel by kernel on the interpreter."""
    table = table or composition_table()
    called = []

    def K(kernel, args):
        called.append(kernel)
        return list(m.run(kernel, f, args))
    U = U2C._Program(f, table[name][2])
    return COMPOSITIONS[name][1](K, U, list(ins)), called, U.products, U.negated


def complete_composition(m, line, f, table):
    fields = line.split(' ')
    if fields[-1].startswith('#'):
        fields = fields[:-1]
    name = fields[0]
    ins_k, outs_k = table[name][:2]
    ins = [interp.parse_mask(t) if k == 'm' else interp.parse_limb(t) for t, k in zip(fields[2:], ins_k)]
    out = run_composition(m, f, name, ins, table)[0]
    return line + ' -> ' + ' '.join(interp.format_mask(v) if k == 'm' else interp.format_limb(v)
                                    for v, k in zip(out, outs_k))


def memory(U, N_):
    """The limbs of a state of bounds U and N as stored: u0 n0 u1 n1 ..."""
    return [v for pair in zip(U, N_) for v in pair]


def composition_inputs(groups, rnd, G, moderate):
    """The input limbs (text) of one random case of a composition of these operand groups, in G's
    format."""
    f = G.f
    F = fmt_of(f)
    V = U2C.Values(rnd, F)
    out = []
    for g in groups:
        if g == 'S':
            U, N_ = moderate_state(rnd, 4, f) if moderate else G.state(rnd)
            out += [text(v) for v in memory(U, N_)]
        elif g == 'T':
            if moderate:
                U, N_ = moderate_state(rnd, 2, f)
                out += [text(v) for v in memory(U, N_)]
            else:
                out += [U2C.limb(x) for x in U2C.memory(U2C.random_state(V, rnd.choice(U2C.STRATA)))]
        elif g == 'O':
            out += U2C.one_limb_state(V, rnd.choice(U1C.STRATA))
        elif g == 'N':
            out.append(text(lim(moderate_number(rnd, f))) if moderate else U2C.limb(V.number()))
        else:
            a, b = V.number(), V.number()
            if moderate or rnd.random() < 0.5:
                a, b = sorted([F.near(moderate_value(rnd, f=f)), F.near(moderate_value(rnd, f=f))] if moderate
                              else [a, b], key=lambda x: (x != x, x))
            out += [U2C.limb(a), U2C.limb(b)]
    return out


def composition_specials(groups, rng, f=F64):
    F = fmt_of(f)
    numbers = U2C.special_numbers(F)
    choices = {'S': [[text(v) for v in memory(U, N_)] for U, N_ in T4.special_states(f)],
               'T': [[U2C.limb(x) for x in U2C.memory(s)] for s in U2C.special_states(F)],
               'O': [[interp.format_limb(u), interp.format_limb(n)] for u, n in U1C.special_states(f)],
               'N': [[U2C.limb(t)] for t in numbers],
               'B': [[U2C.limb(a), U2C.limb(b)] for a in numbers for b in numbers]}
    total = math.prod(len(choices[g]) for g in groups)
    if total <= SPECIAL_COMBINATIONS:
        out = [[]]
        for g in groups:
            out = [a + b for a in out for b in choices[g]]
        return out
    return [[x for g in groups for x in rng.choice(choices[g])] for _ in range(SPECIAL_COMBINATIONS)]


def requests(seed):
    """Every request of the comparison, in each format of FORMATS (binary64, then binary32): per kernel
    (kernel_requests), then NC random cases of each composition (half of moderate magnitude) and its
    special operands."""
    lines = []
    for f in FORMATS:
        F = fmt_of(f)
        for name in family():
            lines += kernel_requests(name, seed, f)
        G = T4.Gen(f)
        for name, (groups, _) in COMPOSITIONS.items():
            rnd = random.Random(U2C.seeded(seed, F, name))
            for i in range(NC):
                moderate = i % 2 == 1
                lines.append(request(name, composition_inputs(groups, rnd, G, moderate),
                                     f'{"moderate" if moderate else "random"}:{i}', f))
            for i, ins in enumerate(composition_specials(groups, random.Random(U2C.seeded(seed, F, name, 'special')), f)):
                lines.append(request(name, ins, f'special:{i}', f))
    return lines


def format_of(line):
    """The format of a request line."""
    return F64 if line.split(' ', 2)[1] == 'binary64' else F32


def _complete(job):
    form, lines = job
    m = interp.Machine(common.kernels(), **MACHINE_FORMS[form])
    formats, table = {}, composition_table()
    return [complete_composition(m, line, format_of(line), table) if line.startswith('compose_')
            else interp.complete(m, line, formats) for line in lines]


def pool():
    """The suite's shared pool (common.pool()): a pool of this module's own, beside it, ran the suite
    out of file descriptors on a machine of 128 processors."""
    return common.pool()


def interpret(lines, form):
    """The interpreter's completions of the lines in the machine forms of the header's form."""
    step = max(1, len(lines) // (4 * common.JOBS) + 1)
    parts = [lines[i:i + step] for i in range(0, len(lines), step)]
    return [x for part in pool().map(_complete, [(form, p) for p in parts]) for x in part]


# ---------------------------------------------------------------------------------------------
# The guards: which requests take a fallback.

GUARDS = {'upward_add_4': ['gt6'], 'upward_sub_4': ['gt6'], 'upward_add_num_4': ['gt6'],
          'upward_mul_4': ['fgt6', 'kgt6', 'hgt6'], 'upward_mul_num_4': ['fgt6'], 'upward_sqr_4': ['fgt6']}


def _guard_job(job):
    """[(line index, {mask: value})] of the requests of one kernel: its guards' masks, by a copy of the
    kernel whose outputs are those masks."""
    name, items = job
    ks = common.kernels()
    k = ks.upward4[name]
    masks = GUARDS[name]
    probe = dataclasses.replace(k, outputs=[ir.Group(m, (m,), ir.MASK) for m in masks], pair_outputs={})
    kset = ir.KernelSet(upward4={**ks.upward4, name: probe})
    m = interp.Machine(kset, **MACHINE_FORMS['SSE2'])
    out = []
    for i, line in items:
        fields = line.split(' ')[2:-1]
        out.append((i, dict(zip(masks, m.run(name, format_of(line), [interp.parse_limb(t) for t in fields])))))
    return out


def guard_values(lines):
    """{line index: {mask: value}} of every request of a kernel with a guard."""
    jobs = {}
    for i, line in enumerate(lines):
        name = line.split(' ', 1)[0]
        if name in GUARDS:
            jobs.setdefault(name, []).append((i, line))
    parts = []
    for name, items in jobs.items():
        step = max(1, len(items) // common.JOBS + 1)
        parts += [(name, items[j:j + step]) for j in range(0, len(items), step)]
    return {i: v for part in pool().map(_guard_job, parts) for i, v in part}


# ---------------------------------------------------------------------------------------------
# The builds.

@unittest.skipUnless(COMPILERS, 'no C++ compiler (set KAIRN_GEN_CXX)')
class Compiled(unittest.TestCase):
    """Every form of every kernel, bit for bit the interpreter's."""

    @classmethod
    def setUpClass(cls):
        cls.lines = requests(0)
        forms = ('NEON', 'NUMBERS') if ARM else ('SSE2',)
        cls.want = {form: interpret(cls.lines, form) for form in forms}
        cls.want.setdefault('NUMBERS', cls.want.get('SSE2'))
        table = composition_table()
        cls.kept = [i for i, line in enumerate(cls.lines)
                    if not (line.startswith('compose_') and table[line.split(' ', 1)[0]][4])]
        cls.builds = U1C.Builds('upward4-runner', U2C.configurations(COMPILERS), [RUNNER])

    def test_the_builds_compile(self):
        failed = [f'{label}:\n{err[-3000:]}' for (label, _), (status, err) in zip(self.builds.configs,
                                                                                 self.builds.results) if status]
        self.assertEqual(failed, [])

    def test_every_form_is_the_interpreters(self):
        failures, seen = [], set()
        for i, (label, cmd) in enumerate(self.builds.configs):
            if self.builds.results[i][0]:
                continue
            kept = range(len(self.lines)) if '-frounding-math' in cmd else self.kept
            text_in = '\n'.join(self.lines[j] for j in kept) + '\n'
            status, out, err = self.builds.run(i, '', ['--describe'])
            self.assertEqual(status, 0, err)
            words = out.split()
            desc = dict(zip(words[0::2], words[1::2]))
            for args in ([], ['--arrays']):
                status, out, err = self.builds.run(i, text_in, args)
                if status:
                    failures.append(f'{label} {" ".join(args)}: exit {status}: {err[-2000:]}')
                    continue
                seen.add((desc['form'], desc['arrays'] if args else 'none'))
                want = self.want[desc['form']]
                diff = U1C.differences([want[j] for j in kept], out)
                if diff:
                    failures.append(f'{label} {" ".join(args)} (form {desc["form"]}, arrays {desc["arrays"]}):'
                                    '\n         ' + '\n         '.join(diff))
        self.assertEqual(failures, [], '\n'.join(failures[:10]))
        native = 'SSE2' if X86 else 'NEON' if ARM else None
        if native:
            self.assertIn((native, 'none'), seen)
            self.assertIn(('NUMBERS', 'none'), seen)
            self.assertIn(('NUMBERS', 'LOOP'), seen)
            self.assertIn((native, 'AVX2' if X86 else 'NEON'), seen)
            if X86:
                self.assertIn(('SSE2', 'LOOP'), seen)

    def test_the_self_check(self):
        # The stored results of the self-check of four limbs, double and float, in every build that has
        # the options.
        failures = []
        for i, (label, cmd) in enumerate(self.builds.configs):
            if self.builds.results[i][0] or '-frounding-math' not in cmd:
                continue
            status, out, err = self.builds.run(i, '', ['--self-check'])
            if status or out.strip() != 'ok':
                failures.append(f'{label}: exit {status}: {out.strip()} {err[-500:]}')
        self.assertEqual(failures, [])

    def test_the_requests_reach_every_kind(self):
        tags = {line.rsplit('#', 1)[1].split(':')[0] for line in self.lines}
        self.assertEqual(tags, {'random', 'moderate', 'deep', 'tiny', 'special'})
        for f in FORMATS:
            mine = [line for line in self.lines if line.split(' ', 2)[1] == f.name]
            self.assertEqual({line.rsplit('#', 1)[1].split(':')[0] for line in mine}, tags, f.name)
            names = {line.split(' ', 1)[0] for line in mine}
            self.assertEqual(names, set(family()) | set(COMPOSITIONS), f.name)
            # every limb a number of the request's format
            for line in mine[:3000]:
                for t in line.split(' ')[2:-1]:
                    if t not in ('0', '1'):
                        v = interp.parse_limb(t)
                        if v[0] == interp.NUM:
                            self.assertTrue(fmt_of(f).exact(Fraction(float.fromhex(t))), line)


class Guards(unittest.TestCase):
    """The requests take every guard's fallback, one by one and inside packs whose other elements pass;
    the kernels branch to one cold fallback."""

    @classmethod
    def setUpClass(cls):
        cls.lines = [x for f in FORMATS for name in GUARDS for x in kernel_requests(name, 0, f)]
        cls.values = guard_values(cls.lines)

    def test_every_guard_fails_and_passes(self):
        for f in FORMATS:
            for name, masks in GUARDS.items():
                idx = [i for i, line in enumerate(self.lines) if line.startswith(f'{name} {f.name} ')]
                for m in masks:
                    got = [self.values[i][m] for i in idx]
                    if m in ('kgt6', 'hgt6'):
                        # computed for every request, used where both operands contain zero
                        self.assertIn(True, got, (f.name, name, m))
                        continue
                    self.assertIn(False, got, (f.name, name, m))
                    self.assertIn(True, got, (f.name, name, m))

    def test_packs_mix_failures_and_passes(self):
        # In the runs of moderate cases of the sums (in the order of the requests, as the array forms
        # take them), a failing element sits beside passing ones, and runs of four (of eight for float,
        # the AVX2 pack) that pass exist.
        for f in FORMATS:
            w = 4 if f is F64 else 8
            for name in ('upward_add_4', 'upward_sub_4'):
                run = [self.values[i]['gt6'] for i, line in enumerate(self.lines)
                       if line.startswith(f'{name} {f.name} ') and ('#moderate' in line or '#deep' in line)]
                fails = [j for j, v in enumerate(run) if not v]
                self.assertTrue(fails, (f.name, name))
                self.assertTrue(any(0 < j < len(run) - 1 and run[j - 1] and run[j + 1] for j in fails), (f.name, name))
                self.assertTrue(any(all(run[j:j + w]) for j in range(0, len(run) - w, w)), (f.name, name))

    def test_one_fallback_and_the_branch(self):
        ks = common.kernels()
        fam = ks.upward4
        self.assertEqual(list(upward4_cpp.fallbacks(fam).values()), ['upward_fallback_4_cold'])
        text_h = upward4_cpp.header(ks)
        for name, masks in GUARDS.items():
            sh = upward4_cpp.Shape(fam[name], fam)
            self.assertEqual([g.mask for g in upward4_cpp.find_guards(sh)], masks, name)
        # every form of the fallback, for double and for float: cold, never inlined, of internal
        # linkage (in the unnamed namespace of the kernels that round)
        self.assertEqual(text_h.count('inline KAIRN_DETAIL_COLD void upward_fallback_4_cold('), 6)
        rounding = text_h.split('// --- The kernels that depend on the rounding mode')[1].split('}  // namespace')[0]
        self.assertEqual(rounding.count('inline KAIRN_DETAIL_COLD void upward_fallback_4_cold('), 6)
        # each guard a branch, its fast path likely, its other arm the call of the fallback
        for form in ('SSE2', 'NEON', 'NUMBERS'):
            for ctype in upward2_cpp.TYPES:
                for name in ('upward_add_4', 'upward_sub_4'):
                    k = fam[name]
                    lines = (upward4_cpp.numbers_function(k, fam, ctype=ctype) if form == 'NUMBERS'
                             else upward4_cpp.register_function(k, fam, form, ctype=ctype))[0]
                    body = '\n'.join(lines)
                    self.assertIn('if (gt6) [[likely]] {', body, (name, form, ctype))
                    self.assertEqual(body.count('upward_fallback_4_cold('), 1, (name, form, ctype))
                    # none of the fallback's statements is in the kernel
                    self.assertNotIn('gp1u', body, (name, form, ctype))


class Compositions(unittest.TestCase):
    """The compositions of gen/tests/upward4_compositions.inc: the same as the models here, and every
    kernel printed with no barrier on its outputs feeding every kernel that rounds."""

    @classmethod
    def setUpClass(cls):
        cls.table = composition_table()

    def test_the_file_and_the_models(self):
        self.assertEqual(sorted(self.table), sorted(COMPOSITIONS))
        ks = common.kernels()
        m = interp.Machine(ks, **MACHINE_FORMS['SSE2'])
        G = T4.Gen(F64)
        for name, (groups, _) in COMPOSITIONS.items():
            ins_k, outs_k, rounding, kernels, products, negated = self.table[name]
            # the same inputs, of the right kinds, in binary32
            ins32 = composition_inputs(groups, random.Random(name), T4.Gen(F32), name.endswith('mul'))
            self.assertEqual(len(ins32), len(ins_k), name)
            rnd = random.Random(name)
            ins = [interp.parse_limb(t) for t in composition_inputs(groups, rnd, G, True)]
            self.assertEqual(len(ins), len(ins_k), name)
            out, called, n, neg = run_composition(m, F64, name, ins, self.table)
            self.assertEqual(called, kernels, name)
            self.assertEqual((n, neg), (products, negated), name)
            last = m.kernel(called[-1])
            if products == 0 or len(out) == len(last.output_kinds):
                self.assertEqual(outs_k, ''.join('m' if kind == ir.MASK else 'l' for kind in last.output_kinds), name)
            self.assertEqual(len(out), len(outs_k), name)
            self.assertEqual([isinstance(v, bool) for v in out], [k == 'm' for k in outs_k], name)
            nearest = any(m.kernel(k).rounding == ir.NEAREST for k in called)
            self.assertEqual(rounding, 'n' if nearest else 'u', name)

    def test_every_output_without_a_barrier_feeds_every_kernel_that_rounds(self):
        ks = common.kernels()
        fam = ks.upward4
        pairs = {(a, b) for _, _, _, kernels, *_ in self.table.values() for a, b in zip(kernels, kernels[1:])}
        rounding = {n for n, k in fam.items() if upward2_cpp._rounds(k) and k.pair_inputs}
        self.assertEqual(rounding, {'upward_add_4', 'upward_sub_4', 'upward_mul_4', 'upward_mul_special_4', 'upward_sqr_4',
                                    'upward_add_num_4', 'upward_mul_num_4', 'upward_width_4', 'upward_radius_4'})
        for r in rounding:
            self.assertIn((NEG, r), pairs, r)
            self.assertIn((MAKE, r), pairs, r)
        for r in (ADD, MUL, SQR, 'upward_mul_num_4'):
            self.assertIn((FROM1, r), pairs, r)
            self.assertIn((FROM2, r), pairs, r)
        bare = {n for n, k in fam.items() if upward2_cpp.Shape(k, fam).exact}
        # Stage S1: and upward_abs_4 and upward_common_4, which compare and select only.
        self.assertEqual(bare, {NEG, FROM1, FROM2, TO1, TO2, 'upward_empty_4', 'upward_positive_4', 'upward_negative_4',
                                'upward_zero_4', 'upward_abs_4', 'upward_common_4'})
        readers = {b for a, b in pairs if a in rounding}
        self.assertEqual(bare - readers - {FROM1, FROM2}, set())
        with_products = {k[0] for _, _, _, k, p, _ in self.table.values() if p}
        self.assertEqual(with_products, {MAKE, FROM1, FROM2, 'upward_add_num_4', 'upward_mul_num_4'})


# ---------------------------------------------------------------------------------------------
# The printers.

class Printers(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.text = upward4_cpp.header(common.kernels())

    def signed(self, name):
        """(signature, body) of every one-register and two-number function named `name`: SSE2 for
        double and for float, NEON for each, the two numbers for each."""
        return re.findall(rf'\n(?:KAIRN_GEN_FORCEINLINE|inline KAIRN_DETAIL_COLD) void {name}(\([^\n]*)\n(.*?)\n\}}',
                          self.text, re.S)

    def test_the_mark(self):
        ks = common.kernels()
        for t in (self.text, upward4_cpp.runner_table(ks)):
            first = ' '.join(line[2:].strip() for line in t.split('\n')[:8] if line.startswith('//'))
            self.assertIn(upward.MARK, first)
            # Proved: the banner says so through the structs of namespace bounds, as at two limbs.
            self.assertNotIn('UNVERIFIED', t)

    def test_the_barriers(self):
        # The pin on the first pair input exactly in the kernels that round; a barrier on every
        # other input used and on every output that is a number or a register, in every form.
        ks = common.kernels()
        fam = ks.upward4
        for name, k in fam.items():
            rounds = upward2_cpp._rounds(k)
            functions = self.signed(name)
            self.assertEqual(len(functions), 6, name)
            sh = upward2_cpp.Shape(k, fam)
            for signature, body in functions:
                numbers = 'numbers<' in signature
                if sh.exact:
                    self.assertNotIn('KAIRN_DETAIL_UPWARD_', body, name)
                    continue
                self.assertEqual('KAIRN_DETAIL_UPWARD_PIN' in body, rounds and sh.first is not None, name)
                for g in upward2_cpp._groups(k, 'output'):
                    if g.kind == ir.MASK:
                        continue
                    if sh.bare_outputs:
                        for v in (g.name, *g.limbs):
                            self.assertNotIn(f'KAIRN_DETAIL_UPWARD_BARRIER({v}_o);', body, name)
                        continue
                    if g.name in k.pair_outputs:
                        if numbers:
                            for v in g.limbs:
                                self.assertIn(f'KAIRN_DETAIL_UPWARD_BARRIER({v}_o);', body, name)
                        else:
                            self.assertIn(f'KAIRN_DETAIL_UPWARD_BARRIER({g.name}_o);', body, name)
                    else:
                        for v in g.limbs:
                            self.assertIn(f'KAIRN_DETAIL_UPWARD_BARRIER({v}_o);', body, name)
                for g in upward2_cpp._groups(k, 'input'):
                    if g.kind == ir.MASK:
                        continue
                    used = [v for v in g.limbs if v in sh.used_inputs]
                    first = rounds and g.name == next(iter(k.pair_inputs), None)
                    how = 'PIN' if first else 'BARRIER'
                    if g.name in k.pair_inputs and not numbers:
                        self.assertEqual(f'KAIRN_DETAIL_UPWARD_{how}({g.name});' in body, bool(used), (name, g.name))
                    else:
                        for v in g.limbs:
                            self.assertEqual(f'KAIRN_DETAIL_UPWARD_{how}({v});' in body, v in used, (name, v))

    def test_the_fallback_has_its_barriers(self):
        # The pin on its first register (or number), a barrier on every other input and output.
        functions = self.signed('upward_fallback_4_cold')
        self.assertEqual(len(functions), 6)
        for signature, body in functions:
            params = [p.strip().split(' ') for p in signature[1:signature.index(')')].split(',')]
            ins = [p[-1] for p in params if not p[-1].endswith('_out') and p[0] != 'bool']
            outs = [p[-1] for p in params if p[-1].endswith('_out')]
            if 'numbers<' in signature:
                # each number of the first pair pinned, each of the others behind a barrier
                self.assertEqual(len(outs), 8)
                self.assertEqual(len(re.findall(r'KAIRN_DETAIL_UPWARD_PIN\(\w+\);', body)), 2)
                self.assertEqual(len(re.findall(r'KAIRN_DETAIL_UPWARD_BARRIER\((\w+)\);', body)),
                                 2 * (len(ins) - 1) + len(outs))
            else:
                self.assertEqual(len(outs), 4)
                self.assertIn(f'KAIRN_DETAIL_UPWARD_PIN({ins[0]});', body)
                for p in ins[1:]:
                    self.assertIn(f'KAIRN_DETAIL_UPWARD_BARRIER({p});', body)
            for p in outs:
                self.assertIn(f'KAIRN_DETAIL_UPWARD_BARRIER({p[:-len("_out")]}_o);', body)

    def test_the_exact_kernels(self):
        ks = common.kernels()
        exact = {name for name, k in family().items() if upward2_cpp.Shape(k, ks.upward4).exact}
        # Stage S1: and upward_abs_4 and upward_common_4, which compare and select only (the
        # other exact kernels of stage S1 negate the lower bounds to compare them, and have barriers).
        self.assertEqual(exact, {'upward_empty_4', 'upward_positive_4', 'upward_negative_4', 'upward_zero_4',
                                 'upward_neg_4', 'upward_to_upward1_4', 'upward_from_upward1_4', 'upward_to_upward2_4',
                                 'upward_from_upward2_4', 'upward_abs_4', 'upward_common_4'})
        for name in exact:
            self.assertFalse(upward2_cpp._rounds(family()[name]), name)
        bare = {name for name, k in family().items() if upward2_cpp.Shape(k, ks.upward4).bare_outputs}
        self.assertEqual(bare, {'upward_make_4'})

    def test_a_barrier_on_every_product_that_feeds_a_sum(self):
        ks = common.kernels()
        for name, k in family().items():
            products = {p for p, _ in rules.contraction_products(k, ks.upward4)}
            own = {st.dsts[0] for st in k.body if not st.is_call}
            sh = upward2_cpp.Shape(k, ks.upward4)
            for signature, body in self.signed(name):
                numbers = 'numbers<' in signature
                for p in products & own:
                    target = p if numbers or p not in sh.lane else sh.reg[sh.lane[p][0]]
                    self.assertIn(f'KAIRN_DETAIL_UPWARD_BARRIER({target});', body, (name, p))
        # the products of the levels feed sums: some at four limbs
        self.assertTrue(any(rules.contraction_products(k, ks.upward4) for k in family().values()))

    def test_one_operation_per_pair_line(self):
        # In a register form each pair line of add_ru, sub_ru, mul_ru, fma_ru, fms_ru, max_nl and
        # min_nl of a kernel printed straight is one intrinsic, in the kernel or (the lines of its
        # guard's fallback) in the fallback; for double and for float (the functions in the order of
        # signed(): SSE2 double, SSE2 float, NEON double, NEON float).
        ops = {'add_ru': ('_mm_add_pd', 'vaddq_f64', '_mm_add_ps', 'vadd_f32'),
               'sub_ru': ('_mm_sub_pd', 'vsubq_f64', '_mm_sub_ps', 'vsub_f32'),
               'mul_ru': ('_mm_mul_pd', 'vmulq_f64', '_mm_mul_ps', 'vmul_f32'),
               'max_nl': ('_mm_max_pd', 'vmaxnmq_f64', '_mm_max_ps', 'vmaxnm_f32'),
               'min_nl': ('_mm_min_pd', 'vminnmq_f64', '_mm_min_ps', 'vminnm_f32')}
        ks = common.kernels()
        fam = ks.upward4
        fallback = [b for _, b in self.signed('upward_fallback_4_cold')][:4]
        for name, k in fam.items():
            if name in upward4_cpp.BRANCHED:
                continue
            sh = upward4_cpp.Shape(k, fam)
            cold = {i for g in upward4_cpp.find_guards(sh) for i in g.cold}
            bodies = [b for _, b in self.signed(name)][:4]
            for op, (x86, arm, x86f, armf) in ops.items():
                hot = sum(1 for n in sh.nodes if n.kind == 'pair' and n.index not in cold and n.stmts[0].op == op)
                coldn = sum(1 for i in cold if sh.nodes[i].kind == 'pair' and sh.nodes[i].stmts[0].op == op)
                for i, body in enumerate(bodies):
                    spelled = (x86, x86f, arm, armf)[i]
                    self.assertEqual(body.count(spelled + '('), hot, (name, op, i))
                    if cold:
                        self.assertEqual(fallback[i].count(spelled + '('), coldn, (name, op, i))

    def test_float_computes_in_float(self):
        # The functions of float, the fallback's among them, compute in float: no operation, type or
        # constant of double in them (FMA of float operands; nothing through double).
        for name in list(family()) + ['upward_fallback_4_cold']:
            for signature, body in self.signed(name):
                if not any(t in signature for t in ('__m128 ', 'float32x2_t', 'numbers<float>')):
                    continue
                for word in ('double', '_pd(', '_f64', '_u64', '_s64', '_epi64', '0x7ff0', '0x7fef', '0x8000000000000000'):
                    self.assertNotIn(word, body, (name, signature[:60]))

    def test_the_operations_of_the_table(self):
        for word in ('vminq_f64', 'vmaxq_f64', 'vmin_f32', 'vmax_f32', 'vminq_f32', 'vmaxq_f32'):
            self.assertNotIn(word, self.text)
        numbers = [b for name in family() for s, b in self.signed(name) if 'numbers<' in s]
        mins = [m for b in numbers for m in re.findall(r'= (\w+) > (\w+) \? (\w+) : (\w+);', b)]
        self.assertTrue(mins)
        for a, b, c, d in mins:
            self.assertEqual({a, b}, {c, d})

    def test_msvc_is_refused(self):
        self.assertIn('#if defined(_MSC_VER) && !defined(__clang__)\n#error', self.text)

    def test_the_bounds_structs(self):
        # proved exactly the kernels of upward_k.IEEE_THEOREMS (all 21 since 0.7.0, 27 with the six
        # exact operations of stage S1), as at two limbs
        for name, k in family().items():
            status = 'proved' if name in upward_k.IEEE_THEOREMS else 'unverified'
            self.assertEqual(k.ieee_status, status, name)
            # float too: every minimum precision is at most 24 (4 for the product and the square),
            # and the audit checks each statement at binary32
            self.assertLessEqual(k.min_precision or 1, 24, name)
            for t in ('double', 'float'):
                self.assertIn(f'template <> struct {name}<{t}> {{ static constexpr bool proved = '
                              f'{"true" if status == "proved" else "false"}; }};', self.text)

    def test_the_self_check_cases(self):
        # Every kernel has cases; the sum's and the difference's include the deep cancellation, which
        # takes the fallback.
        for f, t in ((F64, 'double'), (F32, 'float')):
            for name, k in family().items():
                ops = upward4_cpp._selftest_operands(k, t)
                self.assertTrue(ops, (name, t))
                for case in ops:
                    for x in case:
                        if x is not None and x == x and not math.isinf(x):
                            self.assertTrue(fmt_of(f).exact(Fraction(x)), (name, t, x))
                self.assertIn(f'inline const char* {name}_{t}() noexcept', self.text)
            for name in ('upward_add_4', 'upward_sub_4'):
                k = family()[name]
                vals = guard_values([request(name, [interp.format_limb(interp.parse_limb(float.hex(x)) if x == x
                                                                       else NaN) for x in ops], 'self', f)
                                     for ops in upward4_cpp._selftest_operands(k, t)])
                self.assertIn(False, [v['gt6'] for v in vals.values()], (name, t))


if __name__ == '__main__':
    unittest.main()
