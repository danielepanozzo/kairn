#!/usr/bin/env python3
"""objcode.py: the object-code check (docs/developer/testing.md, "Object code").

    python3 tests/objcode/objcode.py --cxx COMPILER --workdir DIR [--tier quick|full]
        [--style gnu|msvc] [--compiler-id ID] [--flags "..."] [--packed neon|avx2|none]
        [--packed-flags "..."] [--disassembler PATH] [--jobs N]
    python3 tests/objcode/objcode.py --controls ...      the negative controls (below)
    python3 tests/objcode/objcode.py --upward ...        the round-up interval (below)
    python3 tests/objcode/objcode.py --upward2 ...       the round-up interval of two limbs (below)
    python3 tests/objcode/objcode.py --upward4 ...       the round-up interval of four limbs (below)

For each configuration of a compiler's flag matrix, compiles unit.cpp, which has one function per
kernel and limb type, scalar and packed, disassembles the object file, and checks every kernel
against what the generator says its code asks for (gen/objcode.json, from the same IR the code and
the proofs are printed from). The rule, for a kernel in one form (scalar with its fix-up inline,
scalar with its fix-up a function of its own, packed) and one limb type, where F and M are the
fused multiply-add and plain floating-point multiplication instructions of its function and of the
functions of the object that it calls, once per call site (disasm.py):

- F is `fma` or `fma_distinct`: one fused instruction per FMA node of the IR, with identical ones
  (the same operation on the same operands, in one function) counted once or each. They differ in
  three kernels only, whose fix-up recomputes the core's leading product: a compiler that
  eliminates common subexpressions computes it once, one that does not (without optimization, and
  MSVC under /fp:strict for the scalar code) twice.
- M is `mul` or `mul_distinct`, or that plus `consteval_mul`: a plain multiplication only for the
  products with infinity of the fix-ups (times_inf, exact, and only compared or selected), plus,
  where a compiler emits the branch that only constant evaluation takes (MSVC at /Od), the plain
  products of that branch (two_prod's Dekker product), never executed.
- Nothing else: no call outside the object but the stack protector's, no indirect call, no
  kernel without its function, no function of the unit without its kernel's counts, no `muladd`
  (a declared contractable multiply-add, for which the check has no rule yet).

A contraction the IR did not ask for shows as a fused instruction more, with a multiplication less
or none; an FMA computed as a product and a sum, or an opaque product folded back into a plain one,
as a multiplication more. Quotients and square roots (div, sqrt) are not counted: nothing is fused
into them, a quotient computed as a product by a reciprocal shows as a multiplication more, and a
square root computed by the library as a call outside the object. The forms and the counts are
described in gen/kairn_gen/objcode.py.

Every compilation has the compiler's own vectorization off (NO_VECTORIZE: Clang
-fno-vectorize -fno-slp-vectorize, GCC -fno-tree-vectorize, clang-cl the same through /clang:;
MSVC, which has no such option, /Qvec-report:1, and the check fails on any loop it says it
vectorized): vectorization packs independent operations into one instruction without changing
them, which an instruction count cannot see through; the check is for fusing and splitting, and
the cross-checks run the vectorized code. The packed forms are intrinsics, which this leaves as
written.

In each configuration that compiles both forms of the fix-ups, enclosure_unit.cpp, the public
operations of Ball, is compiled with KAIRN_ENCLOSURE_CODE outlined, external, and external with
kairn/definitions.hpp (include/kairn/config.hpp): each of its functions must have no fused
multiply-add or multiplication of its own, and call a function with the counts of the operation's
full Ball kernel by the rule above, or, external without the definitions, the operation outside the
object and nothing that computes (check_enclosure_program).

The negative controls (--controls), each in every configuration of the tier:

- fixture.cpp has the textbook `a * b + c`, as two statements and as one expression, scalar and
  packed, and a loop whose step has an FMA and then the textbook product and sum. Each function is
  judged by the same rule against its own source (the loop by the rule of the loops of folds), and
  the program says at run time whether the compiler fused it. The check must fail on a function
  exactly when it was fused, at least one configuration must fuse something, and one the loop.
- the unit, compiled once, is judged against counts with two kernels changed (one FMA more for
  mul_2_2, one multiplication fewer for add_2_2_full): exactly those kernels must fail.
- enclosure_unit.cpp, compiled once with the operations of Ball inline (the default), is judged
  as the outlined form: every function must fail, its operation not being a call.
- the unit, compiled once WITH the compiler's own vectorization, must fail on exactly the
  functions recorded for that compiler (vectorized_failures): the packing alone (control_vectorized).
- the unit, compiled once at -O2 without the options that turn automatic vectorization off
  (NO_VECTORIZE, given to every other compilation): with Clang on x86-64 the check must fail on
  interval_mul_1 among others, for the packing of FMAs alone (control_packing); with another
  compiler what it does is reported.

The round-up interval (--upward; docs/developer/design/upward.md, "Object code"): upward_unit.cpp,
one function per kernel of the family and limb type and one per array form, compiled with the
options of the CMake target kairn::upward (-frounding-math with GCC and Clang, /fp:strict with MSVC,
which refuses the header without it) on the matrix of UPWARD_MATRIX (UPWARD_QUICK in the quick tier),
each configuration in the form the target chooses (one register: SSE2 or NEON; with the packed
options its array form, AVX2 or NEON), in the two-number form forced (and its loop of arrays), and on
x86-64 also without the packed options (the loop of the one-register form). Judged against the
section "upward" of gen/objcode.json (gen/kairn_gen/objcode.py, upward_counts), by this rule
(judge_upward): no fused multiply-add of any kind, no negated multiplication (fnmul), the maxima that
return a NaN (fmax) exactly those of the NaN tests of two operands on arm64 (unord, printed as the test
of their maximum since 0.4.1; none for a max_nl, whose form is FMAXNM, and none on x86-64 or in the
two-number form); the multiplications exactly those asked for, and the maxima (maxpd, vmaxpd,
maxps, vmaxps, fmaxnm) exactly those asked for where the form counts them (not in the two-number
form, whose a > b ? a : b may be a selection or a branch); an array form as the sums of copies of its
parts, each at least once (the rule of the folds); in the two-number form, where the function
branches, at least the multiplications asked for (a compiler may copy a product onto the paths of a
branch: Clang 18 at -O3; judge_upward); no call outside the object, and no call of a
kernel (every kernel is forced inline into its caller) but with MSVC at /Od, which inlines nothing;
the calls of other functions of the object are followed, as for the other kernels.
/O2 /GL is not in the matrix: an object compiled for link-time code generation holds no machine code.

The round-up interval of two limbs (--upward2; docs/developer/design/upward-multi.md, rule U8):
upward2_unit.cpp, one function per kernel of include/kairn/gen/upward2.hpp and one per array form,
for double and for float (the types of gen/objcode_upward2.json, the same counts for each; a float
function's name has float_ after the family's prefix, load_limb_types), compiled with
-frounding-math at each level of UPWARD2_LEVELS, each level with
-ffp-contract=off, on and fast, in the target's form (with the packed options, its array form), in
the two-number form, and on x86-64 also without the packed options. The listings of two limbs have
products that feed sums (a two-sum of a product), which the printer separates by barriers; the rule
(judge_upward2): under on and under fast, every function has exactly the fused multiply-adds and
the multiplications it has under off (a contraction shows as a fused instruction more and a
multiplication fewer); under off, a kernel printed straight has exactly the fused multiply-adds
(its fma_ru and fms_ru) and the multiplications (its mul_ru) of its listing and its callees'
(gen/objcode_upward2.json, gen/kairn_gen/upward2_cpp.py, objcode); no negated multiplication
(fnmul, rule U3); no call outside the object; no call of a kernel but of the cold functions of the
fix-ups (K_cold), whose code is followed and counted with the caller's. The header refuses MSVC.
The unit also makes a function of each composition of gen/tests/upward2_compositions.inc (kernels
forced inline into one function: the output of a kernel printed with no barrier on it, or a product
of the program, given to a kernel that rounds; the design page, rule U4'), judged by the same rule:
under on and fast its counts are those of off, and under off, when each of its kernels is printed
straight, its fused multiply-adds and multiplications are its kernels' and the program's products
(compositions_expected); and its program's negated products, -(a * b), may be negated
multiplications, one for each (FNMUL negates the rounded product: the program's expression, where
rule U3 excludes a negation folded into a kernel's product, which negates before rounding). Under
on and fast the additions and subtractions and the negated multiplications of every function are
also those of off: a contraction removes an addition with its product, and a negation folded into
a product leaves the multiplications as many.

The round-up interval of four limbs (--upward4; docs/developer/design/upward-k.md, "C++"):
the same check on upward4_unit.cpp, include/kairn/gen/upward4.hpp, gen/objcode_upward4.json and
gen/tests/upward4_compositions.inc. A guard's fallback (upward_fallback_4_cold) is a cold function
of its own, never inlined: it is counted with its caller, it computes no product, and every kernel
that gen/objcode_upward4.json lists as guarded calls it (a call found in its function, in every form).

Standard library only. Exits 1 on any failure, with what was found; a compiler or disassembler that
cannot be run is a failure, never a skip.
"""
import argparse
import concurrent.futures
import copy
import json
import os
import platform
import re
import shutil
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, HERE)
sys.dont_write_bytecode = True   # nothing of a run is written into the source tree
import disasm  # noqa: E402

UNIT = os.path.join(HERE, 'unit.cpp')
UPWARD_UNIT = os.path.join(HERE, 'upward_unit.cpp')
UPWARD2_UNIT = os.path.join(HERE, 'upward2_unit.cpp')
UPWARD4_UNIT = os.path.join(HERE, 'upward4_unit.cpp')
FIXTURE = os.path.join(HERE, 'fixture.cpp')
ENCLOSURE_UNIT = os.path.join(HERE, 'enclosure_unit.cpp')

# The operations of Ball that KAIRN_ENCLOSURE_CODE takes out of their callers, by the full Ball
# kernel each calls (include/kairn/config.hpp), and the forms of enclosure_unit.cpp: a label, its
# macros, and whether the operation's definition is in the object ('in') or outside it ('out').
ENCLOSURE_KERNELS = ['ball_add_1_full', 'ball_sub_1_full', 'ball_mul_1_full', 'ball_scale_1_full',
                     'ball_add_2_full', 'ball_sub_2_full', 'ball_mul_2_full', 'ball_scale_2_full',
                     'ball_mul_pow2_1_full', 'ball_mul_pow2_2_full',
                     'interval_add_1', 'interval_sub_1', 'interval_mul_1',
                     'interval_add_2', 'interval_sub_2', 'interval_mul_2']
ENCLOSURE_FORMS = [
    ('outlined', ['KAIRN_ENCLOSURE_CODE=KAIRN_ENCLOSURE_CODE_OUTLINED'], 'in'),
    ('external', ['KAIRN_ENCLOSURE_CODE=KAIRN_ENCLOSURE_CODE_EXTERNAL'], 'out'),
    ('external with its definitions', ['KAIRN_ENCLOSURE_CODE=KAIRN_ENCLOSURE_CODE_EXTERNAL',
                                       'KAIRN_OBJCODE_DEFINITIONS'], 'in'),
]
# The namespace of the external operations with KAIRN_CHECKS 0, which the unit is compiled with.
EXTERNAL_NAMESPACE = 'external'
TIMEOUT = 600   # seconds per compilation: MSVC has been seen to spin on generated code

# Automatic vectorization off in every compilation of the check (docs/developer/testing.md, "Object
# code"): a vectorizer packs independent operations of the scalar code into one instruction without
# changing any of them (Clang 18 at -O2 puts two of interval_mul_1's FMAs in one vfmadd213pd), and
# the number of operations a packed instruction does cannot be read off it (two live lanes of a
# four-lane register; Clang 18 on x86-64 also packs two of the five FMAs of the step of axpy_2 in
# the scalar rest of its loop, control_vectorized). The explicit SIMD forms are written with
# intrinsics, which these options do not touch. MSVC has no option that turns its vectorizer off:
# /Qvec-report:1 makes it name every loop it vectorized (info C5001), and the check fails on any
# (Tools.compile); no packing by it has been seen.
NO_VECTORIZE = {'clang': ('-fno-vectorize', '-fno-slp-vectorize'), 'gcc': ('-fno-tree-vectorize',),
                'clang-cl': ('/clang:-fno-vectorize', '/clang:-fno-slp-vectorize'), 'msvc': ('/Qvec-report:1',)}

# The flag matrix of each compiler family: optimization levels, contraction settings, and with and
# without the flag that makes the compiler respect a dynamic rounding mode. Every combination is
# a configuration of the full tier; QUICK lists those of the quick tier. The last field of a quick
# configuration says whether both forms of the scalar fix-ups are compiled, or only the compiler's
# own; the full tier compiles both everywhere.
MATRIX = {
    'gnu': {'levels': ['-O0', '-O1', '-O2', '-O3'],
            'contraction': [('-ffp-contract=off',), ('-ffp-contract=on',), ('-ffp-contract=fast',)],
            'rounding': [(), ('-frounding-math',)]},
    'msvc': {'levels': ['/Od', '/O1', '/O2'],
             'contraction': [('/fp:precise',), ('/fp:contract',), ('/fp:strict',)],
             'rounding': [()]},
    # clang-cl: /fp:strict is -ffp-contract=off, /fp:precise and /fp:contract are =on, and =fast
    # has no /fp: spelling (tests/CMakeLists.txt).
    'clang-cl': {'levels': ['/Od', '/O1', '/O2'],
                 'contraction': [('/fp:strict',), ('/fp:precise',), ('/fp:contract',),
                                 ('/clang:-ffp-contract=fast',)],
                 'rounding': [(), ('/clang:-frounding-math',)]},
}
QUICK = {
    'gnu': [('-O0', ('-ffp-contract=fast',), (), False),
            ('-O2', ('-ffp-contract=off',), (), False),
            ('-O2', ('-ffp-contract=on',), (), False),
            ('-O2', ('-ffp-contract=fast',), (), True),
            ('-O3', ('-ffp-contract=fast',), ('-frounding-math',), False)],
    'msvc': [('/Od', ('/fp:precise',), (), False),
             ('/O2', ('/fp:precise',), (), False),
             ('/O2', ('/fp:contract',), (), True),
             ('/O2', ('/fp:strict',), (), False)],
    'clang-cl': [('/Od', ('/fp:precise',), (), False),
                 ('/O2', ('/fp:strict',), (), False),
                 ('/O2', ('/fp:precise',), (), False),
                 ('/O2', ('/clang:-ffp-contract=fast',), (), True),
                 ('/O2', ('/fp:contract',), ('/clang:-frounding-math',), False)],
}


def configurations(family, tier):
    """[(level, contraction options, rounding options, both fix-up forms)] of a tier."""
    if tier == 'quick':
        return QUICK[family]
    m = MATRIX[family]
    return [(level, c, r, True) for level in m['levels'] for c in m['contraction'] for r in m['rounding']]


def label(config):
    level, contraction, rounding, _ = config
    return ' '.join((level,) + contraction + rounding)


class Failure(Exception):
    pass


# --- The tools ------------------------------------------------------------------------------------

class Tools:
    """The compiler, its family, its options, and the disassembler."""

    def __init__(self, args):
        self.cxx = args.cxx
        path = shutil.which(args.cxx)
        if path is None:
            raise Failure(f'no compiler {args.cxx}')
        self.cxx_path = path
        base = os.path.basename(path).lower()
        style = args.style or ('msvc' if re.match(r'^(cl|clang-cl)(\.exe)?$', base) else 'gnu')
        self.msvc_style = style == 'msvc'
        if self.msvc_style:
            clang = (args.compiler_id or '').lower() == 'clang' or base.startswith('clang')
            self.family = 'clang-cl' if clang else 'msvc'
        else:
            self.family = 'gnu'
        self.name = args.compiler_id or {'msvc': 'MSVC', 'clang-cl': 'clang-cl'}.get(self.family)
        version = ''
        if not self.name or self.family == 'gnu':
            version = subprocess.run([path, '--version'], capture_output=True, text=True, errors='replace',
                                     timeout=60).stdout
        if not self.name:
            self.name = (version.splitlines() or ['unknown compiler'])[0]
        # GCC or Clang (Apple clang included) among the compilers with GNU options: CMake's id, or the
        # compiler's own words; and whether it is Apple's (vectorized_failures).
        if self.family == 'gnu':
            said = (args.compiler_id or '').lower()
            self.vendor = 'clang' if 'clang' in said or (not said and 'clang' in version.lower()) else 'gcc'
        else:
            self.vendor = self.family
        self.apple = 'apple' in ((args.compiler_id or '') + ' ' + version).lower()
        # The major version of a compiler with GNU options, from its own words ("clang version
        # 18.1.3", "Apple clang version 21.0.0", "g++ (GCC) 13.3.0"): what a compiler packs is
        # recorded for the versions it was measured with (vectorized_failures).
        m = re.search(r'version (\d+)\.|\) (\d+)\.\d+', version)
        self.major = int(m.group(1) or m.group(2)) if m else None
        # The compiler's own vectorization, off in every compilation of the check (NO_VECTORIZE).
        self.no_vectorize = list(NO_VECTORIZE[self.vendor])
        self.flags = args.flags.split()
        self.packed = args.packed or default_packed()
        self.packed_flags = args.packed_flags.split()
        self.emulator = args.emulator.split()
        self.disassembler, self.flavor = find_disassembler(args.disassembler, self.family, path)

    def compile(self, source, obj, options, defines, packed, cwd, vectorize=False):
        """Compiles source into obj, with the compiler's own vectorization off (no_vectorize, after
        every other option, so that no flag of the build turns it back on) unless `vectorize` (the
        controls that show why it is off)."""
        include = os.path.join(ROOT, 'include')
        table = os.path.join(ROOT, 'gen', 'tests')
        defs = list(defines) + (['KAIRN_OBJCODE_PACKED'] if packed else [])
        isa = self.packed_flags if packed else []
        novec = [] if vectorize else self.no_vectorize
        if self.msvc_style:
            cmd = ([self.cxx, '/nologo', '/std:c++20', '/c'] + list(options) + [f'/D{d}' for d in defs]
                   + self.flags + isa + novec + ['/I', include, '/I', table, source, f'/Fo{obj}'])
        else:
            cmd = ([self.cxx, '-std=c++20', '-c'] + list(options) + [f'-D{d}' for d in defs]
                   + self.flags + isa + novec + ['-I', include, '-I', table, source, '-o', obj])
        out = run(cmd, cwd, 'compiling')
        vectorized = [line.strip() for line in out.splitlines() if 'C5001' in line]
        if self.family == 'msvc' and not vectorize and vectorized:
            raise Failure(f'MSVC vectorized {len(vectorized)} loops of {os.path.basename(source)}, which the '
                          f'check counts compiled without vectorization (/Qvec-report:1, info C5001):\n      '
                          + '\n      '.join(vectorized))
        return cmd

    def link(self, obj, exe, cwd):
        if self.msvc_style:
            cmd = [self.cxx, '/nologo', obj, f'/Fe{exe}']
        else:
            cmd = [self.cxx] + self.flags + [obj, '-o', exe]
        run(cmd, cwd, 'linking')

    def disassemble(self, obj, cwd):
        if self.flavor == 'dumpbin':
            cmd = [self.disassembler, '/nologo', '/disasm:nobytes', obj]
        else:
            cmd = [self.disassembler, '-d', '-r', '--no-show-raw-insn'] + \
                (['--show-all-symbols'] if self.flavor == 'llvm' else []) + [obj]
        text = run(cmd, cwd, 'disassembling')
        with open(obj + '.dis', 'w', encoding='utf-8') as f:
            f.write(text)
        return text


def default_packed():
    machine = platform.machine().lower()
    if machine in ('arm64', 'aarch64'):
        return 'neon'
    if machine in ('x86_64', 'amd64'):
        return 'avx2'
    return 'none'


def find_disassembler(given, family, cxx_path):
    """(path, flavor): flavor is 'gnu' or 'llvm' (objdump) or 'dumpbin'."""
    looked = []
    if given:
        candidates = [given]
    elif family == 'msvc':
        candidates = [os.path.join(os.path.dirname(cxx_path), 'dumpbin.exe'), 'dumpbin']
    elif family == 'clang-cl':
        candidates = [os.path.join(os.path.dirname(cxx_path), 'llvm-objdump.exe'), 'llvm-objdump']
    else:
        candidates = ['objdump', 'llvm-objdump']
    for c in candidates:
        looked.append(c)
        path = c if os.path.isfile(c) else shutil.which(c)
        if not path:
            continue
        if os.path.basename(path).lower().startswith('dumpbin'):
            return path, 'dumpbin'
        version = subprocess.run([path, '--version'], capture_output=True, text=True, errors='replace',
                                 timeout=60).stdout
        if 'GNU objdump' in version:
            return path, 'gnu'
        if 'LLVM' in version:
            return path, 'llvm'
        raise Failure(f'{path} is neither GNU objdump, LLVM objdump nor dumpbin: {version[:200]!r}')
    raise Failure('no disassembler: looked for ' + ', '.join(looked) + '. The check cannot run '
                  'without one (docs/developer/testing.md, "Object code").')


def run(cmd, cwd, what):
    try:
        r = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, errors='replace', timeout=TIMEOUT)
    except subprocess.TimeoutExpired:
        raise Failure(f'{what} took more than {TIMEOUT} s: {" ".join(cmd)}')
    except OSError as e:
        raise Failure(f'{what}: {e}: {" ".join(cmd)}')
    if r.returncode != 0:
        raise Failure(f'{what} failed ({r.returncode}): {" ".join(cmd)}\n{r.stdout}{r.stderr}')
    return r.stdout


# --- The rule -------------------------------------------------------------------------------------

def load_expected(path):
    with open(path, encoding='utf-8') as f:
        doc = json.load(f)
    names = doc['counts']
    kernels = {k: {form: {t: dict(zip(names, row)) for t, row in types.items()}
                   for form, types in forms.items()}
               for k, forms in doc['kernels'].items()}
    return kernels, doc['limb_types']


def load_fold_expected(path):
    """{fold: {form: {limb type: [{'part', 'least', counts...}]}}} of gen/objcode.json ("folds"), or
    {} when it has none."""
    with open(path, encoding='utf-8') as f:
        doc = json.load(f)
    names = doc.get('fold_parts', [])
    return {fd: {form: {t: [dict(zip(names, part)) for part in parts] for t, parts in types.items()}
                 for form, types in forms.items()}
            for fd, forms in doc.get('folds', {}).items()}


# The most copies of one part of a fold's function that a compiler is taken to make (unrolling
# and peeling of its loops): the counts are judged against every number of copies up to it.
FOLD_COPIES = 64


def _sums(parts, key, alt, limit):
    """Every total, up to limit, of the counts `key` (or `alt`, for a copy whose identical
    operations a compiler merged) of each part taken at least `least` times and at most
    FOLD_COPIES."""
    totals = {0}
    for p in parts:
        values = {p[key], p[alt]}
        nxt = set()
        for t in totals:
            if values == {0}:            # any number of copies of a part that asks for none
                nxt.add(t)
                continue
            if p['least'] == 0:
                nxt.add(t)
            frontier = {t}
            for copy in range(1, FOLD_COPIES + 1):
                frontier = {x + v for x in frontier for v in values if x + v <= limit}
                if not frontier:
                    break
                if copy >= p['least']:
                    nxt |= frontier
        totals = nxt
    return totals


def judge_fold(count, parts):
    """(failure text or None, how) for a fold's function: its fused instructions and its plain
    multiplications are what some number of copies of its parts ask for, each part at least as
    often as the printed function has it (a loop unrolled holds its step several times), and
    nothing else: no call outside the object, no declared contractable multiply-add."""
    f, m = len(count.fma), len(count.mul)
    problems = []
    if any(p['muladd'] for p in parts):
        problems.append('a part has declared contractable multiply-adds (muladd), for which the check has no rule yet')
    if any(p['consteval_mul'] for p in parts):
        problems.append('a part has a branch of constant evaluation, which a fold has not')
    described = ', '.join(f'{p["part"]} {p["fma"]}' + (f' or {p["fma_distinct"]}' if p['fma_distinct'] != p['fma'] else '')
                          + f' at least {p["least"]} times' for p in parts)
    if f not in _sums(parts, 'fma', 'fma_distinct', f):
        problems.append(f'{f} fused multiply-adds, which no number of copies of the parts makes ({described})')
    if m not in _sums(parts, 'mul', 'mul_distinct', m):
        muls = ', '.join(f'{p["part"]} {p["mul"]}' for p in parts)
        problems.append(f'{m} plain multiplications, which no number of copies of the parts makes ({muls})')
    for fn, sym in count.external:
        problems.append(f'calls {sym} outside the object (in {fn}): what it executes cannot be counted')
    for fn, insn in count.unknown:
        problems.append(f'a call or jump whose target is not known (in {fn}: {insn})')
    if problems:
        detail = []
        if count.fma:
            detail.append('fused: ' + '; '.join(f'{fn}: {i}' for fn, i in count.fma))
        if count.mul:
            detail.append('multiplications: ' + '; '.join(f'{fn}: {i}' for fn, i in count.mul))
        return '; '.join(problems) + ''.join(f'\n        {d}' for d in detail), set()
    return None, set()


def judge(count, e):
    """(failure text or None, how): how says which alternatives of the rule held, for the tally:
    'each' or 'distinct' where the two counts of FMAs differ, and 'consteval' where the
    constant-evaluation branch was emitted."""
    f, m = len(count.fma), len(count.mul)
    problems = []
    if e['muladd']:
        problems.append(f'{e["muladd"]} declared contractable multiply-adds (muladd), for which the '
                        f'check has no rule yet')
    if f not in (e['fma'], e['fma_distinct']):
        alt = '' if e['fma'] == e['fma_distinct'] else f' or {e["fma_distinct"]} (identical ones once)'
        problems.append(f'{f} fused multiply-adds, expected {e["fma"]}{alt}')
    plain = {e['mul'], e['mul_distinct']}
    with_ce = {x + e['consteval_mul'] for x in plain} if e['consteval_mul'] else set()
    if m not in plain | with_ce:
        alt = ''.join(f' or {x} (identical ones once)' for x in sorted(plain - {e['mul']}))
        alt += ''.join(f' or {x} (with the branch of constant evaluation)' for x in sorted(with_ce))
        problems.append(f'{m} plain multiplications, expected {e["mul"]}{alt}')
    for fn, sym in count.external:
        problems.append(f'calls {sym} outside the object (in {fn}): what it executes cannot be counted')
    for fn, insn in count.unknown:
        problems.append(f'a call or jump whose target is not known (in {fn}: {insn})')
    how = set()
    if e['fma'] != e['fma_distinct']:
        how.add('each' if f == e['fma'] else 'distinct')
    if m in with_ce and m not in plain:
        how.add('consteval')
    if problems:
        detail = []
        if count.fma:
            detail.append('fused: ' + '; '.join(f'{fn}: {i}' for fn, i in count.fma))
        if count.mul:
            detail.append('multiplications: ' + '; '.join(f'{fn}: {i}' for fn, i in count.mul))
        return '; '.join(problems) + ''.join(f'\n        {d}' for d in detail), how
    return None, how


def unit_form(program):
    """The form of the scalar fix-ups the unit was compiled with: its marker function says."""
    call = program.find('kairn_objcode_fixups_call') is not None
    inline = program.find('kairn_objcode_fixups_inline') is not None
    if call == inline:
        raise Failure('the unit has neither or both markers of the form of its fix-ups')
    return 'scalar_call' if call else 'scalar'


def check_program(program, expected, limb_types, packed, folds=None):
    """(failures, tally, functions checked) of one object file of the unit; a failure is (kernel
    or fold, or None, text). `folds` are the expectations of the folds (load_fold_expected)."""
    form = unit_form(program)
    failures, tally, n = [], {}, 0
    folds = folds or {}
    fold_forms = ['seq', 'lanes'] + (['packed'] if packed else [])
    for fold, forms in folds.items():
        for fform in fold_forms:
            if fform not in forms:
                continue
            for t in limb_types:
                name = f'kairn_objcode_fold_{fform}_{t}_{fold}'
                f = program.find(name)
                if f is None:
                    failures.append((fold, f'fold {fold} {fform} {t}: no function {name} in the disassembly'))
                    continue
                n += 1
                count = program.count(f)
                text, _ = judge_fold(count, forms[fform][t])
                if count.calls:
                    tally['calls'] = tally.get('calls', 0) + 1
                if text:
                    failures.append((fold, f'fold {fold} {fform} {t}: {text}'))
    known_folds = {f'kairn_objcode_fold_{ff}_{t}_{fd}' for fd, forms in folds.items() for ff in fold_forms
                   if ff in forms for t in limb_types}
    for fn in program.functions:
        if program.owner(fn) is not fn:
            continue
        for fname in fn.names:
            plain = fname[1:] if fname.startswith('_kairn_objcode_') else fname
            if re.match(r'^kairn_objcode_fold_(seq|lanes|packed)_', plain) and plain not in known_folds:
                failures.append((None, f'{plain}: a function of the unit with no counts in gen/objcode.json'))
    families = ['scalar'] + (['packed'] if packed else [])
    for kernel, forms in expected.items():
        for family in families:
            for t in limb_types:
                name = f'kairn_objcode_{family}_{t}_{kernel}'
                f = program.find(name)
                where = f'{family} {t} {kernel}' + (f' ({form})' if family == 'scalar' else '')
                if f is None:
                    failures.append((kernel, f'{where}: no function {name} in the disassembly'))
                    continue
                n += 1
                count = program.count(f)
                text, how = judge(count, forms[form if family == 'scalar' else 'packed'][t])
                if count.calls:
                    how.add('calls')
                if any(program.owner(g) is f and g is not f for g in program.functions):
                    how.add('split')
                for h in how:
                    tally[h] = tally.get(h, 0) + 1
                if text:
                    failures.append((kernel, f'{where}: {text}'))
    # Every function of the unit is a kernel of the expectations: a stale gen/objcode.json, or
    # runner_kernels.inc ahead of it, is a failure too.
    known = {f'kairn_objcode_{fam}_{t}_{k}' for k in expected for fam in families for t in limb_types}
    for fn in program.functions:
        if program.owner(fn) is not fn:
            continue                        # a part of a function (F.cold), counted with it
        for name in fn.names:
            plain = name[1:] if name.startswith('_kairn_objcode_') else name
            if re.match(r'^kairn_objcode_(scalar|packed)_', plain) and plain not in known:
                failures.append((None, f'{plain}: a function of the unit with no counts in gen/objcode.json'))
    return failures, tally, n


def check_enclosure_program(program, expected, limb_types, where):
    """(failures, functions checked) of one object file of enclosure_unit.cpp. Each function of the
    unit must have no fused multiply-add and no multiplication of its own: the operation is a call.
    With where 'in', the function it calls is in the object, and with it the counts are those of the
    operation's kernel, by the rule of judge(); with 'out', it calls the operation outside the object
    (a symbol of the namespace kairn::detail::external), once, and nothing it executes in the object
    has a fused multiply-add or a multiplication."""
    form = unit_form(program)
    failures, n = [], 0
    for kernel in ENCLOSURE_KERNELS:
        for t in limb_types:
            name = f'kairn_objcode_enclosure_{t}_{kernel}'
            f = program.find(name)
            where_text = f'{t} {kernel} ({form})'
            if f is None:
                failures.append((kernel, f'{where_text}: no function {name} in the disassembly'))
                continue
            n += 1
            count = program.count(f)
            own_names = {p.names[0] for p in program.parts.get(id(f), [f])}
            own = [i for fn, i in count.fma + count.mul if fn in own_names]
            problems = []
            if own:
                problems.append(f'{len(own)} fused multiply-adds or multiplications of its own '
                                f'({"; ".join(own)}): the operation is not a call')
            if where == 'in':
                text, _ = judge(count, expected[kernel][form][t])
                if text:
                    problems.append(text)
                if not count.calls:
                    problems.append('it calls no function of the object')
            else:
                ops = [sym for _, sym in count.external if EXTERNAL_NAMESPACE in sym]
                others = [sym for _, sym in count.external if EXTERNAL_NAMESPACE not in sym]
                if len(ops) != 1:
                    problems.append(f'{len(ops)} calls of an external operation (kairn::detail::'
                                    f'{EXTERNAL_NAMESPACE}), expected one')
                if others:
                    problems.append('calls outside the object that are not the operation: ' + ', '.join(others))
                if count.fma or count.mul:
                    problems.append(f'{len(count.fma)} fused multiply-adds and {len(count.mul)} '
                                    f'multiplications in the object, expected none')
                for fn, insn in count.unknown:
                    problems.append(f'a call or jump whose target is not known (in {fn}: {insn})')
            if problems:
                failures.append((kernel, f'{where_text}: ' + '; '.join(problems)))
    return failures, n


def check_enclosures(tools, config, index, workdir, expected, limb_types):
    """[(text, ok)] of enclosure_unit.cpp in one configuration, in each of its forms."""
    level, contraction, rounding, _ = config
    options = (level,) + contraction + rounding
    out = []
    for i, (label_, defines, where) in enumerate(ENCLOSURE_FORMS):
        obj = os.path.join(workdir, f'enclosure-{index}-{i}.{"obj" if tools.msvc_style else "o"}')
        t0 = time.time()
        try:
            tools.compile(ENCLOSURE_UNIT, obj, options, defines + ['KAIRN_CHECKS=0'], False, workdir)
            program = disasm.Program(tools.disassemble(obj, workdir))
            failures, n = check_enclosure_program(program, expected, limb_types, where)
        except (Failure, ValueError) as e:
            out.append((f'{label(config)}, operations of Ball {label_}: FAILED: {e}', False))
            continue
        took = f'{time.time() - t0:.1f} s'
        head = f'{label(config)}, operations of Ball {label_}'
        if failures:
            out.append((f'{head}: FAILED, {len(failures)} of {n} functions ({took}):', False))
            out += [(f'    {text}', False) for _, text in failures]
        else:
            what = ('each a call of a function of the object with the counts of its kernel' if where == 'in'
                    else 'each a call of the external operation, nothing computed in the object')
            out.append((f'{head}: {n} functions, {what}: ok ({took})', True))
    return out


def describe(tally, n):
    parts = []
    if tally.get('each') or tally.get('distinct'):
        parts.append(f'where identical FMAs could be merged, each compiled in {tally.get("each", 0)} '
                     f'and merged in {tally.get("distinct", 0)}')
    if tally.get('consteval'):
        parts.append(f'the constant-evaluation branch emitted in {tally["consteval"]}')
    if tally.get('calls'):
        parts.append(f'{tally["calls"]} call other functions of the object')
    if tally.get('split'):
        parts.append(f'{tally["split"]} have a part of their own (F.cold)')
    return f'{n} functions' + (f' ({"; ".join(parts)})' if parts else '')


# --- The check ------------------------------------------------------------------------------------

def check_configuration(tools, config, index, workdir, expected, limb_types, folds=None):
    """[(text, ok)] of one configuration: the compiler's own form of the fix-ups, with the packed
    kernels, and where asked the other form, scalar only."""
    level, contraction, rounding, both = config
    options = (level,) + contraction + rounding
    out = []
    first = None
    packed = tools.packed != 'none'
    for pass_ in (0, 1) if both else (0,):
        obj = os.path.join(workdir, f'unit-{index}-{pass_}.{"obj" if tools.msvc_style else "o"}')
        t0 = time.time()
        if pass_ == 0:
            defines, with_packed = [], packed
        else:
            defines, with_packed = [f'KAIRN_GEN_FIXUP_CALL={0 if first == "scalar_call" else 1}'], False
        try:
            tools.compile(UNIT, obj, options, defines, with_packed, workdir)
            program = disasm.Program(tools.disassemble(obj, workdir))
            form = unit_form(program)
            failures, tally, n = check_program(program, expected, limb_types, with_packed, folds)
        except (Failure, ValueError) as e:
            out.append((f'{label(config)}: FAILED: {e}', False))
            continue
        first = first or form
        which = 'as calls' if form == 'scalar_call' else 'inline'
        own = "the compiler's own" if pass_ == 0 else 'the other'
        head = f'{label(config)}, fix-ups {which} ({own} form){", packed " + tools.packed if with_packed else ""}'
        took = f'{time.time() - t0:.1f} s'
        if failures:
            out.append((f'{head}: FAILED, {len(failures)} of {n} functions ({took}):', False))
            out += [(f'    {text}', False) for _, text in failures]
        else:
            out.append((f'{head}: {describe(tally, n)}: ok ({took})', True))
    # The operations of Ball outlined and external, in the configurations that compile both forms
    # of the fix-ups: every one of the full tier, and in the quick tier the one with contraction
    # forced on at -O2 or /O2.
    if both:
        out += check_enclosures(tools, config, index, workdir, expected, limb_types)
    return out


def check(tools, args, expected, limb_types, folds=None):
    configs = configurations(tools.family, args.tier)
    print(f'objcode: {tools.cxx_path} ({tools.name}, {tools.family} matrix, {args.tier} tier: '
          f'{len(configs)} configurations); disassembler {tools.disassembler} ({tools.flavor}); '
          f'packed: {tools.packed}{" with " + " ".join(tools.packed_flags) if tools.packed_flags else ""}; '
          f'options for every compilation: {" ".join(tools.flags) or "none"}; the compiler\'s own '
          f'vectorization: ' + ('none allowed, reported by /Qvec-report:1' if tools.vendor == 'msvc' else
                                'off, ' + ' '.join(tools.no_vectorize)), flush=True)
    if tools.packed == 'none':
        print('objcode: no packed backend for this target: the packed kernels are NOT checked')
    ok = True
    with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
        jobs = [pool.submit(check_configuration, tools, c, i, args.workdir, expected, limb_types, folds)
                for i, c in enumerate(configs)]
        for job in jobs:
            for text, good in job.result():
                print('  ' + text, flush=True)
                ok = ok and good
    return ok


# --- The negative controls ------------------------------------------------------------------------

FIXTURE_COUNTS = {'fma': 0, 'fma_distinct': 0, 'mul': 1, 'mul_distinct': 1, 'consteval_mul': 0,
                  'muladd': 0}
# The loop of the fixture, judged as the loop of a fold: its step, one FMA and one product per
# element, at least once.
LOOP_PARTS = [{'part': 'step', 'least': 1, 'fma': 1, 'fma_distinct': 1, 'mul': 1, 'mul_distinct': 1,
               'consteval_mul': 0, 'muladd': 0}]
LOOP_PREFIX = 'kairn_objcode_fixture_loop_'


def control_fixture(tools, config, index, workdir):
    """(lines, ok, fused functions) of the textbook fixture in one configuration."""
    level, contraction, rounding, _ = config
    options = (level,) + contraction + rounding
    obj = os.path.join(workdir, f'fixture-{index}.{"obj" if tools.msvc_style else "o"}')
    exe = os.path.join(workdir, f'fixture-{index}{".exe" if os.name == "nt" else ""}')
    packed = tools.packed != 'none'
    try:
        tools.compile(FIXTURE, obj, options, [], packed, workdir)
        tools.link(obj, exe, workdir)
        observed = {}
        for line in run(tools.emulator + [exe], workdir, 'running the fixture').splitlines():
            name, verdict = line.split()
            observed[name] = verdict
        program = disasm.Program(tools.disassemble(obj, workdir))
    except (Failure, ValueError) as e:
        return [f'{label(config)}: FAILED: {e}'], False, []
    lines, ok, fused = [], True, []
    for name, verdict in sorted(observed.items()):
        f = program.find(name)
        if f is None:
            lines.append(f'{name}: no such function in the disassembly')
            ok = False
            continue
        if name.startswith(LOOP_PREFIX):
            text, _ = judge_fold(program.count(f), LOOP_PARTS)
        else:
            text, _ = judge(program.count(f), FIXTURE_COUNTS)
        contracted = verdict in ('fused', 'mixed')
        if verdict not in ('fused', 'unfused', 'mixed') or (verdict == 'mixed' and not name.startswith(LOOP_PREFIX)):
            lines.append(f'{name}: the program computed neither result ({verdict})')
            ok = False
        elif (text is not None) != contracted:
            ok = False
            lines.append(f'{name}: {verdict} at run time, but the check '
                         f'{"failed: " + text if text else "passed"}')
        if contracted:
            fused.append(name.replace('kairn_objcode_fixture_', '') + (' (some elements)' if verdict == 'mixed' else ''))
    head = f'{label(config)}: ' + (f'fused {", ".join(fused)}; the check fails on exactly those'
                                   if fused else 'nothing fused; the check passes')
    return [head + ('' if ok else ': FAILED')] + ['    ' + x for x in lines], ok, fused


def control_counts(tools, workdir, expected, limb_types, folds=None):
    """(lines, ok): the unit judged against counts with two kernels changed."""
    config = next(c for c in configurations(tools.family, 'quick') if c[0] not in ('-O0', '/Od'))
    changed = copy.deepcopy(expected)
    for forms in changed['mul_2_2'].values():
        for e in forms.values():
            e['fma'] += 1
            e['fma_distinct'] += 1
    for forms in changed['add_2_2_full'].values():
        for e in forms.values():
            e['mul'] -= 1
            e['mul_distinct'] -= 1
    obj = os.path.join(workdir, f'unit-counts.{"obj" if tools.msvc_style else "o"}')
    packed = tools.packed != 'none'
    try:
        level, contraction, rounding, _ = config
        tools.compile(UNIT, obj, (level,) + contraction + rounding, [], packed, workdir)
        program = disasm.Program(tools.disassemble(obj, workdir))
        failures, _, n = check_program(program, changed, limb_types, packed, folds)
    except (Failure, ValueError) as e:
        return [f'wrong counts, {label(config)}: FAILED: {e}'], False
    failed = sorted({str(kernel) for kernel, _ in failures})
    ok = failed == ['add_2_2_full', 'mul_2_2'] and len(failures) == 2 * len(limb_types) * (1 + packed)
    return [f'wrong counts (mul_2_2 one FMA more, add_2_2_full one multiplication fewer), '
            f'{label(config)}: the check fails on {len(failures)} of {n} functions, of '
            f'{", ".join(failed) or "no kernel"}' + ('' if ok else ': FAILED, expected exactly the '
                                                      'functions of those two kernels')], ok


# What the check finds when the unit is compiled WITH the compiler's own vectorization, in the
# configuration of control_vectorized: the functions it fails on for the packing alone, by
# compiler. Clang on x86-64 vectorizes the loop of axpy_2 and axpy_2_entry (double) and, in its
# scalar rest, packs two of the step's five independent FMAs into one 128-bit vfmadd231pd: nine
# fused instructions in F_seq, fourteen in F_packed (whose rest is a loop too), which no number of
# copies of the step makes, with the same operations; and, since the step of axpy_2_entry guards
# every limb of a, x and y (rule R3, the factors of a fused operation), F_lanes of axpy_2_entry too,
# fourteen fused instructions (measured with Clang 18 when those guards were added). The other
# compilers seen (GCC 13 on x86-64,
# Apple clang and GCC 16 on AArch64) vectorize these loops in whole copies of the step, which the
# rule counts as copies. Clang on x86-64 also packs two independent FMAs of the scalar code of four
# interval kernels into one instruction, for double and float (control_packing: interval_mul_1
# among them), and Apple clang on AArch64 two of interval_add_2 and of interval_sub_2 into one
# fmla on .2d or .2s, in the form of the fix-ups that is a call (measured with Clang 18, Apple
# clang 21 and GCC 16 on the joined tree of the folds and the intervals; GCC packs none). Clang 18
# on x86-64 also packs the two independent FMAs of acc_mul_1, the running sum and the sum of
# magnitudes, into one vfmadd213pd (or ps), for double and float (Apple clang 21 and GCC do not:
# measured with the accumulator's kernels), and those of its guarded form acc_mul_entry_1 (measured
# when it was added). With the conversions of two limbs of stage B2, both
# Clangs pack the same pairs in the kernels that make the bounds of a ball of two limbs by the
# directed sums (ball_to_interval_2, and the hull and the intersection of balls of two limbs, which
# call it) and in the midpoint and radius of two limbs (two add_ball_2_2 of independent
# differences: interval_mid_rad_2 and interval_to_ball_2); Clang on x86-64 also in the split of a
# ball, whose two ball sums are independent (ball_split_1, ball_split_2; measured with Clang 18 and
# Apple clang 21, GCC 13 and GCC 16 packing none). Clang 18 on x86-64 also packs two independent
# FMAs of the experimental four-limb product mul_4_4 into one vfmadd231pd, for double only
# (VECTORIZED_SCALAR_DOUBLE; measured when the kernel was added, Apple clang 21 and GCC 13 packing
# none). With stage S1, Apple clang 21 packs the two independent products of the ties away from
# zero of the two bounds in the roundings of an interval, interval_round_away_1 and
# interval_round_away_2 (measured on the Mac when they were added), and Clang 18 on x86-64 packs
# the same two kernels and the two independent products of the square of an interval of one limb,
# interval_sqr_1 (measured on the Linux machine when they were added; GCC 13 packs none). With stage
# S3, Clang 18 on x86-64 packs the two independent remainders (fms) of the bounds of the square root
# of an interval of one limb, interval_sqrt_1, into one vfmsub213pd, and packs nothing of the
# division interval_div_1 (measured on the Linux machine when they were added; Apple clang 21 and
# GCC 13 pack neither); with the second part of stage S3 (version 0.15.0), Clang 18 on x86-64 packs
# the twelve FMAs of the two-limb division interval_div_2, whose two bounds are computed apart, in
# pairs into six 128-bit instructions (vfmadd213pd and the like, or ps), for double and float, and
# nothing of the two-limb root interval_sqrt_2 (measured on the Linux machine when they were added;
# Apple clang 21 and GCC 13 pack neither). An entry
# that stops holding, a compiler that stops packing or another that starts, fails the control: the
# table is what we know, not what we expect. It is what we know of the VERSIONS measured: of
# another version, or of a compiler never measured (clang-cl, Clang on AArch64), the control
# reports what it packs and does not judge it. The hosted runners of CI showed why: their Apple
# clang packs interval_mul_1 and not the two of the table, Clang on AArch64 packs three kernels,
# and clang-cl, in its first optimized configuration, none.
RECORDED_VERSIONS = {'clang x86-64': (18,), 'apple clang aarch64': (21,), 'gcc': (13, 16)}
VECTORIZED_SCALAR = {'clang x86-64': ('acc_mul_1', 'acc_mul_entry_1', 'ball_from_interval_2', 'interval_add_2',
                                      'interval_mul_1', 'interval_sub_2', 'ball_to_interval_2', 'ball_hull_2',
                                      'ball_intersection_2', 'interval_mid_rad_2', 'interval_to_ball_2', 'ball_split_1',
                                      'ball_split_2', 'interval_round_away_1', 'interval_round_away_2',
                                      'interval_sqr_1', 'interval_sqrt_1', 'interval_div_2'),
                     'apple clang aarch64': ('interval_add_2', 'interval_sub_2', 'ball_to_interval_2', 'ball_hull_2',
                                             'ball_intersection_2', 'interval_mid_rad_2', 'interval_to_ball_2',
                                             'interval_round_away_1', 'interval_round_away_2')}
VECTORIZED_SCALAR_DOUBLE = {'clang x86-64': ('mul_4_4',)}


def vectorized_failures(tools, packed):
    """The functions on which the check fails when the compiler vectorizes by itself, sorted; None
    when nothing is recorded for this compiler and version."""
    machine = platform.machine().lower()
    if tools.vendor == 'msvc':
        return []       # its vectorization cannot be turned off: the check itself is the record
    if tools.vendor == 'gcc':
        return [] if tools.major in RECORDED_VERSIONS['gcc'] else None
    if tools.vendor != 'clang':
        return None     # clang-cl: never measured
    if not tools.apple and machine in ('x86_64', 'amd64'):
        if tools.major not in RECORDED_VERSIONS['clang x86-64']:
            return None
        forms = ['seq'] + (['packed'] if packed else [])
        return sorted([f'fold {fold} {form} double' for fold in ('axpy_2', 'axpy_2_entry') for form in forms]
                      + ['fold axpy_2_entry lanes double']
                      + [f'scalar {t} {k} (scalar)' for k in VECTORIZED_SCALAR['clang x86-64']
                         for t in ('double', 'float')]
                      + [f'scalar double {k} (scalar)' for k in VECTORIZED_SCALAR_DOUBLE['clang x86-64']])
    if tools.apple and machine in ('arm64', 'aarch64'):
        if tools.major not in RECORDED_VERSIONS['apple clang aarch64']:
            return None
        return sorted(f'scalar {t} {k} (scalar_call)' for k in VECTORIZED_SCALAR['apple clang aarch64']
                      for t in ('double', 'float'))
    return None


def control_vectorized(tools, workdir, expected, limb_types, folds=None):
    """(lines, ok): the unit compiled with the compiler's own vectorization, as by default, and
    judged by the same rule: it must fail on exactly the functions of vectorized_failures, when
    they are recorded for this compiler and version; otherwise what it fails on is reported."""
    config = next(c for c in configurations(tools.family, 'quick') if c[0] not in ('-O0', '/Od'))
    obj = os.path.join(workdir, f'unit-vectorized.{"obj" if tools.msvc_style else "o"}')
    packed = tools.packed != 'none'
    try:
        level, contraction, rounding, _ = config
        tools.compile(UNIT, obj, (level,) + contraction + rounding, [], packed, workdir, vectorize=True)
        program = disasm.Program(tools.disassemble(obj, workdir))
        failures, _, n = check_program(program, expected, limb_types, packed, folds)
    except (Failure, ValueError) as e:
        return [f'with the compiler\'s own vectorization, {label(config)}: FAILED: {e}'], False
    found = sorted(text.split(':')[0] for _, text in failures)
    want = vectorized_failures(tools, packed)
    if want is None:
        version = f' {tools.major}' if tools.major else ''
        return [f'with the compiler\'s own vectorization (no {" ".join(tools.no_vectorize)}), {label(config)}: '
                f'the check fails on {len(found)} of {n} functions'
                + (f' ({", ".join(found)})' if found else '')
                + f' (reported, not judged: nothing is recorded for {tools.name}{version} on '
                  f'{platform.machine().lower()})'], True
    ok = found == want
    head = (f'with the compiler\'s own vectorization (no {" ".join(tools.no_vectorize)}), {label(config)}: '
            f'the check fails on {len(found)} of {n} functions'
            + (f' ({", ".join(found)})' if found else ''))
    if ok:
        return [head + (', as recorded for this compiler: the packing alone' if want else
                        ', as recorded for this compiler')], True
    return ([head + f': FAILED, recorded for this compiler: {", ".join(want) or "none"}']
            + ['    ' + text for _, text in failures]), False


def ordinary_inline(kernel):
    """Whether the kernel's C++ is an ordinary inline function, not forced inline: the field
    ordinary_inline of its description in gen/kernels (gen/README.md)."""
    path = os.path.join(ROOT, 'gen', 'kernels', f'{kernel}.kernel')
    with open(path, encoding='utf-8') as f:
        return any(line.startswith('ordinary_inline:') for line in f)


def control_enclosures(tools, workdir, expected, limb_types):
    """(lines, ok): enclosure_unit.cpp compiled with the operations of Ball and Interval inline, as
    by default, and judged as the outlined form. Every function must fail, its operation not being
    a call, but two kinds, whose expectation the data say: an operation whose kernel has no fused
    multiply-add and no product (gen/objcode.json: interval_add_1, interval_sub_1) has nothing that
    tells its inline code from a call, so it is not judged; and an operation whose kernel is an
    ordinary inline function (gen/kernels, ordinary_inline: interval_mul_2) may be a call of the
    kernel in the inline setting too, by design, so what the compiler did is reported, not judged."""
    config = next(c for c in configurations(tools.family, 'quick') if c[0] not in ('-O0', '/Od'))
    obj = os.path.join(workdir, f'enclosure-inline.{"obj" if tools.msvc_style else "o"}')
    try:
        level, contraction, rounding, _ = config
        tools.compile(ENCLOSURE_UNIT, obj, (level,) + contraction + rounding,
                      ['KAIRN_ENCLOSURE_CODE=KAIRN_ENCLOSURE_CODE_INLINE', 'KAIRN_CHECKS=0'], False, workdir)
        program = disasm.Program(tools.disassemble(obj, workdir))
        failures, n = check_enclosure_program(program, expected, limb_types, 'in')
        form = unit_form(program)
    except (Failure, ValueError) as e:
        return [f'the operations of Ball and Interval inline, judged as outlined, {label(config)}: FAILED: {e}'], False
    # The functions the check failed as not a call: (kernel, limb type), the type first in the text.
    not_call = {(k, text.split()[0]) for k, text in failures if 'the operation is not a call' in text}
    nothing = [(k, t) for k in ENCLOSURE_KERNELS for t in limb_types
               if expected[k][form][t]['fma'] == 0 and expected[k][form][t]['mul'] == 0]
    ordinary = [(k, t) for k in ENCLOSURE_KERNELS for t in limb_types if ordinary_inline(k)]
    judged = [(k, t) for k in ENCLOSURE_KERNELS for t in limb_types if (k, t) not in nothing + ordinary]
    failed = [kt for kt in judged if kt in not_call]
    ok = n == len(ENCLOSURE_KERNELS) * len(limb_types) and len(failed) == len(judged)
    lines = [f'the operations of Ball and Interval inline (KAIRN_ENCLOSURE_CODE_INLINE), judged as outlined, '
             f'{label(config)}: the check fails on {len(failed)} of the {len(judged)} functions it can tell from '
             f'a call as not a call' + ('' if ok else ': FAILED, expected every one')]
    if nothing:
        lines.append('    not judged, their kernels having no fused multiply-add and no product: '
                     + ', '.join(f'{t} {k}' for k, t in nothing))
    for k, t in ordinary:
        how = 'inlined the kernel' if (k, t) in not_call else 'called the kernel, an ordinary inline function'
        lines.append(f'    {t} {k}: the compiler {how} (reported, not judged)')
    return lines, ok


# A fused instruction that operates on a vector register: x86-64 vfmadd213pd and the like (pd, ps),
# AArch64 fmla/fmls on .2d, .4s or .2s.
PACKED_FMA = re.compile(r'\bv?f(n)?m(add|sub)\w*p[sd]\b|\bfml[as]\b.*\.\d+[sd]\b', re.I)


def control_packing(tools, workdir, expected, limb_types):
    """(lines, ok): why every compilation of the check turns automatic vectorization off. The unit
    compiled at -O2 with contraction off and the vectorizer on (the compiler's default), and its
    scalar functions judged by the same counts. With Clang on x86-64 the check must fail there, on
    interval_mul_1 among others, and only because scalar functions compute FMAs of the IR two to a
    packed instruction (fewer fused instructions than the IR's, at least one of them packed, the
    multiplications as counted): an expected failure, so that it shows when a compiler stops
    packing. Of another compiler what it does is reported, and not judged."""
    if tools.vendor == 'msvc':
        return [f'automatic vectorization on: not compiled, {tools.name} has no option to turn it off here '
                '(/Qvec-report:1 only reports, and the check itself would show a packing)'], True
    config = next(c for c in configurations(tools.family, 'quick') if c[0] in ('-O2', '/O2'))
    obj = os.path.join(workdir, f'unit-packing.{"obj" if tools.msvc_style else "o"}')
    packed = tools.packed != 'none'
    try:
        level, contraction, rounding, _ = config
        tools.compile(UNIT, obj, (level,) + contraction + rounding, [], packed, workdir, vectorize=True)
        program = disasm.Program(tools.disassemble(obj, workdir))
        form = unit_form(program)
    except (Failure, ValueError) as e:
        return [f'automatic vectorization on, {label(config)}: FAILED: {e}'], False
    packing, other = [], []
    for kernel, forms in expected.items():
        for t in limb_types:
            f = program.find(f'kairn_objcode_scalar_{t}_{kernel}')
            if f is None:
                other.append(f'{t} {kernel}: no function')
                continue
            count = program.count(f)
            e = forms[form][t]
            text, _ = judge(count, e)
            if text is None:
                continue
            fewer = len(count.fma) < min(e['fma'], e['fma_distinct'])
            in_vectors = any(PACKED_FMA.search(i) for _, i in count.fma)
            only_fma = text.startswith(f'{len(count.fma)} fused multiply-adds') and 'plain multiplications' not in text
            if fewer and in_vectors and only_fma and not count.external and not count.unknown:
                packing.append((kernel, t))
            else:
                other.append(f'{t} {kernel}: {text.splitlines()[0]}')
    kernels = sorted({k for k, _ in packing})
    head = (f'automatic vectorization on, {label(config)}: ' +
            (f'the check fails on {len(packing)} scalar functions for the packing alone, of '
             f'{", ".join(kernels)}' if packing else 'nothing packed'))
    lines = [head] + [f'    and otherwise: {x}' for x in other]
    if tools.vendor == 'clang' and tools.family == 'gnu' and tools.packed == 'avx2':
        ok = 'interval_mul_1' in kernels and not other
        if not ok:
            lines[0] += (': FAILED, expected Clang on x86-64 to pack interval_mul_1 and nothing else to fail '
                         '(if it no longer packs, the options that turn the vectorizer off may be dropped)')
        return lines, ok
    lines[0] += ' (reported, not judged: the expected packing was seen with Clang on x86-64)'
    return lines, True


def controls(tools, args, expected, limb_types, folds=None):
    configs = configurations(tools.family, args.tier)
    print(f'objcode controls: {tools.cxx_path} ({tools.name}, {args.tier} tier: {len(configs)} '
          f'configurations); disassembler {tools.disassembler} ({tools.flavor})', flush=True)
    ok = True
    contracted = 0
    with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
        jobs = [pool.submit(control_fixture, tools, c, i, args.workdir) for i, c in enumerate(configs)]
        counts = pool.submit(control_counts, tools, args.workdir, expected, limb_types, folds)
        enclosures = pool.submit(control_enclosures, tools, args.workdir, expected, limb_types)
        vectorized = pool.submit(control_vectorized, tools, args.workdir, expected, limb_types, folds)
        packing = pool.submit(control_packing, tools, args.workdir, expected, limb_types)
        print('  The textbook a * b + c and the loop (fixture.cpp), judged against their source:')
        loops = 0
        for job in jobs:
            lines, good, fused = job.result()
            contracted += bool(fused)
            loops += any(f.startswith('loop_') for f in fused)
            ok = ok and good
            for line in lines:
                print('    ' + line, flush=True)
        lines, good = counts.result()
        ok = ok and good
        for line in lines:
            print('  ' + line)
        lines, good = enclosures.result()
        ok = ok and good
        for line in lines:
            print('  ' + line)
        lines, good = vectorized.result()
        ok = ok and good
        for line in lines:
            print('  ' + line)
        lines, good = packing.result()
        ok = ok and good
        for line in lines:
            print('  ' + line)
    if loops == 0:
        ok = False
        print(f'  FAILED: no configuration fused the product of the loop, so nothing shows that the '
              f'check catches a contraction in a loop with {tools.name}')
    if contracted == 0:
        ok = False
        print(f'  FAILED: no configuration fused the textbook product, so nothing shows that the '
              f'check catches a contraction with {tools.name}')
    else:
        print(f'  {contracted} of {len(configs)} configurations fused it, and the check failed on '
              f'exactly what was fused')
    return ok


# --- The round-up interval -------------------------------------------------------------------------

# The flag matrix of the round-up interval: optimization levels and contraction, with the options of
# the CMake target kairn::upward. MSVC refuses the header without /fp:strict, which excludes
# contraction; clang-cl's settings are those of the matrix above, never run here.
UPWARD_MATRIX = {
    'gnu': {'levels': ['-O0', '-O1', '-O2', '-O3'],
            'contraction': [('-ffp-contract=off',), ('-ffp-contract=on',), ('-ffp-contract=fast',)],
            'options': ('-frounding-math',)},
    'msvc': {'levels': ['/Od', '/O2'], 'contraction': [('/fp:strict',)], 'options': ()},
    'clang-cl': {'levels': ['/Od', '/O2'], 'contraction': [('/fp:strict',), ('/clang:-ffp-contract=fast',)],
                 'options': ('/clang:-frounding-math',)},
}
UPWARD_QUICK = {
    'gnu': [('-O0', ('-ffp-contract=fast',)), ('-O2', ('-ffp-contract=off',)), ('-O2', ('-ffp-contract=on',)),
            ('-O2', ('-ffp-contract=fast',)), ('-O3', ('-ffp-contract=fast',))],
    'msvc': [('/Od', ('/fp:strict',)), ('/O2', ('/fp:strict',))],
    'clang-cl': [('/Od', ('/fp:strict',)), ('/O2', ('/clang:-ffp-contract=fast',))],
}
NUMBERS = 'KAIRN_UPWARD_FORM=KAIRN_UPWARD_FORM_NUMBERS'


def upward_configurations(family, tier):
    """[(level, contraction options)] of a tier for the round-up interval."""
    if tier == 'quick':
        return UPWARD_QUICK[family]
    m = UPWARD_MATRIX[family]
    return [(level, c) for level in m['levels'] for c in m['contraction']]


def load_upward_expected(path):
    """{kernel: {form: {limb type: counts}}} of gen/objcode.json ("upward"): for the forms of one
    function {'mul', 'max'} (max None where it is not counted), for the array forms a list of parts
    {'part', 'least', 'mul', 'max'}."""
    with open(path, encoding='utf-8') as f:
        doc = json.load(f)
    names, parts = doc.get('upward_counts', []), doc.get('upward_parts', [])
    out = {}
    for k, forms in doc.get('upward', {}).items():
        out[k] = {}
        for form, types in forms.items():
            out[k][form] = {t: ([dict(zip(parts, p)) for p in row] if row and isinstance(row[0], list)
                                else dict(zip(names, row))) for t, row in types.items()}
    return out


# A call of a kernel of the family (not of an array form, an ordinary inline function that a compiler
# that does not optimize calls), in any mangling: the kernels are forced inline everywhere but with
# MSVC at /Od. Other calls of functions of the object (the standard library's bit_cast and
# numeric_limits at -O0) are followed and counted with the function, as for every kernel.
KERNEL_CALL = re.compile(r'upward_[a-z_]+_1(?!_arrays)(?![a-z_])')


def judge_upward(count, e, calls_allowed, duplicated=False):
    """The failure text of one function of the round-up interval, or None (the rule of --upward).
    With `duplicated` (a function of the two-number form that branches), at least the
    multiplications asked for: a compiler may copy a product onto the paths of a branch (Clang 18
    at -O3 copies those of upward_mul_1 and upward_mul_num_1 after the branches of its selections, 12
    instructions for 8 products, each path computing each product once)."""
    problems = []
    if count.fma:
        problems.append(f'{len(count.fma)} fused multiply-adds, expected none')
    if count.negmul:
        problems.append(f'{len(count.negmul)} negated multiplications, expected none (rule U3)')
    m, x, f = len(count.mul), len(count.maximum), len(count.fmax)
    why = 'max_nl is FMAXNM, and FMAX only the NaN test of two operands (unord)'
    if isinstance(e, list):
        described = ', '.join(f'{p["part"]} {p["mul"]} and {p["max"]} at least {p["least"]} times' for p in e)
        least = sum(p['mul'] * p['least'] for p in e)
        if duplicated:
            if m < least:
                problems.append(f'{m} multiplications, fewer than the {least} of the parts ({described})')
        elif m not in _sums(e, 'mul', 'mul', m):
            problems.append(f'{m} multiplications, which no number of copies of the parts makes ({described})')
        counted = [p for p in e if p['max'] is not None]
        if len(counted) == len(e) and x not in _sums(e, 'max', 'max', x):
            problems.append(f'{x} maxima, which no number of copies of the parts makes ({described})')
        if f not in _sums(e, 'fmax', 'fmax', f):
            problems.append(f'{f} maxima that return a NaN (fmax), which no number of copies of the parts makes '
                            f'({", ".join(str(p["fmax"]) for p in e)}): {why}')
    else:
        if (m < e['mul']) if duplicated else (m != e['mul']):
            problems.append(f'{m} multiplications, expected {"at least " if duplicated else ""}{e["mul"]}')
        if e['max'] is not None and x != e['max']:
            problems.append(f'{x} maxima, expected {e["max"]}')
        if f != e['fmax']:
            problems.append(f'{f} maxima that return a NaN (fmax), expected {e["fmax"]}: {why}')
    for fn, sym in count.external:
        problems.append(f'calls {sym} outside the object (in {fn})')
    for fn, insn in count.unknown:
        problems.append(f'a call or jump whose target is not known (in {fn}: {insn})')
    kernels = sorted({c for c in count.calls if KERNEL_CALL.search(c)})
    if kernels and not calls_allowed:
        problems.append(f'calls {", ".join(kernels)}: a kernel is not inlined')
    if not problems:
        return None
    detail = []
    for what, items in (('fused', count.fma), ('multiplications', count.mul), ('maxima', count.maximum),
                        ('fmax', count.fmax)):
        if items:
            detail.append(f'{what}: ' + '; '.join(f'{fn}: {i}' for fn, i in items))
    return '; '.join(problems) + ''.join(f'\n        {d}' for d in detail)


# An unconditional jump: every other jump is a branch.
UNCONDITIONAL = frozenset({'jmp', 'jmpq', 'b', 'br'})


def branches(program, f):
    """Whether a function (or a part of it) has a conditional jump."""
    return any(disasm.JUMP.match(i.mnemonic) and i.mnemonic not in UNCONDITIONAL
               for part in program.parts.get(id(f), [f]) for i in part.insns)


def upward_forms(program):
    """(form of the kernels, form of the arrays) of an object of upward_unit.cpp, from its markers."""
    form = [f for f in ('sse2', 'neon', 'numbers') if program.find(f'kairn_objcode_upward_form_{f}')]
    arrays = [f for f in ('avx2', 'neon', 'loop') if program.find(f'kairn_objcode_upward_arrays_form_{f}')]
    if len(form) != 1 or len(arrays) != 1:
        raise Failure('the unit of the round-up interval has not one marker of each of its forms')
    return form[0], arrays[0]


def check_upward_program(program, expected, limb_types, calls_allowed):
    """(failures, functions checked, forms) of one object of upward_unit.cpp."""
    form, arrays = upward_forms(program)
    failures, n = [], 0
    known = set()
    for kernel, forms in expected.items():
        for t in limb_types:
            name = f'kairn_objcode_upward_kernel_{t}_{kernel}'
            known.add(name)
            f = program.find(name)
            if f is None:
                failures.append(f'{form} {t} {kernel}: no function {name} in the disassembly')
                continue
            n += 1
            text = judge_upward(program.count(f), forms[form][t], calls_allowed,
                                form == 'numbers' and branches(program, f))
            if text:
                failures.append(f'{form} {t} {kernel}: {text}')
            if 'avx2' not in forms:
                continue
            name = f'kairn_objcode_upward_arrays_{t}_{kernel}'
            known.add(name)
            f = program.find(name)
            if f is None:
                failures.append(f'arrays {arrays} {t} {kernel}: no function {name} in the disassembly')
                continue
            n += 1
            if arrays == 'loop':
                c = forms[form][t]
                e = [{'part': 'tail', 'least': 1, 'mul': c['mul'], 'max': c['max'], 'fmax': c['fmax']}]
            else:
                e = forms['avx2' if arrays == 'avx2' else 'neon_arrays'][t]
            text = judge_upward(program.count(f), e, calls_allowed, form == 'numbers' and branches(program, f))
            if text:
                failures.append(f'arrays {arrays} {t} {kernel}: {text}')
    for fn in program.functions:
        for name in fn.names:
            plain = name[1:] if name.startswith('_kairn_objcode_') else name
            if re.match(r'^kairn_objcode_upward_(kernel|arrays)_(double|float)_', plain) and plain not in known:
                failures.append(f'{plain}: a function of the unit with no counts in gen/objcode.json')
    return failures, n, (form, arrays)


def check_upward_configuration(tools, config, index, workdir, expected, limb_types):
    """[(text, ok)] of one configuration: the target's form with the packed options, the two-number
    form, and on x86-64 the one-register form without them (its arrays the loop)."""
    level, contraction = config
    options = (level,) + contraction + UPWARD_MATRIX[tools.family]['options']
    calls_allowed = tools.family == 'msvc' and level == '/Od'
    variants = [('', [], tools.packed != 'none'), ('numbers', [NUMBERS], False)]
    if tools.packed == 'avx2':
        variants.append(('without the packed options', [], False))
    out = []
    for j, (what, defines, packed) in enumerate(variants):
        obj = os.path.join(workdir, f'upward-{index}-{j}.{"obj" if tools.msvc_style else "o"}')
        t0 = time.time()
        try:
            cmd_defines = list(defines) + (['NDEBUG'] if not tools.msvc_style else [])
            tools.compile(UPWARD_UNIT, obj, options, cmd_defines, packed, workdir)
            program = disasm.Program(tools.disassemble(obj, workdir))
            failures, n, (form, arrays) = check_upward_program(program, expected, limb_types, calls_allowed)
        except (Failure, ValueError) as e:
            out.append((f'{" ".join(options)} {what}: FAILED: {e}', False))
            continue
        took = f'{time.time() - t0:.1f} s'
        head = f'{" ".join(options)}, form {form}, arrays {arrays}'
        if failures:
            out.append((f'{head}: FAILED, {len(failures)} of {n} functions ({took}):', False))
            out += [(f'    {text}', False) for text in failures]
        else:
            out.append((f'{head}: {n} functions: ok ({took})', True))
    return out


def check_upward(tools, args, expected, limb_types):
    configs = upward_configurations(tools.family, args.tier)
    print(f'objcode --upward: {tools.cxx_path} ({tools.name}, {tools.family} matrix, {args.tier} tier: '
          f'{len(configs)} configurations, options {" ".join(UPWARD_MATRIX[tools.family]["options"]) or "none"}); '
          f'disassembler {tools.disassembler} ({tools.flavor}); packed: {tools.packed}', flush=True)
    if not expected:
        print('objcode --upward: gen/objcode.json has no section "upward"')
        return False
    ok = True
    with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
        jobs = [pool.submit(check_upward_configuration, tools, c, i, args.workdir, expected, limb_types)
                for i, c in enumerate(configs)]
        for job in jobs:
            for text, good in job.result():
                print('  ' + text, flush=True)
                ok = ok and good
    return ok


# --- The round-up interval of two limbs ---------------------------------------------------------------

UPWARD2_EXPECTED = os.path.join(ROOT, 'gen', 'objcode_upward2.json')
UPWARD2_LEVELS = {'quick': ['-O2', '-O3'], 'full': ['-O0', '-O1', '-O2', '-O3']}
UPWARD2_CONTRACTION = ('off', 'on', 'fast')
# A call of a kernel of two limbs that is not inlined: every kernel is forced inline, but for the
# cold function of a fix-up's slow path (K_cold), which is a call by design.
KERNEL2_CALL = re.compile(r'upward_[a-z0-9_]+_2(?!_arrays|_cold)(?![a-z0-9_])')


def load_upward2_expected(path):
    """(the kernels' counts {kernel: {form: {fused, mul}} or None}, the kernels of an array form)."""
    with open(path, encoding='utf-8') as f:
        doc = json.load(f)
    return doc['kernels'], doc['arrays']


def load_limb_types(path):
    """The limb types of the unit of gen/objcode_upward2.json (or _upward4.json), "types": double,
    then float; the counts of every kernel are those of each (the generator checks they are)."""
    with open(path, encoding='utf-8') as f:
        return json.load(f).get('types', ['double'])


def type_prefix(fam, limb_type):
    """The prefix of the unit's functions of a limb type: kairn_objcode_upward2_ for double (the
    names from before float), kairn_objcode_upward2_float_ for float."""
    return f'kairn_objcode_{fam.tag}_' + ('' if limb_type == 'double' else f'{limb_type}_')


def type_label(label, limb_type):
    """The label of a function of the limb type: that of double, with (float) after it for float."""
    return label if limb_type == 'double' else f'{label} ({limb_type})'


def label_kernel(label):
    """The kernel of a label of a kernel's function, of either type."""
    return label.removesuffix(' (float)')


UPWARD2_COMPOSITIONS = os.path.join(ROOT, 'gen', 'tests', 'upward2_compositions.inc')


class Limbs:
    """What the checks of two limbs (--upward2) and four limbs (--upward4) differ by: the unit, its
    expectations, its compositions, the prefix of its functions, the calls that are kernels."""

    def __init__(self, tag, what, unit, expected, compositions, kernel_call):
        self.tag, self.what, self.unit, self.expected = tag, what, unit, expected
        self.compositions, self.kernel_call = compositions, kernel_call
        self.composition = re.compile(rf'^KAIRN_{tag.upper()}_COMPOSITION\((\w+),\s*"\w+",\s*"\w+",\s*\'\w\','
                                      r'\s*"([\w ]+)",\s*(\d+),\s*(\d+),', re.M)


UPWARD2 = Limbs('upward2', 'two limbs', UPWARD2_UNIT, UPWARD2_EXPECTED, UPWARD2_COMPOSITIONS, KERNEL2_CALL)
# Four limbs: a kernel of four limbs, or of two (a composition calls upward_to_interval_2), not
# inlined; the guard's fallback (upward_fallback_4_cold) and the cold functions of the fix-ups are
# calls by design.
UPWARD4 = Limbs('upward4', 'four limbs', UPWARD4_UNIT, os.path.join(ROOT, 'gen', 'objcode_upward4.json'),
                os.path.join(ROOT, 'gen', 'tests', 'upward4_compositions.inc'),
                re.compile(r'upward_[a-z0-9_]+_[24](?!_arrays|_cold)(?![a-z0-9_])'))
COMPOSITION2 = UPWARD2.composition


def upward2_forms(program, fam=UPWARD2):
    """(form of the kernels, form of the arrays) of an object of upward2_unit.cpp (upward4_unit.cpp),
    from its markers."""
    form = [f for f in ('sse2', 'neon', 'numbers') if program.find(f'kairn_objcode_{fam.tag}_form_{f}')]
    arrays = [f for f in ('avx2', 'neon', 'loop') if program.find(f'kairn_objcode_{fam.tag}_arrays_form_{f}')]
    if len(form) != 1 or len(arrays) != 1:
        raise Failure(f'the unit of {fam.what} has not one marker of each of its forms')
    return form[0], arrays[0]


def load_upward2_compositions(path=UPWARD2_COMPOSITIONS, fam=UPWARD2):
    """{composition: (the kernels it calls, in order; the products the program computes itself; how
    many of them it negates)} of gen/tests/upward2_compositions.inc (or upward4_compositions.inc)."""
    with open(path, encoding='utf-8') as f:
        text = f.read()
    return {m[0]: (m[1].split(), int(m[2]), int(m[3])) for m in fam.composition.findall(text)}


def load_upward4_expected(path=UPWARD4.expected):
    """(the kernels' counts, the kernels of an array form, the fallbacks, the kernels that call one)
    of gen/objcode_upward4.json."""
    with open(path, encoding='utf-8') as f:
        doc = json.load(f)
    return doc['kernels'], doc['arrays'], doc['fallbacks'], doc['guarded']


def compositions_expected(kernels, called, products, form):
    """The counts of the listings of a composition ({fused, mul}): its kernels' (the counts of
    gen/objcode_upward2.json in the form), and the program's own products; None when one of its
    kernels is printed with branches (no count of its own)."""
    if any(kernels[k] is None for k in called):
        return None
    return {'fused': sum(kernels[k][form]['fused'] for k in called),
            'mul': sum(kernels[k][form]['mul'] for k in called) + products}


def upward2_functions(program, kernels, arrays, compositions=None, fam=UPWARD2, others=None,
                      limb_types=('double',)):
    """{label: (name, expected or None)} of the functions of upward2_unit.cpp (upward4_unit.cpp), and
    the failures of a missing or unknown function. `others`: the counts of kernels of another unit that
    a composition calls (four limbs: those of two limbs). The functions of each of `limb_types`, the
    same counts for each (type_prefix, type_label)."""
    form, _ = upward2_forms(program, fam)
    out, failures = {}, []
    t = fam.tag
    callees = {**(others or {}), **kernels}
    for lt in limb_types:
        pre = type_prefix(fam, lt)
        for kernel, forms in kernels.items():
            out[type_label(kernel, lt)] = (f'{pre}kernel_{kernel}', forms[form] if forms else None)
        for kernel in arrays:
            out[type_label(f'{kernel} (arrays)', lt)] = (f'{pre}arrays_{kernel}', None)
        for name, (called, products, negated) in (compositions or {}).items():
            # the counts of its listings, or none when one of its kernels branches; and the program's
            # negated products, which may be negated multiplications
            e = compositions_expected(callees, called, products, form) or {}
            e['negated'] = negated
            out[type_label(f'{name} ({" ".join(called)})', lt)] = (f'{pre}{name}', e)
    known = {name for name, _ in out.values()}
    for fn in program.functions:
        if program.owner(fn) is not fn:
            continue                        # a part of a function (GCC's F.cold), counted with it
        for name in fn.names:
            plain = name[1:] if name.startswith('_kairn_objcode_') else name
            if (re.match(rf'^kairn_objcode_{t}_(float_)?(kernel_upward_|arrays_upward_|compose_)', plain)
                    and plain not in known):
                failures.append(f'{plain}: a function of the unit with no counts in gen/objcode_{t}.json '
                                f'or gen/tests/{t}_compositions.inc')
    return out, failures


def upward2_counts(count):
    """(fused multiply-adds, multiplications, additions and subtractions, negated multiplications)
    of a function: those of off that on and fast must keep."""
    return len(count.fma), len(count.mul), len(count.addsub), len(count.negmul)


def judge_upward2(count, e, reference, duplicated=False, kernel_call=KERNEL2_CALL):
    """The failure text of one function of the two-limb unit, or None (the rule of --upward2):
    `reference` the counts (upward2_counts) of the same function under -ffp-contract=off, None for
    off itself; `e` the counts of the listing ({fused, mul}) or None, and for a composition the
    products its program negates ({negated}, with or without the listing's counts): a compiler may
    make each such -(a * b) a negated multiplication, FNMUL, which negates the rounded product, the
    program's own expression; rule U3 excludes a negation folded into a kernel's product. With
    `duplicated` (a function of the two-number form that branches), at least the listing's counts,
    as for one limb (judge_upward): GCC 16 at -O2 copies the product of upward_radius_2 onto the two
    paths of a branch of its sum. `kernel_call` matches the name of a call that is a kernel not
    inlined (UPWARD4.kernel_call for four limbs)."""
    problems = []
    fused, mul, addsub, negmul = got = upward2_counts(count)
    e = e or {}
    if reference is not None and got != reference:
        problems.append(f'{fused} fused multiply-adds, {mul} multiplications, {addsub} additions and '
                        f'subtractions and {negmul} negated multiplications, {", ".join(map(str, reference[:3]))} '
                        f'and {reference[3]} under -ffp-contract=off: contracted (rule U8)')
    if reference is None and 'mul' in e:
        short = fused < e['fused'] or mul < e['mul']
        if short if duplicated else (fused, mul) != (e['fused'], e['mul']):
            problems.append(f'{fused} fused multiply-adds and {mul} multiplications, the listing '
                            f'{"at least " if duplicated else ""}{e["fused"]} and {e["mul"]}')
    negated = e.get('negated', 0)
    if negmul > negated:
        problems.append(f'{negmul} negated multiplications, expected '
                        f'{f"at most {negated}, the products the program negates" if negated else "none"} (rule U3)')
    for fn, sym in count.external:
        problems.append(f'calls {sym} outside the object (in {fn})')
    for fn, insn in count.unknown:
        problems.append(f'a call or jump whose target is not known (in {fn}: {insn})')
    kernels = sorted({c for c in count.calls if kernel_call.search(c)})
    if kernels:
        problems.append(f'calls {", ".join(kernels)}: a kernel is not inlined')
    if not problems:
        return None
    detail = []
    for what, items in (('fused', count.fma), ('multiplications', count.mul), ('fnmul', count.negmul),
                        ('additions and subtractions', count.addsub)):
        if items:
            detail.append(f'{what}: ' + '; '.join(f'{fn}: {i}' for fn, i in items))
    return '; '.join(problems) + ''.join(f'\n        {d}' for d in detail)


def fallback_calls(count, fallbacks):
    """The calls of a function (its callees' included) that are a guard's fallback (four limbs)."""
    return [c for c in count.calls if any(f in c for f in fallbacks)]


def judge_fallbacks(count, guarded, fallbacks):
    """The failure text of the calls of a guard's fallback in a kernel's function of four limbs, or None:
    a guarded kernel calls one (the fallback is never inlined), another kernel none."""
    calls = fallback_calls(count, fallbacks)
    if guarded and not calls:
        return 'calls no fallback of a guard (upward_fallback_4_cold): inlined, or the guard left out'
    if not guarded and calls:
        return f'calls {", ".join(sorted(set(calls)))}: a fallback where the listing has no guard'
    return None


def check_upward2_level(tools, level, index, workdir, kernels, arrays, compositions, fam=UPWARD2, guards=None,
                        limb_types=('double',)):
    """[(text, ok)] of one level: each variant (the target's form with the packed options, the
    two-number form, on x86-64 the one-register form without them) under the three contractions.
    `guards`, for four limbs: (the fallbacks, the kernels that call one, the counts of the kernels of
    two limbs that a composition calls). The functions of each of `limb_types`."""
    variants = [('', [], tools.packed != 'none'), ('numbers', [NUMBERS], False)]
    if tools.packed == 'avx2':
        variants.append(('without the packed options', [], False))
    out = []
    for j, (what, defines, packed) in enumerate(variants):
        t0 = time.time()
        failures, n, reference, head = [], 0, {}, None
        for c in UPWARD2_CONTRACTION:
            options = (level, f'-ffp-contract={c}', '-frounding-math')
            obj = os.path.join(workdir, f'{fam.tag}-{index}-{j}-{c}.o')
            try:
                tools.compile(fam.unit, obj, options, list(defines) + ['NDEBUG'], packed, workdir)
                program = disasm.Program(tools.disassemble(obj, workdir))
                form, arr = upward2_forms(program, fam)
                functions, missing = upward2_functions(program, kernels, arrays, compositions, fam,
                                                       guards[2] if guards else None, limb_types)
            except (Failure, ValueError) as e:
                failures.append(f'-ffp-contract={c}: FAILED: {e}')
                continue
            head = f'{level} {what or "the target\'s form"}, form {form}, arrays {arr}'
            failures += [f'-ffp-contract={c}: {text}' for text in missing]
            for label, (name, e) in functions.items():
                f = program.find(name)
                if f is None:
                    failures.append(f'-ffp-contract={c} {label}: no function {name} in the disassembly')
                    continue
                count = program.count(f)
                n += 1
                text = judge_upward2(count, e, reference.get(label) if c != 'off' else None,
                                     form == 'numbers' and branches(program, f), fam.kernel_call)
                if guards and label_kernel(label) in kernels:
                    more = judge_fallbacks(count, label_kernel(label) in guards[1], guards[0])
                    text = '; '.join(t for t in (text, more) if t) or None
                if c == 'off':
                    reference[label] = upward2_counts(count)
                if text:
                    failures.append(f'-ffp-contract={c} {label}: {text}')
        took = f'{time.time() - t0:.1f} s'
        head = head or f'{level} {what}'
        if failures:
            out.append((f'{head}: FAILED, {len(failures)} problems in {n} functions ({took}):', False))
            out += [(f'    {text}', False) for text in failures]
        else:
            out.append((f'{head}: {n} functions under off, on and fast: ok ({took})', True))
    return out


def check_upward2(tools, args, fam=UPWARD2):
    if tools.msvc_style:
        print(f'objcode --{fam.tag}: the header of {fam.what} refuses MSVC')
        return False
    guards = None
    if fam is UPWARD2:
        kernels, arrays = load_upward2_expected(UPWARD2_EXPECTED)
    else:
        kernels, arrays, fallbacks, guarded = load_upward4_expected(fam.expected)
        guards = (fallbacks, set(guarded), load_upward2_expected(UPWARD2_EXPECTED)[0])
    compositions = load_upward2_compositions(fam.compositions, fam)
    limb_types = load_limb_types(fam.expected)
    levels = UPWARD2_LEVELS[args.tier]
    print(f'objcode --{fam.tag}: {tools.cxx_path} ({tools.name}, {args.tier} tier: levels {" ".join(levels)}, '
          f'each with -ffp-contract=off, on and fast; limb types {" ".join(limb_types)}); disassembler '
          f'{tools.disassembler} ({tools.flavor}); packed: {tools.packed}', flush=True)
    ok = True
    with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
        jobs = [pool.submit(check_upward2_level, tools, level, i, args.workdir, kernels, arrays, compositions,
                            fam, guards, limb_types)
                for i, level in enumerate(levels)]
        for job in jobs:
            for text, good in job.result():
                print('  ' + text, flush=True)
                ok = ok and good
    return ok


def main():
    p = argparse.ArgumentParser(description=__doc__.split('\n\n')[0],
                                formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument('--cxx', required=True)
    p.add_argument('--style', choices=('gnu', 'msvc'), help='option style (default: from the name)')
    p.add_argument('--compiler-id', help="CMake's CMAKE_CXX_COMPILER_ID (tells clang-cl from cl)")
    p.add_argument('--flags', default='', help='options for every compilation (the FMA option, ...)')
    p.add_argument('--packed', choices=('neon', 'avx2', 'none'), help='the packed backend '
                   '(default: from the machine)')
    p.add_argument('--packed-flags', default='', help='the options the packed backend needs')
    p.add_argument('--disassembler', help='objdump, llvm-objdump or dumpbin (default: found)')
    p.add_argument('--workdir', required=True)
    p.add_argument('--tier', choices=('quick', 'full'), default='quick')
    p.add_argument('--jobs', type=int, default=2)
    p.add_argument('--expected', default=os.path.join(ROOT, 'gen', 'objcode.json'))
    p.add_argument('--controls', action='store_true', help='run the negative controls instead')
    p.add_argument('--upward', action='store_true', help='check the kernels of the round-up interval instead')
    p.add_argument('--upward2', action='store_true', help='check the kernels of the round-up interval of two limbs '
                   'instead (gen/objcode_upward2.json)')
    p.add_argument('--upward4', action='store_true', help='check the kernels of the round-up interval of four '
                   'limbs instead (gen/objcode_upward4.json)')
    p.add_argument('--emulator', default='', help='a command that runs the controls\' program, for a '
                   'compiler whose programs this machine cannot run (qemu-aarch64 -L SYSROOT)')
    args = p.parse_args()
    args.workdir = os.path.normpath(os.path.abspath(args.workdir))
    os.makedirs(args.workdir, exist_ok=True)
    t0 = time.time()
    try:
        tools = Tools(args)
        expected, limb_types = load_expected(args.expected)
        if args.upward4:
            ok = check_upward2(tools, args, UPWARD4)
        elif args.upward2:
            ok = check_upward2(tools, args)
        elif args.upward:
            ok = check_upward(tools, args, load_upward_expected(args.expected), limb_types)
        else:
            folds = load_fold_expected(args.expected)
            ok = (controls if args.controls else check)(tools, args, expected, limb_types, folds)
    except Failure as e:
        print(f'objcode: FAILED: {e}')
        return 1
    print(f'objcode: {"ok" if ok else "FAILED"} ({time.time() - t0:.0f} s)')
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
