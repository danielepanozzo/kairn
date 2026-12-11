#!/usr/bin/env python3
"""upward_k.py: the object-code rule of the round-up interval (rule U8: no contraction) on the
kernels of K limbs of include/kairn/gen/upward_generic.hpp (kairn/upward_k.hpp), as objcode.py
--upward2 and --upward4 check the kernels of two and four limbs.

    python3 tests/objcode/upward_k.py --cxx CXX --workdir DIR [--flags "..."] [--ks 3,5,6,8]
        [--levels -O2,-O3] [--variant every|none|volatile] [--jobs N]

For each K and optimization level, compiles upward_k_unit.cpp (the seven kernels add, sub, neg,
add_num, mul, mul_num, sqr, each in a function of its own, in the policies of the build's form: the
register form of double and of float, and the two-number form of double and of float) with
-frounding-math under -ffp-contract=off, on and fast, the compiler's own vectorization off as in
objcode.py (an instruction count cannot see through it), disassembles each object (objdump -dr) and
counts, per function with the functions it calls (disasm.py: the kernels' entry points and cold
functions are followed, once per call site), the fused multiply-adds, the multiplications, the
additions and subtractions and the negated multiplications. The rule: under on and under fast,
every function has exactly the counts it has under off at the same level (a contraction shows as a
fused instruction more, a multiplication and an addition fewer). The generic kernels have no
expected counts of their own (no listing per K is written to gen/): the comparison with off is the
check, as in docs/developer/design/upward-k.md, "Any number of limbs". Prints the counts under off of
each kernel at the first level, every function whose counts differ, and a last line "upward_k done".

--variant: the header as it is (every: the opaque barrier on every product, the printer's rule), or
a copy written to DIR with the product barrier removed (none: a control, what the compiler does
without it; GCC contracts the square of the two-number form under fast) or made volatile (volatile).
Exits 1 when a function differs (with --variant every), a compilation fails, or a function cannot be
counted.
"""
import argparse
import concurrent.futures
import os
import platform
import re
import shlex
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, '..', '..'))
sys.path.insert(0, HERE)
import disasm  # noqa: E402

INCLUDE = os.path.join(ROOT, 'include')
HEADER = os.path.join(INCLUDE, 'kairn', 'gen', 'upward_generic.hpp')
UNIT = os.path.join(HERE, 'upward_k_unit.cpp')
KERNELS = ('add', 'sub', 'neg', 'add_num', 'mul', 'mul_num', 'sqr')
POLICIES = ('reg_d', 'reg_f', 'num_d', 'num_f')
CONTRACTION = ('off', 'on', 'fast')
OPAQUE = re.compile(r'^#define KAIRN_DETAIL_UG_OPAQUE\(v\) __asm__\(.*\)$', re.M)
VARIANTS = {'none': '#define KAIRN_DETAIL_UG_OPAQUE(v) ((void)0)',
            'volatile': '#define KAIRN_DETAIL_UG_OPAQUE(v) KAIRN_DETAIL_UPWARD_BARRIER(v)'}
# Without optimization GCC calls the lambdas of seq (integer index sequences, no floating point)
# through symbols that the disassembly does not define: reported, not counted.
SEQ = 'upward_generic12_GLOBAL__N_13seq'


def header_dirs(workdir, variant):
    """The include directories: the repository's, after a copy of the generic header written to
    workdir for a variant."""
    if variant == 'every':
        return [INCLUDE]
    with open(HEADER, encoding='utf-8') as f:
        text = f.read()
    text, n = OPAQUE.subn(VARIANTS[variant], text)
    if n != 3:
        raise SystemExit(f'upward_k.py: {n} definitions of KAIRN_DETAIL_UG_OPAQUE found, expected 3')
    d = os.path.join(workdir, f'variant-{variant}')
    os.makedirs(os.path.join(d, 'kairn', 'gen'), exist_ok=True)
    with open(os.path.join(d, 'kairn', 'gen', 'upward_generic.hpp'), 'w', encoding='utf-8') as f:
        f.write(text)
    return [d, INCLUDE]


def options(cxx, flags):
    """The compiler's options beyond the level and the contraction: the given ones (the FMA option
    of kairn::fma; on x86-64 -mavx2 -mfma when none is given) and the vectorization off."""
    v = subprocess.run([cxx, '--version'], capture_output=True, text=True).stdout
    clang = 'clang' in v.lower()
    given = shlex.split(flags)
    if not given and platform.machine().lower() in ('x86_64', 'amd64'):
        given = ['-mavx2', '-mfma']
    return given + (['-fno-vectorize', '-fno-slp-vectorize'] if clang else ['-fno-tree-vectorize']), v.splitlines()[0]


def objdump():
    """The disassembler's command: objdump -dr, and --show-all-symbols for LLVM's (which otherwise
    names the first function of a Mach-O section by a local label only)."""
    v = subprocess.run(['objdump', '--version'], capture_output=True, text=True).stdout
    return ['objdump', '-d', '-r', '--no-show-raw-insn'] + (['--show-all-symbols'] if 'LLVM' in v else [])


def counts(job):
    """{function: (fused, mul, addsub, negmul, external calls)} of one compilation, or an error."""
    cxx, flags, incs, k, level, c, obj, dis = job
    cmd = ([cxx, '-std=c++20', level, f'-ffp-contract={c}', '-frounding-math'] + flags +
           [f'-I{d}' for d in incs] + [f'-DUG_K={k}', '-c', UNIT, '-o', obj])
    r = subprocess.run(cmd, capture_output=True, text=True)
    if r.returncode:
        return job, None, f'{" ".join(cmd)}\n{r.stderr[-3000:]}'
    d = subprocess.run(dis + [obj], capture_output=True, text=True)
    os.remove(obj)
    if d.returncode:
        return job, None, d.stderr[-3000:]
    prog = disasm.Program(d.stdout)
    out = {}
    for p in POLICIES:
        if prog.find(f'{p}_add') is None and prog.find(f'{p}_neg') is None:
            continue                      # a policy the build's form does not have
        for kern in KERNELS:
            name = f'{p}_{kern}'
            f = prog.find(name)
            if f is None:
                out[name] = None
                continue
            n = prog.count(f)
            ext = sorted({s for _, s in n.external} | {t for _, t in n.unknown})
            out[name] = (len(n.fma), len(n.mul), len(n.addsub), len(n.negmul), tuple(ext))
    return job, out, None


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--cxx', required=True)
    ap.add_argument('--workdir', required=True)
    ap.add_argument('--flags', default='', help='options for every compilation (the FMA option, ...)')
    ap.add_argument('--ks', default='3,5,6,8')
    ap.add_argument('--levels', default='-O2,-O3')
    ap.add_argument('--variant', choices=('every', 'none', 'volatile'), default='every')
    ap.add_argument('--jobs', type=int, default=2)
    a = ap.parse_args()
    os.makedirs(a.workdir, exist_ok=True)
    incs = header_dirs(a.workdir, a.variant)
    flags, version = options(a.cxx, a.flags)
    ks = [int(k) for k in a.ks.split(',')]
    levels = a.levels.split(',')
    print(f'{version}; variant {a.variant}; options {" ".join(flags)} -frounding-math')
    dis = objdump()
    jobs = [(a.cxx, flags, incs, k, lv, c, os.path.join(a.workdir, f'k{k}{lv}{c}.o'), dis)
            for k in ks for lv in levels for c in CONTRACTION]
    got, failed = {}, 0
    with concurrent.futures.ThreadPoolExecutor(max(1, a.jobs)) as ex:
        for job, out, err in ex.map(counts, jobs):
            if err:
                print(f'FAILED K={job[3]} {job[4]} {job[5]}: {err}')
                failed += 1
            got[job[3:6]] = out
    differ = missing = 0
    for k in ks:
        for i, lv in enumerate(levels):
            off = got.get((k, lv, 'off'))
            if off is None:
                continue
            policies = [p for p in POLICIES if any(name.startswith(p + '_') for name in off)]
            if not off:
                print(f'K={k} {lv}: no kernel found in the object')
                missing += 1
                continue
            if i == 0:
                print(f'K={k} {lv} off: fused, mul, add/sub, fnmul per function (with its callees)')
                for p in policies:
                    print(f'  {p}: ' + '; '.join(f'{kern} {",".join(map(str, off[f"{p}_{kern}"][:4]))}'
                                               if off.get(f'{p}_{kern}') else f'{kern} missing' for kern in KERNELS))
            bad = [f'{name}: not found' for name, v in off.items() if v is None]
            missing += len(bad)
            for c in CONTRACTION[1:]:
                other = got.get((k, lv, c))
                if other is None:
                    continue
                for name, want in off.items():
                    have = other.get(name)
                    if want is None:
                        continue
                    if have is None:
                        bad.append(f'{name} under {c}: not found')
                        missing += 1
                    elif have[:4] != want[:4]:
                        bad.append(f'{name} under {c}: {",".join(map(str, have[:4]))}, off {",".join(map(str, want[:4]))}')
                        differ += 1
            ext = sorted({'the index lambdas of seq' if SEQ in e else e
                          for name, v in off.items() if v for e in v[4]})
            print(f'K={k} {lv}: {len(off)} functions ({", ".join(policies)}), ' +
                  ('on and fast as off' if not bad else f'{len(bad)} differ') +
                  (f'; calls outside the object: {", ".join(ext)}' if ext else ''))
            for b in bad:
                print(f'    {b}')
    print(f'upward_k done: {len(jobs)} compilations, {failed} failed, {missing} functions not found, '
          f'{differ} functions differ from off')
    if a.variant != 'every':
        return 1 if failed or missing else 0
    return 1 if failed or differ or missing else 0


if __name__ == '__main__':
    sys.exit(main())
