#!/usr/bin/env python3
"""contraction.py: the object-code rule of the shipped kernels of two and four limbs (rule U8;
tests/objcode/objcode.py, --upward2 and --upward4) on the printed template (step G4b, GENERATOR.md).

    python3 experiments/upward-generic/cpp/contraction.py --cxx CXX --workdir DIR [--ks 3,4,5,6,7,8]
        [--levels -O0,-O1,-O2,-O3] [--variant every|none|volatile | --prototype] [--jobs N]

For each K and optimization level, compiles contraction.cpp (the seven kernels in four policies: the
register form and the two-number form, double and float) with -frounding-math under
-ffp-contract=off, on and fast, the compiler's own vectorization off as in objcode.py (an instruction
count cannot see through it), disassembles each object (objdump -dr) and counts, per function with
the functions it calls (tests/objcode/disasm.py: the template's entry points and cold functions are
followed, once per call site), the fused multiply-adds, the multiplications, the additions and
subtractions and the negated multiplications. The rule: under on and under fast, every function has
exactly the counts it has under off at the same level (a contraction shows as a fused instruction
more, a multiplication and an addition fewer). Prints the counts under off of each kernel at the
first level, every function whose counts differ, and a last line "contraction done".

--variant: the printed header as it is (every: the opaque barrier on every product, the template's
rule), or a copy written to DIR with the product barrier removed (none: a control, what the
compiler does without it) or made volatile (volatile). --prototype: the prototype's kernels instead
(cpp/upward_generic.hpp, the barriers on the products of rule U8's set only; no register form of
float). Exits 1 when a function differs, a compilation fails, or a function cannot be counted.
"""
import argparse
import concurrent.futures
import os
import platform
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, '..', '..', '..'))
sys.path.insert(0, os.path.join(ROOT, 'tests', 'objcode'))
import disasm  # noqa: E402

PRINTED = os.path.normpath(os.path.join(HERE, '..', 'printed', 'upward_generic_printed.hpp'))
UNIT = os.path.join(HERE, 'contraction.cpp')
KERNELS = ('add', 'sub', 'neg', 'add_num', 'mul', 'mul_num', 'sqr')
POLICIES = ('reg_d', 'reg_f', 'num_d', 'num_f')
CONTRACTION = ('off', 'on', 'fast')
OPAQUE = re.compile(r'^#define UGP_OPAQUE\(v\) __asm__\(.*\)$', re.M)
VARIANTS = {'none': '#define UGP_OPAQUE(v) ((void)0)', 'volatile': '#define UGP_OPAQUE(v) UGP_BARRIER(v)'}
# Without optimization GCC calls the lambdas of ugp::seq (integer index sequences, no floating point)
# through symbols that the disassembly does not define: reported, not counted.
SEQ = 'ZZN3ugp3seq'   # after the leading underscores (one more on Mach-O)


def header_dir(workdir, variant):
    """The directory of the header to compile: the printed one, or a variant written to workdir."""
    if variant == 'every':
        return os.path.dirname(PRINTED)
    with open(PRINTED, encoding='utf-8') as f:
        text = f.read()
    text, n = OPAQUE.subn(VARIANTS[variant], text)
    if n != 3:
        raise SystemExit(f'contraction.py: {n} definitions of UGP_OPAQUE found, expected 3')
    d = os.path.join(workdir, f'variant-{variant}')
    os.makedirs(d, exist_ok=True)
    with open(os.path.join(d, 'upward_generic_printed.hpp'), 'w', encoding='utf-8') as f:
        f.write(text)
    return d


def options(cxx):
    """The compiler's options beyond the level and the contraction: the target's (FMA on x86-64)
    and the vectorization off."""
    v = subprocess.run([cxx, '--version'], capture_output=True, text=True).stdout
    clang = 'clang' in v.lower()
    arch = ['-mavx2', '-mfma'] if platform.machine().lower() in ('x86_64', 'amd64') else []
    return arch + (['-fno-vectorize', '-fno-slp-vectorize'] if clang else ['-fno-tree-vectorize']), v.splitlines()[0]


def objdump():
    """The disassembler's command: objdump -dr, and --show-all-symbols for LLVM's (which otherwise
    names the first function of a Mach-O section by a local label only)."""
    v = subprocess.run(['objdump', '--version'], capture_output=True, text=True).stdout
    return ['objdump', '-d', '-r', '--no-show-raw-insn'] + (['--show-all-symbols'] if 'LLVM' in v else [])


def counts(job):
    """{function: (fused, mul, addsub, negmul, external calls)} of one compilation, or an error."""
    cxx, flags, inc, k, level, c, obj, dis, policies = job
    cmd = ([cxx, '-std=c++20', level, f'-ffp-contract={c}', '-frounding-math'] + flags +
           [f'-I{inc}', f'-DUG_K={k}', '-c', UNIT, '-o', obj])
    r = subprocess.run(cmd, capture_output=True, text=True)
    if r.returncode:
        return job, None, f'{" ".join(cmd)}\n{r.stderr[-3000:]}'
    d = subprocess.run(dis + [obj], capture_output=True, text=True)
    os.remove(obj)
    if d.returncode:
        return job, None, d.stderr[-3000:]
    prog = disasm.Program(d.stdout)
    out = {}
    for p in policies:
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
    ap.add_argument('--ks', default='3,4,5,6,7,8')
    ap.add_argument('--levels', default='-O2,-O0,-O1,-O3')
    ap.add_argument('--variant', choices=('every', 'none', 'volatile'), default='every')
    ap.add_argument('--prototype', action='store_true')
    ap.add_argument('--jobs', type=int, default=4)
    a = ap.parse_args()
    os.makedirs(a.workdir, exist_ok=True)
    inc = header_dir(a.workdir, a.variant)
    flags, version = options(a.cxx)
    policies = POLICIES
    if a.prototype:
        inc, flags, policies = HERE, flags + ['-DUG_PROTOTYPE'], tuple(p for p in POLICIES if p != 'reg_f')
    ks = [int(k) for k in a.ks.split(',')]
    levels = a.levels.split(',')
    what = 'the prototype' if a.prototype else f'variant {a.variant}'
    print(f'{version}; {what}; options {" ".join(flags)} -frounding-math')
    dis = objdump()
    jobs = [(a.cxx, flags, inc, k, lv, c, os.path.join(a.workdir, f'c{k}{lv}{c}.o'), dis, policies)
            for k in ks for lv in levels for c in CONTRACTION]
    got, failed = {}, 0
    with concurrent.futures.ThreadPoolExecutor(max(1, a.jobs)) as ex:
        for job, out, err in ex.map(counts, jobs):
            if err:
                print(f'FAILED K={job[3]} {job[4]} {job[5]}: {err}')
                failed += 1
            got[job[3:6]] = out
    differ = 0
    for k in ks:
        for i, lv in enumerate(levels):
            off = got.get((k, lv, 'off'))
            if off is None:
                continue
            if i == 0:
                print(f'K={k} {lv} off: fused, mul, add/sub, fnmul per function (with its callees)')
                for p in policies:
                    print(f'  {p}: ' + '; '.join(f'{kern} {",".join(map(str, off[f"{p}_{kern}"][:4]))}'
                                               if off[f'{p}_{kern}'] else f'{kern} missing' for kern in KERNELS))
            bad = []
            for c in CONTRACTION[1:]:
                other = got.get((k, lv, c))
                if other is None:
                    continue
                for name, want in off.items():
                    have = other.get(name)
                    if want is None or have is None:
                        bad.append(f'{name} under {c}: not found')
                    elif have[:4] != want[:4]:
                        bad.append(f'{name} under {c}: {",".join(map(str, have[:4]))}, off {",".join(map(str, want[:4]))}')
            ext = sorted({'the index lambdas of ugp::seq' if e.lstrip('_').startswith(SEQ) else e
                          for name, v in off.items() if v for e in v[4]})
            differ += len(bad)
            print(f'K={k} {lv}: {len(off)} functions, ' +
                  ('on and fast as off' if not bad else f'{len(bad)} differ') +
                  (f'; calls outside the object: {", ".join(ext)}' if ext else ''))
            for b in bad:
                print(f'    {b}')
    print(f'contraction done: {len(jobs)} compilations, {failed} failed, {differ} functions differ from off')
    return 1 if failed or differ else 0


if __name__ == '__main__':
    sys.exit(main())
