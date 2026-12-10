#!/usr/bin/env python3
"""The kernels of the round-up interval of two limbs (include/kairn/gen/upward2.hpp, behind
kairn/upward2.hpp), compiled with a build's compiler and flags, bit for bit the generator's
interpreter: crosscheck.compiled.upward2 and full.crosscheck.compiled.upward2 (tests/CMakeLists.txt).

Each runner is gen/tests/upward2_runner.cpp built by CMake (the line protocol; it holds a
kairn::upward::Scope around each kernel that rounds upward). The requests are those of the generator's
test gen/tests/test_upward2_cxx.py (its function requests: random cases of every stratum per kernel,
every special operand, and the compositions of gen/tests/upward2_compositions.inc, several kernels
inlined into one function; each in binary64, on the kernels of double, and in binary32, on those of
float); each runner completes them one by one and, with --arrays, the kernels that
have an array form through it; its lines must be the interpreter's in the machine forms of the form
the runner says it was built in (--describe), byte for byte. The generator's test builds the runner
itself with a matrix of compilers and flags; this one takes the runners of a CMake build, with that
build's compiler, flags and options (the target kairn::upward).

    tests/crosscheck_upward2.py --runner LABEL EXECUTABLE [--runner ...] [--count N]
        [--compositions N] [--seed S] [--jobs J]

Exit status 0 when every runner gave the interpreter's lines. tests/crosscheck_upward4.py runs the same
for four limbs (main() with the generator's test of four limbs).
"""
import argparse
import os
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(ROOT, 'gen', 'tests'))

import common  # noqa: E402
import test_upward_cxx as U1C  # noqa: E402
import test_upward2_cxx as T  # noqa: E402


def main(T=T, title='crosscheck_upward2', doc=__doc__):
    p = argparse.ArgumentParser(description=doc.split('\n\n')[0])
    p.add_argument('--runner', nargs=2, action='append', metavar=('LABEL', 'EXECUTABLE'), required=True)
    p.add_argument('--count', type=int, default=T.N, help='random requests per kernel (default: the '
                   "generator's test's)")
    p.add_argument('--compositions', type=int, default=T.NC, help='random requests per composition')
    p.add_argument('--seed', default='0')
    p.add_argument('--jobs', type=int, default=common.JOBS, help='processes of the interpreter')
    args = p.parse_args()
    T.N, T.NC = args.count, args.compositions
    common.JOBS = args.jobs
    t0 = time.time()
    lines = T.requests(args.seed)
    text = '\n'.join(lines) + '\n'
    print(f'{title}: {len(lines)} requests ({args.count} per kernel, {args.compositions} per '
          f'composition, in each format, seed {args.seed})', flush=True)
    want, failures = {}, []
    for label, exe in args.runner:
        r = subprocess.run([exe, '--describe'], capture_output=True, text=True)
        if r.returncode:
            failures.append(f'{label}: --describe: exit {r.returncode}: {r.stderr[-2000:]}')
            continue
        words = r.stdout.split()
        desc = dict(zip(words[0::2], words[1::2]))
        form = desc.get('form')
        if form not in T.MACHINE_FORMS:
            failures.append(f'{label}: --describe: no known form in {r.stdout.strip()!r}')
            continue
        if form not in want:
            want[form] = T.interpret(lines, form)
        for extra in ([], ['--arrays']):
            r = subprocess.run([exe] + extra, input=text, capture_output=True, text=True)
            name = f'{label}{" --arrays" if extra else ""} (form {form}, arrays {desc.get("arrays") if extra else "none"})'
            if r.returncode:
                failures.append(f'{name}: exit {r.returncode}: {r.stderr[-2000:]}')
                continue
            diff = U1C.differences(want[form], r.stdout)
            if diff:
                failures.append(f'{name}:\n         ' + '\n         '.join(diff))
            else:
                print(f'  {name}: {len(lines)} lines, the interpreter\'s', flush=True)
    for f in failures:
        print(f'  FAILED {f}', flush=True)
    print(f'{title}: {"ok" if not failures else f"{len(failures)} failures"} '
          f'({time.time() - t0:.1f} s)', flush=True)
    return 0 if not failures else 1


if __name__ == '__main__':
    sys.exit(main())
