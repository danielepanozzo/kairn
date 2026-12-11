#!/usr/bin/env python3
"""The generic kernels of the round-up interval of K limbs (include/kairn/gen/upward_generic.hpp,
behind kairn/upward_k.hpp), compiled with a build's compiler and flags, bit for bit the generator's
interpreter on the networks at K limbs: crosscheck.compiled.upward_k.K<K> and
full.crosscheck.compiled.upward_k.K<K> (tests/CMakeLists.txt).

The check of the generator's test gen/tests/test_upward_generic_cxx.py (its requests: random canonical
states of every kind per kernel, the products' operands near overflow, the sums' deep cancellations;
in binary64 and binary32, the register form and the two-number form, and the emulated small formats
of gen/tests/upward_generic_tiny.hpp), on the runner gen/tests/upward_generic_runner.cpp built by
CMake with -DUG_K=K, instead of the compilers of $KAIRN_GEN_CXX with the test's own flags.

    tests/crosscheck_upward_k.py --k K --runner LABEL EXECUTABLE [--runner ...] [--count N]
        [--extra N] [--jobs J]

Exit status 0 when every runner gave the interpreter's lines.
"""
import argparse
import os
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), 'gen', 'tests'))

import common  # noqa: E402
import test_upward_generic_cxx as G  # noqa: E402


def main():
    p = argparse.ArgumentParser(description=__doc__.split('\n\n')[0])
    p.add_argument('--k', type=int, required=True, help='the number of limbs the runners were built for')
    p.add_argument('--runner', nargs=2, action='append', metavar=('LABEL', 'EXECUTABLE'), required=True)
    p.add_argument('--count', type=int, default=G.N, help="random requests per kernel, format and form "
                   "(default: the generator's test's)")
    p.add_argument('--extra', type=int, default=G.EXTRA, help='edge and deep requests per kernel and format')
    p.add_argument('--jobs', type=int, default=common.JOBS, help='processes of the interpreter')
    args = p.parse_args()
    G.N, G.EXTRA = args.count, args.extra
    common.JOBS = args.jobs
    title = f'crosscheck_upward_k (K = {args.k})'
    t0 = time.time()
    requests, want, folded = G.requests_at(args.k)
    text = ''.join(r[3] + '\n' for r in requests)
    print(f'{title}: {len(requests)} requests ({args.count} per kernel, format and form, {args.extra} edge '
          f'and deep ones), the interpreter in {time.time() - t0:.1f} s', flush=True)
    failures = []
    for label, exe in args.runner:
        r = subprocess.run([exe], input=text, capture_output=True, text=True)
        if r.returncode:
            failures.append(f'{label}: exit {r.returncode}: {r.stderr[-2000:]}')
            continue
        lines = r.stdout.splitlines()
        if len(lines) != len(requests):
            failures.append(f'{label}: {len(lines)} lines for {len(requests)} requests')
            continue
        try:
            bad, bad_value = G.differences(requests, want, folded, lines)
        except AssertionError as e:
            failures.append(f'{label}: {e}')
            continue
        if bad or bad_value:
            shown = [f'{line}\n           want {" ".join(z)}' for line, z in (bad + bad_value)[:3]]
            failures.append(f'{label}: {len(bad)} lines differ from the listings, {len(bad_value)} in value or '
                            f'state from the folded ones:\n         ' + '\n         '.join(shown))
        else:
            print(f"  {label}: {len(lines)} lines, the interpreter's", flush=True)
    for f in failures:
        print(f'  FAILED {f}', flush=True)
    print(f'{title}: {"ok" if not failures else f"{len(failures)} failures"} ({time.time() - t0:.1f} s)', flush=True)
    return 0 if not failures else 1


if __name__ == '__main__':
    sys.exit(main())
