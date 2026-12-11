#!/usr/bin/env python3
"""The kernels of the round-up interval of four limbs (include/kairn/gen/upward4.hpp, behind
kairn/upward4.hpp; proved), compiled with a build's compiler and flags, bit for bit the generator's
interpreter: crosscheck.compiled.upward4 and full.crosscheck.compiled.upward4 (tests/CMakeLists.txt).

The same check as tests/crosscheck_upward2.py, whose main() it runs with the generator's test of four
limbs, gen/tests/test_upward4_cxx.py (its requests: random cases of every stratum per kernel, every
special operand, and the compositions of gen/tests/upward4_compositions.inc; in binary64 and in
binary32, the kernels of double and of float), on the runners gen/tests/upward4_runner.cpp built by
CMake.

    tests/crosscheck_upward4.py --runner LABEL EXECUTABLE [--runner ...] [--count N]
        [--compositions N] [--seed S] [--jobs J]

Exit status 0 when every runner gave the interpreter's lines.
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(os.path.dirname(HERE), 'gen', 'tests'))

import crosscheck_upward2  # noqa: E402
import test_upward4_cxx  # noqa: E402

if __name__ == '__main__':
    sys.exit(crosscheck_upward2.main(test_upward4_cxx, 'crosscheck_upward4', __doc__))
