"""Unrolled C++ of the guarded sum's pieces for cpp/b64check.cpp, traced from ../upk.py.

    python3 gen_b64.py > <build dir>/b64_unrolled.hpp

The tracer of ../gen_cpp.py (every line one IEEE operation in the current rounding mode), here for
k = 2, 3, 4 only and with the guard's pieces: Net<k>::add (add_k, m = k - 1), add_m2 (m = k - 2),
renorm (one renormalization pass of the guard, upk.renorm(z, k)), fallback (upk.fallback_two) and
mul (mul_k). The canonical test and the loop of passes are written by hand in b64check.cpp. The
output is generated, not committed (as gen_cpp.py's).
"""
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import gen_cpp  # noqa: E402
import upk  # noqa: E402


def main():
    print(gen_cpp.PRELUDE)
    for k in (2, 3, 4):
        print('template <> struct Net<%d> {' % k)
        print(gen_cpp.emit('add', k, lambda o, x, y: upk.add_k(o, x, y)))
        print(gen_cpp.emit('add_m2', k, lambda o, x, y: upk.add_k(o, x, y, k - 2)))
        print(gen_cpp.emit('renorm', k, lambda o, x, y: upk.renorm(o, x, k)))
        print(gen_cpp.emit('fallback', k, lambda o, x, y: upk.fallback_two(o, x)))
        print(gen_cpp.emit('mul', k, lambda o, x, y: upk.mul_k(o, x, y)))
        print('};')
    print('}  // namespace kup')


if __name__ == '__main__':
    main()
