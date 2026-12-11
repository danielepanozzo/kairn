#!/bin/sh
# Builds the programs of this directory into OUT (from the repository root):
#   sh experiments/upward-generic/cpp/build.sh OUT [CXX [EXTRA...]]
# CXX: the compiler (default c++); EXTRA: more options (for example --gcc-install-dir=... for a Clang
# that should use a given GCC's library). On x86-64 the kernels need FMA: -mavx2 -mfma are added.
# Programs: check_tiny, check_b64 (shipped kernels in the register form), check_b64_numbers (the
# shipped kernels in the two-number form), bench, tiny_crosscheck; and with -DUG_PRINTED the template
# printed from the description (include/kairn/gen/upward_generic.hpp since step G5, ../GENERATOR.md)
# judged in place of the prototype and compared with it bit for bit: check_tiny_printed,
# check_b64_printed, bench_printed (its rows beside the prototype's). The hardware kernels need
# -frounding-math (the library's rule) and no contraction. The emulated formats' header is
# gen/tests/upward_generic_tiny.hpp since step G5.
set -e
OUT=$1
[ -n "$OUT" ] || { echo "usage: build.sh OUT [CXX [EXTRA...]]" >&2; exit 2; }
shift
CXX=${1:-c++}
[ $# -gt 0 ] && shift
D=experiments/upward-generic/cpp
T=gen/tests
ARCH=
case $(uname -m) in
    x86_64|amd64) ARCH="-mavx2 -mfma" ;;
esac
mkdir -p "$OUT"
# shellcheck disable=SC2086
"$CXX" "$@" -std=c++20 -O2 -ffp-contract=off -I$D -I$T $D/check_tiny.cpp -o "$OUT/check_tiny" -pthread
# shellcheck disable=SC2086
"$CXX" "$@" -std=c++20 -O2 -ffp-contract=off -I$T $D/tiny_crosscheck.cpp -o "$OUT/tiny_crosscheck"
# shellcheck disable=SC2086
"$CXX" "$@" -std=c++20 -O2 -frounding-math -ffp-contract=off $ARCH -Iinclude -I$D $D/check_b64.cpp -o "$OUT/check_b64" -pthread
# shellcheck disable=SC2086
"$CXX" "$@" -std=c++20 -O2 -frounding-math -ffp-contract=off $ARCH -DKAIRN_UPWARD_FORM=3 -Iinclude -I$D $D/check_b64.cpp -o "$OUT/check_b64_numbers" -pthread
# shellcheck disable=SC2086
"$CXX" "$@" -std=c++20 -O2 -frounding-math -ffp-contract=off $ARCH -Iinclude -I$D $D/bench.cpp -o "$OUT/bench"
# shellcheck disable=SC2086
"$CXX" "$@" -std=c++20 -O2 -frounding-math -ffp-contract=off $ARCH -DUG_PRINTED -Iinclude -I$D -I$T $D/check_tiny.cpp -o "$OUT/check_tiny_printed" -pthread
# shellcheck disable=SC2086
"$CXX" "$@" -std=c++20 -O2 -frounding-math -ffp-contract=off $ARCH -DUG_PRINTED -Iinclude -I$D $D/check_b64.cpp -o "$OUT/check_b64_printed" -pthread
# shellcheck disable=SC2086
"$CXX" "$@" -std=c++20 -O2 -frounding-math -ffp-contract=off $ARCH -DUG_PRINTED -Iinclude -I$D $D/bench.cpp -o "$OUT/bench_printed"
echo "build done: $OUT"
