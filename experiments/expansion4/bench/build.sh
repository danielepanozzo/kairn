#!/bin/sh
# Build the speed measurement of Part B (experiments/expansion4/README.md) into the directory $1 with
# the compiler $2 (default c++); $3 = vec (default) or novec (the vectorizers off). The nearest loops
# are compiled without -frounding-math, the round-up ones with it, as each type needs.
set -e
out=${1:?usage: build.sh OUTDIR [CXX] [vec|novec]}
cxx=${2:-c++}
vec=${3:-vec}
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$out"
base="-std=c++20 -O2 -DNDEBUG -ffp-contract=off -I$here/../../../include"
case $(uname -m) in x86_64) base="$base -mfma" ;; esac
if [ "$vec" = novec ]; then
    if $cxx --version 2>&1 | grep -qi clang; then base="$base -fno-vectorize -fno-slp-vectorize"
    else base="$base -fno-tree-vectorize"; fi
fi
$cxx $base -c "$here/bench_rn.cpp" -o "$out/bench_rn.o"
$cxx $base -frounding-math -c "$here/bench_ru.cpp" -o "$out/bench_ru.o"
$cxx $base -c "$here/bench_main.cpp" -o "$out/bench_main.o"
$cxx "$out/bench_main.o" "$out/bench_rn.o" "$out/bench_ru.o" -o "$out/bench4"
echo "built $out/bench4 ($cxx, $vec)"
