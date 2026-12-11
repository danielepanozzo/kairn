#!/bin/sh
# The speed measurement of Part B on Linux (README, "Part B"): GCC and Clang, the vectorizers on and
# off, each run pinned to one core ($3, default 33), into results/partb/bench_<tag>-<compiler>-<vec>.txt.
#   run_bench_linux.sh <builddir> <clang++ command> [core] [tag]
set -e
b=${1:?usage: run_bench_linux.sh BUILDDIR CLANGXX [CORE] [TAG]}
clang=${2:?}
core=${3:-33}
tag=${4:-linux}
here=$(cd "$(dirname "$0")" && pwd)
out="$here/../results/partb"
mkdir -p "$out"
for c in gcc clang; do
  cxx=g++; [ $c = clang ] && cxx=$clang
  for v in vec novec; do
    "$here/build.sh" "$b/$c-$v" "$cxx" $v > /dev/null 2>&1
    f="$out/bench_${tag}-${c}-${v}.txt"
    $cxx --version | head -1 > "$f"
    lscpu | grep "Model name" | sed 's/  */ /g' >> "$f"
    echo "pinned to one core; /proc/loadavg before: $(cat /proc/loadavg)" >> "$f"
    taskset -c "$core" "$b/$c-$v/bench4" 300 512 >> "$f"
    echo "/proc/loadavg after: $(cat /proc/loadavg)" >> "$f"
    echo "$f done"
  done
done
