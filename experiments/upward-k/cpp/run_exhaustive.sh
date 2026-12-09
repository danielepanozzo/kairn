#!/bin/sh
# The exhaustive runs of the README, in order; each writes results/<name>.txt.
#   run_exhaustive.sh <threads> [group]
# group: k2, k3, k4 (default: all). Build first: c++ -std=c++20 -O2 -pthread -o exhaustive exhaustive.cpp
set -e
T=${1:-8}
G=${2:-all}
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$here/results"
run() {
  name=$1; shift
  # a finished run (its file has the "cases" line) is kept; delete the file to run it again
  if grep -q '^cases' "$here/results/$name.txt" 2>/dev/null; then echo "== $name: kept"; return; fi
  echo "== $name: $*"; /usr/bin/time -p "$here/exhaustive" "$@" "$T" > "$here/results/$name.txt" 2>&1; tail -3 "$here/results/$name.txt"
}
if [ "$G" = all ] || [ "$G" = k2 ]; then
  run k2_p5_sum_m0   sum  5 -20 -2 2 2 0
  run k2_p5_sum_m1   sum  5 -20 -2 2 2 1
  run k2_p5_mul      mul  5 -20 -2 2 2
  run k2_p5_ball     ball 5 -20 -2 2 2 0
  run k2_p6_sum_m0   sum  6 -24 -2 2 2 0
fi
if [ "$G" = all ] || [ "$G" = k3 ]; then
  run k3_p3_sum_m1   sum  3 -14 -1 2 3 1
  run k3_p3_sum_m2   sum  3 -14 -1 2 3 2
  run k3_p3_mul      mul  3 -14 -1 2 3
  run k3_p3_ball     ball 3 -14 -1 2 3 2
  run k3_p4_sum_m2   sum  4 -18 -1 2 3 2
  run k3_p4_sum_m1   sum  4 -18 -1 2 3 1
  run k3_p4_mul      mul  4 -18 -1 2 3
fi
if [ "$G" = all ] || [ "$G" = k4 ]; then
  run k4_p3_sum_m3   sum  3 -16 -1 1 4 3
  run k4_p3_sum_m2   sum  3 -16 -1 1 4 2
  run k4_p3_sumr     sumr 3 -16 -1 1
  run k4_p3_mul      mul  3 -16 -1 1 4
  run k4_p3_mulr     mulr 3 -16 -1 1
  run k4_p3_ball     ball 3 -16 -1 1 4 3
fi
