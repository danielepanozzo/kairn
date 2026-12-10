#!/bin/sh
# The exhaustive runs of the README, in order; each writes results/<name>.txt.
#   run_exhaustive.sh <threads> [group]
# group: k2, k3, k4, mulfix, passes (default: all). Build first:
#   c++ -std=c++20 -O2 -pthread -o exhaustive exhaustive.cpp
# The groups mulfix and passes are those of README section 13 (on 96 threads of an AMD EPYC 7452,
# about an hour and half an hour; the passes at k = 6 run on every second first operand).
set -e
T=${1:-8}
G=${2:-all}
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$here/results"
run() {
  name=$1; shift
  # a finished run (its file has the "real" line of time -p) is kept; delete the file to run it again
  if grep -q '^real' "$here/results/$name.txt" 2>/dev/null; then echo "== $name: kept"; return; fi
  echo "== $name: $*"; /usr/bin/time -p "$here/exhaustive" "$@" "$T" > "$here/results/$name.txt" 2>&1; tail -3 "$here/results/$name.txt"
}
# the same with a stride (only every s-th first operand): run_s name s args...
run_s() {
  name=$1; s=$2; shift 2
  if grep -q '^real' "$here/results/$name.txt" 2>/dev/null; then echo "== $name: kept"; return; fi
  echo "== $name: $* (stride $s)"; /usr/bin/time -p "$here/exhaustive" "$@" "$T" "$s" > "$here/results/$name.txt" 2>&1; tail -3 "$here/results/$name.txt"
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
if [ "$G" = all ] || [ "$G" = mulfix ]; then
  # the identities (exit 1 if one fails), then the hybrids and the variants of the product
  run   k2_p5_same     same 5 -20 -2 2 2
  run   k3_p3_same     same 3 -14 -1 2 3
  run_s k4_p3_same 3   same 3 -16 -1 1 4
  for v in 0 1 2 3 4 5 6 7; do run k4_p3_hyb_$v hyb 3 -16 -1 1 $v; done
  for f in 0 1 2 3 4 5 6 7 8 9 17 21; do run k4_p3_gen_$f gen 3 -16 -1 1 4 $f; done
  for f in 0 1 9 17 21; do run k3_p3_gen_$f gen 3 -14 -1 2 3 $f; done
  for f in 0 9; do run k3_p4_gen_$f gen 4 -18 -1 2 3 $f; done
fi
if [ "$G" = all ] || [ "$G" = passes ]; then
  # the sum's fallback: the renormalization passes a result that fails the invariant needs
  run   k3_p3_passes_m2   passes 3 -14 -1 2 3 2
  run   k3_p4_passes_m2   passes 4 -18 -1 2 3 2
  run   k4_p3_passes_m3   passes 3 -16 -1 1 4 3
  run   k4_p3_passes_m2   passes 3 -16 -1 1 4 2
  run   k5_p2_passes_m4   passes 2 -16 -1 1 5 4
  run_s k6_p2_passes_m5 2 passes 2 -16 -1 1 6 5
fi
