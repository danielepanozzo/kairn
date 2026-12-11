#!/bin/sh
# The exhaustive and sampled runs of the README, in order; each writes results/exh/<name>.txt.
#   run_exh.sh <threads> [group]
# group: win (the window model), fmt (formats with underflow), rand (random window cases at p = 3 to
# 12), gates (the instrumented runs: the Fast2Sum conditions and the dropped errors), all (default). Build first, in this directory:
#   c++ -std=c++20 -O2 -pthread -o exh4 exh4.cpp
# A finished run (its file ends with the "real" line of time -p) is kept; delete the file to rerun it.
set -e
T=${1:-8}
G=${2:-all}
here=$(cd "$(dirname "$0")" && pwd)
out="$here/../results/exh"
mkdir -p "$out"
run() {
  name=$1; shift
  if grep -q '^real' "$out/$name.txt" 2>/dev/null; then echo "== $name: kept"; return; fi
  echo "== $name: $*"; /usr/bin/time -p "$here/exh4" "$@" > "$out/$name.txt" 2>&1; sed -n 3,4p "$out/$name.txt"
}
if [ "$G" = all ] || [ "$G" = win ]; then
  for op in add mul mulf sqr; do
    run win_${op}_p2_g4  win $op 2 4 -16 "$T"
    run win_${op}_p3_g2  win $op 3 2 -19 "$T"
    run win_${op}_p4_g1  win $op 4 1 -20 "$T"
  done
  for op in mul mulf sqr; do
    run win_${op}_p3_g3  win $op 3 3 -22 "$T"
    run win_${op}_p5_g1_s64  win $op 5 1 -24 "$T" 64
  done
  run win_sqr_p6_g1      win sqr 6 1 -28 "$T"
  run win_add_p3_g3_s8   win add 3 3 -22 "$T" 8
  run win_add_p4_g2_s256 win add 4 2 -22 "$T" 256
  run win_add_p5_g1_s2048 win add 5 1 -24 "$T" 2048
  run win_mul_p4_g2_s64  win mul 4 2 -22 "$T" 64
  run win_mulf_p4_g2_s64 win mulf 4 2 -22 "$T" 64
fi
if [ "$G" = all ] || [ "$G" = fmt ]; then
  for op in add mul mulf sqr; do
    run fmt_${op}_p3_e14 fmt $op 3 -14 -1 1 "$T"
  done
fi
if [ "$G" = all ] || [ "$G" = rand ]; then
  for p in 3 4 5 6 7 8 10 12; do
    g=$((2 * p)); [ $g -gt 12 ] && g=12
    run rand_add_p$p rand add $p $g -$((5 * p + 4)) 200000000 $p "$T"
    gm=$((12 - p)); [ $gm -lt 1 ] && gm=1; [ $gm -gt 2 ] && gm=$((gm > p ? p : gm))
    for op in mul mulf sqr; do
      run rand_${op}_p$p rand $op $p $gm -1 100000000 $p "$T"
    done
  done
fi
if [ "$G" = all ] || [ "$G" = gates ]; then
  run gates_add_p3_g2    gates add 3 2 -19 "$T"
  run gates_add_p4_g1_s16 gates add 4 1 -20 "$T" 16
  run gates_add_p5_g1_s4096 gates add 5 1 -24 "$T" 4096
  run gates_mul_p3_g2    gates mul 3 2 -1 "$T"
  run gates_mulf_p3_g2   gates mulf 3 2 -1 "$T"
  run gates_sqr_p4_g1    gates sqr 4 1 -1 "$T"
fi
