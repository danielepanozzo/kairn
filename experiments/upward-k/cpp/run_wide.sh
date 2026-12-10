#!/bin/sh
# W1's wide-format runs (wide.cpp), in order; each writes <out>/<name>.txt (default out: ../results/w1).
#   run_wide.sh <threads> [group] [out]
# group: fast, long, mulr (the repaired product), phyp (the sum at k = 5 and 6); default: all. Build first:
#   c++ -std=c++20 -O2 -pthread -o wide wide.cpp
# Arguments (see wide.cpp): sum p emin k m ylo D [threads [stride [tmin]]]; mul p emin k D [...].
# On 80 threads of an AMD EPYC 7452 (shared with other jobs) the groups took about 35 minutes (fast),
# 1.6 hours (long), 40 minutes (mulr) and 20 minutes (phyp).
set -e
T=${1:-8}
G=${2:-all}
here=$(cd "$(dirname "$0")" && pwd)
OUT=${3:-$here/../results/w1}
mkdir -p "$OUT"
run() {
  name=$1; shift
  # a finished run (its file has the "real" line of time -p) is kept; delete the file to run it again
  if grep -q '^real' "$OUT/$name.txt" 2>/dev/null; then echo "== $name: kept"; return; fi
  echo "== $name: $*"
  /usr/bin/time -p "$here/wide" "$@" > "$OUT/$name.txt" 2>&1 || echo "== $name: exit status $?"
  tail -2 "$OUT/$name.txt"
}
if [ "$G" = all ] || [ "$G" = fast ]; then
  # the sum, k = 3 and 4 (m = k - 1, the design's), wide: heads near 1, emin far below
  run w_k3_p2_m2        sum 2 -40 3 2 -10 0 "$T"
  run w_k4_p2_m3_D8     sum 2 -40 4 3 -6 8 "$T"
  run w_k3_p4_m2_D6     sum 4 -48 3 2 -8 6 "$T"
  # m = k - 2 at p = 2, for comparison
  run w_k3_p2_m1        sum 2 -40 3 1 -10 0 "$T"
  run w_k4_p2_m2_D8     sum 2 -40 4 2 -6 8 "$T"
  # k = 2: m = 0 (the shipped add_r) and m = 1
  run w_k2_p5_m0        sum 5 -60 2 0 -10 0 "$T"
  run w_k2_p5_m1        sum 5 -60 2 1 -10 0 "$T"
  # narrow formats (every number down to eta, as exhaustive.cpp), with the new measures
  run n_k2_p6_m0        sum 6 -24 2 0 -12 0 "$T" 1 -24
  run n_k2_p6_m1        sum 6 -24 2 1 -12 0 "$T" 1 -24
  run n_k3_p3_m2        sum 3 -14 3 2 -6 0 "$T" 1 -14
  run n_k4_p3_m3        sum 3 -16 4 3 -6 0 "$T" 1 -16
  # the product
  run w_k2_p5_mul       mul 5 -60 2 0 "$T"
  run w_k2_p6_mul       mul 6 -60 2 0 "$T"
  run w_k3_p3_mul       mul 3 -60 3 0 "$T"
  run w_k3_p4_mul_D8    mul 4 -60 3 8 "$T"
  run w_k4_p3_mul_D6    mul 3 -60 4 6 "$T"
  run n_k3_p3_mul       mul 3 -14 3 0 "$T" 1 -14
  run n_k4_p3_mul       mul 3 -16 4 0 "$T" 1 -16
fi
if [ "$G" = all ] || [ "$G" = long ]; then
  run w_k3_p3_m2        sum 3 -48 3 2 -6 0 "$T"
  run w_k4_p3_m3_D5     sum 3 -48 4 3 -6 5 "$T"
  run w_k2_p6_m0_s2     sum 6 -60 2 0 -12 0 "$T" 2
  run w_k2_p6_m1_s2     sum 6 -60 2 1 -12 0 "$T" 2
  run w_k4_p2_m3_s16    sum 2 -40 4 3 -6 0 "$T" 16
  run w_k3_p5_m2_D5_s8  sum 5 -56 3 2 -5 5 "$T" 8
  run w_k4_p4_m3_D4_s64 sum 4 -56 4 3 -4 4 "$T" 64
fi
if [ "$G" = all ] || [ "$G" = mulr ]; then
  # the repaired product the design adopts (mul_kv, flags 9); at k = 2 it is mul_k (pair_mul)
  run w_k3_p3_mulr      mulr 3 -60 3 0 "$T"
  run w_k3_p4_mulr_D8   mulr 4 -60 3 8 "$T"
  run w_k4_p3_mulr_D6   mulr 3 -60 4 6 "$T"
  run n_k3_p3_mulr      mulr 3 -14 3 0 "$T" 1 -14
  run n_k4_p3_mulr      mulr 3 -16 4 0 "$T" 1 -16
  run w_k3_p5_mulr_D6   mulr 5 -60 3 6 "$T"
  run w_k4_p4_mulr_D4_s16 mulr 4 -60 4 4 "$T" 16
fi
if [ "$G" = all ] || [ "$G" = phyp ]; then
  # the sum at k = 5 and 6, p = 2 (with the P_hyp count of the sums at every k >= 3)
  run w_k5_p2_m4_D5     sum 2 -40 5 4 -4 5 "$T"
  run w_k6_p2_m5_D3     sum 2 -48 6 5 -4 3 "$T"
  run w_k6_p2_m5_D4_s16 sum 2 -48 6 5 -4 4 "$T" 16
fi
