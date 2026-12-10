#!/bin/sh
# W1's samples in large precisions (b64_sample.py), in order; each writes <out>/<name>.txt.
#   run_samples.sh <procs> [out]       (default out: ../../results/w1)
# On an AMD EPYC 7452 (shared with other jobs) the sums took about 20 minutes on 16 processes and
# the products about 9 minutes on 32.
set -e
P=${1:-8}
here=$(cd "$(dirname "$0")" && pwd)
OUT=${2:-$here/../../results/w1}
mkdir -p "$OUT"
run() {
  name=$1; shift
  if grep -q '^real' "$OUT/$name.txt" 2>/dev/null; then echo "== $name: kept"; return; fi
  echo "== $name: $*"
  /usr/bin/time -p python3 "$here/b64_sample.py" "$@" --procs "$P" > "$OUT/$name.txt" 2>&1 || echo "== $name: exit status $?"
  tail -1 "$OUT/$name.txt"
}
# the sum in binary64, k = 3 and 4 (m = k - 1)
for k in 3 4; do
  run s_k${k}_b64_walk    sum $k walk 400000
  run s_k${k}_b64_family  sum $k family 200000
  run s_k${k}_b64_random  sum $k random 200000
  run s_k${k}_b64_climb   sum $k climb 4000 --iters 300
done
# the same walk at intermediate precisions (does a constant depend on p?)
for p in 8 11 24; do
  run s_k3_p${p}_walk  sum 3 walk 200000 --p $p
  run s_k4_p${p}_walk  sum 4 walk 200000 --p $p
  run s_k3_p${p}_climb sum 3 climb 2000 --iters 300 --p $p
done
# k = 2: m = 0 (the shipped add_r) and m = 1
for m in 0 1; do
  run s_k2_m${m}_b64_walk   sum 2 walk 400000 --m $m
  run s_k2_m${m}_b64_random sum 2 random 200000 --m $m
  run s_k2_m${m}_b64_climb  sum 2 climb 4000 --iters 300 --m $m
done
# the product: the probe's mul_k and the repaired mul_kv (flags 9), k = 2, 3, 4
for k in 2 3 4; do
  for op in mulr mul; do
    run m_k${k}_${op}_b64_random $op $k random 200000
    run m_k${k}_${op}_b64_pow2   $op $k pow2 200000
    run m_k${k}_${op}_b64_full   $op $k full 200000
    run m_k${k}_${op}_b64_climb  $op $k climb 2000 --iters 300
    run m_k${k}_${op}_b64_climbf $op $k climbf 2000 --iters 300
  done
  # full tails at intermediate precisions (does the product's constant depend on p?)
  for p in 8 11 24; do
    run m_k${k}_mulr_p${p}_full mulr $k full 100000 --p $p
  done
done
