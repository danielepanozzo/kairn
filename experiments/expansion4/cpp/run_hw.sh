#!/bin/sh
# The random and adversarial runs in binary64 and binary32 of the README; each writes
# results/hw/<name>.txt. Build first, in this directory (x86-64; drop -mfma on arm64):
#   c++ -std=c++20 -O2 -mfma -ffp-contract=off -o hw4 hw4.cpp
#   run_hw.sh <jobs>
set -e
J=${1:-4}
here=$(cd "$(dirname "$0")" && pwd)
out="$here/../results/hw"
mkdir -p "$out"
{
  for op in add mul mulf sqr; do
    for f in binary64 binary32; do
      for st in uniform close cancel ties under over; do
        echo "rand_${op}_${f}_${st} rand $op $f $st 2000000 17"
      done
      echo "climb_${op}_${f} climb $op $f 20000 200 23"
    done
  done
} | xargs -P "$J" -L 1 sh -c 'name=$0; /usr/bin/time -p "'"$here"'/hw4" "$@" > "'"$out"'/$name.txt" 2>&1; echo "$name done"'
