#!/bin/sh
# tiny.hpp against interp.py on every pair and triple of small formats (tiny_crosscheck.cpp, .py).
# Usage, from the repository root: sh experiments/upward-generic/cpp/run_crosscheck.sh BUILD_DIR
set -e
B=${1:?build directory}
D=experiments/upward-generic/cpp
CXX=${CXX:-c++}
mkdir -p "$B"
$CXX -std=c++20 -O2 -ffp-contract=off -o "$B/tiny_crosscheck" "$D/tiny_crosscheck.cpp"
# (p, emax): fp:1:-3:4 (the pinned counterexamples' format), fp:2:-3:2, fp:3:-6:3, fp:4:-8:3 (pairs only)
for pe in "1 5 1" "2 4 1" "3 6 1" "4 7 0" "1 3 1"; do
    # shellcheck disable=SC2086
    "$B/tiny_crosscheck" $pe | python3 "$D/tiny_crosscheck.py"
done
