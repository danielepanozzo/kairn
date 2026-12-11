#!/bin/sh
# The checks of Part B (README, "Part B"): the negation network (negru.cpp) and the two prototypes
# (checkb.cpp), with the compiler $2 (default c++) into results/partb/<tag>_*.txt, $1 = tag.
#   run_partb_checks.sh <tag> [CXX]
set -e
tag=${1:?usage: run_partb_checks.sh TAG [CXX]}
cxx=${2:-c++}
here=$(cd "$(dirname "$0")" && pwd)
out="$here/../results/partb"
bin="${TMPDIR:-/tmp}/e4partb_$tag"
mkdir -p "$out" "$bin"
fl="-std=c++20 -O2 -DNDEBUG -frounding-math -ffp-contract=off -I$here/../../../include"
case $(uname -m) in x86_64) fl="$fl -mfma" ;; esac
$cxx $fl -pthread -o "$bin/negru" "$here/negru.cpp"
$cxx $fl -o "$bin/checkb" "$here/checkb.cpp"
{
  for a in "3 4" "4 5" "5 2" "6 2"; do "$bin/negru" win $a 8; done
  "$bin/negru" hw binary64 20000000 5
  "$bin/negru" hw binary32 20000000 6
} > "$out/${tag}_negru.txt" 2>&1
for m in ru rn; do
  for f in binary64 binary32; do
    "$bin/checkb" $m $f 400000 11 > "$out/${tag}_checkb_${m}_${f}.txt" 2>&1
  done
done
rm -r "$bin"
echo "partb checks $tag done"
