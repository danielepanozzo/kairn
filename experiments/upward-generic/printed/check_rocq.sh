#!/bin/sh
# The printed Rocq model (GenDefs.v here, printed by python3 gen/kairn-gen generic) against the
# hand-written model of the probe and under its proofs (step G4, ../GENERATOR.md). Layout as
# ../rocq/build.sh: ../rocq copied as <proofs>/ug and this directory as <proofs>/ugp, next to
# <proofs>/theories and <proofs>/gen, whose files rocq/build.sh names built first. From <proofs>/ugp:
#   sh check_rocq.sh
# 1. GenDefsSame.v: each definition of the printed model (UGP.GenDefs) that the hand-written one has
#    (UG.GenDefs) is that one, by conversion (reflexivity).
# 2. The probe's proofs (GenSum.v to GenAudit.v of ../ug/_CoqProject) compiled unchanged on a copy of
#    ../ug whose GenDefs.v is the printed one (../ug-printed, removed at the end).
set -e
FLAGS="-Q ../theories Kairn -Q ../gen Kairn.Gen -R ../third_party/mr22 Double"
# shellcheck disable=SC2086
(cd ../ug && rocq compile $FLAGS -Q . UG GenDefs.v)
# shellcheck disable=SC2086
rocq compile $FLAGS -Q ../ug UG -Q . UGP GenDefs.v
# shellcheck disable=SC2086
rocq compile $FLAGS -Q ../ug UG -Q . UGP GenDefsSame.v
echo "== GenDefsSame.v: $(grep -c '^Lemma' GenDefsSame.v) definitions of the printed model are the hand-written ones"
rm -rf ../ug-printed
cp -R ../ug ../ug-printed
cp GenDefs.v ../ug-printed/GenDefs.v
(cd ../ug-printed && rm -f ./*.vo ./*.vos ./*.vok ./*.glob ./.*.aux && sh build.sh)
rm -rf ../ug-printed
echo "check_rocq done"
