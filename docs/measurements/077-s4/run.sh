#!/usr/bin/env bash
# 077 stage S4, measured before anything is built: each program of this directory, loaded by
# the debug CLI, and its queries. Usage, from the repo root:
#   docs/measurements/077-s4/run.sh [ANTHILL_BINARY]
set -u
A=${1:-rustland/target/debug/anthill}
D=$(dirname "$0")
q() { # file ns query
  printf '%s  %s\n' "$1" "$3"
  timeout 300 "$A" query -p "$D/$1" -i "$2.*" --max-results 12 "$3" 2>&1 | sed 's/^/    /' | head -16
}
c() { # file: the load's refusals, or `loads`
  printf '%s  (check)\n' "$1"
  out=$(timeout 300 "$A" check "$D/$1" 2>&1 | grep -v '^✓\|^loaded\|^summary')
  printf '%s\n' "${out:-loads}" | sed 's/^/    /' | head -12
}
for f in box box-narrow box-derived; do
  case $f in box) ns=s4box;; box-narrow) ns=s4boxn;; box-derived) ns=s4boxd;; esac
  c $f.anthill
  q $f.anthill $ns 'qColour(?n)'
  q $f.anthill $ns 'qOne(?n)'
  q $f.anthill $ns 'qBoxOne(?n)'
  q $f.anthill $ns 'colBC(?x)'
  q $f.anthill $ns 'chk(nobox)'
  q $f.anthill $ns 'chk(box(v: red))'
done
c prims.anthill
q prims.anthill s4prim 'anyInt(?x)'
q prims.anthill s4prim 'anyInt(3)'
q prims.anthill s4prim 'anyBool(?x)'
q prims.anthill s4prim 'anyStr(?x)'
q prims.anthill s4prim 'fillInt(?x)'
q prims.anthill s4prim 'fillInt(3)'
q prims.anthill s4prim 'fillInt("a")'
q prims.anthill s4prim 'fillBool(?x)'
q prims.anthill s4prim 'chkInt(3)'
q prims.anthill s4prim 'chkInt("a")'
q prims.anthill s4prim 'chkInt(?x)'
q prims.anthill s4prim 'chkBool(true)'
q prims.anthill s4prim 'chkBool(3)'
q prims.anthill s4prim 'boolList(?l)'
q prims.anthill s4prim 'intList(?l)'
q prims.anthill s4prim 'lateGood(?x)'
q prims.anthill s4prim 'lateBad(?x)'
c prim-by-program.anthill
q prim-by-program.anthill s4pp 'anyBool(?x)'
c both-members.anthill
q both-members.anthill s4both 'colH(?x)'
q both-members.anthill s4both 'colH(hr)'
q both-members.anthill s4both 'colH(hg)'
q both-members.anthill s4both 'fillH(?x)'
q both-members.anthill s4both 'fillH(hr)'
q both-members.anthill s4both 'fillH(hg)'
q both-members.anthill s4both 'chkH(?x)'
q both-members.anthill s4both 'chkH(hr)'
q both-members.anthill s4both 'late(?x)'
q both-members.anthill s4both 'lateBad(?x)'
c host-test-as-goal.anthill
q host-test-as-goal.anthill s4host 'colH(?x)'
q host-test-as-goal.anthill s4host 'colH(hr)'
q host-test-as-goal.anthill s4host 'fillH(?x)'
q host-test-as-goal.anthill s4host 'fillH(hg)'
q host-test-as-goal.anthill s4host 'fillH(3)'
q host-test-as-goal.anthill s4host 'late(?x)'
q host-test-as-goal.anthill s4host 'lateLit(?x)'
