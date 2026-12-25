#!/usr/bin/env bash
# 077 stage S4, step 3: the queries of `prims-step3.anthill`. Usage, from the repo root:
#   docs/measurements/077-s4/run-step3.sh [ANTHILL_BINARY] [LIBRARY_COPY]
# LIBRARY_COPY is a directory that holds a copy of `stdlib/anthill` as `<dir>/anthill`. It is
# loaded with the program in ONE load (`--no-stdlib`), in place of the embedded library: the way
# to ask a library whose text is changed. With the library unchanged in the copy it prints what
# the embedded library prints (MEASURED 2026-12-24: 515 lines, no difference).
set -u
A=${1:-rustland/target/debug/anthill}
D=$(dirname "$0")
L=${2:-}
if [ -n "$L" ]; then LIB=(--no-stdlib -p "$L/anthill" -p rustland/anthill-stl/anthill); LOADLIB=(load --no-stdlib "$L/anthill" rustland/anthill-stl/anthill); else LIB=(); LOADLIB=(check); fi
q() {
  printf '%s\n' "$1"
  timeout 300 "$A" query "${LIB[@]}" -p "$D/prims-step3.anthill" -i "s4p3.*" -i "anthill.prelude.Option.*" --max-results 6 "$1" 2>&1 | sed 's/^/    /' | head -12
}
printf 'check\n'; out=$(timeout 300 "$A" "${LOADLIB[@]}" "$D/prims-step3.anthill" 2>&1 | grep -v '^✓\|^loaded\|^summary'); printf '%s\n' "${out:-loads}" | sed 's/^/    /' | head -12
for t in Int Big Float Str; do
  for v in '?x' '3' '3n' '3.5' '"a"' 'true' 'k' 'kf(v: 3)' 'kf(v: ?y)' 'some(3)' 'some(?y)' '[1]' '[?y]' 'pt(x: 1, s: "a")'; do
    q "any$t($v)"
    q "fill$t($v)"
    q "chk$t($v)"
  done
done
for g in 'lateInt(?x)' 'lateIntBad(?x)' 'lateStr(?x)' 'lateStrBad(?x)' 'lateBig(?x)' 'lateBigBad(?x)' \
         'lateFloat(?x)' 'lateFloatBad(?x)' 'lateChkInt(?x)' \
         'intList(?l)' 'intList([1, 2])' 'intList([1, "a"])' 'intList([1, ?y])' 'intList([?y, "a"])' \
         'strOpt(?o)' 'strOpt(some("a"))' 'strOpt(some(3))' 'strOpt(some(?y))' 'strOpt(none)' \
         'anyPt(?p)' 'anyPt(pt(x: 1, s: "a"))' 'anyPt(pt(x: "a", s: "a"))' 'anyPt(pt(x: 1, s: ?s))' 'anyPt(pt(x: ?x, s: 3))' \
         'anyK(?v)' 'anyK(kf(v: 3))' 'anyK(kf(v: "a"))' 'anyK(kf(v: ?y))' \
         'chkList([1, 2])' 'chkList([1, "a"])' 'chkList([1, ?y])' 'chkList(?l)' \
         'chkPt(pt(x: 1, s: "a"))' 'chkPt(pt(x: 1, s: 2))' 'chkPt(pt(x: ?x, s: "a"))' \
         'elInt(?x)' 'elInt(3)' 'elInt("a")' 'elStr(?x)' 'elStr("a")' 'elStr(3)' \
         'notIntA(?n)' 'notInt3(?n)' 'notChkA(?n)'; do
  q "$g"
done
