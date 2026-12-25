#!/usr/bin/env bash
# 077 stage S4: the two fixes of step 6d of stage S3b that are typing at load, which the note of
# 2026-12-21 on WI-20261127-V69PS leaves in that ticket (docs/design/077-s4-plan.md, section 15).
# The programs of this folder on one build. Usage, from the repo root:
#   docs/measurements/077-s4/step6d-typing/run.sh [ANTHILL_BINARY]
set -u
A=${1:-rustland/target/debug/anthill}
D=$(dirname "$0")
c() { printf 'check %s\n' "$1"; out=$(timeout 300 "$A" check "$D/$1.anthill" 2>&1 | grep -v '^✓\|^loaded\|^summary' | sed "s|$D/||g"); printf '%s\n' "${out:-loads}" | sed 's/^/    /' | cut -c1-900; }
q() { f=$1; ns=$2; g=$3; printf '%s: %s\n' "$f" "$g"; timeout 300 "$A" query -p "$D/$f.anthill" -i "$ns.*" --max-results 4 "$ns.$g" 2>&1 | sed "s|$D/||g" | sed 's/^/    /' | head -9 | cut -c1-420; }
# 1. A column whose type is written with a type constructor.
c column-at-a-type-constructor
q column-at-a-type-constructor tf1 'viaC(?n)'
c column-at-the-reduced-type
q column-at-the-reduced-type tf1t 'viaT(?n)'
c column-at-a-type-constructor-value-not-known-at-load
q column-at-a-type-constructor-value-not-known-at-load tf1m 'viaC(?n)'
q column-at-a-type-constructor-value-not-known-at-load tf1m 'viaT(?n)'
c column-at-a-type-constructor-without
q column-at-a-type-constructor-without tf1w 'viaW(?n)'
q column-at-a-type-constructor-without tf1w 'viaX(?n)'
c operation-parameter-at-a-type-constructor
q operation-parameter-at-a-type-constructor tf1o 'viaOp(?n)'
# 2. A column at a type with a higher-kinded parameter.
c column-at-a-higher-kinded-parameter
q column-at-a-higher-kinded-parameter tf2 'viaO(?n)'
c goal-at-a-higher-kinded-parameter
q goal-at-a-higher-kinded-parameter tf2g 'chkOt(?n)'
c operation-parameter-at-a-higher-kinded-parameter
q operation-parameter-at-a-higher-kinded-parameter tf2o 'viaOp(?n)'
# 3. Beside the two fixes: other places where a type is written with a type constructor.
c column-at-a-type-constructor-generates
q column-at-a-type-constructor-generates tf1g 'colC(?r)'
q column-at-a-type-constructor-generates tf1g 'colT(?r)'
c column-at-a-type-constructor-nested
q column-at-a-type-constructor-nested tf1n 'viaL(?n)'
q column-at-a-type-constructor-nested tf1n 'viaM(?n)'
c column-at-a-type-constructor-over-a-type-parameter
q column-at-a-type-constructor-over-a-type-parameter tf1p 'viaG(?n)'
c query-variable-at-a-type-constructor
q query-variable-at-a-type-constructor tf1q 'recs(?n, ?r: anthill.prelude.Concat[A = (x: Int64), B = (y: Int64)])'
q query-variable-at-a-type-constructor tf1q 'recs(?n, ?r: (x: Int64, y: Int64))'
c field-at-a-type-constructor
q field-at-a-type-constructor tf1f 'viaF(?n)'
