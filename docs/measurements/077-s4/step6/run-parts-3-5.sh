#!/usr/bin/env bash
# 077 stage S4, step 6 as built, parts 3 to 5 (docs/design/077-s4-plan.md, section 13): the
# programs of this folder that those parts were measured with, on one build. Usage, from the repo
# root:
#   docs/measurements/077-s4/step6/run-parts-3-5.sh [ANTHILL_BINARY]
set -u
A=${1:-rustland/target/debug/anthill}
D=$(dirname "$0")
c() { printf 'check %s\n' "$1"; out=$(timeout 300 "$A" check "$D/$1.anthill" 2>&1 | grep -v '^✓\|^loaded\|^summary\|^note: run with\|^$' | sed -E "s|$D/||g; s/thread 'main' \([0-9]+\)/thread 'main'/"); printf '%s\n' "${out:-loads}" | sed 's/^/    /' | cut -c1-700; }
q() { f=$1; ns=$2; g=$3; shift 3; printf '%s: %s\n' "$f" "$g"; timeout 300 "$A" query "$@" -p "$D/$f.anthill" -i "$ns.*" --max-results 6 "$g" 2>&1 | grep -v '^note: run with\|^$' | sed -E "s|$D/||g; s/thread 'main' \([0-9]+\)/thread 'main'/" | sed 's/^/    /' | head -9 | cut -c1-700; }
c named-requirement
for g in 'anyKeyed(?k)' 'keyedBy(?k)' 'keyedGoal(?k)' 'isKeyed(?n)'; do q named-requirement s6n "$g"; done
c named-requirement-column
q named-requirement-column s6h 'anyKeyed(?k)'
c named-requirement-goal
printf 'load no-standard-library (--no-stdlib)\n'; timeout 300 "$A" load --no-stdlib "$D/no-standard-library.anthill" 2>&1 | grep '^loaded' | sed 's/^/    /'
for g in 'anyC(?x)' 'anyC(s6b.C.red)' 'heldC(?x)'; do q no-standard-library s6b "$g" --no-stdlib; done
c cases-name-qualified
c cases-name-in-block
c cases-name-member
