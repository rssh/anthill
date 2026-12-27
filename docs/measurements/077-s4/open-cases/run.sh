#!/bin/bash
# WI-20261127-V69PS, section 17 of docs/design/077-s4-plan.md: the programs of the three cases
# that are refused at load, with their controls. Usage: run.sh [ANTHILL_BINARY]
cd "$(dirname "$0")" || exit 1
A="${1:-../../../../rustland/target/debug/anthill}"
c() { echo "check $1"; out=$(timeout 300 "$A" check "$1.anthill" 2>&1 | grep -v '^✓\|^loaded\|^summary'); if [ -z "$out" ]; then echo "    loads"; else echo "$out" | sed 's/^/    /'; fi; }
q() { echo "$1: $3"; timeout 300 "$A" query -p "$1.anthill" -i "$2.*" --max-results "${4:-4}" "$2.$3" 2>&1 | sed 's/^/    /'; }
echo "== case 1: two specs whose names end the same, each with a where block in one sort"
c two-specs-whose-names-end-the-same
q two-specs-whose-names-end-the-same ts1 'viaLeft(?x)'
q two-specs-whose-names-end-the-same ts1 'viaRight(?x)'
c library-sortdomain-beside-own
q library-sortdomain-beside-own c1o 'anyBox(?b)'
q library-sortdomain-beside-own c1o 'ownBox(?b)'
c two-specs-with-two-last-names
q two-specs-with-two-last-names ts3 'viaLeft(?x)'
q two-specs-with-two-last-names ts3 'viaRight(?x)'
c alias-of-a-spec-at-a-block
echo "== case 2: a SortDomain that a sort writes and the load does not read"
c field-type-holds-a-value-block
q field-type-holds-a-value-block c2b 'anyHolder(?h)'
c field-type-holds-a-value-line
q field-type-holds-a-value-line c2l 'anyHolder(?h)'
c field-type-holds-a-value-no-domain
q field-type-holds-a-value-no-domain c2n 'anyHolder(?h)'
c no-constructors-own-values-block
c no-constructors-own-values-no-domain
c no-constructors-no-operation-block
q no-constructors-no-operation-block c2a 'anyAbs(?a)'
echo "== case 3: a requirement of SortDomain written with a name, in a sort that writes its domain"
c named-requirement-block-calls-typed-rule
q named-requirement-block-calls-typed-rule x9 'anyLB(?x)'
c named-requirement-condition-written-calls-typed-rule
q named-requirement-condition-written-calls-typed-rule x9 'anyLB(?x)'
c named-requirement-beside-the-unnamed-one
q named-requirement-beside-the-unnamed-one u8 'anyLB(?x)'
c named-requirement-condition-written-goal
q named-requirement-condition-written-goal x9 'anyLB(?x)'
c named-requirement-block-reads-no-domain
q named-requirement-block-reads-no-domain c3n 'atInt(?x)'
c requirement-with-no-name
q requirement-with-no-name x9 'anyLB(?x)'
c named-requirement-no-written-domain
q named-requirement-no-written-domain x9 'anyLB(?x)'
