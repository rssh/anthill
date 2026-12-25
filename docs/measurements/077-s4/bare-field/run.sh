#!/usr/bin/env bash
# 077 stage S4, finding 1 of 11.5 of docs/design/077-s4-plan.md: a field written with no type
# argument (`l: List`). The programs of this folder on one build. Usage, from the repo root:
#   docs/measurements/077-s4/bare-field/run.sh [ANTHILL_BINARY]
set -u
A=${1:-rustland/target/debug/anthill}
D=$(dirname "$0")
c() { printf 'check %s\n' "$1"; out=$(timeout 300 "$A" check "$D/$1.anthill" 2>&1 | grep -v '^✓\|^loaded\|^summary' | sed "s|$D/||g"); printf '%s\n' "${out:-loads}" | sed 's/^/    /' | cut -c1-900; }
q() { f=$1; ns=$2; g=$3; printf '%s: %s\n' "$f" "$g"; timeout 300 "$A" query -p "$D/$f.anthill" -i "$ns.*" --max-results 4 "$ns.$g" 2>&1 | sed "s|$D/||g" | sed 's/^/    /' | head -9 | cut -c1-420; }
c field-with-no-type-argument
q field-with-no-type-argument q13 'anyBag(?b)'
q field-with-no-type-argument q13 'isBag(?n)'
c goal-with-no-type-argument
q goal-with-no-type-argument q13g 'byHand(?b)'
q goal-with-no-type-argument q13g 'holdsList(?n)'
c field-with-the-type-argument
q field-with-the-type-argument q13t 'anyBag(?b)'
c field-with-one-of-two-type-arguments
q field-with-one-of-two-type-arguments q13d 'anyOne(?h)'
q field-with-one-of-two-type-arguments q13d 'anyNone(?h)'
# A rule head whose column is written with no type argument.
c rule-head-with-no-type-argument
q rule-head-with-no-type-argument q13h 'anyL(?l)'
q rule-head-with-no-type-argument q13h 'anyL([1, 2])'
q rule-head-with-no-type-argument q13h 'viaKnown(?n)'
q rule-head-with-no-type-argument q13h 'src(?n, ?v: anthill.prelude.List)'
q rule-head-with-no-type-argument q13h 'src(?n, ?v: anthill.prelude.List[anthill.prelude.Int64])'
c rule-head-with-no-type-argument-value-not-known
q rule-head-with-no-type-argument-value-not-known q13u 'viaUnknown(?n)'
# A list taken out of such a field and given to a rule head; a bag built with no element.
c field-value-passed-to-a-rule-head
q field-value-passed-to-a-rule-head q13p 'viaBag(?n)'
c field-value-built-with-no-element
q field-value-built-with-no-element q13e 'emptyOnes(?n)'
# A sort with no constructors whose value is its provider (`Additive`): a rule column and a
# `SortDomain` goal at it.
c column-at-a-sort-with-a-dictionary
c goal-at-a-sort-with-a-dictionary
# A typed rule over a type variable that requires `Additive`: the column is at the type, not at
# `Additive`.
c typed-rule-over-a-type-that-provides-additive
q typed-rule-over-a-type-that-provides-additive q14s 'viaInt(?c)'
q typed-rule-over-a-type-that-provides-additive q14s 'viaFloat(?c)'
# A `SortDomain` goal written at each kind of type that has no domain: the refusal names the kind.
if [ -z "${ANTHILL_PROBE_BARE_FIELD:-}" ]; then
  c no-domain-a-bare-field
  c no-domain-a-spec
  c no-domain-a-map
  c no-domain-a-type-constructor
  c no-domain-a-sort-that-declares-a-rule
  c no-domain-a-field-of-one
fi
