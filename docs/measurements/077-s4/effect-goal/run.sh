#!/usr/bin/env bash
# 077 stage S4, Question 12 of docs/design/077-s4-plan.md: a `SortDomain` goal at a function type
# that performs an effect, and the user's rule for it (a rule body is refused where it CALLS a
# function that performs an effect, and not where it gives one to another rule). The programs of
# this folder on one build. Usage, from the repo root:
#   docs/measurements/077-s4/effect-goal/run.sh [ANTHILL_BINARY]
set -u
A=${1:-rustland/target/debug/anthill}
D=$(dirname "$0")
c() { printf 'check %s\n' "$1"; out=$(timeout 300 "$A" check "$D/$1.anthill" 2>&1 | grep -v '^✓\|^loaded\|^summary' | sed "s|$D/||g"); printf '%s\n' "${out:-loads}" | sed 's/^/    /' | cut -c1-900; }
q() { f=$1; ns=$2; g=$3; printf '%s: %s\n' "$f" "$g"; timeout 300 "$A" query -p "$D/$f.anthill" -i "$ns.*" --max-results 4 "$ns.$g" 2>&1 | sed "s|$D/||g" | sed 's/^/    /' | head -6 | cut -c1-600; }
h() { printf '\n## %s\n' "$1"; }

h "A. The question: the goal written by the compiler, and by a program"
c compiler-writes-the-goal
q compiler-writes-the-goal s5e 'anyMBox(?b)'
c program-writes-the-goal

h "B. A function that is given to a rule, and that no rule calls"
c handed-and-not-called
c function-that-a-rule-gives-back
c rule-with-a-type-parameter
c rule-with-a-type-parameter-written

h "C. A rule body that calls a function"
c typed-rule-calls-its-function-through-an-operation
c untyped-rule-calls-through-an-operation
q untyped-rule-calls-through-an-operation eg16 'usePureVia(?r)'
c untyped-rule-calls-through-an-operation-with-an-effect
c rule-with-an-effect-parameter-calls-its-function
c operation-calls-a-function-and-declares-no-effect

h "D. A call written ?f(...) in a rule body"
c typed-rule-calls-its-function
c untyped-rule-calls-its-argument
q untyped-rule-calls-its-argument eg10 'usePure(?r)'
c untyped-rule-calls-its-argument-with-an-effect
c rule-calls-its-function-with-an-argument
q rule-calls-its-function-with-an-argument eg21 'useId(?r)'
c rule-calls-a-value-of-a-type-parameter
c operation-calls-a-value-of-a-type-parameter

h "E. A function at a typed column"
c function-with-an-effect-at-a-column-without-one
c function-from-an-untyped-place
q function-from-an-untyped-place eg17 'pureOnes(?n)'

h "F. A domain block that tries to call its element"
c block-applies-its-element
c block-passes-its-element-on
c block-calls-its-element
q block-calls-its-element eg5 'run(?n)'
