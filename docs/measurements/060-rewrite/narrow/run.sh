#!/usr/bin/env bash
# 060 rewritten (docs/design/060-rewrite.md §2.24, 2026-12-20): shorter spellings of a written
# check, `SortDomain[List[Int64]].check(?l)`. Each program is the same four rules (`isInts`, `src`
# with two clauses, `via`, `got`); only the spelling of the check differs. A program the load
# refuses prints its first errors. The last lines are a typed variable in a QUERY.
#   run.sh <anthill CLI> > today.txt
set -u
cli="$1"
here="$(cd "$(dirname "$0")" && pwd)"
one() { # program, query, extra CLI arguments
  prog="$1"; query="$2"; shift 2
  printf -- "-- %s: %s:" "$prog" "$query"
  (cd "$here" && timeout 120 "$cli" query --max-steps 20000 -p "$prog.anthill" -i "m.*" "$@" "$query" 2>&1) \
    | grep -v "KEYPROBE\|^loaded\|^✓\|^$" | sed 's/^ */ /' | tr -d '\n' | cut -c1-700
  echo
}
for prog in a-long b-import c-syn c2-syn-req d-syn-typed e-syn-fixed f-goal-arg g-goal h-type-pred i-simp-fixed j-simp-param; do
  one "$prog" 'via()'
  one "$prog" 'got(?l)'
done
one a-long 'src(?l)'
one a-long 'src(?l: String)'
one a-long 'src(?l: List[Int64])' -i "anthill.prelude.*"
one a-long 'src(?l: Int64)' -i "anthill.prelude.*"
# What a query runs at a typed variable (k-query): the written check, the written fill, a typed
# rule head and a typed variable in the query, over one fact with three values.
for q in 'palette(?x)' 'palette(?x: Colour)' 'byCheck(?x)' 'byFill(?x)' 'byHead(?x)' \
         'anyOf(?c: Colour)' 'checkAlone(?x)' 'fillAlone(?x)' 'headAlone(?x)' \
         'anyOf(?c: Int64)' 'palette(?x: Int64)'; do
  one k-query "$q"
done
# Does the load use the body of a called rule (l-body-read), and the control with no check in it.
one l-body-read 'bad()'
one m-body-read-control 'bad()'
# A relation that routes to the check at any type, as a rule of a sort with a type parameter.
one n-sort-member 'via()'
one n-sort-member 'got(?l)'
