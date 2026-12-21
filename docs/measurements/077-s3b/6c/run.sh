#!/usr/bin/env bash
# 077 S3b.6c (WI-20261127-V69PS; docs/design/077-s3b-check-member.md, step 6c of the plan): a
# value the host makes (a map, a cell, a set kept in a map) and a value at an interface type (`Set`,
# `Stream`) at a typed column, a written `SortDomain` check at a map's type, and a fact that holds a
# function value looked up at its function type: written in the goal (fn-fact, fn-params,
# fn-nested), named by a type parameter when the goal runs (fn-runtime), and a generic operation or
# a lambda held (fn-generic); with tuple-runtime, a goal at a tuple type a type parameter names.
# Two older refusals met on the way, unchanged: a sort rule's goal over facts at the sort's
# parameter under the `SortDomain` guard its refusal asks for (fn-sort-guard), and a column at a
# function type whose row names its own parameter (fn-row-param).
# Each program is loaded by the CLI given as $1; a refused one prints its load errors once, and
# each `at…` rule of one that loads is asked.
#   run.sh <anthill CLI> > before.txt
set -u
cli="$1"
here="$(cd "$(dirname "$0")" && pwd)"
for p in map-column map-check hashset-column set-column stream-column cell-column fn-fact fn-params fn-runtime fn-nested fn-generic tuple-runtime fn-sort-guard fn-row-param; do
  echo "== $p"
  queries=$(grep -o "rule at[A-Za-z]*(?t)" "$here/$p.anthill" | sed 's/rule //; s/(?t)//')
  first=$(echo "$queries" | head -1)
  errors=$(cd "$here" && "$cli" query -p "$p.anthill" -i "m.*" "$first(?t)" 2>&1 | grep "^error")
  if [ -n "$errors" ]; then
    echo "$errors" | sed "s|^error: $p.anthill:|  refused at |"
    continue
  fi
  for q in $queries; do
    printf -- "-- %s(?t):" "$q"
    (cd "$here" && "$cli" query -p "$p.anthill" -i "m.*" "$q(?t)" 2>&1) \
      | grep -v "^loaded\|^✓\|^$" | sed 's/^ */ /' | tr -d '\n'
    echo
  done
done
