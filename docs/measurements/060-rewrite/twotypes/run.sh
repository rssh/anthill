#!/usr/bin/env bash
# 060 rewritten (docs/design/060-rewrite.md §2.25, 2026-12-21): one variable checked at two types
# (a, b, c), and a `narrow` relation that gives the checked value to a second, typed variable
# (d, e, f). A program the load refuses prints its first errors.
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
for prog in a-two-clauses b-or c-in-a-row d-narrow-unify e-narrow-req f-narrow-bracket; do
  for q in 'r(5)' 'r("a")' 'r(true)' 'viaSeed(?x)'; do one "$prog" "$q"; done
done
for prog in d-narrow-unify e-narrow-req f-narrow-bracket; do
  one "$prog" 'got(?n)'
done
for q in 'via()' 'got(?m)' 'viaE()' 'gotE(?m)' 'gotS(?m)'; do one g-narrow-built-type "$q"; done
one h-anon-typed 'hasInt()'
one h-anon-typed 'anyInt(5)'
for q in 'stuff(?v)' 'gotWritten(?p)' 'gotIS(?p)' 'gotSI(?p)' 'gotII(?p)' 'gotDeep(?p)' 'gotSame(?p)' 'viaIS()'; do one i-narrow-pair "$q"; done
