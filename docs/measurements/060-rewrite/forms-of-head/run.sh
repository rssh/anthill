#!/usr/bin/env bash
# 060 rewritten, §2.9 (docs/design/060-rewrite.md, 2026-12-20): a typed head written by hand as an
# untyped term, in each spelling the design weighs, beside the same clauses with no type at all.
#   run.sh <anthill CLI> [one program] > today.txt
set -u
cli="$1"
here="$(cd "$(dirname "$0")" && pwd)"
while IFS='|' read -r prog query; do
  [ -z "$prog" ] && continue
  [ -n "${2:-}" ] && [ "$prog" != "$2" ] && continue
  printf -- "-- %s: %s:" "$prog" "$query"
  (cd "$here" && timeout 120 "$cli" query --max-steps 20000 -p "$prog.anthill" -i "m.*" "$query" 2>&1) \
    | grep -v "KEYPROBE\|^loaded\|^✓\|^$" | sed 's/^ */ /' | tr -d '\n' | cut -c1-600
  echo
done <<'QUERIES'
control|q(?y)
control|qs(?y)
control|viaN(5, ?y)
control|viaN(?n, ?y)
control|which(?v, ?y)
key-first|q(?y)
key-first|qs(?y)
key-first|viaN(5, ?y)
key-first|viaN(?n, ?y)
key-first|which(?v, ?y)
key-first|which2(?v, ?y)
named-arg|q(?y)
named-arg|qs(?y)
named-arg|viaN(5, ?y)
named-arg|viaN(?n, ?y)
named-arg|which(?v, ?y)
named-arg-name|q(?y)
named-arg-mixed|q(?y)
named-arg-bare|bare(?y)
wrapper|q(?y)
wrapper|qs(?y)
wrapper|viaN(5, ?y)
wrapper|viaN(?n, ?y)
wrapper|which(?v, ?y)
typed-head|q(?y)
typed-head|qs(?y)
typed-head|viaN(5, ?y)
typed-head|viaN(?n, ?y)
typed-head|which(?v, ?y)
typed-head-args|q(?y)
typed-head-args|qs(?y)
typed-head-args|viaN(5, ?y)
typed-head-args|viaN(?n, ?y)
typed-head-args|which(?v, ?y)
typed-head-args|checkedInt(?v, ?y)
typed-head-args|checkedStr(?v, ?y)
typed-head-args|uInt(?y)
typed-head-args|uStr(?y)
typed-head-args|uOpen(?v, ?y)
typed-head-args|mInt(?y)
typed-head-args|mStr(?y)
typed-head-args|whichT(?v, ?y)
open-type|ints(?l)
open-type|strs(?l)
open-type|vals(?l)
QUERIES
