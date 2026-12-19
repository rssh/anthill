#!/usr/bin/env bash
# 077 S3b, a clause's own type parameters (WI-20261127-V69PS; the older findings `d29`, `d54` and
# `spec/one` of docs/design/077-s3b-check-member.md). Each program is loaded by the CLI given as
# $1; a refused one prints its load errors once, and each `at…` rule of one that loads is asked.
# The `proof-*` and `check-*` programs came with the rule decided 2026-12-19 ("Refuse go2 too"): a
# value of some type reaches a column at a clause's type parameter only through a proof the clause
# writes. With it, `own-bracket`, `own-positional`, `own-relation`, `own-option` and `own-sort-rule`
# type the value's column at `B` in the head (`?x: B`), the proof; `own-guarded`, `own-negated`,
# `own-nocol` and `own-nocol-relation` write none, and are refused for it. `check-other-type`: a
# check at a parameter takes a value of it (the user's "A", 2026-12-19); its control, a check in a
# negation and one at a closed type, reads the value when the clause runs, as before.
# `check-unfixed`: a goal with no bracket that fixes nothing for the parameter a check reads is
# refused, as for the implicit read; its control, goals that fix it, and `Chk.isT(true)`, whose
# argument fixes the column the check narrows to `T`. `check-narrowed`: that column is read as a
# written bound (the user's "Refuse it too"), so a goal whose argument there is of some type
# fixes nothing, and is refused; its control, goals that fix `T`. Recorded on e262e1a28
# (before.txt) and on the step's tree (after.txt):
#   run.sh <anthill CLI> > before.txt
set -u
cli="$1"
here="$(cd "$(dirname "$0")" && pwd)"
for p in own-bracket own-positional own-relation own-option own-sort-rule own-guarded own-negated \
         own-nocol own-nocol-relation own-check sort-param-control \
         one-fact one-fact-column two-facts construction one-fact-own one-fact-own-relation \
         tested-twice tested-twice-column \
         proof-check proof-head proof-alias proof-negated proof-guard \
         check-beside-column check-larger check-recursion check-other-type check-other-type-control \
         check-unfixed check-unfixed-control check-narrowed check-narrowed-control; do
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
