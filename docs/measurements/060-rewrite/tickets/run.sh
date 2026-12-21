#!/usr/bin/env bash
# Ticket review of 2026-12-21 (docs/design/060-068-ticket-review.md): the first rows of three open
# tickets, on today's build. A program the load refuses prints its first errors.
#   run.sh <anthill CLI> > today.txt
set -u
cli="$1"
here="$(cd "$(dirname "$0")" && pwd)"
one() { prog="$1"; query="$2"; shift 2
  printf -- "-- %s: %s:" "$prog" "$query"
  (cd "$here" && timeout 120 "$cli" query --max-steps 20000 -p "$prog.anthill" -i "m.*" "$@" "$query" 2>&1) \
    | grep -v "KEYPROBE\|^loaded\|^✓\|^$" | sed 's/^ */ /' | tr -d '\n' | cut -c1-600
  echo
}
one jta3e 'passThrough(?x)'
one jta3e 'viaCall(?x)'
one jta3e 'viaGoal()'
one mp9c8 'u(box(v: 4), ?x)'
one mp9c8 'fx(box(v: 4), ?x)'
one mp9c8 'typed(box(v: 4), ?x)'
one bgpxb 'twin()'
one bgpxb 'allBase(narrow(k: 3))'
one bgpxb 'control()'
one jta3e2 'arith(?x)'
one jta3e3 'viaOp() = ?r'
one jta3e4 'dataSlot()'
one jta3e4 'dataSlotOk()'
one late 'src(?y)'
one late 'early(?x)'
one late 'late(?x)'
one late-rule 'earlyRule(?y)'
one late-rule 'lateRule(?y)'
one late-checked 'checkedEarly(?x)'
one late-checked 'checkedLate(?x)'
one bgpxb2 'lit()'
one late-then 'lateThen(?x)'
one late-fill 'lateFill(?x)'
one late-fill-only 'lateFillOnly(?y)'
one late-fill-only 'earlyFillOnly(?y)'
one hbmrb-holder 't1()'
one hbmrb 'tf()'
one wake 'addFirst(?x)'
one wake 'checkFirst(?x)'
one wake 'srcFirst(?x)'
one wake-control 'noCheck(?x)'
one wake2 'checkSrcAdd(?x)'
one wake2 'checkSrcLen(?x)' -i "anthill.prelude.*"
one wake2 'srcCheckLen(?x)' -i "anthill.prelude.*"
one wake2 'lenCheckSrc(?x)' -i "anthill.prelude.*"
one wake3 'viaUseLen(?x)' -i "anthill.prelude.*"
one wake4 'viaD(?x)' -i "anthill.prelude.*"
one wake5-own 'opThenOwnT(?x)' -i "anthill.prelude.*"
one wake5-own 'ownTThenOp(?x)' -i "anthill.prelude.*"
one wake5-own-d 'opThenOwnD(?x)' -i "anthill.prelude.*"
one wake5-own-d 'ownDThenOp(?x)' -i "anthill.prelude.*"
one wake5-narrow 'opSrcNarrow(?x)' -i "anthill.prelude.*"
one wake5-narrow 'opNarrowSrc(?x)' -i "anthill.prelude.*"
one wake5-narrow 'narrowOpSrc(?x)' -i "anthill.prelude.*"
one wake5-narrow 'srcNarrowOp(?x)' -i "anthill.prelude.*"
one wake5-narrow-d 'opSrcNarrowD(?x)' -i "anthill.prelude.*"
one wake5-narrow-d 'opNarrowSrcD(?x)' -i "anthill.prelude.*"
one wake5-narrow-d 'srcNarrowOpD(?x)' -i "anthill.prelude.*"
one wake6 'viaUseInt(?x)' -i "anthill.prelude.*"
one wake6 'viaUseLenOwn(?x)' -i "anthill.prelude.*"
one wake6-d 'viaUseIntD(?x)' -i "anthill.prelude.*"
one wake6-d-list 'viaUseLenOwnD(?x)' -i "anthill.prelude.*"
one wake7 'opThenOwnI(?x)' -i "anthill.prelude.*"
one wake7 'ownIThenOp(?x)' -i "anthill.prelude.*"
one wake7 'viaUseInt(?x)' -i "anthill.prelude.*"
one wake7-d 'viaUseIntD(?x)' -i "anthill.prelude.*"
one wake7-n 'viaUseIntN(?x)' -i "anthill.prelude.*"
one wake8 'viaUseInt(?x)' -i "anthill.prelude.*"
one wake8-d 'viaUseInt(?x)' -i "anthill.prelude.*"
one wake8-n 'viaUseInt(?x)' -i "anthill.prelude.*"
one wake8-l 'viaUseInt(?x)' -i "anthill.prelude.*"
one wake8-l-n 'viaUseInt(?x)' -i "anthill.prelude.*"
one own-after29 'own(?n, ?x)' -i "anthill.prelude.*"
one own-after29 'ownLate(?n, ?x)' -i "anthill.prelude.*"
one own-after29 'viaOwn(?x)' -i "anthill.prelude.*"
one own-after29 'own(5, ?x)' -i "anthill.prelude.*"
one own-list-after30 'own(?l)' -i "anthill.prelude.*"
one own-list-after30 'ownLate(?l)' -i "anthill.prelude.*"
