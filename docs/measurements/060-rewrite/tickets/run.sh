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
one op-first 'opFirst(?x)' -i "anthill.prelude.*"
one op-first 'opLast(?x)' -i "anthill.prelude.*"
one op-first 'opInRule(?x)' -i "anthill.prelude.*"
one no-clause 'p(true, ?y)' -i "anthill.prelude.*"
one no-clause 'q(?y)' -i "anthill.prelude.*"
one no-clause 'p(5, ?y)' -i "anthill.prelude.*"
one own-column 'r([1, 2])' -i "anthill.prelude.*"
one own-column 'r("junk")' -i "anthill.prelude.*"
one own-column 'callR()' -i "anthill.prelude.*"
one own-column 'rT([1, 2])' -i "anthill.prelude.*"
one own-column 'viaAlias()' -i "anthill.prelude.*"
one own-column 'viaAliasLate()' -i "anthill.prelude.*"
one own-column 'viaPart()' -i "anthill.prelude.*"
one check-or-narrow-none 'viaNothing(?r)' -i "anthill.prelude.*"
one check-or-narrow 'viaCheck(?r)' -i "anthill.prelude.*"
one check-or-narrow 'viaNarrow(?r)' -i "anthill.prelude.*"
one check-or-narrow 'viaCheckLate(?r)' -i "anthill.prelude.*"
one check-or-narrow 'viaNarrowLate(?r)' -i "anthill.prelude.*"
one check-or-narrow-param 'Fwd[Int64].goCheck(?t)' -i "anthill.prelude.*"
one check-or-narrow-param 'Fwd[String].goCheck(?t)' -i "anthill.prelude.*"
one check-or-narrow-param-narrow 'Fwd[Int64].goNarrow(?t)' -i "anthill.prelude.*"
one check-first 'viaCheckFirst(?r)' -i "anthill.prelude.*"
one check-first 'viaCheckFirstCall(?r)' -i "anthill.prelude.*"
one check-first 'viaNarrowFirst(?r)' -i "anthill.prelude.*"
one check-first 'viaNarrowFirstCall(?r)' -i "anthill.prelude.*"
one check-first 'got(?y)' -i "anthill.prelude.*"
one check-first 'narrow[Int64](5, ?y)' -i "anthill.prelude.*"
one check-first 'narrow[Int64]("junk", ?y)' -i "anthill.prelude.*"
one check-first 'narrow[String]("junk", ?y)' -i "anthill.prelude.*"
one check-first-colour 'colCheckFirst(?r)' -i "anthill.prelude.*"
one check-first-colour 'colCheckFirstCall(?r)' -i "anthill.prelude.*"
one check-first-colour 'colNarrowFirstCall(?r)' -i "anthill.prelude.*"
one narrow-untyped-first 'narrow2[Int64](5, ?y)' -i "anthill.prelude.*"
one narrow-untyped-first 'narrow2[Int64]("junk", ?y)' -i "anthill.prelude.*"
one narrow-untyped-first 'got2(?y)' -i "anthill.prelude.*"
one narrow-untyped-first 'via2(?r)' -i "anthill.prelude.*"
one narrow-untyped-first 'via2FirstCall(?r)' -i "anthill.prelude.*"
one narrow-untyped-first 'Fwd[Int64].goNarrow2(?t)' -i "anthill.prelude.*"
one narrow-untyped-first 'Fwd[String].goNarrow2(?t)' -i "anthill.prelude.*"
one way2-examples 'viaSrcNarrowed()' -i "anthill.prelude.*"
one way2-examples 'srcInts(?ints)' -i "anthill.prelude.*"
one way2-examples 'whichC(?v, ?y)' -i "anthill.prelude.*"
one way2-examples 'intsC(?v)' -i "anthill.prelude.*"
one way2-examples 'withRed(?c)' -i "anthill.prelude.*"
one way2-examples 'withRed(green)' -i "anthill.prelude.*"
one way2-examples 'withRed(red)' -i "anthill.prelude.*"
one sign-base 'viaNarrow(?r)' -i "anthill.prelude.*"
one sign-base 'testNarrow()' -i "anthill.prelude.*"
one sign-base 'anyInt(5)' -i "anthill.prelude.*"
one sign-base 'anyInt("a")' -i "anthill.prelude.*"
one sign-base 'two(5, ?: Int64)' -i "anthill.prelude.*"
one sign-base 'isInt(?x ?: Int64)' -i "anthill.prelude.*"
one sign-base 'src2(?x: Int64)' -i "anthill.prelude.*"
one sign-in-body 'viaSign(?r)' -i "anthill.prelude.*"
one anon-typed-in-body 'viaAnon()' -i "anthill.prelude.*"
one join-proven 'twice(5, ?z)' -i "anthill.prelude.*"
one join-proven 'viaDuo()' -i "anthill.prelude.*"
one join-proven 'firstOf(?a)' -i "anthill.prelude.*"
one field-pattern 'viaPattern()' -i "anthill.prelude.*"
one field-pattern 'isSq()' -i "anthill.prelude.*"
one field-pattern 'viaNarrowP()' -i "anthill.prelude.*"
one field-junk-fact 'bad(?x)' -i "anthill.prelude.*"
one field-junk-var 'mkBad(?x)' -i "anthill.prelude.*"
