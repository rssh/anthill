#!/usr/bin/env bash
# The answers of part.anthill and cut.anthill (docs/design/077-review-after-060.md, 3.2 and 3.3),
# the two counts of seed.anthill (3.4), and the answers of differ.anthill (section 5).
# The list counts are run.sh and run2.sh.
cd "$(dirname "$0")"
cli=../../../rustland/target/debug/anthill
ask() {  # ask <program file> <query>
  echo "--- $2"
  timeout 120 "$cli" query --max-steps 100000 -p "$1" -i "m.*" -i "anthill.prelude.*" "$2" 2>&1
}
{ for q in 'viaPart(?b, ?n)' 'viaNoPart(?n)' 'viaOtherColumn(?b, ?n)' 'viaPartFirst(?b, ?n)' \
           'viaPartTested(?b, ?n)' 'ownT(?r)' 'ownTested(?r)' 'ownTested([2, 3])'; do
    ask part.anthill "$q"; done; } > part-today.txt
{ for q in 'm.pair(?l)' 'firstPair(?l)' 'allPairs(?l)'; do ask cut.anthill "$q"; done; } > cut-today.txt
{ ./steps-q.sh seed 'seedInt(77)'; ./steps-q.sh seed 'seedTested(77)'; } > today3.txt
{ for q in 'ownT(?r)' 'two(?r)'; do ask differ.anthill "$q"; done; } > differ-today.txt
{ for q in 'anyBool(?b)' 'allBool(?b)' 'firstBool(?b)' 'cutThenBool(?b)' 'cutOnly(?b)'; do ask cut-bool.anthill "$q"; done; } > cut-bool-today.txt
{ for q in 'both(?l)' 'existsOne()' 'viaNew(?r)'; do ask fill-once.anthill "$q"; done; } > fill-once-today.txt
{ for q in 'anyBools([true, ?c])' 'twoCells(?l)' 'srcOpen(?r)' 'ownOpen(?l)'; do ask fill-nowalk.anthill "$q"; done; } > fill-nowalk-today.txt
{ for q in 'existsTrue()' 'existsOne()'; do ask fill-finite.anthill "$q"; done; } > fill-finite-today.txt
{ for q in 'existsNone()' 'bothNone(?l)' 'lenIsOne(?l)'; do ask fill-endless.anthill "$q"; done; } > fill-endless-today.txt
{ for q in 'SortDomain[Colour].fill(?x)' 'firstWritten(?c)' 'firstColour(?c)' 'notRed(?c)' 'notRedAfter(?c)' 'existsNotRed()' 'existsNotFirst()' 'noRed()'; do echo "--- $q"; timeout 120 "$cli" query --max-steps 100000 -p fill-scope.anthill -i "m.*" -i "anthill.prelude.*" -i "anthill.reflect.*" "$q" 2>&1; done; } > fill-scope-today.txt
{ echo "--- wrap(?l)   (four answers asked)"; timeout 120 "$cli" query --max-results 4 --max-steps 100000 -p fill-up.anthill -i "m.*" -i "anthill.prelude.*" 'wrap(?l)' 2>&1; for q in 'wrapOne(?l)' 'existsWrapOne()' 'wrapOneB(?l)' 'wrapOneC(?l)'; do ask fill-up.anthill "$q"; done; } > fill-up-today.txt
{ for q in 'hasBool()' 'hasList()'; do ask fill-local.anthill "$q"; done; } > fill-local-today.txt
{ for q in 'noRedW()' 'existsOneW()' 'existsNoneW()' 'qBoth(?l)' 'qWrapOneA(?l)' 'qWrapOneB(?l)' 'qWrapOneC(?l)' 'inlineC(?l)'; do echo "--- $q"; timeout 120 "$cli" query --max-steps 100000 -p fill-byhand.anthill -i "m.*" -i "anthill.prelude.*" -i "anthill.reflect.*" "$q" 2>&1; done; echo "--- qAnyList(?l)   (three answers asked)"; timeout 120 "$cli" query --max-results 3 --max-steps 100000 -p fill-byhand.anthill -i "m.*" -i "anthill.prelude.*" -i "anthill.reflect.*" 'qAnyList(?l)' 2>&1; echo "--- stored: wrapCW"; "$cli" query --mode functor -p fill-byhand.anthill -i "m.*" -i "anthill.prelude.*" -i "anthill.reflect.*" 'wrapCW' 2>&1; } > fill-byhand-today.txt
{ for q in 'allRed([red, red])' 'allRed([red, green])' 'allRed(nil)' 'someRed([green, red])' 'someRed([green, blue])'; do ask forall.anthill "$q"; done; echo "--- allRed(?l)   (four answers asked)"; timeout 120 "$cli" query --max-results 4 --max-steps 100000 -p forall.anthill -i "m.*" -i "anthill.prelude.*" 'allRed(?l)' 2>&1; echo "--- forall-leak.anthill: leak([red], ?y)"; timeout 120 "$cli" query --max-steps 100000 -p forall-leak.anthill -i "m.*" -i "anthill.prelude.*" 'leak([red], ?y)' 2>&1; } > forall-today.txt
{ for q in 'allSame([red, red])' 'allSame([red, green])' 'allAny([red, green])' 'allAnyW([red, green])' 'orEndW()' 'orSideW()' 'openList()' 'openListW()' '(forall ?x in [red, ?z]: anyColU(?x))' '(forall ?x in [red, ?z]: colour(?x))' '(forall ?x in ?l: anyColU(?x))' 'qOpenAny(?z)' 'oneOrTrue()' 'twoClausesW()'; do echo "--- $q"; timeout 120 "$cli" query --max-steps 100000 -p forall-shared.anthill -i "m.*" -i "anthill.prelude.*" -i "anthill.reflect.*" "$q" 2>&1; done; } > forall-shared-today.txt
{ for q in 'srcOpenU(?r)' 'ownOpenNoFill(?l)' 'ownOpenW(?l)' 'ownOpenThenW(?l)'; do echo "--- $q"; timeout 120 "$cli" query --max-steps 100000 -p open-part.anthill -i "m.*" -i "anthill.prelude.*" -i "anthill.reflect.*" "$q" 2>&1; done; for f in ownOpenNoFill ownOpenW; do echo "--- stored: $f"; "$cli" query --mode functor -p open-part.anthill -i "m.*" -i "anthill.prelude.*" -i "anthill.reflect.*" "$f" 2>&1; done; } > open-part-today.txt
{ for f in own-written own-way2 own-way1; do for q in 'ownOpen(?l)' 'ownOpen([true, false])'; do echo "--- $f.anthill: $q"; timeout 120 "$cli" query --max-steps 100000 -p $f.anthill -i "m.*" -i "anthill.prelude.*" -i "anthill.reflect.*" "$q" 2>&1; done; echo "--- $f.anthill, stored: ownOpen"; "$cli" query --mode functor -p $f.anthill -i "m.*" -i "anthill.prelude.*" -i "anthill.reflect.*" 'ownOpen' 2>&1; done; } > own-today.txt
{ for q in 'ownOpen(?l)' 'ownOpen3(?l)' 'ownOpenThen(?l)' 'ownOpen([true, false])'; do echo "--- $q"; timeout 120 "$cli" query --max-steps 100000 -p own-way1-walk.anthill -i "m.*" -i "anthill.prelude.*" -i "anthill.reflect.*" "$q" 2>&1; done; echo "--- stored: ownOpen"; "$cli" query --mode functor -p own-way1-walk.anthill -i "m.*" -i "anthill.prelude.*" -i "anthill.reflect.*" 'ownOpen' 2>&1; } > own-way1-walk-today.txt
# the first two goals have answers without end: six of each are shown
{ for q in 'lenNew(?n)' 'lenHead(?l, ?n)' 'lenHead([true], ?n)' 'outer(?x)'; do echo "--- $q"; timeout 120 "$cli" query --max-results 6 --max-steps 20000 -p fill-order.anthill -i "m.*" -i "anthill.prelude.*" "$q" 2>&1; done; } > fill-order-today.txt
{ for q in 'colour(?c)' 'pass(?c)' 'isRed(?c)' 'hasRed()'; do echo "--- written: $q"; timeout 120 "$cli" query --max-steps 100000 -p rule-item1-written.anthill -i "m.*" -i "anthill.prelude.*" "$q" 2>&1; done; for q in 'qColour(?c)' 'qPass(?c)' 'qIsRed(?c)' 'hasRedT()' 'colourT(?c)'; do echo "--- translated by hand: $q"; timeout 120 "$cli" query --max-steps 100000 -p rule-item1.anthill -i "m.*" -i "anthill.prelude.*" -i "anthill.reflect.*" "$q" 2>&1; done; } > rule-item1-today.txt
