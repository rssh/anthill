#!/bin/bash
# Stage S5 of WI-20261127-V69PS: the programs that the new text of the spec cites, and what the
# build answers. Usage: run.sh [ANTHILL_BINARY]
cd "$(dirname "$0")" || exit 1
A="${1:-../../../../rustland/target/debug/anthill}"
c() { echo "check $1"; out=$(timeout 300 "$A" check "$1.anthill" 2>&1 | grep -v '^✓\|^loaded\|^summary'); if [ -z "$out" ]; then echo "    loads"; else echo "$out" | sed 's/^/    /'; fi; }
q() { echo "$1: $3"; timeout 300 "$A" query -p "$1.anthill" -i "$2.*" --max-results "${4:-4}" "$2.$3" 2>&1 | sed 's/^/    /'; }
c primitive-domains
q primitive-domains s5p1 'b(?x)'
q primitive-domains s5p1 'n(?x)'
q primitive-domains s5p1 'n(3)'
q primitive-domains s5p1 'bs(?l)' 6
q primitive-domains s5p1 'isI(3)'
q primitive-domains s5p1 'isI("a")'
q primitive-domains s5p1 'isI(?x)'
c made-and-written
q made-and-written s5p2 'made(?x)' 6
q made-and-written s5p2 'written(?x)' 6
q made-and-written s5p2 'mb(?x)' 4
q made-and-written s5p2 'wb(?x)' 4
q made-and-written s5p2 'ls(?l)' 6
q made-and-written s5p2 'chkM(mnode(l: mleaf, x: b))'
q made-and-written s5p2 'chkW(wnode(l: wleaf, x: b))'
q made-and-written s5p2 'chkM(mnode(l: ?y, x: b))'
q made-and-written s5p2 'chkW(wnode(l: ?y, x: b))'
q made-and-written s5p2 'chkM(wleaf)'
q made-and-written s5p2 'chkW(mleaf)'
c goal-with-a-known-variable
q goal-with-a-known-variable s5p3 'outer(?x)' 6
q goal-with-a-known-variable s5p3 'colours(?x)'
q goal-with-a-known-variable s5p3 'isColour(red)'
c goal-with-an-unknown-variable
c goal-in-a-rule-with-a-written-requirement
q goal-in-a-rule-with-a-written-requirement s5p3r 'viaPairs(?i)' 6
c goal-at-the-variable-in-a-rule-with-a-written-requirement
q goal-at-the-variable-in-a-rule-with-a-written-requirement s5p3v 'viaValues(?x)'
c bracket-before-a-relation
q bracket-before-a-relation s5x 'viaWrap(?x)'
c bracket-before-a-rule-of-a-spec
q bracket-before-a-rule-of-a-spec s5y 'viaPick(?x)'
c rule-of-a-spec-no-provider
c rule-of-a-spec-no-brackets
c rule-of-a-spec-under-a-requirement
q rule-of-a-spec-under-a-requirement s5r 'viaOf(?x)'
c rule-of-a-spec-under-a-requirement-with-brackets
c sortdomain-goal-under-a-requirement-no-brackets
q sortdomain-goal-under-a-requirement-no-brackets s5w 'viaValues(?x)'
c rule-with-no-clause-in-a-sort-with-constructors
c goal-at-the-parameter-of-the-sort
q goal-at-the-parameter-of-the-sort s5k 'viaT(?n)'
c goal-at-a-type-with-the-parameter-of-the-sort-inside
c fill-goal-at-the-parameter-of-the-sort
c check-goal-no-brackets-under-a-requirement
q check-goal-no-brackets-under-a-requirement s5b 'viaE(?n)'
c check-goal-with-brackets-under-a-requirement
c check-goal-with-a-known-variable
q check-goal-with-a-known-variable s5h 'isOuter(?n)'
c sortdomain-goal-no-requirement-no-brackets
q sortdomain-goal-no-requirement-no-brackets s5q 'viaValues(?x)'
c typed-columns-through-two-rules
q typed-columns-through-two-rules s5t 'boolPairs(?p)' 6
c sortdomain-block-condition-at-the-parameter
q sortdomain-block-condition-at-the-parameter s5c1 'anyOB(?x)' 6
c sortdomain-block-condition-at-a-type-with-the-parameter-inside
c block-of-another-spec-condition-at-the-parameter
q block-of-another-spec-condition-at-the-parameter s5c3 'viaPick(?x)' 6
c block-of-another-spec-condition-at-a-type-with-the-parameter-inside
q block-of-another-spec-condition-at-a-type-with-the-parameter-inside s5c4 'viaPick(?x)' 6
c order-of-the-rules-of-a-fill
q order-of-the-rules-of-a-fill s5o 'ord(?x)' 4
q order-of-the-rules-of-a-fill s5o 'anyWHue(?h)' 4
q order-of-the-rules-of-a-fill s5o 'anyMShape(?s)' 5
q order-of-the-rules-of-a-fill s5o 'anyWShape(?s)' 5
q order-of-the-rules-of-a-fill s5o 'anyVShape(?s)' 5
c sort-level-requirement-with-a-block-of-another-spec
q sort-level-requirement-with-a-block-of-another-spec s5s1 'viaPick(?x)'
c sort-level-requirement-with-a-sortdomain-block
q sort-level-requirement-with-a-sortdomain-block s5s2 'anyLB(?x)'
c sort-level-requirement-with-a-sortdomain-block-goal-at-the-parameter
q sort-level-requirement-with-a-sortdomain-block-goal-at-the-parameter s5s3 'anyLB(?x)'
c sort-level-requirement-with-a-sortdomain-line
q sort-level-requirement-with-a-sortdomain-line s5s4 'anyLB(?x)'
c sort-level-requirement-and-no-sortdomain-written
q sort-level-requirement-and-no-sortdomain-written s5s5 'anyLB(?x)'
c sort-level-requirement-with-a-sortdomain-block-that-writes-the-condition
q sort-level-requirement-with-a-sortdomain-block-that-writes-the-condition s5s6 'anyLB(?x)'
c fill-that-gives-its-value-in-the-body
q fill-that-gives-its-value-in-the-body s5z 'anyHTree(?t)' 5
q fill-that-gives-its-value-in-the-body s5z 'anyBTree(?t)' 5
c order-of-values-by-size
q order-of-values-by-size s5v 'anyColour(?c)' 5
q order-of-values-by-size s5v 'anyLetters(?l)' 7
q order-of-values-by-size s5v 'anyTree(?t)' 4
q order-of-values-by-size s5v 'twoTrees(?t, ?u)' 6
q order-of-values-by-size s5v 'tupleOfTrees(?p)' 6
q order-of-values-by-size s5v 'listOfTrees([?x, ?y])' 6
q order-of-values-by-size s5v 'anyMix(?m)' 14
q order-of-values-by-size s5v 'firstTree(?t)' 4
c fill-that-gives-no-value
q fill-that-gives-no-value s5w 'anyInt(?x)'
q fill-that-gives-no-value s5w 'anyString(?s)'
q fill-that-gives-no-value s5w 'anyToken(?t)'
q fill-that-gives-no-value s5w 'anyTagged(?v)'
q fill-that-gives-no-value s5w 'intLater(?x)'
q fill-that-gives-no-value s5w 'taggedLater(?v)'
c domain-written-as-a-rule-named-domain
q domain-written-as-a-rule-named-domain s5old 'anyH(?x)' 6
c kernel-goal-written-by-a-program
c column-written-with-a-type-constructor
q column-written-with-a-type-constructor s5tc 'colC(?r)' 6
q column-written-with-a-type-constructor s5tc 'colT(?r)' 6
q column-written-with-a-type-constructor s5tc 'viaC(?n)'
