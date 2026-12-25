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
