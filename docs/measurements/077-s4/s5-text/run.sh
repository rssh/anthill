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
