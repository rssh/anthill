#!/bin/bash
# 060 rewrite, design file §2.20: nine one-rule programs over `OddInt`, a sort with no constructors
# whose domain is written by hand over `Int64`. Prints one line per query. Run from this directory:
#   ./run.sh > today.txt
BIN=${ANTHILL_BIN:-../../../../rustland/target/debug/anthill}
run() { f="$1"; q="$2"; printf -- "-- oddint/%s: %s: " "$f" "$q"; timeout 60 "$BIN" query --max-steps 20000 -p "$f.anthill" -i "m.*" "$q" 2>&1 | grep -v "KEYPROBE\|^loaded\|^✓\|^$" | sed 's/^ */ /' | tr -d '\n'; echo; echo; }
run a-check 'chk3()'; run a-check 'chk4()'; run a-check 'isOdd(?n)'
run b-from-fact 'oddSeeds(?n)'; run c-literal 'lit3()'; run d-up 'up(?n, ?m)'; run e-check-then-typed 'viaCheck(?n)'
run f-req-from-fact 'oddSeeds(?n)'; run g-req-literal 'lit3()'; run h-req-up 'up(?n, ?m)'; run i-req-check-then-typed 'viaCheck(?n)'
