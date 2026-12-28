#!/bin/bash
# Each program of this directory on one build: "loads" or its first load error, and for a
# program that loads, what each of its operations with no parameter gives.
# Usage, from the repository root: run.sh <the anthill program to run>
# Eight programs run at a time; the lines are printed in the order of the file names.
D=docs/measurements/sortdomain-carrier
A=${1:?give the anthill program to run as the first argument}
T=$(mktemp -d)
one() {
  f=$1; p=$(basename "$f" .anthill); ns=${p%%-*}
  r=$("$A" check "$f" 2>&1 | grep -v '^✓\|^loaded\|^summary\|^warning\|^$' \
        | sed -E 's|^error: [^ ]*\.anthill:[0-9]+:[0-9]+: ||; s|^error: ||' | cut -c1-300 | head -1)
  echo "$p: ${r:-loads}"
  [ -n "$r" ] && return
  for q in $(grep -o '^  operation [a-zA-Z0-9]*() ' "$f" | awk '{print $2}' | tr -d '()'); do
    v=$("$A" query -p "$f" -i "$ns.*" --max-results 3 "?r <=> $ns.$q()" 2>&1 | grep '?r = ' | sed 's/^ *//')
    echo "    $q(): ${v:-no answer}"
  done
}
export -f one; export A
ls "$D"/*.anthill | xargs -P 8 -I{} bash -c 'one "$1" > "$2/$(basename "$1").out"' _ {} "$T"
cat "$T"/*.out
rm -r "$T"
