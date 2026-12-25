#!/usr/bin/env bash
# The least --max-steps at which a query answers with no "stopped" note, found by halving.
# Usage: steps.sh <program without .anthill> <rule> <n> [<second argument>]
# The first argument is the list [1, …, n]. The second is ?out, or what is given: a rule with
# no types is asked with '?out: List[Int64]', because today's load refuses the query otherwise
# ("the type of copyU's column _2 is left open at this goal").
set -u
here="$(cd "$(dirname "$0")" && pwd)"
cli="$here/../../../rustland/target/debug/anthill"
prog="$1"; rule="$2"; n="$3"; second="${4:-?out}"
list="[$(seq -s ', ' 1 "$n")]"
query="$rule($list, $second)"
whole() {  # does the query answer, with the search whole, at this many steps?
  out="$(cd "$here" && timeout 300 "$cli" query --max-steps "$1" --max-depth 100000 \
          -p "$prog.anthill" -i "m.*" -i "anthill.prelude.*" "$query" 2>&1)"
  echo "$out" | grep -q "solution(s)" && ! echo "$out" | grep -qi "stopped\|truncated\|UNDECIDED\|INCOMPLETE\|error"
}
lo=1; hi=64
until whole "$hi"; do lo="$hi"; hi=$((hi * 2)); [ "$hi" -gt 4000000 ] && { echo "$rule n=$n: no answer under 4 000 000 steps"; exit 1; }; done
while [ $((hi - lo)) -gt 1 ]; do mid=$(((lo + hi) / 2)); if whole "$mid"; then hi="$mid"; else lo="$mid"; fi; done
echo "$rule n=$n: $hi steps"
