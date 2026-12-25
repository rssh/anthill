#!/usr/bin/env bash
# The least --max-steps at which a query answers with the search whole, found by halving.
# Usage: steps-q.sh <program without .anthill> '<query>'
set -u
here="$(cd "$(dirname "$0")" && pwd)"
cli="$here/../../../rustland/target/debug/anthill"
prog="$1"; query="$2"
whole() {
  out="$(cd "$here" && timeout 300 "$cli" query --max-steps "$1" --max-depth 100000 \
          -p "$prog.anthill" -i "m.*" -i "anthill.prelude.*" "$query" 2>&1)"
  echo "$out" | grep -q "solution(s)\|no solutions" && ! echo "$out" | grep -qi "stopped\|truncated\|UNDECIDED\|INCOMPLETE\|error"
}
lo=0; hi=8
until whole "$hi"; do lo="$hi"; hi=$((hi * 2)); [ "$hi" -gt 4000000 ] && { echo "$query: no answer under 4 000 000 steps"; exit 1; }; done
while [ $((hi - lo)) -gt 1 ]; do mid=$(((lo + hi) / 2)); if whole "$mid"; then hi="$mid"; else lo="$mid"; fi; done
echo "$query: $hi steps"
