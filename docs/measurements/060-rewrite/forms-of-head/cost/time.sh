#!/usr/bin/env bash
# 060 rewritten, §2.9: the time of the lookups in each form (gen.py). For each program: the loop
# alone (`base`), the loop with one lookup in each round (`probe`), and the difference, which is
# the lookups. Each time is the least of three runs, in seconds; it includes the load.
#   time.sh <anthill CLI> <directory of generated programs> ["<forms>"] > times.txt
set -u
cli="$1"; dir="$2"
TIMEFORMAT=%R
run() {  # program, query -> "seconds answers"
  local best="" n=""
  for _ in 1 2 3; do
    local out t
    out=$( { time "$cli" query --max-results 0 --max-steps 1000000000 -p "$dir/$1" -i "m.*" "$2" 2>&1 | tail -1; } 2>&1 )
    t=$(printf '%s\n' "$out" | tail -1)
    n=$(printf '%s\n' "$out" | head -1 | tr -d ' ')
    if [ -z "$best" ] || awk "BEGIN{exit !($t < $best)}"; then best="$t"; fi
  done
  echo "$best $n"
}
printf '%-12s %-22s %8s %8s %8s  %s\n' shape form base probe lookups answers
for shape in many-types some-types two-types; do
  for form in ${3:-key-first typed-head-rel-first typed-arg-type-first typed-head typed-arg named-arg}; do
    read -r b _ <<<"$(run "$shape.$form.anthill" 'base(?k, ?r)')"
    read -r p n <<<"$(run "$shape.$form.anthill" 'probe(?k, ?r, ?a)')"
    d=$(awk "BEGIN{printf \"%.3f\", $p - $b}")
    printf '%-12s %-22s %8s %8s %8s  %s\n' "$shape" "$form" "$b" "$p" "$d" "$n"
  done
done
