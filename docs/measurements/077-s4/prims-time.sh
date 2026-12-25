#!/usr/bin/env bash
# Proposal 077 stage S4, step 3 — the TIME of a search that tests many values through the domain
# of a primitive type. Run from the repository root:
#
#   docs/measurements/077-s4/prims-time.sh <label> <anthill binary> [runs] [library copy]
#
# It writes the program to rustland/target/077-s4-prims-time.anthill (8 000 facts, so it is
# generated and not kept) and prints, for each query, the seconds of `anthill query`, <runs> times
# (default 5). Both binaries must be built alike (anthill-core at opt-level 2, the test run's
# build); the standard library is embedded in each, so each runs the library of its own tree.
#
# EACH QUERY TESTS 100 000 VALUES: the 4 000 values of `num` (or of `word`), 25 times over, or a
# list of 40 numbers, 2 500 times over. A list of 200 is not used: passed at a typed column it
# ends at the search's depth limit, before the step and after it.
#
# THE SOURCES ARE UNTYPED ON PURPOSE. `num` holds one string beside its 4 000 numbers, `word`
# one number beside its 4 000 strings, and `lst` a number beside its list, so no type is deduced
# for their columns and each value passed at a typed column is tested when the program runs.
# `lastNone`, `lastWordNone` and `lastListNone` are the CONTROLS of the measurement: the same
# search with no typed column and no domain.
#
# [library copy] is a directory that holds a copy of `stdlib/anthill` as `<dir>/anthill`. It is
# loaded with the program in ONE load (`--no-stdlib`), in place of the embedded library: the way
# to measure a library whose text is changed. That load is slower, in every query alike, so a
# run with a library copy is compared only with another run with one.
set -eu
label=$1
bin=$2
runs=${3:-5}
lib=${4:-}
prog=rustland/target/077-s4-prims-time.anthill

python3 - "$prog" <<'PYEOF'
import sys
n = 4000
out = []
out.append("namespace s4pt")
out.append("  import anthill.prelude.{Int64, String, List}")
out.append("  import anthill.reflect.{SortDomain}")
out.append("")
out.append('  fact num("x")')
for i in range(1, n + 1):
    out.append(f"  fact num({i})")
out.append("  fact word(0)")
for i in range(1, n + 1):
    out.append(f'  fact word("w{i}")')
out.append("  fact lst(0)")
out.append("  fact lst([" + ", ".join(str(i) for i in range(1, 41)) + "])")
for i in range(1, 26):
    out.append(f"  fact rep({i})")
for i in range(1, 2501):
    out.append(f"  fact many({i})")
out.append("")
out.append("  rule ints(?x: Int64) :- true")
out.append("  rule strs(?s: String) :- true")
out.append("  rule nums(?l: List[T = Int64]) :- true")
out.append("")
out.append("  -- THE CONTROLS: no typed column, no domain.")
out.append(f"  rule lastNone(1) :- rep(?k), num(?x), ?k <=> 25, ?x <=> {n}")
out.append(f'  rule lastWordNone(1) :- rep(?k), word(?s), ?k <=> 25, ?s <=> "w{n}"')
out.append("  -- (two answers: `lst` holds the list and, to keep its column untyped, `0`)")
out.append("  rule lastListNone(1) :- lst(?l), many(?k), ?k <=> 2500")
out.append("")
out.append("  -- 4 000 values, each passed at a typed column, 25 times over.")
out.append(f"  rule lastCol(1) :- rep(?k), num(?x), ints(?x), ?k <=> 25, ?x <=> {n}")
out.append(f'  rule lastStr(1) :- rep(?k), word(?s), strs(?s), ?k <=> 25, ?s <=> "w{n}"')
out.append("  -- the same values, each tested by the domain's `check` and by its `fill`, by name.")
out.append(f"  rule lastChk(1) :- rep(?k), num(?x), SortDomain[T = Int64].check(?x), ?k <=> 25, ?x <=> {n}")
out.append(f"  rule lastFill(1) :- rep(?k), num(?x), SortDomain[T = Int64].fill(?x), ?k <=> 25, ?x <=> {n}")
out.append("  -- a list of 40 numbers, passed at a typed column 2 500 times.")
out.append("  rule lastList(1) :- lst(?l), many(?k), nums(?l), ?k <=> 2500")
out.append("end")
open(sys.argv[1], "w").write("\n".join(out) + "\n")
PYEOF

for q in 'lastNone(?n)' 'lastCol(?n)' 'lastChk(?n)' 'lastFill(?n)' 'lastWordNone(?n)' 'lastStr(?n)' 'lastListNone(?n)' 'lastList(?n)'; do
  printf '%-18s %-14s ' "$q" "$label"
  for _ in $(seq "$runs"); do
    start=$(date +%s.%N)
    if [ -n "$lib" ]; then
      answer=$("$bin" query --no-stdlib -p "$lib/anthill" -p rustland/anthill-stl/anthill -p "$prog" -i 's4pt.*' "$q" 2>&1 | tr '\n' ' ')
    else
      answer=$("$bin" query -p "$prog" -i 's4pt.*' "$q" 2>&1 | tr '\n' ' ')
    fi
    end=$(date +%s.%N)
    printf '%.2f ' "$(echo "$end - $start" | bc)"
  done
  printf '  | %s\n' "$(echo "$answer" | cut -c1-70)"
done
