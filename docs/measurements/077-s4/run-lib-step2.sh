#!/usr/bin/env bash
# 077 stage S4, step 2, measured on the build that has it: is the `SortDomain` block that the
# library's `Bool` writes the domain that answers?
# It copies the library to rustland/target/077-s4-lib/, changes the block in the copy, and loads
# the copy with the program in ONE load (`--no-stdlib`), as the library's own files are.
# Usage, from the repo root: docs/measurements/077-s4/run-lib-step2.sh [ANTHILL_BINARY]
set -u
A=${1:-rustland/target/debug/anthill}
D=$(dirname "$0")
W=rustland/target/077-s4-lib
rm -rf "$W"; mkdir -p "$W"
variant() { rm -rf "$W/$1"; mkdir -p "$W/$1"; cp -r stdlib/anthill "$W/$1/anthill"; }
q() { # variant query
  printf '%s  %s\n' "$1" "$2"
  timeout 600 "$A" query --no-stdlib -p "$W/$1/anthill" -p rustland/anthill-stl/anthill \
     -p "$D/prims.anthill" -i 's4prim.*' --max-results 6 "$2" 2>&1 | sed 's/^/    /' | head -10
}
edit() { # variant file old new : replace the one occurrence of old
  python3 - "$W/$1/anthill/prelude/$2" "$3" "$4" <<'PY'
import sys, io
p, old, new = sys.argv[1], sys.argv[2].replace("\\n", "\n"), sys.argv[3].replace("\\n", "\n")
s = io.open(p, encoding="utf-8").read()
assert s.count(old) == 1, (s.count(old), old)
io.open(p, "w", encoding="utf-8").write(s.replace(old, new))
PY
}
# 0. the library as it is
variant plain
q plain 'anyBool(?x)'
q plain 'chkBool(false)'
q plain 'boolList(?l)'
# 1. THE CONTROL: the block leaves `false` out
variant narrow
edit narrow bool.anthill '    rule fill(false) :- true\n' ''
q narrow 'anyBool(?x)'
q narrow 'fillBool(?x)'
q narrow 'chkBool(true)'
q narrow 'chkBool(false)'
q narrow 'boolList(?l)'
# 2. the block lists `false` first
variant swapped
edit swapped bool.anthill '    rule fill(true) :- true\n    rule fill(false) :- true\n' '    rule fill(false) :- true\n    rule fill(true) :- true\n'
q swapped 'anyBool(?x)'
q swapped 'boolList(?l)'
# 3. `Bool` writes no domain
variant none
edit none bool.anthill '  provides SortDomain[T = Bool] where\n    rule fill(true) :- true\n    rule fill(false) :- true\n  end\n' ''
q none 'anyBool(?x)'
q none 'anyBool(true)'
q none 'anyBool(3)'
q none 'boolList(?l)'
# 4. `Int64` writes a domain: a `fill` that gives no value, and a `check` that holds of 7 alone
variant int
edit int int64.anthill '  import anthill.reflect.{TypeValue}\n' '  import anthill.reflect.{TypeValue}\n  import anthill.reflect.{SortDomain}\n  provides SortDomain[T = anthill.prelude.Int64] where\n    rule fill(?x) :- check(?x)\n    rule check(?x) :- ?x <=> 7\n  end\n'
q int 'anyInt(?x)'
q int 'anyInt(7)'
q int 'anyInt(3)'
q int 'fillInt(?x)'
q int 'chkInt(7)'
q int 'chkInt(3)'
q int 'lateGood(?x)'
