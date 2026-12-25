#!/usr/bin/env bash
# 077 stage S4, measured before anything is built: does today's build take a `SortDomain`
# block written inside the standard library's own `Bool` and `Int64`?
# It copies the library to rustland/target/077-s4-lib/, writes a block into the copy, and
# loads the copy with the program in ONE load (`--no-stdlib`), as the library's own files are.
# Usage, from the repo root: docs/measurements/077-s4/run-lib.sh [ANTHILL_BINARY]
set -u
A=${1:-rustland/target/debug/anthill}
D=$(dirname "$0")
W=rustland/target/077-s4-lib
rm -rf "$W"; mkdir -p "$W"
variant() { # name: a fresh copy of the library
  rm -rf "$W/$1"; mkdir -p "$W/$1"; cp -r stdlib/anthill "$W/$1/anthill"
}
q() { # variant query
  printf '%s  %s\n' "$1" "$2"
  timeout 600 "$A" query --no-stdlib -p "$W/$1/anthill" -p rustland/anthill-stl/anthill \
     -p "$D/prims.anthill" -i 's4prim.*' --max-results 6 "$2" 2>&1 | sed 's/^/    /' | head -10
}
# 0. the copy as it is: the control that this way of loading answers as the embedded library does
variant plain
q plain 'anyBool(?x)'
q plain 'anyInt(?x)'
# 1. `Bool` writes its domain, and leaves `false` out
variant bool
python3 - "$W/bool/anthill/prelude/bool.anthill" <<'PY'
import sys, io
p = sys.argv[1]; s = io.open(p, encoding="utf-8").read()
old = "sort anthill.prelude.Bool\n  import anthill.prelude.{Eq}\n"
assert s.count(old) == 1
s = s.replace(old, old + "  import anthill.reflect.{SortDomain}\n  provides SortDomain[T = anthill.prelude.Bool] where\n    rule fill(true) :- true\n  end\n")
io.open(p, "w", encoding="utf-8").write(s)
PY
q bool 'anyBool(?x)'
q bool 'chkBool(true)'
q bool 'chkBool(false)'
q bool 'boolList(?l)'
# 2. `Int64` writes its domain: a `fill` that gives no value, and a `check` that holds of 7 alone
variant int
python3 - "$W/int/anthill/prelude/int64.anthill" <<'PY'
import sys, io
p = sys.argv[1]; s = io.open(p, encoding="utf-8").read()
old = "  import anthill.reflect.{TypeValue}\n"
assert s.count(old) == 1
s = s.replace(old, old + "  import anthill.reflect.{SortDomain}\n  provides SortDomain[T = anthill.prelude.Int64] where\n    rule fill(?x) :- check(?x)\n    rule check(?x) :- ?x <=> 7\n  end\n")
io.open(p, "w", encoding="utf-8").write(s)
PY
q int 'anyInt(?x)'
q int 'anyInt(7)'
q int 'anyInt(3)'
q int 'fillInt(?x)'
q int 'chkInt(7)'
q int 'chkInt(3)'
q int 'intList(?l)'
q int 'lateGood(?x)'
