#!/usr/bin/env bash
# 077 S3b, removing the old domain spellings: each program, loaded by the debug CLI, and its
# queries. Usage, from the repo root: docs/measurements/077-s3b/old-domain/run.sh [ANTHILL_BINARY]
set -u
A=${1:-rustland/target/debug/anthill}
D=$(dirname "$0")
q() { # file ns query
  printf '%s  %s\n' "$1" "$3"
  timeout 300 "$A" query -p "$D/$1" -i "$2.*" "$3" 2>&1 | sed 's/^/    /' | head -12
}
c() { # file: the load's refusals, or `loads`
  printf '%s  (check)\n' "$1"
  out=$(timeout 300 "$A" check "$D/$1" 2>&1 | grep -v '^✓\|^loaded\|^summary')
  printf '%s\n' "${out:-loads}" | sed 's/^/    /' | head -12
}
c face.anthill
q face.anthill odface 'viaGoal(?x)'
q face.anthill odface 'qFace(?n)'
q face.anthill odface 'qList(?n)'
c body.anthill
q body.anthill odbody 'colH(?x)'
q body.anthill odbody 'viaFill(?x)'
q body.anthill odbody 'viaRule(?x)'
