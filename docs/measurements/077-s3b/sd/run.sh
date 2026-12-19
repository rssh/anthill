#!/usr/bin/env bash
# 077 S3b, the `SortDomain` step: each program of this directory, loaded by the debug CLI, and
# its queries. Usage, from the repo root: docs/measurements/077-s3b/sd/run.sh [ANTHILL_BINARY]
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
q requires.anthill sdr 'colH(?x)'
q requires-provided.anthill sdrp 'colH(?x)'
q requires-provided.anthill sdrp 'chkH(hr)'
q requires-provided.anthill sdrp 'qHues(?n)'
q written.anthill sdw 'colH(?x)'
q written.anthill sdw 'chkH(hg)'
q written.anthill sdw 'chkH(hr)'
q written.anthill sdw 'qHues(?n)'
q inside.anthill sdi 'colIC(?x)'
q inside.anthill sdi 'colIB(?x)'
q inside.anthill sdi 'colPB(?x)'
q inside.anthill sdi 'qInsideColour(?n)'
q inside.anthill sdi 'qPlainColour(?n)'
q inside.anthill sdi 'qPlainBool(?n)'
q inside-bool.anthill sdib 'qInsideBool(?n)'
q generic.anthill sdg 'qPlainDirect(?n)'
q generic.anthill sdg 'qPlainGeneric(?n)'
q generic-inside.anthill sdgi 'qInsideDirect(?n)'
q generic-inside.anthill sdgi 'qInsideGeneric(?n)'
q fillable.anthill sdf 'qPlain(?n)'
q fillable.anthill sdf 'qInside(?n)'
q fillable.anthill sdf 'qV(?n)'
q fillable.anthill sdf 'qColour(?n)'
q open.anthill sdo 'atColour(?w)'
q open.anthill sdo 'unsaidGuard(?w)'
q open.anthill sdo 'qUnsaid(?n)'
c value.anthill
q value.anthill sdvalue 'r(?x)'
c value-ret.anthill
# The spec text's programs (kernel-language §5.3, "A sort has one domain"; 2026-12-18).
c one-type.anthill
q every-type.anthill sdeverytype 'qAtColour(?n)'
q every-type.anthill sdeverytype 'qAtBool(?n)'
q every-type.anthill sdeverytype 'colIB(?x)'
q bare-tag.anthill sdbaretag 'qAtColour(?n)'
q bare-tag.anthill sdbaretag 'qAtBool(?n)'
c bare-inside.anthill
# A `SortDomain` provision with no block: older, not changed (docs/design/077-s3b-check-member.md).
q oneline-witness.anthill sdoneline.witness 'viaBody(?x)'
q oneline-witness.anthill sdoneline.witness 'qn(?n)'
q oneline-swap.anthill sdoneline.swap 'viaBody(?x)'
q oneline-own.anthill sdoneline.own 'viaBody(?x)'
