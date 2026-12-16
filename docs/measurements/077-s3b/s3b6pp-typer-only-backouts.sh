#!/usr/bin/env bash
# 077 S3b step 6b++ — the rows of the typer-only rule and the rows it moved, run once per back-out
# switch. From the repository root. Two kinds of switch, read at run time, so one build serves
# every run:
#  * s3b6pp-backouts.py's letters (S3B6PP_BO=<letter>), put in by `apply` and taken out by
#    `revert`, as s3b6pp-backouts.sh does;
#  * the typer-only rule's own (ANTHILL_BACKOUT_TYPER_ONLY*), put in from
#    s3b6pp-typer-only-switches.patch and taken out again (the step's commit has none):
#      TO  ANTHILL_BACKOUT_TYPER_ONLY           the marker's whole-type test and `Base`'s
#                                                 outer-type test derived again, as at 6b+
#      TT  ANTHILL_BACKOUT_TYPER_ONLY_TYPER     the typer's part alone off
#      TF  ANTHILL_BACKOUT_TYPER_ONLY_FLOW      the flow judge off
#      CI  ANTHILL_BACKOUT_TYPER_ONLY_CITE      the citation check off
#      CA  ANTHILL_BACKOUT_TYPER_ONLY_CALL      the call check off
#      ME  ANTHILL_BACKOUT_TYPER_ONLY_MEMBER    a membership test answered at a wider type
#      TP  ANTHILL_BACKOUT_TYPER_ONLY_PROVIDED  a typer-only sort's provisions not read
# Usage: s3b6pp-typer-only-backouts.sh [tag…]   (default: every tag, `none` first)
set -u
ROOT=$(pwd)
git apply docs/measurements/077-s3b/s3b6pp-typer-only-switches.patch || exit 1
python3 docs/measurements/077-s3b/s3b6pp-backouts.py apply || { git apply -R docs/measurements/077-s3b/s3b6pp-typer-only-switches.patch; exit 1; }
# From the root: the loop runs in rustland/, and the revert must find both from there.
trap 'cd "$ROOT" && python3 docs/measurements/077-s3b/s3b6pp-backouts.py revert && git apply -R docs/measurements/077-s3b/s3b6pp-typer-only-switches.patch' EXIT
cd rustland
OUT=target/s3b6pp-typer-only-backouts
mkdir -p "$OUT"
SEL="wi_v69ps wi_dapcn_s35d wi_8dxvk_rule_requirements"
declare -A ENV=(
  [TO]=ANTHILL_BACKOUT_TYPER_ONLY [TT]=ANTHILL_BACKOUT_TYPER_ONLY_TYPER
  [TF]=ANTHILL_BACKOUT_TYPER_ONLY_FLOW [CI]=ANTHILL_BACKOUT_TYPER_ONLY_CITE
  [CA]=ANTHILL_BACKOUT_TYPER_ONLY_CALL [ME]=ANTHILL_BACKOUT_TYPER_ONLY_MEMBER
  [TP]=ANTHILL_BACKOUT_TYPER_ONLY_PROVIDED
)
TAGS=${*:-none TO TT TF CI CA ME TP C K O 1 E R X G H D P W}
for T in $TAGS; do
  # Every switch off but the one measured: a switch set to an empty string still reads as set.
  ARGS=(env -u S3B6PP_BO)
  for V in "${ENV[@]}"; do ARGS+=(-u "$V"); done
  if [ "$T" = none ]; then :
  elif [ -n "${ENV[$T]:-}" ]; then ARGS+=("${ENV[$T]}=1")
  else ARGS+=("S3B6PP_BO=$T")
  fi
  "${ARGS[@]}" scripts/test.sh -p anthill-core --test wi_tests -- $SEL > "$OUT/run-$T.txt" 2>&1
  # The log comes through a pty: strip its colours and carriage returns.
  clean=$(sed 's/\x1b\[[0-9;]*m//g; s/\r$//' "$OUT/run-$T.txt")
  echo "== $T: $(echo "$clean" | grep 'test result' | tail -1 | sed 's/^\[ *[0-9]*s\] *//')"
  echo "$clean" | grep -E '^\[ *[0-9]+s\]     wi_' | sed 's/^\[ *[0-9]*s\] *//' | sort -u
done
