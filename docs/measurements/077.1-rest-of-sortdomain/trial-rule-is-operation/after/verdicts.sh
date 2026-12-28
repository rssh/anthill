#!/bin/bash
# One line per program of progs/ and after/: "loads", or the first load error.
# Usage, from the repository root: verdicts.sh <the anthill program to run>
D=docs/measurements/077.1-rest-of-sortdomain/trial-rule-is-operation
for f in "$D"/progs/*.anthill "$D"/after/*.anthill; do
  r=$("$1" check "$f" 2>&1 | grep -v '^✓\|^loaded\|^summary\|^warning' | sed 's/^error: [^ ]* //' | cut -c1-150 | head -1)
  echo "$(basename "$f" .anthill): ${r:-loads}"
done
