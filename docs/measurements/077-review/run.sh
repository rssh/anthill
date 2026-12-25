#!/usr/bin/env bash
# Every count of docs/design/077-review-after-060.md, finding 1. About 45 s a line (debug build).
cd "$(dirname "$0")"
for n in 4 8 16 32 64; do
  ./steps.sh copy copyT "$n"
  ./steps.sh copy copyU "$n" '?out: List[Int64]'
  ./steps.sh copy lenT "$n"
done
