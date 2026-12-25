#!/usr/bin/env bash
# The counts of copy2.anthill. About 45 s a line (debug build).
cd "$(dirname "$0")"
for n in 4 8 16 32 64; do
  ./steps.sh copy2 copyF "$n"
  ./steps.sh copy2 copyV "$n"
done
