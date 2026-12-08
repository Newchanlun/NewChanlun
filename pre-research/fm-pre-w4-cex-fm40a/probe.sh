#!/bin/bash
set -eu
source "$(dirname "$0")/env.sh"
for tac in rfl decide simp omega grind aesop; do
  code=0
  lean "$TASK/Probe_$tac.lean" > "$TASK/$tac.log" 2>&1 || code=$?
  printf '%s %d\n' "$tac" "$code"
done

