#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
d=$PWD
source "$d/lean_env.sh"

for tac in rfl decide simp omega grind aesop; do
  file="$d/Probe_$tac.lean"
  if lean "$file" > "$d/logs/Probe_$tac.log" 2>&1; then rc=0; else rc=$?; fi
  printf '%s %s\n' "$tac" "$rc"
done

