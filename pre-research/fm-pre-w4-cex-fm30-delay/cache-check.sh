#!/bin/bash
set -euo pipefail
cd /var/tmp/fm-pre-w4-cex-fm30-delay/repo/formal_math
entry="$PWD/.lake/packages"
test "$(realpath "$entry")" = "$entry"
test "$(realpath "$entry/mathlib")" = "$entry/mathlib"
realpath "$entry" "$entry/mathlib"
find "$entry" -type l -print0 | while IFS= read -r -d '' link; do
  target=$(realpath -e "$link")
  case "$target" in
    "$entry"/*) printf '%s 指向副本内 %s\n' "$link" "$target" ;;
    *) printf '%s 离开任务副本\n' "$link" >&2; exit 1 ;;
  esac
done
df -h "$entry"
