#!/usr/bin/env bash
set -eo pipefail
root=/var/tmp/fm-pre-w4-draft-fm30-settled
cd "$root/repo"
export FM_TMPDIR="$root/tmp"
source scripts/fm_env.sh
set -u
lake --version
cd formal_math
gold=/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0
entry="$PWD/.lake/packages"
mkdir -p .lake
test ! -e "$entry"
test ! -L "$entry"
cp -a "$gold" "$entry"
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
