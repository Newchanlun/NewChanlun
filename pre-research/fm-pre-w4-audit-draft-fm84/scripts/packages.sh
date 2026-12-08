#!/usr/bin/env bash
set -eo pipefail
root=/var/tmp/fm-pre-w4-audit-draft-fm84
cd "$root/repo"
export FM_TMPDIR="$root/tmp"
source scripts/fm_env.sh
cd formal_math
gold=/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0
mkdir -p .lake
cp -a "$gold" .lake/packages
entry="$PWD/.lake/packages"
test "$(realpath "$entry")" = "$entry"
test "$(realpath "$entry/mathlib")" = "$entry/mathlib"
while IFS= read -r link; do
  case "$(realpath -e "$link")" in
    "$entry"/*) ;;
    *) printf '副本链接越界：%s\n' "$link" >&2; exit 1 ;;
  esac
done < <(find "$entry" -type l)
printf '依赖副本=%s\n' "$entry"
test -f "$entry/mathlib/.lake/build/lib/lean/Mathlib/Data/Rat/Defs.olean"
