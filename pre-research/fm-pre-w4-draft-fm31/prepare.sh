#!/usr/bin/env bash
set -euo pipefail
cd /var/tmp/fm-pre-w4-draft-fm31
export FM_TMPDIR="$PWD/.tmp"
source scripts/fm_env.sh
entry="$PWD/formal_math/.lake/packages"
mkdir -p "${entry%/*}"
if [ "${1:-}" != verify ]; then
  test ! -e "$entry"
  cp -a /Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0 "$entry"
fi
test "$(realpath "$entry")" = "$entry"
test "$(realpath "$entry/mathlib")" = "$entry/mathlib"
test -d "$entry/mathlib/.lake/build/lib/lean/Mathlib"
while IFS= read -r -d '' link; do
  test "${link#"$entry"/}" != "$link"
  case "$(realpath -m -- "$link")" in
    "$entry"/*) ;;
    *) printf '依赖副本出现指向副本之外的链接：%s\n' "$link" >&2; exit 1 ;;
  esac
done < <(find "$entry" -type l -print0)
printf '依赖副本路径：%s\n' "$entry"
cd formal_math
lake env lean --version
