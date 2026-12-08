#!/usr/bin/env bash
set -euo pipefail

WORK="/var/tmp/fm-pre-w4-audit-verify-fm84"
GOLD="/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0"
PACKAGES="$WORK/packages"
REPO="$WORK/repo"
DRAFT="$WORK/draft_src/formal_math"

rm -rf "$PACKAGES"
cp -a "$GOLD" "$PACKAGES"

# 检查副本中所有符号链接均落在副本内，不指向金源
bad_links=0
while IFS= read -r -d '' link; do
  target="$(realpath "$link")"
  case "$target" in
    "$PACKAGES"/*) ;;
    *)
      echo "BAD SYMLINK: $link -> $target" >&2
      bad_links=1
      ;;
  esac
done < <(find "$PACKAGES" -type l -print0)

if [ "$bad_links" -ne 0 ]; then
  echo "Symlink check failed!" >&2
  exit 1
fi

mkdir -p "$REPO/formal_math/.lake"
rm -rf "$REPO/formal_math/.lake/packages"
ln -s "$PACKAGES" "$REPO/formal_math/.lake/packages"

entry="$REPO/formal_math/.lake/packages"
test -d "$entry/mathlib"
test "$(realpath "$entry")" = "$PACKAGES"
test "$(realpath "$entry/mathlib")" = "$PACKAGES/mathlib"

# 复制 7 个草稿文件进基线 formal_math/
cp -a "$DRAFT/." "$REPO/formal_math/"

echo "DEPS_AND_DRAFTS_READY"
echo "entry=$(realpath "$entry")"
echo "mathlib=$(realpath "$entry/mathlib")"
