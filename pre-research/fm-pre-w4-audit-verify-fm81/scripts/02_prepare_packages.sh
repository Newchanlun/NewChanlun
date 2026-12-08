#!/usr/bin/env bash
set -euo pipefail

GOLD="/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0"
WORKDIR="/var/tmp/fm-pre-w4-audit-verify-fm81"
CHECKOUT="$WORKDIR/repo"
PACKAGES="$CHECKOUT/formal_math/.lake/packages"

mkdir -p "$CHECKOUT/formal_math/.lake"
if [ -e "$PACKAGES" ]; then
  echo "packages already exists: $PACKAGES"
  exit 1
fi

cp -a "$GOLD" "$PACKAGES"

test -d "$PACKAGES/mathlib"
test "$(realpath "$PACKAGES")" = "$PACKAGES"
test "$(realpath "$PACKAGES/mathlib")" = "$PACKAGES/mathlib"

# 检查副本内所有符号链接都不指向金源或 /Volumes
echo "Checking symlinks inside $PACKAGES ..."
BAD=0
while IFS= read -r -d '' link; do
  target="$(realpath "$link" 2>/dev/null || true)"
  echo "SYMLINK: $link -> $target"
  case "$target" in
    "$PACKAGES"/*) ;;
    *)
      echo "ERROR: symlink escapes packages: $link -> $target"
      BAD=1
      ;;
  esac
done < <(find "$PACKAGES" -type l -print0)

if [ "$BAD" -ne 0 ]; then
  exit 1
fi

echo "Packages copy verified OK."
du -sh "$PACKAGES"
