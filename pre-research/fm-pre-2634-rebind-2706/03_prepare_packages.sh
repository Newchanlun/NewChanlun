#!/usr/bin/env bash
set -euo pipefail

REPO="/var/tmp/fm-pre-2634-rebind-2706/repo"
GOLD="/mnt/mac/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0"
PACKAGES="$REPO/formal_math/.lake/packages"
LOG="/mnt/mac/Volumes/AgentStorage/fm/tmp/fm-pre-2634-rebind-2706/prepare_packages.log"

exec > >(tee "$LOG") 2>&1

df -h /var/tmp
mkdir -p "$REPO/formal_math/.lake"
if [ -e "$PACKAGES" ]; then
  echo "ERROR: $PACKAGES already exists"
  exit 1
fi

echo "Copying golden packages to $PACKAGES ..."
cp -a "$GOLD" "$PACKAGES"

test -d "$PACKAGES/mathlib"
REAL_PKG=$(realpath "$PACKAGES")
REAL_MATHLIB=$(realpath "$PACKAGES/mathlib")
echo "REAL_PKG=$REAL_PKG"
echo "REAL_MATHLIB=$REAL_MATHLIB"
test "$REAL_PKG" = "$PACKAGES"
test "$REAL_MATHLIB" = "$PACKAGES/mathlib"

echo "Checking for symlinks pointing outside $PACKAGES ..."
BAD_LINKS=$(find "$PACKAGES" -type l -print0 | while IFS= read -r -d '' l; do
  t=$(realpath "$l" 2>/dev/null || echo "BROKEN")
  case "$t" in
    "$PACKAGES"/*) ;;
    *) printf '%s -> %s\n' "$l" "$t" ;;
  esac
done)
if [ -n "$BAD_LINKS" ]; then
  echo "ERROR: bad links found:"
  echo "$BAD_LINKS"
  exit 1
fi
echo "PACKAGES_READY OK"
df -h /var/tmp
