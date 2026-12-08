#!/usr/bin/env bash
set -euo pipefail

GOLD="/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0"
WORK="/var/tmp/fm-pre-w4-audit-verify-fm80/repo"
LAKE_DIR="$WORK/formal_math/.lake"
PKGS="$LAKE_DIR/packages"

mkdir -p "$LAKE_DIR"
rm -rf "$PKGS"
cp -a "$GOLD" "$PKGS"

test -d "$PKGS/mathlib"
test "$(realpath "$PKGS")" = "$PKGS"
test "$(realpath "$PKGS/mathlib")" = "$PKGS/mathlib"
echo "PACKAGES_READY: $PKGS"
ls -la "$PKGS"
