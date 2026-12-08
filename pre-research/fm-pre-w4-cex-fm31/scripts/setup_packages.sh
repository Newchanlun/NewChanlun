#!/usr/bin/env bash
set -euo pipefail

orb -m ubuntu bash -lc '
set -euo pipefail
gold="/mnt/mac/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0"
packages="/var/tmp/fm-pre-w4-cex-fm31/packages"
checkout="/var/tmp/fm-pre-w4-cex-fm31/repo"

if [ ! -d "$packages/mathlib" ]; then
  cp -a "$gold" "$packages"
fi

mkdir -p "$checkout/formal_math/.lake"
ln -sfn "$packages" "$checkout/formal_math/.lake/packages"

entry="$checkout/formal_math/.lake/packages"
test -d "$entry/mathlib"
test "$(realpath "$entry")" = "$packages"
test "$(realpath "$entry/mathlib")" = "$packages/mathlib"
echo "PACKAGES_OK: $(realpath "$entry")"
'
