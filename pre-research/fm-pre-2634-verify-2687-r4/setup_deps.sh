#!/usr/bin/env bash
set -euo pipefail

gold=/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0
work=/var/tmp/fm-pre-2634-verify-2687-r4
packages="$work/packages"
repo="$work/repo"

if [ ! -d "$packages" ]; then
  cp -a "$gold" "$packages"
fi

test -d "$packages/mathlib"
test "$(realpath "$packages")" = "$packages"
test "$(realpath "$packages/mathlib")" = "$packages/mathlib"

# 核对副本内部无指向金源的符号链接
if find "$packages" -type l -exec realpath {} + 2>/dev/null | grep -q "/Volumes/AgentStorage"; then
  echo "ERROR: symlink pointing back to AgentStorage" >&2
  exit 1
fi

find "$packages" \( -type d -o -type f \) -exec chmod u+w {} +

mkdir -p "$repo/formal_math/.lake"
ln -sfn "$packages" "$repo/formal_math/.lake/packages"

entry="$repo/formal_math/.lake/packages"
test -d "$entry/mathlib"
test "$(realpath "$entry")" = "$packages"
test "$(realpath "$entry/mathlib")" = "$packages/mathlib"

echo "DEPS_READY packages=$packages"
df -h "$work"
