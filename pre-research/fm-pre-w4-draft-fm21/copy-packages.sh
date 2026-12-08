#!/usr/bin/env bash
set -euo pipefail
cd /var/tmp/fm-pre-w4-draft-fm21
gold=/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0
mkdir -p formal_math/.lake
test ! -e packages
cp -a "$gold" packages
test "$(realpath packages/mathlib)" = "$PWD/packages/mathlib"
find packages \( -type d -o -type f \) -exec chmod u+w {} +
du -sh packages
mv formal_math/.lake/packages packages-incomplete
mv packages formal_math/.lake/packages
cd formal_math
test "$(realpath .lake/packages/mathlib)" = "$PWD/.lake/packages/mathlib"
