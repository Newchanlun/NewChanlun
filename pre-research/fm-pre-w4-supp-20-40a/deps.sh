#!/usr/bin/env bash
set -eo pipefail
d=/var/tmp/fm-pre-w4-supp-20-40a
cd "$d/repo/formal_math"
export FM_TMPDIR="$d/tmp"
source ../scripts/fm_env.sh
mkdir -p .lake/build/lib/lean
gold=/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0
cp -a "$gold" .lake/packages
for entry in .lake/packages .lake/packages/mathlib; do
  realpath "$entry"
  test "$(realpath "$entry")" = "$PWD/$entry"
done
find .lake/packages -type l -print0 | while IFS= read -r -d '' link; do
  case "$(realpath -e "$link")" in "$PWD/.lake/packages/"*) ;; *) exit 1;; esac
done
df -h "$d"
