#!/usr/bin/env bash
set -euo pipefail
work=/var/tmp/fm-pre-w4-audit-draft-fm80
cd "$work/repo"
export FM_TMPDIR="$work/tmp"
source scripts/fm_env.sh
cd formal_math
mkdir -p .lake
gold=/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0
cp -a "$gold" .lake/packages
test "$(realpath .lake/packages)" = "$PWD/.lake/packages"
test "$(realpath .lake/packages/mathlib)" = "$PWD/.lake/packages/mathlib"
test -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Algebra/BigOperators/Fin.olean
while IFS= read -r -d '' link; do
  case "$(realpath "$link")" in "$PWD/.lake/packages/"*) ;; *) printf '依赖链接不在独占副本内\n' >&2; exit 1 ;; esac
done < <(find .lake/packages -type l -print0)
lake env lean --version
