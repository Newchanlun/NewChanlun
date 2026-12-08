#!/usr/bin/env bash
set -e -o pipefail
root=/var/tmp/fm-pre-w4-audit-draft-fm82
out=/Volumes/AgentStorage/fm/tmp/fm-pre-w4-audit-draft-fm82
cd "$root/repo"
export FM_TMPDIR="$root/scratch"
source scripts/fm_env.sh
cd formal_math
for relative in "$@"; do
  test -f "$out/draft/formal_math/$relative"
  mkdir -p "$(dirname "$relative")" ".lake/build/lib/lean/$(dirname "$relative")"
  cp "$out/draft/formal_math/$relative" "$relative"
  printf '检查 %s\n' "$relative"
  lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -Dlinter.unusedVariables=true \
    -o ".lake/build/lib/lean/${relative%.lean}.olean" "$relative"
done
