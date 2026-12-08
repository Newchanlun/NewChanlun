#!/bin/bash
set -eo pipefail
root=/var/tmp/fm-pre-w4-audit-draft-fm85
out=/Volumes/AgentStorage/fm/tmp/fm-pre-w4-audit-draft-fm85
cd "$root/baseline"
export FM_TMPDIR="$root/tmp" LEAN_NUM_THREADS=2
source scripts/fm_env.sh
cd formal_math
case "$1" in
  build) shift; exec lake env python3 "$out/build-local.py" "$@" ;;
  check) shift
    for relative in "$@"; do
      mkdir -p "$(dirname "$relative")" ".lake/build/lib/lean/$(dirname "$relative")"
      cp "$out/draft/formal_math/$relative" "$relative"
      printf '检查 %s\n' "$relative"
      lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -Dlinter.unusedVariables=true \
        -o ".lake/build/lib/lean/${relative%.lean}.olean" "$relative"
    done ;;
esac
