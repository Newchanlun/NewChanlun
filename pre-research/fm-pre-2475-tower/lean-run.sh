#!/usr/bin/env bash
set -euo pipefail
WORK=/Volumes/AgentStorage/fm/tmp/fm-pre-2475-tower
SHARED_CHAN=/Volumes/AgentStorage/fm/tmp/2296-source-review-new4/work_NEW4
RO_PKGS=/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages
LEAN_BIN="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"

diff -qr "$WORK/src/Chan/Defs" "$SHARED_CHAN/Chan/Defs" >/dev/null
mkdir -p "$WORK/private-lib" "$WORK/tmp"
export TMPDIR="$WORK/tmp"

LP="$WORK/private-lib:$SHARED_CHAN/.lake/build/lib/lean"
for p in "$RO_PKGS"/*/.lake/build/lib/lean; do
  LP="$LP:$p"
done
export LEAN_PATH="$LP"

exec "$LEAN_BIN" -DautoImplicit=false -DrelaxedAutoImplicit=false -Dlinter.unusedVariables=true "$@"
