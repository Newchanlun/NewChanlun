#!/usr/bin/env bash
set -e -o pipefail
root=/var/tmp/fm-pre-w4-audit-draft-fm82
deliver=/Volumes/AgentStorage/fm/tmp/fm-pre-w4-audit-draft-fm82
cd "$root/repo"
export FM_TMPDIR="$root/scratch"
source scripts/fm_env.sh
cd formal_math
if [ "$1" = build ]; then
  shift
  exec lake env python3 "$deliver/scripts/build-local.py" "$@"
fi
exec lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -Dlinter.unusedVariables=true "$@"
