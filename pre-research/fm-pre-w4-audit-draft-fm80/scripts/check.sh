#!/usr/bin/env bash
set -euo pipefail
work=/var/tmp/fm-pre-w4-audit-draft-fm80
deliver=/Volumes/AgentStorage/fm/tmp/fm-pre-w4-audit-draft-fm80
cd "$work/repo"
export FM_TMPDIR="$work/tmp"
source scripts/fm_env.sh
cd formal_math
python3 "$deliver/scripts/check.py" "$@"
