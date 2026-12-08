#!/bin/bash
set -euo pipefail
root=/var/tmp/fm-pre-w4-audit-draft-fm81
cd "$root/src"
export FM_TMPDIR="$root/tmp"
source scripts/fm_env.sh
cd formal_math
exec python3 /mnt/mac/Volumes/AgentStorage/fm/tmp/fm-pre-w4-audit-draft-fm81/scripts/check-local.py "$@"
