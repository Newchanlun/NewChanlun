#!/usr/bin/env bash
set -euo pipefail
ROOT="/Volumes/AgentStorage/fm/tmp/fm-pre-w3-sm-blind-n/Newchanlun-NewChanlun-e9407b8"
export FM_TMPDIR="/Volumes/AgentStorage/fm/tmp/fm-pre-w3-sm-blind-n/tmp"
source "$ROOT/scripts/fm_env.sh"
cd "$ROOT/formal_math"
exec lake "$@"
