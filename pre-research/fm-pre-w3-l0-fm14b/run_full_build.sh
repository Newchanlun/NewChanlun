#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
cd /Volumes/AgentStorage/fm/work/w3-fm14b-proof/formal_math
LEAN_NUM_THREADS=4 lake build --wfail 2>&1 | tee /Volumes/AgentStorage/fm/tmp/fm-pre-w3-l0-fm14b/full-build.log
