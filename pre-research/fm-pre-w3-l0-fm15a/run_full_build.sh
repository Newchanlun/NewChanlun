#!/usr/bin/env bash
set -euo pipefail
cd /Volumes/AgentStorage/fm/work/w3-fm15a-proof/formal_math
source ../scripts/fm_env.sh
export LEAN_NUM_THREADS=4
lake build --wfail
