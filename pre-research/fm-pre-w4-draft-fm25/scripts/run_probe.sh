#!/usr/bin/env bash
set -euo pipefail
source /var/tmp/fm-pre-w4-draft-fm25/scripts/fm_env.sh
cd /var/tmp/fm-pre-w4-draft-fm25/formal_math
lake env lean /mnt/mac/Volumes/AgentStorage/fm/tmp/fm-pre-w4-draft-fm25/scripts/probe_fm25.lean
