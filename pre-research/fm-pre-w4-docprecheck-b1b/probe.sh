#!/usr/bin/env bash
set -e
root=/var/tmp/fm-pre-w4-docprecheck-b1b
export FM_TMPDIR="$root/tmp" LEAN_NUM_THREADS=4
source "$root/scripts/fm_env.sh"
cd "$root/formal_math"
exec lake env lean /Volumes/AgentStorage/fm/tmp/fm-pre-w4-docprecheck-b1b/Audit.lean
