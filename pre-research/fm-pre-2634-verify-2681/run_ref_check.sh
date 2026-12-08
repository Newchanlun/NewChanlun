#!/usr/bin/env bash
set -euo pipefail
LEN="$1"
cd /var/tmp/fm-pre-2634-verify-2681/repo
source scripts/fm_env.sh
export LEAN_NUM_THREADS=4
cd formal_lab
{
  cat /mnt/mac/Volumes/AgentStorage/fm/tmp/fm-pre-2634-verify-2681/ref_check.lean
  printf '\n#eval runForLen %s\n' "$LEN"
} | lake env lean --stdin
