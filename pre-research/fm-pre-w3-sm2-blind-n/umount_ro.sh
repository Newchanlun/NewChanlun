#!/usr/bin/env bash
set -euo pipefail
DST=/Volumes/AgentStorage/fm/tmp/fm-pre-w3-sm2-blind-n/repo/formal_math/.lake/packages
if mountpoint -q "$DST"; then
  sudo umount "$DST"
fi
mountpoint "$DST" || echo "UNMOUNTED_OK"
