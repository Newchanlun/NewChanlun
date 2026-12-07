#!/usr/bin/env bash
set -euo pipefail
SRC=/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0
DST=/Volumes/AgentStorage/fm/tmp/fm-pre-w3-sm2-blind-n/repo/formal_math/.lake/packages
sudo mount --bind "$SRC" "$DST"
sudo mount -o remount,ro,bind "$DST"
findmnt -T "$DST" -o TARGET,OPTIONS
