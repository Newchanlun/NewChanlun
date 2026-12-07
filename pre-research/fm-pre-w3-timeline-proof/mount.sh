#!/bin/bash
set -euo pipefail
m="/home/silencehan/fm-tmp/fm-pre-w3-timeline-proof/repo/formal_math/.lake/packages"
mkdir -p "$m"
if ! findmnt -n -M "$m" >/dev/null 2>&1; then
  mount --bind /Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0 "$m"
  mount -o remount,ro,bind "$m"
fi
findmnt -n -o SOURCE,OPTIONS -M "$m"
