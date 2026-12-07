#!/bin/bash
set -euo pipefail
d=/Volumes/AgentStorage/fm/work/fm-pre-verify-2578-r1
cd "$d"
test -s 核验.md && test "$(cat logs/gate-exit.txt)" = 0
orb sh -c 'chmod -R u+w /tmp/fm-pre-verify-2578-r1 && rm -rf /tmp/fm-pre-verify-2578-r1'
rm -rf "$d/checkout" "$d/local-build" "$d/packages" "$d/scan-base" "$d/scan-head"
tmp=/Volumes/AgentStorage/fm/tmp/fm-pre-verify-2578-r1
mkdir -p "$tmp"
rsync -a --exclude 同步.log "$d/" "$tmp/"
/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "$d" >同步.log 2>&1
