#!/bin/bash
set -euo pipefail
d=/Volumes/AgentStorage/fm/work/fm-pre-verify-2578-r2
cd "$d"
test -s logs/gate-exit.txt && test -s logs/checks.json && test -s 核验.md
orb sudo -n umount /var/tmp/fm-pre-verify-2578-r2-volume
orb rmdir /var/tmp/fm-pre-verify-2578-r2-volume
rm "$d/native.ext4"
orb sh -c 'chmod -R u+w /tmp/fm-pre-verify-2578-r2 && rm -rf /tmp/fm-pre-verify-2578-r2'
rm -rf "$d"/{checkout,packages,local-build,scan-base,scan-head}
t=/Volumes/AgentStorage/fm/tmp/fm-pre-verify-2578-r2
mkdir -p "$t"
rsync -a logs scripts sources PR.md 核验.md "$t/"
/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "$d" >同步.log 2>&1
