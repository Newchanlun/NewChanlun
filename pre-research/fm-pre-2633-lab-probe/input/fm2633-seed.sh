#!/usr/bin/env bash
set -Eeuo pipefail
root=/var/tmp/fm-pre-2633-lab-probe
gold=/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0
cd "$root"
mkdir -p seed
exec > logs/seed.log 2>&1
time cp -a "$gold"/. seed/
du -s -B1 seed
find seed -type l -print
find seed -type d -exec chmod u+w {} +
find seed -type f -exec chmod u+w {} +
tail -n +1 logs/lake-packagesDir.log
