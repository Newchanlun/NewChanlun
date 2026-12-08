#!/usr/bin/env bash
set -Eeuo pipefail
root=/var/tmp/fm-pre-2633-lab-probe
cd "$root"
mkdir -p attempts/initial/{logs,measure,variants}
mv logs/{yi,bing}*.log attempts/initial/logs/
mv measure/{yi,bing}* attempts/initial/measure/
mv variants/{yi,bing} attempts/initial/variants/
exec bash input/build-entry.sh yi bing
