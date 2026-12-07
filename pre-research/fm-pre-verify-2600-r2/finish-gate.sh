#!/bin/bash
set -eu
root=/Volumes/AgentStorage/fm/tmp/fm-pre-verify-2600-r2
ram=/var/tmp/verify-2600-r2-ram
g="$ram/gate-$1"
grep -q 'FM RESULT GREEN' "$root/gate$1.log"
grep -q '运行器退出 0' "$root/serial$1.log"
mv "$g/audited" "$ram/targeted"
find "$g" -type d -exec chmod u+w {} +
rm -r "$g"
mkdir -m 700 "$ram/refs"
