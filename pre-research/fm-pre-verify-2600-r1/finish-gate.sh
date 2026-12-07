#!/bin/bash
set -eu
root=/Volumes/AgentStorage/fm/tmp/fm-pre-verify-2600-r1
ram=/var/tmp/verify-2600-r1-ram
g=$ram/gate-2
grep -q 'FM RESULT GREEN' "$root/gate2.log"
mv "$g/audited/.lake/build/lib/lean" "$ram/objects"
find "$g" -type d -exec chmod u+w {} +
rm -rf "$g"

