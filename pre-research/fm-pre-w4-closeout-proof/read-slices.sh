#!/bin/sh
set -eu
cd /var/tmp/fm-pre-w4-closeout-proof/formal_math
for spec in "$@"; do
 f=${spec%%:*}
 range=${spec#*:}
 printf '\n%s\n' "$f"
 sed -n "$range" "$f"
done
