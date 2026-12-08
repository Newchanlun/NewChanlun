#!/bin/bash
set -euo pipefail
task=/mnt/mac/Volumes/AgentStorage/fm/tmp/fm-pre-w4-audit-draft-fm81
cd /var/tmp/fm-pre-w4-audit-draft-fm81/src/formal_math
cp -R "$task/draft/formal_math/Chan/." Chan
for rel in "$@"; do
  bash "$task/scripts/check-local.sh" "$rel"
done
