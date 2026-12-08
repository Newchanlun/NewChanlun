#!/usr/bin/env bash
set -Eeuo pipefail
cd /var/tmp/fm-pre-2633-lab-probe
bash input/sample-entry.sh yi-final.py
bash input/sample-entry.sh
git -C repo diff --exit-code HEAD -- formal_math
git -C repo status --short -- formal_math
df -h .
