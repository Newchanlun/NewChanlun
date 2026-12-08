#!/bin/bash
set -euo pipefail
cd /var/tmp/fm-pre-w4-rev-fm31
df -h > '/Volumes/AgentStorage/fm/tmp/fm-pre-w4-rev-fm31/df-orb.log'
git clone --filter=blob:none --no-checkout https://github.com/Newchanlun/NewChanlun.git baseline
cd baseline
git sparse-checkout set formal_math scripts
git checkout --detach 10cd29857b1805699638177e05324c6cf152c2e5
