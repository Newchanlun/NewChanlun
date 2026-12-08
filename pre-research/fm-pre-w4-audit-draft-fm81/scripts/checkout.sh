#!/bin/bash
set -euo pipefail
cd /var/tmp/fm-pre-w4-audit-draft-fm81
df -h /var/tmp /mnt/mac/Volumes/AgentStorage
git clone --filter=blob:none --no-checkout --depth 1 https://github.com/Newchanlun/NewChanlun.git src
cd src
git sparse-checkout set formal_math scripts docs/chanlun/text/blog
git fetch --depth 1 origin 37cb70ab3d02c490e6c244e5d694de530c5bad6b
git checkout --detach 37cb70ab3d02c490e6c244e5d694de530c5bad6b
git rev-parse HEAD
