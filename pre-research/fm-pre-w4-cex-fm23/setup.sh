#!/bin/bash
set -eo pipefail
d=/var/tmp/fm-pre-w4-cex-fm23
mkdir -p "$d"
cd "$d"
df -h > /Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm23/df_orb.txt
if [ ! -d repo ]; then
  git clone --filter=blob:none --no-checkout https://github.com/Newchanlun/NewChanlun.git repo
fi
cd repo
git sparse-checkout set formal_math scripts
git checkout -q 93e86d558563463f1765b880ae1eb91b454ee6b6
git rev-parse HEAD
