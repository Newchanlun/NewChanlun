#!/usr/bin/env bash
set -Eeuo pipefail
root=/var/tmp/fm-pre-2633-lab-probe
base=37cb70ab3d02c490e6c244e5d694de530c5bad6b
gold=/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0
mkdir "$root"
cd "$root"
df -h .
stat -f -c 'filesystem=%T' .
df -h "$gold"
mkdir logs
exec > >(tee logs/setup.log) 2>&1
export GIT_TERMINAL_PROMPT=0
git clone --filter=blob:none --no-checkout https://github.com/Newchanlun/NewChanlun.git repo
cd repo
git sparse-checkout set formal_math scripts .github
git checkout --detach "$base"
git rev-parse HEAD
export FM_TMPDIR="$root/tmp"
source scripts/fm_env.sh
lake --version
lake --help > "$root/logs/lake-help.log"
sysroot=$(lean --print-prefix)
rg -n 'packagesDir' "$sysroot/src/lean/lake/Lake" > "$root/logs/lake-packagesDir.log" || grep -rn 'packagesDir' "$sysroot/src/lean/lake/Lake" > "$root/logs/lake-packagesDir.log"
