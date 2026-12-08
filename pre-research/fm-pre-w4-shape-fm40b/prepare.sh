#!/bin/bash
set -eu
root=/var/tmp/fm-pre-w4-shape-fm40b
test ! -e "$root"
mkdir "$root"
cd "$root"
df -h . /Volumes/AgentStorage
git clone --quiet --filter=blob:none --no-checkout --depth 1 https://github.com/Newchanlun/NewChanlun.git repo
cd repo
git sparse-checkout set formal_math scripts
git fetch --quiet --depth 1 origin 37cb70ab3d02c490e6c244e5d694de530c5bad6b pack/w4-fm40b
git checkout --quiet --detach 37cb70ab3d02c490e6c244e5d694de530c5bad6b
git rev-parse HEAD
cd formal_math
gold=/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0
mkdir -p .lake/packages
sudo -n mount --bind "$gold" .lake/packages
sudo -n mount -o remount,bind,ro .lake/packages
findmnt -n -o OPTIONS --mountpoint "$PWD/.lake/packages" | grep -E '(^|,)ro(,|$)'
