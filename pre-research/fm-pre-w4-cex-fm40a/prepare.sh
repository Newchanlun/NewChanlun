#!/bin/bash
set -eu
cd /var/tmp/fm40a.dRYG5M9B
tar -xzf src.tar.gz --wildcards --strip-components=1 '*/formal_math/*' '*/scripts/fm_env.sh'
mkdir -p formal_math/.lake/packages
gold=/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0
sudo -n mount --bind "$gold" formal_math/.lake/packages
sudo -n mount -o remount,bind,ro formal_math/.lake/packages
findmnt -T formal_math/.lake/packages -n -o TARGET,OPTIONS
cd formal_math
~/.elan/bin/lean --version

