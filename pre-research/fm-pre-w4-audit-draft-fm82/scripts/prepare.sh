#!/usr/bin/env bash
set -e -o pipefail
root=/var/tmp/fm-pre-w4-audit-draft-fm82
gold=/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0
cd "$root/repo"
export FM_TMPDIR="$root/scratch"
source scripts/fm_env.sh
cd formal_math
mkdir -p .lake/packages
sudo -n mount --bind "$gold" .lake/packages
sudo -n mount -o remount,bind,ro .lake/packages
findmnt -M "$PWD/.lake/packages" -o TARGET,FSTYPE,OPTIONS
lake env lean --version
