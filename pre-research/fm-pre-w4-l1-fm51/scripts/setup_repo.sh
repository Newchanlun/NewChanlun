#!/usr/bin/env bash
set -euo pipefail

export GIT_PAGER=cat
export PAGER=cat

GH_TOKEN="$(gh auth token)"
export GH_TOKEN
export ORBENV="GH_TOKEN:GIT_PAGER:PAGER"

orb -m ubuntu bash -c '
set -euo pipefail
mkdir -p /var/tmp/fm-pre-w4-l1-fm51
cd /var/tmp/fm-pre-w4-l1-fm51

CRED_HELPER="!f() { echo username=x-access-token; echo password=\$GH_TOKEN; }; f"

if [ ! -d repo/.git ]; then
  git --no-pager -c "credential.helper=${CRED_HELPER}" clone \
    --filter=blob:none --no-checkout \
    https://github.com/Newchanlun/NewChanlun.git repo
fi

cd repo
git --no-pager sparse-checkout set formal_math scripts
git --no-pager -c "credential.helper=${CRED_HELPER}" checkout -B proof/fm-w4-fm51 be33c71054fd4473c18ef4f9968ebc760bcebbd5
git --no-pager rev-parse HEAD
git --no-pager branch --show-current

mkdir -p formal_math/.lake/packages
if ! findmnt -n /var/tmp/fm-pre-w4-l1-fm51/repo/formal_math/.lake/packages >/dev/null 2>&1; then
  sudo mount --bind /mnt/mac/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0 /var/tmp/fm-pre-w4-l1-fm51/repo/formal_math/.lake/packages
  sudo mount -o remount,ro,bind /var/tmp/fm-pre-w4-l1-fm51/repo/formal_math/.lake/packages
fi
findmnt /var/tmp/fm-pre-w4-l1-fm51/repo/formal_math/.lake/packages
'
