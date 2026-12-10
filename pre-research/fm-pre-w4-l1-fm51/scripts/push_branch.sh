#!/usr/bin/env bash
set -euo pipefail

export GIT_PAGER=cat
export PAGER=cat

GH_TOKEN="$(gh auth token)"
export GH_TOKEN
export ORBENV="GH_TOKEN:GIT_PAGER:PAGER"

orb -m ubuntu bash -c '
set -euo pipefail
cd /var/tmp/fm-pre-w4-l1-fm51/repo
CRED_HELPER="!f() { echo username=x-access-token; echo password=\$GH_TOKEN; }; f"
git --no-pager -c "credential.helper=${CRED_HELPER}" push -u origin proof/fm-w4-fm51
git --no-pager rev-parse HEAD
'
