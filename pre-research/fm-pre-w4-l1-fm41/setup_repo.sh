#!/usr/bin/env bash
set -euo pipefail

export GIT_PAGER=cat
export PAGER=cat

BASE="/var/tmp/fm-pre-w4-l1-fm41"
REPO="$BASE/NewChanlun"
BASELINE="2663371682bef0190d9b2f47372d38bd724701f3"
BRANCH="proof/fm-w4-fm41"

mkdir -p "$BASE"
if [ ! -d "$REPO/.git" ]; then
  git --no-pager clone --filter=blob:none --no-checkout https://github.com/Newchanlun/NewChanlun.git "$REPO"
fi

cd "$REPO"
git --no-pager sparse-checkout set formal_math scripts
git --no-pager fetch origin "$BASELINE"
git --no-pager checkout -B "$BRANCH" "$BASELINE"
git --no-pager rev-parse HEAD
git --no-pager status --short --branch
