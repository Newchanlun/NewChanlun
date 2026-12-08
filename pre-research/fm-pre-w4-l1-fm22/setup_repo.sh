#!/usr/bin/env bash
set -euo pipefail

WORKDIR="/var/tmp/fm-pre-w4-l1-fm22"
REPO="${WORKDIR}/repo"
BASE_SHA="93e86d558563463f1765b880ae1eb91b454ee6b6"

mkdir -p "${WORKDIR}"
if [ ! -d "${REPO}/.git" ]; then
  git clone --filter=blob:none --no-checkout https://github.com/Newchanlun/NewChanlun.git "${REPO}"
fi

cd "${REPO}"
git sparse-checkout set formal_math scripts
git checkout "${BASE_SHA}"
git checkout -B proof/fm-w4-fm22 "${BASE_SHA}"
git rev-parse HEAD
git status -s
