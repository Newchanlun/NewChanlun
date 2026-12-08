#!/usr/bin/env bash
set -euo pipefail

WORKDIR="/var/tmp/fm-pre-w4-audit-verify-fm83"
BASELINE_SHA="37cb70ab3d02c490e6c244e5d694de530c5bad6b"

rm -rf "${WORKDIR}"
mkdir -p "${WORKDIR}/repo" "${WORKDIR}/drafts"

cd "${WORKDIR}/repo"
git clone --filter=blob:none --no-checkout --depth 1 https://github.com/Newchanlun/NewChanlun.git .
git sparse-checkout init --cone
git sparse-checkout set formal_math scripts docs/chanlun/text/blog
git fetch --depth 1 origin "${BASELINE_SHA}"
git checkout "${BASELINE_SHA}"
git rev-parse HEAD
