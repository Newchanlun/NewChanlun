#!/usr/bin/env bash
set -euo pipefail
dest="/Volumes/AgentStorage/fm/tmp/fm-pre-w3-l0-fm14/mirror"
mkdir -p "$dest"
ref="de1fe80ac634fc0fe6041d44e10089a94492e7db"
for f in Compression.lean Charts.lean Design.lean Applications.lean Freeze.lean Witnesses.lean Fm14Stmts.lean; do
  gh api "repos/Newchanlun/NewChanlun/contents/pre-research/fm-pre-w3-cex-fm14/${f}?ref=${ref}" \
    -H "Accept: application/vnd.github.raw" > "${dest}/${f}"
done
ls -la "$dest"
