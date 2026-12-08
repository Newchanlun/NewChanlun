#!/bin/bash
set -euo pipefail
dest=/var/tmp/fm-pre-w4-cex-fm30-delay
prefix=repos/Newchanlun/NewChanlun/contents/pack/w4-stmts
ref=d672789d7fe59e3ca51b6eef45cb637637611bac
for item in briefs/CEX-FM-30-delay.md draft/Fm30DelayStmts.lean draft/Fm30DelayWitnesses.lean; do
  gh api "$prefix/$item?ref=$ref" -H "Accept: application/vnd.github.raw" |
    orb -w "$dest" tee "${item##*/}" >/dev/null
done
orb -w "$dest" sha256sum -c <<'SUMS'
e49d88d3be9892843083f40ceebd12fcf2db57e110ec73a8e5bbac808f5e7b0e  CEX-FM-30-delay.md
df3c838f6b95c91353d074db38aac66edfe1c4e6c8e69ed0f0cd7d3a0125febc  Fm30DelayStmts.lean
cbb72769e487d2563d8196e92c953db28d6fb60b3889e0d1c257a59b2ec67c18  Fm30DelayWitnesses.lean
SUMS
