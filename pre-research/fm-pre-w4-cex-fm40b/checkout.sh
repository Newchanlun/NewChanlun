#!/bin/bash
set -eu
root=/var/tmp/fm-pre-w4-cex-fm40b
mkdir -p "$root"
cd "$root"
git clone --filter=blob:none --no-checkout --depth 1 https://github.com/Newchanlun/NewChanlun.git repo
cd repo
git sparse-checkout set formal_math scripts
git fetch --depth 1 origin 37cb70ab3d02c490e6c244e5d694de530c5bad6b pack/w4-fm40b
git checkout --detach 37cb70ab3d02c490e6c244e5d694de530c5bad6b
pack=$(git rev-parse 'fadc7fd54bc2f654317ed33c0dc14a1c7eaf51ac^{commit}')
for file in BRIEF.md Fm40bStmts.lean Fm40bWitnesses.lean PLAN-EXCERPT.md; do
  git show "$pack:$file" > "$root/$file"
done
sha256sum "$root/BRIEF.md"
cat formal_math/verification/runner/README.md
