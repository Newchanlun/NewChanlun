#!/bin/bash
set -eu
A="$PWD"; S="$A/../fm33-pre-2474-step6"; G=/Users/silencehan/Projects/NewChanlun
B=0e3f7ebcc228008d3c5a83478e91869aad74fb2b
H=$(cut -f1 logs/remote.log)
rsync -a --exclude=.lake "$S/research/" build/research/
git -C "$G" archive "$H" formal_math | tar -x -C build
cd build && git apply --check "$S/drafts/segland-main-only.patch.txt" && git apply "$S/drafts/segland-main-only.patch.txt"; cd "$A"
for t in bridge combo; do rsync -a --exclude=.lake "$A/../fm-pre-2500-design-audit/bridge-new/" "build/$t/formal_math/"; done
cd build/combo; git apply --check "$S/drafts/segland-main-only.patch.txt" && git apply "$S/drafts/segland-main-only.patch.txt"
