#!/bin/zsh
set -euo pipefail
cd "${0:A:h}"
inputs=(Rank Edit Local Observe Guards Fork Consumer Threshold Markets Boundary Book Cross Locate Worklog CutCheck Witness Examples HighControl LocalFacts Coordinate Regress Audit Check)
src=()
for m in "${inputs[@]}"; do src+=("$m.lean"); done
COPYFILE_DISABLE=1 tar czf query-segment-center-R2.tar.gz "${src[@]}" upstream fixtures README.md 结果.md 复核说明.md replay.zsh verify.zsh runtime.zsh run.zsh native.py archive.zsh evidence/{native,axioms,regression,coordinate,Boundary,Examples,HighControl,Witness,CutCheck,Locate,Worklog,cli-530,cli-531,cli-532,cli-free}.log
