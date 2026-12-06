#!/bin/bash
set -euo pipefail
A=$(cd "$(dirname "$0")" && pwd)
cd "$A"
# 重建独审的私有源树。已有构建目录留给原使用者。
mkdir build
trap 'rm -rf "$A/build"' EXIT
mkdir -p build/src build/pinned build/logs
main=/Users/silencehan/Projects/NewChanlun
mirror=/Volumes/AgentStorage/fm/tmp/pre-research-mirror-git
base=6b25a7e9c46ca791c81db1362922497113f2aaf3
draft=90e9d0141026f332152de9c753445a178f5cb059
git -C "$main" archive "$base" formal_math | tar -xf - -C build/src
git -C "$mirror" archive "$draft" pre-research/fm-pre-2484-b17 pre-research/fm-pre-2478-dyn/ChanExplore/B17Cross.lean | tar -xf - -C build/pinned
p="$A/build/pinned/pre-research/fm-pre-2484-b17"
f="$A/build/src/formal_math"
bash "$p/scripts/verify.sh" "$f" "$A/build/work" > build/logs/rebuild.log
mkdir -p build/work/out/Chan/Audit/Literal
cp build/pinned/pre-research/fm-pre-2478-dyn/ChanExplore/B17Cross.lean build/B17Cross.lean
bash run-lean.sh -R "$f" -o build/work/out/Chan/Audit/Literal/DynamicsAndAudit.olean "$f/Chan/Audit/Literal/DynamicsAndAudit.lean"
bash run-lean.sh -R "$A/build" -o build/work/out/B17Cross.olean build/B17Cross.lean
bash run-lean.sh -o build/work/out/Supplement.olean Supplement.lean
bash run-lean.sh -o build/work/out/InterfaceAudit.olean InterfaceAudit.lean
bash run-lean.sh PrintAll.lean
bash run-lean.sh PrintSupplement.lean
bash run-lean.sh PrintInterface.lean
