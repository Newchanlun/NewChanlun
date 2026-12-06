#!/bin/bash
set -eu
A="$(cd "$(dirname "$0")/.." && pwd)"
S="$A/../fm33-pre-2474-step6"
R="$A/build/overlay"
mkdir -p "$R/formal_math/Chan/Defs/Base" "$R/formal_math/Chan/Proofs" "$R/lib/Chan/Defs/Base" "$R/lib/Chan/Proofs" "$A/build/src/Chan/Proofs" "$A/build/lib/Chan/Proofs"
cp "$A/build/src/ChanExplore/PenBridgeCore.lean" "$A/build/src/Chan/Proofs/PenBridge.lean"
bash "$A/scripts/env.sh" lean -DautoImplicit=false -DwarningAsError=true -o "$A/build/lib/Chan/Proofs/PenBridge.olean" Chan/Proofs/PenBridge.lean
echo '固定基线：仅更换证明模块路径即可独立编译。'
cp "$A/build/src/Chan/Defs/Base/Segment.lean" "$A/build/src/Chan/Defs/Base/Instance.lean" "$R/formal_math/Chan/Defs/Base/"
cp "$A/build/src/Chan/Proofs/PenBridge.lean" "$R/formal_math/Chan/Proofs/"
(cd "$R" && git apply --check "$S/drafts/segland-main-only.patch.txt" && git apply "$S/drafts/segland-main-only.patch.txt")
cmp "$R/formal_math/Chan/Defs/Base/Segment.lean" "$S/drafts/Segment.patched.lean"
echo '固定基线：补丁可应用，Segment.lean 等于第六步整文件。'
rsync -a --exclude 'PenBridge.*' --exclude 'Segment.*' --exclude 'Instance.*' "$A/build/lib/Chan/" "$R/lib/Chan/"
bash "$A/scripts/env.sh" bash -c 'set -eu; cd "$1/formal_math"; export LEAN_PATH="$1/lib:$LEAN_PATH"; for n in Chan/Defs/Base/Segment Chan/Defs/Base/Instance Chan/Proofs/PenBridge; do echo "补丁副本编译 $n"; lean -DautoImplicit=false -DwarningAsError=true -o "$1/lib/$n.olean" "$n.lean"; done' _ "$R"
