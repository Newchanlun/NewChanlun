#!/bin/bash
set -u
A=$(cd "$(dirname "$0")/.." && pwd); cd "$A"
PK=/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages
export LEAN_PATH="$A/build/probe-lib:$A/build/trial-lib"
for p in "$PK"/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$p"; done
L="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"
export TMPDIR="$A/build/tmp_work"
go(){ src=$1; p=$2; shift 2; echo "输入 $src/$p"; (cd "$src" && "$L" --threads=2 -R . -D autoImplicit=false -D relaxedAutoImplicit=false -D warningAsError=true "$@" "$p.lean"); echo "退出 $?"; }
for p in Chan/Defs/Base/Segment Chan/Defs/Level/CarryNine; do go build/pass1 "$p"; done
for p in Chan/Proofs/InterfaceLaws Chan/Proofs/Fm10bExpandBranch ChanTest/Fm10bChoiceCases Chan/Proofs/CanonicalTowerExistence Chan/Proofs/CanonicalTowerHistory ChanTest/Fm10bParity ChanTest/Fm10bPerfect; do
case "$p" in *CanonicalTowerExistence|*CanonicalTowerHistory|*Fm10bParity|*Fm10bPerfect) go trial "$p";; esac
if [ -f "evidence/probe-patches/$p.lean" ]; then
 cp "evidence/probe-patches/$p.lean" "build/probe/$p.lean"
 go build/probe "$p" -o "$A/build/probe-lib/$p.olean"
fi
done
