#!/bin/bash
set -eu
cd "$(dirname "$0")"
p=/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages
export LEAN_PATH="/tmp/fm-pre-verify-2569-r1/audited/.lake/build/lib/lean"
for d in "$p"/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$d"; done
lean="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"
"$lean" --version
for file in refute_b7_penDecompUniqueLiteral refute_b7_penOnlineStateAlwaysSomeLiteral; do
 rc=0; "$lean" -j2 "$file.lean" > "$file.原样.log" 2>&1 || rc=$?; echo "$file 原样 $rc"
done
mkdir -p 迁移副本
for file in refute_b7_penDecompUniqueLiteral refute_b7_penOnlineStateAlwaysSomeLiteral; do
 sed 's/^public import Chan.Audit.Literal.PenAndSegment$/public import Chan.Audit.Literal.MainlinePen/' "$file.lean" > "迁移副本/$file.lean"
 (cd 迁移副本; "$lean" -j2 -o "$file.olean" "$file.lean") > "$file.迁移.log" 2>&1
 echo "$file 仅改导入 0"
done
export LEAN_PATH="$PWD/迁移副本:$LEAN_PATH"
"$lean" -j2 公理.lean > 公理.log 2>&1; echo '公理读回 0'
"$lean" -j2 解析.lean > 解析.log 2>&1; echo '全名解析 0'
