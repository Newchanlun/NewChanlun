#!/bin/bash
set -eu
cd "$(dirname "$0")"
m=/Volumes/AgentStorage/fm/tmp/pre-research-mirror-git
repo=repos/Newchanlun/NewChanlun
for item in 'pen 35a2e991b4efd4e6aa33032aa53d1e37ac346b91' 'audit 1f1b1fd085786178a8eaabfd9cbef79e1709ad90' 'land 85070d76c4e33ebed50e8d1bdbb649165b6a2553'; do
 read -r what rev <<< "$item"
 mkdir -p "sources/$what"
 git -C "$m" archive "$rev:pre-research/fm-pre-2560-$what" | tar -x -C "sources/$what"
done
git -C "$m" show a04d281f7fdb58560ea898604c252f7964b91477:pre-research/fm-pre-close-2321-audit/inventory/CLOSEOUT.md > 盘点.md
gh api "$repo/git/blobs/fafed21f9d3b10f19d39d32be9aea8473b8a9ae8" --jq .content | base64 -D > 裁定.md
gh api -H 'Accept: application/vnd.github.raw+json' "$repo/contents/formal_math/Chan/Defs/Base/Pen.lean?ref=261e5fa0bc583cd3558510e7e9c1bdc0eb220a5e" > 历史笔定义.lean
