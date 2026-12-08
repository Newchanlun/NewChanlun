#!/usr/bin/env bash
# 在 Mac 侧取草稿与起草报告，核 SHA-256 后拷进 OrbStack 任务目录
set -euo pipefail
task=/var/tmp/fm-pre-w4-cex-fm50
out=/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm50
ref=71d887fd413ec160980edbc898dc7cf59bb67b6a
rref=eb557ae63a4532358c6127526d826593745b541e
mkdir -p "$out/inputs"
cd "$out/inputs"
for name in Fm50Stmts Fm50Witnesses; do
  gh api "repos/Newchanlun/NewChanlun/contents/pack/w4-stmts/draft/$name.lean?ref=$ref" \
    -H "Accept: application/vnd.github.raw" > "$name.lean"
done
gh api "repos/Newchanlun/NewChanlun/contents/pre-research/fm-pre-w4-draft-fm50/REPORT.md?ref=$rref" \
  -H "Accept: application/vnd.github.raw" > DRAFT-REPORT.md
printf '%s\n' \
  '471885c7748ec95c202bd2d360e9806054bd822a179f5a1ed51332ee855a13fd  Fm50Stmts.lean' \
  '6184a763653a6260c2044726c84ab01d77afbb82e62a9035491dd50e4646fd67  Fm50Witnesses.lean' |
  shasum -a 256 -c
shasum -a 256 DRAFT-REPORT.md
orb -m ubuntu mkdir -p "$task"
orb cp Fm50Stmts.lean Fm50Witnesses.lean "$task/"
