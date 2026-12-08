#!/bin/bash
# 核对正文「来源」与「差别」两节指向的镜像分支提交与目录
R=repos/Newchanlun/NewChanlun
while read -r sha dir; do
  st=$(gh api "$R/compare/$sha...wip/fm-pre-research-mirror" -q '.status + " behind_by=" + (.behind_by|tostring)' 2>&1)
  ls=$(gh api "$R/contents/pre-research/$dir?ref=$sha" -q '[.[].name]|join(",")' 2>&1 | cut -c1-200)
  echo "$sha $dir | $st | $ls"
done <<'EOF'
7a2ca5eed44e6b3be9a584812fb63d17e4e40208 fm-pre-w4-draft-fm21
9d2d8234ae176e61c8d47e4b4e1c7046bd396276 fm-pre-w4-cex-fm21
c69e680065c55a116f3f97ed5a60385d985c9ee8 fm-pre-w4-rev-fm21
eda66454eb932fe6ed9e2b5459d24a81dff2e096 fm-pre-w4-draft-fm31
0f65d47beb24a29c94b6572ceaf0df3d89427613 fm-pre-w4-cex-fm31
7773535cbc5ab9a2fbb5e06e478bce390f8918b8 fm-pre-w4-rev-fm31
18942645bada1c297d120294480edc2b2f04853b fm-pre-w4-draft-fm40c
3f519020ee2733c248684114c9a848cc33a12eef fm-pre-w4-cex-fm40c
e2d4d8bea68a0b103585cbda89019c99a5384496 fm-pre-w4-text-fm21
fa385702cfe216217c79cb9ae7a6ae0297555b23 fm-pre-w4-text-fm31
00096763b34a697b304341d32ce9214613a82be3 fm-pre-w4-text-fm40c
EOF
for b in proof/fm-w4-fm21 proof/fm-w4-fm31 proof/fm-w4-fm40c; do
  echo "$b $(gh api "$R/branches/$b" -q .commit.sha 2>&1)"
done
