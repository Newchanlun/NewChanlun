#!/bin/bash
set -euo pipefail
cd '/Volumes/AgentStorage/fm/tmp/fm-pre-w4-rev-fm31'
for f in Fm31Stmts Fm31Witnesses Fm31Stmts.revised Fm31Stmts.additions; do
  gh api "repos/Newchanlun/NewChanlun/contents/pack/w4-stmts/draft/$f.lean?ref=785eb72b1cff52e9242d0e34bbd25a08cbbf51d1" -H 'Accept: application/vnd.github.raw' > "input-$f.lean"
done
shasum -a 256 -c <<'SUM'
8e018f10e550f3263ce87b7db1886ea254055c016ed07c4879d7d142ccf9fcc8  input-Fm31Stmts.lean
773424703239ae01061bc4e471b24310ca01ac62f43b83b661a123a4042db730  input-Fm31Witnesses.lean
23cb2cc69074671a9ce245b765f08df4184f09e0fed07f0b931156367fab0f57  input-Fm31Stmts.revised.lean
091cf0d7a2ebbe7fff76b406b6e6199ec828745390057acb55975e2805d53590  input-Fm31Stmts.additions.lean
SUM
gh api 'repos/Newchanlun/NewChanlun/contents/pre-research/fm-pre-w4-cex-fm31/REPORT.md?ref=0f65d47beb24a29c94b6572ceaf0df3d89427613' -H 'Accept: application/vnd.github.raw' > input-prior-report.md
gh api 'repos/Newchanlun/NewChanlun/issues/2650' --jq .body > input-issue.md
