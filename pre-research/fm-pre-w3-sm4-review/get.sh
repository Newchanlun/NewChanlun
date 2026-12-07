#!/bin/bash
set -euo pipefail
api=repos/Newchanlun/NewChanlun
get() { gh api "$api/contents/$2?ref=$1" -H 'Accept: application/vnd.github.raw' > "$3"; }
get 073f1f8184bb3365c1c5d5845240042ba702daa2 pack/w3-sm4/PACK.md PACK.md
f=formal_math/Chan/Defs/Signal/RhythmTimeline.lean
get 96a02b8fd7967495fef592055b9db12e23bfcf23 "$f" F.lean
s=3379aa2a37c17328c740ff29833409b38db6e779
get "$s" pack/w3-stmts/draft/RhythmTimelineF3.lean F3.lean
get "$s" pack/w3-stmts/draft/Fm2596TimelineStmts3.lean Stmts.lean
n=../fm-pre-w3-sm4-blind-n/Newchanlun-NewChanlun-fa9999e
git -C "$n" rev-parse blind/w3-sm4-n
git -C "$n" show e95d7853b3a23f2ee9567f5ab7117c04946285c8:"$f" > N.lean
shasum -a 256 -c inputs.sha256
for rev in ed7c3de40132e1849169253e815ece6bcf7fbf2a d57c5b1a75fd9c688ab190a99a02995319bc9077; do
  gh api "$api/git/trees/$rev" --jq '.tree[] | select(.path=="formal_math") | .sha'
done
