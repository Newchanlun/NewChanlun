#!/bin/bash
set -eu
repo=repos/Newchanlun/NewChanlun
get() { gh api "$repo/contents/$2?ref=$1" -H 'Accept: application/vnd.github.raw' > "$3"; }
get f9727dee3943c711deb6838a022442905007587a pack/w3-sm3/PACK.md PACK.md
get df19b5ad7c375e035e018c661099eddc32e18166 formal_math/Chan/Defs/Signal/RhythmTimeline.lean F.lean
s=7ea18e982a96eb1ada60448a464b089b083d52f3
get "$s" pack/w3-stmts/draft/Fm2596TimelineStmts2.lean Stmts.lean
n=../fm-pre-w3-sm3-blind-n/repo
git -C "$n" show a03be6aa71bce25cad47e413ca38f0c34f58c6ee:formal_math/Chan/Defs/Signal/RhythmTimeline.lean > N.lean
git -C "$n" rev-parse blind/w3-sm3-n
shasum -a 256 -c inputs.sha256
