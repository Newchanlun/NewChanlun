#!/bin/bash
set -eu
repo=repos/Newchanlun/NewChanlun
get() {
 gh api "$repo/contents/$2?ref=$1" -H 'Accept: application/vnd.github.raw' > "$3"
}
f=7e27e5491227d3bc0df05e4dbf472f99f8aea0b3
get $f pack/w3-stmts/draft/RhythmTimelineF.lean RhythmTimelineF.lean
get $f pack/w3-stmts/draft/Fm2596TimelineStmts.lean Fm2596TimelineStmts.lean
cat > expected <<'EOF'
024602874dccd1f830280d29c0fd933a0cdd8854900141c1046b38ed71d79ffc  RhythmTimelineF.lean
5130dbcd304343642e3c1aed4f06d00016669d447569db75769597e80cbba823  Fm2596TimelineStmts.lean
EOF
shasum -a 256 -c expected
get 9449bb93292a8ae4d7db6a374eb05e5202389093 pre-research/fm-pre-w3-sm2-blind-n/repo/formal_math/Chan/Defs/Signal/RhythmTimeline.lean TimelineN.lean
get b81c03a9229956bc19ee227ddfda660c72cd4421 pack/w3-sm2/PACK.md PACK.md
gh api "$repo/issues/comments/7495099784" --jq '.body' > comment.md
mkdir -p collide
for file in Fixtures.lean Properties.lean Causal.lean Witnesses.lean REPORT.md; do
 get 1fcd3cf7539c18f4f25cb21aa1725b21f18aacde pre-research/fm-pre-w3-sm2-collide/$file collide/$file
done

