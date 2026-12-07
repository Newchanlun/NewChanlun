#!/bin/bash
set -eu
ref=4f82f0cae6de96866c9fad6a4d76fb91062998f4
for f in RhythmTimelineF{3,4}.lean Fm2596TimelineStmts{3,4}.lean; do
  gh api "repos/Newchanlun/NewChanlun/contents/pack/w3-stmts/draft/$f?ref=$ref" -H 'Accept: application/vnd.github.raw' > "$f"
done
shasum -a 256 -c inputs.sha256
wc -c RhythmTimelineF4.lean Fm2596TimelineStmts4.lean
