#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../checkout"
b=525dc7f3ebed4b5e2aadf1629c36eaa824402b84
h=4f151271be6c716cac7cea797d02f02b5a54b4cd
for c in "$b" "$h"; do
  git grep -n -E 'top.items|rule.ends' "$c" -- formal_math/Chan/Defs/Level/Canonical.lean
  git grep -n -E 'def parseSegments|alternateRanges .*map|go s.dir|\.map Segment.toSeg' "$c" -- formal_math/Chan/Defs/Base/Segment.lean
  git grep -n -A 13 -E 'def DivReturnsToCenter(Stmt|Hyp)' "$c" -- formal_math/Chan/Hypotheses/Dynamics.lean
done
git grep -n -E 'zigEnd =|zigStart|first_endpoints|\.exit ≠|\.exit = .*\.entry' "$h" -- formal_math/Chan/Defs/Alt formal_math/Chan/Proofs/RealEndpoints.lean
git grep -n -B 2 -A 3 -F '078:206' "$h" -- formal_math/Chan/Defs/Base/Segment.lean formal_math/formalization.yaml
nl -ba docs/chanlun/text/blog/078-第78课.md | sed -n '198,206p'
