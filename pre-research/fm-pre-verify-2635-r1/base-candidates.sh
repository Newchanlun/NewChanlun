cd repo/formal_math
grep -R -nE '^((public |private )?theorem) (geom_spec|geom_loc|away_disjoint|geom_back|S3_F0|F0_spec|B1|B2|first_implies_geom|firstShapeCases|outerDropsHigh_found) ' Chan* | head -45
grep -nE 'away_disjoint|geom_back|S3_F0|geom_spec|firstShapeCases|geom_loc|F0_spec|first_implies_geom' Chan/Proofs/CenterBasics.lean
head -c 500 statement-lock.json
grep -nE '(^theorem|^  [^ ]+ )' Chan/Proofs/CenterBasics.lean | grep -E 'thirdShapeAt|thirdAt|thirdBuy|thirdSell|destroyed|extendsWith' | head -120
cat -n Chan/Test.lean 2>/dev/null || true
cat -n Chan/Proofs/StructImpulseBasics.lean | sed -n '930,939p'
grep -E 'error:' /Volumes/AgentStorage/fm/tmp/fm-pre-verify-2635-r1/lean-*.log | head -15
