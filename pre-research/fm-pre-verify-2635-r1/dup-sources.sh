cd repo/formal_math
ls verification
find . -name statement-lock.json -not -path './.lake/*' -print
rg -n 'theorem (geom_spec|geom_loc|away_disjoint|geom_back|S3_F0|F0_spec|B1|B2|first_implies_geom|firstShapeCases|outerDropsHigh_found)' Chan* 
rg -n 'away_disjoint|geom_back|S3_F0|geom_spec|firstShapeCases|geom_loc|B1 |B2 |F0_spec|first_implies_geom' Chan/Proofs/CenterBasics.lean
head -c 2200 $(find verification -name statement-lock.json | head -1)
cat ../docs/chanlun/text/blog/054* | head -n 12
cat -n Chan/Proofs/StructImpulseBasics.lean | sed -n '935,949p'
cat -n ChanTest/StructImpulseWitnesses.lean | sed -n '188,224p'
cat ../formal_math/lakefile.toml | head -65
