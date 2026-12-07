set -eu
D=/Volumes/AgentStorage/fm/tmp/fm-pre-verify-2617-r1
cd /Volumes/AgentStorage/fm/work/verify-2617-r1
F=9bd14c19b444ebd06f910451252eff7a74404a38
mkdir -p "$D/orig"
git archive "$F" pack/w3-stmts | tar -x -C "$D/orig"
git show 08fa3fb38b3855a3a931156498f6269c9006f0db:pre-research/fm-pre-w3-sm-collide/formal_math/Collide.lean > "$D/orig/Collide.lean"
git show 7cd9d1d8d36ebdef53d23a55e5c401e7472e4641:pre-research/fm-pre-w3-sm-seal/formal_math/Hands.lean > "$D/orig/Hands.lean"
cd "$D/orig/pack/w3-stmts"
cat SHA256SUMS

