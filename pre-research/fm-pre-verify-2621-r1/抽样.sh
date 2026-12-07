#!/bin/bash
set -eu
m=/Volumes/AgentStorage/fm/tmp/pre-research-mirror-git
a=894f38f8e4068461947aa7d81d44d27a53542eb9
b=7a1f2a262f7cc8a5834060a235c81ed34803286a
d=pre-research/fm-pre-w3-sm4-review/formal_math
s=pre-research/fm-pre-w3-sm4-seal2/formal_math
r="$HOME/OrbStack/ubuntu/var/tmp/verify-2621-r1"
echo "$a:$d/CoreProof.lean"
git -C "$m" show "$a:$d/CoreProof.lean" | sed -n '11,30p'
echo "$a:$d/Extra.lean"
git -C "$m" show "$a:$d/Extra.lean" | nl -ba
echo "$b:$s/SealTwo.lean"
git -C "$m" show "$b:$s/SealTwo.lean" | nl -ba
echo '入库对应片段'
git -C "$r" show HEAD:formal_math/Chan/Proofs/RhythmTimelineBasics.lean | sed -n '495,516p;613,639p;1064,1081p'
