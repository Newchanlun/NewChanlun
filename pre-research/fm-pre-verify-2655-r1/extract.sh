#!/bin/bash
# 在 Orb 内运行：取出七个入库文件与三个证明分支头上的对应文件
export GIT_PAGER=cat
T=/Volumes/AgentStorage/fm/tmp/fm-pre-verify-2655-r1
cd /var/tmp/fm-pre-verify-2655-r1/repo || exit 1
H=4c6eaaad7b45a932b32c9ea74e8132770e7f47f3
mkdir -p $T/head $T/pb
for f in Chan/Proofs/LevelTowerBasics.lean ChanTest/LevelTowerWitnesses.lean Chan/Proofs/FractalBasics.lean ChanTest/FractalBasicsWitnesses.lean Chan/Proofs/ForceSpecBasics.lean ChanTest/ForceSpecWitnesses.lean ChanTest/ForceSpecOnlineWitness.lean; do
  git show $H:formal_math/$f > $T/head/$(basename $f)
done
git fetch -q origin 6ab9a63baeaefb14eb906e08dd6bd6d98b8c53fd c17f1d275d11d0b90abeb2df2aa7538770f9dfef 22a039becba402843be6024780800b88de194b3d 2>/dev/null
echo "fetch=$?"
for c in 6ab9a63baeaefb14eb906e08dd6bd6d98b8c53fd c17f1d275d11d0b90abeb2df2aa7538770f9dfef 22a039becba402843be6024780800b88de194b3d; do
  echo "== $c"; git diff --name-status c0fee55a1bc7de5a157c81b8a39c31fadf63305e $c | head; git log -1 --format='%H %s' $c
done
for f in Chan/Proofs/LevelTowerBasics.lean ChanTest/LevelTowerWitnesses.lean; do git show 6ab9a63baeaefb14eb906e08dd6bd6d98b8c53fd:formal_math/$f > $T/pb/$(basename $f); done
for f in Chan/Proofs/FractalBasics.lean ChanTest/FractalBasicsWitnesses.lean; do git show c17f1d275d11d0b90abeb2df2aa7538770f9dfef:formal_math/$f > $T/pb/$(basename $f); done
for f in Chan/Proofs/ForceSpecBasics.lean ChanTest/ForceSpecWitnesses.lean; do git show 22a039becba402843be6024780800b88de194b3d:formal_math/$f > $T/pb/$(basename $f); done
wc -l $T/head/* $T/pb/*
