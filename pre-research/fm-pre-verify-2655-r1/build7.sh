#!/bin/bash
# 在 Orb 内运行：编译本 PR 的七个模块
cd /var/tmp/fm-pre-verify-2655-r1/repo || exit 1
source scripts/fm_env.sh || exit 1
cd formal_math || exit 1
which lean lake
lean --version
export LEAN_NUM_THREADS=4
lake build --wfail Chan.Proofs.LevelTowerBasics ChanTest.LevelTowerWitnesses Chan.Proofs.FractalBasics ChanTest.FractalBasicsWitnesses Chan.Proofs.ForceSpecBasics ChanTest.ForceSpecWitnesses ChanTest.ForceSpecOnlineWitness
echo "BUILD_EXIT=$?"
