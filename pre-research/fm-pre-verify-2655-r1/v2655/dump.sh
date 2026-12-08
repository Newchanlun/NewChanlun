#!/bin/bash
# 在 Orb 内运行：编译冻结副本，再分别导出冻结侧与入库侧的常量表
cd /var/tmp/fm-pre-verify-2655-r1/repo || exit 1
source scripts/fm_env.sh >/dev/null || exit 1
cd formal_math || exit 1
cp /Volumes/AgentStorage/fm/tmp/fm-pre-verify-2655-r1/v2655/Dump.lean ChanExplore/V2655/Dump.lean
export LEAN_NUM_THREADS=4
lake build ChanExplore.V2655.Dump ChanExplore.V2655.Fm21Frozen ChanExplore.V2655.Fm21Witnesses ChanExplore.V2655.Fm31Frozen ChanExplore.V2655.Fm31Witnesses ChanExplore.V2655.Fm40cFrozen ChanExplore.V2655.Fm40cWitnesses ChanExplore.V2655.Fm40cOnlineWitness 2>&1 | grep -v 'declaration uses .sorry' | tail -30
echo "FROZEN_BUILD=${PIPESTATUS[0]}"
lake env lean /Volumes/AgentStorage/fm/tmp/fm-pre-verify-2655-r1/v2655/DriverFrozen.lean
echo "DUMP_FROZEN=$?"
lake env lean /Volumes/AgentStorage/fm/tmp/fm-pre-verify-2655-r1/v2655/DriverReal.lean
echo "DUMP_REAL=$?"
wc -l /var/tmp/fm-pre-verify-2655-r1/dump-*.tsv
cp /var/tmp/fm-pre-verify-2655-r1/dump-*.tsv /Volumes/AgentStorage/fm/tmp/fm-pre-verify-2655-r1/v2655/
