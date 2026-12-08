#!/usr/bin/env bash
set -euo pipefail

REPO=/var/tmp/fm-pre-w4-cex-fm23/repo
WORK=/var/tmp/fm-pre-w4-cex-fm23/work
OUT=/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm23
export FM_TMPDIR=/var/tmp/fm-pre-w4-cex-fm23/tmp
mkdir -p "$WORK" "$FM_TMPDIR"

cp "$OUT/inputs/Fm23Stmts.lean" "$WORK/Fm23Stmts.lean"
cp "$OUT/inputs/Fm23Witnesses.lean" "$WORK/Fm23Witnesses.lean"

source "$REPO/scripts/fm_env.sh"
cd "$REPO/formal_math"

echo "=== 1. 类型检查 Fm23Stmts.lean ==="
lake env lean "$WORK/Fm23Stmts.lean" 2>&1 | tee "$OUT/logs/typecheck_stmts.log"

echo "=== 2. 内核检查 Fm23Witnesses.lean ==="
lake env lean "$WORK/Fm23Witnesses.lean" 2>&1 | tee "$OUT/logs/typecheck_witnesses.log"

echo "=== 3. 禁用构造扫描 ==="
grep -n -E '\b(native_decide|axiom|unsafe|implemented_by|set_option)\b' "$WORK/Fm23Stmts.lean" "$WORK/Fm23Witnesses.lean" || echo "NONE_FOUND"

echo "=== 4. 见证 #print axioms 与主干符号签名检查 ==="
cat > "$WORK/check_axioms_and_trunk.lean" << 'EOF'
import Chan.Proofs.LevelTowerBasics

-- 顺带打印主干已有关键声明签名
#check @Chan.Defs.Level.InterfaceLaws
#check @Chan.Defs.Level.CarryBoundedProp
#check @Chan.Defs.Level.BlockLengthBounded
#check @Chan.Defs.Level.noCapRule
#check @Chan.Defs.Level.sameLevelRule
#check @Chan.Proofs.InterfaceLaws.nocap_interfaceLaws
#check @Chan.Proofs.InterfaceLaws.sameLevel_interfaceLaws
#check @Chan.Proofs.InterfaceLaws.sameLevel_zero_interfaceLaws
#check @Chan.Proofs.InterfaceLaws.sameLevel_carry_interfaceLaws
#check @Chan.Proofs.InterfaceLaws.sameLevel_nocap_interfaceLaws
#check @Chan.Proofs.CanonicalTower.sameCuts_of_localCanonical
#check @Chan.Proofs.CanonicalTower.localCanonical_sameLevel_unique
#check @Chan.Proofs.CanonicalTower.localCanonical_sameLevel_zero_unique
#check @Chan.Proofs.CanonicalTower.localCanonical_sameLevel_carry_param_unique
#check @Chan.Proofs.CanonicalTower.localCanonical_sameLevel_nocap_unique
#check @Chan.Proofs.CanonicalTower.History.legacy_sameCuts_of_local
#check @Chan.Proofs.CanonicalTower.History.legacy_missing_sameLevel0_nocap
#check @Chan.Proofs.CanonicalTower.History.legacy_missing_sameLevel0_any
#check @Chan.Proofs.CanonicalTower.History.empty_localCanonical_sameLevel0_bS
#check @Chan.Proofs.LevelTowerBasics.DepthShiftRank
#check @Chan.Proofs.LevelTowerBasics.DepthShiftAgreement
#check @Chan.Proofs.LevelTowerBasics.local_canonical_restart_cuts_iff
EOF

lake env lean "$WORK/check_axioms_and_trunk.lean" 2>&1 | tee "$OUT/logs/trunk_signatures.log"

# 把见证文件复制后追加 #print axioms 检查全部 11 条见证
cp "$WORK/Fm23Witnesses.lean" "$WORK/Fm23WitnessesAxioms.lean"
cat >> "$WORK/Fm23WitnessesAxioms.lean" << 'EOF'

#print axioms ChanTest.SameLevelNoCapWitnesses.nocap_violates_carryBounded_9_and_10
#print axioms ChanTest.SameLevelNoCapWitnesses.osc9_nocap_empty_vs_carry_upgrade
#print axioms ChanTest.SameLevelNoCapWitnesses.sep5_general_altseq_minimal
#print axioms ChanTest.SameLevelNoCapWitnesses.sep6_zigzag_minimal
#print axioms ChanTest.SameLevelNoCapWitnesses.sep7_all_nonempty_minimal
#print axioms ChanTest.SameLevelNoCapWitnesses.sameLevel0_unseeded_head_legacy_vs_local
#print axioms ChanTest.SameLevelNoCapWitnesses.nocap_four_seg_continuous_breakout_no_block
#print axioms ChanTest.SameLevelNoCapWitnesses.nocap_four_seg_gap_breakout_no_block
#print axioms ChanTest.SameLevelNoCapWitnesses.sameLevel1_carry_27_unshifted_vs_shifted
#print axioms ChanTest.SameLevelNoCapWitnesses.sameLevel_shift_requires_subrule_match
#print axioms ChanTest.SameLevelNoCapWitnesses.sameLevel_shift_past_target_truncation_counterexample
EOF

lake env lean "$WORK/Fm23WitnessesAxioms.lean" 2>&1 | tee "$OUT/logs/witness_axioms.log"
