#!/usr/bin/env bash
set -euo pipefail

TASK_DIR="/Volumes/AgentStorage/fm/tmp/fm-pre-w4-draft-fm24"
TMP_AX="/tmp/fm24_check_axioms.lean"

# 1) 检查 Fm24Witnesses.lean 全部 17 条定理的 #print axioms
cp "$TASK_DIR/Fm24Witnesses.lean" "$TMP_AX"
cat >> "$TMP_AX" <<'EOF'

#print axioms ChanTest.TrendTypeWitnesses.wit_zero_center_classify_none
#print axioms ChanTest.TrendTypeWitnesses.wit_touching_zZone_classify_none
#print axioms ChanTest.TrendTypeWitnesses.wit_mixed_direction_classify_none
#print axioms ChanTest.TrendTypeWitnesses.wit_all_down_seed_still_uptrend
#print axioms ChanTest.TrendTypeWitnesses.wit_altSeq_six_segs_uptrend_tight
#print axioms ChanTest.TrendTypeWitnesses.wit_zigzag_seven_segs_uptrend_tight
#print axioms ChanTest.TrendTypeWitnesses.wit_trendFormingProspect_six_segs_tight
#print axioms ChanTest.TrendTypeWitnesses.wit_dual_swaps_uptrend_downtrend_and_keeps_consolidation
#print axioms ChanTest.TrendTypeWitnesses.wit_decomp_three_segs_consolidation_tight
#print axioms ChanTest.TrendTypeWitnesses.wit_no_seed_no_classified_block
#print axioms ChanTest.TrendTypeWitnesses.wit_next_block_exists_instance
#print axioms ChanTest.TrendTypeWitnesses.wit_three_blocks_zigzag_overlap_gives_higher_center
#print axioms ChanTest.TrendTypeWitnesses.wit_three_blocks_zigzag_disjoint_no_higher_center
#print axioms ChanTest.TrendTypeWitnesses.wit_three_segs_overlap13_without_adjacent_no_higher_center
#print axioms ChanTest.TrendTypeWitnesses.wit_core_disjoint_zZone_overlap_not_trend
#print axioms ChanTest.TrendTypeWitnesses.wit_alternation_no_successor_counterexample
#print axioms ChanTest.TrendTypeWitnesses.wit_alternation_same_kind_adjacent_blocks
EOF

echo "=== 1. Fm24Witnesses 17 条定理 #print axioms ==="
bash "$TASK_DIR/run_lean.sh" "$TMP_AX"
rm -f "$TMP_AX"

# 2) 核对 Fm24Stmts 所有 13 条带前提陈述的前提均可由 Fm24Witnesses 实例满足
TMP_PRE="/tmp/fm24_check_premises.lean"
# 去掉 module 与第二份文件的 header 合并成单文件核对
{
  echo "import Chan.Defs.Level.TrendType"
  echo "import Chan.Defs.Level.CarryNine"
  echo "import Chan.Defs.Alt.Zigzag"
  grep -vE '^(module|public import|@\[expose\] public section|public section|end$)' "$TASK_DIR/Fm24Stmts.lean" | sed 's/^end Chan.Proofs.TrendTypeBasics/end Chan.Proofs.TrendTypeBasics/'
  grep -vE '^(module|public import|@\[expose\] public section|public section)' "$TASK_DIR/Fm24Witnesses.lean"
  cat <<'EOF'

section PremiseChecks
open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Chan.Proofs.TrendTypeBasics ChanTest.TrendTypeWitnesses

-- 1. classifyTrend_eq_none_of_adjacent_overlaps
example : classifyTrend finTouchHull6 = none :=
  classifyTrend_eq_none_of_adjacent_overlaps finTouchHull6 (z1 := touchC1) (z2 := touchC2)
    (by decide +kernel) (by decide +kernel)

-- 2. classifyTrend_eq_none_of_mixed_direction
example : classifyTrend finMixed9 = none :=
  classifyTrend_eq_none_of_mixed_direction finMixed9
    (u1 := mixedC1) (u2 := mixedC2) (d1 := mixedC2) (d2 := mixedC3)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

-- 3. classifyTrend_existsUnique_of_isSome
example : ∃! k : TrendKind, classifyTrend finConsol3 = some k :=
  classifyTrend_existsUnique_of_isSome finConsol3 (by decide +kernel)

-- 4. classifyTrend_trichotomy_of_isSome
example :
    (classifyTrend finAltUp6 = some .consolidation ∧
      classifyTrend finAltUp6 ≠ some .uptrend ∧ classifyTrend finAltUp6 ≠ some .downtrend) ∨
    (classifyTrend finAltUp6 = some .uptrend ∧
      classifyTrend finAltUp6 ≠ some .consolidation ∧ classifyTrend finAltUp6 ≠ some .downtrend) ∨
    (classifyTrend finAltUp6 = some .downtrend ∧
      classifyTrend finAltUp6 ≠ some .consolidation ∧ classifyTrend finAltUp6 ≠ some .uptrend) :=
  classifyTrend_trichotomy_of_isSome finAltUp6 (by decide +kernel)

-- 5. trend_len_ge_six
example : 6 ≤ finAltUp6.stop - finAltUp6.first :=
  trend_len_ge_six finAltUp6 (Or.inl (by decide +kernel))

-- 6. trend_len_ge_seven_of_zigzag
example : 7 ≤ finZigzagUp7WithGapSeg.stop - finZigzagUp7WithGapSeg.first :=
  trend_len_ge_seven_of_zigzag zigzagUp7 finZigzagUp7WithGapSeg (Or.inl (by decide +kernel))

-- 7. trendFormingProspect_atCut_ge_six
example : prospect6C1.start + 6 ≤ 6 ∧ 6 ≤ prospect6.toAltSeq.items.length :=
  trendFormingProspect_atCut_ge_six (d := .up) (by decide +kernel)

-- 8. classifyTrend_dual_of_centers
example : classifyTrend finAltUp6Dual = (classifyTrend finAltUp6).map TrendKind.dual :=
  classifyTrend_dual_of_centers finAltUp6 finAltUp6Dual rfl

-- 9. classifyTrend_isSome_imp_len_ge_three
example : 3 ≤ finConsol3.stop - finConsol3.first :=
  classifyTrend_isSome_imp_len_ge_three finConsol3 (by decide +kernel)

-- 10. next_classified_block_exists_of_canSeed
example : ∃ b' : Finished twoConsol6, b'.first = finTC6First.stop ∧ (classifyTrend b').isSome = true :=
  next_classified_block_exists_of_canSeed finTC6First ⟨3, by decide, by decide +kernel⟩

-- 11. three_segs_canSeed_iff_of_adjacent_overlaps
example :
    let s1 := (BlockRule.coarsen zzNineOverlap.toAltSeq.items znoB1.first znoB1.stop .firstSegment).get (by decide +kernel)
    let s2 := (BlockRule.coarsen zzNineOverlap.toAltSeq.items znoB2.first znoB2.stop .firstSegment).get (by decide +kernel)
    let s3 := (BlockRule.coarsen zzNineOverlap.toAltSeq.items znoB3.first znoB3.stop .firstSegment).get (by decide +kernel)
    CanSeedCenter [s1, s2, s3] 0 = true ↔ overlaps s1.range s3.range := by
  dsimp only
  exact three_segs_canSeed_iff_of_adjacent_overlaps _ _ _ (by decide +kernel) (by decide +kernel)

-- 12. three_consecutive_blocks_higher_center_iff_of_zigzag
example :
    let s1 := (BlockRule.coarsen zzNineOverlap.toAltSeq.items znoB1.first znoB1.stop .firstSegment).get (by decide +kernel)
    let s2 := (BlockRule.coarsen zzNineOverlap.toAltSeq.items znoB2.first znoB2.stop .firstSegment).get (by decide +kernel)
    let s3 := (BlockRule.coarsen zzNineOverlap.toAltSeq.items znoB3.first znoB3.stop .firstSegment).get (by decide +kernel)
    (Center.window? [s1, s2, s3] 0 3).isSome = true ↔ overlaps s1.range s3.range := by
  dsimp only
  exact three_consecutive_blocks_higher_center_iff_of_zigzag
    zzNineOverlap .firstSegment znoB1 znoB2 znoB3 rfl rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

-- 13. classifyTrend_eq_none_of_adjacent_expandsWith
example : classifyTrend finCoreDisjointZZoneOverlap6 = none :=
  classifyTrend_eq_none_of_adjacent_expandsWith finCoreDisjointZZoneOverlap6
    (z1 := cdzoC1) (z2 := cdzoC2)
    (by decide +kernel) (by decide +kernel)

end PremiseChecks
EOF
} > "$TMP_PRE"

echo ""
echo "=== 2. Fm24Stmts 全部 13 条带前提陈述的前提满足实例核验 ==="
bash "$TASK_DIR/run_lean.sh" "$TMP_PRE" 2>&1 | grep -v "declaration uses \`sorry\`" || true
rm -f "$TMP_PRE"
echo "前提满足性与公理核验完成。"
