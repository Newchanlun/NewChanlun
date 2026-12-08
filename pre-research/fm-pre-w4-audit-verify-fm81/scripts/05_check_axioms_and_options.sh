#!/usr/bin/env bash
set -euo pipefail

WORKDIR="/var/tmp/fm-pre-w4-audit-verify-fm81"
REPO="$WORKDIR/repo"
FM="$REPO/formal_math"

cd "$FM"
source "$REPO/scripts/fm_env.sh"

# 1. #print axioms 检查全部 20 条草稿定理
AXIOM_FILE="$WORKDIR/check_axioms.lean"
cat > "$AXIOM_FILE" <<'LEANEOF'
import Chan.Audit.Math.SegmentBoundaryRefutation
import Chan.Audit.Math.PrecisionRefutation
import Chan.Audit.Separation.PenRuleSeparation
import Chan.Audit.Separation.SegmentRuleSeparation
import Chan.Audit.Cases.SegmentStandardizationCase

#print axioms Chan.Audit.Math.SegmentBoundaryRefutation.case1_boundary_results
#print axioms Chan.Audit.Math.SegmentBoundaryRefutation.refute_b6_case1IgnoreBoundaryBanEquivLiteral

#print axioms Chan.Audit.Math.PrecisionRefutation.approxEq_three_quotes
#print axioms Chan.Audit.Math.PrecisionRefutation.refute_b8_approxEqEquivalenceTransitivityRequirement
#print axioms Chan.Audit.Math.PrecisionRefutation.refute_b8_for_every_positive_tol
#print axioms Chan.Audit.Math.PrecisionRefutation.precision_changes_pen_on_synthetic_quotes

#print axioms Chan.Audit.Separation.PenRuleSeparation.mainline_old_new_pen
#print axioms Chan.Audit.Separation.PenRuleSeparation.literal_old_new_pen
#print axioms Chan.Audit.Separation.PenRuleSeparation.b7_oldNewPenRuleSeparated_witness
#print axioms Chan.Audit.Separation.PenRuleSeparation.six_bar_carrier_difference
#print axioms Chan.Audit.Separation.PenRuleSeparation.plan_p1_2_six_raw_bars_not_six_between_extrema
#print axioms Chan.Audit.Separation.PenRuleSeparation.plan_p1_2_merged_six_new_not_old

#print axioms Chan.Audit.Separation.SegmentRuleSeparation.w9_confirm_controls
#print axioms Chan.Audit.Separation.SegmentRuleSeparation.w9pivot_same_confirmation_different_pivots
#print axioms Chan.Audit.Separation.SegmentRuleSeparation.w9_start_changes_open_cut
#print axioms Chan.Audit.Separation.SegmentRuleSeparation.rollback_priority_on_same_pen
#print axioms Chan.Audit.Separation.SegmentRuleSeparation.locked_literal_keeps_breaking_pen
#print axioms Chan.Audit.Separation.SegmentRuleSeparation.plan_no_gap_third_pen_does_not_revive_mainline
#print axioms Chan.Audit.Separation.SegmentRuleSeparation.plan_p1_1_containment_direction

#print axioms Chan.Audit.Cases.SegmentStandardizationCase.mainline_actual_joint_not_standardized_joint
LEANEOF

echo "=== PRINT AXIOMS ==="
lake env lean "$AXIOM_FILE"

# 2. 不修改原草稿，在临时文件中测试去掉局部 set_option 后是否能过默认上限
echo "=== TEST WITHOUT LOCAL set_option (READ-ONLY PROBE) ==="
TMP_PROBE="$WORKDIR/probe_no_opts"
mkdir -p "$TMP_PROBE"
for rel in \
  "Chan/Audit/Math/SegmentBoundaryRefutation.lean" \
  "Chan/Audit/Separation/SegmentRuleSeparation.lean" \
  "Chan/Audit/Cases/SegmentStandardizationCase.lean"; do
  base="$(basename "$rel")"
  grep -vE '^set_option ' "$rel" > "$TMP_PROBE/$base"
  echo "--- Probe $rel without set_option ---"
  if lake env lean -D warningAsError=true "$TMP_PROBE/$base" 2>&1; then
    echo "RESULT($rel): PASS without set_option"
  else
    echo "RESULT($rel): FAIL without set_option"
  fi
done
