#!/usr/bin/env bash
set -euo pipefail

OUT="/Volumes/AgentStorage/fm/tmp/fm-pre-w4-rev-fm41"
REPO="/var/tmp/fm-pre-w4-rev-fm41/repo/formal_math"

cp "$OUT/inputs/Fm41Witnesses.revised.lean" "$OUT/scripts/CheckSameHistoryWitness.lean"

cat << 'EOF' >> "$OUT/scripts/CheckSameHistoryWitness.lean"

section SameHistoryWitnessCheck
namespace ChanTest.DivergenceWitnesses

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Chan.Defs.Signal Chan.Defs.Dynamics Chan.Defs.Dynamics.DivGeometry Chan.Defs.Limits
open Chan.Proofs.DivergenceLimitsExtremeRef Chan.Proofs.ForceSpecBasics
open Chan.Audit.Separation.Fm82ThirdPoints
open ChanTest.SignalWitnesses

/-- 同一历史扩展尾段：`[12, 17]` 先回拉核上沿 12，随即刷新离开段高点 16 至 17。 -/
def sellTrendBreakTail : List ℚ := [12, 17]
def sellTrendBreakH : List ℚ := sellTrendH ++ sellTrendBreakTail
def sellTrendBreakSteps : List (Seg ℚ) := legs sellTrendBreakH
def sellTrendBreakC1 : Center ℚ := (Center.window? sellTrendBreakSteps 0 3).get (by decide +kernel)
def sellTrendBreakC2 : Center ℚ := (Center.window? sellTrendBreakSteps 4 7).get (by decide +kernel)

def sellTrendBreakFinished : Finished sellTrendBreakSteps where
  first := 0
  stop := 8
  bounded := by decide +kernel
  centers := [sellTrendBreakC1, sellTrendBreakC2]
  inside := by decide +kernel
  ordered := by decide +kernel
  accounted := by decide +kernel

def sellTrendBreakStage : Decomposition ℚ where
  depth := 1
  rule := fm41AnyBlockRule
  steps := sellTrendBreakSteps
  marks := [0, 8]
  ledger :=
    { validMarks := by decide +kernel
      price := fun i => DirectedEndpoints.fromSeg sellTrendBreakSteps[i.val]
      legal := by decide +kernel
      completed := [sellTrendBreakFinished]
      aligned := rfl
      centers := [sellTrendBreakC1, sellTrendBreakC2]
      chronological := sellTrendBreakFinished.ordered
      actual := by decide +kernel
      respectsCuts := by decide +kernel
      accounts := by
        intro b hb
        have he := List.mem_singleton.mp hb
        subst b
        decide +kernel
      origin := 8
      originBounded := by decide +kernel }
  closingDir? := fun i => sellTrendBreakSteps[i]?.map Seg.dir
  closingAtBase := fun h => by cases h

def sellTrendBreakFrame : DivFrame fm41AnyBlockRule 1 sellTrendBreakH where
  stage := sellTrendBreakStage
  atRule := rfl
  atDepth := rfl
  observed := fun i => by
    match i with
    | ⟨0, _⟩ => decide +revert
    | ⟨1, _⟩ => decide +revert
    | ⟨2, _⟩ => decide +revert
    | ⟨3, _⟩ => decide +revert
    | ⟨4, _⟩ => decide +revert
    | ⟨5, _⟩ => decide +revert
    | ⟨6, _⟩ => decide +revert
    | ⟨7, _⟩ => decide +revert
    | ⟨8, _⟩ => decide +revert
    | ⟨9, _⟩ => decide +revert
  chronological := by decide +kernel
  opened := none
  boundary := by intro j hj; simp at hj

def sellTrendBreakAnalysis : DivAnalysis fm41AnyBlockRule :=
  pairFrameAnalysis 1 sellTrendH sellTrendPreFrameAny sellTrendBreakH sellTrendBreakFrame

/-- 同历史边界见证（手给输入，不入本次合稿）：在同一完整历史 `sellTrendH ++ [12, 17]`、
同一延拓帧 `sellTrendBreakFrame` 与同一端点差配方 `sellTrendSpec` 上，
切点 8 的 `isFirstSell` 为 `true`（前缀 `sellTrendH` 的 `TrendDiv` 亦为 `true`），
但因尾段刷新高点 17 破坏 `DivConfirmed`，`confirmedCase?` 为 `none`（不是情形一）。 -/
theorem wit_sameHistory_firstSell_not_divergentExit :
    (sellTrendBreakAnalysis 1 (sellTrendH ++ sellTrendBreakTail)).map (fun f =>
      isFirstSell f.stage
        (divJudge ⟨pricePotential, .endpointDiff, .interiorOnly⟩ .strict (sellTrendH ++ sellTrendBreakTail)) 8) =
      some true ∧
    TrendDiv fm41AnyBlockRule sellTrendBreakAnalysis 1 0 sellTrendH .up sellTrendSpec .strict = true ∧
    DivConfirmed fm41AnyBlockRule sellTrendBreakAnalysis 1 0 sellTrendH sellTrendBreakTail .up sellTrendSpec .strict =
      false ∧
    confirmedCase? fm41AnyBlockRule sellTrendBreakAnalysis 1 0 sellTrendH sellTrendBreakTail .up sellTrendSpec .strict =
      none := by
  decide +kernel

#print axioms wit_sameHistory_firstSell_not_divergentExit

end ChanTest.DivergenceWitnesses
end SameHistoryWitnessCheck
EOF

cd "$REPO"
source ../scripts/fm_env.sh
lake env lean \
  -DautoImplicit=false \
  -DrelaxedAutoImplicit=false \
  -Dlinter.unusedVariables=true \
  "$OUT/scripts/CheckSameHistoryWitness.lean" \
  > "$OUT/logs/same_history_witness.log" 2>&1
echo "same_history_witness EXIT=$?"
