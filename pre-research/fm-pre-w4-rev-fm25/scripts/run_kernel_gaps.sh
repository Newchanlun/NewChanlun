#!/usr/bin/env bash
set -euo pipefail

TC="/home/silencehan/.elan/toolchains/leanprover--lean4---v4.36.0/bin"
unset LEAN_SYSROOT
export PATH="${TC}:${PATH}"

WS="/var/tmp/fm-pre-w4-rev-fm25/formal_math"
SCRATCH="${WS}/ScratchRev"
LOGS="/Volumes/AgentStorage/fm/tmp/fm-pre-w4-rev-fm25/logs"
mkdir -p "$SCRATCH" "$LOGS"

cat > "${SCRATCH}/VerifyGapsAndWitnesses.lean" << 'EOF'
module

public import Chan.Defs.Signal.RhythmTimeline
public import Chan.Defs.Level.NoCap
public import Chan.Audit.Separation.Fm82ThirdPoints
public import Chan.Audit.Cases.Fm82BottomThirdSell

public section

namespace ScratchRev

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Chan.Defs.Signal
open Chan.Audit.Separation.Fm82ThirdPoints

def constTrueZ : StrengthJudge ℤ := fun _ _ _ _ => true
def constTrueQ : StrengthJudge ℚ := fun _ _ _ _ => true

/-! ### 缝隙 1 实算：classifyTrend 承认两枢紧邻趋势，firstPoint 要求中间至少一连接段 -/

/-- 最小 8 段严格交替折线：两枢 [0,4) 与 [4,7) 紧邻（prev.stop = 4 = z.start），末段 7 向下破核。 -/
def gap1MinPrices : List ℤ := [20, 24, 21, 23, 15, 18, 16, 19, 12]
def gap1MinSteps : List (Seg ℤ) := legs gap1MinPrices
def gap1MinZ1 : Center ℤ := (Center.window? gap1MinSteps 0 4).get (by decide +kernel)
def gap1MinZ2 : Center ℤ := (Center.window? gap1MinSteps 4 7).get (by decide +kernel)

def gap1MinRule : BlockRule.{0} where
  rank _ xs _ i j := if decide (i = 0 ∧ j = 8 ∧ j ≤ xs.length) then some 0 else none
  confirmed _ xs _ i j := decide (i = 0 ∧ j = 8 ∧ j ≤ xs.length)

def gap1MinFinished : Finished gap1MinSteps where
  first := 0
  stop := 8
  bounded := by decide +kernel
  centers := [gap1MinZ1, gap1MinZ2]
  inside := by decide +kernel
  ordered := by decide +kernel
  accounted := by decide +kernel

def gap1MinDecomp : Decomposition ℤ where
  depth := 1
  rule := gap1MinRule
  steps := gap1MinSteps
  marks := [0, 8]
  ledger :=
    { validMarks := by decide +kernel
      price := fun i => DirectedEndpoints.fromSeg gap1MinSteps[i.val]
      legal := by decide +kernel
      completed := [gap1MinFinished]
      aligned := rfl
      centers := [gap1MinZ1, gap1MinZ2]
      chronological := gap1MinFinished.ordered
      actual := by decide +kernel
      respectsCuts := by decide +kernel
      accounts := by
        intro b hb
        have he := List.mem_singleton.mp hb
        subst b
        decide +kernel
      origin := 8
      originBounded := by decide +kernel }
  closingDir? := fun i => gap1MinSteps[i]?.map Seg.dir
  closingAtBase := fun h => by cases h

theorem gap1_min_verified :
    gap1MinZ1.stop = 4 ∧ gap1MinZ2.start = 4 ∧
    gap1MinZ1.core.lo = 21 ∧ gap1MinZ1.core.hi = 23 ∧
    gap1MinZ1.zZone.hull.lo = 20 ∧ gap1MinZ1.zZone.hull.hi = 24 ∧
    gap1MinZ2.core.lo = 16 ∧ gap1MinZ2.core.hi = 18 ∧
    gap1MinZ2.zZone.hull.lo = 15 ∧ gap1MinZ2.zZone.hull.hi = 19 ∧
    classifyTrend gap1MinFinished = some .downtrend ∧
    gap1MinDecomp.closingDir? 7 = some .down ∧
    gap1MinDecomp.prices? 7 = some (19, 12) ∧
    firstExit gap1MinZ2 .down 12 = true ∧
    firstPoint gap1MinDecomp constTrueZ .up 8 = false ∧
    firstPoint gap1MinDecomp constTrueZ .down 8 = false := by
  decide +kernel

/-- 反例先行报告首例 [30, 34, 26, 33, 20, 21, 19, 21, 16, 17, 14] 复算。 -/
def gap1RepPrices : List ℤ := [30, 34, 26, 33, 20, 21, 19, 21, 16, 17, 14]
def gap1RepSteps : List (Seg ℤ) := legs gap1RepPrices
def gap1RepZ1 : Center ℤ := (Center.window? gap1RepSteps 0 4).get (by decide +kernel)
def gap1RepZ2 : Center ℤ := (Center.window? gap1RepSteps 4 8).get (by decide +kernel)

def gap1RepRule : BlockRule.{0} where
  rank _ xs _ i j := if decide (i = 0 ∧ j = 10 ∧ j ≤ xs.length) then some 0 else none
  confirmed _ xs _ i j := decide (i = 0 ∧ j = 10 ∧ j ≤ xs.length)

def gap1RepFinished : Finished gap1RepSteps where
  first := 0
  stop := 10
  bounded := by decide +kernel
  centers := [gap1RepZ1, gap1RepZ2]
  inside := by decide +kernel
  ordered := by decide +kernel
  accounted := by decide +kernel

def gap1RepDecomp : Decomposition ℤ where
  depth := 1
  rule := gap1RepRule
  steps := gap1RepSteps
  marks := [0, 10]
  ledger :=
    { validMarks := by decide +kernel
      price := fun i => DirectedEndpoints.fromSeg gap1RepSteps[i.val]
      legal := by decide +kernel
      completed := [gap1RepFinished]
      aligned := rfl
      centers := [gap1RepZ1, gap1RepZ2]
      chronological := gap1RepFinished.ordered
      actual := by decide +kernel
      respectsCuts := by decide +kernel
      accounts := by
        intro b hb
        have he := List.mem_singleton.mp hb
        subst b
        decide +kernel
      origin := 10
      originBounded := by decide +kernel }
  closingDir? := fun i => gap1RepSteps[i]?.map Seg.dir
  closingAtBase := fun h => by cases h

theorem gap1_report_example_verified :
    gap1RepZ1.stop = 4 ∧ gap1RepZ2.start = 4 ∧
    classifyTrend gap1RepFinished = some .downtrend ∧
    firstPoint gap1RepDecomp constTrueZ .up 10 = false ∧
    firstPoint gap1RepDecomp constTrueZ .down 10 = false := by
  decide +kernel

/-! ### 缝隙 2 实算：thirdAt 时序门排除离开段是成核第三段的形态 -/

def gap2Prices : List ℤ := [0, 1, 0, 3, 2]
def gap2Steps : List (Seg ℤ) := legs gap2Prices
def gap2Z : Center ℤ := (Center.window? gap2Steps 0 3).get (by decide +kernel)

def gap2Rule : BlockRule.{0} where
  rank _ xs _ i j := if decide (i = 0 ∧ j = 4 ∧ j ≤ xs.length) then some 0 else none
  confirmed _ xs _ i j := decide (i = 0 ∧ j = 4 ∧ j ≤ xs.length)

def gap2Finished : Finished gap2Steps where
  first := 0
  stop := 4
  bounded := by decide +kernel
  centers := [gap2Z]
  inside := by decide +kernel
  ordered := by decide +kernel
  accounted := by decide +kernel

def gap2Decomp : Decomposition ℤ where
  depth := 1
  rule := gap2Rule
  steps := gap2Steps
  marks := [0, 4]
  ledger :=
    { validMarks := by decide +kernel
      price := fun i => DirectedEndpoints.fromSeg gap2Steps[i.val]
      legal := by decide +kernel
      completed := [gap2Finished]
      aligned := rfl
      centers := [gap2Z]
      chronological := gap2Finished.ordered
      actual := by decide +kernel
      respectsCuts := by decide +kernel
      accounts := by
        intro b hb
        have he := List.mem_singleton.mp hb
        subst b
        decide +kernel
      origin := 0
      originBounded := by decide +kernel }
  closingDir? := fun i => gap2Steps[i]?.map Seg.dir
  closingAtBase := fun h => by cases h

theorem gap2_min_verified :
    gap2Z.start = 0 ∧ gap2Z.stop = 3 ∧
    gap2Z.core.lo = 0 ∧ gap2Z.core.hi = 1 ∧
    CanSeedCenter gap2Steps 0 = true ∧
    CanSeedCenter gap2Steps 1 = false ∧
    (Center.window? gap2Steps 0 4).isNone = true ∧
    classifyTrend gap2Finished = some .consolidation ∧
    gap2Z.thirdShapeAt .up gap2Steps 2 = true ∧
    gap2Z.firstShapeIndex? .up gap2Steps = some 2 ∧
    gap2Z.thirdAt .up gap2Steps 2 = false ∧
    gap2Z.destroyed gap2Steps = false ∧
    thirdGeometry gap2Decomp .up 4 = false ∧
    thirdPoint gap2Decomp .up 4 = false ∧
    phaseAt gap2Decomp 2 = some .transition ∧
    phaseAt gap2Decomp 3 = some .oscillation ∧
    phaseAt gap2Decomp 4 = some .departure ∧
    oscillationPoint gap2Decomp .up 4 = false ∧
    oscillationPoint gap2Decomp .down 4 = false := by
  decide +kernel

/-! ### 补充核查：oppThirdSell 账本的 accounted 性质与 completesUncapped -/

def oppPrices : List ℚ := [12, 16, 12, 15, 8, 13, 6, 9]
def oppSteps : List (Seg ℚ) := legs oppPrices
def oppZ0 : Center ℚ := (Center.window? oppSteps 0 3).get (by decide +kernel)
def oppZ1 : Center ℚ := (Center.window? oppSteps 0 6).get (by decide +kernel)
def oppZ2 : Center ℚ := (Center.window? oppSteps 3 6).get (by decide +kernel)

theorem opp_third_sell_accounting_check :
    completesUncapped oppSteps 0 7 = false ∧
    CanSeedCenter oppSteps 0 = true ∧
    CanSeedCenter oppSteps 1 = true ∧
    CanSeedCenter oppSteps 2 = true ∧
    CanSeedCenter oppSteps 3 = true ∧
    CanSeedCenter oppSteps 4 = true ∧
    -- 若把 [0, 7) 视为完成块：仅含 oppZ2 ([3,6)) 漏掉 CanSeedCenter 0；含 [oppZ0, oppZ2] 则全覆盖 0, 1, 2, 3, 4
    ([oppZ2].any (fun z => decide (0 < z.stop ∧ z.start < 3))) = false ∧
    (List.range 5).all (fun i => [oppZ0, oppZ2].any (fun z => decide (i < z.stop ∧ z.start < i + 3))) = true ∧
    (List.range 5).all (fun i => [oppZ1].any (fun z => decide (i < z.stop ∧ z.start < i + 3))) = true := by
  decide +kernel

end ScratchRev
EOF

cd "$WS"
lake env lean "${SCRATCH}/VerifyGapsAndWitnesses.lean" 2>&1 | tee "${LOGS}/verify_gaps_kernel.log"
echo "KERNEL_GAPS_OK"
