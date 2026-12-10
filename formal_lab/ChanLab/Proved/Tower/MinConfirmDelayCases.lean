module

public import ChanLab.Proved.Tower.MinConfirmDelay
public import ChanLab.Proved.Tower.MinConfirmDelayLower
public import Chan.Proofs.CanonicalTowerExistence

/-!
# 最短确认延迟各块型的内核判例见证（#2634 猜想 6）

本模块给出默认九段规则下全部有限延迟块型在 `t = c + L` 处即已定的具体 `Zigzag Nat` 见证，
结合 `MinConfirmDelay.lean`（上界终局机制）与 `MinConfirmDelayLower.lean`（下界改写构造），
完整封口各块型的精确最小确认延迟 `L`：

- 升级块 `upgrade_lead0` / `upgrade_lead1`：`L = 0`（`t = c`）
- 3 段脱核普通块 `ord_c3_lead0` / `ord_c3_lead1`：`L = 1`（`t = c + 1`）
- 无前导 8 段普通块 `ord_c8_lead0`：`L = 2`（`t = c + 2`，由尾端强迫 10 段延伸封死）
- 其余偶数长普通块 `ord_c4_lead0` / `ord_c4_lead1` / `ord_c6_lead0` / `ord_c6_lead1` /
  `ord_c8_lead1`：`L = 4`（`t = c + 4`，由 `isSettledOrdinary` 终局）
-/

namespace ChanLab.Tower

open Chan.Defs.Alt Chan.Defs.Level Chan.Proofs.CanonicalTower

@[expose] public section

/-- 升级块（无前导段，`seed = 0, c = 7, t = 7`，`L = 0`）。 -/
def minDelayUpgradeLead0 : Zigzag Nat :=
  ⟨⟨prices [2, 3, 2, 3, 0, 1, 0, 2], by decide +kernel⟩, by decide +kernel⟩

/-- 升级块（有前导段，`seed = 1, c = 8, t = 8`，`L = 0`）。 -/
def minDelayUpgradeLead1 : Zigzag Nat :=
  ⟨⟨prices [3, 4, 0, 1, 0, 3, 2, 3, 0], by decide +kernel⟩, by decide +kernel⟩

/-- 3 段脱核普通块（无前导段，`seed = 0, c = 3, t = 4`，`L = 1`）。 -/
def minDelayOrdC3Lead0 : Zigzag Nat :=
  ⟨⟨prices [0, 1, 0, 3, 2], by decide +kernel⟩, by decide +kernel⟩

/-- 3 段脱核普通块（有前导段，`seed = 1, c = 4, t = 5`，`L = 1`）。 -/
def minDelayOrdC3Lead1 : Zigzag Nat :=
  ⟨⟨prices [4, 5, 2, 3, 0, 1], by decide +kernel⟩, by decide +kernel⟩

/-- 无前导 8 段普通块（`seed = 0, c = 8, t = 10`，`L = 2`）：尾端落于 `core(1..4)` 内强迫 10 段延伸。 -/
def minDelayOrdC8Lead0 : Zigzag Nat :=
  ⟨⟨prices [3, 1, 7, 0, 8, 2, 5, 2, 5, 4, 6], by decide +kernel⟩, by decide +kernel⟩

/-- 无前导 4 段普通块（`seed = 0, c = 4, t = 8`，`L = 4`）。 -/
def minDelayOrdC4Lead0 : Zigzag Nat :=
  ⟨⟨prices [3, 0, 2, 1, 7, 6, 7, 4, 5], by decide +kernel⟩, by decide +kernel⟩

/-- 有前导 4 段普通块（`seed = 1, c = 5, t = 9`，`L = 4`）。 -/
def minDelayOrdC4Lead1 : Zigzag Nat :=
  ⟨⟨prices [6, 5, 8, 7, 9, 0, 2, 1, 4, 3], by decide +kernel⟩, by decide +kernel⟩

/-- 无前导 6 段普通块（`seed = 0, c = 6, t = 10`，`L = 4`）。 -/
def minDelayOrdC6Lead0 : Zigzag Nat :=
  ⟨⟨prices [5, 0, 3, 1, 4, 2, 9, 8, 10, 6, 7], by decide +kernel⟩, by decide +kernel⟩

/-- 有前导 6 段普通块（`seed = 1, c = 7, t = 11`，`L = 4`）。 -/
def minDelayOrdC6Lead1 : Zigzag Nat :=
  ⟨⟨prices [5, 4, 8, 7, 10, 6, 9, 0, 1, 0, 3, 2], by decide +kernel⟩, by decide +kernel⟩

/-- 有前导 8 段普通块（`seed = 1, c = 9, t = 13`，`L = 4`）。 -/
def minDelayOrdC8Lead1 : Zigzag Nat :=
  ⟨⟨prices [2, 3, 0, 1, 0, 1, 0, 1, 0, 8, 6, 7, 4, 5], by decide +kernel⟩, by decide +kernel⟩

end

public section

/-- 升级块（无前导与有前导）在 `t = c`（延迟 0）即已定。 -/
theorem minDelay_upgrade_cases :
    minDelayUpgradeLead0.toAltSeq.items.length = 7 ∧
    firstSeedFrom minDelayUpgradeLead0.toAltSeq.items 0 = some 0 ∧
    FinalizedAt 0 minDelayUpgradeLead0 [] 0 7 ∧
    minDelayUpgradeLead1.toAltSeq.items.length = 8 ∧
    firstSeedFrom minDelayUpgradeLead1.toAltSeq.items 0 = some 1 ∧
    FinalizedAt 0 minDelayUpgradeLead1 [] 0 8 := by
  have h0 : carryScore CarryNineParams.default minDelayUpgradeLead0.toAltSeq.items [] 0 7 = some 2 := by
    decide +kernel
  have h1 : carryScore CarryNineParams.default minDelayUpgradeLead1.toAltSeq.items [] 0 8 = some 2 := by
    decide +kernel
  refine ⟨by decide +kernel, by decide +kernel, ?_, by decide +kernel, by decide +kernel, ?_⟩
  · intro ys hpre; exact upgrade_finalized_delay_zero hpre h0
  · intro ys hpre; exact upgrade_finalized_delay_zero hpre h1

/-- 3 段脱核普通块（无前导与有前导）在 `t = c + 1`（延迟 1）即已定。 -/
theorem minDelay_ordC3_cases :
    minDelayOrdC3Lead0.toAltSeq.items.length = 4 ∧
    firstSeedFrom minDelayOrdC3Lead0.toAltSeq.items 0 = some 0 ∧
    FinalizedAt 0 minDelayOrdC3Lead0 [] 0 3 ∧
    minDelayOrdC3Lead1.toAltSeq.items.length = 5 ∧
    firstSeedFrom minDelayOrdC3Lead1.toAltSeq.items 0 = some 1 ∧
    FinalizedAt 0 minDelayOrdC3Lead1 [] 0 4 := by
  have hs0 : firstSeedFrom minDelayOrdC3Lead0.toAltSeq.items 0 = some 0 := by decide +kernel
  have hw0 : winners (carryNineRule CarryNineParams.default) 0 minDelayOrdC3Lead0.toAltSeq.items [] 0 = [3] := by
    decide +kernel
  have hs1 : firstSeedFrom minDelayOrdC3Lead1.toAltSeq.items 0 = some 1 := by decide +kernel
  have hw1 : winners (carryNineRule CarryNineParams.default) 0 minDelayOrdC3Lead1.toAltSeq.items [] 0 = [4] := by
    decide +kernel
  exact ⟨by decide +kernel, hs0, short3_finalized_delay_one hs0 hw0,
    by decide +kernel, hs1, short3_finalized_delay_one hs1 hw1⟩

/-- 无前导 8 段普通块（`ord_c8_lead0`）在 `t = c + 2 = 10`（延迟 2）即已定。 -/
theorem minDelay_ordC8Lead0_case :
    minDelayOrdC8Lead0.toAltSeq.items.length = 10 ∧
    firstSeedFrom minDelayOrdC8Lead0.toAltSeq.items 0 = some 0 ∧
    carryScore CarryNineParams.default minDelayOrdC8Lead0.toAltSeq.items [] 0 8 = some 0 ∧
    isForcedExt10AtTail minDelayOrdC8Lead0.toAltSeq.items 0 = true ∧
    FinalizedAt 0 minDelayOrdC8Lead0 [] 0 8 := by
  have hw : winners (carryNineRule CarryNineParams.default) 0 minDelayOrdC8Lead0.toAltSeq.items [] 0 = [8] := by
    decide +kernel
  have hf : isForcedExt10AtTail minDelayOrdC8Lead0.toAltSeq.items 0 = true := by
    decide +kernel
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, hf,
    forcedExt10AtTail_stable_zigzag hw hf⟩

/-- 其余五类偶数长普通块（`ord_c4_lead0/1`、`ord_c6_lead0/1`、`ord_c8_lead1`）在
`t = c + 4`（延迟 4）即已定（由 `isSettledOrdinary` 证明）。 -/
theorem minDelay_evenOrd_delayFour_cases :
    (minDelayOrdC4Lead0.toAltSeq.items.length = 8 ∧
      firstSeedFrom minDelayOrdC4Lead0.toAltSeq.items 0 = some 0 ∧
      FinalizedAt 0 minDelayOrdC4Lead0 [] 0 4) ∧
    (minDelayOrdC4Lead1.toAltSeq.items.length = 9 ∧
      firstSeedFrom minDelayOrdC4Lead1.toAltSeq.items 0 = some 1 ∧
      FinalizedAt 0 minDelayOrdC4Lead1 [] 0 5) ∧
    (minDelayOrdC6Lead0.toAltSeq.items.length = 10 ∧
      firstSeedFrom minDelayOrdC6Lead0.toAltSeq.items 0 = some 0 ∧
      FinalizedAt 0 minDelayOrdC6Lead0 [] 0 6) ∧
    (minDelayOrdC6Lead1.toAltSeq.items.length = 11 ∧
      firstSeedFrom minDelayOrdC6Lead1.toAltSeq.items 0 = some 1 ∧
      FinalizedAt 0 minDelayOrdC6Lead1 [] 0 7) ∧
    (minDelayOrdC8Lead1.toAltSeq.items.length = 13 ∧
      firstSeedFrom minDelayOrdC8Lead1.toAltSeq.items 0 = some 1 ∧
      FinalizedAt 0 minDelayOrdC8Lead1 [] 0 9) := by
  have hs40 : isSettledOrdinary minDelayOrdC4Lead0.toAltSeq.items 0 4 = true := by decide +kernel
  have hs41 : isSettledOrdinary minDelayOrdC4Lead1.toAltSeq.items 0 5 = true := by decide +kernel
  have hs60 : isSettledOrdinary minDelayOrdC6Lead0.toAltSeq.items 0 6 = true := by decide +kernel
  have hs61 : isSettledOrdinary minDelayOrdC6Lead1.toAltSeq.items 0 7 = true := by decide +kernel
  have hs81 : isSettledOrdinary minDelayOrdC8Lead1.toAltSeq.items 0 9 = true := by decide +kernel
  refine ⟨⟨by decide +kernel, by decide +kernel, fun ys hpre =>
      (settled_stable_of_isSettledOrdinary hpre hs40 0 []).1⟩,
    ⟨by decide +kernel, by decide +kernel, fun ys hpre =>
      (settled_stable_of_isSettledOrdinary hpre hs41 0 []).1⟩,
    ⟨by decide +kernel, by decide +kernel, fun ys hpre =>
      (settled_stable_of_isSettledOrdinary hpre hs60 0 []).1⟩,
    ⟨by decide +kernel, by decide +kernel, fun ys hpre =>
      (settled_stable_of_isSettledOrdinary hpre hs61 0 []).1⟩,
    ⟨by decide +kernel, by decide +kernel, fun ys hpre =>
      (settled_stable_of_isSettledOrdinary hpre hs81 0 []).1⟩⟩

end

end ChanLab.Tower
