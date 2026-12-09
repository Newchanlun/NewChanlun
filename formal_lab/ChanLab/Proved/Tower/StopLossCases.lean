module

public import ChanLab.Proved.Tower.AdjacentCenterRelPos
public import ChanLab.Proved.Tower.RewriteJumpBounds
public import ChanLab.Proved.Tower.ThirdDeparturePersist
public import ChanLab.Proved.Tower.RewriteDynamicsCases

/-!
# 结构止损位与信号失效内核判例（#2634 猜想第二批甲）

本模块以 `decide +kernel` 核验第二批甲全部锐度见证、最短反例与极值到达见证：
1. `stopLossTouchGG7`（7 段 `[1, 0, 2, 0, 3, 2, 3, 2]`）：猜想 1 锐度，前枢 `0..4` 满足 `ZD = 0, ZG = 1 < GG = 2`，
   离开段 3 之后所有端点（`[2, 3, 2]`）均严格高于 `ZG` 且不低于 `GG`（仅触及 `GG`），首块尾由 `4` 改写为 `7`；
2. `stopLossShortWindowGG9`（9 段 `[1, 0, 1, 0, 3, 0, 4, 3, 4, 3]`）：猜想 1 最紧价位锐度，
   较短窗口 `0..3` 的 `GG_3 = 1 < zMax(0..6)` 的 `GG_6 = 3`，离开段 5 之后所有端点严格高于 `GG_3` 仅触及 `GG_6`，首块尾由 `6` 改写为 `9`；
3. `stopLossSkipBackSeg7`（7 段 `[1, 0, 2, 0, 3, 2, 4, 3]`）：猜想 1 起点边界，跳过回试段终点 `p_5 = 2 = GG`、
   仅要求其后端点 `p_6 = 4, p_7 = 3 > GG` 不足以保护，首块尾仍由 `4` 改写为 `7`；
4. `coreReturnNoFail9`（9 段 `[1, 0, 1, 0, 5, 4, 5, 2, 3, 1]`）及其 5 段前缀 `coreReturnNoFail5`：
   猜想 2 绝对最短反例（3 到 8 段全量 250,666 条无反例），三买已确立于 `k = 3`，第 9 段终点 `1 ∈ [0, 1]` 落入核内，
   但后枢 `4..7` 早已脱核停延，首块尾仍为 `4` 且 `isSettledOrdinary = true` 永久锁定；
5. `adjacentSettledExp16`（16 段 `[0, 1, 0, 3, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0]`）：
   猜想 4 绝对最短反例（满足两终局块 `j_1 + 10 ≤ len ∧ j_2 + 10 ≤ len` 的理论最短长度即 16），
   规范行 `[3, 6, 15]`，前块 `0..3`（3 段脱核普通块）与后块首枢 `3..6` 满足 `relPos = .expansionUp`；
6. `adjacentOrd8Blocked22`（22 段）：即使排除 3 段脱核与升级块，前块 `0..8`（8 段脱核普通块）与后块首枢 `8..11`
   仍因 `blockExtWithin 9` 拦截（`extRun 1 = 10`）保持未合并，满足 `relPos = .expansionDown`；
7. `adjacentSettledCoresOverlap20`（20 段 `[1, 0, 2, 0, 3, 2, 3, 2, 3, 2, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5]`）：
   猜想 4 终局 `coresOverlap` 样例，规范行 `[7, 10, 19]`，前块为途径二升级块 `0..7`（末枢 `4..7` 核 `[2, 3]`），
   后块首枢 `7..10` 核同为 `[2, 3]`，`relPos = .coresOverlap`；
8. 猜想 5 精确界到达见证：复用 `delayNineWitness13` / `delayNineWitness14`，验证 `4 → 14` 达到 `D = 10`。
-/

namespace ChanLab.Tower

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open Chan.Proofs.CanonicalTower

@[expose] public section

/-- 猜想 1 锐度见证（7 段，仅触及 `GG = 2` 且全严格高于 `ZG = 1` 即改写 `4 → 7`）。 -/
def stopLossTouchGG7 : Zigzag Nat :=
  ⟨⟨prices [1, 0, 2, 0, 3, 2, 3, 2], by decide +kernel⟩, by decide +kernel⟩

/-- `stopLossTouchGG7` 的 5 段前缀（首块尾 `4`）。 -/
def stopLossTouchGG5 : Zigzag Nat :=
  ⟨⟨prices [1, 0, 2, 0, 3, 2], by decide +kernel⟩, by decide +kernel⟩

/-- 猜想 1 最紧价位见证（9 段，较短窗口 `0..3` 的 `GG_3 = 1 < GG_6 = 3`，所有点 `> GG_3` 仅触及 `GG_6` 即改写 `6 → 9`）。 -/
def stopLossShortWindowGG9 : Zigzag Nat :=
  ⟨⟨prices [1, 0, 1, 0, 3, 0, 4, 3, 4, 3], by decide +kernel⟩, by decide +kernel⟩

/-- `stopLossShortWindowGG9` 的 7 段前缀（首块尾 `6`）。 -/
def stopLossShortWindowGG7 : Zigzag Nat :=
  ⟨⟨prices [1, 0, 1, 0, 3, 0, 4, 3], by decide +kernel⟩, by decide +kernel⟩

/-- 猜想 1 起点边界见证（7 段，仅回试段终点 `p_5 = 2 = GG`，其后 `p_6 = 4, p_7 = 3 > GG`，仍改写 `4 → 7`）。 -/
def stopLossSkipBackSeg7 : Zigzag Nat :=
  ⟨⟨prices [1, 0, 2, 0, 3, 2, 4, 3], by decide +kernel⟩, by decide +kernel⟩

/-- 猜想 2 绝对最短反例（9 段，三买后第 9 段终点 `1 ∈ [0, 1]` 跌回核内但首块尾仍为 `4` 且永久终局）。 -/
def coreReturnNoFail9 : Zigzag Nat :=
  ⟨⟨prices [1, 0, 1, 0, 5, 4, 5, 2, 3, 1], by decide +kernel⟩, by decide +kernel⟩

/-- `coreReturnNoFail9` 的 5 段前缀（首块尾 `4`，向上三买确立于 `k = 3`）。 -/
def coreReturnNoFail5 : Zigzag Nat :=
  ⟨⟨prices [1, 0, 1, 0, 5, 4], by decide +kernel⟩, by decide +kernel⟩

/-- 猜想 4 绝对最短反例（16 段，相邻两终局块 `0..3`、`3..6` 满足 `relPos = .expansionUp`）。 -/
def adjacentSettledExp16 : Zigzag Nat :=
  ⟨⟨prices [0, 1, 0, 3, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0], by decide +kernel⟩, by decide +kernel⟩

/-- 猜想 4 块内 9 段界拦截反例（22 段，前块 `0..8` 为 8 段脱核普通块，因 `blockExtWithin 9 = false` 未合并，
与后块首枢 `8..11` 满足 `relPos = .expansionDown`）。 -/
def adjacentOrd8Blocked22 : Zigzag Nat :=
  ⟨⟨prices [26, 36, 15, 46, 7, 34, 17, 34, 0, 22, 16, 60, 53, 87, 72, 112, 86, 124, 123, 147, 127, 156, 124],
    by decide +kernel⟩, by decide +kernel⟩

/-- 猜想 4 终局 `coresOverlap` 样例（20 段，前块途径二升级块 `0..7` 末枢 `4..7` 与后块首枢 `7..10` 核同为 `[2, 3]`）。 -/
def adjacentSettledCoresOverlap20 : Zigzag Nat :=
  ⟨⟨prices [1, 0, 2, 0, 3, 2, 3, 2, 3, 2, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5],
    by decide +kernel⟩, by decide +kernel⟩

end

public section

/-- 内核见证 1：7 段折线 `stopLossTouchGG7` 证伪把严格 `> GG` 放宽为 `≥ GG`（或 `> ZG`）。 -/
theorem stopLossTouchGG7_kernel :
    stopLossTouchGG5.toAltSeq.items <+: stopLossTouchGG7.toAltSeq.items ∧
    walkRow (carryNineRule CarryNineParams.default) 0 stopLossTouchGG5.toAltSeq.items [] 0 = [4] ∧
    walkRow (carryNineRule CarryNineParams.default) 0 stopLossTouchGG7.toAltSeq.items [] 0 = [7] ∧
    firstSeedFrom stopLossTouchGG5.toAltSeq.items 0 = some 0 ∧
    ((Center.window? stopLossTouchGG5.toAltSeq.items 0 4).map fun z =>
      (z.core.lo, z.core.hi, z.zZone.hull.hi, z.departureIndex? .up stopLossTouchGG5.toAltSeq.items)) =
      some (0, 1, 2, some 3) ∧
    (stopLossTouchGG7.toAltSeq.items.drop 4).all (fun s => decide (2 ≤ s.range.lo)) = true ∧
    (stopLossTouchGG7.toAltSeq.items.drop 4).all (fun s => decide (1 < s.range.lo)) = true := by
  decide +kernel

/-- 内核见证 2：9 段折线 `stopLossShortWindowGG9` 证明前枢较短窗口 `GG_3 = 1` 不足以替代 `zMax` 的 `GG_6 = 3`。 -/
theorem stopLossShortWindowGG9_kernel :
    stopLossShortWindowGG7.toAltSeq.items <+: stopLossShortWindowGG9.toAltSeq.items ∧
    walkRow (carryNineRule CarryNineParams.default) 0 stopLossShortWindowGG7.toAltSeq.items [] 0 = [6] ∧
    walkRow (carryNineRule CarryNineParams.default) 0 stopLossShortWindowGG9.toAltSeq.items [] 0 = [9] ∧
    ((Center.window? stopLossShortWindowGG7.toAltSeq.items 0 3).map (·.zZone.hull.hi)) = some 1 ∧
    ((Center.window? stopLossShortWindowGG7.toAltSeq.items 0 6).map (·.zZone.hull.hi)) = some 3 ∧
    (stopLossShortWindowGG9.toAltSeq.items.drop 6).all (fun s => decide (1 < s.range.lo)) = true ∧
    (stopLossShortWindowGG9.toAltSeq.items.drop 6).all (fun s => decide (3 ≤ s.range.lo)) = true := by
  decide +kernel

/-- 内核见证 3：7 段折线 `stopLossSkipBackSeg7` 证明保护必须从回试段 `j` 起算，跳过回试段终点不够。 -/
theorem stopLossSkipBackSeg7_kernel :
    stopLossTouchGG5.toAltSeq.items <+: stopLossSkipBackSeg7.toAltSeq.items ∧
    walkRow (carryNineRule CarryNineParams.default) 0 stopLossTouchGG5.toAltSeq.items [] 0 = [4] ∧
    walkRow (carryNineRule CarryNineParams.default) 0 stopLossSkipBackSeg7.toAltSeq.items [] 0 = [7] ∧
    (stopLossSkipBackSeg7.toAltSeq.items.drop 5).all (fun s => decide (2 < s.zigEnd)) = true := by
  decide +kernel

/-- 内核见证 4：9 段绝对最短反例 `coreReturnNoFail9` 否证「跌回中枢即三买失败」。 -/
theorem coreReturnNoFail9_kernel :
    coreReturnNoFail5.toAltSeq.items <+: coreReturnNoFail9.toAltSeq.items ∧
    coreReturnNoFail9.toAltSeq.items.length = 9 ∧
    walkRow (carryNineRule CarryNineParams.default) 0 coreReturnNoFail5.toAltSeq.items [] 0 = [4] ∧
    walkRow (carryNineRule CarryNineParams.default) 0 coreReturnNoFail9.toAltSeq.items [] 0 = [4, 7] ∧
    firstSeedFrom coreReturnNoFail5.toAltSeq.items 0 = some 0 ∧
    ((Center.window? coreReturnNoFail5.toAltSeq.items 0 4).map fun z =>
      (z.core.lo, z.core.hi, z.departureIndex? .up coreReturnNoFail5.toAltSeq.items)) =
      some (0, 1, some 3) ∧
    ((coreReturnNoFail9.toAltSeq.items[8]?).map (·.zigEnd)) = some 1 ∧
    isSettledOrdinary coreReturnNoFail9.toAltSeq.items 0 4 = true := by
  decide +kernel

/-- 内核见证 5：16 段绝对最短反例 `adjacentSettledExp16` 否证「终局相邻两块不出现扩张关系」。 -/
theorem adjacentSettledExp16_kernel :
    adjacentSettledExp16.toAltSeq.items.length = 16 ∧
    walkRow (carryNineRule CarryNineParams.default) 0 adjacentSettledExp16.toAltSeq.items [] 0 = [3, 6, 15] ∧
    (match Center.window? adjacentSettledExp16.toAltSeq.items 0 3,
           Center.window? adjacentSettledExp16.toAltSeq.items 3 6 with
     | some z1, some z2 => some (relPos z1.zZone z2.zZone)
     | _, _ => none) = some .expansionUp := by
  decide +kernel

/-- 内核见证 6：22 段反例 `adjacentOrd8Blocked22` 证明即使前块是 8 段脱核普通块，
缺少 `blockExtWithin 9` 时仍可出现 `expansionDown`。 -/
theorem adjacentOrd8Blocked22_kernel :
    adjacentOrd8Blocked22.toAltSeq.items.length = 22 ∧
    walkRow (carryNineRule CarryNineParams.default) 0 adjacentOrd8Blocked22.toAltSeq.items [] 0 = [8, 11, 21] ∧
    carryClass CarryNineParams.default adjacentOrd8Blocked22.toAltSeq.items [] 0 8 = some 0 ∧
    blockExtWithin 9 (adjacentOrd8Blocked22.toAltSeq.items.extract 0 11) = false ∧
    (match Center.window? adjacentOrd8Blocked22.toAltSeq.items 0 8,
           Center.window? adjacentOrd8Blocked22.toAltSeq.items 8 11 with
     | some z1, some z2 => some (relPos z1.zZone z2.zZone)
     | _, _ => none) = some .expansionDown := by
  decide +kernel

/-- 内核见证 7：20 段样例 `adjacentSettledCoresOverlap20` 展示终局相邻两块出现 `coresOverlap`。 -/
theorem adjacentSettledCoresOverlap20_kernel :
    adjacentSettledCoresOverlap20.toAltSeq.items.length = 20 ∧
    walkRow (carryNineRule CarryNineParams.default) 0 adjacentSettledCoresOverlap20.toAltSeq.items [] 0 = [7, 10, 19] ∧
    carryClass CarryNineParams.default adjacentSettledCoresOverlap20.toAltSeq.items [] 0 7 = some 1 ∧
    (match Center.window? adjacentSettledCoresOverlap20.toAltSeq.items 4 7,
           Center.window? adjacentSettledCoresOverlap20.toAltSeq.items 7 10 with
     | some z1, some z2 => some (relPos z1.zZone z2.zZone)
     | _, _ => none) = some .coresOverlap := by
  decide +kernel

/-- 内核见证 8：14 段最小见证达到精确最远跳距 `D = 10`（`4 → 14`）。 -/
theorem rewriteJumpTenWitness14_kernel :
    delayNineWitness13.toAltSeq.items <+: delayNineWitness14.toAltSeq.items ∧
    (walkRow (carryNineRule CarryNineParams.default) 0 delayNineWitness13.toAltSeq.items [] 0).head? = some 4 ∧
    (walkRow (carryNineRule CarryNineParams.default) 0 delayNineWitness14.toAltSeq.items [] 0).head? = some 14 ∧
    14 - 4 = 10 := by
  have h := delayNineWitness14_kernel
  refine ⟨h.1, ?_, ?_, rfl⟩
  · rw [h.2.2.2.1]; rfl
  · rw [h.2.2.2.2.1]; rfl

end

end ChanLab.Tower
