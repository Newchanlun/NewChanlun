module

public import ChanLab.Proved.Tower.TrendFormingCases

/-!
# 已否证：保护价位不可放宽为允许触及 `GG`（`≥ GG` 锐度否证，#2634 猜想第二批戊 (b) 锐度）

在修正版 (b)（从离开后回试段 `k + 1` 起全部段受保护价位约束）中，若把严格高于 `GG`（`GG < s.range.lo`）
放宽为不低于 `GG`（`GG ≤ s.range.lo`，允许相触），则结论 `relPos z.zZone next.zZone = .separatedUp` 不再成立。

最短反例为 7 段折线 `guardGeGGWitness7`（价位 `[1, 0, 1, 0, 3, 2, 4, 1]`）及其 6 段前缀 `guardGeGGPrefix6`：
- 前枢 `z = [0..4)`，`core = [0, 1]`，`GG = 1`；
- 回试段 `ys[4] = [2, 3]` 与顺向段 `ys[5] = [2, 4]` 均严格高于 `GG = 1`，末段 `ys[6] = [1, 4]` 恰触 `GG = 1`；
- 从 `k + 1 = 4` 起全部段满足 `1 ≤ s.range.lo`，但首个后枢最大窗口 `next = [4..7)` 的 `zZone.hull.lo = 1 = GG`，
  故 `relPos z.zZone next.zZone = .expansionUp`。

结合 `post_departure_above_GG_separatedUp` 可知 `GG`（严格 `> GG`）是该类单价位充分条件的紧阈值。
-/

namespace ChanLab.Tower

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order

@[expose] public section

/-- 被否证陈述（(b) 锐度放宽）：从离开后回试段 `k + 1` 起全部段满足 `GG ≤ s.range.lo`（允许触及 `GG`）时，
首个后枢最大窗口仍必为 `.separatedUp`。 -/
def TrendFormingGuardGeGG : Prop :=
  ∀ (xs ys : Zigzag Nat) (z next : Center Nat) (atCut k n : Nat),
    xs.toAltSeq.items <+: ys.toAltSeq.items →
    firstSeedFrom xs.toAltSeq.items 0 = some z.start →
    Center.window? xs.toAltSeq.items z.start (z.start + extRun xs.toAltSeq.items z.start) = some z →
    TrendFormingProspect xs.toAltSeq.items [z] .up atCut = true →
    z.departureIndex? .up (xs.toAltSeq.items.take atCut) = some k →
    firstSeedFrom ys.toAltSeq.items (k + 1) = some n →
    Center.window? ys.toAltSeq.items n (n + extRun ys.toAltSeq.items n) = some next →
    (∀ t, k + 1 ≤ t → ∀ s, ys.toAltSeq.items[t]? = some s → z.zZone.hull.hi ≤ s.range.lo) →
    relPos z.zZone next.zZone = .separatedUp

end

public section

/-- 内核否定证明：以 7 段最短反例 `guardGeGGWitness7` 否证 `TrendFormingGuardGeGG`。 -/
theorem TrendFormingGuardGeGG_refuted : ¬ TrendFormingGuardGeGG := by
  intro h
  have hw := guardGeGGWitness7_kernel
  have hzStart : guardGeGGCenter.start = 0 := (window?_info hw.2.2.2.2.2.1).1
  have hmaxZ : Center.window? guardGeGGPrefix6.toAltSeq.items guardGeGGCenter.start
      (guardGeGGCenter.start + extRun guardGeGGPrefix6.toAltSeq.items guardGeGGCenter.start) =
      some guardGeGGCenter := by
    rw [hzStart, hw.2.2.2.2.1]
    exact hw.2.2.2.2.2.1
  have hmaxNext : Center.window? guardGeGGWitness7.toAltSeq.items 4
      (4 + extRun guardGeGGWitness7.toAltSeq.items 4) = some guardGeGGNext := by
    rw [hw.2.2.2.2.2.2.2.2.2.2.1]
    exact hw.2.2.2.2.2.2.2.2.2.2.2.1
  have hguard : ∀ t, 4 ≤ t → ∀ s, guardGeGGWitness7.toAltSeq.items[t]? = some s →
      guardGeGGCenter.zZone.hull.hi ≤ s.range.lo := by
    intro t ht s hs
    have hall := List.all_eq_true.mp hw.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hmem : s ∈ guardGeGGWitness7.toAltSeq.items.drop 4 := by
      have hidx : (guardGeGGWitness7.toAltSeq.items.drop 4)[t - 4]? = some s := by
        rw [List.getElem?_drop, Nat.add_sub_cancel' ht]
        exact hs
      exact List.mem_of_getElem? hidx
    exact of_decide_eq_true (hall s hmem)
  have hsep := h guardGeGGPrefix6 guardGeGGWitness7 guardGeGGCenter guardGeGGNext
    6 3 4 hw.1 (hzStart ▸ hw.2.2.2.1) hmaxZ hw.2.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2.2.1
    hw.2.2.2.2.2.2.2.2.2.1 hmaxNext hguard
  rw [hw.2.2.2.2.2.2.2.2.2.2.2.2.2] at hsep
  cases hsep

end

end ChanLab.Tower
