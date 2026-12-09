module

public import ChanLab.Proved.Tower.TrendFormingCases

/-!
# 已否证：仅要求 `atCut` 之后端点严格高于 `GG` 不能保证首个后枢为 `.separatedUp`（#2634 猜想第二批戊 (b) 原陈述）

在 `Zigzag Nat` 上，即使 `TrendFormingProspect xs [z] .up atCut = true`（`z` 为首块前枢最大窗口），
且 `ys` 上 `atCut` 之后所有段（从而所有端点）均严格高于 `GG = z.zZone.hull.hi`，
首个后枢最大窗口与 `z` 的 `relPos` 仍可能为 `.expansionUp`。

最短反例为 7 段折线 `atCutAboveGGWitness7`（价位 `[3, 0, 1, 0, 4, 2, 5, 4]`）及其 6 段前缀 `atCutAboveGGPrefix6`：
- 6 段前缀上首枢 `z = [0..4)`，`core = [0, 1]`，教义外缘 `GG = 3`；
- 第三类回试段 `ys[4] = [2, 4]` 虽高于核上沿 `ZG = 1`，但低点 `2 ≤ 3 = GG`；
- `atCut = 6` 之后唯一段 `ys[6] = [4, 5]` 整体严格高于 `GG = 3`；
- 首个后枢最大窗口 `next = [4..7)` 仍把 `ys[4]` 纳入 Z 段，导致 `relPos z.zZone next.zZone = .expansionUp`。

修正陈述（改为从离开后回试段 `k + 1` 起全部段严格高于 `GG`）已证，见 `post_departure_above_GG_separatedUp`。
-/

namespace ChanLab.Tower

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order

@[expose] public section

/-- 被否证陈述（(b) 原陈述）：`TrendFormingProspect` 为真且 `ys` 上 `atCut` 之后全部段严格高于 `GG` 时，
首个后枢最大窗口必与 `z` 满足 `relPos z.zZone next.zZone = .separatedUp`。 -/
def TrendFormingAtCutAboveGG : Prop :=
  ∀ (xs ys : Zigzag Nat) (z next : Center Nat) (atCut k n : Nat),
    xs.toAltSeq.items <+: ys.toAltSeq.items →
    firstSeedFrom xs.toAltSeq.items 0 = some z.start →
    Center.window? xs.toAltSeq.items z.start (z.start + extRun xs.toAltSeq.items z.start) = some z →
    TrendFormingProspect xs.toAltSeq.items [z] .up atCut = true →
    z.departureIndex? .up (xs.toAltSeq.items.take atCut) = some k →
    firstSeedFrom ys.toAltSeq.items (k + 1) = some n →
    Center.window? ys.toAltSeq.items n (n + extRun ys.toAltSeq.items n) = some next →
    (∀ t, atCut ≤ t → ∀ s, ys.toAltSeq.items[t]? = some s → z.zZone.hull.hi < s.range.lo) →
    relPos z.zZone next.zZone = .separatedUp

end

public section

/-- 内核否定证明：以 7 段最短反例 `atCutAboveGGWitness7` 否证 `TrendFormingAtCutAboveGG`。 -/
theorem TrendFormingAtCutAboveGG_refuted : ¬ TrendFormingAtCutAboveGG := by
  intro h
  have hw := atCutAboveGGWitness7_kernel
  have hzStart : atCutAboveGGCenter.start = 0 := (window?_info hw.2.2.2.2.2.1).1
  have hmaxZ : Center.window? atCutAboveGGPrefix6.toAltSeq.items atCutAboveGGCenter.start
      (atCutAboveGGCenter.start + extRun atCutAboveGGPrefix6.toAltSeq.items atCutAboveGGCenter.start) =
      some atCutAboveGGCenter := by
    rw [hzStart, hw.2.2.2.2.1]
    exact hw.2.2.2.2.2.1
  have hmaxNext : Center.window? atCutAboveGGWitness7.toAltSeq.items 4
      (4 + extRun atCutAboveGGWitness7.toAltSeq.items 4) = some atCutAboveGGNext := by
    rw [hw.2.2.2.2.2.2.2.2.2.2.1]
    exact hw.2.2.2.2.2.2.2.2.2.2.2.1
  have hguard : ∀ t, 6 ≤ t → ∀ s, atCutAboveGGWitness7.toAltSeq.items[t]? = some s →
      atCutAboveGGCenter.zZone.hull.hi < s.range.lo := by
    intro t ht s hs
    have hall := List.all_eq_true.mp hw.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hmem : s ∈ atCutAboveGGWitness7.toAltSeq.items.drop 6 := by
      have hidx : (atCutAboveGGWitness7.toAltSeq.items.drop 6)[t - 6]? = some s := by
        rw [List.getElem?_drop, Nat.add_sub_cancel' ht]
        exact hs
      exact List.mem_of_getElem? hidx
    exact of_decide_eq_true (hall s hmem)
  have hsep := h atCutAboveGGPrefix6 atCutAboveGGWitness7 atCutAboveGGCenter atCutAboveGGNext
    6 3 4 hw.1 (hzStart ▸ hw.2.2.2.1) hmaxZ hw.2.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2.2.1
    hw.2.2.2.2.2.2.2.2.2.1 hmaxNext hguard
  rw [hw.2.2.2.2.2.2.2.2.2.2.2.2.2] at hsep
  cases hsep

end

end ChanLab.Tower
