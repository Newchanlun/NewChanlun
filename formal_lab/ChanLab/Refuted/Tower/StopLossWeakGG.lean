module

public import ChanLab.Proved.Tower.StopLossCases

/-!
# 已否证：将结构保护价位由严格高于 `GG` 放宽为不低于 `GG` 不成立（#2634 猜想第二批甲，猜想 1 锐度）

7 段最短反例 `stopLossTouchGG7`（`[1, 0, 2, 0, 3, 2, 3, 2]`）及其 5 段前缀 `stopLossTouchGG5`：
前枢 `0..4` 满足 `ZD = 0, ZG = 1 < GG = 2`，离开段 3 之后所有段低点均满足 `≥ 2 = GG`（且全严格高于 `ZG = 1`），
仅在 `p_5 = p_7 = 2` 触及 `GG`，首块尾即由 `4` 改写为 `7`。
结合 `structural_stop_up_head`，`zMax.zZone.hull.hi`（严格大于 `GG`）是精确最紧单一保护价位。
-/

namespace ChanLab.Tower

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order

@[expose] public section

/-- 被否证陈述：离开段之后所有段低点满足 `GG ≤ s.range.lo`（允许触及 `GG`）即足以保持首块尾不变。 -/
def StopLossGeGG : Prop :=
  ∀ (xs ys : Zigzag Nat) (seed j : Nat) (zMax : Center Nat),
    xs.toAltSeq.items <+: ys.toAltSeq.items →
    (walkRow (carryNineRule CarryNineParams.default) 0 xs.toAltSeq.items [] 0).head? = some j →
    firstSeedFrom xs.toAltSeq.items 0 = some seed →
    Center.window? xs.toAltSeq.items seed j = some zMax →
    (zMax.departureIndex? .up xs.toAltSeq.items).isSome = true →
    (∀ t, j ≤ t → ∀ s, ys.toAltSeq.items[t]? = some s → zMax.zZone.hull.hi ≤ s.range.lo) →
    (walkRow (carryNineRule CarryNineParams.default) 0 ys.toAltSeq.items [] 0).head? = some j

end

public section

/-- 内核否定证明：以 7 段最小反例 `stopLossTouchGG7` 否证 `StopLossGeGG`。 -/
theorem StopLossGeGG_refuted : ¬ StopLossGeGG := by
  intro h
  have hwit := stopLossTouchGG7_kernel
  cases hwin : Center.window? stopLossTouchGG5.toAltSeq.items 0 4 with
  | none =>
    have h4 := hwit.2.2.2.2.1
    simp [hwin] at h4
  | some zMax =>
    have h4 := hwit.2.2.2.2.1
    rw [hwin] at h4
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h4
    have hgg : zMax.zZone.hull.hi = 2 := h4.2.2.1
    have hdep : (zMax.departureIndex? .up stopLossTouchGG5.toAltSeq.items).isSome = true := by
      rw [h4.2.2.2]; rfl
    have hhead5 : (walkRow (carryNineRule CarryNineParams.default) 0
        stopLossTouchGG5.toAltSeq.items [] 0).head? = some 4 := by
      rw [hwit.2.1]; rfl
    have hguard : ∀ t, 4 ≤ t → ∀ s, stopLossTouchGG7.toAltSeq.items[t]? = some s →
        zMax.zZone.hull.hi ≤ s.range.lo := by
      intro t ht s hget
      rw [hgg]
      have hall := List.all_eq_true.mp hwit.2.2.2.2.2.1
      have hdrop_eq : (stopLossTouchGG7.toAltSeq.items.drop 4)[t - 4]? = some s := by
        rw [List.getElem?_drop, show 4 + (t - 4) = t by omega]
        exact hget
      have hmem : s ∈ stopLossTouchGG7.toAltSeq.items.drop 4 :=
        List.mem_of_getElem? (by simpa using hdrop_eq)
      exact of_decide_eq_true (hall s hmem)
    have h7 := h stopLossTouchGG5 stopLossTouchGG7 0 4 zMax hwit.1 hhead5 hwit.2.2.2.1 hwin hdep hguard
    rw [hwit.2.2.1] at h7
    simp at h7

end

end ChanLab.Tower
