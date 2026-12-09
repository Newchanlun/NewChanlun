module

public import ChanLab.Proved.Tower.StopLossCases

/-!
# 已否证：终局相邻两块中枢不出现扩张关系不成立（#2634 猜想第二批甲，猜想 4）

16 段绝对最短反例 `adjacentSettledExp16`（`[0, 1, 0, 3, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0]`）：
规范行为 `[3, 6, 15]`，相邻两块 `[0, 3)` 与 `[3, 6)` 均已满足终局条件 `c + 10 ≤ 16`，
但前块为 3 段脱核普通块（无第三类离开且长度为奇数），其末枢 `0..3` 与后块首枢 `3..6`
的相对位置恰为 `RelPos.expansionUp`。
精确修正版（前块为 4 至 8 段脱核普通块且满足 `blockExtWithin 9`）见 `ChanLab.Proved.Tower.AdjacentCenterRelPos`。
-/

namespace ChanLab.Tower

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order

@[expose] public section

/-- 被否证陈述：长序列 `ys` 规范行中相邻两块都已终局（`j1 + 10 ≤ len` 且 `j2 + 10 ≤ len`）时，
前块主枢与后块首枢的 `relPos` 不会是 `expansionUp` 或 `expansionDown`。 -/
def AdjacentSettledNoExpansion : Prop :=
  ∀ (ys : Zigzag Nat) (j1 j2 s1 s2 : Nat) (z1 z2 : Center Nat),
    (walkRow (carryNineRule CarryNineParams.default) 0 ys.toAltSeq.items [] 0)[0]? = some j1 →
    (walkRow (carryNineRule CarryNineParams.default) 0 ys.toAltSeq.items [] 0)[1]? = some j2 →
    j1 + 10 ≤ ys.toAltSeq.items.length →
    j2 + 10 ≤ ys.toAltSeq.items.length →
    firstSeedFrom ys.toAltSeq.items 0 = some s1 →
    Center.window? ys.toAltSeq.items s1 j1 = some z1 →
    firstSeedFrom ys.toAltSeq.items j1 = some s2 →
    Center.window? ys.toAltSeq.items s2 j2 = some z2 →
    relPos z1.zZone z2.zZone ≠ .expansionUp ∧ relPos z1.zZone z2.zZone ≠ .expansionDown

end

public section

/-- 内核否定证明：以 16 段绝对最短反例 `adjacentSettledExp16` 否证 `AdjacentSettledNoExpansion`。 -/
theorem AdjacentSettledNoExpansion_refuted : ¬ AdjacentSettledNoExpansion := by
  intro h
  have hwit := adjacentSettledExp16_kernel
  have h0 : (walkRow (carryNineRule CarryNineParams.default) 0
      adjacentSettledExp16.toAltSeq.items [] 0)[0]? = some 3 := by
    rw [hwit.2.1]; rfl
  have h1 : (walkRow (carryNineRule CarryNineParams.default) 0
      adjacentSettledExp16.toAltSeq.items [] 0)[1]? = some 6 := by
    rw [hwit.2.1]; rfl
  have hs1 : firstSeedFrom adjacentSettledExp16.toAltSeq.items 0 = some 0 := by decide +kernel
  have hs2 : firstSeedFrom adjacentSettledExp16.toAltSeq.items 3 = some 3 := by decide +kernel
  cases hz1 : Center.window? adjacentSettledExp16.toAltSeq.items 0 3 with
  | none =>
    have hrel := hwit.2.2
    simp [hz1] at hrel
  | some z1 =>
    cases hz2 : Center.window? adjacentSettledExp16.toAltSeq.items 3 6 with
    | none =>
      have hrel := hwit.2.2
      simp [hz1, hz2] at hrel
    | some z2 =>
      have hrel := hwit.2.2
      simp only [hz1, hz2, Option.some.injEq] at hrel
      have hres := h adjacentSettledExp16 3 6 0 3 z1 z2 h0 h1
        (by rw [hwit.1]; omega) (by rw [hwit.1]) hs1 hz1 hs2 hz2
      exact hres.1 hrel

end

end ChanLab.Tower
