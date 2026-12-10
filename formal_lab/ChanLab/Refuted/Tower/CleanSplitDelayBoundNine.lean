module

public import ChanLab.Proved.Tower.RuleComparisonCases

/-!
# 已否证：`cleanSplitRule` 的终局延迟上界可取 `N = 9`（#2634 猜想第二批丁 (c)）

洁净九段三分规则 `cleanSplitRule` 在共端交替段列 `Zigzag Nat` 上不能把终局延迟常数降到 `N = 9`。
最小反例沿用 14 段折线 `delayNineWitness14`（`[3, 0, 2, 1, 5, 4, 9, 6, 8, 6, 8, 6, 8, 2, 7]`）：
其 13 段前缀上 `walkRow cleanSplitRule` 为 `[4]`（满足 `4 + 9 = 13 ≤ 13`），延长至 14 段后
被途径二改写为 `[14]`。结合 `walkRow_cleanSplit_confirm_delay_bound_ten_row` 可知最小可行常数为 `N = 10`。
-/

namespace ChanLab.Tower

open Chan.Defs.Alt Chan.Defs.Level

@[expose] public section

/-- 被否证陈述：共端交替段列上 `cleanSplitRule` 的终局延迟上界可取 `N = 9`。 -/
def CleanSplitDelayBoundNine : Prop :=
  ∀ (xs ys : Zigzag Nat) (j : Nat),
    xs.toAltSeq.items <+: ys.toAltSeq.items →
    (walkRow cleanSplitRule 0 xs.toAltSeq.items [] 0).head? = some j →
    j + 9 ≤ xs.toAltSeq.items.length →
    (walkRow cleanSplitRule 0 ys.toAltSeq.items [] 0).head? = some j

end

public section

/-- 内核否定证明：以 14 段最小反例 `delayNineWitness14` 及其 13 段前缀 `delayNineWitness13` 否证 `CleanSplitDelayBoundNine`。 -/
theorem CleanSplitDelayBoundNine_refuted : ¬ CleanSplitDelayBoundNine := by
  intro h
  have hw := delayNineWitness14_cleanSplit_kernel
  have h13 : (walkRow cleanSplitRule 0 delayNineWitness13.toAltSeq.items [] 0).head? = some 4 := by
    rw [hw.2.2.2.1]; rfl
  have h14 := h delayNineWitness13 delayNineWitness14 4 hw.1 h13 (by rw [hw.2.1])
  rw [hw.2.2.2.2] at h14
  simp at h14

end

end ChanLab.Tower
