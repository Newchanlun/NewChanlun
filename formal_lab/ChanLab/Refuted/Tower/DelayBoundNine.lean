module

public import ChanLab.Proved.Tower.RewriteDynamicsCases

/-!
# 已否证：确认延迟上界 `N = 9` 不成立（#2634 猜想第一批甲）

默认九段规则 `carryNineRule CarryNineParams.default` 下，在主线共端交替段列 `Zigzag Nat` 上，
确认延迟常数 `N = 9`（即只要 `j + 9 ≤ xs.length` 首块尾就不被延长改写）为假。
最短反例为 14 段折线 `delayNineWitness14`（价位 `[3, 0, 2, 1, 5, 4, 9, 6, 8, 6, 8, 6, 8, 2, 7]`）：
其 13 段前缀上首块尾为 `4`（`4 + 9 = 13 ≤ 13`），延长至 14 段后因后枢顺延 1 段于下标 5 成核并在第 9 段
（下标 13）拉回扩张，触发途径二改写为 `14`。结合 `confirm_delay_bound_ten_head` 可知最小可行常数为 `N = 10`。
-/

namespace ChanLab.Tower

open Chan.Defs.Alt Chan.Defs.Level

@[expose] public section

/-- 被否证陈述：共端交替段列上默认九段规则的确认延迟上界可取 `N = 9`。 -/
def DelayBoundNine : Prop :=
  ∀ (xs ys : Zigzag Nat) (j : Nat),
    xs.toAltSeq.items <+: ys.toAltSeq.items →
    (walkRow (carryNineRule CarryNineParams.default) 0 xs.toAltSeq.items [] 0).head? = some j →
    j + 9 ≤ xs.toAltSeq.items.length →
    (walkRow (carryNineRule CarryNineParams.default) 0 ys.toAltSeq.items [] 0).head? = some j

end

public section

/-- 内核否定证明：以 14 段最小反例 `delayNineWitness14` 及其 13 段前缀 `delayNineWitness13` 否证 `DelayBoundNine`。 -/
theorem DelayBoundNine_refuted : ¬ DelayBoundNine := by
  intro h
  have hwit := delayNineWitness14_kernel
  have h13 : (walkRow (carryNineRule CarryNineParams.default) 0
      delayNineWitness13.toAltSeq.items [] 0).head? = some 4 := by
    rw [hwit.2.2.2.1]; rfl
  have h14 := h delayNineWitness13 delayNineWitness14 4 hwit.1 h13 (by rw [hwit.2.1])
  rw [hwit.2.2.2.2.1] at h14
  simp at h14

end

end ChanLab.Tower
