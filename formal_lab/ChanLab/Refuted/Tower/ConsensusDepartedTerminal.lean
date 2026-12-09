module

public import ChanLab.Proved.Tower.RuleComparisonCases

/-!
# 已否证：两行共有且块后已确立第三类离开即对两规则都终局（#2634 猜想第二批丁 (e)）

若切点同时出现在 `R` 与 `noCapRule` 的第 0 层行里，且前枢块后已确立第三类离开，
该切点对 `noCapRule` 恒终局，但对 `R` 并不终局。最小反例为 5 段折线 `ncEarlierWitness5`
（`[0, 3, 2, 3, 0, 1]`）延长至 7 段 `ncEarlierWitness7`（`[0, 3, 2, 3, 0, 1, 0, 1]`）：
5 段上两行均为 `[4]` 且前枢 `[0, 4)` 已确立向下第三类离开，延长 2 段后 `R` 因途径二合并将 `4` 改写为 `7`。
-/

namespace ChanLab.Tower

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level

@[expose] public section

/-- 被否证陈述：在共端交替段列上，若首块切点 `j` 同时出现在 `R` 与 `noCapRule` 的行首，
且前枢 `[0, j)` 已确立第三类离开，则在任意延长下 `R` 的行首仍保持为 `j`。 -/
def ConsensusDepartedTerminal : Prop :=
  ∀ (xs ys : Zigzag Nat) (j : Nat),
    xs.toAltSeq.items <+: ys.toAltSeq.items →
    (walkRow (carryNineRule CarryNineParams.default) 0 xs.toAltSeq.items [] 0).head? = some j →
    (walkRow noCapRule 0 xs.toAltSeq.items [] 0).head? = some j →
    (match Center.window? xs.toAltSeq.items 0 j with
     | some z => (z.departureIndex? .up xs.toAltSeq.items <|>
                  z.departureIndex? .down xs.toAltSeq.items).isSome
     | none => false) = true →
    (walkRow (carryNineRule CarryNineParams.default) 0 ys.toAltSeq.items [] 0).head? = some j

end

public section

/-- 内核否定证明：以 5→7 段最小反例 `ncEarlierWitness5` / `ncEarlierWitness7` 否证 `ConsensusDepartedTerminal`。 -/
theorem ConsensusDepartedTerminal_refuted : ¬ ConsensusDepartedTerminal := by
  intro h
  have hw := ncEarlierWitness7_kernel
  have hR5 : (walkRow (carryNineRule CarryNineParams.default) 0
      ncEarlierWitness5.toAltSeq.items [] 0).head? = some 4 := by
    rw [hw.2.2.2.1]; rfl
  have hNC5 : (walkRow noCapRule 0 ncEarlierWitness5.toAltSeq.items [] 0).head? = some 4 := by
    rw [hw.2.2.2.2.1]; rfl
  have hR7 := h ncEarlierWitness5 ncEarlierWitness7 4 hw.1 hR5 hNC5 hw.2.2.2.2.2.2.2.2.2
  rw [hw.2.2.2.2.2.2.1] at hR7
  simp at hR7

end

end ChanLab.Tower
