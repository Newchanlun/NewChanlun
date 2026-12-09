module

public import ChanLab.Proved.Tower.RuleComparisonCases

/-!
# 已否证：首个不同位置上 `R` 的切点总不晚于 `noCapRule`（#2634 猜想第二批丁 (b)）

主控原猜想认为当 `R` 与 `noCapRule` 两行在首个不同位置上均给出切点时，`R` 的切点不晚于 `noCapRule`。
该陈述被途径二中枢扩张合并否证：最小反例为 7 段折线 `ncEarlierWitness7`（`[0, 3, 2, 3, 0, 1, 0, 1]`），
前枢 `[0, 4)` 延伸 4 段后在第 5 段脱核，随后 3 段成后枢并与前枢 `zZone` 扩张相交；
`noCapRule` 在位置 `4` 切出前枢，`R` 因途径二合并切在位置 `7`，`4 < 7` 使 `noCapRule` 严格更早。
精确三分律及「无途径二时 `R` 严格更早」已证于 `walkRow_carry_nocap_firstDiff_zigzag` 与
`walkRow_carry_lt_nocap_of_no_pullback_zigzag`。
-/

namespace ChanLab.Tower

open Chan.Defs.Alt Chan.Defs.Level

@[expose] public section

/-- 被否证陈述：在共端交替段列上，若 `R` 与 `noCapRule` 在首个不同下标 `idx` 处均有切点 `jR` 与 `jNC`，
则恒有 `jR ≤ jNC`。 -/
def CarryFirstDiffLeNoCap : Prop :=
  ∀ (xs : Zigzag Nat) (idx jR jNC : Nat),
    (walkRow (carryNineRule CarryNineParams.default) 0 xs.toAltSeq.items [] 0).take idx =
      (walkRow noCapRule 0 xs.toAltSeq.items [] 0).take idx →
    (walkRow (carryNineRule CarryNineParams.default) 0 xs.toAltSeq.items [] 0)[idx]? = some jR →
    (walkRow noCapRule 0 xs.toAltSeq.items [] 0)[idx]? = some jNC →
    jR ≠ jNC →
    jR ≤ jNC

end

public section

/-- 内核否定证明：以 7 段最小反例 `ncEarlierWitness7`（`R = [7]`、`noCapRule = [4]`）否证 `CarryFirstDiffLeNoCap`。 -/
theorem CarryFirstDiffLeNoCap_refuted : ¬ CarryFirstDiffLeNoCap := by
  intro h
  have hw := ncEarlierWitness7_kernel
  have hle := h ncEarlierWitness7 0 7 4 (by simp)
    (by rw [hw.2.2.2.2.2.2.1]; rfl)
    (by rw [hw.2.2.2.2.2.2.2.1]; rfl)
    (by decide)
  omega

end

end ChanLab.Tower
