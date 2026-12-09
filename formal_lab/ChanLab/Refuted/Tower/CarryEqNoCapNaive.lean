module

public import ChanLab.Proved.Tower.RuleComparisonCases

/-!
# 已否证：每块九段内脱核且无途径二即 `R` 与 `noCapRule` 相同（#2634 猜想第二批丁 (a)）

主控原猜想认为默认九段规则 `R` 与不设上限规则 `noCapRule` 在每块均于九段内脱核且无途径二合并时
给出相同的第 0 层规范行。该陈述在 3 段脱核块上失败：当首核仅 3 段且第 4 段即脱核时，
`R` 立即切出 3 段普通块，而 `noCapRule` 因正式第三类事件的时序门（要求离开段下标不早于 `seed + 3`）
无法确认离开而停止。最小反例为 4 段折线 `naiveEqWitness4`（`[0, 1, 0, 3, 2]`），`R = [3]` 而 `noCapRule = []`。
修正后的精确充要条件（每块首核延伸 `4..9` 段、在序列内脱核且无途径二）已证于 `walkRow_carry_eq_nocap_iff_zigzag`。
-/

namespace ChanLab.Tower

open Chan.Defs.Alt Chan.Defs.Level

@[expose] public section

/-- 被否证陈述：在共端交替段列上，只要 `R` 走出的每一块均在九段内（3 到 8 段）脱核且无途径二合并，
`R` 与 `noCapRule` 的第 0 层规范行即相等。 -/
def CarryEqNoCapNaive : Prop :=
  ∀ (xs : Zigzag Nat),
    ((rowBlockPairs 0 (walkRow (carryNineRule CarryNineParams.default) 0 xs.toAltSeq.items [] 0)).all fun pj =>
      match firstSeedFrom xs.toAltSeq.items pj.1 with
      | none => false
      | some s =>
        let e := extRun xs.toAltSeq.items s
        decide (3 ≤ e ∧ e ≤ 8 ∧ s + e < xs.toAltSeq.items.length ∧ pj.2 = s + e)) = true →
    walkRow (carryNineRule CarryNineParams.default) 0 xs.toAltSeq.items [] 0 =
      walkRow noCapRule 0 xs.toAltSeq.items [] 0

end

public section

/-- 内核否定证明：以 4 段最小反例 `naiveEqWitness4` 否证 `CarryEqNoCapNaive`。 -/
theorem CarryEqNoCapNaive_refuted : ¬ CarryEqNoCapNaive := by
  intro h
  have hw := naiveEqWitness4_kernel
  have hcond :
      ((rowBlockPairs 0 (walkRow (carryNineRule CarryNineParams.default) 0
          naiveEqWitness4.toAltSeq.items [] 0)).all fun pj =>
        match firstSeedFrom naiveEqWitness4.toAltSeq.items pj.1 with
        | none => false
        | some s =>
          let e := extRun naiveEqWitness4.toAltSeq.items s
          decide (3 ≤ e ∧ e ≤ 8 ∧ s + e < naiveEqWitness4.toAltSeq.items.length ∧ pj.2 = s + e)) = true := by
    decide +kernel
  have heq := h naiveEqWitness4 hcond
  rw [hw.2.2.2.1, hw.2.2.2.2.1] at heq
  cases heq

end

end ChanLab.Tower
