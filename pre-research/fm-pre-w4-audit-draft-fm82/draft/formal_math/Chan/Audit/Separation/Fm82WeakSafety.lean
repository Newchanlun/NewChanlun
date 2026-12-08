module

public import Chan.Audit.Separation.Fm82SecondBuy
public import Chan.Defs.Limits.Liveness

/-!
# FM-82：B-12 平价退出不推出严格获利

在实际力度一买之后，追加三个段并由主干形成同级中枢。分别校验成枢期限内的
平价退出后件和整条指定延长路径上的严格获利失败。
-/

@[expose] public section

namespace Chan.Audit.Separation.Fm82WeakSafety

open Chan.Defs Chan.Defs.Center Chan.Defs.Limits Chan.Defs.Signal
open Chan.Audit.Separation.Fm82SecondBuy

def exitHistory := history .equalExit
def exitPath : InfPath ℚ := fun t => exitHistory[t]?.getD 11
def formedCenter : Center ℚ := (Center.window? (steps .equalExit) 8 11).get (by decide +kernel)

/-- 在实际成枢后将新枢登记进同一层账本；旧趋势的完成块不变。 -/
def formedStage : Decomposition ℚ :=
  let d := turnStage .equalExit
  { d with ledger :=
    { d.ledger with
      centers := [firstCenter .equalExit, lastCenter .equalExit, formedCenter]
      chronological := by decide +kernel
      actual := by decide +kernel
      respectsCuts := by decide +kernel
      accounts := by
        intro b hb
        change b ∈ [finished .equalExit] at hb
        have he := List.mem_singleton.mp hb
        subst b
        decide +kernel } }

/-- B-12：在该路径时刻 8 买入，所读价格前缀和一买分解一致。新中枢第三段在时刻 11 完成；
时刻 10 已回到 14，而时刻 11 的价格只有 11。 -/
theorem firstBuyAndBreakEvenByFormation :
    prefixOf exitPath 9 = history .atBuy ∧
    prefixOf exitPath 12 = exitHistory ∧
    isFirstBuy (turnStage .atBuy) (judge .atBuy) 8 = true ∧
    formedStage.depth = (turnStage .atBuy).depth ∧
    formedCenter ∈ formedStage.ledger.centers ∧
    formedCenter.core.lo = 12 ∧ formedCenter.core.hi = 14 ∧
    formedCenter.c.source.last = 11 ∧
    8 < 10 ∧ 10 ≤ formedCenter.c.source.last ∧
    exitPath 8 = 14 ∧ exitPath 10 = exitPath 8 ∧ exitPath 11 = 11 := by
  decide +kernel

/-- B-12：直到成枢的三个时刻没有一个严格高于买价。 -/
theorem noStrictProfitByFormation :
    ¬ ∃ t ∈ [9, 10, 11], exitPath 8 < exitPath t := by
  decide +kernel

/-- B-12：约定行情成枢后一直为 11，则任意将来时刻都不能严格获利。
用有限前缀的内核求值和常值后缀的下标界分别证明。 -/
theorem noStrictProfitEvenWithoutDeadline :
    ¬ ∃ t : Nat, 8 < t ∧ exitPath 8 < exitPath t := by
  rintro ⟨t, later, profit⟩
  by_cases bt : t < 12
  · apply noStrictProfitByFormation
    refine ⟨t, ?_, profit⟩
    simp only [List.mem_cons]
    omega
  · have tooLate : exitHistory.length ≤ t := by
      have size : exitHistory.length = 12 := by decide
      omega
    unfold exitPath at profit
    rw [List.getElem?_eq_none tooLate] at profit
    exact (by decide +kernel : ¬ exitPath 8 < 11) profit

end Chan.Audit.Separation.Fm82WeakSafety

