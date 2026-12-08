module

public import Chan.Defs.Level.NoCap
public import Chan.Defs.Level.SameLevel
public import Chan.Defs.Base.Instance
public import Chan.Audit.Literal.SignalsAndLevels

/-! # FM-80：同一折线上的级别规则与字面模型 -/

@[expose] public section

namespace Chan.Audit.Separation.Fm80LevelRules

open Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open Chan.Audit.Literal

def prices : List Int := [10, 20, 10, 20, 10, 20, 10, 20, 10, 20, 0, 5]

def steps : List (Seg Int) :=
  ((klineOverlapBase (P := Int) ⟨.up⟩).build (prices.map fun p => ⟨p, p, le_rfl⟩)).seq.items

/-- B-1：这条折线的第九段结束处，九段规则给首个进位档，不限段数规则与同级规则均不在此闭首块；
三者首块的合法尾分别为第十、九、三段末。同级规则随后还允许两个三段块。这里只比较指定规则的块语言。 -/
theorem threeMainlineRules :
    nineAt steps 0 = true ∧
    noCapRule.ends 0 steps [] 0 = [(10, 0)] ∧
    (carryNineRule CarryNineParams.default).ends 0 steps [] 0 = [(9, 2)] ∧
    (carryNineRule CarryNineParams.default).rank 0 steps [] 0 9 = some 2 ∧
    (sameLevelRule 0 noCapRule).ends 0 steps [] 0 = [(3, 0)] ∧
    (sameLevelRule 0 noCapRule).rank 0 steps [0] 3 6 = some 0 ∧
    (sameLevelRule 0 noCapRule).rank 0 steps [3, 0] 6 9 = some 0 := by
  decide +kernel

def covered := ((Center.window? steps 0 9).get (by decide)).cover.length

/-- B-1：以上述折线算出的九段覆盖为段数，字面甲、乙、丙的级别和单元数依次为
`(0, 1)`、`(1, 1)`、`(0, 3)`。字面函数不接收中枢或规则，不检验波动扩展。 -/
theorem threeLiteralReadouts :
    let read := fun o => (b1_outcomeLevel o, b1_outcomeUnitCount o)
    read (b1_ruleA_unboundedExtLiteral 0 covered) = (0, 1) ∧
    read (b1_ruleB_nineSegUpgradeLiteral 0 covered) = (1, 1) ∧
    read (b1_ruleC_sameLevelDecompLiteral 0 covered) = (0, 3) := by
  decide +kernel

end Chan.Audit.Separation.Fm80LevelRules
