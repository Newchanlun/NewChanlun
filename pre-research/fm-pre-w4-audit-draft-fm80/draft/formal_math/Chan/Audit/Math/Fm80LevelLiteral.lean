module

public import Chan.Audit.Separation.Fm80LevelRules

/-! # FM-80：级别字面函数的输出一致性否证 -/

@[expose] public section

namespace Chan.Audit.Math.Fm80LevelLiteral

open Chan.Audit.Literal Chan.Audit.Separation.Fm80LevelRules

/-- B-1：在见证折线的九段覆盖长度上，字面甲输出层 0，字面乙输出层 1。 -/
theorem refuteLiteralLevelAgreement : ¬ b1_ruleAAndRuleBAgreeOnLevelLiteral := by
  intro h
  exact (by decide +kernel :
    b1_outcomeLevel (b1_ruleA_unboundedExtLiteral 0 covered) ≠
      b1_outcomeLevel (b1_ruleB_nineSegUpgradeLiteral 0 covered)) (h 0 covered (by decide +kernel))

end Chan.Audit.Math.Fm80LevelLiteral
