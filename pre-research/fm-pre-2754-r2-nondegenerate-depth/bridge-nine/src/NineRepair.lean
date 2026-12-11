module
public import NineACut
public import NineExistence
public import NineSuffix
public import NineThreshold
@[expose] public section
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Center Chan.Defs.Order
universe u
variable {P : Type u} [LinearOrder P]

namespace Scratch.WF1M9Rev
theorem bridge2_033_16_base (zz : Zigzag P) (p : TrendTypeParams) (dir : CoarseDirPolicy)
    (h9 : nineAt zz.toAltSeq.items 0 = true)
    (h3 : CanSeedCenter zz.toAltSeq.items 3 = true) (h6 : CanSeedCenter zz.toAltSeq.items 6 = true)
    (hclose : p.maximal = .openEnd ∨ CanSeedCenter zz.toAltSeq.items 9 = true) :
    ((trendTypeRuleWith p bingRule).rank 0 zz.toAltSeq.items [] 0 3 = some 0 ∧
      (trendTypeRuleWith p bingRule).rank 0 zz.toAltSeq.items [0] 3 6 = some 0 ∧
      (trendTypeRuleWith p bingRule).rank 0 zz.toAltSeq.items [3, 0] 6 9 = some 0) ∧
    (ttKind? p bingRule 0 zz.toAltSeq.items [] 0 = some .consolidation ∧
      ttKind? p bingRule 0 zz.toAltSeq.items [0] 3 = some .consolidation ∧
      ttKind? p bingRule 0 zz.toAltSeq.items [3, 0] 6 = some .consolidation) ∧
    (∀ t : LocalCanonicalDecomp (carryNineRule CarryNineParams.default) dir zz.toAltSeq,
      ∃ rest, t.val.cuts.head? = some (0 :: 9 :: rest)) := by
  have w := (Bool.and_eq_true_iff.mp h9).1
  have h := Nine.baseAny zz p w h6
  have a := h 0 (by decide) []
  have b := h 3 (by decide) [0]
  have c := h 6 (by decide) [3,0]
  refine ⟨⟨?_,?_,?_⟩,⟨a.2,b.2,c.2⟩,Nine.carryHead zz dir w⟩
  · have g : ttGroup? p bingRule 0 zz.toAltSeq.items [] 0 = some (3,true,true) := a.1.trans (by rw [show CanSeedCenter zz.val.items (0+3)=true from h3])
    simp [trendTypeRuleWith,g]
  · have g : ttGroup? p bingRule 0 zz.toAltSeq.items [0] 3 = some (6,true,true) := b.1.trans (by rw [show CanSeedCenter zz.val.items (3+3)=true from h6])
    simp [trendTypeRuleWith,g]
  · have g : ttGroup? p bingRule 0 zz.toAltSeq.items [3,0] 6 = some (9,CanSeedCenter zz.toAltSeq.items 9,true) := c.1
    rcases hclose with h|h <;> simp [trendTypeRuleWith,g,h]

-- 原声明的 h3 为冗余前提。仅本兼容包装保留原参数名。
set_option linter.unusedVariables false in
theorem bridge2_033_16_tower (zz : Zigzag P) (ps : PastPolicy) (dir : CoarseDirPolicy)
    (hlen : zz.toAltSeq.items.length = 9)
    (h9 : nineAt zz.toAltSeq.items 0 = true)
    (h3 : CanSeedCenter zz.toAltSeq.items 3 = true) (h6 : CanSeedCenter zz.toAltSeq.items 6 = true) :
    (∀ t : LocalCanonicalDecomp (trendTypeRuleWith ⟨.openEnd, ps⟩ bingRule1) dir zz.toAltSeq,
      t.val.cuts = [[0, 3, 6, 9], [0, 9]]) ∧
    (∀ t : LocalCanonicalDecomp (carryNineRule CarryNineParams.default) dir zz.toAltSeq,
      t.val.cuts = [[0, 9]]) := by
  clear h3 -- 仅为保持原签名；在 Zigzag 九段窗上已由主线推出。
  have h := Nine.originalTower zz ps dir hlen (Bool.and_eq_true_iff.mp h9).1 h6
  exact ⟨h.1,h.2.1⟩
end Scratch.WF1M9Rev

namespace Scratch.W5M9
-- 原声明的 hno 为冗余前提。仅本兼容包装保留原参数名。
set_option linter.unusedVariables false in
theorem bridge2_jia_same_cut (zz : Zigzag P) (i : Nat)
    (hi : i ∈ subRow ruleJia 0 zz.toAltSeq.items)
    (hg : NineGeneric zz.toAltSeq.items i) (hno : NoEarlyUpgrade zz.toAltSeq.items i) :
    i + 9 ∈ subRow ruleJia 0 zz.toAltSeq.items ∧
      ∀ c ∈ subRow ruleJia 0 zz.toAltSeq.items, i < c → i + 9 ≤ c := by
  clear hno -- 首核九段同窗已排除提前升级。
  obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp ((Bool.and_eq_true_iff.mp hg.nine).1)
  exact Nine.aCut _ _ i i hi (Nine.firstOfSeed (Nine.seedOfLong hz)) hg.nine
end Scratch.W5M9
