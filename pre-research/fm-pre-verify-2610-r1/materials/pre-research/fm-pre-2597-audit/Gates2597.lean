import Audit2597

namespace Audit2597
universe u
open Research2597
open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Signal

/-- 不依赖具体盘背配方、回拉锚和账本。只要回试端价突破锚端，C4a 就不可能报二类。 -/
theorem c4aRejectsBreak {P : Type u} [LinearOrder P] (d : Decomposition P)
    (j : StrengthJudge P) (c : RetestConsolJudge P) (s : Option (SubFirstCtx P))
    (side : Dir) (k : Nat) (a b : P × P)
    (ha : d.prices? (k-3) = some a) (hb : d.prices? (k-1) = some b)
    (crossed : ahead side.flip b.2 a.2 = true) :
    secondStrengthCore cfgC4a d j c s side k = none := by
  cases a; cases b
  cases h₁ : d.steps[k-2]? <;> cases h₂ : d.steps[k-1]? <;>
    simp [cfgC4a, secondStrengthCore, ha, hb, h₁, h₂, evalRetest, crossed]

/-- 有两笔目标端价时，C5a 就是拿回试门过滤 C6。此式包括其他公共门失败的情形。 -/
theorem c5aFiltersC6 {P : Type u} [LinearOrder P] (d : Decomposition P)
    (j : StrengthJudge P) (c : RetestConsolJudge P) (s : Option (SubFirstCtx P))
    (side : Dir) (k : Nat) (a b : P × P)
    (ha : d.prices? (k-3) = some a) (hb : d.prices? (k-1) = some b) :
    secondStrengthCore cfgC5a d j c s side k =
       (if (!ahead side.flip b.2 a.2 || c d side (k-3) (k-1))
        then secondStrengthCore cfgC6 d j c s side k else none) := by
  cases a with
  | mk a₁ a₂ =>
    cases b with
    | mk b₁ b₂ =>
      cases he : ahead side.flip b₂ a₂ <;> cases hc : c d side (k-3) (k-1) <;>
        cases h₁ : d.steps[k-2]? <;> cases h₂ : d.steps[k-1]? <;>
        simp [cfgC5a, cfgC6, secondStrengthCore, ha, hb, h₁, h₂, evalRetest, he, hc]

open ChanTest.Fm2556SmallToBigWitnesses

def t7Dual := blank [
  mkSegQ .down (-20) (-10) (-10) (-20) 0 1 (by decide) (by decide) (by decide) (by decide),
  mkSegQ .up (-20) (-12) (-20) (-12) 1 2 (by decide) (by decide) (by decide) (by decide),
  mkSegQ .down (-18) (-12) (-12) (-18) 2 3 (by decide) (by decide) (by decide) (by decide)] 0 1 (by decide)

/-- 不是给两个空结果作相等证明。逐项交付那条条件镜像定理的实际前提。 -/
theorem nonemptyMirror :
    secondStrengthWith cfgC5a.toFull t7Dual alwaysFalseJudge alwaysFalseConsol none none Dir.down.flip 3 =
      secondStrengthWith cfgC5a.toFull dT7 alwaysFalseJudge alwaysFalseConsol none none .down 3 ∧
    secondStrengthWith cfgC5a.toFull dT7 alwaysFalseJudge alwaysFalseConsol none none .down 3 = some .intermediate := by
  constructor
  · apply secondStrengthWith_mirror_of_anchor
    · intro i
      by_cases hi : i < 3
      · have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases this with h|h|h <;> subst i <;> decide +kernel
      · have h : t7Dual.steps.length ≤ i := Nat.le_of_not_gt hi
        have k : dT7.steps.length ≤ i := Nat.le_of_not_gt hi
        simp [List.getElem?_eq_none h,List.getElem?_eq_none k]
    · decide +kernel
    · decide +kernel
    · intro i
      by_cases hi : i < 3
      · have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases this with h|h|h <;> subst i <;> decide +kernel
      · have h : ¬i < t7Dual.steps.length := hi
        have k : ¬i < dT7.steps.length := hi
        simp [Decomposition.prices?,h,k]
    · decide +kernel
    · intro i
      by_cases hi : i < 3
      · have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases this with h|h|h <;> subst i <;> decide +kernel
      · have h : t7Dual.steps.length ≤ i := Nat.le_of_not_gt hi
        have k : dT7.steps.length ≤ i := Nat.le_of_not_gt hi
        simp [List.getElem?_eq_none h,List.getElem?_eq_none k]
    · intros; rfl
  · decide +kernel

#print axioms nonemptyMirror
#print axioms c4aRejectsBreak
#print axioms c5aFiltersC6
end Audit2597
