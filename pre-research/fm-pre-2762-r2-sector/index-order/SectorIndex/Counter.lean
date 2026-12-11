import SectorIndex.Arithmetic
namespace R2.SectorIndex

/-- 四个正数的两股双时点表；等权时同向，改成 2:1 后翻向。 -/
def pair (a b : ℚ) (t : Fin 2) := if t=0 then a else b
def revMarket (i : Bool) : Fin 2 → ℚ := if i then pair 1 8 else pair 6 2
def unit (_ : Bool) : ℚ := 1
def unbalanced (i : Bool) : ℚ := if i then 1 else 2

theorem fixedMayWork : Same (pair 1 2) (basket unit revMarket) ∧
     basket unit revMarket 0=7 ∧ basket unit revMarket 1=10 ∧
     basket unbalanced revMarket 0=13 ∧ basket unbalanced revMarket 1=12 := by
  unfold Same; decide +kernel

theorem notAll : ¬ Aligned (pair 1 2) revMarket ∧
    ¬ (∀ w, Positive w → Same (pair 1 2) (basket w revMarket)) := by
  have hh : ¬ Aligned (pair 1 2) revMarket := by
    intro h; have q := h.1 0 1 (by decide +kernel) false; revert q; decide +kernel
  exact ⟨hh,fun v => hh ((universal ..).1 v)⟩

/-- 不许用“只保上涨”偷换完整弱序。前两拍参考价相等，等权互相抵消，但换权即破并列。 -/
def tiedRef : Fin 3 → ℚ := ![1,1,2]
def tiedMarket (b : Bool) : Fin 3 → ℚ := if b then ![5,4,5] else ![2,3,4]

theorem tiesMatter : Same tiedRef (basket unit tiedMarket) ∧
      basket unbalanced tiedMarket 0=9 ∧ basket unbalanced tiedMarket 1=10 ∧
      ¬ Same tiedRef (basket unbalanced tiedMarket) := by unfold Same; decide +kernel

/-- 每只股票都同方向但全部停平，参考严格变化仍不可保存。 -/
theorem strictNeedsOne :
  (∀ s t, pair 1 2 s ≤ pair 1 2 t → ∀ i : Bool, (fun (_ : Bool) (_ : Fin 2) => (1 : ℚ)) i s ≤ 1) ∧
  ¬ Aligned (pair 1 2) (fun (_ : Bool) (_ : Fin 2) => (1 : ℚ)) := by
    unfold Aligned; decide +kernel

end R2.SectorIndex
