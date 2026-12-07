import INV1_Decomp

namespace Fm2560

open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base

universe u
variable {P : Type u} [LinearOrder P]

/-- 保留分型为空当且仅当扫描到的局部分型为空（不依赖第 1 项 R-5）。 -/
theorem penPivots_eq_nil_iff_scanLocalFractals_eq_nil (r : PenRule) (bars : List (MergedBar P))
    (tie : PenTiePolicy := .preferEarlier) :
    penPivots r bars tie = [] ↔ scanLocalFractals bars = [] := by
  constructor
  · intro hnil
    have h := inv1_nonempty_of_scan_nonempty r bars tie (by simp [hnil])
    exact List.isEmpty_iff.mp h
  · intro hscan
    have hsub := inv1_sublist r bars tie
    rw [hscan] at hsub
    exact List.sublist_nil.mp hsub

/-- `penOnlineState` 返回 `none` 当且仅当保留分型为空（不依赖第 1 项 R-5）。 -/
theorem penOnlineState_eq_none_iff_penPivots_eq_nil (r : PenRule) (bars : List (MergedBar P))
    (tie : PenTiePolicy := .preferEarlier) :
    penOnlineState r bars tie = none ↔ penPivots r bars tie = [] := by
  unfold penOnlineState
  cases h : (penPivots r bars tie).getLast? with
  | none =>
    simp only [true_iff]
    exact List.getLast?_eq_none_iff.mp h
  | some f =>
    have hne : penPivots r bars tie ≠ [] := by
      intro hnil
      simp [hnil] at h
    constructor
    · intro hnone
      cases hrev : (bars.drop (f.center + 1)).reverse <;> simp [hrev] at hnone
    · intro hnil
      exact absurd hnil hne

/-- 第 7 项主定理（状态判据）：`penOnlineState = none`、保留分型为空、局部分型为空三者等价。 -/
theorem item7_penOnlineState_none_equiv (r : PenRule) (bars : List (MergedBar P))
    (tie : PenTiePolicy := .preferEarlier) :
    (penOnlineState r bars tie = none ↔ penPivots r bars tie = []) ∧
    (penPivots r bars tie = [] ↔ scanLocalFractals bars = []) ∧
    (penOnlineState r bars tie = none ↔ scanLocalFractals bars = []) := by
  have h1 := penOnlineState_eq_none_iff_penPivots_eq_nil r bars tie
  have h2 := penPivots_eq_nil_iff_scanLocalFractals_eq_nil r bars tie
  exact ⟨h1, h2, h1.trans h2⟩

#print axioms penPivots_eq_nil_iff_scanLocalFractals_eq_nil
#print axioms penOnlineState_eq_none_iff_penPivots_eq_nil
#print axioms item7_penOnlineState_none_equiv

end Fm2560
