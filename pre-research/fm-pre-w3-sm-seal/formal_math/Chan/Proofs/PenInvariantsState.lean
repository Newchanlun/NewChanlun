module

public import Chan.Proofs.PenSublist
public import Chan.Proofs.PenInvariantsPolarity

/-!
# 笔在线状态空值判据（#2560 第 7 项）

本模块形式化证明 #2560 第 7 项（状态判据）：
对任意线性序价格类型、笔规则、合并 K 线列与破平策略，无额外输入前提，
`Chan.Defs.Base.penOnlineState` 为 `none`、保留分型序列 `Chan.Defs.Base.penPivots` 为空、
扫描局部分型序列 `Chan.Defs.Base.scanLocalFractals` 为空三者等价。

本模块仅依赖 `Chan.Proofs.PenSublist` 与 `Chan.Proofs.PenInvariantsPolarity`，不依赖第 1 项预算证明。
注意单个保留分型可对应零支笔，因此不能将「笔表为空」等同于「保留分型为空」。
-/

@[expose] public section

namespace Chan.Proofs.PenInvariantsState

open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base
open Chan.Proofs.PenSublist
open Chan.Proofs.PenInvariantsPolarity

universe u
variable {P : Type u} [LinearOrder P]

/-- 回答 #2560 第 7 项（状态判据之保留分型与局部分型等价，不依赖第 1 项 R-5）：
对任意线性序价格类型、笔规则、合并 K 线列与破平策略，无额外输入前提，
`Chan.Defs.Base.penPivots` 为空当且仅当 `Chan.Defs.Base.scanLocalFractals` 为空。
引用主干声明 `Chan.Defs.Base.penPivots` 与 `Chan.Defs.Base.scanLocalFractals`。 -/
theorem penPivots_eq_nil_iff_scanLocalFractals_eq_nil (r : PenRule) (bars : List (MergedBar P))
    (tie : PenTiePolicy := .preferEarlier) :
    penPivots r bars tie = [] ↔ scanLocalFractals bars = [] := by
  constructor
  · intro hnil
    cases hscan : scanLocalFractals bars with
    | nil => rfl
    | cons f0 fs =>
      exfalso
      obtain ⟨c, hc, _, _⟩ := inv_p3_penPivots_has_global_best r bars tie hscan
      rw [hnil] at hc
      simp at hc
  · intro hscan
    have hsub := penPivots_sublist r bars tie
    rw [hscan] at hsub
    exact List.sublist_nil.mp hsub

/-- 回答 #2560 第 7 项（状态判据之在线状态与保留分型等价，不依赖第 1 项 R-5）：
对任意线性序价格类型、笔规则、合并 K 线列与破平策略，无额外输入前提，
`Chan.Defs.Base.penOnlineState` 返回 `none` 当且仅当 `Chan.Defs.Base.penPivots` 为空。
引用主干声明 `Chan.Defs.Base.penOnlineState` 与 `Chan.Defs.Base.penPivots`。 -/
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

/-- 回答 #2560 第 7 项主定理（状态判据，不依赖第 1 项 R-5）：
对任意线性序价格类型、笔规则、合并 K 线列与破平策略，无额外输入前提，
`Chan.Defs.Base.penOnlineState` 为 `none`、`Chan.Defs.Base.penPivots` 为空、
`Chan.Defs.Base.scanLocalFractals` 为空三者两两等价。
引用主干声明 `Chan.Defs.Base.penOnlineState`、`Chan.Defs.Base.penPivots` 与
`Chan.Defs.Base.scanLocalFractals`。 -/
theorem item7_penOnlineState_none_equiv (r : PenRule) (bars : List (MergedBar P))
    (tie : PenTiePolicy := .preferEarlier) :
    (penOnlineState r bars tie = none ↔ penPivots r bars tie = []) ∧
    (penPivots r bars tie = [] ↔ scanLocalFractals bars = []) ∧
    (penOnlineState r bars tie = none ↔ scanLocalFractals bars = []) := by
  have h1 := penOnlineState_eq_none_iff_penPivots_eq_nil r bars tie
  have h2 := penPivots_eq_nil_iff_scanLocalFractals_eq_nil r bars tie
  exact ⟨h1, h2, h1.trans h2⟩

end Chan.Proofs.PenInvariantsState
