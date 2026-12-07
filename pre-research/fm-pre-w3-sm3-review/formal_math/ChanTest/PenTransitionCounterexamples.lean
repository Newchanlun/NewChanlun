module

public import Chan.Defs.Base.Pen

@[expose] public section

namespace ChanTest.PenTransitionCounterexamples

open Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt

/-- 每对为点价与极值下标，列表含追加的末根。 -/
def formingData : List (Nat × Nat) :=
  [(2,0),(0,5),(2,0),(1,0),(2,9),(0,4),
   (1,0),(3,0),(4,8),(1,0),(4,9),(2,0)]

/-- 每对为点价与极值下标，列表含追加的末根。 -/
def extendingData : List (Nat × Nat) :=
  [(3,0),(4,2),(1,0),(4,1),(0,6),(4,0),(0,0),
   (2,0),(0,5),(4,4),(0,4),(3,0),(2,0),(4,8),
   (2,0),(3,0),(1,12),(2,0),(0,8),(4,9),(2,0)]

/-- 来源跨度都取 `[0,0]`，极值下标取数据中的数。`formingData` 和 `extendingData` 均含非零极值下标，因此由这两份数据生成的整列不能是规范化输出。
`dual` 为真时把价格 `v` 换成 `8 - v`，下标不变。 -/
def mkBars (dual : Bool) (xs : List (Nat × Nat)) : List (MergedBar Nat) :=
  xs.map fun (v, i) =>
    let p := if dual then 8-v else v
    ⟨⟨p,p,by rfl⟩,⟨0,0,by decide⟩,i,i⟩

/-- 对自然数价格的任意合并 K 线列，若追加后的整列无包含，前状态为 `some s`，后状态为 `some u`，则 `u ≠ t`。 -/
def ExcludedOnFreeInputs (s t : PenOnlineState) : Prop :=
  ∀ (r : PenRule) (tie : PenTiePolicy) (bs : List (MergedBar Nat)) (b : MergedBar Nat),
    IsInclusionFree (bs ++ [b]) →
    ∀ {u : PenOnlineState}, penOnlineState r bs tie = some s →
      penOnlineState r (bs ++ [b]) tie = some u → u ≠ t

private theorem refute {s t : PenOnlineState} {tie : PenTiePolicy}
    {bs : List (MergedBar Nat)} {b : MergedBar Nat}
    (h : IsInclusionFree (bs ++ [b]) ∧
      penOnlineState newPenRule bs tie = some s ∧
      penOnlineState newPenRule (bs ++ [b]) tie = some t) : ¬ ExcludedOnFreeInputs s t :=
  fun H => H newPenRule tie bs b h.1 h.2.1 h.2.2 rfl

theorem disproof_transition_from_up_forming :
    ¬ ExcludedOnFreeInputs ⟨.up, .forming⟩ ⟨.down, .forming⟩ :=
  refute (tie := .preferEarlier) (bs := mkBars false formingData.dropLast)
    (b := (mkBars false formingData).getLast (by decide)) (by decide)

theorem disproof_transition_from_down_forming :
    ¬ ExcludedOnFreeInputs ⟨.down, .forming⟩ ⟨.up, .forming⟩ :=
  refute (tie := .preferEarlier) (bs := mkBars true formingData.dropLast)
    (b := (mkBars true formingData).getLast (by decide)) (by decide)

theorem disproof_transition_from_up_extending_not_down_forming :
    ¬ ExcludedOnFreeInputs ⟨.up, .extending⟩ ⟨.down, .forming⟩ :=
  refute (tie := .preferLater) (bs := mkBars false extendingData.dropLast)
    (b := (mkBars false extendingData).getLast (by decide)) (by decide)

theorem disproof_transition_from_down_extending_not_up_forming :
    ¬ ExcludedOnFreeInputs ⟨.down, .extending⟩ ⟨.up, .forming⟩ :=
  refute (tie := .preferLater) (bs := mkBars true extendingData.dropLast)
    (b := (mkBars true extendingData).getLast (by decide)) (by decide)

/-! ## 以原始 K 线为时钟的反例 -/

/-- 七根原始 K 线的（低，高）。 -/
def word : List (Nat × Nat) :=
  [(3,5),(6,6),(1,4),(3,5),(2,3),(0,3),(1,5)]

/-- 由（低，高）造原始 K 线；`dual` 为真时把价格 `v` 换成 `6 - v`。 -/
def rawBar (dual : Bool) (q : Nat × Nat) : Bar Nat :=
  let (a,b) := if dual then (6-q.2,6-q.1) else q
  ⟨min a b,max a b,(min_le_left ..).trans (le_max_left ..)⟩

/-- 原始 K 线列的规范化输出；初始包含方向在 `dual` 为真时取向上，否则取向下。 -/
def norm (dual : Bool) (xs : List (Nat × Nat)) :=
  klineNormalize ⟨if dual then .up else .down⟩ (xs.map (rawBar dual))

/-- 在分型区间不重合的新笔规则、取早破平下读规范化输出的笔状态。 -/
def obs (dual : Bool) (xs : List (Nat × Nat)) :=
  penOnlineState (disjointFractalPenRule newPenRule) (norm dual xs) .preferEarlier

/-- 追加一根原始 K 线 `(1,6)`，状态由 `(1,1)` 变为 `(-1,0)`。 -/
theorem tick_up_extending_cex :
    obs false word = some ⟨.up,.extending⟩ ∧
    obs false (word ++ [(1,6)]) = some ⟨.down,.forming⟩ := by decide

/-- 上一条的价格对偶：追加一根原始 K 线后，状态由 `(-1,1)` 变为 `(1,0)`。 -/
theorem tick_down_extending_cex :
    obs true word = some ⟨.down,.extending⟩ ∧
    obs true (word ++ [(1,6)]) = some ⟨.up,.forming⟩ := by decide

end ChanTest.PenTransitionCounterexamples
