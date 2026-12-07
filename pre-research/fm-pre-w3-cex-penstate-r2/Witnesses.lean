module
public import Chan.Defs.Base.Pen
@[expose] public section
namespace ChanTest.PenTransitionCounterexamples
open Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt

/-- #2596：每对为点价与极值下标，列表含追加的末根。 -/
def formingData : List (Nat × Nat) :=
  [(2, 0), (0, 5), (2, 0), (1, 0), (2, 9), (0, 4), (1, 0), (3, 0), (4, 8), (1, 0), (4, 9), (2, 0)]
def extendingData : List (Nat × Nat) :=
  [(3, 0), (4, 2), (1, 0), (4, 1), (0, 6), (4, 0), (0, 0), (2, 0), (0, 5), (4, 4), (0, 4), (3, 0), (2, 0), (4, 8), (2, 0), (3, 0), (1, 12), (2, 0), (0, 8), (4, 9), (2, 0)]

/-- 固定来源跨度以重放第一轮；对偶翻转价格，不改下标。 -/
def mkBars (dual : Bool) (xs : List (Nat × Nat)) : List (MergedBar Nat) :=
  xs.map fun (v, i) =>
    let p := if dual then 8-v else v
    ⟨⟨p,p,by rfl⟩,⟨0,0,by decide⟩,i,i⟩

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
end ChanTest.PenTransitionCounterexamples
