import Chan.Defs.Base.Pen
namespace ChanTest.PenTransitionCounterexamples
open Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt

def fs : List (Nat × Nat) :=
  [(2, 0), (0, 10), (2, 0), (1, 100), (2, 20), (0, 4), (1, 0), (3, 0), (4, 10), (1, 100), (4, 20), (2, 0)]
def es : List (Nat × Nat) :=
  [(3, 0), (5, 25), (4, 100), (5, 15), (4, 100), (5, 8), (4, 0), (3, 0), (0, 21), (1, 0), (0, 12), (3, 0), (4, 0), (5, 24), (4, 0), (3, 0), (1, 100), (2, 0), (0, 26), (1, 0), (3, 0), (4, 30), (1, 100), (5, 25), (3, 0)]

def bars (dual : Bool) (xs : List (Nat × Nat)) : List (MergedBar Nat) :=
  xs.map fun (v, i) =>
    let p := if dual then 8-v else v
    ⟨⟨p,p,by rfl⟩,⟨0,0,by decide⟩,i,i⟩

def Forbidden (s t : PenOnlineState) : Prop :=
  ∀ (r : PenRule) (tie : PenTiePolicy) (bs : List (MergedBar Nat)) (b : MergedBar Nat),
    IsInclusionFree (bs ++ [b]) →
    ∀ {u : PenOnlineState}, penOnlineState r bs tie = some s →
      penOnlineState r (bs ++ [b]) tie = some u → u ≠ t

private theorem refute {s t : PenOnlineState} {tie : PenTiePolicy}
    {bs : List (MergedBar Nat)} {b : MergedBar Nat}
    (h : IsInclusionFree (bs ++ [b]) ∧
      penOnlineState newPenRule bs tie = some s ∧
      penOnlineState newPenRule (bs ++ [b]) tie = some t) : ¬ Forbidden s t :=
  fun H => H newPenRule tie bs b h.1 h.2.1 h.2.2 rfl

theorem disproof_transition_from_up_forming :
    ¬ Forbidden ⟨.up, .forming⟩ ⟨.down, .forming⟩ :=
  refute (tie := .preferEarlier) (bs := bars false fs.dropLast)
    (b := (bars false fs).getLast (by decide)) (by decide)

theorem disproof_transition_from_down_forming :
    ¬ Forbidden ⟨.down, .forming⟩ ⟨.up, .forming⟩ :=
  refute (tie := .preferEarlier) (bs := bars true fs.dropLast)
    (b := (bars true fs).getLast (by decide)) (by decide)

theorem disproof_transition_from_up_extending_not_down_forming :
    ¬ Forbidden ⟨.up, .extending⟩ ⟨.down, .forming⟩ :=
  refute (tie := .preferLater) (bs := bars false es.dropLast)
    (b := (bars false es).getLast (by decide)) (by decide)

theorem disproof_transition_from_down_extending_not_up_forming :
    ¬ Forbidden ⟨.down, .extending⟩ ⟨.up, .forming⟩ :=
  refute (tie := .preferLater) (bs := bars true es.dropLast)
    (b := (bars true es).getLast (by decide)) (by decide)
end ChanTest.PenTransitionCounterexamples
