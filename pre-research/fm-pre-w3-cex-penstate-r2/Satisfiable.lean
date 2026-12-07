import Chan.Defs.Base.Pen
namespace R2
open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base
def pts (ps : List Nat) := ps.map fun p => (⟨p,p,by rfl⟩ : Bar Nat)
def realized (s : PenOnlineState) : Prop :=
  ∃ (raw : List (Bar Nat)) (bs : List (MergedBar Nat)) (b : MergedBar Nat) (t : PenOnlineState),
    klineNormalize ⟨.up⟩ raw = bs ++ [b] ∧
    penOnlineState oldPenRule bs .preferEarlier = some s ∧
    penOnlineState oldPenRule (bs ++ [b]) .preferEarlier = some t
private theorem mk {s t : PenOnlineState} (xs : List Nat) (y : Nat)
    (h : let pre := klineNormalize ⟨.up⟩ (pts xs)
         let last := MergedBar.singleton ⟨y,y,by rfl⟩ xs.length
         klineNormalize ⟨.up⟩ (pts (xs++[y])) = pre ++ [last] ∧
         penOnlineState oldPenRule pre .preferEarlier = some s ∧
         penOnlineState oldPenRule (pre++[last]) .preferEarlier = some t) : realized s :=
  ⟨_,_,_,t,h⟩
theorem all_four : realized ⟨.up,.forming⟩ ∧ realized ⟨.down,.forming⟩ ∧
    realized ⟨.up,.extending⟩ ∧ realized ⟨.down,.extending⟩ := by
  exact ⟨mk (t:=⟨.up,.forming⟩) [1,0,2,1] 2 (by decide),
    mk (t:=⟨.down,.forming⟩) [1,2,0,1] 0 (by decide),
    mk (t:=⟨.up,.forming⟩) [1,0,2] 1 (by decide),
    mk (t:=⟨.down,.forming⟩) [1,2,0] 1 (by decide)⟩
end R2
