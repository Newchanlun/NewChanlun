module
public import Guard
@[expose] public section
namespace Chan.Proofs.PenStateMachine
open Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt
variable {P : Type _} [LinearOrder P]
variable (r : PenRule) (tie : PenTiePolicy) (bars : List (MergedBar P)) (b : MergedBar P)

theorem transition_allowed091
    (hfree : IsInclusionFree (bars ++ [b])) {s t : PenOnlineState}
    (hs : penOnlineState r bars tie = some s)
    (ht : penOnlineState r (bars ++ [b]) tie = some t)
    (hstep : oneEvent091 r tie bars b s = true) : allowed091 s t = true := by sorry

theorem transition_from_up_extending
    (hfree : IsInclusionFree (bars ++ [b])) {t : PenOnlineState}
    (hs : penOnlineState r bars tie = some ⟨.up,.extending⟩)
    (ht : penOnlineState r (bars ++ [b]) tie = some t)
    (hstep : oneEvent091 r tie bars b ⟨.up,.extending⟩ = true) : t.dir = .up := by sorry

theorem transition_from_down_extending
    (hfree : IsInclusionFree (bars ++ [b])) {t : PenOnlineState}
    (hs : penOnlineState r bars tie = some ⟨.down,.extending⟩)
    (ht : penOnlineState r (bars ++ [b]) tie = some t)
    (hstep : oneEvent091 r tie bars b ⟨.down,.extending⟩ = true) : t.dir = .down := by sorry

#check transition_allowed091
#check transition_from_up_extending
#check transition_from_down_extending
end Chan.Proofs.PenStateMachine
