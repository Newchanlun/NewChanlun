import Chan.Defs.Base.Pen
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
namespace Chan.Proofs.PenStateMachine

def allowed091 : PenOnlineState → PenOnlineState → Bool
  | ⟨.up, .extending⟩, ⟨.up, _⟩ => true
  | ⟨.down, .extending⟩, ⟨.down, _⟩ => true
  | ⟨.up, .forming⟩, ⟨.up, _⟩ => true
  | ⟨.up, .forming⟩, ⟨.down, .extending⟩ => true
  | ⟨.down, .forming⟩, ⟨.down, _⟩ => true
  | ⟨.down, .forming⟩, ⟨.up, .extending⟩ => true
  | _, _ => false

def jump (ps : List Nat) (p : Nat) (s t : PenOnlineState) : Bool :=
  let bar : Nat → Nat → MergedBar Nat := fun v i => MergedBar.singleton ⟨v,v,Nat.le_refl v⟩ i
  let xs : List (MergedBar Nat) := ps.zipIdx.map fun (v,i) => bar v i
  let ys : List (MergedBar Nat) := xs ++ [bar p ps.length]
  decide (IsInclusionFree ys) &&
    penOnlineState oldPenRule xs .preferEarlier == some s &&
    penOnlineState oldPenRule ys .preferEarlier == some t

abbrev ue : PenOnlineState := ⟨.up,.extending⟩
abbrev de : PenOnlineState := ⟨.down,.extending⟩

example : jump [2,1,2] 0 ue de = true ∧ allowed091 ue de = false ∧ de.dir ≠ .up := by decide
example : jump [0,1,0] 2 de ue = true ∧ allowed091 de ue = false ∧ ue.dir ≠ .down := by decide

variable {P : Type _} [LinearOrder P]

def oneEvent091 (r : PenRule) (tie : PenTiePolicy)
    (bars : List (MergedBar P)) (b : MergedBar P) (s : PenOnlineState) : Bool :=
  match (penPivots r bars tie).getLast?, (penPivots r (bars ++ [b]) tie).getLast? with
  | some f, some g =>
    let within := match s.dir, f.kind with
      | .up, .bottom => decide (f.extreme ≤ b.range.lo)
      | .down, .top => decide (b.range.hi ≤ f.extreme)
      | _, _ => true
    (f.center == g.center && (s.phase == .forming || within)) ||
      (s.phase == .forming && g.center + 1 == bars.length)
  | _, _ => false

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

end Chan.Proofs.PenStateMachine
