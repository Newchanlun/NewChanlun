import ChanExplore.PenBridgeSegLand
open Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt
namespace WitnessAudit
def point (v : Int) : Bar Int := ⟨v,v,le_rfl⟩
def obs (v : List Int) :=
  (parsePens oldPenRule (klineNormalize ⟨.up⟩ (v.map point)) .preferEarlier).map fun p =>
    (p.dir == .up,p.start.pivot.first,p.start.pivot.extremeAt,p.start.pivot.extreme,
     p.stop.pivot.first,p.stop.pivot.extremeAt,p.stop.pivot.extreme)
example : obs [1,0,1,2,3,4,3] = [(true,0,1,0,4,5,4)] := rfl
example : obs [1,0,1,2,3,4,3,5,4] = [(true,0,1,0,6,7,5)] := rfl
#eval obs [1,0,1,2,3,4,3]
#eval obs [1,0,1,2,3,4,3,5,4]
def f (n : Nat) (v : Int) := MergedBar.singleton (point v) n
def bot : LocalFractal Int := ⟨0, f 0 11, f 1 10, f 2 11, .bottom, by decide⟩
def top : LocalFractal Int := ⟨3, f 3 1, f 4 2, f 5 1, .top, by decide⟩
def backward : Pen Int := ⟨⟨bot,none,by simp⟩,⟨top,some bot,by decide⟩,rfl⟩
example : backward = ChanExplore.PenBridgeSegLand.syntheticBackwardPen := rfl
example : (backward.dir == .up, backward.start.pivot.extreme, backward.stop.pivot.extreme,
  backward.range.lo, backward.range.hi, advances backward.dir 10 2) = (true,10,2,2,10,false) := by decide +kernel
example : ¬ FM33.geometry .down [backward] := by
  intro h
  have z := (h backward (by simp) (by decide)).1
  change (2 : Int) = 10 at z
  exact (by decide : (2 : Int) ≠ 10) z
#eval (backward.dir == .up, backward.start.pivot.extreme, backward.stop.pivot.extreme, backward.range.lo, backward.range.hi, advances backward.dir 10 2)
end WitnessAudit
