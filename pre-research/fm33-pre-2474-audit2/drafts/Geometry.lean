import ChanTest.ComboExtremaWitness
namespace Audit.Geometry
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order FM33 FM33.Absorb FM33.Combo
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000
def xs : List Int := [16,2,10,0,15,14,4,3,13,9,12,1,7,5,11,8,6]
def ps := Eval.fromDir .down xs
def qs := Eval.fromDir .up (xs.map (17 - ·))
local instance (p q : Pen Int) : Decidable (links p q) := inferInstanceAs (Decidable (p.stop.pivot = q.start.pivot))
local instance (d : Dir) (p : Pen Int) : Decidable (fits d p) :=
  inferInstanceAs (Decidable (near d p.range = p.start.pivot.extreme ∧ far d p.range = p.stop.pivot.extreme))
local instance (d : Dir) (s : List (Pen Int)) : Decidable (geometry d s) :=
  inferInstanceAs (Decidable (∀ p ∈ s, p.dir ≠ d → fits d p))
def good (s : List (Pen Int)) := confirmedRows (traceB81 s 0)
theorem needDown : ps.IsChain links ∧ geometry .up ps ∧ ¬ geometry .down ps ∧
    ¬ (good (ps.take 14) <+: good ps) := by decide +kernel
theorem needUp : qs.IsChain links ∧ geometry .down qs ∧ ¬ geometry .up qs ∧
    ¬ (good (qs.take 14) <+: good qs) := by decide +kernel
#print axioms needDown
#print axioms needUp
end Audit.Geometry
