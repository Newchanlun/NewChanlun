import ChanTest.ComboExtremaWitness
namespace Audit.Both
open Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt FM33 FM33.Absorb FM33.Table2474 FM33.Combo FM33.Combo.ExtremaWitness
set_option maxHeartbeats 8000000
local instance (p q : Pen Int) : Decidable (links p q) := inferInstanceAs (Decidable (p.stop.pivot = q.start.pivot))
local instance (d : Dir) (p : Pen Int) : Decidable (fits d p) :=
  inferInstanceAs (Decidable (near d p.range = p.start.pivot.extreme ∧ far d p.range = p.stop.pivot.extreme))
local instance (d : Dir) (s : List (Pen Int)) : Decidable (geometry d s) :=
  inferInstanceAs (Decidable (∀ p ∈ s, p.dir ≠ d → fits d p))
def ps := Eval.fromDir .up vConfBoth8
theorem bothDirect : ps.IsChain links ∧ (∀ d, geometry d ps) ∧
    ∃ r ∈ confirmedRows (traceB81 ps 0), ¬ segStartIsExtreme ps r ∧ ¬ segEndIsExtreme ps r := by
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  intro d; cases d <;> decide +kernel
theorem bothParsed : pConfBoth8_raw.IsChain links ∧ (∀ d, geometry d pConfBoth8_raw) := by
  refine ⟨by decide +kernel, ?_⟩
  intro d; cases d <;> decide +kernel
#print axioms bothDirect
#print axioms bothParsed
end Audit.Both
