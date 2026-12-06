import ChanExplore.Units2493.WitnessEval
open Chan.Defs Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Level
open ChanExplore.Units2493 ChanExplore.Units2493.Design1

namespace UnitsAudit
def row : UnitChain noCenter3Base.items.length :=
  ⟨[0,1], [.conn], by decide, by decide, by decide, by decide⟩

def one (r : UnitRule.{0}) : UnitLevelTower r .firstSegment noCenter3Base :=
  ⟨⟨[row], by simp⟩, by simp [row, UnitChain.anchoredZero], by decide +kernel⟩

example : ∀ r ∈ [d1SameLevelRule 0 d1CarryRule, d1CarryRule, d1NoCapRule],
    ValidUnitDecomp (one r) = true ∧ IsLocalCanonicalD2 (one r) = true ∧
    IsLocalCanonicalD1 (one r) = false := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> decide +kernel
end UnitsAudit
