import Profiles
namespace Multi.Fast
open QSC
/-- The two complete signatures differ only in their branches, not any selected member or segment. -/
theorem sameMembers :
    tall.trace = short.trace ∧ tall.full.rows = short.full.rows ∧ tall.ended.rows = short.ended.rows := by
  have th : tall=explicitU := s2565_2565
  have sh : short=explicitE := s2555_2570
  rw [th,sh]; exact ⟨rfl,rfl,rfl⟩
end Multi.Fast
