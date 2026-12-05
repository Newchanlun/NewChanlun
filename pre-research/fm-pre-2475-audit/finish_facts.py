from pathlib import Path
p=Path('checks/Facts.lean');s=p.read_text()
names=['inputs_strict','fixed_vacuous','missing_core_may_no','missing_core_require','missing_seed_require_no','carry_live','nocap_live','same_target_live']
for n in names:s=s.replace('example ',f'theorem {n} ',1)
s+="""

theorem old_universal_iff (p : CarryNineParams) (dir : CoarseDirPolicy) :
    (∀ b : AltSeq Nat, Nonempty (LocalCanonicalDecomp (carryNineRule p) dir b)) ↔
      p.timing = .seeded ∧ p.searchLead = true := by
  constructor
  · intro h
    rcases p with ⟨t, re, e, s⟩
    cases re
    cases t <;> cases e <;> cases s
    all_goals first
      | exact ⟨rfl, rfl⟩
      | exact (missing_C dir (h bC)).elim
      | exact (missing_core_may_no dir (h bC)).elim
      | exact (missing_core_require dir _ (h shiftedC)).elim
      | exact (missing_seed_require_no dir (h shiftedS)).elim
      | exact (missing_carry_seeded_noLead dir (h bS)).elim
  · rintro ⟨ht,hs⟩ b
    obtain ⟨a,_⟩ := old_local_exists_carry_seeded_searchLead (dir:=dir) (base:=b) p ht hs
    exact ⟨a⟩

#print axioms old_universal_iff
#print axioms fixed_vacuous
#print axioms inputs_strict
#print axioms carry_live
#print axioms nocap_live
#print axioms same_target_live
"""
p.write_text(s)
