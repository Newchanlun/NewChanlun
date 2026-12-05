import ChanExplore.ExistenceSummary
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Limits Chan.Defs.Path
open PreTower PreTower.TopZero PreTower.LowerBound PreTower.Existence
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
def shiftedC : AltSeq Nat := ⟨prices [1,0,2,0,3,2,3,0,1], by decide +kernel⟩
def shiftedS : AltSeq Nat := ⟨prices [0,1,0,3,2,3], by decide +kernel⟩
def strictInput (b : AltSeq Nat) : Bool :=
  b.items.all (fun s => decide (s.range.lo < s.range.hi)) &&
  (b.items.zip b.items.tail).all (fun p => decide (p.1.dir ≠ p.2.dir ∧ p.1.zigEnd = p.2.zigStart))
theorem inputs_strict : [b6,bNonPref,bC,bN,bS,bC22,bN28,bS1C,bS1N,shiftedC,shiftedS].all strictInput = true := by decide +kernel
theorem fixed_vacuous (dir : CoarseDirPolicy) :
    CanonicalUniqueSpec_FixedTopZero badNoLawsRule dir extractPos :=
  fun h => False.elim (badNoLawsRule_not_interfaceLaws h)
theorem missing_core_may_no (d : CoarseDirPolicy) : ¬ Nonempty (LocalCanonicalDecomp (carryNineRule ⟨.coreBroken,.afterNine,.mayIncludeFirst,false⟩) d bC) :=
  badTop_empty (i:=1) (by unfold BadTop; decide +kernel) d
theorem missing_core_require (d : CoarseDirPolicy) (lead : Bool) : ¬ Nonempty (LocalCanonicalDecomp (carryNineRule ⟨.coreBroken,.afterNine,.requireEntry,lead⟩) d shiftedC) :=
  badTop_empty (i:=1) (by cases lead <;> unfold BadTop <;> decide +kernel) d
theorem missing_seed_require_no (d : CoarseDirPolicy) : ¬ Nonempty (LocalCanonicalDecomp (carryNineRule ⟨.seeded,.afterNine,.requireEntry,false⟩) d shiftedS) :=
  badTop_empty (i:=1) (by unfold BadTop; decide +kernel) d
def positive (r : BlockRule.{0}) (k : Nat) (xs : List (Seg Nat)) (j : Nat) : Bool :=
  (r.rank k xs [] 0 j).isSome && r.confirmed k xs [] 0 j
theorem carry_live (t : TimingPolicy) (e : EntryPolicy) (s : Bool) : (if e == .requireEntry then
    positive (carryNineRule ⟨t,.afterNine,e,s⟩) 0 (prices [5,0,4,2,5,3,6,5,7,5]) 9
    else positive (carryNineRule ⟨t,.afterNine,e,s⟩) 0 bNonPref.items 8) = true := by
  cases t <;> cases e <;> cases s <;> decide +kernel
theorem nocap_live : positive noCapRule 0 bPos.items 5 = true := by decide +kernel
theorem same_target_live (d : Nat) (sub : BlockRule.{0}) : positive (sameLevelRule d sub) d b6.items 3 = true := by
  simp [positive,sameLevelRule]
  decide +kernel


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
