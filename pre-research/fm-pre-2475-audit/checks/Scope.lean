import ChanExplore.ExistenceSummary
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Limits Chan.Defs.Path
open PreTower PreTower.TopZero PreTower.LowerBound PreTower.Existence
universe u
theorem zero_any_sub {A : Type u} [LinearOrder A] (b : AltSeq A)
    (d : CoarseDirPolicy) (sub : BlockRule.{u}) :
    TopZeroUnique (sameLevelRule 0 sub) d b := by
  simpa only [sameLevelRule, Nat.not_lt_zero, ite_false] using
    (z4_sameLevel_carry_all (base:=b) (dir:=d) 0)

theorem outer_iff_not_fixed (d : CoarseDirPolicy) :
    CanonicalUniqueSpec_FixedTopZero badNoLawsRule d extractPos ∧
    ¬ ((∀ (h : History Nat) (t : LevelTower badNoLawsRule d (extractPos h)),
          t.cuts = [] ↔ IsTopZeroCanonical t = true) ∧
        CanonicalUniqueSpec badNoLawsRule d extractPos (fun _ t => t.cuts = [])) := by
  constructor
  · exact fun h => (badNoLawsRule_not_interfaceLaws h).elim
  · rintro ⟨heq,hspec⟩
    apply (badNoLawsRule_inner_vacuous_vs_outer_rejects d).2
    exact ⟨fun h t => (heq h t).mp, hspec⟩

def silentRule : BlockRule.{0} where
  rank _ _ _ _ _ := none
  confirmed _ _ _ _ _ := false

theorem silent_laws : InterfaceLaws silentRule := by
  intro A B _ _ k xs ys f past i j
  simp [checkStageInterfaceLaws,silentRule]

theorem silent_tower (d : CoarseDirPolicy) (b : AltSeq Nat) :
    ∃ a : TopZeroDecomp silentRule d b, a.val.cuts = [] ∧ ∀ z : TopZeroDecomp silentRule d b, a = z := by
  let t := emptyTower silentRule d b
  have hz : IsTopZeroCanonical t = true := by
    simp [t,emptyTower,IsTopZeroCanonical,LevelTower.stages?,LevelTower.cuts,realize,
       BlockRule.ends, silentRule]
  let a : TopZeroDecomp silentRule d b := ⟨t,validDecomp_emptyTower _ _ _,hz⟩
  exact ⟨a,rfl,fun z => topZeroDecomp_eq_of_sameCuts (z2 _ _ hz z.property.2)⟩
#print axioms zero_any_sub
#print axioms outer_iff_not_fixed
#print axioms silent_laws
#print axioms silent_tower
