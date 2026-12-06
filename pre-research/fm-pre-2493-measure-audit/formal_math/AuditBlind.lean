import ChanExplore.Measure2493.PartBGates
open Chan.Defs Chan.Defs.Level Chan.Defs.Alt Chan.Defs.Order
open Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws
open ChanExplore.Measure2493 ChanExplore.Measure2493.PartB
universe u
theorem preferred_survives {r : BlockRule.{u}} {g : BlockGate.{u}} {A : Type u} [LinearOrder A]
    {k i j : Nat} {xs : List (Seg A)} {past : List Nat}
    (hp : r.preferred k xs past i j = true) (hg : g.pass xs i j = true) :
    (naiveFilterRule r g).preferred k xs past i j = true := by
  unfold BlockRule.preferred at hp ⊢
  cases hr : r.rank k xs past i j with
  | none => simp [hr] at hp
  | some sc =>
    simp only [hr, Bool.and_eq_true, decide_eq_true_eq] at hp
    have hrg : (naiveFilterRule r g).rank k xs past i j = some sc := by simp [naiveFilterRule,hg,hr]
    rw [hrg]
    simp only [hp.1, and_self, decide_true, Bool.true_and]
    apply List.all_eq_true.mpr
    intro e he
    obtain ⟨hlt,hle,hre⟩ := mem_ends (naiveFilterRule r g) k xs he
    change (if g.pass xs i e.1 then r.rank k xs past i e.1 else none) = some e.2 at hre
    split at hre
    · apply List.all_eq_true.mp hp.2 e
      refine List.mem_filterMap.mpr ⟨e.1,List.mem_range.mpr (by omega), ?_⟩
      simp [hlt,hre]
    · contradiction

theorem blind_stable {r : BlockRule.{u}} {g : BlockGate.{u}} (hc : LawContracts r)
    (hstable : LawStable r) (hgate : GateLaws g) : LawStable (naiveFilterRule r g) := by
  intro A _ k xs ys past i j hcf hpre
  change (g.pass xs i j && r.confirmed k xs past i j) = true at hcf
  simp only [Bool.and_eq_true] at hcf
  obtain ⟨hx, hcx⟩ := hcf
  obtain ⟨hs,hp,hr,hpy,hcy⟩ := hstable k xs ys past i j hcx hpre
  have hy : g.pass ys i j = true := (hgate.prefixLocal hpre i j (hc k xs past i j hs).2).trans hx
  exact ⟨by simpa [naiveFilterRule,hx] using hs, preferred_survives hp hx,
    by simpa [naiveFilterRule,hx,hy] using hr, preferred_survives hpy hy,
    by simp [naiveFilterRule,hy,hcy]⟩
example : LawStable (naiveFilterRule (carryNineRule .default) gate1.{0}) :=
  blind_stable (carryNine_contracts _) (carryNine_stable _) gate1_laws
example : LawStable (naiveFilterRule (carryNineRule .default) gate2.{0}) :=
  blind_stable (carryNine_contracts _) (carryNine_stable _) gate2_laws
#print axioms blind_stable
