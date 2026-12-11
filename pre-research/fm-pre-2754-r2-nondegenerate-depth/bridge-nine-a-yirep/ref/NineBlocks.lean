module
public import NineGeometry
@[expose] public section
namespace Nine
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Center Chan.Defs.Path Chan.Defs.Order
open Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws Chan.Proofs.CleanSplit Chan.Proofs.CenterBasics
open Scratch.WF1M9Rev
universe u
variable {P : Type u} [LinearOrder P]

theorem endsLast (r : BlockRule.{u}) (xs : List (Seg P)) (k i : Nat) (p : List Nat) (e : xs.length ≤ i) :
    r.ends k xs p i = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  rintro ⟨j,sc⟩ hm
  have := mem_ends r k xs hm
  omega

theorem endsNoRank (r : BlockRule.{u}) (xs : List (Seg P)) (k i : Nat) (p : List Nat)
    (e : ∀ j, r.rank k xs p i j = none) : r.ends k xs p i = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  rintro ⟨j,sc⟩ hm
  have h := (mem_ends r k xs hm).2.2
  simp [e] at h

theorem walkNil (r : BlockRule.{u}) (xs : List (Seg P)) (k i : Nat) (p : List Nat)
    (h : r.ends k xs p i = []) : subWalk r k xs p i = [] := by
  rw [subWalk]; simp [subWinners,h]

theorem walkCons (r : BlockRule.{u}) (xs : List (Seg P)) (k i e : Nat) (p : List Nat)
    (h : winners r k xs p i = [e]) :
    subWalk r k xs p i = (e, r.confirmed k xs p i e)::subWalk r k xs (i::p) e := by
  obtain ⟨sc,hm⟩ := winner_mem r k xs h
  have ⟨hlt,hle,_⟩ := mem_ends r k xs hm
  change subWinners r k xs p i = [e] at h
  rw [subWalk,h]; simp [hlt,hle]

theorem bingStep {xs : List (Seg P)} {i k : Nat} (hk : k ≤ 1)
    (h : CanSeedCenter xs i = true) (p : List Nat) :
    subWalk bingRule1 k xs p i = (i+3,true)::subWalk bingRule1 k xs (i::p) (i+3) := by
  have w := (canSeedCenter_iff_window3 _ _).1 h
  obtain ⟨z,hw⟩ := Option.isSome_iff_exists.mp w
  have rr : ∀ j, bingRule1.rank k xs p i j = if j=i+3 then some 0 else none := by
    intro j; rcases (show k=0 ∨ k=1 by omega) with rfl|rfl <;> by_cases e : j=i+3 <;>
      simp [bingRule1,bingRule,sameLevelRule,e,w]
  rw [walkCons _ _ _ _ _ _ (onlyEnd _ _ (by omega) (window?_le_len hw).2 rr).2]
  rcases (show k=0 ∨ k=1 by omega) with rfl|rfl <;> simp [bingRule1,bingRule,sameLevelRule,w]

abbrev Three (z t q : Center P) := [[z],[t],[q]]
theorem group3 (a b c : Center P) (h : chainDir? [a,b] = none) :
    groupLen (Three a b c) = 1 := by
  change 1 + ([2,3].takeWhile _).length = 1
  have hn : joinsUpTo (Three a b c) 2 = false := by simpa [joinsUpTo,Three] using congrArg Option.isSome h
  simp [hn]

theorem group2 (a b : Center P) (h : chainDir? [a,b] = none) :
    groupLen [[a],[b]] = 1 := by
  change 1 + ([2].takeWhile _).length = 1
  have hn : joinsUpTo [[a],[b]] 2 = false := by simpa [joinsUpTo] using congrArg Option.isSome h
  simp [hn]

/-- 收口到每格的实际单枢（不是仅检查投影标签）。 -/
theorem finishedThree {xs : List (Seg P)} {s : Nat} {z : Center P}
    (hz : Center.window? xs s (s+3) = some z) :
    ∃ b : Finished xs, b.first = s ∧ b.stop = s+3 ∧ b.centers = [z] ∧
      classifyTrend b = some .consolidation := by
  have hf := win_fields hz
  have hh := window?_le_len hz
  have hstart : z.start = s := by
    unfold Center.window? at hz
    repeat' (first | split at hz | contradiction)
    simp at hz; subst z; rfl
  have hstop : z.stop = s+3 := by
    have hh' := congrArg List.length hf.1
    simp [Center.stop,hstart]; simp [List.extract] at hh'; omega
  refine ⟨⟨s,s+3,⟨by omega,hh.2⟩,[z],?_,by simp,?_⟩,rfl,rfl,rfl,rfl⟩
  · intro z' hm; rw [List.mem_singleton.mp hm]
    exact ⟨by omega, by omega, by simpa [hstart,hstop,Center.cover] using hf.1⟩
  · intro j _ hs hj _; simp; omega
end Nine
