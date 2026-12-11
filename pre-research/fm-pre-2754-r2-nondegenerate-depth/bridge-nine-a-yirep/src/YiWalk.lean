module
public import NineACut
public import Chan.Proofs.SameLevelSearchLead
@[expose] public section
namespace Yi
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Center Chan.Defs.Order Chan.Defs.Path
open Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws Chan.Proofs.CleanSplit Chan.Proofs.CenterBasics
open Chan.Proofs.SameLevelSearchLead
open Scratch.W5M9
universe u
variable {P : Type u} [LinearOrder P]

theorem existsFirst {xs : List (Seg P)} {a : Nat}
    (h : ∃ s, a ≤ s ∧ CanSeedCenter xs s = true) : ∃ s, firstSeedFrom xs a = some s := by
  obtain ⟨s,le,hs⟩ := h
  have hw := (canSeedCenter_iff_window3 _ _).1 hs
  obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp hw
  have hl := (window?_le_len hz).2
  apply Option.isSome_iff_exists.mp
  unfold firstSeedFrom
  apply List.find?_isSome.mpr
  exact ⟨s, List.mem_map.mpr ⟨s-a,List.mem_range.mpr (by omega),by omega⟩,hw⟩

theorem leadNext (sub : BlockRule.{u}) {xs : List (Seg P)} {a s : Nat}
    (h : firstSeedFrom xs a = some s) (q : List Nat) :
    subNext? (ruleBing sub) 0 xs q a = some (s+3) := by
  obtain ⟨ha,hw,_⟩ := firstSeedFrom_info h
  obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp hw
  have rr (j : Nat) : (ruleBing sub).rank 0 xs q a j = if j=s+3 then some 0 else none := by
    by_cases e : j=s+3 <;> simp [ruleBing,sameLevelSearchLeadRule,h,e]
  rw [Nine.next_eq,(Nine.onlyEnd _ _ (by omega) (window?_le_len hz).2 rr).2]; rfl

theorem leadNextNone (sub : BlockRule.{u}) {xs : List (Seg P)} {a : Nat}
    (h : firstSeedFrom xs a = none) (q : List Nat) :
    subNext? (ruleBing sub) 0 xs q a = none := by
  have rr (j : Nat) : (ruleBing sub).rank 0 xs q a j = none := by
    simp [ruleBing,sameLevelSearchLeadRule,h]
  simp [subNext?,Nine.endsNoRank _ _ _ _ _ rr]

theorem leadBook (zz : Zigzag P) {a s : Nat} {z : Center P}
    (h : firstSeedFrom zz.val.items a = some s)
    (w : Center.window? zz.val.items s (s+3) = some z) :
    blockCenters zz.val.items a (s+3) = [z] := by
  have hs := (firstSeedFrom_info h).1
  have win := (firstSeedFrom_info h).2.1
  have cs := (canSeedCenter_iff_window3 _ _).2 win
  have hfirst : firstSeedIn zz.val.items a (s+3) = some s := by
    rcases zigzag_firstSeedFrom_le_succ zz h with eq|eq <;> subst s
    · simp [firstSeedIn,List.range_one,cs]
    · have m := (firstSeedFrom_info h).2.2 a le_rfl (by omega)
      have neg : CanSeedCenter zz.val.items a = false := by
        apply Bool.eq_false_iff.mpr; intro hh; simpa [m] using (canSeedCenter_iff_window3 _ _).1 hh
      simp [firstSeedIn,show a+3≤a+1+3 by omega,
        show List.range 2 = [0,1] by rfl,neg,cs]
  have rest (n : Nat) : blockCentersAux zz.val.items (s+3) n (s+3) = [] := by
    cases n <;> simp [blockCentersAux,firstSeedIn]
  simp [blockCenters,blockCentersAux,hfirst,min_eq_left (window?_eq_some_of_extRun w),w,
    show a<s+3 by omega,rest]

abbrev reps (zz : Zigzag P) (sub : BlockRule.{u}) (f : Nat) (q : List Nat) (a : Nat) :=
  unitsOfBlocks .rep zz.val.items (subBlocksAux (ruleBing sub) 0 zz.val.items f q a)

theorem repsStep (zz : Zigzag P) (sub : BlockRule.{u}) {a s : Nat} {z : Center P}
    (h : firstSeedFrom zz.val.items a = some s)
    (w : Center.window? zz.val.items s (s+3) = some z) (f : Nat) (q : List Nat) :
    reps zz sub (f+1) q a = (a,s+3,z) :: reps zz sub f (a::q) (s+3) := by
  have hs := (firstSeedFrom_info h).1
  simp [reps, subBlocksAux,leadNext sub h, show a < s+3 by omega, unitsOfBlocks,
    blockUnits,leadBook zz h w]

end Yi
