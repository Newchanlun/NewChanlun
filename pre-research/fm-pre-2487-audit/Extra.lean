import ChanExplore.Leading2487.UpperAndCleanSplit
open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Path
open Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws ChanExplore.Leading2487

namespace Audit2487
universe u
variable {P : Type u} [LinearOrder P]

theorem cFinite (d : Nat) (sub : BlockRule.{u}) (hd : DeterministicRule sub) (hm : MinThree sub)
    (dir : CoarseDirPolicy) (base : AltSeq P) : LocalCanonicalUnique (ruleC1c d sub) dir base := by
  apply localCanonical_exists_unique_of_shrink (ruleC1c_det d sub hd)
  intro k xs j js w
  by_cases h : k < d
  · left
    have q : ∀ p a b sc, (ruleC1c d sub).rank k xs p a b = some sc → a + 3 ≤ b := by
      intro p a b sc hr
      exact hm k xs p a b sc (by simpa [ruleC1c,h] using hr)
    have := walk_size (ruleC1c d sub) k xs w q (Nat.zero_le _)
    simp at this ⊢; omega
  · right
    intro ys
    apply List.filterMap_eq_nil_iff.mpr
    intro n _
    have h1 : ¬k+1 < d := by omega
    have h2 : k+1 ≠ d := by omega
    simp [ruleC1c,h1,h2]

theorem earlyFalse (xs : List (Seg P)) (seed j : Nat) (h : xs.length ≤ 5) :
    earlyTimingPullback xs seed j = false := by
  apply Bool.eq_false_iff.mpr; intro hp
  unfold earlyTimingPullback at hp; dsimp only at hp
  obtain ⟨e,_,he⟩ := List.any_eq_true.mp hp
  cases hz : Center.window? (xs.take j) seed (seed+3+e) with
  | none => simp [hz] at he
  | some z =>
    simp only [hz] at he
    let ys := xs.take j
    have hs : 3 ≤ z.stop := by simp [Center.stop,Center.cover]; omega
    have bad (k : Nat) (hk : k ∈ [z.stop-1,z.stop]) :
        firstSeedFrom ys (k+1) = none := by
      cases hf : firstSeedFrom ys (k+1) with
      | none => rfl
      | some n =>
        have hi := firstSeedFrom_info hf
        obtain ⟨_,hw⟩ := Option.isSome_iff_exists.mp hi.2.1
        have hh := (window?_le_len hw).2
        have hy : ys.length ≤ xs.length := by simp [ys]
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
        omega
    cases hu : z.departureIndex? .up ys with
    | some k =>
      have hm : k ∈ [z.stop-1,z.stop] := List.mem_of_find?_eq_some hu
      change (((z.departureIndex? .up ys <|> z.departureIndex? .down ys).bind _).any _) = true at he
      simp [hu,bad k hm,ys] at *
    | none =>
      cases hd : z.departureIndex? .down ys with
      | none =>
        change (((z.departureIndex? .up ys <|> z.departureIndex? .down ys).bind _).any _) = true at he
        simp [hu,hd] at he
      | some k =>
        have hm : k ∈ [z.stop-1,z.stop] := List.mem_of_find?_eq_some hd
        change (((z.departureIndex? .up ys <|> z.departureIndex? .down ys).bind _).any _) = true at he
        simp [hu,hd,bad k hm,ys] at *

def params (e : EntryPolicy) (search : Bool) : CarryNineParams :=
  ⟨.seeded,.afterNine,e,search⟩

theorem shortRank (xs : List (Seg P)) (h : xs.length ≤ 5) (e : EntryPolicy)
    (search : Bool) (past : List Nat) (k i j : Nat) (hj : j ≤ xs.length) :
    (carryNineRule (params e search)).rank k xs past i j =
      ((carrySeed? (params e search) xs (carryStart (params e search) i)).bind
        fun s => if j = s+3 then some 0 else none) := by
  let p := params e search
  change carryScore p xs past i j = _
  unfold carryScore carryClass
  cases hf : carrySeed? p xs (carryStart p i) with
  | none => simp [p]
  | some s =>
    have hn : ¬s+9 ≤ j := by omega
    have ht : p.timing = .seeded := rfl
    have hj' : ¬j > xs.length := by omega
    change carrySeed? (params e search) xs (carryStart (params e search) i) = some s at hf
    simp only [p,Option.bind_some]
    by_cases he : j = s+3
    · subst j
      have gg : ¬s+6 ≤ s := by omega
      simp [hj',gg,earlyFalse xs s (s+3) h,params]
    · by_cases hl : j < s+3 <;> simp [he,hl,hj',hn,earlyFalse xs s j h,params]

end Audit2487
