import Hands
namespace HandCases
open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Path Chan.Defs.Level Chan.Defs.Center Chan.Defs.Signal
def certified? (ps : List Nat) (zstart depth : Nat) (keep : Bool) : Option (Decomposition Nat) := do
  let xs := segs ps
  let za := Center.window? xs 0 3
  let zb := Center.window? xs 4 7
  let zc := Center.window? xs zstart (zstart+4)
  match za, zb, zc with
  | some a, some b, some c =>
    if hf : (0 < 8 ∧ 8 ≤ xs.length) ∧
        (∀ z ∈ [a,b], 0 ≤ z.start ∧ z.stop ≤ 8 ∧ xs.extract z.start z.stop = z.cover) ∧
        [a,b].Pairwise (fun x y => x.stop ≤ y.start) ∧
        (∀ i ∈ List.range 8, 0 ≤ i → i+3 ≤ 8 → CanSeedCenter xs i = true →
          [a,b].any (fun z => decide (i < z.stop ∧ z.start < i+3)) = true) then
      let f : Finished xs := ⟨0,8,hf.1,[a,b],hf.2.1,hf.2.2.1,hf.2.2.2⟩
      let zs : List (Center Nat) := if keep then [a,b,c] else [a,b]
      if h : zs.Pairwise (fun x y => x.stop ≤ y.start) ∧
          (∀ z ∈ zs, z.stop ≤ xs.length ∧ xs.extract z.start z.stop = z.cover) ∧
          (∀ z ∈ zs, ∀ j ∈ ([0,8] : List Nat), j ≤ z.start ∨ z.stop ≤ j) ∧
          (zs.filter (fun z => decide (0 ≤ z.start ∧ z.stop ≤ 8)) = [a,b]) then
        let ledger : StageLedger handRule depth xs [0,8] := {
          validMarks := ⟨by decide, by decide, by intro j hj; simp at hj; rcases hj with rfl | rfl <;> omega⟩
          price i := DirectedEndpoints.fromSeg xs[i.val]
          legal := by
            intro p hp
            have he : p = ((0,8),0) := by simpa using hp
            subst p
            rfl
          completed := [f]
          aligned := rfl
          centers := zs
          chronological := h.1
          actual := h.2.1
          respectsCuts := h.2.2.1
          accounts := by intro t ht; simp at ht; subst t; exact h.2.2.2
          origin := 8
          originBounded := hf.1.2 }
        some ⟨depth,handRule,xs,[0,8],ledger,(fun i => xs[i]?.map Seg.dir),by intros; rfl⟩
      else none
    else none
  | _, _, _ => none

end HandCases
