module
public import NineCarry
@[expose] public section
namespace Nine
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Center Chan.Defs.Path Chan.Defs.Order
open Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws Chan.Proofs.CleanSplit Chan.Proofs.CenterBasics
open Scratch.WF1M9Rev
universe u
variable {P : Type u} [LinearOrder P]

theorem centersThree {xs : List (Seg P)} {s : Nat} {z : Center P}
    (w : Center.window? xs s (s+3) = some z) : blockCenters xs s (s+3) = [z] := by
  have hseed := canSeedCenter_of_window3 (show (Center.window? xs s (s+3)).isSome = true by simp [w])
  have hext := window?_eq_some_of_extRun w
  rw [blockCenters]
  simp only [le_refl, ite_true, show s+3-2-s=1 by omega, List.range_one, List.map_cons,
    List.map_nil, Nat.add_zero, List.find?_cons, hseed, min_eq_left hext, w, Nat.lt_add_of_pos_right (by decide : 0<3), and_self]
  have hempty : blockCenters xs (s+3) (s+3) = [] := by rw [blockCenters]; simp
  simp [hempty]

theorem extractThree (xs : List (Seg P)) (s : Nat) (le : s+3 ≤ xs.length) :
    xs.extract s (s+3) = [xs[s]'(by omega), xs[s+1]'(by omega), xs[s+2]'(by omega)] := by
  apply List.ext_getElem
  · simp [List.extract]; omega
  · intro j hj hj'; simp at hj'
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl <;> simp [List.extract]

theorem adjacentNoGap (zz : Zigzag P) {s : Nat} {z t : Center P}
    (w : Center.window? zz.val.items s (s+3) = some z)
    (v : Center.window? zz.val.items (s+3) (s+3+3) = some t) :
    ¬gapUp z.zZone.hull t.zZone.hull ∧ ¬gapDown z.zZone.hull t.zZone.hull := by
  have l1 := (window?_le_len w).2
  have l2 := (window?_le_len v).2
  let a := zz.val.items[s+2]'(by omega)
  let b := zz.val.items[s+3]'(by omega)
  have ha : a ∈ z.zSegs := by
    rw [window?_zSegs_eq_evens zz.val w, extractThree _ _ l1]; simp [evens, a]
  have hb : b ∈ t.zSegs := by
    rw [window?_zSegs_eq_evens zz.val v, extractThree _ _ l2]; simp [evens, b]
  have hh : a.zigEnd = b.zigStart := by
    have m : s+2 < (zz.val.items.zip zz.val.items.tail).length := by
      simp [List.length_zip, List.length_tail]; omega
    have hh := zz.property _ (List.getElem_mem m)
    simpa [List.getElem_zip, List.getElem_tail, a, b] using hh
  have r1 : a.range.lo ≤ a.zigEnd ∧ a.zigEnd ≤ a.range.hi := by
    cases h : a.dir <;> simp [Seg.zigEnd,h,a.range.ordered]
  have r2 : b.range.lo ≤ b.zigStart ∧ b.zigStart ≤ b.range.hi := by
    cases h : b.dir <;> simp [Seg.zigStart,h,b.range.ordered]
  have h1 := zZone_hull_contains_zSegs z a ha
  have h2 := zZone_hull_contains_zSegs t b hb
  exact ⟨not_lt_of_ge (h2.1.trans (r2.1.trans (hh ▸ r1.2.trans h1.2))),
         not_lt_of_ge (h1.1.trans (r1.1.trans (hh.symm ▸ r2.2.trans h2.2)))⟩

theorem noChain {a b : Center P} (h : ¬gapUp a.zZone.hull b.zZone.hull ∧ ¬gapDown a.zZone.hull b.zZone.hull) :
    chainDir? [a,b] = none := by simp [chainDir?,h.1,h.2]
end Nine
