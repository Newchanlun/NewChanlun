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

theorem joined (zz : Zigzag P) (i : Nat) (len : i+1 < zz.val.items.length) :
    (zz.val.items[i]'(by omega)).zigEnd = (zz.val.items[i+1]'len).zigStart := by
  have m : i < (zz.val.items.zip zz.val.items.tail).length := by
    simp [List.length_zip, List.length_tail]; omega
  simpa [List.getElem_zip,List.getElem_tail] using zz.property _ (List.getElem_mem m)

theorem start_in_second_of_miss (a b c : Seg P)
    (dab : a.dir ≠ b.dir) (dbc : b.dir ≠ c.dir)
    (jab : a.zigEnd = b.zigStart) (jbc : b.zigEnd = c.zigStart)
    (miss : ¬ max (max a.range.lo b.range.lo) c.range.lo ≤ min (min a.range.hi b.range.hi) c.range.hi) :
    b.range.lo ≤ a.zigStart ∧ a.zigStart ≤ b.range.hi := by
  have ha := a.range.ordered
  have hb := b.range.ordered
  have hc := c.range.ordered
  cases h0 : a.dir <;> cases h1 : b.dir <;> cases h2 : c.dir <;>
    (try exact False.elim (dab (h0.trans h1.symm))) <;>
    (try exact False.elim (dbc (h1.trans h2.symm))) <;>
    simp only [Seg.zigEnd,Seg.zigStart,h0,h1,h2] at jab jbc ⊢
  · refine ⟨?_,jab ▸ ha⟩
    by_contra! bad
    apply miss
    simp only [max_le_iff,le_min_iff]
    grind [le_trans,le_of_lt]
  · refine ⟨jab ▸ ha,?_⟩
    by_contra! bad
    apply miss
    simp only [max_le_iff,le_min_iff]
    grind [le_trans,le_of_lt]

/-- 当前导一段不成核，下一段跨过块入口价；该段又是后继代表枢的首 Z 段。 -/
theorem delayedNoGap (zz : Zigzag P) {i : Nat} {z t : Center P}
    (w : Center.window? zz.val.items i (i+3) = some z)
    (miss : CanSeedCenter zz.val.items (i+3) = false)
    (v : Center.window? zz.val.items (i+4) (i+4+3) = some t) :
    ¬gapUp z.zZone.hull t.zZone.hull ∧ ¬gapDown z.zZone.hull t.zZone.hull := by
  have l1 := (window?_le_len w).2
  have l2 := (window?_le_len v).2
  let xs := zz.val.items
  let d := xs[i+2]'(by dsimp [xs]; omega)
  let a := xs[i+3]'(by dsimp [xs]; omega)
  let b := xs[i+4]'(by dsimp [xs]; omega)
  let c := xs[i+5]'(by dsimp [xs]; omega)
  have hd : d ∈ z.zSegs := by
    rw [window?_zSegs_eq_evens zz.val w, Nine.extractThree _ _ l1]; simp [evens,d,xs]
  have hb : b ∈ t.zSegs := by
    rw [window?_zSegs_eq_evens zz.val v, Nine.extractThree _ _ l2]; simp [evens,b,xs]
  have neg : ¬ max (max a.range.lo b.range.lo) c.range.lo ≤ min (min a.range.hi b.range.hi) c.range.hi := by
    unfold CanSeedCenter at miss
    rw [List.getElem?_eq_getElem (by omega : i+3 < zz.val.items.length),
        List.getElem?_eq_getElem (by omega : i+3+1 < zz.val.items.length),
        List.getElem?_eq_getElem (by omega : i+3+2 < zz.val.items.length)] at miss
    exact of_decide_eq_false miss
  have cross := start_in_second_of_miss a b c
    (List.isChain_iff_getElem.mp zz.val.alternating (i+3) (by omega))
    (List.isChain_iff_getElem.mp zz.val.alternating (i+4) (by omega))
    (joined zz (i+3) (by omega)) (joined zz (i+4) (by omega)) neg
  have j : d.zigEnd = a.zigStart := joined zz (i+2) (by omega)
  rw [← j] at cross
  have ed : d.range.lo ≤ d.zigEnd ∧ d.zigEnd ≤ d.range.hi := by
    cases h : d.dir <;> simp [Seg.zigEnd,h,d.range.ordered]
  have left := zZone_hull_contains_zSegs z d hd
  have right := zZone_hull_contains_zSegs t b hb
  exact ⟨not_lt_of_ge (right.1.trans (cross.1.trans (ed.2.trans left.2))),
    not_lt_of_ge (left.1.trans (ed.1.trans (cross.2.trans right.2)))⟩

theorem nextNoJoin (zz : Zigzag P) {i s : Nat} {z t : Center P}
    (w : Center.window? zz.val.items i (i+3) = some z)
    (first : firstSeedFrom zz.val.items (i+3) = some s)
    (v : Center.window? zz.val.items s (s+3) = some t) (rc : Bool) :
    joinKind rc z t = none := by
  have nogap : ¬gapUp z.zZone.hull t.zZone.hull ∧ ¬gapDown z.zZone.hull t.zZone.hull := by
    rcases zigzag_firstSeedFrom_le_succ zz first with rfl|rfl
    · exact Nine.adjacentNoGap zz w v
    · have m := (firstSeedFrom_info first).2.2 (i+3) le_rfl (by omega)
      have miss : CanSeedCenter zz.val.items (i+3) = false := by
        apply Bool.eq_false_iff.mpr; intro h; simpa [m] using (canSeedCenter_iff_window3 _ _).1 h
      exact delayedNoGap zz w miss v
  unfold joinKind
  split <;> simp [nogap.1,nogap.2]

end Yi
