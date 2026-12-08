module

public import Chan.Defs.Alt.Zigzag
public import Chan.Defs.Center.Center
public import Chan.Defs.Order.IntervalAlg
import Chan.Proofs.AltBasics
import Chan.Proofs.CenterBasics
import Chan.Proofs.OrderIntervals
import ChanLab.Proved.Mined2634.Seeding

namespace ChanLab.Mined2634

open Chan.Defs Chan.Defs.Alt Chan.Defs.Order

universe u

@[expose] public section

def sm_iff_pLeavesDown_p0_to_pGapDown2_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 4 ≤ z.val.items.length →
    let xs := z.val.items
    (((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesDown s | _, _ => False)) ↔ ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)))

def sm_iff_pLeavesUp_p0_to_pGapUp2_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 4 ≤ z.val.items.length →
    let xs := z.val.items
    (((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesUp s | _, _ => False)) ↔ ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)))

def sm_iff_nSeparatedDown_p0_to_nSeparatedUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .separatedDown | _, _ => False)) ↔ (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .separatedUp | _, _ => False)))

def sm_iff_nSeparatedDown_p0_to_nGapDown1_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .separatedDown | _, _ => False)) ↔ (¬ (match xs[i+0]?, xs[i+0+1]? with | some a, some b => gapDown a.range b.range | _, _ => False)))

def sm_iff_nSeparatedDown_p0_to_nGapUp1_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .separatedDown | _, _ => False)) ↔ (¬ (match xs[i+0]?, xs[i+0+1]? with | some a, some b => gapUp a.range b.range | _, _ => False)))

def sm_iff_nSeparatedDown_p0_to_nGapDown1_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .separatedDown | _, _ => False)) ↔ (¬ (match xs[i+1]?, xs[i+1+1]? with | some a, some b => gapDown a.range b.range | _, _ => False)))

def sm_iff_nSeparatedDown_p0_to_nGapUp1_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .separatedDown | _, _ => False)) ↔ (¬ (match xs[i+1]?, xs[i+1+1]? with | some a, some b => gapUp a.range b.range | _, _ => False)))

def sm_iff_nSeparatedDown_p0_to_nGapDown1_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .separatedDown | _, _ => False)) ↔ (¬ (match xs[i+2]?, xs[i+2+1]? with | some a, some b => gapDown a.range b.range | _, _ => False)))

def sm_iff_nSeparatedDown_p0_to_nGapUp1_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .separatedDown | _, _ => False)) ↔ (¬ (match xs[i+2]?, xs[i+2+1]? with | some a, some b => gapUp a.range b.range | _, _ => False)))

def sm_iff_nSeparatedDown_p0_to_nGapDown1_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .separatedDown | _, _ => False)) ↔ (¬ (match xs[i+3]?, xs[i+3+1]? with | some a, some b => gapDown a.range b.range | _, _ => False)))

def sm_iff_nSeparatedDown_p0_to_nGapUp1_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .separatedDown | _, _ => False)) ↔ (¬ (match xs[i+3]?, xs[i+3+1]? with | some a, some b => gapUp a.range b.range | _, _ => False)))

def sm_implies_pExtendsWith_p0_to_nLeavesDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 4 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_nSeed_p0_to_nLeavesDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 4 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (Center.CanSeedCenter xs (i+0) = true)) → (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_pLeavesDown_p0_to_nLeavesUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 4 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_nUp_p0_to_nLeavesUp_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+0]? with | some s => s.dir = .up | none => False)) → (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_nExtendsWith_p0_and_nGapDown2_p0_to_nLeavesDown_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) → (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_nExtendsWith_p1_and_nLeavesDown_p1_to_nGapDown2_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapDown a.range b.range | _, _ => False))

end

public section

theorem sm_iff_pLeavesDown_p0_to_pGapDown2_p1_proved : sm_iff_pLeavesDown_p0_to_pGapDown2_p1 := by
  intro P _ z i hi
  dsimp only
  simp only [Nat.add_zero]
  rw [List.getElem?_eq_getElem (by omega : i + 3 < z.val.items.length),
      List.getElem?_eq_getElem (by omega : i + 1 < z.val.items.length)]
  have h01 := zigzag_adj z (j := i) (by omega)
  have h12 := zigzag_adj z (j := i + 1) (by omega)
  have h23 := zigzag_adj z (j := i + 2) (by omega)
  have ho0 := (z.val.items[i]'(by omega)).range.ordered
  have ho1 := (z.val.items[i + 1]'(by omega)).range.ordered
  have ho2 := (z.val.items[i + 2]'(by omega)).range.ordered
  have ho3 := (z.val.items[i + 3]'(by omega)).range.ordered
  cases hd0 : (z.val.items[i]'(by omega)).dir with
  | up =>
    have ⟨hd1, _⟩ := h01.1 hd0
    have ⟨hd2, h12lo⟩ := h12.2 hd1
    have ⟨_, h23hi⟩ := h23.1 hd2
    constructor
    · intro h
      cases hw : Center.window? z.val.items i (i + 3) with
      | none => simp [hw] at h
      | some c =>
        simp only [hw] at h
        have hpc := zigzag_window3_props z (by omega) hw
        have hlt : (z.val.items[i + 3]'(by omega)).range.hi < c.core.lo := h
        have hle : c.core.lo ≤ (z.val.items[i + 3]'(by omega)).range.hi :=
          le_trans c.core.ordered (by rw [hpc.2.2.2.2.2.1, ← h23hi]; exact min_le_right _ _)
        exact False.elim (not_lt_of_ge hle hlt)
    · intro hgap
      have hle : (z.val.items[i + 1]'(by omega)).range.lo ≤ (z.val.items[i + 3]'(by omega)).range.hi := by
        rw [h12lo, ← h23hi]; exact ho2
      exact False.elim (not_lt_of_ge hle hgap)
  | down =>
    have ⟨hd1, h01lo⟩ := h01.2 hd0
    have ⟨hd2, h12hi⟩ := h12.1 hd1
    have ⟨_, h23lo⟩ := h23.2 hd2
    constructor
    · intro h
      cases hw : Center.window? z.val.items i (i + 3) with
      | none => simp [hw] at h
      | some c =>
        simp only [hw] at h
        have hpc := zigzag_window3_props z (by omega) hw
        have hlt : (z.val.items[i + 3]'(by omega)).range.hi < max (z.val.items[i]'(by omega)).range.lo (z.val.items[i + 2]'(by omega)).range.lo := by
          rw [← hpc.2.2.2.2.1]; exact h
        rcases lt_max_iff.mp hlt with h1 | h2
        · dsimp only [gapDown, gapUp]; rw [← h01lo]; exact h1
        · exact False.elim (not_lt_of_ge (by rw [h23lo]; exact ho3) h2)
    · intro hgap
      have hgap' : (z.val.items[i + 3]'(by omega)).range.hi < (z.val.items[i + 1]'(by omega)).range.lo := hgap
      have hov : overlaps (z.val.items[i]'(by omega)).range (z.val.items[i + 2]'(by omega)).range := by
        rw [Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi]
        refine ⟨by rw [h01lo, ← h12hi]; exact ho1, ?_⟩
        calc (z.val.items[i + 2]'(by omega)).range.lo
            = (z.val.items[i + 3]'(by omega)).range.lo := h23lo
          _ ≤ (z.val.items[i + 3]'(by omega)).range.hi := ho3
          _ ≤ (z.val.items[i + 1]'(by omega)).range.lo := le_of_lt hgap'
          _ = (z.val.items[i]'(by omega)).range.lo := h01lo.symm
          _ ≤ (z.val.items[i]'(by omega)).range.hi := ho0
      have hseed := (zigzag_canSeed_iff_overlaps z (by omega)).mpr hov
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp ((Chan.Proofs.CenterBasics.canSeedCenter_iff_window3 z.val.items i).mp hseed)
      have hpc := zigzag_window3_props z (by omega) hc
      rw [hc]
      dsimp only [Center.leavesDown, strictBelow]
      rw [hpc.2.2.2.2.1, h01lo]
      exact lt_of_lt_of_le hgap' (le_max_left _ _)

theorem sm_iff_pLeavesUp_p0_to_pGapUp2_p1_proved : sm_iff_pLeavesUp_p0_to_pGapUp2_p1 := by
  intro P _ z i hi
  dsimp only
  simp only [Nat.add_zero]
  rw [List.getElem?_eq_getElem (by omega : i + 3 < z.val.items.length),
      List.getElem?_eq_getElem (by omega : i + 1 < z.val.items.length)]
  have h01 := zigzag_adj z (j := i) (by omega)
  have h12 := zigzag_adj z (j := i + 1) (by omega)
  have h23 := zigzag_adj z (j := i + 2) (by omega)
  have ho0 := (z.val.items[i]'(by omega)).range.ordered
  have ho1 := (z.val.items[i + 1]'(by omega)).range.ordered
  have ho2 := (z.val.items[i + 2]'(by omega)).range.ordered
  have ho3 := (z.val.items[i + 3]'(by omega)).range.ordered
  cases hd0 : (z.val.items[i]'(by omega)).dir with
  | down =>
    have ⟨hd1, _⟩ := h01.2 hd0
    have ⟨hd2, h12hi⟩ := h12.1 hd1
    have ⟨_, h23lo⟩ := h23.2 hd2
    constructor
    · intro h
      cases hw : Center.window? z.val.items i (i + 3) with
      | none => simp [hw] at h
      | some c =>
        simp only [hw] at h
        have hpc := zigzag_window3_props z (by omega) hw
        have hlt : c.core.hi < (z.val.items[i + 3]'(by omega)).range.lo := h
        have hle : (z.val.items[i + 3]'(by omega)).range.lo ≤ c.core.hi :=
          le_trans (by rw [hpc.2.2.2.2.1, ← h23lo]; exact le_max_right _ _) c.core.ordered
        exact False.elim (not_lt_of_ge hle hlt)
    · intro hgap
      have hle : (z.val.items[i + 3]'(by omega)).range.lo ≤ (z.val.items[i + 1]'(by omega)).range.hi := by
        rw [← h23lo, h12hi]; exact ho2
      exact False.elim (not_lt_of_ge hle hgap)
  | up =>
    have ⟨hd1, h01hi⟩ := h01.1 hd0
    have ⟨hd2, h12lo⟩ := h12.2 hd1
    have ⟨_, h23hi⟩ := h23.1 hd2
    constructor
    · intro h
      cases hw : Center.window? z.val.items i (i + 3) with
      | none => simp [hw] at h
      | some c =>
        simp only [hw] at h
        have hpc := zigzag_window3_props z (by omega) hw
        have hlt : min (z.val.items[i]'(by omega)).range.hi (z.val.items[i + 2]'(by omega)).range.hi < (z.val.items[i + 3]'(by omega)).range.lo := by
          rw [← hpc.2.2.2.2.2.1]; exact h
        rcases min_lt_iff.mp hlt with h1 | h2
        · dsimp only [gapUp]; rw [← h01hi]; exact h1
        · exact False.elim (not_lt_of_ge (by rw [h23hi]; exact ho3) h2)
    · intro hgap
      have hgap' : (z.val.items[i + 1]'(by omega)).range.hi < (z.val.items[i + 3]'(by omega)).range.lo := hgap
      have hov : overlaps (z.val.items[i]'(by omega)).range (z.val.items[i + 2]'(by omega)).range := by
        rw [Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi]
        refine ⟨?_, by rw [← h12lo, h01hi]; exact ho1⟩
        calc (z.val.items[i]'(by omega)).range.lo
            ≤ (z.val.items[i]'(by omega)).range.hi := ho0
          _ = (z.val.items[i + 1]'(by omega)).range.hi := h01hi
          _ ≤ (z.val.items[i + 3]'(by omega)).range.lo := le_of_lt hgap'
          _ ≤ (z.val.items[i + 3]'(by omega)).range.hi := ho3
          _ = (z.val.items[i + 2]'(by omega)).range.hi := h23hi.symm
      have hseed := (zigzag_canSeed_iff_overlaps z (by omega)).mpr hov
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp ((Chan.Proofs.CenterBasics.canSeedCenter_iff_window3 z.val.items i).mp hseed)
      have hpc := zigzag_window3_props z (by omega) hc
      rw [hc]
      dsimp only [Center.leavesUp, strictAbove]
      rw [hpc.2.2.2.2.2.1, h01hi]
      exact lt_of_le_of_lt (min_le_left _ _) hgap'

theorem sm_iff_nSeparatedDown_p0_to_nSeparatedUp_p0_proved :
    sm_iff_nSeparatedDown_p0_to_nSeparatedUp_p0 := by
  intro P _ z i hi
  dsimp only
  have h := zigzag_not_separated z hi
  exact ⟨fun _ => h.2, fun _ => h.1⟩

theorem sm_iff_nSeparatedDown_p0_to_nGapDown1_p0_proved :
    sm_iff_nSeparatedDown_p0_to_nGapDown1_p0 := by
  intro P _ z i hi
  dsimp only
  have hsep := (zigzag_not_separated z hi).1
  have ha := List.getElem?_eq_getElem (by omega : i + 0 < z.val.items.length)
  have hb := List.getElem?_eq_getElem (by omega : i + 0 + 1 < z.val.items.length)
  rw [ha, hb]
  have hov := Chan.Proofs.AltBasics.zigzag_adjacent_overlaps z ha hb
  exact ⟨fun _ => ((Chan.Proofs.OrderIntervals.overlaps_iff_not_gap _ _).mp hov).2, fun _ => hsep⟩

theorem sm_iff_nSeparatedDown_p0_to_nGapUp1_p0_proved :
    sm_iff_nSeparatedDown_p0_to_nGapUp1_p0 := by
  intro P _ z i hi
  dsimp only
  have hsep := (zigzag_not_separated z hi).1
  have ha := List.getElem?_eq_getElem (by omega : i + 0 < z.val.items.length)
  have hb := List.getElem?_eq_getElem (by omega : i + 0 + 1 < z.val.items.length)
  rw [ha, hb]
  have hov := Chan.Proofs.AltBasics.zigzag_adjacent_overlaps z ha hb
  exact ⟨fun _ => ((Chan.Proofs.OrderIntervals.overlaps_iff_not_gap _ _).mp hov).1, fun _ => hsep⟩

theorem sm_iff_nSeparatedDown_p0_to_nGapDown1_p1_proved :
    sm_iff_nSeparatedDown_p0_to_nGapDown1_p1 := by
  intro P _ z i hi
  dsimp only
  have hsep := (zigzag_not_separated z hi).1
  have ha := List.getElem?_eq_getElem (by omega : i + 1 < z.val.items.length)
  have hb := List.getElem?_eq_getElem (by omega : i + 1 + 1 < z.val.items.length)
  rw [ha, hb]
  have hov := Chan.Proofs.AltBasics.zigzag_adjacent_overlaps z ha hb
  exact ⟨fun _ => ((Chan.Proofs.OrderIntervals.overlaps_iff_not_gap _ _).mp hov).2, fun _ => hsep⟩

theorem sm_iff_nSeparatedDown_p0_to_nGapUp1_p1_proved :
    sm_iff_nSeparatedDown_p0_to_nGapUp1_p1 := by
  intro P _ z i hi
  dsimp only
  have hsep := (zigzag_not_separated z hi).1
  have ha := List.getElem?_eq_getElem (by omega : i + 1 < z.val.items.length)
  have hb := List.getElem?_eq_getElem (by omega : i + 1 + 1 < z.val.items.length)
  rw [ha, hb]
  have hov := Chan.Proofs.AltBasics.zigzag_adjacent_overlaps z ha hb
  exact ⟨fun _ => ((Chan.Proofs.OrderIntervals.overlaps_iff_not_gap _ _).mp hov).1, fun _ => hsep⟩

theorem sm_iff_nSeparatedDown_p0_to_nGapDown1_p2_proved :
    sm_iff_nSeparatedDown_p0_to_nGapDown1_p2 := by
  intro P _ z i hi
  dsimp only
  have hsep := (zigzag_not_separated z hi).1
  have ha := List.getElem?_eq_getElem (by omega : i + 2 < z.val.items.length)
  have hb := List.getElem?_eq_getElem (by omega : i + 2 + 1 < z.val.items.length)
  rw [ha, hb]
  have hov := Chan.Proofs.AltBasics.zigzag_adjacent_overlaps z ha hb
  exact ⟨fun _ => ((Chan.Proofs.OrderIntervals.overlaps_iff_not_gap _ _).mp hov).2, fun _ => hsep⟩

theorem sm_iff_nSeparatedDown_p0_to_nGapUp1_p2_proved :
    sm_iff_nSeparatedDown_p0_to_nGapUp1_p2 := by
  intro P _ z i hi
  dsimp only
  have hsep := (zigzag_not_separated z hi).1
  have ha := List.getElem?_eq_getElem (by omega : i + 2 < z.val.items.length)
  have hb := List.getElem?_eq_getElem (by omega : i + 2 + 1 < z.val.items.length)
  rw [ha, hb]
  have hov := Chan.Proofs.AltBasics.zigzag_adjacent_overlaps z ha hb
  exact ⟨fun _ => ((Chan.Proofs.OrderIntervals.overlaps_iff_not_gap _ _).mp hov).1, fun _ => hsep⟩

theorem sm_iff_nSeparatedDown_p0_to_nGapDown1_p3_proved :
    sm_iff_nSeparatedDown_p0_to_nGapDown1_p3 := by
  intro P _ z i hi
  dsimp only
  have hsep := (zigzag_not_separated z hi).1
  have ha := List.getElem?_eq_getElem (by omega : i + 3 < z.val.items.length)
  have hb := List.getElem?_eq_getElem (by omega : i + 3 + 1 < z.val.items.length)
  rw [ha, hb]
  have hov := Chan.Proofs.AltBasics.zigzag_adjacent_overlaps z ha hb
  exact ⟨fun _ => ((Chan.Proofs.OrderIntervals.overlaps_iff_not_gap _ _).mp hov).2, fun _ => hsep⟩

theorem sm_iff_nSeparatedDown_p0_to_nGapUp1_p3_proved :
    sm_iff_nSeparatedDown_p0_to_nGapUp1_p3 := by
  intro P _ z i hi
  dsimp only
  have hsep := (zigzag_not_separated z hi).1
  have ha := List.getElem?_eq_getElem (by omega : i + 3 < z.val.items.length)
  have hb := List.getElem?_eq_getElem (by omega : i + 3 + 1 < z.val.items.length)
  rw [ha, hb]
  have hov := Chan.Proofs.AltBasics.zigzag_adjacent_overlaps z ha hb
  exact ⟨fun _ => ((Chan.Proofs.OrderIntervals.overlaps_iff_not_gap _ _).mp hov).1, fun _ => hsep⟩

theorem sm_implies_pExtendsWith_p0_to_nLeavesDown_p0_proved :
    sm_implies_pExtendsWith_p0_to_nLeavesDown_p0 := by
  intro P _ z i _
  dsimp only
  simp only [Nat.add_zero]
  intro hext hlv
  cases hw : Center.window? z.val.items i (i + 3) with
  | none => rw [hw] at hext; exact hext
  | some c =>
    cases hs : z.val.items[i + 3]? with
    | none => rw [hw, hs] at hext; exact hext
    | some s =>
      rw [hw, hs] at hext hlv
      exact (Chan.Proofs.CenterBasics.not_extendsWith_iff c s).mpr (Or.inr hlv) hext

theorem sm_implies_nSeed_p0_to_nLeavesDown_p0_proved :
    sm_implies_nSeed_p0_to_nLeavesDown_p0 := by
  intro P _ z i _
  dsimp only
  simp only [Nat.add_zero]
  intro hnseed hlv
  cases hw : Center.window? z.val.items i (i + 3) with
  | none => rw [hw] at hlv; exact hlv
  | some c =>
    exact hnseed ((Chan.Proofs.CenterBasics.canSeedCenter_iff_window3 z.val.items i).mpr (by rw [hw]; rfl))

theorem sm_implies_pLeavesDown_p0_to_nLeavesUp_p0_proved :
    sm_implies_pLeavesDown_p0_to_nLeavesUp_p0 := by
  intro P _ z i _
  dsimp only
  simp only [Nat.add_zero]
  intro hdn hup
  cases hw : Center.window? z.val.items i (i + 3) with
  | none => rw [hw] at hdn; exact hdn
  | some c =>
    cases hs : z.val.items[i + 3]? with
    | none => rw [hw, hs] at hdn; exact hdn
    | some s =>
      rw [hw, hs] at hdn hup
      exact Chan.Proofs.CenterBasics.leavesUp_not_leavesDown c s ⟨hup, hdn⟩

theorem sm_implies_nUp_p0_to_nLeavesUp_p2_proved : sm_implies_nUp_p0_to_nLeavesUp_p2 := by
  intro P _ z i hi
  dsimp only
  intro hnup hlv
  simp only [Nat.add_zero] at hnup
  rw [List.getElem?_eq_getElem (by omega : i < z.val.items.length)] at hnup
  have hgap := (sm_iff_pLeavesUp_p0_to_pGapUp2_p1_proved z (i + 2) (by omega)).mp
    (by simpa only [Nat.add_zero] using hlv)
  rw [List.getElem?_eq_getElem (by omega : i + 2 + 1 < z.val.items.length),
      List.getElem?_eq_getElem (by omega : i + 2 + 1 + 2 < z.val.items.length)] at hgap
  have hd0 : (z.val.items[i]'(by omega)).dir = .down := by
    cases h : (z.val.items[i]'(by omega)).dir with
    | up => exact False.elim (hnup h)
    | down => rfl
  have ⟨hd1, _⟩ := (zigzag_adj z (j := i) (by omega)).2 hd0
  have ⟨hd2, _⟩ := (zigzag_adj z (j := i + 1) (by omega)).1 hd1
  have ⟨hd3, _⟩ := (zigzag_adj z (j := i + 2) (by omega)).2 hd2
  have ⟨hd4, h34hi⟩ := (zigzag_adj z (j := i + 3) (by omega)).1 hd3
  have ⟨_, h45lo⟩ := (zigzag_adj z (j := i + 4) (by omega)).2 hd4
  have ho4 := (z.val.items[i + 4]'(by omega)).range.ordered
  have hle : (z.val.items[i + 2 + 1 + 2]'(by omega)).range.lo ≤ (z.val.items[i + 2 + 1]'(by omega)).range.hi := by
    rw [← h45lo, h34hi]; exact ho4
  exact not_lt_of_ge hle hgap

theorem sm_implies_nExtendsWith_p0_and_nGapDown2_p0_to_nLeavesDown_p1_proved :
    sm_implies_nExtendsWith_p0_and_nGapDown2_p0_to_nLeavesDown_p1 := by
  intro P _ z i hi
  dsimp only
  rintro ⟨hnext, hngap⟩ hlv
  simp only [Nat.add_zero] at hnext hngap
  rw [List.getElem?_eq_getElem (by omega : i < z.val.items.length),
      List.getElem?_eq_getElem (by omega : i + 2 < z.val.items.length)] at hngap
  have hgap2 := (sm_iff_pLeavesDown_p0_to_pGapDown2_p1_proved z (i + 1) (by omega)).mp
    (by simpa only [Nat.add_zero] using hlv)
  rw [List.getElem?_eq_getElem (by omega : i + 1 + 1 < z.val.items.length),
      List.getElem?_eq_getElem (by omega : i + 1 + 1 + 2 < z.val.items.length)] at hgap2
  have hgap2' : (z.val.items[i + 4]'(by omega)).range.hi < (z.val.items[i + 2]'(by omega)).range.lo := hgap2
  have h01 := zigzag_adj z (j := i) (by omega)
  have h12 := zigzag_adj z (j := i + 1) (by omega)
  have h23 := zigzag_adj z (j := i + 2) (by omega)
  have h34 := zigzag_adj z (j := i + 3) (by omega)
  have ho1 := (z.val.items[i + 1]'(by omega)).range.ordered
  have ho2 := (z.val.items[i + 2]'(by omega)).range.ordered
  have ho4 := (z.val.items[i + 4]'(by omega)).range.ordered
  cases hd0 : (z.val.items[i]'(by omega)).dir with
  | down =>
    have ⟨hd1, _⟩ := h01.2 hd0
    have ⟨hd2, _⟩ := h12.1 hd1
    have ⟨hd3, h23lo⟩ := h23.2 hd2
    have ⟨_, h34hi⟩ := h34.1 hd3
    have hle : (z.val.items[i + 2]'(by omega)).range.lo ≤ (z.val.items[i + 4]'(by omega)).range.hi := by
      rw [h23lo, ← h34hi]; exact (z.val.items[i + 3]'(by omega)).range.ordered
    exact not_lt_of_ge hle hgap2'
  | up =>
    have ⟨hd1, h01hi⟩ := h01.1 hd0
    have ⟨hd2, h12lo⟩ := h12.2 hd1
    have ⟨hd3, h23hi⟩ := h23.1 hd2
    have ⟨_, h34lo⟩ := h34.2 hd3
    have hov02 : overlaps (z.val.items[i]'(by omega)).range (z.val.items[i + 2]'(by omega)).range := by
      rw [Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi]
      exact ⟨not_lt.mp hngap, by rw [← h12lo, h01hi]; exact ho1⟩
    have hseed0 := (zigzag_canSeed_iff_overlaps z (by omega)).mpr hov02
    obtain ⟨c0, hc0⟩ := Option.isSome_iff_exists.mp
      ((Chan.Proofs.CenterBasics.canSeedCenter_iff_window3 z.val.items i).mp hseed0)
    have hpc0 := zigzag_window3_props z (by omega) hc0
    rw [hc0, List.getElem?_eq_getElem (by omega : i + 3 < z.val.items.length)] at hnext
    apply hnext
    dsimp only [Center.extendsWith]
    rw [Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi, hpc0.2.2.2.2.1, hpc0.2.2.2.2.2.1]
    exact ⟨max_le (by rw [← h23hi]; exact not_lt.mp hngap) (by rw [← h23hi]; exact ho2),
      le_min (by rw [h34lo, h01hi]; exact le_trans (le_trans ho4 (le_of_lt hgap2')) (by rw [← h12lo]; exact ho1))
        (by rw [h34lo]; exact le_trans ho4 (le_trans (le_of_lt hgap2') ho2))⟩

theorem sm_implies_nExtendsWith_p1_and_nLeavesDown_p1_to_nGapDown2_p0_proved :
    sm_implies_nExtendsWith_p1_and_nLeavesDown_p1_to_nGapDown2_p0 := by
  intro P _ z i hi
  dsimp only
  rintro ⟨hnext1, hnlv1⟩ hgap0
  simp only [Nat.add_zero] at hgap0
  rw [List.getElem?_eq_getElem (by omega : i < z.val.items.length),
      List.getElem?_eq_getElem (by omega : i + 2 < z.val.items.length)] at hgap0
  have hd0 : (z.val.items[i]'(by omega)).dir = .up := by
    by_contra hnu
    exact sm_implies_nUp_p0_to_nGapDown2_p0_proved z i (by omega)
      (by simp only [Nat.add_zero, List.getElem?_eq_getElem (by omega : i < z.val.items.length)]; exact hnu)
      (by simp only [Nat.add_zero, List.getElem?_eq_getElem (by omega : i < z.val.items.length),
        List.getElem?_eq_getElem (by omega : i + 2 < z.val.items.length)]; exact hgap0)
  have ⟨hd1, h01hi⟩ := (zigzag_adj z (j := i) (by omega)).1 hd0
  have ⟨hd2, h12lo⟩ := (zigzag_adj z (j := i + 1) (by omega)).2 hd1
  have ⟨hd3, h23hi⟩ := (zigzag_adj z (j := i + 2) (by omega)).1 hd2
  have ⟨_, h34lo⟩ := (zigzag_adj z (j := i + 3) (by omega)).2 hd3
  have ho0 := (z.val.items[i]'(by omega)).range.ordered
  have ho2 := (z.val.items[i + 2]'(by omega)).range.ordered
  have ho3 := (z.val.items[i + 3]'(by omega)).range.ordered
  have hov13 : overlaps (z.val.items[i + 1]'(by omega)).range (z.val.items[i + 3]'(by omega)).range := by
    rw [Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi]
    exact ⟨by rw [h12lo, ← h23hi]; exact ho2,
      le_trans ho3 (by rw [← h23hi, ← h01hi]; exact le_trans (le_of_lt hgap0) ho0)⟩
  have hseed1 := (zigzag_canSeed_iff_overlaps z (j := i + 1) (by omega)).mpr hov13
  obtain ⟨c1, hc1⟩ := Option.isSome_iff_exists.mp
    ((Chan.Proofs.CenterBasics.canSeedCenter_iff_window3 z.val.items (i + 1)).mp hseed1)
  rw [hc1, List.getElem?_eq_getElem (by omega : i + 1 + 3 < z.val.items.length)] at hnext1 hnlv1
  have hlu1 : c1.leavesUp (z.val.items[i + 1 + 3]'(by omega)) := by
    rcases (Chan.Proofs.CenterBasics.not_extendsWith_iff c1 (z.val.items[i + 1 + 3]'(by omega))).mp hnext1 with hu | hd
    · exact hu
    · exact False.elim (hnlv1 hd)
  have hgap2 := (sm_iff_pLeavesUp_p0_to_pGapUp2_p1_proved z (i + 1) (by omega)).mp
    (by simp only [Nat.add_zero, hc1, List.getElem?_eq_getElem (by omega : i + 1 + 3 < z.val.items.length)]; exact hlu1)
  rw [List.getElem?_eq_getElem (by omega : i + 1 + 1 < z.val.items.length),
      List.getElem?_eq_getElem (by omega : i + 1 + 1 + 2 < z.val.items.length)] at hgap2
  have hle : (z.val.items[i + 4]'(by omega)).range.lo ≤ (z.val.items[i + 2]'(by omega)).range.hi := by
    rw [← h34lo, h23hi]; exact ho3
  exact not_lt_of_ge hle hgap2

end

end ChanLab.Mined2634
