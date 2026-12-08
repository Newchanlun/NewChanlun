module

public import Chan.Defs.Alt.Zigzag
public import Chan.Defs.Center.Center
public import Chan.Defs.Level.Rule
public import Chan.Defs.Order.IntervalAlg
import Chan.Proofs.AltBasics
import Chan.Proofs.CenterBasics
import Chan.Proofs.OrderIntervals
import ChanLab.Proved.Mined2634.Seeding
import ChanLab.Proved.Mined2634.Extension

namespace ChanLab.Mined2634

open Chan.Defs Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Level

universe u

@[expose] public section

def sm_implies_nSeed_p0_to_nContains1_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 3 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (Center.CanSeedCenter xs (i+0) = true)) → (¬ (match xs[i+0]?, xs[i+0+1]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nContains1_p1_to_pSeed_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 3 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+1]?, xs[i+1+1]? with | some a, some b => a.range.contains b.range | _, _ => False)) → ((Center.CanSeedCenter xs (i+0) = true))

def sm_implies_nContains1_p0_to_nContains2_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 3 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+0]?, xs[i+0+1]? with | some a, some b => a.range.contains b.range | _, _ => False)) → (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nContains1_p1_to_nContains2_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 3 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+1]?, xs[i+1+1]? with | some a, some b => a.range.contains b.range | _, _ => False)) → (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nExtendsWith_p0_to_nContains2_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 4 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nContains2_p0_and_pContains1_p0_to_nContains1_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 3 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match xs[i+0]?, xs[i+0+1]? with | some a, some b => a.range.contains b.range | _, _ => False)) → (¬ (match xs[i+1]?, xs[i+1+1]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nExtRunGe5_p0_and_pContains1_p0_to_nExtendsWith_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (5 ≤ extRun xs (i+0))) ∧ ((match xs[i+0]?, xs[i+0+1]? with | some a, some b => a.range.contains b.range | _, _ => False)) → (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_nExtRunGe5_p0_and_pContains1_p2_to_nContains2_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (5 ≤ extRun xs (i+0))) ∧ ((match xs[i+2]?, xs[i+2+1]? with | some a, some b => a.range.contains b.range | _, _ => False)) → (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nContains1_p3_and_nExtRunGe5_p0_to_nContains2_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+3]?, xs[i+3+1]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ (¬ (5 ≤ extRun xs (i+0))) → (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nContains1_p3_and_nExtRunGe5_p0_to_nExtendsWith_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+3]?, xs[i+3+1]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ (¬ (5 ≤ extRun xs (i+0))) → (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_nCoresOverlap_p0_and_pContains2_p0_to_nExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .coresOverlap | _, _ => False)) ∧ ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) → (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

end

public section

theorem sm_implies_nSeed_p0_to_nContains1_p0_proved : sm_implies_nSeed_p0_to_nContains1_p0 := by
  intro P _ z i hi
  dsimp only
  simp only [Nat.add_zero]
  intro hnseed hcont
  rw [List.getElem?_eq_getElem (by omega : i < z.val.items.length),
      List.getElem?_eq_getElem (by omega : i + 1 < z.val.items.length)] at hcont
  have hadj := Chan.Proofs.AltBasics.zigzag_adjacent_overlaps z
    (List.getElem?_eq_getElem (by omega : i + 1 < z.val.items.length))
    (List.getElem?_eq_getElem (by omega : i + 1 + 1 < z.val.items.length))
  obtain ⟨p, hp1, hp2⟩ := (Chan.Proofs.OrderIntervals.overlaps_iff_exists_common _ _).mp hadj
  have hov : overlaps (z.val.items[i]'(by omega)).range (z.val.items[i + 2]'(by omega)).range :=
    (Chan.Proofs.OrderIntervals.overlaps_iff_exists_common _ _).mpr
      ⟨p, ⟨le_trans hcont.1 hp1.1, le_trans hp1.2 hcont.2⟩, hp2⟩
  exact hnseed ((zigzag_canSeed_iff_overlaps z hi).mpr hov)

theorem sm_implies_nContains1_p1_to_pSeed_p0_proved : sm_implies_nContains1_p1_to_pSeed_p0 := by
  intro P _ z i hi
  dsimp only
  simp only [Nat.add_zero]
  intro hncont
  rw [List.getElem?_eq_getElem (by omega : i + 1 < z.val.items.length),
      List.getElem?_eq_getElem (by omega : i + 1 + 1 < z.val.items.length)] at hncont
  apply (zigzag_canSeed_iff_overlaps z hi).mpr
  rw [Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi]
  have h01 := zigzag_adj z (j := i) (by omega)
  have h12 := zigzag_adj z (j := i + 1) (by omega)
  have ho0 := (z.val.items[i]'(by omega)).range.ordered
  have ho1 := (z.val.items[i + 1]'(by omega)).range.ordered
  cases hd0 : (z.val.items[i]'(by omega)).dir with
  | up =>
    have ⟨hd1, h01hi⟩ := h01.1 hd0
    have ⟨_, h12lo⟩ := h12.2 hd1
    have hhi : (z.val.items[i + 1]'(by omega)).range.hi < (z.val.items[i + 2]'(by omega)).range.hi := by
      by_contra hge
      exact hncont ⟨le_of_eq h12lo, not_lt.mp hge⟩
    exact ⟨le_trans ho0 (by rw [h01hi]; exact le_of_lt hhi), by rw [← h12lo, h01hi]; exact ho1⟩
  | down =>
    have ⟨hd1, h01lo⟩ := h01.2 hd0
    have ⟨_, h12hi⟩ := h12.1 hd1
    have hlo : (z.val.items[i + 2]'(by omega)).range.lo < (z.val.items[i + 1]'(by omega)).range.lo := by
      by_contra hge
      exact hncont ⟨not_lt.mp hge, le_of_eq h12hi.symm⟩
    exact ⟨by rw [h01lo, ← h12hi]; exact ho1, le_trans (le_of_lt hlo) (by rw [← h01lo]; exact ho0)⟩

theorem sm_implies_nContains1_p0_to_nContains2_p0_proved :
    sm_implies_nContains1_p0_to_nContains2_p0 := by
  intro P _ z i hi
  dsimp only
  simp only [Nat.add_zero]
  intro hncont1 hcont2
  rw [List.getElem?_eq_getElem (by omega : i < z.val.items.length),
      List.getElem?_eq_getElem (by omega : i + 1 < z.val.items.length)] at hncont1
  rw [List.getElem?_eq_getElem (by omega : i < z.val.items.length),
      List.getElem?_eq_getElem (by omega : i + 2 < z.val.items.length)] at hcont2
  have h01 := zigzag_adj z (j := i) (by omega)
  have h12 := zigzag_adj z (j := i + 1) (by omega)
  cases hd0 : (z.val.items[i]'(by omega)).dir with
  | up =>
    have ⟨hd1, h01hi⟩ := h01.1 hd0
    have ⟨_, h12lo⟩ := h12.2 hd1
    exact hncont1 ⟨by rw [h12lo]; exact hcont2.1, le_of_eq h01hi.symm⟩
  | down =>
    have ⟨hd1, h01lo⟩ := h01.2 hd0
    have ⟨_, h12hi⟩ := h12.1 hd1
    exact hncont1 ⟨le_of_eq h01lo, by rw [h12hi]; exact hcont2.2⟩

theorem sm_implies_nContains1_p1_to_nContains2_p0_proved :
    sm_implies_nContains1_p1_to_nContains2_p0 := by
  intro P _ z i hi
  dsimp only
  simp only [Nat.add_zero]
  intro hncont1 hcont2
  rw [List.getElem?_eq_getElem (by omega : i + 1 < z.val.items.length),
      List.getElem?_eq_getElem (by omega : i + 1 + 1 < z.val.items.length)] at hncont1
  rw [List.getElem?_eq_getElem (by omega : i < z.val.items.length),
      List.getElem?_eq_getElem (by omega : i + 2 < z.val.items.length)] at hcont2
  have h01 := zigzag_adj z (j := i) (by omega)
  have h12 := zigzag_adj z (j := i + 1) (by omega)
  cases hd0 : (z.val.items[i]'(by omega)).dir with
  | up =>
    have ⟨hd1, h01hi⟩ := h01.1 hd0
    have ⟨_, h12lo⟩ := h12.2 hd1
    exact hncont1 ⟨le_of_eq h12lo, by rw [← h01hi]; exact hcont2.2⟩
  | down =>
    have ⟨hd1, h01lo⟩ := h01.2 hd0
    have ⟨_, h12hi⟩ := h12.1 hd1
    exact hncont1 ⟨by rw [← h01lo]; exact hcont2.1, le_of_eq h12hi.symm⟩

theorem sm_implies_nExtendsWith_p0_to_nContains2_p0_proved :
    sm_implies_nExtendsWith_p0_to_nContains2_p0 := by
  intro P _ z i hi
  dsimp only
  simp only [Nat.add_zero]
  intro hnext hcont2
  rw [List.getElem?_eq_getElem (by omega : i < z.val.items.length),
      List.getElem?_eq_getElem (by omega : i + 2 < z.val.items.length)] at hcont2
  have hseed0 := (zigzag_canSeed_iff_overlaps z (by omega)).mpr
    (Chan.Proofs.OrderIntervals.overlaps_of_contains hcont2)
  obtain ⟨c0, hc0⟩ := Option.isSome_iff_exists.mp
    ((Chan.Proofs.CenterBasics.canSeedCenter_iff_window3 z.val.items i).mp hseed0)
  have hpc0 := zigzag_window3_props z (by omega) hc0
  have hadj23 := (Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi _ _).mp
    (Chan.Proofs.AltBasics.zigzag_adjacent_overlaps z
      (List.getElem?_eq_getElem (by omega : i + 2 < z.val.items.length))
      (List.getElem?_eq_getElem (by omega : i + 2 + 1 < z.val.items.length)))
  rw [hc0, List.getElem?_eq_getElem (by omega : i + 3 < z.val.items.length)] at hnext
  apply hnext
  dsimp only [Center.extendsWith]
  rw [Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi, hpc0.2.2.2.2.1, hpc0.2.2.2.2.2.1,
      max_eq_right hcont2.1, min_eq_right hcont2.2]
  exact hadj23

theorem sm_implies_nContains2_p0_and_pContains1_p0_to_nContains1_p1_proved :
    sm_implies_nContains2_p0_and_pContains1_p0_to_nContains1_p1 := by
  intro P _ z i hi
  dsimp only
  simp only [Nat.add_zero]
  rintro ⟨hn2, h01⟩ h12
  rw [List.getElem?_eq_getElem (by omega : i < z.val.items.length),
      List.getElem?_eq_getElem (by omega : i + 2 < z.val.items.length)] at hn2
  rw [List.getElem?_eq_getElem (by omega : i < z.val.items.length),
      List.getElem?_eq_getElem (by omega : i + 1 < z.val.items.length)] at h01
  rw [List.getElem?_eq_getElem (by omega : i + 1 < z.val.items.length),
      List.getElem?_eq_getElem (by omega : i + 1 + 1 < z.val.items.length)] at h12
  exact hn2 (Chan.Proofs.OrderIntervals.contains_trans h01 h12)

theorem sm_implies_nExtRunGe5_p0_and_pContains1_p0_to_nExtendsWith_p1_proved :
    sm_implies_nExtRunGe5_p0_and_pContains1_p0_to_nExtendsWith_p1 := by
  intro P _ z i hi
  dsimp only
  simp only [Nat.add_zero]
  rintro ⟨hn5, hcont01⟩ hext1
  rw [List.getElem?_eq_getElem (by omega : i < z.val.items.length),
      List.getElem?_eq_getElem (by omega : i + 1 < z.val.items.length)] at hcont01
  cases hc1 : Center.window? z.val.items (i + 1) (i + 1 + 3) with
  | none => rw [hc1] at hext1; exact hext1
  | some c1 =>
    rw [hc1, List.getElem?_eq_getElem (by omega : i + 1 + 3 < z.val.items.length)] at hext1
    have hpc1 := zigzag_window3_props z (j := i + 1) (by omega) hc1
    have hsc1 := Chan.Proofs.CenterBasics.seed_contains_core c1
    have hsub0 : (z.val.items[i]'(by omega)).range.contains c1.core :=
      Chan.Proofs.OrderIntervals.contains_trans hcont01 (by rw [← hpc1.1]; exact hsc1.1)
    have hsub2 : (z.val.items[i + 2]'(by omega)).range.contains c1.core := by
      rw [← hpc1.2.1]; exact hsc1.2.1
    have hsub3 : (z.val.items[i + 3]'(by omega)).range.contains c1.core := by
      rw [← hpc1.2.2.1]; exact hsc1.2.2
    have hseed0 : Center.CanSeedCenter z.val.items i = true := by
      by_contra hns0
      exact sm_implies_nSeed_p0_to_nContains1_p0_proved z i (by omega) (by simpa only [Nat.add_zero] using hns0)
        (by simp only [Nat.add_zero, List.getElem?_eq_getElem (by omega : i < z.val.items.length),
          List.getElem?_eq_getElem (by omega : i + 1 < z.val.items.length)]; exact hcont01)
    obtain ⟨c0, hc0⟩ := Option.isSome_iff_exists.mp
      ((Chan.Proofs.CenterBasics.canSeedCenter_iff_window3 z.val.items i).mp hseed0)
    have hpc0 := zigzag_window3_props z (by omega) hc0
    have hcore_sub : c0.core.contains c1.core := by
      refine ⟨?_, ?_⟩
      · rw [hpc0.2.2.2.2.1]; exact max_le hsub0.1 hsub2.1
      · rw [hpc0.2.2.2.2.2.1]; exact le_min hsub0.2 hsub2.2
    have hov3 : overlaps c0.core (z.val.items[i + 3]'(by omega)).range := by
      obtain ⟨p, hp1, hp2⟩ := (Chan.Proofs.OrderIntervals.overlaps_iff_exists_common _ _).mp
        (Chan.Proofs.OrderIntervals.overlaps_of_contains hsub3)
      exact (Chan.Proofs.OrderIntervals.overlaps_iff_exists_common _ _).mpr
        ⟨p, ⟨le_trans hcore_sub.1 hp2.1, le_trans hp2.2 hcore_sub.2⟩, hp1⟩
    have hov4 : overlaps c0.core (z.val.items[i + 4]'(by omega)).range := by
      obtain ⟨p, hp1, hp2⟩ := (Chan.Proofs.OrderIntervals.overlaps_iff_exists_common _ _).mp hext1
      exact (Chan.Proofs.OrderIntervals.overlaps_iff_exists_common _ _).mpr
        ⟨p, ⟨le_trans hcore_sub.1 hp1.1, le_trans hp1.2 hcore_sub.2⟩, hp2⟩
    apply hn5
    rw [show (5 : Nat) = 3 + 2 from rfl, extRun_ge_iff z.val.items (n := 2) (by omega)]
    refine ⟨c0, hc0, fun k hk => ?_⟩
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · exact hov3
    · exact hov4

theorem sm_implies_nExtRunGe5_p0_and_pContains1_p2_to_nContains2_p0_proved :
    sm_implies_nExtRunGe5_p0_and_pContains1_p2_to_nContains2_p0 := by
  intro P _ z i hi
  dsimp only
  simp only [Nat.add_zero]
  rintro ⟨hn5, hcont23⟩ hcont02
  rw [List.getElem?_eq_getElem (by omega : i + 2 < z.val.items.length),
      List.getElem?_eq_getElem (by omega : i + 2 + 1 < z.val.items.length)] at hcont23
  rw [List.getElem?_eq_getElem (by omega : i < z.val.items.length),
      List.getElem?_eq_getElem (by omega : i + 2 < z.val.items.length)] at hcont02
  have hseed0 := (zigzag_canSeed_iff_overlaps z (by omega)).mpr
    (Chan.Proofs.OrderIntervals.overlaps_of_contains hcont02)
  obtain ⟨c0, hc0⟩ := Option.isSome_iff_exists.mp
    ((Chan.Proofs.CenterBasics.canSeedCenter_iff_window3 z.val.items i).mp hseed0)
  have hpc0 := zigzag_window3_props z (by omega) hc0
  have hclo : c0.core.lo = (z.val.items[i + 2]'(by omega)).range.lo := by
    rw [hpc0.2.2.2.2.1, max_eq_right hcont02.1]
  have hchi : c0.core.hi = (z.val.items[i + 2]'(by omega)).range.hi := by
    rw [hpc0.2.2.2.2.2.1, min_eq_right hcont02.2]
  have hadj34 := (Chan.Proofs.OrderIntervals.overlaps_iff_exists_common _ _).mp
    (Chan.Proofs.AltBasics.zigzag_adjacent_overlaps z
      (List.getElem?_eq_getElem (by omega : i + 3 < z.val.items.length))
      (List.getElem?_eq_getElem (by omega : i + 3 + 1 < z.val.items.length)))
  obtain ⟨p, hp3, hp4⟩ := hadj34
  apply hn5
  rw [show (5 : Nat) = 3 + 2 from rfl, extRun_ge_iff z.val.items (n := 2) (by omega)]
  refine ⟨c0, hc0, fun k hk => ?_⟩
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · rw [Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi, hclo, hchi]
    exact (Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi _ _).mp
      (Chan.Proofs.OrderIntervals.overlaps_of_contains hcont23)
  · exact (Chan.Proofs.OrderIntervals.overlaps_iff_exists_common _ _).mpr
      ⟨p, ⟨by rw [hclo]; exact le_trans hcont23.1 hp3.1, by rw [hchi]; exact le_trans hp3.2 hcont23.2⟩, hp4⟩

theorem sm_implies_nContains1_p3_and_nExtRunGe5_p0_to_nExtendsWith_p0_proved :
    sm_implies_nContains1_p3_and_nExtRunGe5_p0_to_nExtendsWith_p0 := by
  intro P _ z i hi
  dsimp only
  simp only [Nat.add_zero]
  rintro ⟨hncont34, hn5⟩ hext0
  rw [List.getElem?_eq_getElem (by omega : i + 3 < z.val.items.length),
      List.getElem?_eq_getElem (by omega : i + 3 + 1 < z.val.items.length)] at hncont34
  cases hc0 : Center.window? z.val.items i (i + 3) with
  | none => rw [hc0] at hext0; exact hext0
  | some c0 =>
    rw [hc0, List.getElem?_eq_getElem (by omega : i + 3 < z.val.items.length)] at hext0
    have h34 := zigzag_adj z (j := i + 3) (by omega)
    have hsub34 : (z.val.items[i + 4]'(by omega)).range.contains (z.val.items[i + 3]'(by omega)).range := by
      cases hd3 : (z.val.items[i + 3]'(by omega)).dir with
      | up =>
        have ⟨_, h34hi⟩ := h34.1 hd3
        have hlo : (z.val.items[i + 4]'(by omega)).range.lo < (z.val.items[i + 3]'(by omega)).range.lo := by
          by_contra hge
          exact hncont34 ⟨not_lt.mp hge, le_of_eq h34hi.symm⟩
        exact ⟨le_of_lt hlo, le_of_eq h34hi⟩
      | down =>
        have ⟨_, h34lo⟩ := h34.2 hd3
        have hhi : (z.val.items[i + 3]'(by omega)).range.hi < (z.val.items[i + 4]'(by omega)).range.hi := by
          by_contra hge
          exact hncont34 ⟨le_of_eq h34lo, not_lt.mp hge⟩
        exact ⟨le_of_eq h34lo.symm, le_of_lt hhi⟩
    obtain ⟨p, hpc0, hp3⟩ := (Chan.Proofs.OrderIntervals.overlaps_iff_exists_common _ _).mp hext0
    have hov4 : overlaps c0.core (z.val.items[i + 4]'(by omega)).range :=
      (Chan.Proofs.OrderIntervals.overlaps_iff_exists_common _ _).mpr
        ⟨p, hpc0, ⟨le_trans hsub34.1 hp3.1, le_trans hp3.2 hsub34.2⟩⟩
    apply hn5
    rw [show (5 : Nat) = 3 + 2 from rfl, extRun_ge_iff z.val.items (n := 2) (by omega)]
    refine ⟨c0, hc0, fun k hk => ?_⟩
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · exact hext0
    · exact hov4

theorem sm_implies_nContains1_p3_and_nExtRunGe5_p0_to_nContains2_p0_proved :
    sm_implies_nContains1_p3_and_nExtRunGe5_p0_to_nContains2_p0 := by
  intro P _ z i hi
  dsimp only
  rintro ⟨hncont34, hn5⟩ hcont02
  have hext0 : match Center.window? z.val.items (i + 0) (i + 0 + 3), z.val.items[i + 0 + 3]? with
      | some c, some s => c.extendsWith s | _, _ => False := by
    by_contra hnext0
    exact sm_implies_nExtendsWith_p0_to_nContains2_p0_proved z i (by omega) hnext0 hcont02
  exact sm_implies_nContains1_p3_and_nExtRunGe5_p0_to_nExtendsWith_p0_proved z i hi ⟨hncont34, hn5⟩ hext0

theorem sm_implies_nCoresOverlap_p0_and_pContains2_p0_to_nExtendsWith_p2_proved :
    sm_implies_nCoresOverlap_p0_and_pContains2_p0_to_nExtendsWith_p2 := by
  intro P _ z i hi
  dsimp only
  simp only [Nat.add_zero]
  rintro ⟨hnco, hcont02⟩ hext2
  rw [List.getElem?_eq_getElem (by omega : i < z.val.items.length),
      List.getElem?_eq_getElem (by omega : i + 2 < z.val.items.length)] at hcont02
  cases hc2 : Center.window? z.val.items (i + 2) (i + 2 + 3) with
  | none => rw [hc2] at hext2; exact hext2
  | some c2 =>
    rw [hc2, List.getElem?_eq_getElem (by omega : i + 2 + 3 < z.val.items.length)] at hext2
    have hpc2 := zigzag_window3_props z (j := i + 2) (by omega) hc2
    have hsc2 := (Chan.Proofs.CenterBasics.seed_contains_core c2).1
    rw [hpc2.1] at hsc2
    have hseed0 := (zigzag_canSeed_iff_overlaps z (by omega)).mpr
      (Chan.Proofs.OrderIntervals.overlaps_of_contains hcont02)
    obtain ⟨c0, hc0⟩ := Option.isSome_iff_exists.mp
      ((Chan.Proofs.CenterBasics.canSeedCenter_iff_window3 z.val.items i).mp hseed0)
    have hpc0 := zigzag_window3_props z (by omega) hc0
    have hclo : c0.core.lo = (z.val.items[i + 2]'(by omega)).range.lo := by
      rw [hpc0.2.2.2.2.1, max_eq_right hcont02.1]
    have hchi : c0.core.hi = (z.val.items[i + 2]'(by omega)).range.hi := by
      rw [hpc0.2.2.2.2.2.1, min_eq_right hcont02.2]
    have hov3 : overlaps c0.core (z.val.items[i + 3]'(by omega)).range := by
      rw [Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi, hclo, hchi]
      exact (Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi _ _).mp
        (Chan.Proofs.AltBasics.zigzag_adjacent_overlaps z
          (List.getElem?_eq_getElem (by omega : i + 2 < z.val.items.length))
          (List.getElem?_eq_getElem (by omega : i + 2 + 1 < z.val.items.length)))
    have hov4 : overlaps c0.core (z.val.items[i + 4]'(by omega)).range := by
      rw [Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi, hclo, hchi]
      exact (Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi _ _).mp
        ((zigzag_canSeed_iff_overlaps z (j := i + 2) (by omega)).mp
          ((Chan.Proofs.CenterBasics.canSeedCenter_iff_window3 z.val.items (i + 2)).mpr (by rw [hc2]; rfl)))
    have hov5 : overlaps c0.core (z.val.items[i + 5]'(by omega)).range := by
      obtain ⟨p, hpc2m, hp5⟩ := (Chan.Proofs.OrderIntervals.overlaps_iff_exists_common _ _).mp hext2
      exact (Chan.Proofs.OrderIntervals.overlaps_iff_exists_common _ _).mpr
        ⟨p, ⟨by rw [hclo]; exact le_trans hsc2.1 hpc2m.1, by rw [hchi]; exact le_trans hpc2m.2 hsc2.2⟩, hp5⟩
    have h6 : 6 ≤ extRun z.val.items i := by
      rw [show (6 : Nat) = 3 + 3 from rfl, extRun_ge_iff z.val.items (n := 3) (by omega)]
      refine ⟨c0, hc0, fun k hk => ?_⟩
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
      · exact hov3
      · exact hov4
      · exact hov5
    exact hnco ((sm_iff_pCoresOverlap_p0_to_pExtRunGe6_p0_proved z i hi).mpr (by simpa only [Nat.add_zero] using h6))

end

end ChanLab.Mined2634
