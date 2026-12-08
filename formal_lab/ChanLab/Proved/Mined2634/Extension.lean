module

public import Chan.Defs.Alt.Zigzag
public import Chan.Defs.Center.Center
public import Chan.Defs.Level.Rule
public import Chan.Defs.Order.IntervalAlg
import Chan.Proofs.AltBasics
import Chan.Proofs.CenterBasics
import Chan.Proofs.OrderIntervals
import ChanLab.Proved.Mined2634.Seeding
import ChanLab.Proved.Mined2634.LeavingAndGap

namespace ChanLab.Mined2634

open Chan.Defs Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Level

universe u

@[expose] public section

def sm_iff_pExtendsWith_p0_to_pExtRunGe4_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 4 ≤ z.val.items.length →
    let xs := z.val.items
    (((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ↔ ((4 ≤ extRun xs (i+0))))

def sm_iff_pCoresOverlap_p0_to_pExtRunGe6_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .coresOverlap | _, _ => False)) ↔ ((6 ≤ extRun xs (i+0))))

def sm_implies_nSeed_p0_to_nExtendsWith_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 4 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (Center.CanSeedCenter xs (i+0) = true)) → (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_nSeed_p1_to_nExtendsWith_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 4 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (Center.CanSeedCenter xs (i+1) = true)) → (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_nExtendsWith_p0_to_nExtRunGe5_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (5 ≤ extRun xs (i+0)))

def sm_implies_nExtendsWith_p1_to_nExtRunGe5_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (5 ≤ extRun xs (i+0)))

def sm_implies_nExtRunGe5_p0_to_nCoresOverlap_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (5 ≤ extRun xs (i+0))) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .coresOverlap | _, _ => False))

def sm_implies_nExtendsWith_p2_to_nCoresOverlap_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .coresOverlap | _, _ => False))

def sm_implies_nCoresOverlap_p0_to_nExtRunGe7_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .coresOverlap | _, _ => False)) → (¬ (7 ≤ extRun xs (i+0)))

def sm_implies_nContains1_p2_and_nExtendsWith_p3_to_nExtRunGe7_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+2]?, xs[i+2+1]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (7 ≤ extRun xs (i+0)))

def sm_implies_nCoresOverlap_p0_and_pExtRunGe5_p0_to_nLeavesDown_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .coresOverlap | _, _ => False)) ∧ ((5 ≤ extRun xs (i+0))) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False))

end

public section

theorem sm_iff_pExtendsWith_p0_to_pExtRunGe4_p0_proved :
    sm_iff_pExtendsWith_p0_to_pExtRunGe4_p0 := by
  intro P _ z i hi
  dsimp only
  simp only [Nat.add_zero]
  rw [List.getElem?_eq_getElem (by omega : i + 3 < z.val.items.length),
      show (4 : Nat) = 3 + 1 from rfl, extRun_ge_iff z.val.items (n := 1) (by omega)]
  constructor
  · intro h
    cases hw : Center.window? z.val.items i (i + 3) with
    | none => rw [hw] at h; exact False.elim h
    | some c =>
      rw [hw] at h
      refine ⟨c, rfl, fun k hk => ?_⟩
      have hk0 : k = 0 := by omega
      subst hk0; exact h
  · rintro ⟨c, hc, hall⟩
    rw [hc]
    exact hall 0 (by omega)

theorem sm_iff_pCoresOverlap_p0_to_pExtRunGe6_p0_proved :
    sm_iff_pCoresOverlap_p0_to_pExtRunGe6_p0 := by
  intro P _ z i hi
  dsimp only
  simp only [Nat.add_zero]
  rw [show (6 : Nat) = 3 + 3 from rfl, extRun_ge_iff z.val.items (n := 3) (by omega)]
  constructor
  · intro h
    cases ha : Center.window? z.val.items i (i + 3) with
    | none => rw [ha] at h; exact False.elim h
    | some a =>
      cases hb : Center.window? z.val.items (i + 3) (i + 3 + 3) with
      | none => rw [ha, hb] at h; exact False.elim h
      | some b =>
        rw [ha, hb] at h
        have hov : overlaps a.core b.core := by
          have h1 := (Chan.Proofs.OrderIntervals.relPos_coresOverlap_iff a.zZone b.zZone).mp h
          simpa only [Chan.Proofs.CenterBasics.zZone_core] using h1
        obtain ⟨p, hpa, hpb⟩ := (Chan.Proofs.OrderIntervals.overlaps_iff_exists_common _ _).mp hov
        have hpb_props := zigzag_window3_props z (j := i + 3) (by omega) hb
        have hsc := Chan.Proofs.CenterBasics.seed_contains_core b
        refine ⟨a, rfl, fun k hk => ?_⟩
        rw [Chan.Proofs.OrderIntervals.overlaps_iff_exists_common]
        rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
        · exact ⟨p, hpa, by rw [← hpb_props.1]; exact ⟨le_trans hsc.1.1 hpb.1, le_trans hpb.2 hsc.1.2⟩⟩
        · exact ⟨p, hpa, by rw [← hpb_props.2.1]; exact ⟨le_trans hsc.2.1.1 hpb.1, le_trans hpb.2 hsc.2.1.2⟩⟩
        · exact ⟨p, hpa, by rw [← hpb_props.2.2.1]; exact ⟨le_trans hsc.2.2.1 hpb.1, le_trans hpb.2 hsc.2.2.2⟩⟩
  · rintro ⟨a, ha, hall⟩
    have hpa := zigzag_window3_props z (by omega) ha
    have hov3 := (Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi _ _).mp (hall 0 (by omega))
    have hov5 := (Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi _ _).mp (hall 2 (by omega))
    have hsc_a := Chan.Proofs.CenterBasics.seed_contains_core a
    have ha_c : a.c = z.val.items[i + 2]'(by omega) := hpa.2.2.1
    have h23 := zigzag_adj z (j := i + 2) (by omega)
    have h34 := zigzag_adj z (j := i + 3) (by omega)
    have h45 := zigzag_adj z (j := i + 4) (by omega)
    have ho4 := (z.val.items[i + 4]'(by omega)).range.ordered
    have hov35 : overlaps (z.val.items[i + 3]'(by omega)).range (z.val.items[i + 5]'(by omega)).range := by
      rw [Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi]
      cases hd2 : (z.val.items[i + 2]'(by omega)).dir with
      | up =>
        have ⟨hd3, h23hi⟩ := h23.1 hd2
        have ⟨hd4, h34lo⟩ := h34.2 hd3
        have ⟨_, h45hi⟩ := h45.1 hd4
        refine ⟨by rw [h34lo, ← h45hi]; exact ho4, ?_⟩
        exact le_trans hov5.2 (by rw [← h23hi, ← ha_c]; exact hsc_a.2.2.2)
      | down =>
        have ⟨hd3, h23lo⟩ := h23.2 hd2
        have ⟨hd4, h34hi⟩ := h34.1 hd3
        have ⟨_, h45lo⟩ := h45.2 hd4
        refine ⟨?_, by rw [← h45lo, h34hi]; exact ho4⟩
        exact le_trans (by rw [← h23lo, ← ha_c]; exact hsc_a.2.2.1) hov5.1
    have hseed3 := (zigzag_canSeed_iff_overlaps z (j := i + 3) (by omega)).mpr hov35
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp
      ((Chan.Proofs.CenterBasics.canSeedCenter_iff_window3 z.val.items (i + 3)).mp hseed3)
    have hpb := zigzag_window3_props z (j := i + 3) (by omega) hb
    rw [ha, hb]
    dsimp only
    rw [Chan.Proofs.OrderIntervals.relPos_coresOverlap_iff,
        Chan.Proofs.CenterBasics.zZone_core, Chan.Proofs.CenterBasics.zZone_core,
        Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi,
        hpb.2.2.2.2.1, hpb.2.2.2.2.2.1]
    exact ⟨le_min hov3.1 hov5.1, max_le hov3.2 hov5.2⟩

theorem sm_implies_nSeed_p0_to_nExtendsWith_p0_proved :
    sm_implies_nSeed_p0_to_nExtendsWith_p0 := by
  intro P _ z i _
  dsimp only
  simp only [Nat.add_zero]
  intro hnseed hext
  cases hw : Center.window? z.val.items i (i + 3) with
  | none => rw [hw] at hext; exact hext
  | some c =>
    exact hnseed ((Chan.Proofs.CenterBasics.canSeedCenter_iff_window3 z.val.items i).mpr (by rw [hw]; rfl))

theorem sm_implies_nSeed_p1_to_nExtendsWith_p0_proved :
    sm_implies_nSeed_p1_to_nExtendsWith_p0 := by
  intro P _ z i hi
  dsimp only
  simp only [Nat.add_zero]
  intro hnseed1 hext
  cases hw : Center.window? z.val.items i (i + 3) with
  | none => rw [hw] at hext; exact hext
  | some c =>
    rw [hw, List.getElem?_eq_getElem (by omega : i + 3 < z.val.items.length)] at hext
    have hpc := zigzag_window3_props z (by omega) hw
    have hsc := (Chan.Proofs.CenterBasics.seed_contains_core c).2.1
    rw [hpc.2.1] at hsc
    obtain ⟨p, hpc_mem, hp3⟩ := (Chan.Proofs.OrderIntervals.overlaps_iff_exists_common _ _).mp hext
    have hov13 : overlaps (z.val.items[i + 1]'(by omega)).range (z.val.items[i + 1 + 2]'(by omega)).range :=
      (Chan.Proofs.OrderIntervals.overlaps_iff_exists_common _ _).mpr
        ⟨p, ⟨le_trans hsc.1 hpc_mem.1, le_trans hpc_mem.2 hsc.2⟩, hp3⟩
    exact hnseed1 ((zigzag_canSeed_iff_overlaps z (j := i + 1) (by omega)).mpr hov13)

theorem sm_implies_nExtendsWith_p0_to_nExtRunGe5_p0_proved :
    sm_implies_nExtendsWith_p0_to_nExtRunGe5_p0 := by
  intro P _ z i hi
  dsimp only
  intro hnext h5
  exact hnext ((sm_iff_pExtendsWith_p0_to_pExtRunGe4_p0_proved z i (by omega)).mpr (by omega))

theorem sm_implies_nExtendsWith_p1_to_nExtRunGe5_p0_proved :
    sm_implies_nExtendsWith_p1_to_nExtRunGe5_p0 := by
  intro P _ z i hi
  dsimp only
  intro hnext1 h5
  simp only [Nat.add_zero] at h5
  rw [show (5 : Nat) = 3 + 2 from rfl, extRun_ge_iff z.val.items (n := 2) (by omega)] at h5
  obtain ⟨c0, hc0, hall⟩ := h5
  have hov3 := hall 0 (by omega)
  have hov4 := (Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi _ _).mp (hall 1 (by omega))
  have hpc0 := zigzag_window3_props z (by omega) hc0
  have hsc0 := (Chan.Proofs.CenterBasics.seed_contains_core c0).2.1
  rw [hpc0.2.1] at hsc0
  have hseed1 : Center.CanSeedCenter z.val.items (i + 1) = true := by
    by_contra hns1
    exact sm_implies_nSeed_p1_to_nExtendsWith_p0_proved z i (by omega) hns1
      (by simp only [Nat.add_zero, hc0, List.getElem?_eq_getElem (by omega : i + 3 < z.val.items.length)]; exact hov3)
  obtain ⟨c1, hc1⟩ := Option.isSome_iff_exists.mp
    ((Chan.Proofs.CenterBasics.canSeedCenter_iff_window3 z.val.items (i + 1)).mp hseed1)
  have hpc1 := zigzag_window3_props z (j := i + 1) (by omega) hc1
  have hadj34 := (Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi _ _).mp
    (Chan.Proofs.AltBasics.zigzag_adjacent_overlaps z
      (List.getElem?_eq_getElem (by omega : i + 3 < z.val.items.length))
      (List.getElem?_eq_getElem (by omega : i + 3 + 1 < z.val.items.length)))
  rw [hc1, List.getElem?_eq_getElem (by omega : i + 1 + 3 < z.val.items.length)] at hnext1
  apply hnext1
  dsimp only [Center.extendsWith]
  rw [Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi, hpc1.2.2.2.2.1, hpc1.2.2.2.2.2.1]
  exact ⟨max_le (le_trans hsc0.1 hov4.1) hadj34.1, le_min (le_trans hov4.2 hsc0.2) hadj34.2⟩

theorem sm_implies_nExtRunGe5_p0_to_nCoresOverlap_p0_proved :
    sm_implies_nExtRunGe5_p0_to_nCoresOverlap_p0 := by
  intro P _ z i hi
  dsimp only
  intro hn5 hco
  have h6 := (sm_iff_pCoresOverlap_p0_to_pExtRunGe6_p0_proved z i hi).mp hco
  omega

theorem sm_implies_nExtendsWith_p2_to_nCoresOverlap_p0_proved :
    sm_implies_nExtendsWith_p2_to_nCoresOverlap_p0 := by
  intro P _ z i hi
  dsimp only
  intro hnext2 hco
  have h6 := (sm_iff_pCoresOverlap_p0_to_pExtRunGe6_p0_proved z i hi).mp hco
  simp only [Nat.add_zero] at h6
  rw [show (6 : Nat) = 3 + 3 from rfl, extRun_ge_iff z.val.items (n := 3) (by omega)] at h6
  obtain ⟨c0, hc0, hall⟩ := h6
  have hov4 := (Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi _ _).mp (hall 1 (by omega))
  have hov5 := (Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi _ _).mp (hall 2 (by omega))
  have hpc0 := zigzag_window3_props z (by omega) hc0
  have hsc0 := (Chan.Proofs.CenterBasics.seed_contains_core c0).2.2
  rw [hpc0.2.2.1] at hsc0
  have hov24 : overlaps (z.val.items[i + 2]'(by omega)).range (z.val.items[i + 4]'(by omega)).range :=
    (Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi _ _).mpr
      ⟨le_trans hsc0.1 hov4.1, le_trans hov4.2 hsc0.2⟩
  have hseed2 := (zigzag_canSeed_iff_overlaps z (j := i + 2) (by omega)).mpr hov24
  obtain ⟨c2, hc2⟩ := Option.isSome_iff_exists.mp
    ((Chan.Proofs.CenterBasics.canSeedCenter_iff_window3 z.val.items (i + 2)).mp hseed2)
  have hpc2 := zigzag_window3_props z (j := i + 2) (by omega) hc2
  have hadj45 := (Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi _ _).mp
    (Chan.Proofs.AltBasics.zigzag_adjacent_overlaps z
      (List.getElem?_eq_getElem (by omega : i + 4 < z.val.items.length))
      (List.getElem?_eq_getElem (by omega : i + 4 + 1 < z.val.items.length)))
  rw [hc2, List.getElem?_eq_getElem (by omega : i + 2 + 3 < z.val.items.length)] at hnext2
  apply hnext2
  dsimp only [Center.extendsWith]
  rw [Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi, hpc2.2.2.2.2.1, hpc2.2.2.2.2.2.1]
  exact ⟨max_le (le_trans hsc0.1 hov5.1) hadj45.1, le_min (le_trans hov5.2 hsc0.2) hadj45.2⟩

theorem sm_implies_nCoresOverlap_p0_to_nExtRunGe7_p0_proved :
    sm_implies_nCoresOverlap_p0_to_nExtRunGe7_p0 := by
  intro P _ z i hi
  dsimp only
  intro hnco h7
  exact hnco ((sm_iff_pCoresOverlap_p0_to_pExtRunGe6_p0_proved z i (by omega)).mpr (by omega))

theorem sm_implies_nContains1_p2_and_nExtendsWith_p3_to_nExtRunGe7_p0_proved :
    sm_implies_nContains1_p2_and_nExtendsWith_p3_to_nExtRunGe7_p0 := by
  intro P _ z i hi
  dsimp only
  rintro ⟨hncont, hnext3⟩ h7
  simp only [Nat.add_zero] at h7
  have hco := (sm_iff_pCoresOverlap_p0_to_pExtRunGe6_p0_proved z i (by omega)).mpr (by simp only [Nat.add_zero]; omega)
  rw [show (7 : Nat) = 3 + 4 from rfl, extRun_ge_iff z.val.items (n := 4) (by omega)] at h7
  obtain ⟨c0, hc0, hall⟩ := h7
  have hov6 := (Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi _ _).mp (hall 3 (by omega))
  have hpc0 := zigzag_window3_props z (by omega) hc0
  have hsc0 := (Chan.Proofs.CenterBasics.seed_contains_core c0).2.2
  rw [hpc0.2.2.1] at hsc0
  cases hc3 : Center.window? z.val.items (i + 3) (i + 3 + 3) with
  | none => rw [hc0, hc3] at hco; exact hco
  | some c3 =>
    have hpc3 := zigzag_window3_props z (j := i + 3) (by omega) hc3
    have hadj56 := (Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi _ _).mp
      (Chan.Proofs.AltBasics.zigzag_adjacent_overlaps z
        (List.getElem?_eq_getElem (by omega : i + 5 < z.val.items.length))
        (List.getElem?_eq_getElem (by omega : i + 5 + 1 < z.val.items.length)))
    rw [List.getElem?_eq_getElem (by omega : i + 2 < z.val.items.length),
        List.getElem?_eq_getElem (by omega : i + 2 + 1 < z.val.items.length)] at hncont
    rw [hc3, List.getElem?_eq_getElem (by omega : i + 3 + 3 < z.val.items.length)] at hnext3
    have h23 := zigzag_adj z (j := i + 2) (by omega)
    apply hnext3
    dsimp only [Center.extendsWith]
    rw [Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi, hpc3.2.2.2.2.1, hpc3.2.2.2.2.2.1]
    cases hd2 : (z.val.items[i + 2]'(by omega)).dir with
    | up =>
      have ⟨_, h23hi⟩ := h23.1 hd2
      have h3lo : (z.val.items[i + 3]'(by omega)).range.lo < (z.val.items[i + 2]'(by omega)).range.lo := by
        by_contra hge
        exact hncont ⟨not_lt.mp hge, le_of_eq h23hi.symm⟩
      exact ⟨max_le (le_trans (le_of_lt h3lo) (le_trans hsc0.1 hov6.1)) hadj56.1,
        le_min (by rw [← h23hi]; exact le_trans hov6.2 hsc0.2) hadj56.2⟩
    | down =>
      have ⟨_, h23lo⟩ := h23.2 hd2
      have h3hi : (z.val.items[i + 2]'(by omega)).range.hi < (z.val.items[i + 3]'(by omega)).range.hi := by
        by_contra hge
        exact hncont ⟨le_of_eq h23lo, not_lt.mp hge⟩
      exact ⟨max_le (by rw [← h23lo]; exact le_trans hsc0.1 hov6.1) hadj56.1,
        le_min (le_trans (le_trans hov6.2 hsc0.2) (le_of_lt h3hi)) hadj56.2⟩

theorem sm_implies_nCoresOverlap_p0_and_pExtRunGe5_p0_to_nLeavesDown_p3_proved :
    sm_implies_nCoresOverlap_p0_and_pExtRunGe5_p0_to_nLeavesDown_p3 := by
  intro P _ z i hi
  dsimp only
  rintro ⟨hnco, h5⟩ hlv3
  simp only [Nat.add_zero] at h5
  have hgap4 := (sm_iff_pLeavesDown_p0_to_pGapDown2_p1_proved z (i + 3) (by omega)).mp
    (by
      cases hw3 : Center.window? z.val.items (i + 3) (i + 3 + 3) <;>
        cases hs6 : z.val.items[i + 3 + 3]? <;>
        simp_all only)
  rw [List.getElem?_eq_getElem (by omega : i + 3 + 1 < z.val.items.length),
      List.getElem?_eq_getElem (by omega : i + 3 + 1 + 2 < z.val.items.length)] at hgap4
  have hgap4' : (z.val.items[i + 6]'(by omega)).range.hi < (z.val.items[i + 4]'(by omega)).range.lo := hgap4
  have h34 := zigzag_adj z (j := i + 3) (by omega)
  have h45 := zigzag_adj z (j := i + 4) (by omega)
  have h56 := zigzag_adj z (j := i + 5) (by omega)
  cases hd3 : (z.val.items[i + 3]'(by omega)).dir with
  | up =>
    have ⟨hd4, _⟩ := h34.1 hd3
    have ⟨hd5, h45lo⟩ := h45.2 hd4
    have ⟨_, h56hi⟩ := h56.1 hd5
    have hle : (z.val.items[i + 4]'(by omega)).range.lo ≤ (z.val.items[i + 6]'(by omega)).range.hi := by
      rw [h45lo, ← h56hi]; exact (z.val.items[i + 5]'(by omega)).range.ordered
    exact not_lt_of_ge hle hgap4'
  | down =>
    have ⟨hd4, _⟩ := h34.2 hd3
    have ⟨hd5, h45hi⟩ := h45.1 hd4
    have ⟨_, h56lo⟩ := h56.2 hd5
    have h5lo : (z.val.items[i + 5]'(by omega)).range.lo ≤ (z.val.items[i + 4]'(by omega)).range.lo := by
      rw [h56lo]; exact le_trans (z.val.items[i + 6]'(by omega)).range.ordered (le_of_lt hgap4')
    rw [show (5 : Nat) = 3 + 2 from rfl, extRun_ge_iff z.val.items (n := 2) (by omega)] at h5
    obtain ⟨c0, hc0, hall⟩ := h5
    have hov4 := (Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi _ _).mp (hall 1 (by omega))
    have hov5 : overlaps c0.core (z.val.items[i + 5]'(by omega)).range :=
      (Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi _ _).mpr
        ⟨by rw [← h45hi]; exact hov4.1, le_trans h5lo hov4.2⟩
    have h6 : 6 ≤ extRun z.val.items i := by
      rw [show (6 : Nat) = 3 + 3 from rfl, extRun_ge_iff z.val.items (n := 3) (by omega)]
      refine ⟨c0, hc0, fun k hk => ?_⟩
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
      · exact hall 0 (by omega)
      · exact hall 1 (by omega)
      · exact hov5
    exact hnco ((sm_iff_pCoresOverlap_p0_to_pExtRunGe6_p0_proved z i (by omega)).mpr (by simpa only [Nat.add_zero] using h6))

end

end ChanLab.Mined2634
