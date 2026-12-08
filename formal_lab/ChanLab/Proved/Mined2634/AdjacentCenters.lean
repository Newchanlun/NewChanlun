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
import ChanLab.Proved.Mined2634.Extension
import ChanLab.Proved.Mined2634.Containment

namespace ChanLab.Mined2634

open Chan.Defs Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Level

universe u

@[expose] public section

def sm_implies_pCoresOverlap_p0_to_nExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .coresOverlap | _, _ => False)) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_nSeed_p0_to_nExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (Center.CanSeedCenter xs (i+0) = true)) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_nSeed_p3_to_nExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (Center.CanSeedCenter xs (i+3) = true)) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_pExpansionDown_p0_to_nExpansionUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False))

def sm_implies_pExpansionDown_p0_to_nLeavesUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) → (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_pExpansionDown_p0_to_nLeavesUp_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) → (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_nExpansionDown_p0_and_nGapDown2_p0_to_nLeavesDown_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) ∧ (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) → (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_nExpansionDown_p0_and_nLeavesDown_p2_to_nLeavesDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) ∧ (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_pContains2_p0_and_pExpansionDown_p0_to_nSeed_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) → (¬ (Center.CanSeedCenter xs (i+2) = true))

def sm_implies_nContains1_p3_and_nUp_p0_to_nExpansionUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+3]?, xs[i+3+1]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ (¬ (match xs[i+0]? with | some s => s.dir = .up | none => False)) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False))

def sm_implies_nExtendsWith_p0_and_nLeavesDown_p0_to_nExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_nExtendsWith_p2_and_nLeavesDown_p1_to_nExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_pExpansionDown_p0_and_pExtendsWith_p0_to_nLeavesUp_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) ∧ ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_nContains1_p3_and_pContains1_p1_to_nExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+3]?, xs[i+3+1]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match xs[i+1]?, xs[i+1+1]? with | some a, some b => a.range.contains b.range | _, _ => False)) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_nUp_p0_and_pContains1_p1_to_nExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+0]? with | some s => s.dir = .up | none => False)) ∧ ((match xs[i+1]?, xs[i+1+1]? with | some a, some b => a.range.contains b.range | _, _ => False)) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_pContains1_p1_and_pExpansionDown_p0_to_nExtRunGe5_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+1]?, xs[i+1+1]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) → (¬ (5 ≤ extRun xs (i+0)))

def sm_implies_nExtendsWith_p0_and_nExtendsWith_p2_to_nExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_nExpansionDown_p0_and_nSeed_p1_to_nLeavesUp_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) ∧ (¬ (Center.CanSeedCenter xs (i+1) = true)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_nUp_p0_and_pExpansionUp_p0_to_nExtRunGe5_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+0]? with | some s => s.dir = .up | none => False)) ∧ ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False)) → (¬ (5 ≤ extRun xs (i+0)))

def sm_implies_nLeavesDown_p1_and_pContains2_p0_to_nExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.leavesDown s | _, _ => False)) ∧ ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_nExtendsWith_p3_and_pExpansionDown_p0_to_nExtRunGe5_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) → (¬ (5 ≤ extRun xs (i+0)))

end

public section

theorem sm_implies_pCoresOverlap_p0_to_nExpansionDown_p0_proved :
    sm_implies_pCoresOverlap_p0_to_nExpansionDown_p0 := by
  intro P _ z i _
  dsimp only
  intro hco hed
  cases ha : Center.window? z.val.items i (i + 3) with
  | none => rw [ha] at hco; exact hco
  | some a =>
    cases hb : Center.window? z.val.items (i + 3) (i + 3 + 3) with
    | none => rw [ha, hb] at hco; exact hco
    | some b =>
      rw [ha, hb] at hco hed
      dsimp only at hco hed
      rw [hco] at hed
      cases hed

theorem sm_implies_nSeed_p0_to_nExpansionDown_p0_proved :
    sm_implies_nSeed_p0_to_nExpansionDown_p0 := by
  intro P _ z i _
  dsimp only
  simp only [Nat.add_zero]
  intro hns hed
  cases ha : Center.window? z.val.items i (i + 3) with
  | none => rw [ha] at hed; exact hed
  | some a =>
    exact hns ((Chan.Proofs.CenterBasics.canSeedCenter_iff_window3 z.val.items i).mpr (by rw [ha]; rfl))

theorem sm_implies_nSeed_p3_to_nExpansionDown_p0_proved :
    sm_implies_nSeed_p3_to_nExpansionDown_p0 := by
  intro P _ z i _
  dsimp only
  intro hns hed
  cases ha : Center.window? z.val.items i (i + 3) with
  | none => rw [ha] at hed; exact hed
  | some a =>
    cases hb : Center.window? z.val.items (i + 3) (i + 3 + 3) with
    | none => rw [ha, hb] at hed; exact hed
    | some b =>
      exact hns ((Chan.Proofs.CenterBasics.canSeedCenter_iff_window3 z.val.items (i + 3)).mpr (by rw [hb]; rfl))

theorem sm_implies_pExpansionDown_p0_to_nExpansionUp_p0_proved :
    sm_implies_pExpansionDown_p0_to_nExpansionUp_p0 := by
  intro P _ z i _
  dsimp only
  intro hed heu
  cases ha : Center.window? z.val.items i (i + 3) with
  | none => rw [ha] at hed; exact hed
  | some a =>
    cases hb : Center.window? z.val.items (i + 3) (i + 3 + 3) with
    | none => rw [ha, hb] at hed; exact hed
    | some b =>
      rw [ha, hb] at hed heu
      dsimp only at hed heu
      rw [hed] at heu
      cases heu

theorem sm_implies_pExpansionDown_p0_to_nLeavesUp_p0_proved :
    sm_implies_pExpansionDown_p0_to_nLeavesUp_p0 := by
  intro P _ z i hi
  dsimp only
  simp only [Nat.add_zero]
  intro hed hlu
  cases ha : Center.window? z.val.items i (i + 3) with
  | none => rw [ha] at hed; exact hed
  | some a =>
    cases hb : Center.window? z.val.items (i + 3) (i + 3 + 3) with
    | none => rw [ha, hb] at hed; exact hed
    | some b =>
      rw [ha, hb] at hed
      rw [ha, List.getElem?_eq_getElem (by omega : i + 3 < z.val.items.length)] at hlu
      have hcore : b.core.hi < a.core.lo := by
        have hh := (Chan.Proofs.OrderIntervals.relPos_holds_iff a.zZone b.zZone .expansionDown).mpr hed
        simpa only [RelPos.Holds, gapDown, gapUp, Chan.Proofs.CenterBasics.zZone_core] using hh.1
      have hpb := zigzag_window3_props z (j := i + 3) (by omega) hb
      have hsc := (Chan.Proofs.CenterBasics.seed_contains_core b).1
      rw [hpb.1] at hsc
      have hlt : a.core.hi < a.core.lo :=
        lt_trans (lt_of_lt_of_le hlu (le_trans hsc.1 b.core.ordered)) hcore
      exact not_lt_of_ge a.core.ordered hlt

theorem sm_implies_pExpansionDown_p0_to_nLeavesUp_p1_proved :
    sm_implies_pExpansionDown_p0_to_nLeavesUp_p1 := by
  intro P _ z i hi
  dsimp only
  intro hed hlu1
  cases ha : Center.window? z.val.items i (i + 3) with
  | none => rw [ha] at hed; exact hed
  | some a =>
    cases hb : Center.window? z.val.items (i + 3) (i + 3 + 3) with
    | none => rw [ha, hb] at hed; exact hed
    | some b =>
      rw [ha, hb] at hed
      have hcore : b.core.hi < a.core.lo := by
        have hh := (Chan.Proofs.OrderIntervals.relPos_holds_iff a.zZone b.zZone .expansionDown).mpr hed
        simpa only [RelPos.Holds, gapDown, gapUp, Chan.Proofs.CenterBasics.zZone_core] using hh.1
      have hgap2 := (sm_iff_pLeavesUp_p0_to_pGapUp2_p1_proved z (i + 1) (by omega)).mp
        (by cases hw : Center.window? z.val.items (i + 1) (i + 1 + 3) <;>
              cases hs : z.val.items[i + 1 + 3]? <;> simp_all only)
      rw [List.getElem?_eq_getElem (by omega : i + 1 + 1 < z.val.items.length),
          List.getElem?_eq_getElem (by omega : i + 1 + 1 + 2 < z.val.items.length)] at hgap2
      have hpa := zigzag_window3_props z (by omega) ha
      have hpb := zigzag_window3_props z (j := i + 3) (by omega) hb
      have hsc_a := (Chan.Proofs.CenterBasics.seed_contains_core a).2.2
      have hsc_b := (Chan.Proofs.CenterBasics.seed_contains_core b).2.1
      rw [hpa.2.2.1] at hsc_a
      rw [hpb.2.1] at hsc_b
      have hle : (z.val.items[i + 4]'(by omega)).range.lo ≤ (z.val.items[i + 2]'(by omega)).range.hi :=
        le_trans (le_trans hsc_b.1 b.core.ordered) (le_trans (le_of_lt hcore) (le_trans a.core.ordered hsc_a.2))
      exact not_lt_of_ge hle hgap2

theorem sm_implies_nExpansionDown_p0_and_nGapDown2_p0_to_nLeavesDown_p1_proved :
    sm_implies_nExpansionDown_p0_and_nGapDown2_p0_to_nLeavesDown_p1 := by
  intro P _ z i hi
  dsimp only
  simp only [Nat.add_zero]
  rintro ⟨hned, hngap0⟩ hlv1
  rw [List.getElem?_eq_getElem (by omega : i < z.val.items.length),
      List.getElem?_eq_getElem (by omega : i + 2 < z.val.items.length)] at hngap0
  have hgap2 := (sm_iff_pLeavesDown_p0_to_pGapDown2_p1_proved z (i + 1) (by omega)).mp
    (by cases hw : Center.window? z.val.items (i + 1) (i + 1 + 3) <;>
          cases hs : z.val.items[i + 1 + 3]? <;> simp_all only)
  rw [List.getElem?_eq_getElem (by omega : i + 1 + 1 < z.val.items.length),
      List.getElem?_eq_getElem (by omega : i + 1 + 1 + 2 < z.val.items.length)] at hgap2
  have hgap2' : (z.val.items[i + 4]'(by omega)).range.hi < (z.val.items[i + 2]'(by omega)).range.lo := hgap2
  have h01 := zigzag_adj z (j := i) (by omega)
  have h12 := zigzag_adj z (j := i + 1) (by omega)
  have h23 := zigzag_adj z (j := i + 2) (by omega)
  have h34 := zigzag_adj z (j := i + 3) (by omega)
  have h45 := zigzag_adj z (j := i + 4) (by omega)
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
    have ⟨hd4, h34lo⟩ := h34.2 hd3
    have ⟨_, h45hi⟩ := h45.1 hd4
    have hov02 : overlaps (z.val.items[i]'(by omega)).range (z.val.items[i + 2]'(by omega)).range :=
      (Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi _ _).mpr
        ⟨not_lt.mp hngap0, by rw [← h12lo, h01hi]; exact (z.val.items[i + 1]'(by omega)).range.ordered⟩
    have hseed0 := (zigzag_canSeed_iff_overlaps z (by omega)).mpr hov02
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp
      ((Chan.Proofs.CenterBasics.canSeedCenter_iff_window3 z.val.items i).mp hseed0)
    have hov35 : overlaps (z.val.items[i + 3]'(by omega)).range (z.val.items[i + 5]'(by omega)).range :=
      (Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi _ _).mpr
        ⟨by rw [h34lo, ← h45hi]; exact (z.val.items[i + 4]'(by omega)).range.ordered,
          le_trans (z.val.items[i + 5]'(by omega)).range.ordered
            (by rw [← h45hi, ← h23hi]; exact le_trans (le_of_lt hgap2') (z.val.items[i + 2]'(by omega)).range.ordered)⟩
    have hseed3 := (zigzag_canSeed_iff_overlaps z (j := i + 3) (by omega)).mpr hov35
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp
      ((Chan.Proofs.CenterBasics.canSeedCenter_iff_window3 z.val.items (i + 3)).mp hseed3)
    have hpa := zigzag_window3_props z (by omega) ha
    have hpb := zigzag_window3_props z (j := i + 3) (by omega) hb
    have hcore : gapDown a.zZone.core b.zZone.core := by
      dsimp only [gapDown, gapUp]
      rw [Chan.Proofs.CenterBasics.zZone_core, Chan.Proofs.CenterBasics.zZone_core,
          hpa.2.2.2.2.1, hpb.2.2.2.2.2.1]
      exact lt_of_le_of_lt (min_le_right _ _)
        (by rw [← h45hi]; exact lt_of_lt_of_le hgap2' (le_max_right _ _))
    have hnsep : ¬ gapDown a.zZone.hull b.zZone.hull := by
      intro hsd
      have hsep := (zigzag_not_separated z hi).1
      rw [ha, hb] at hsep
      exact hsep ((Chan.Proofs.OrderIntervals.relPos_holds_iff a.zZone b.zZone .separatedDown).mp hsd)
    rw [ha, hb] at hned
    exact hned ((Chan.Proofs.OrderIntervals.relPos_holds_iff a.zZone b.zZone .expansionDown).mp ⟨hcore, hnsep⟩)

theorem sm_implies_nExpansionDown_p0_and_nLeavesDown_p2_to_nLeavesDown_p0_proved :
    sm_implies_nExpansionDown_p0_and_nLeavesDown_p2_to_nLeavesDown_p0 := by
  intro P _ z i hi
  dsimp only
  simp only [Nat.add_zero]
  rintro ⟨hned, hnlv2⟩ hlv0
  have hgap1 := (sm_iff_pLeavesDown_p0_to_pGapDown2_p1_proved z i (by omega)).mp
    (by cases hw : Center.window? z.val.items i (i + 3) <;>
          cases hs : z.val.items[i + 3]? <;> simp_all only)
  rw [List.getElem?_eq_getElem (by omega : i + 1 < z.val.items.length),
      List.getElem?_eq_getElem (by omega : i + 1 + 2 < z.val.items.length)] at hgap1
  have hgap1' : (z.val.items[i + 3]'(by omega)).range.hi < (z.val.items[i + 1]'(by omega)).range.lo := hgap1
  have hngap3 : ¬ gapDown (z.val.items[i + 3]'(by omega)).range (z.val.items[i + 5]'(by omega)).range := by
    intro hg3
    apply hnlv2
    have h := (sm_iff_pLeavesDown_p0_to_pGapDown2_p1_proved z (i + 2) (by omega)).mpr
      (by simp only [List.getElem?_eq_getElem (by omega : i + 2 + 1 < z.val.items.length),
        List.getElem?_eq_getElem (by omega : i + 2 + 1 + 2 < z.val.items.length)]; exact hg3)
    cases hw : Center.window? z.val.items (i + 2) (i + 2 + 3) <;>
      cases hs : z.val.items[i + 2 + 3]? <;> simp_all only
  have h01 := zigzag_adj z (j := i) (by omega)
  have h12 := zigzag_adj z (j := i + 1) (by omega)
  have h23 := zigzag_adj z (j := i + 2) (by omega)
  have h34 := zigzag_adj z (j := i + 3) (by omega)
  have h45 := zigzag_adj z (j := i + 4) (by omega)
  cases hd0 : (z.val.items[i]'(by omega)).dir with
  | up =>
    have ⟨hd1, _⟩ := h01.1 hd0
    have ⟨hd2, h12lo⟩ := h12.2 hd1
    have ⟨_, h23hi⟩ := h23.1 hd2
    have hle : (z.val.items[i + 1]'(by omega)).range.lo ≤ (z.val.items[i + 3]'(by omega)).range.hi := by
      rw [h12lo, ← h23hi]; exact (z.val.items[i + 2]'(by omega)).range.ordered
    exact not_lt_of_ge hle hgap1'
  | down =>
    have ⟨hd1, h01lo⟩ := h01.2 hd0
    have ⟨hd2, _⟩ := h12.1 hd1
    have ⟨hd3, _⟩ := h23.2 hd2
    have ⟨hd4, h34hi⟩ := h34.1 hd3
    have ⟨_, h45lo⟩ := h45.2 hd4
    cases ha : Center.window? z.val.items i (i + 3) with
    | none => rw [ha] at hlv0; exact hlv0
    | some a =>
      have hov35 : overlaps (z.val.items[i + 3]'(by omega)).range (z.val.items[i + 5]'(by omega)).range :=
        (Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi _ _).mpr
          ⟨not_lt.mp hngap3, by rw [← h45lo, h34hi]; exact (z.val.items[i + 4]'(by omega)).range.ordered⟩
      have hseed3 := (zigzag_canSeed_iff_overlaps z (j := i + 3) (by omega)).mpr hov35
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp
        ((Chan.Proofs.CenterBasics.canSeedCenter_iff_window3 z.val.items (i + 3)).mp hseed3)
      have hpa := zigzag_window3_props z (by omega) ha
      have hpb := zigzag_window3_props z (j := i + 3) (by omega) hb
      have hcore : gapDown a.zZone.core b.zZone.core := by
        dsimp only [gapDown, gapUp]
        rw [Chan.Proofs.CenterBasics.zZone_core, Chan.Proofs.CenterBasics.zZone_core,
            hpa.2.2.2.2.1, hpb.2.2.2.2.2.1]
        exact lt_of_le_of_lt (min_le_left _ _)
          (by rw [h01lo]; exact lt_of_lt_of_le hgap1' (le_max_left _ _))
      have hnsep : ¬ gapDown a.zZone.hull b.zZone.hull := by
        intro hsd
        have hsep := (zigzag_not_separated z hi).1
        rw [ha, hb] at hsep
        exact hsep ((Chan.Proofs.OrderIntervals.relPos_holds_iff a.zZone b.zZone .separatedDown).mp hsd)
      rw [ha, hb] at hned
      exact hned ((Chan.Proofs.OrderIntervals.relPos_holds_iff a.zZone b.zZone .expansionDown).mp ⟨hcore, hnsep⟩)

theorem sm_implies_pContains2_p0_and_pExpansionDown_p0_to_nSeed_p2_proved :
    sm_implies_pContains2_p0_and_pExpansionDown_p0_to_nSeed_p2 := by
  intro P _ z i hi
  dsimp only
  simp only [Nat.add_zero]
  rintro ⟨hcont02, hed⟩ hseed2
  rw [List.getElem?_eq_getElem (by omega : i < z.val.items.length),
      List.getElem?_eq_getElem (by omega : i + 2 < z.val.items.length)] at hcont02
  cases ha : Center.window? z.val.items i (i + 3) with
  | none => rw [ha] at hed; exact hed
  | some a =>
    cases hb : Center.window? z.val.items (i + 3) (i + 3 + 3) with
    | none => rw [ha, hb] at hed; exact hed
    | some b =>
      rw [ha, hb] at hed
      have hcore : b.core.hi < a.core.lo := by
        have hh := (Chan.Proofs.OrderIntervals.relPos_holds_iff a.zZone b.zZone .expansionDown).mpr hed
        simpa only [RelPos.Holds, gapDown, gapUp, Chan.Proofs.CenterBasics.zZone_core] using hh.1
      have hpa := zigzag_window3_props z (by omega) ha
      have hpb := zigzag_window3_props z (j := i + 3) (by omega) hb
      have halo : a.core.lo = (z.val.items[i + 2]'(by omega)).range.lo := by
        rw [hpa.2.2.2.2.1, max_eq_right hcont02.1]
      rw [halo, hpb.2.2.2.2.2.1] at hcore
      have hov24 := (Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi _ _).mp
        ((zigzag_canSeed_iff_overlaps z (j := i + 2) (by omega)).mp hseed2)
      have h23 := zigzag_adj z (j := i + 2) (by omega)
      have h34 := zigzag_adj z (j := i + 3) (by omega)
      have h45 := zigzag_adj z (j := i + 4) (by omega)
      cases hd2 : (z.val.items[i + 2]'(by omega)).dir with
      | up =>
        have ⟨hd3, h23hi⟩ := h23.1 hd2
        have ⟨hd4, _⟩ := h34.2 hd3
        have ⟨_, h45hi⟩ := h45.1 hd4
        rcases min_lt_iff.mp hcore with h3 | h5
        · exact not_lt_of_ge (by rw [← h23hi]; exact (z.val.items[i + 2]'(by omega)).range.ordered) h3
        · exact not_lt_of_ge (by rw [← h45hi]; exact hov24.1) h5
      | down =>
        have ⟨_, h23lo⟩ := h23.2 hd2
        have hle : (z.val.items[i + 2]'(by omega)).range.lo ≤ b.core.hi := by
          rw [h23lo]
          exact le_trans (by rw [hpb.2.2.2.2.1]; exact le_max_left _ _) b.core.ordered
        rw [hpb.2.2.2.2.2.1] at hle
        exact not_lt_of_ge hle hcore

theorem sm_implies_nContains1_p3_and_nUp_p0_to_nExpansionUp_p0_proved :
    sm_implies_nContains1_p3_and_nUp_p0_to_nExpansionUp_p0 := by
  intro P _ z i hi
  dsimp only
  simp only [Nat.add_zero]
  rintro ⟨hncont34, hnup⟩ heu
  rw [List.getElem?_eq_getElem (by omega : i < z.val.items.length)] at hnup
  rw [List.getElem?_eq_getElem (by omega : i + 3 < z.val.items.length),
      List.getElem?_eq_getElem (by omega : i + 3 + 1 < z.val.items.length)] at hncont34
  have hd0 : (z.val.items[i]'(by omega)).dir = .down := by
    cases h : (z.val.items[i]'(by omega)).dir with
    | up => exact False.elim (hnup h)
    | down => rfl
  have ⟨hd1, _⟩ := (zigzag_adj z (j := i) (by omega)).2 hd0
  have ⟨hd2, _⟩ := (zigzag_adj z (j := i + 1) (by omega)).1 hd1
  have ⟨hd3, h23lo⟩ := (zigzag_adj z (j := i + 2) (by omega)).2 hd2
  have ⟨hd4, h34hi⟩ := (zigzag_adj z (j := i + 3) (by omega)).1 hd3
  have ⟨_, h45lo⟩ := (zigzag_adj z (j := i + 4) (by omega)).2 hd4
  have h4lo : (z.val.items[i + 4]'(by omega)).range.lo < (z.val.items[i + 3]'(by omega)).range.lo := by
    by_contra hge
    exact hncont34 ⟨not_lt.mp hge, le_of_eq h34hi.symm⟩
  cases ha : Center.window? z.val.items i (i + 3) with
  | none => rw [ha] at heu; exact heu
  | some a =>
    cases hb : Center.window? z.val.items (i + 3) (i + 3 + 3) with
    | none => rw [ha, hb] at heu; exact heu
    | some b =>
      rw [ha, hb] at heu
      have hcore : a.core.hi < b.core.lo := by
        have hh := (Chan.Proofs.OrderIntervals.relPos_holds_iff a.zZone b.zZone .expansionUp).mpr heu
        simpa only [RelPos.Holds, gapUp, Chan.Proofs.CenterBasics.zZone_core] using hh.1
      have hpa := zigzag_window3_props z (by omega) ha
      have hpb := zigzag_window3_props z (j := i + 3) (by omega) hb
      have hblo : b.core.lo = (z.val.items[i + 3]'(by omega)).range.lo := by
        rw [hpb.2.2.2.2.1, ← h45lo, max_eq_left (le_of_lt h4lo)]
      have hle : b.core.lo ≤ a.core.hi := by
        rw [hblo, ← h23lo]
        exact le_trans (by rw [hpa.2.2.2.2.1]; exact le_max_right _ _) a.core.ordered
      exact not_lt_of_ge hle hcore

theorem sm_implies_nExtendsWith_p0_and_nLeavesDown_p0_to_nExpansionDown_p0_proved :
    sm_implies_nExtendsWith_p0_and_nLeavesDown_p0_to_nExpansionDown_p0 := by
  intro P _ z i hi
  dsimp only
  simp only [Nat.add_zero]
  rintro ⟨hnext, hnlv⟩ hed
  cases ha : Center.window? z.val.items i (i + 3) with
  | none => rw [ha] at hed; exact hed
  | some a =>
    rw [ha, List.getElem?_eq_getElem (by omega : i + 3 < z.val.items.length)] at hnext hnlv
    have hlu : a.leavesUp (z.val.items[i + 3]'(by omega)) := by
      rcases (Chan.Proofs.CenterBasics.not_extendsWith_iff a (z.val.items[i + 3]'(by omega))).mp hnext with hu | hd
      · exact hu
      · exact False.elim (hnlv hd)
    exact sm_implies_pExpansionDown_p0_to_nLeavesUp_p0_proved z i hi hed
      (by simp only [Nat.add_zero, ha, List.getElem?_eq_getElem (by omega : i + 3 < z.val.items.length)]; exact hlu)

theorem sm_implies_nExtendsWith_p2_and_nLeavesDown_p1_to_nExpansionDown_p0_proved :
    sm_implies_nExtendsWith_p2_and_nLeavesDown_p1_to_nExpansionDown_p0 := by
  intro P _ z i hi
  dsimp only
  rintro ⟨hnext2, hnlv1⟩ hed
  have hngap2 : ¬ gapDown (z.val.items[i + 2]'(by omega)).range (z.val.items[i + 4]'(by omega)).range := by
    intro hg2
    apply hnlv1
    have h := (sm_iff_pLeavesDown_p0_to_pGapDown2_p1_proved z (i + 1) (by omega)).mpr
      (by simp only [List.getElem?_eq_getElem (by omega : i + 1 + 1 < z.val.items.length),
        List.getElem?_eq_getElem (by omega : i + 1 + 1 + 2 < z.val.items.length)]; exact hg2)
    cases hw : Center.window? z.val.items (i + 1) (i + 1 + 3) <;>
      cases hs : z.val.items[i + 1 + 3]? <;> simp_all only [Nat.add_zero]
  cases ha : Center.window? z.val.items i (i + 3) with
  | none => rw [ha] at hed; exact hed
  | some a =>
    cases hb : Center.window? z.val.items (i + 3) (i + 3 + 3) with
    | none => rw [ha, hb] at hed; exact hed
    | some b =>
      rw [ha, hb] at hed
      have hcore : b.core.hi < a.core.lo := by
        have hh := (Chan.Proofs.OrderIntervals.relPos_holds_iff a.zZone b.zZone .expansionDown).mpr hed
        simpa only [RelPos.Holds, gapDown, gapUp, Chan.Proofs.CenterBasics.zZone_core] using hh.1
      have hpa := zigzag_window3_props z (by omega) ha
      have hpb := zigzag_window3_props z (j := i + 3) (by omega) hb
      have h01 := zigzag_adj z (j := i) (by omega)
      have h12 := zigzag_adj z (j := i + 1) (by omega)
      have h23 := zigzag_adj z (j := i + 2) (by omega)
      have h34 := zigzag_adj z (j := i + 3) (by omega)
      have h45 := zigzag_adj z (j := i + 4) (by omega)
      cases hd0 : (z.val.items[i]'(by omega)).dir with
      | up =>
        have ⟨hd1, _⟩ := h01.1 hd0
        have ⟨hd2, _⟩ := h12.2 hd1
        have ⟨hd3, h23hi⟩ := h23.1 hd2
        have ⟨hd4, h34lo⟩ := h34.2 hd3
        have ⟨_, h45hi⟩ := h45.1 hd4
        have h24 : (z.val.items[i + 2]'(by omega)).range.lo ≤ (z.val.items[i + 4]'(by omega)).range.hi :=
          not_lt.mp hngap2
        have hov24 : overlaps (z.val.items[i + 2]'(by omega)).range (z.val.items[i + 4]'(by omega)).range :=
          (Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi _ _).mpr
            ⟨h24, by rw [← h34lo, h23hi]; exact (z.val.items[i + 3]'(by omega)).range.ordered⟩
        have hseed2 := (zigzag_canSeed_iff_overlaps z (j := i + 2) (by omega)).mpr hov24
        obtain ⟨c2, hc2⟩ := Option.isSome_iff_exists.mp
          ((Chan.Proofs.CenterBasics.canSeedCenter_iff_window3 z.val.items (i + 2)).mp hseed2)
        have hpc2 := zigzag_window3_props z (j := i + 2) (by omega) hc2
        have h5hi_lt : (z.val.items[i + 5]'(by omega)).range.hi < a.core.lo := by
          rw [hpb.2.2.2.2.2.1] at hcore
          rcases min_lt_iff.mp hcore with h3 | h5
          · exact False.elim (not_lt_of_ge (le_trans a.core.ordered
              (by rw [hpa.2.2.2.2.2.1, ← h23hi]; exact min_le_right _ _)) h3)
          · exact h5
        have h4hi_le_2hi : (z.val.items[i + 4]'(by omega)).range.hi ≤ (z.val.items[i + 2]'(by omega)).range.hi := by
          rw [h45hi]
          exact le_trans (le_of_lt h5hi_lt)
            (le_trans a.core.ordered (by rw [hpa.2.2.2.2.2.1]; exact min_le_right _ _))
        rw [hc2, List.getElem?_eq_getElem (by omega : i + 2 + 3 < z.val.items.length)] at hnext2
        apply hnext2
        dsimp only [Center.extendsWith]
        rw [Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi, hpc2.2.2.2.2.1, hpc2.2.2.2.2.2.1]
        exact ⟨max_le (by rw [← h45hi]; exact h24) (by rw [← h45hi]; exact (z.val.items[i + 4]'(by omega)).range.ordered),
          le_min (le_trans (z.val.items[i + 5]'(by omega)).range.ordered (by rw [← h45hi]; exact h4hi_le_2hi))
            (by rw [h45hi]; exact (z.val.items[i + 5]'(by omega)).range.ordered)⟩
      | down =>
        have ⟨hd1, h01lo⟩ := h01.2 hd0
        have ⟨hd2, h12hi⟩ := h12.1 hd1
        have ⟨hd3, h23lo⟩ := h23.2 hd2
        have ⟨hd4, h34hi⟩ := h34.1 hd3
        have ⟨_, h45lo⟩ := h45.2 hd4
        have hbhi_lt : b.core.hi < (z.val.items[i]'(by omega)).range.lo := by
          rw [hpa.2.2.2.2.1] at hcore
          rcases lt_max_iff.mp hcore with h0 | h2
          · exact h0
          · exact False.elim (not_lt_of_ge (le_trans (by rw [hpb.2.2.2.2.1, ← h23lo]; exact le_max_left _ _) b.core.ordered) h2)
        have h4lo_le_2hi : (z.val.items[i + 4]'(by omega)).range.lo ≤ (z.val.items[i + 2]'(by omega)).range.hi := by
          calc (z.val.items[i + 4]'(by omega)).range.lo
              = (z.val.items[i + 5]'(by omega)).range.lo := h45lo
            _ ≤ b.core.lo := by rw [hpb.2.2.2.2.1]; exact le_max_right _ _
            _ ≤ b.core.hi := b.core.ordered
            _ ≤ (z.val.items[i]'(by omega)).range.lo := le_of_lt hbhi_lt
            _ = (z.val.items[i + 1]'(by omega)).range.lo := h01lo
            _ ≤ (z.val.items[i + 1]'(by omega)).range.hi := (z.val.items[i + 1]'(by omega)).range.ordered
            _ = (z.val.items[i + 2]'(by omega)).range.hi := h12hi
        have hov24 : overlaps (z.val.items[i + 2]'(by omega)).range (z.val.items[i + 4]'(by omega)).range :=
          (Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi _ _).mpr
            ⟨by rw [h23lo, ← h34hi]; exact (z.val.items[i + 3]'(by omega)).range.ordered, h4lo_le_2hi⟩
        have hseed2 := (zigzag_canSeed_iff_overlaps z (j := i + 2) (by omega)).mpr hov24
        obtain ⟨c2, hc2⟩ := Option.isSome_iff_exists.mp
          ((Chan.Proofs.CenterBasics.canSeedCenter_iff_window3 z.val.items (i + 2)).mp hseed2)
        have hpc2 := zigzag_window3_props z (j := i + 2) (by omega) hc2
        have hov35 := (Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi _ _).mp
          ((zigzag_canSeed_iff_overlaps z (j := i + 3) (by omega)).mp
            ((Chan.Proofs.CenterBasics.canSeedCenter_iff_window3 z.val.items (i + 3)).mpr (by rw [hb]; rfl)))
        rw [hc2, List.getElem?_eq_getElem (by omega : i + 2 + 3 < z.val.items.length)] at hnext2
        apply hnext2
        dsimp only [Center.extendsWith]
        rw [Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi, hpc2.2.2.2.2.1, hpc2.2.2.2.2.2.1]
        exact ⟨max_le (by rw [h23lo]; exact hov35.1) (by rw [h45lo]; exact (z.val.items[i + 5]'(by omega)).range.ordered),
          le_min (by rw [← h45lo]; exact h4lo_le_2hi) (by rw [← h45lo]; exact (z.val.items[i + 4]'(by omega)).range.ordered)⟩

theorem sm_implies_pExpansionDown_p0_and_pExtendsWith_p0_to_nLeavesUp_p3_proved :
    sm_implies_pExpansionDown_p0_and_pExtendsWith_p0_to_nLeavesUp_p3 := by
  intro P _ z i hi
  dsimp only
  simp only [Nat.add_zero]
  rintro ⟨hed, hext0⟩ hlu3
  have hgap4 := (sm_iff_pLeavesUp_p0_to_pGapUp2_p1_proved z (i + 3) (by omega)).mp
    (by cases hw : Center.window? z.val.items (i + 3) (i + 3 + 3) <;>
          cases hs : z.val.items[i + 3 + 3]? <;> simp_all only)
  rw [List.getElem?_eq_getElem (by omega : i + 3 + 1 < z.val.items.length),
      List.getElem?_eq_getElem (by omega : i + 3 + 1 + 2 < z.val.items.length)] at hgap4
  have hgap4' : (z.val.items[i + 4]'(by omega)).range.hi < (z.val.items[i + 6]'(by omega)).range.lo := hgap4
  have h34 := zigzag_adj z (j := i + 3) (by omega)
  have h45 := zigzag_adj z (j := i + 4) (by omega)
  have h56 := zigzag_adj z (j := i + 5) (by omega)
  cases hd3 : (z.val.items[i + 3]'(by omega)).dir with
  | down =>
    have ⟨hd4, _⟩ := h34.2 hd3
    have ⟨hd5, h45hi⟩ := h45.1 hd4
    have ⟨_, h56lo⟩ := h56.2 hd5
    have hle : (z.val.items[i + 6]'(by omega)).range.lo ≤ (z.val.items[i + 4]'(by omega)).range.hi := by
      rw [← h56lo, h45hi]; exact (z.val.items[i + 5]'(by omega)).range.ordered
    exact not_lt_of_ge hle hgap4'
  | up =>
    have ⟨hd4, h34hi⟩ := h34.1 hd3
    have ⟨hd5, _⟩ := h45.2 hd4
    have ⟨_, h56hi⟩ := h56.1 hd5
    cases ha : Center.window? z.val.items i (i + 3) with
    | none => rw [ha] at hed; exact hed
    | some a =>
      cases hb : Center.window? z.val.items (i + 3) (i + 3 + 3) with
      | none => rw [ha, hb] at hed; exact hed
      | some b =>
        rw [ha, hb] at hed
        rw [ha, List.getElem?_eq_getElem (by omega : i + 3 < z.val.items.length)] at hext0
        have hcore : b.core.hi < a.core.lo := by
          have hh := (Chan.Proofs.OrderIntervals.relPos_holds_iff a.zZone b.zZone .expansionDown).mpr hed
          simpa only [RelPos.Holds, gapDown, gapUp, Chan.Proofs.CenterBasics.zZone_core] using hh.1
        have hpb := zigzag_window3_props z (j := i + 3) (by omega) hb
        have h3hi_lt_5hi : (z.val.items[i + 3]'(by omega)).range.hi < (z.val.items[i + 5]'(by omega)).range.hi := by
          rw [h34hi, h56hi]
          exact lt_of_lt_of_le hgap4' (z.val.items[i + 6]'(by omega)).range.ordered
        have hbhi : b.core.hi = (z.val.items[i + 3]'(by omega)).range.hi := by
          rw [hpb.2.2.2.2.2.1, min_eq_left (le_of_lt h3hi_lt_5hi)]
        rw [hbhi] at hcore
        have hov3 := (Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi _ _).mp hext0
        exact not_lt_of_ge hov3.1 hcore

theorem sm_implies_nUp_p0_and_pContains1_p1_to_nExpansionDown_p0_proved :
    sm_implies_nUp_p0_and_pContains1_p1_to_nExpansionDown_p0 := by
  intro P _ z i hi
  dsimp only
  simp only [Nat.add_zero]
  rintro ⟨hnup, hcont12⟩ hed
  rw [List.getElem?_eq_getElem (by omega : i < z.val.items.length)] at hnup
  rw [List.getElem?_eq_getElem (by omega : i + 1 < z.val.items.length),
      List.getElem?_eq_getElem (by omega : i + 1 + 1 < z.val.items.length)] at hcont12
  have hd0 : (z.val.items[i]'(by omega)).dir = .down := by
    cases h : (z.val.items[i]'(by omega)).dir with
    | up => exact False.elim (hnup h)
    | down => rfl
  have ⟨hd1, h01lo⟩ := (zigzag_adj z (j := i) (by omega)).2 hd0
  have ⟨hd2, _⟩ := (zigzag_adj z (j := i + 1) (by omega)).1 hd1
  have ⟨_, h23lo⟩ := (zigzag_adj z (j := i + 2) (by omega)).2 hd2
  cases ha : Center.window? z.val.items i (i + 3) with
  | none => rw [ha] at hed; exact hed
  | some a =>
    cases hb : Center.window? z.val.items (i + 3) (i + 3 + 3) with
    | none => rw [ha, hb] at hed; exact hed
    | some b =>
      rw [ha, hb] at hed
      have hcore : b.core.hi < a.core.lo := by
        have hh := (Chan.Proofs.OrderIntervals.relPos_holds_iff a.zZone b.zZone .expansionDown).mpr hed
        simpa only [RelPos.Holds, gapDown, gapUp, Chan.Proofs.CenterBasics.zZone_core] using hh.1
      have hpa := zigzag_window3_props z (by omega) ha
      have hpb := zigzag_window3_props z (j := i + 3) (by omega) hb
      have halo : a.core.lo = (z.val.items[i + 2]'(by omega)).range.lo := by
        rw [hpa.2.2.2.2.1, h01lo, max_eq_right hcont12.1]
      have hle : a.core.lo ≤ b.core.hi := by
        rw [halo, h23lo]
        exact le_trans (by rw [hpb.2.2.2.2.1]; exact le_max_left _ _) b.core.ordered
      exact not_lt_of_ge hle hcore

theorem sm_implies_nContains1_p3_and_pContains1_p1_to_nExpansionDown_p0_proved :
    sm_implies_nContains1_p3_and_pContains1_p1_to_nExpansionDown_p0 := by
  intro P _ z i hi
  dsimp only
  rintro ⟨hncont34, hcont12⟩ hed
  cases hd0 : (z.val.items[i]'(by omega)).dir with
  | down =>
    exact sm_implies_nUp_p0_and_pContains1_p1_to_nExpansionDown_p0_proved z i hi
      ⟨by simp only [Nat.add_zero, List.getElem?_eq_getElem (by omega : i < z.val.items.length), hd0]; decide, hcont12⟩ hed
  | up =>
    rw [List.getElem?_eq_getElem (by omega : i + 3 < z.val.items.length),
        List.getElem?_eq_getElem (by omega : i + 3 + 1 < z.val.items.length)] at hncont34
    have ⟨hd1, _⟩ := (zigzag_adj z (j := i) (by omega)).1 hd0
    have ⟨hd2, _⟩ := (zigzag_adj z (j := i + 1) (by omega)).2 hd1
    have ⟨hd3, h23hi⟩ := (zigzag_adj z (j := i + 2) (by omega)).1 hd2
    have ⟨hd4, h34lo⟩ := (zigzag_adj z (j := i + 3) (by omega)).2 hd3
    have ⟨_, h45hi⟩ := (zigzag_adj z (j := i + 4) (by omega)).1 hd4
    have h3hi_lt : (z.val.items[i + 3]'(by omega)).range.hi < (z.val.items[i + 4]'(by omega)).range.hi := by
      by_contra hge
      exact hncont34 ⟨le_of_eq h34lo, not_lt.mp hge⟩
    cases ha : Center.window? z.val.items i (i + 3) with
    | none => rw [ha] at hed; exact hed
    | some a =>
      cases hb : Center.window? z.val.items (i + 3) (i + 3 + 3) with
      | none => rw [ha, hb] at hed; exact hed
      | some b =>
        rw [ha, hb] at hed
        have hcore : b.core.hi < a.core.lo := by
          have hh := (Chan.Proofs.OrderIntervals.relPos_holds_iff a.zZone b.zZone .expansionDown).mpr hed
          simpa only [RelPos.Holds, gapDown, gapUp, Chan.Proofs.CenterBasics.zZone_core] using hh.1
        have hpa := zigzag_window3_props z (by omega) ha
        have hpb := zigzag_window3_props z (j := i + 3) (by omega) hb
        have hbhi : b.core.hi = (z.val.items[i + 3]'(by omega)).range.hi := by
          rw [hpb.2.2.2.2.2.1, ← h45hi, min_eq_left (le_of_lt h3hi_lt)]
        have hle : a.core.lo ≤ b.core.hi := by
          rw [hbhi, ← h23hi]
          exact le_trans a.core.ordered (by rw [hpa.2.2.2.2.2.1]; exact min_le_right _ _)
        exact not_lt_of_ge hle hcore

theorem sm_implies_pContains1_p1_and_pExpansionDown_p0_to_nExtRunGe5_p0_proved :
    sm_implies_pContains1_p1_and_pExpansionDown_p0_to_nExtRunGe5_p0 := by
  intro P _ z i hi
  dsimp only
  simp only [Nat.add_zero]
  rintro ⟨hcont12, hed⟩ h5
  have hd0 : (z.val.items[i]'(by omega)).dir = .up := by
    by_contra hnu
    exact sm_implies_nUp_p0_and_pContains1_p1_to_nExpansionDown_p0_proved z i hi
      ⟨by simp only [Nat.add_zero, List.getElem?_eq_getElem (by omega : i < z.val.items.length)]; exact hnu, hcont12⟩ hed
  have ⟨hd1, _⟩ := (zigzag_adj z (j := i) (by omega)).1 hd0
  have ⟨hd2, _⟩ := (zigzag_adj z (j := i + 1) (by omega)).2 hd1
  have ⟨hd3, h23hi⟩ := (zigzag_adj z (j := i + 2) (by omega)).1 hd2
  have ⟨hd4, _⟩ := (zigzag_adj z (j := i + 3) (by omega)).2 hd3
  have ⟨_, h45hi⟩ := (zigzag_adj z (j := i + 4) (by omega)).1 hd4
  rw [show (5 : Nat) = 3 + 2 from rfl, extRun_ge_iff z.val.items (n := 2) (by omega)] at h5
  obtain ⟨a, ha, hall⟩ := h5
  cases hb : Center.window? z.val.items (i + 3) (i + 3 + 3) with
  | none => rw [ha, hb] at hed; exact hed
  | some b =>
    rw [ha, hb] at hed
    have hcore : b.core.hi < a.core.lo := by
      have hh := (Chan.Proofs.OrderIntervals.relPos_holds_iff a.zZone b.zZone .expansionDown).mpr hed
      simpa only [RelPos.Holds, gapDown, gapUp, Chan.Proofs.CenterBasics.zZone_core] using hh.1
    have hpa := zigzag_window3_props z (by omega) ha
    have hpb := zigzag_window3_props z (j := i + 3) (by omega) hb
    have h5hi_lt : (z.val.items[i + 5]'(by omega)).range.hi < a.core.lo := by
      rw [hpb.2.2.2.2.2.1] at hcore
      rcases min_lt_iff.mp hcore with h3 | h5
      · exact False.elim (not_lt_of_ge (le_trans a.core.ordered
          (by rw [hpa.2.2.2.2.2.1, ← h23hi]; exact min_le_right _ _)) h3)
      · exact h5
    have hov4 := (Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi _ _).mp (hall 1 (by omega))
    exact not_lt_of_ge (by rw [← h45hi]; exact hov4.1) h5hi_lt

theorem sm_implies_nExtendsWith_p0_and_nExtendsWith_p2_to_nExpansionDown_p0_proved :
    sm_implies_nExtendsWith_p0_and_nExtendsWith_p2_to_nExpansionDown_p0 := by
  intro P _ z i hi
  dsimp only
  rintro ⟨hnext0, hnext2⟩ hed
  have hlv0 : match Center.window? z.val.items (i + 0) (i + 0 + 3), z.val.items[i + 0 + 3]? with
      | some c, some s => c.leavesDown s | _, _ => False := by
    by_contra hnlv0
    exact sm_implies_nExtendsWith_p0_and_nLeavesDown_p0_to_nExpansionDown_p0_proved z i hi ⟨hnext0, hnlv0⟩ hed
  have hlv1 : match Center.window? z.val.items (i + 1) (i + 1 + 3), z.val.items[i + 1 + 3]? with
      | some c, some s => c.leavesDown s | _, _ => False := by
    by_contra hnlv1
    exact sm_implies_nExtendsWith_p2_and_nLeavesDown_p1_to_nExpansionDown_p0_proved z i hi ⟨hnext2, hnlv1⟩ hed
  have hgap1 := (sm_iff_pLeavesDown_p0_to_pGapDown2_p1_proved z i (by omega)).mp hlv0
  have hgap2 := (sm_iff_pLeavesDown_p0_to_pGapDown2_p1_proved z (i + 1) (by omega)).mp
    (by cases hw : Center.window? z.val.items (i + 1) (i + 1 + 3) <;>
          cases hs : z.val.items[i + 1 + 3]? <;> simp_all only)
  rw [List.getElem?_eq_getElem (by omega : i + 1 < z.val.items.length),
      List.getElem?_eq_getElem (by omega : i + 1 + 2 < z.val.items.length)] at hgap1
  rw [List.getElem?_eq_getElem (by omega : i + 1 + 1 < z.val.items.length),
      List.getElem?_eq_getElem (by omega : i + 1 + 1 + 2 < z.val.items.length)] at hgap2
  have h01 := zigzag_adj z (j := i) (by omega)
  have h12 := zigzag_adj z (j := i + 1) (by omega)
  have h23 := zigzag_adj z (j := i + 2) (by omega)
  have h34 := zigzag_adj z (j := i + 3) (by omega)
  cases hd0 : (z.val.items[i]'(by omega)).dir with
  | up =>
    have ⟨hd1, _⟩ := h01.1 hd0
    have ⟨hd2, h12lo⟩ := h12.2 hd1
    have ⟨_, h23hi⟩ := h23.1 hd2
    have hle : (z.val.items[i + 1]'(by omega)).range.lo ≤ (z.val.items[i + 3]'(by omega)).range.hi := by
      rw [h12lo, ← h23hi]; exact (z.val.items[i + 2]'(by omega)).range.ordered
    exact not_lt_of_ge hle hgap1
  | down =>
    have ⟨hd1, _⟩ := h01.2 hd0
    have ⟨hd2, _⟩ := h12.1 hd1
    have ⟨hd3, h23lo⟩ := h23.2 hd2
    have ⟨_, h34hi⟩ := h34.1 hd3
    have hle : (z.val.items[i + 2]'(by omega)).range.lo ≤ (z.val.items[i + 4]'(by omega)).range.hi := by
      rw [h23lo, ← h34hi]; exact (z.val.items[i + 3]'(by omega)).range.ordered
    exact not_lt_of_ge hle hgap2

theorem sm_implies_nExpansionDown_p0_and_nSeed_p1_to_nLeavesUp_p3_proved :
    sm_implies_nExpansionDown_p0_and_nSeed_p1_to_nLeavesUp_p3 := by
  intro P _ z i hi
  dsimp only
  rintro ⟨hned, hns1⟩ hlu3
  have hgap4 := (sm_iff_pLeavesUp_p0_to_pGapUp2_p1_proved z (i + 3) (by omega)).mp
    (by cases hw : Center.window? z.val.items (i + 3) (i + 3 + 3) <;>
          cases hs : z.val.items[i + 3 + 3]? <;> simp_all only)
  rw [List.getElem?_eq_getElem (by omega : i + 3 + 1 < z.val.items.length),
      List.getElem?_eq_getElem (by omega : i + 3 + 1 + 2 < z.val.items.length)] at hgap4
  have hgap4' : (z.val.items[i + 4]'(by omega)).range.hi < (z.val.items[i + 6]'(by omega)).range.lo := hgap4
  have h12 := zigzag_adj z (j := i + 1) (by omega)
  have h23 := zigzag_adj z (j := i + 2) (by omega)
  have h34 := zigzag_adj z (j := i + 3) (by omega)
  have h45 := zigzag_adj z (j := i + 4) (by omega)
  have h56 := zigzag_adj z (j := i + 5) (by omega)
  cases hd3 : (z.val.items[i + 3]'(by omega)).dir with
  | down =>
    have ⟨hd4, _⟩ := h34.2 hd3
    have ⟨hd5, h45hi⟩ := h45.1 hd4
    have ⟨_, h56lo⟩ := h56.2 hd5
    have hle : (z.val.items[i + 6]'(by omega)).range.lo ≤ (z.val.items[i + 4]'(by omega)).range.hi := by
      rw [← h56lo, h45hi]; exact (z.val.items[i + 5]'(by omega)).range.ordered
    exact not_lt_of_ge hle hgap4'
  | up =>
    have hd2 : (z.val.items[i + 2]'(by omega)).dir = .down := by
      cases h : (z.val.items[i + 2]'(by omega)).dir with
      | down => rfl
      | up =>
        have := (h23.1 h).1
        rw [hd3] at this; cases this
    have ⟨_, h23lo⟩ := h23.2 hd2
    have hd1 : (z.val.items[i + 1]'(by omega)).dir = .up := by
      cases h : (z.val.items[i + 1]'(by omega)).dir with
      | up => rfl
      | down =>
        have := (h12.2 h).1
        rw [hd2] at this; cases this
    have ⟨_, h12hi⟩ := h12.1 hd1
    have hnov13 : ¬ overlaps (z.val.items[i + 1]'(by omega)).range (z.val.items[i + 3]'(by omega)).range :=
      fun hov => hns1 ((zigzag_canSeed_iff_overlaps z (j := i + 1) (by omega)).mpr hov)
    have h3hi_lt_1lo : (z.val.items[i + 3]'(by omega)).range.hi < (z.val.items[i + 1]'(by omega)).range.lo := by
      by_contra hge
      exact hnov13 ((Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi _ _).mpr
        ⟨not_lt.mp hge, by rw [← h23lo, h12hi]; exact (z.val.items[i + 2]'(by omega)).range.ordered⟩)
    have hlv0 := (sm_iff_pLeavesDown_p0_to_pGapDown2_p1_proved z i (by omega)).mpr
      (by simp only [List.getElem?_eq_getElem (by omega : i + 1 < z.val.items.length),
        List.getElem?_eq_getElem (by omega : i + 1 + 2 < z.val.items.length)]; exact h3hi_lt_1lo)
    cases ha : Center.window? z.val.items i (i + 3) with
    | none => simp only [Nat.add_zero, ha] at hlv0
    | some a =>
      cases hb : Center.window? z.val.items (i + 3) (i + 3 + 3) with
      | none => rw [hb] at hlu3; exact hlu3
      | some b =>
        simp only [Nat.add_zero, ha, List.getElem?_eq_getElem (by omega : i + 3 < z.val.items.length)] at hlv0
        have hpb := zigzag_window3_props z (j := i + 3) (by omega) hb
        have hcore : gapDown a.zZone.core b.zZone.core := by
          dsimp only [gapDown, gapUp]
          rw [Chan.Proofs.CenterBasics.zZone_core, Chan.Proofs.CenterBasics.zZone_core, hpb.2.2.2.2.2.1]
          exact lt_of_le_of_lt (min_le_left _ _) hlv0
        have hnsep : ¬ gapDown a.zZone.hull b.zZone.hull := by
          intro hsd
          have hsep := (zigzag_not_separated z (j := i) (by omega)).1
          rw [ha, hb] at hsep
          exact hsep ((Chan.Proofs.OrderIntervals.relPos_holds_iff a.zZone b.zZone .separatedDown).mp hsd)
        rw [ha, hb] at hned
        exact hned ((Chan.Proofs.OrderIntervals.relPos_holds_iff a.zZone b.zZone .expansionDown).mp ⟨hcore, hnsep⟩)

theorem sm_implies_nUp_p0_and_pExpansionUp_p0_to_nExtRunGe5_p0_proved :
    sm_implies_nUp_p0_and_pExpansionUp_p0_to_nExtRunGe5_p0 := by
  intro P _ z i hi
  dsimp only
  simp only [Nat.add_zero]
  rintro ⟨hnup, heu⟩ h5
  rw [List.getElem?_eq_getElem (by omega : i < z.val.items.length)] at hnup
  have hd0 : (z.val.items[i]'(by omega)).dir = .down := by
    cases h : (z.val.items[i]'(by omega)).dir with
    | up => exact False.elim (hnup h)
    | down => rfl
  have ⟨hd1, _⟩ := (zigzag_adj z (j := i) (by omega)).2 hd0
  have ⟨hd2, _⟩ := (zigzag_adj z (j := i + 1) (by omega)).1 hd1
  have ⟨hd3, h23lo⟩ := (zigzag_adj z (j := i + 2) (by omega)).2 hd2
  have ⟨hd4, _⟩ := (zigzag_adj z (j := i + 3) (by omega)).1 hd3
  have ⟨_, h45lo⟩ := (zigzag_adj z (j := i + 4) (by omega)).2 hd4
  rw [show (5 : Nat) = 3 + 2 from rfl, extRun_ge_iff z.val.items (n := 2) (by omega)] at h5
  obtain ⟨a, ha, hall⟩ := h5
  cases hb : Center.window? z.val.items (i + 3) (i + 3 + 3) with
  | none => rw [ha, hb] at heu; exact heu
  | some b =>
    rw [ha, hb] at heu
    have hcore : a.core.hi < b.core.lo := by
      have hh := (Chan.Proofs.OrderIntervals.relPos_holds_iff a.zZone b.zZone .expansionUp).mpr heu
      simpa only [RelPos.Holds, gapUp, Chan.Proofs.CenterBasics.zZone_core] using hh.1
    have hpa := zigzag_window3_props z (by omega) ha
    have hpb := zigzag_window3_props z (j := i + 3) (by omega) hb
    have h5lo_gt : a.core.hi < (z.val.items[i + 5]'(by omega)).range.lo := by
      rw [hpb.2.2.2.2.1] at hcore
      rcases lt_max_iff.mp hcore with h3 | h5
      · exact False.elim (not_lt_of_ge (le_trans (by rw [hpa.2.2.2.2.1, ← h23lo]; exact le_max_right _ _) a.core.ordered) h3)
      · exact h5
    have hov4 := (Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi _ _).mp (hall 1 (by omega))
    exact not_lt_of_ge (by rw [← h45lo]; exact hov4.2) h5lo_gt

theorem sm_implies_nLeavesDown_p1_and_pContains2_p0_to_nExpansionDown_p0_proved :
    sm_implies_nLeavesDown_p1_and_pContains2_p0_to_nExpansionDown_p0 := by
  intro P _ z i hi
  dsimp only
  rintro ⟨hnlv1, hcont02⟩ hed
  have hns2 : ¬ (Center.CanSeedCenter z.val.items (i + 2) = true) :=
    sm_implies_pContains2_p0_and_pExpansionDown_p0_to_nSeed_p2_proved z i hi ⟨hcont02, hed⟩
  have hnext2 : ¬ (match Center.window? z.val.items (i + 2) (i + 2 + 3), z.val.items[i + 2 + 3]? with
      | some c, some s => c.extendsWith s | _, _ => False) :=
    fun hext2 => sm_implies_nSeed_p0_to_nExtendsWith_p0_proved z (i + 2) (by omega)
      (by simpa only [Nat.add_zero] using hns2)
      (by cases hw : Center.window? z.val.items (i + 2) (i + 2 + 3) <;>
            cases hs : z.val.items[i + 2 + 3]? <;> simp_all only)
  exact sm_implies_nExtendsWith_p2_and_nLeavesDown_p1_to_nExpansionDown_p0_proved z i hi ⟨hnext2, hnlv1⟩ hed

theorem sm_implies_nExtendsWith_p3_and_pExpansionDown_p0_to_nExtRunGe5_p0_proved :
    sm_implies_nExtendsWith_p3_and_pExpansionDown_p0_to_nExtRunGe5_p0 := by
  intro P _ z i hi
  dsimp only
  simp only [Nat.add_zero]
  rintro ⟨hnext3, hed⟩ h5
  have h5_orig : 5 ≤ extRun z.val.items i := h5
  rw [show (5 : Nat) = 3 + 2 from rfl, extRun_ge_iff z.val.items (n := 2) (by omega)] at h5
  obtain ⟨a, ha, hall⟩ := h5
  cases hb : Center.window? z.val.items (i + 3) (i + 3 + 3) with
  | none => rw [ha, hb] at hed; exact hed
  | some b =>
    have hed_saved := hed
    rw [ha, hb] at hed
    have hcore : b.core.hi < a.core.lo := by
      have hh := (Chan.Proofs.OrderIntervals.relPos_holds_iff a.zZone b.zZone .expansionDown).mpr hed
      simpa only [RelPos.Holds, gapDown, gapUp, Chan.Proofs.CenterBasics.zZone_core] using hh.1
    have hpa := zigzag_window3_props z (by omega) ha
    have hpb := zigzag_window3_props z (j := i + 3) (by omega) hb
    have h01 := zigzag_adj z (j := i) (by omega)
    have h12 := zigzag_adj z (j := i + 1) (by omega)
    have h23 := zigzag_adj z (j := i + 2) (by omega)
    have h34 := zigzag_adj z (j := i + 3) (by omega)
    have h45 := zigzag_adj z (j := i + 4) (by omega)
    have h56 := zigzag_adj z (j := i + 5) (by omega)
    cases hd0 : (z.val.items[i]'(by omega)).dir with
    | up =>
      have ⟨hd1, _⟩ := h01.1 hd0
      have ⟨hd2, _⟩ := h12.2 hd1
      have ⟨hd3, h23hi⟩ := h23.1 hd2
      have ⟨hd4, _⟩ := h34.2 hd3
      have ⟨_, h45hi⟩ := h45.1 hd4
      have h5hi_lt : (z.val.items[i + 5]'(by omega)).range.hi < a.core.lo := by
        rw [hpb.2.2.2.2.2.1] at hcore
        rcases min_lt_iff.mp hcore with h3 | h5'
        · exact False.elim (not_lt_of_ge (le_trans a.core.ordered
            (by rw [hpa.2.2.2.2.2.1, ← h23hi]; exact min_le_right _ _)) h3)
        · exact h5'
      have hov4 := (Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi _ _).mp (hall 1 (by omega))
      exact not_lt_of_ge (by rw [← h45hi]; exact hov4.1) h5hi_lt
    | down =>
      have ⟨hd1, _⟩ := h01.2 hd0
      have ⟨hd2, _⟩ := h12.1 hd1
      have ⟨hd3, _⟩ := h23.2 hd2
      have ⟨hd4, _⟩ := h34.1 hd3
      have ⟨hd5, h45lo⟩ := h45.2 hd4
      have ⟨_, h56hi⟩ := h56.1 hd5
      rw [hb, List.getElem?_eq_getElem (by omega : i + 3 + 3 < z.val.items.length)] at hnext3
      rcases (Chan.Proofs.CenterBasics.not_extendsWith_iff b (z.val.items[i + 3 + 3]'(by omega))).mp hnext3 with hlu | hld
      · have hext0 : match Center.window? z.val.items (i + 0) (i + 0 + 3), z.val.items[i + 0 + 3]? with
            | some c, some s => c.extendsWith s | _, _ => False :=
          (sm_iff_pExtendsWith_p0_to_pExtRunGe4_p0_proved z i (by omega)).mpr (by simp only [Nat.add_zero]; omega)
        exact sm_implies_pExpansionDown_p0_and_pExtendsWith_p0_to_nLeavesUp_p3_proved z i hi ⟨hed_saved, hext0⟩
          (by rw [hb, List.getElem?_eq_getElem (by omega : i + 3 + 3 < z.val.items.length)]; exact hlu)
      · have hgap4 := (sm_iff_pLeavesDown_p0_to_pGapDown2_p1_proved z (i + 3) (by omega)).mp
          (by simp only [Nat.add_zero, hb, List.getElem?_eq_getElem (by omega : i + 3 + 3 < z.val.items.length)]; exact hld)
        rw [List.getElem?_eq_getElem (by omega : i + 3 + 1 < z.val.items.length),
            List.getElem?_eq_getElem (by omega : i + 3 + 1 + 2 < z.val.items.length)] at hgap4
        have hle : (z.val.items[i + 4]'(by omega)).range.lo ≤ (z.val.items[i + 6]'(by omega)).range.hi := by
          rw [h45lo, ← h56hi]; exact (z.val.items[i + 5]'(by omega)).range.ordered
        exact not_lt_of_ge hle hgap4

end

end ChanLab.Mined2634
