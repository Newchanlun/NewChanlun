module

public import Chan.Defs.Alt.Zigzag
public import Chan.Defs.Center.Center
public import Chan.Defs.Level.Rule
public import Chan.Defs.Order.IntervalAlg
import Chan.Proofs.CenterBasics
import Chan.Proofs.OrderIntervals
import ChanLab.Proved.Mined2634.Seeding
import ChanLab.Proved.Mined2634.Extension
import ChanLab.Proved.Mined2634.LeavingAndGap
import ChanLab.Proved.Mined2634.AdjacentCenters
import ChanLab.Proved.Mined2634b.BreakCore

namespace ChanLab.Mined2634b

open Chan.Defs Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Level
open ChanLab.Mined2634

universe u

@[expose] public section

def sm_implies_pBreakW7Down_p0_to_nExpansionUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? (xs.take (i+7)) i (i + extRun (xs.take (i+7)) i) with | some z => (z.departureIndex? .down (xs.take (i+7))).isSome = true | none => False)) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False))

def sm_implies_nExpansionDown_p0_to_nBreak4Down_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) → (¬ (match Center.window? (xs.take (i+5)) i (i+4) with | some z => (z.departureIndex? .down (xs.take (i+5))).isSome = true | none => False))

def sm_implies_pBreak5Down_p0_to_nCoresOverlap_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? (xs.take (i+6)) i (i+5) with | some z => (z.departureIndex? .down (xs.take (i+6))).isSome = true | none => False)) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .coresOverlap | _, _ => False))

def sm_implies_pBreak5Down_p0_to_nExpansionUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? (xs.take (i+6)) i (i+5) with | some z => (z.departureIndex? .down (xs.take (i+6))).isSome = true | none => False)) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False))

def sm_implies_nExpansionDown_p0_and_nLeavesDown_p2_to_nBreak5Down_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) ∧ (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → (¬ (match Center.window? (xs.take (i+6)) i (i+5) with | some z => (z.departureIndex? .down (xs.take (i+6))).isSome = true | none => False))

def sm_implies_nBreakW7Down_p0_and_nLeavesDown_p0_to_nExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? (xs.take (i+7)) i (i + extRun (xs.take (i+7)) i) with | some z => (z.departureIndex? .down (xs.take (i+7))).isSome = true | none => False)) ∧ (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_nBreak4Down_p0_and_nUp_p1_to_nExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? (xs.take (i+5)) i (i+4) with | some z => (z.departureIndex? .down (xs.take (i+5))).isSome = true | none => False)) ∧ (¬ (match xs[i+1]? with | some s => s.dir = .up | none => False)) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_nBreak4Down_p0_and_nExtendsWith_p2_to_nExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? (xs.take (i+5)) i (i+4) with | some z => (z.departureIndex? .down (xs.take (i+5))).isSome = true | none => False)) ∧ (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_nBreak4Down_p0_and_pContains1_p1_to_nExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? (xs.take (i+5)) i (i+4) with | some z => (z.departureIndex? .down (xs.take (i+5))).isSome = true | none => False)) ∧ ((match xs[i+1]?, xs[i+1+1]? with | some a, some b => a.range.contains b.range | _, _ => False)) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_nBreak5Down_p0_and_pExpansionDown_p0_to_nExtRunGe5_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? (xs.take (i+6)) i (i+5) with | some z => (z.departureIndex? .down (xs.take (i+6))).isSome = true | none => False)) ∧ ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) → (¬ (5 ≤ extRun xs (i+0)))

end

public section

theorem sm_implies_pBreakW7Down_p0_to_nExpansionUp_p0_proved :
    sm_implies_pBreakW7Down_p0_to_nExpansionUp_p0 := by
  intro P _ z i hi
  dsimp only
  intro hb7 heu
  obtain ⟨a, ha, hcases⟩ := (breakW7Down_iff z hi).mp hb7
  cases hb : Center.window? z.val.items (i + 3) (i + 3 + 3) with
  | none => rw [ha, hb] at heu; exact heu
  | some b =>
    rw [ha, hb] at heu
    have hcore : a.core.hi < b.core.lo := by
      have hh := (Chan.Proofs.OrderIntervals.relPos_holds_iff a.zZone b.zZone .expansionUp).mpr heu
      simpa only [RelPos.Holds, gapUp, Chan.Proofs.CenterBasics.zZone_core] using hh.1
    have hpb := zigzag_window3_props z (j := i + 3) (by omega) hb
    rcases hcases with ⟨_, _, hlv4⟩ | ⟨_, _, _, hlv5⟩ | ⟨he3, he4, he5, _, _⟩
    · have hsb := (Chan.Proofs.CenterBasics.seed_contains_core b).2.1
      rw [hpb.2.1] at hsb
      have hlt : b.core.hi < b.core.lo :=
        lt_of_le_of_lt hsb.2 (lt_trans hlv4 (lt_of_le_of_lt a.core.ordered hcore))
      exact not_lt_of_ge b.core.ordered hlt
    · have hsc := (Chan.Proofs.CenterBasics.seed_contains_core b).2.2
      rw [hpb.2.2.1] at hsc
      have hlt : b.core.hi < b.core.lo :=
        lt_of_le_of_lt hsc.2 (lt_trans hlv5 (lt_of_le_of_lt a.core.ordered hcore))
      exact not_lt_of_ge b.core.ordered hlt
    · have h6 : 6 ≤ extRun z.val.items (i + 0) := by
        simp only [Nat.add_zero]
        exact (extRun_ge_iff z.val.items (n := 3) (by omega)).mpr ⟨a, ha, fun k hk => by
          rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
          · exact he3
          · exact he4
          · exact he5⟩
      have hco := (sm_iff_pCoresOverlap_p0_to_pExtRunGe6_p0_proved z i (by omega)).mpr h6
      rw [ha, hb] at hco
      dsimp only at hco heu
      rw [hco] at heu; cases heu

theorem sm_implies_nExpansionDown_p0_to_nBreak4Down_p0_proved :
    sm_implies_nExpansionDown_p0_to_nBreak4Down_p0 := by
  intro P _ z i hi
  dsimp only
  intro hned hb4
  obtain ⟨a, ha, _, hd4, hlv4⟩ := (break4Down_iff z (by omega)).mp hb4
  have hseed3 := break4Down_imp_seed3 z hi hb4
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp
    ((Chan.Proofs.CenterBasics.canSeedCenter_iff_window3 z.val.items (i + 3)).mp hseed3)
  have hpb := zigzag_window3_props z (j := i + 3) (by omega) hb
  have h45hi := ((zigzag_adj z (j := i + 4) (by omega)).1 hd4).2
  have hcore : gapDown a.zZone.core b.zZone.core := by
    dsimp only [gapDown, gapUp]
    rw [Chan.Proofs.CenterBasics.zZone_core, Chan.Proofs.CenterBasics.zZone_core, hpb.2.2.2.2.2.1]
    exact lt_of_le_of_lt (min_le_right _ _) (by rw [← h45hi]; exact hlv4)
  have hnsep : ¬ gapDown a.zZone.hull b.zZone.hull := by
    intro hsd
    have hsep := (zigzag_not_separated z hi).1
    rw [ha, hb] at hsep
    exact hsep ((Chan.Proofs.OrderIntervals.relPos_holds_iff a.zZone b.zZone .separatedDown).mp hsd)
  rw [ha, hb] at hned
  exact hned ((Chan.Proofs.OrderIntervals.relPos_holds_iff a.zZone b.zZone .expansionDown).mp ⟨hcore, hnsep⟩)

theorem sm_implies_pBreak5Down_p0_to_nCoresOverlap_p0_proved :
    sm_implies_pBreak5Down_p0_to_nCoresOverlap_p0 := by
  intro P _ z i hi
  dsimp only
  intro hb5 hco
  have h6 := (sm_iff_pCoresOverlap_p0_to_pExtRunGe6_p0_proved z i hi).mp hco
  simp only [Nat.add_zero] at h6
  obtain ⟨c0, hc0, _, _, _, hlv5⟩ := (break5Down_iff z hi).mp hb5
  obtain ⟨c0', hc0', hall⟩ := (extRun_ge_iff z.val.items (n := 3) (by omega)).mp h6
  rw [hc0] at hc0'; cases hc0'
  exact (Chan.Proofs.CenterBasics.not_extendsWith_iff c0 _).mpr (Or.inr hlv5) (hall 2 (by omega))

theorem sm_implies_pBreak5Down_p0_to_nExpansionUp_p0_proved :
    sm_implies_pBreak5Down_p0_to_nExpansionUp_p0 := by
  intro P _ z i hi
  dsimp only
  intro hb5 heu
  obtain ⟨a, ha, _, _, _, hlv5⟩ := (break5Down_iff z hi).mp hb5
  cases ha' : Center.window? z.val.items i (i + 3) with
  | none => rw [ha'] at heu; exact heu
  | some a' =>
    cases hb : Center.window? z.val.items (i + 3) (i + 3 + 3) with
    | none => rw [ha', hb] at heu; exact heu
    | some b =>
      rw [ha', hb] at heu
      rw [ha] at ha'; cases ha'
      have hcore : a.core.hi < b.core.lo := by
        have hh := (Chan.Proofs.OrderIntervals.relPos_holds_iff a.zZone b.zZone .expansionUp).mpr heu
        simpa only [RelPos.Holds, gapUp, Chan.Proofs.CenterBasics.zZone_core] using hh.1
      have hpb := zigzag_window3_props z (j := i + 3) (by omega) hb
      have hsc := (Chan.Proofs.CenterBasics.seed_contains_core b).2.2
      rw [hpb.2.2.1] at hsc
      have hlt : b.core.hi < b.core.lo :=
        lt_of_le_of_lt hsc.2 (lt_trans hlv5 (lt_of_le_of_lt a.core.ordered hcore))
      exact not_lt_of_ge b.core.ordered hlt

theorem sm_implies_nExpansionDown_p0_and_nLeavesDown_p2_to_nBreak5Down_p0_proved :
    sm_implies_nExpansionDown_p0_and_nLeavesDown_p2_to_nBreak5Down_p0 := by
  intro P _ z i hi
  dsimp only
  rintro ⟨hned, hnld2⟩ hb5
  obtain ⟨a, ha, _, _, hd5, hlv5⟩ := (break5Down_iff z hi).mp hb5
  have h35le : (z.val.items[i + 3]'(by omega)).range.lo ≤ (z.val.items[i + 5]'(by omega)).range.hi := by
    by_contra hlt
    have hgap : gapDown (z.val.items[i + 3]'(by omega)).range (z.val.items[i + 5]'(by omega)).range :=
      lt_of_not_ge hlt
    have hld := (sm_iff_pLeavesDown_p0_to_pGapDown2_p1_proved z (i + 2) hi).mpr (by
      simp only [List.getElem?_eq_getElem (by omega : i + 2 + 1 < z.val.items.length),
        List.getElem?_eq_getElem (by omega : i + 2 + 1 + 2 < z.val.items.length)]
      exact hgap)
    exact hnld2 (by
      cases hw : Center.window? z.val.items (i + 2) (i + 2 + 3) <;>
        cases hs : z.val.items[i + 2 + 3]? <;> simp_all only [Nat.add_zero])
  have h45 := zigzag_adj z (j := i + 4) (by omega)
  have h34 := zigzag_adj z (j := i + 3) (by omega)
  have hd4 : (z.val.items[i + 4]'(by omega)).dir = .down := by
    cases hd : (z.val.items[i + 4]'(by omega)).dir with
    | down => rfl
    | up => have h := (h45.1 hd).1; rw [h] at hd5; cases hd5
  have h45lo := (h45.2 hd4).2
  have hd3 : (z.val.items[i + 3]'(by omega)).dir = .up := by
    cases hd : (z.val.items[i + 3]'(by omega)).dir with
    | up => rfl
    | down => have h := (h34.2 hd).1; rw [h] at hd4; cases hd4
  have h34hi := (h34.1 hd3).2
  have hov35 : overlaps (z.val.items[i + 3]'(by omega)).range (z.val.items[i + 5]'(by omega)).range :=
    (Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi _ _).mpr
      ⟨h35le, by rw [← h45lo, h34hi]; exact (z.val.items[i + 4]'(by omega)).range.ordered⟩
  have hseed3 := (zigzag_canSeed_iff_overlaps z (j := i + 3) hi).mpr hov35
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp
    ((Chan.Proofs.CenterBasics.canSeedCenter_iff_window3 z.val.items (i + 3)).mp hseed3)
  have hpb := zigzag_window3_props z (j := i + 3) (by omega) hb
  have hcore : gapDown a.zZone.core b.zZone.core := by
    dsimp only [gapDown, gapUp]
    rw [Chan.Proofs.CenterBasics.zZone_core, Chan.Proofs.CenterBasics.zZone_core, hpb.2.2.2.2.2.1]
    exact lt_of_le_of_lt (min_le_right _ _) hlv5
  have hnsep : ¬ gapDown a.zZone.hull b.zZone.hull := by
    intro hsd
    have hsep := (zigzag_not_separated z hi).1
    rw [ha, hb] at hsep
    exact hsep ((Chan.Proofs.OrderIntervals.relPos_holds_iff a.zZone b.zZone .separatedDown).mp hsd)
  rw [ha, hb] at hned
  exact hned ((Chan.Proofs.OrderIntervals.relPos_holds_iff a.zZone b.zZone .expansionDown).mp ⟨hcore, hnsep⟩)

theorem sm_implies_nBreak4Down_p0_and_nUp_p1_to_nExpansionDown_p0_proved :
    sm_implies_nBreak4Down_p0_and_nUp_p1_to_nExpansionDown_p0 := by
  intro P _ z i hi
  dsimp only
  rintro ⟨hnb4, hnup1⟩ hed
  rw [List.getElem?_eq_getElem (by omega : i + 1 < z.val.items.length)] at hnup1
  have hd1 : (z.val.items[i + 1]'(by omega)).dir = .down := by
    cases hd : (z.val.items[i + 1]'(by omega)).dir with
    | down => rfl
    | up => exact False.elim (hnup1 hd)
  have ⟨hd2, _⟩ := (zigzag_adj z (j := i + 1) (by omega)).2 hd1
  have ⟨hd3, h23hi⟩ := (zigzag_adj z (j := i + 2) (by omega)).1 hd2
  have ⟨hd4, _⟩ := (zigzag_adj z (j := i + 3) (by omega)).2 hd3
  have ⟨_, h45hi⟩ := (zigzag_adj z (j := i + 4) (by omega)).1 hd4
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
      have ha_lo_le_3hi : a.core.lo ≤ (z.val.items[i + 3]'(by omega)).range.hi :=
        le_trans a.core.ordered (by rw [hpa.2.2.2.2.2.1, ← h23hi]; exact min_le_right _ _)
      have h5hi_lt : (z.val.items[i + 5]'(by omega)).range.hi < a.core.lo := by
        rw [hpb.2.2.2.2.2.1] at hcore
        rcases min_lt_iff.mp hcore with h3 | h5
        · exact False.elim (not_lt_of_ge ha_lo_le_3hi h3)
        · exact h5
      have hlv4 : a.leavesDown (z.val.items[i + 4]'(by omega)) := by
        dsimp only [Center.leavesDown, strictBelow]
        rw [h45hi]; exact h5hi_lt
      have hnlu0 := sm_implies_pExpansionDown_p0_to_nLeavesUp_p0_proved z i hi
        (by rw [ha, hb]; exact hed)
      rw [Nat.add_zero, ha, List.getElem?_eq_getElem (by omega : i + 3 < z.val.items.length)] at hnlu0
      have he3 : a.extendsWith (z.val.items[i + 3]'(by omega)) := by
        by_contra hne
        rcases (Chan.Proofs.CenterBasics.not_extendsWith_iff a _).mp hne with hu | hd
        · exact hnlu0 hu
        · exact not_lt_of_ge ha_lo_le_3hi hd
      exact hnb4 ((break4Down_iff z (by omega)).mpr ⟨a, ha, he3, hd4, hlv4⟩)

theorem sm_implies_nBreakW7Down_p0_and_nLeavesDown_p0_to_nExpansionDown_p0_proved :
    sm_implies_nBreakW7Down_p0_and_nLeavesDown_p0_to_nExpansionDown_p0 := by
  intro P _ z i hi
  dsimp only
  simp only [Nat.add_zero]
  rintro ⟨hnb7, hnld0⟩ hed
  cases hd1 : (z.val.items[i + 1]'(by omega)).dir with
  | down =>
    have hb4 : match Center.window? (z.val.items.take (i + 5)) i (i + 4) with
        | some c => (c.departureIndex? .down (z.val.items.take (i + 5))).isSome = true
        | none => False := by
      by_contra hnb4
      exact sm_implies_nBreak4Down_p0_and_nUp_p1_to_nExpansionDown_p0_proved z i (by omega)
        ⟨hnb4, by simp only [List.getElem?_eq_getElem (by omega : i + 1 < z.val.items.length), hd1]; decide⟩ hed
    exact sm_implies_nBreakW7Down_p0_to_nBreak4Down_p0_proved z i hi hnb7 hb4
  | up =>
    have ⟨hd2, _⟩ := (zigzag_adj z (j := i + 1) (by omega)).1 hd1
    have ⟨hd3, _⟩ := (zigzag_adj z (j := i + 2) (by omega)).2 hd2
    have ⟨hd4, h34hi⟩ := (zigzag_adj z (j := i + 3) (by omega)).1 hd3
    have ⟨hd5, h45lo⟩ := (zigzag_adj z (j := i + 4) (by omega)).2 hd4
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
        have hpb := zigzag_window3_props z (j := i + 3) (by omega) hb
        have hnlu0 := sm_implies_pExpansionDown_p0_to_nLeavesUp_p0_proved z i (by omega)
          (by rw [ha, hb]; exact hed)
        rw [Nat.add_zero, ha, List.getElem?_eq_getElem (by omega : i + 3 < z.val.items.length)] at hnlu0
        rw [ha, List.getElem?_eq_getElem (by omega : i + 3 < z.val.items.length)] at hnld0
        have he3 : a.extendsWith (z.val.items[i + 3]'(by omega)) := by
          by_contra hne
          rcases (Chan.Proofs.CenterBasics.not_extendsWith_iff a _).mp hne with hu | hd
          · exact hnlu0 hu
          · exact hnld0 hd
        have hov3 := (Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi _ _).mp he3
        have h5hi_lt : (z.val.items[i + 5]'(by omega)).range.hi < a.core.lo := by
          rw [hpb.2.2.2.2.2.1] at hcore
          rcases min_lt_iff.mp hcore with h3 | h5
          · exact False.elim (not_lt_of_ge hov3.1 h3)
          · exact h5
        have hlv5 : a.leavesDown (z.val.items[i + 5]'(by omega)) := h5hi_lt
        have he4 : a.extendsWith (z.val.items[i + 4]'(by omega)) := by
          dsimp only [Center.extendsWith]
          rw [Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi]
          exact ⟨by rw [← h34hi]; exact hov3.1,
            by rw [h45lo]; exact le_trans (z.val.items[i + 5]'(by omega)).range.ordered (le_trans (le_of_lt hlv5) a.core.ordered)⟩
        exact hnb7 ((breakW7Down_iff z hi).mpr ⟨a, ha, Or.inr (Or.inl ⟨he3, he4, hd5, hlv5⟩)⟩)

theorem sm_implies_nBreak4Down_p0_and_nExtendsWith_p2_to_nExpansionDown_p0_proved :
    sm_implies_nBreak4Down_p0_and_nExtendsWith_p2_to_nExpansionDown_p0 := by
  intro P _ z i hi
  dsimp only
  rintro ⟨hnb4, hnext2⟩ hed
  have hd1 : (z.val.items[i + 1]'(by omega)).dir = .up := by
    by_contra hnu1
    exact sm_implies_nBreak4Down_p0_and_nUp_p1_to_nExpansionDown_p0_proved z i hi
      ⟨hnb4, by rw [List.getElem?_eq_getElem (by omega : i + 1 < z.val.items.length)]; exact hnu1⟩ hed
  have ⟨hd2, _⟩ := (zigzag_adj z (j := i + 1) (by omega)).1 hd1
  have ⟨hd3, h23lo⟩ := (zigzag_adj z (j := i + 2) (by omega)).2 hd2
  have ⟨hd4, h34hi⟩ := (zigzag_adj z (j := i + 3) (by omega)).1 hd3
  have ⟨_, h45lo⟩ := (zigzag_adj z (j := i + 4) (by omega)).2 hd4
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
      have hsa2 := (Chan.Proofs.CenterBasics.seed_contains_core a).2.2
      rw [hpa.2.2.1] at hsa2
      have hsb4 := (Chan.Proofs.CenterBasics.seed_contains_core b).2.1
      rw [hpb.2.1] at hsb4
      have hsb5 := (Chan.Proofs.CenterBasics.seed_contains_core b).2.2
      rw [hpb.2.2.1] at hsb5
      have hov24 : overlaps (z.val.items[i + 2]'(by omega)).range (z.val.items[i + 4]'(by omega)).range :=
        (Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi _ _).mpr
          ⟨by rw [h23lo, ← h34hi]; exact (z.val.items[i + 3]'(by omega)).range.ordered,
            le_trans hsb4.1 (le_trans b.core.ordered (le_trans (le_of_lt hcore) (le_trans a.core.ordered hsa2.2)))⟩
      have hseed2 := (zigzag_canSeed_iff_overlaps z (j := i + 2) (by omega)).mpr hov24
      obtain ⟨c2, hc2⟩ := Option.isSome_iff_exists.mp
        ((Chan.Proofs.CenterBasics.canSeedCenter_iff_window3 z.val.items (i + 2)).mp hseed2)
      have hpc2 := zigzag_window3_props z (j := i + 2) (by omega) hc2
      have hc2lo : c2.core.lo = b.core.lo := by
        rw [hpc2.2.2.2.2.1, hpb.2.2.2.2.1, h23lo, h45lo]
      have hblo_le_c2hi : b.core.lo ≤ c2.core.hi := by
        rw [hpc2.2.2.2.2.2.1]
        exact le_min
          (le_trans b.core.ordered (le_trans (le_of_lt hcore) (le_trans a.core.ordered hsa2.2)))
          (le_trans b.core.ordered hsb4.2)
      rw [hc2, List.getElem?_eq_getElem (by omega : i + 2 + 3 < z.val.items.length)] at hnext2
      apply hnext2
      dsimp only [Center.extendsWith]
      rw [Chan.Proofs.OrderIntervals.overlaps_iff_exists_common]
      exact ⟨b.core.lo, ⟨le_of_eq hc2lo, hblo_le_c2hi⟩, ⟨hsb5.1, le_trans b.core.ordered hsb5.2⟩⟩

theorem sm_implies_nBreak4Down_p0_and_pContains1_p1_to_nExpansionDown_p0_proved :
    sm_implies_nBreak4Down_p0_and_pContains1_p1_to_nExpansionDown_p0 := by
  intro P _ z i hi
  dsimp only
  rintro ⟨hnb4, hcont12⟩ hed
  have hd1 : (z.val.items[i + 1]'(by omega)).dir = .up := by
    by_contra hnu1
    exact sm_implies_nBreak4Down_p0_and_nUp_p1_to_nExpansionDown_p0_proved z i hi
      ⟨hnb4, by rw [List.getElem?_eq_getElem (by omega : i + 1 < z.val.items.length)]; exact hnu1⟩ hed
  have hd0 : (z.val.items[i]'(by omega)).dir = .down := by
    cases hd : (z.val.items[i]'(by omega)).dir with
    | down => rfl
    | up => have h := ((zigzag_adj z (j := i) (by omega)).1 hd).1; rw [h] at hd1; cases hd1
  exact sm_implies_nUp_p0_and_pContains1_p1_to_nExpansionDown_p0_proved z i hi
    ⟨by simp only [Nat.add_zero, List.getElem?_eq_getElem (by omega : i < z.val.items.length), hd0]; decide, hcont12⟩ hed

theorem sm_implies_nBreak5Down_p0_and_pExpansionDown_p0_to_nExtRunGe5_p0_proved :
    sm_implies_nBreak5Down_p0_and_pExpansionDown_p0_to_nExtRunGe5_p0 := by
  intro P _ z i hi
  dsimp only
  simp only [Nat.add_zero]
  rintro ⟨hnb5, hed⟩ h5
  cases hd1 : (z.val.items[i + 1]'(by omega)).dir with
  | down =>
    have hb4 : match Center.window? (z.val.items.take (i + 5)) i (i + 4) with
        | some c => (c.departureIndex? .down (z.val.items.take (i + 5))).isSome = true
        | none => False := by
      by_contra hnb4
      exact sm_implies_nBreak4Down_p0_and_nUp_p1_to_nExpansionDown_p0_proved z i hi
        ⟨hnb4, by simp only [List.getElem?_eq_getElem (by omega : i + 1 < z.val.items.length), hd1]; decide⟩ hed
    exact sm_implies_pBreak4Down_p0_to_nExtRunGe5_p0_proved z i (by omega) hb4 (by simpa only [Nat.add_zero] using h5)
  | up =>
    have ⟨hd2, _⟩ := (zigzag_adj z (j := i + 1) (by omega)).1 hd1
    have ⟨hd3, _⟩ := (zigzag_adj z (j := i + 2) (by omega)).2 hd2
    have ⟨hd4, _⟩ := (zigzag_adj z (j := i + 3) (by omega)).1 hd3
    have ⟨hd5, _⟩ := (zigzag_adj z (j := i + 4) (by omega)).2 hd4
    obtain ⟨a, ha, hall⟩ := (extRun_ge_iff z.val.items (n := 2) (by omega)).mp h5
    cases ha' : Center.window? z.val.items i (i + 3) with
    | none => rw [ha'] at hed; exact hed
    | some a' =>
      cases hb : Center.window? z.val.items (i + 3) (i + 3 + 3) with
      | none => rw [ha', hb] at hed; exact hed
      | some b =>
        rw [ha', hb] at hed
        rw [ha] at ha'; cases ha'
        have hcore : b.core.hi < a.core.lo := by
          have hh := (Chan.Proofs.OrderIntervals.relPos_holds_iff a.zZone b.zZone .expansionDown).mpr hed
          simpa only [RelPos.Holds, gapDown, gapUp, Chan.Proofs.CenterBasics.zZone_core] using hh.1
        have hpb := zigzag_window3_props z (j := i + 3) (by omega) hb
        have he3 : a.extendsWith (z.val.items[i + 3]'(by omega)) := hall 0 (by omega)
        have he4 : a.extendsWith (z.val.items[i + 4]'(by omega)) := hall 1 (by omega)
        have hov3 := (Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi _ _).mp he3
        have hlv5 : a.leavesDown (z.val.items[i + 5]'(by omega)) := by
          rw [hpb.2.2.2.2.2.1] at hcore
          rcases min_lt_iff.mp hcore with h3 | h5'
          · exact False.elim (not_lt_of_ge hov3.1 h3)
          · exact h5'
        exact hnb5 ((break5Down_iff z hi).mpr ⟨a, ha, he3, he4, hd5, hlv5⟩)

end

end ChanLab.Mined2634b
