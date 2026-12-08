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
import ChanLab.Proved.Mined2634b.BreakCore

namespace ChanLab.Mined2634b

open Chan.Defs Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Level
open ChanLab.Mined2634

universe u

@[expose] public section

def sm_implies_pBreakW7Down_p0_to_nLeavesUp_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? (xs.take (i+7)) i (i + extRun (xs.take (i+7)) i) with | some z => (z.departureIndex? .down (xs.take (i+7))).isSome = true | none => False)) → (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_pBreakW7Down_p0_to_nLeavesUp_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? (xs.take (i+7)) i (i + extRun (xs.take (i+7)) i) with | some z => (z.departureIndex? .down (xs.take (i+7))).isSome = true | none => False)) → (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_pBreakW7Down_p0_to_nLeavesUp_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? (xs.take (i+7)) i (i + extRun (xs.take (i+7)) i) with | some z => (z.departureIndex? .down (xs.take (i+7))).isSome = true | none => False)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_nContains1_p3_to_nBreak4Down_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+3]?, xs[i+3+1]? with | some a, some b => a.range.contains b.range | _, _ => False)) → (¬ (match Center.window? (xs.take (i+5)) i (i+4) with | some z => (z.departureIndex? .down (xs.take (i+5))).isSome = true | none => False))

def sm_implies_nBreak4Down_p0_and_nGapDown2_p0_to_nLeavesDown_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? (xs.take (i+5)) i (i+4) with | some z => (z.departureIndex? .down (xs.take (i+5))).isSome = true | none => False)) ∧ (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) → (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_nExtendsWith_p1_and_nLeavesDown_p1_to_nBreak4Down_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → (¬ (match Center.window? (xs.take (i+5)) i (i+4) with | some z => (z.departureIndex? .down (xs.take (i+5))).isSome = true | none => False))

def sm_implies_nExtendsWith_p2_and_nLeavesDown_p1_to_nBreak4Down_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → (¬ (match Center.window? (xs.take (i+5)) i (i+4) with | some z => (z.departureIndex? .down (xs.take (i+5))).isSome = true | none => False))

def sm_implies_nExtendsWith_p2_and_nLeavesDown_p2_to_nBreak5Down_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → (¬ (match Center.window? (xs.take (i+6)) i (i+5) with | some z => (z.departureIndex? .down (xs.take (i+6))).isSome = true | none => False))

def sm_implies_nExtendsWith_p1_and_nLeavesDown_p0_to_nLeavesDown_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_nExtendsWith_p3_and_nLeavesDown_p2_to_nBreak5Down_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → (¬ (match Center.window? (xs.take (i+6)) i (i+5) with | some z => (z.departureIndex? .down (xs.take (i+6))).isSome = true | none => False))

def sm_implies_nExtendsWith_p3_and_nLeavesDown_p3_to_nBreak4Down_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → (¬ (match Center.window? (xs.take (i+5)) i (i+4) with | some z => (z.departureIndex? .down (xs.take (i+5))).isSome = true | none => False))

def sm_implies_nBreak5Down_p0_and_pExtRunGe5_p0_to_nLeavesDown_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? (xs.take (i+6)) i (i+5) with | some z => (z.departureIndex? .down (xs.take (i+6))).isSome = true | none => False)) ∧ ((5 ≤ extRun xs (i+0))) → (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_nBreak5Down_p0_and_pExtendsWith_p0_to_nLeavesDown_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? (xs.take (i+6)) i (i+5) with | some z => (z.departureIndex? .down (xs.take (i+6))).isSome = true | none => False)) ∧ ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_nContains2_p3_and_pBreak5Down_p0_to_nContains1_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? (xs.take (i+6)) i (i+5) with | some z => (z.departureIndex? .down (xs.take (i+6))).isSome = true | none => False)) → (¬ (match xs[i+3]?, xs[i+3+1]? with | some a, some b => a.range.contains b.range | _, _ => False))

end

public section

/-! ## 离开关系辅助引理 -/

theorem leavesUp_props {P : Type u} [LinearOrder P] (z : Zigzag P) {k : Nat}
    (hk : k + 4 ≤ z.val.items.length)
    (hlu : match Center.window? z.val.items k (k + 3), z.val.items[k + 3]? with
      | some c, some s => c.leavesUp s | _, _ => False) :
    (z.val.items[k + 1]'(by omega)).dir = .down ∧
    (z.val.items[k + 1]'(by omega)).range.hi < (z.val.items[k + 3]'(by omega)).range.lo := by
  have hgap := (sm_iff_pLeavesUp_p0_to_pGapUp2_p1_proved z k hk).mp (by
    cases hw : Center.window? z.val.items k (k + 3) <;>
      cases hs : z.val.items[k + 3]? <;> simp_all only)
  rw [List.getElem?_eq_getElem (by omega : k + 1 < z.val.items.length),
      List.getElem?_eq_getElem (by omega : k + 1 + 2 < z.val.items.length)] at hgap
  have hgap' : (z.val.items[k + 1]'(by omega)).range.hi < (z.val.items[k + 3]'(by omega)).range.lo := hgap
  have hdir : (z.val.items[k + 1]'(by omega)).dir = .down := by
    cases hd : (z.val.items[k + 1]'(by omega)).dir with
    | down => rfl
    | up =>
      have ⟨hd2, h12hi⟩ := (zigzag_adj z (j := k + 1) (by omega)).1 hd
      have ⟨_, h23lo⟩ := (zigzag_adj z (j := k + 2) (by omega)).2 hd2
      have hle : (z.val.items[k + 3]'(by omega)).range.lo ≤ (z.val.items[k + 1]'(by omega)).range.hi := by
        rw [← h23lo, h12hi]; exact (z.val.items[k + 2]'(by omega)).range.ordered
      exact False.elim (not_lt_of_ge hle hgap')
  exact ⟨hdir, hgap'⟩

theorem leavesDown_props {P : Type u} [LinearOrder P] (z : Zigzag P) {k : Nat}
    (hk : k + 4 ≤ z.val.items.length)
    (hld : match Center.window? z.val.items k (k + 3), z.val.items[k + 3]? with
      | some c, some s => c.leavesDown s | _, _ => False) :
    (z.val.items[k + 1]'(by omega)).dir = .up ∧
    (z.val.items[k + 3]'(by omega)).range.hi < (z.val.items[k + 1]'(by omega)).range.lo := by
  have hgap := (sm_iff_pLeavesDown_p0_to_pGapDown2_p1_proved z k hk).mp (by
    cases hw : Center.window? z.val.items k (k + 3) <;>
      cases hs : z.val.items[k + 3]? <;> simp_all only)
  rw [List.getElem?_eq_getElem (by omega : k + 1 < z.val.items.length),
      List.getElem?_eq_getElem (by omega : k + 1 + 2 < z.val.items.length)] at hgap
  have hgap' : (z.val.items[k + 3]'(by omega)).range.hi < (z.val.items[k + 1]'(by omega)).range.lo := hgap
  have hdir : (z.val.items[k + 1]'(by omega)).dir = .up := by
    cases hd : (z.val.items[k + 1]'(by omega)).dir with
    | up => rfl
    | down =>
      have ⟨hd2, h12lo⟩ := (zigzag_adj z (j := k + 1) (by omega)).2 hd
      have ⟨_, h23hi⟩ := (zigzag_adj z (j := k + 2) (by omega)).1 hd2
      have hle : (z.val.items[k + 1]'(by omega)).range.lo ≤ (z.val.items[k + 3]'(by omega)).range.hi := by
        rw [h12lo, ← h23hi]; exact (z.val.items[k + 2]'(by omega)).range.ordered
      exact False.elim (not_lt_of_ge hle hgap')
  exact ⟨hdir, hgap'⟩

theorem not_leavesDown_imp_le {P : Type u} [LinearOrder P] (z : Zigzag P) {k : Nat}
    (hk : k + 4 ≤ z.val.items.length)
    (hnld : ¬ (match Center.window? z.val.items k (k + 3), z.val.items[k + 3]? with
      | some c, some s => c.leavesDown s | _, _ => False)) :
    (z.val.items[k + 1]'(by omega)).range.lo ≤ (z.val.items[k + 3]'(by omega)).range.hi := by
  by_contra hlt
  have hgap : gapDown (z.val.items[k + 1]'(by omega)).range (z.val.items[k + 3]'(by omega)).range :=
    lt_of_not_ge hlt
  have hld := (sm_iff_pLeavesDown_p0_to_pGapDown2_p1_proved z k hk).mpr (by
    simp only [List.getElem?_eq_getElem (by omega : k + 1 < z.val.items.length),
      List.getElem?_eq_getElem (by omega : k + 1 + 2 < z.val.items.length)]
    exact hgap)
  exact hnld (by
    cases hw : Center.window? z.val.items k (k + 3) <;>
      cases hs : z.val.items[k + 3]? <;> simp_all only [Nat.add_zero])

/-! ## 离开与包含候选定理证明 -/

theorem sm_implies_pBreakW7Down_p0_to_nLeavesUp_p1_proved :
    sm_implies_pBreakW7Down_p0_to_nLeavesUp_p1 := by
  intro P _ z i hi
  dsimp only
  intro hb7 hlu1
  obtain ⟨hd2, h24⟩ := leavesUp_props z (k := i + 1) (by omega) hlu1
  have hd3 := ((zigzag_adj z (j := i + 2) (by omega)).2 hd2).1
  have hd4 := ((zigzag_adj z (j := i + 3) (by omega)).1 hd3).1
  have hd5 := ((zigzag_adj z (j := i + 4) (by omega)).2 hd4).1
  have hd6 := ((zigzag_adj z (j := i + 5) (by omega)).1 hd5).1
  obtain ⟨c0, hc0, hcases⟩ := (breakW7Down_iff z hi).mp hb7
  rcases hcases with ⟨_, hd4', _⟩ | ⟨_, he4, _, _⟩ | ⟨_, _, _, hd6', _⟩
  · rw [hd4] at hd4'; cases hd4'
  · have hpc0 := zigzag_window3_props z (by omega) hc0
    have hsc2 := (Chan.Proofs.CenterBasics.seed_contains_core c0).2.2
    rw [hpc0.2.2.1] at hsc2
    have hov4 := (Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi _ _).mp he4
    have hle : (z.val.items[i + 4]'(by omega)).range.lo ≤ (z.val.items[i + 2]'(by omega)).range.hi :=
      le_trans hov4.2 hsc2.2
    exact not_lt_of_ge hle h24
  · rw [hd6] at hd6'; cases hd6'

theorem sm_implies_pBreakW7Down_p0_to_nLeavesUp_p2_proved :
    sm_implies_pBreakW7Down_p0_to_nLeavesUp_p2 := by
  intro P _ z i hi
  dsimp only
  intro hb7 hlu2
  obtain ⟨hd3, h35⟩ := leavesUp_props z (k := i + 2) (by omega) hlu2
  have ⟨hd4, _⟩ := (zigzag_adj z (j := i + 3) (by omega)).2 hd3
  have ⟨hd5, h45hi⟩ := (zigzag_adj z (j := i + 4) (by omega)).1 hd4
  have hd2 : (z.val.items[i + 2]'(by omega)).dir = .up := by
    cases hd : (z.val.items[i + 2]'(by omega)).dir with
    | up => rfl
    | down => have h := ((zigzag_adj z (j := i + 2) (by omega)).2 hd).1; rw [h] at hd3; cases hd3
  have h23hi := ((zigzag_adj z (j := i + 2) (by omega)).1 hd2).2
  obtain ⟨c0, hc0, hcases⟩ := (breakW7Down_iff z hi).mp hb7
  rcases hcases with ⟨he3, _, hlv4⟩ | ⟨_, _, hd5', _⟩ | ⟨_, _, he5, _, _⟩
  · have hov3 := (Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi _ _).mp he3
    have hle : (z.val.items[i + 5]'(by omega)).range.lo ≤ (z.val.items[i + 3]'(by omega)).range.hi :=
      le_trans (z.val.items[i + 5]'(by omega)).range.ordered
        (by rw [← h45hi]; exact le_trans (le_of_lt hlv4) hov3.1)
    exact not_lt_of_ge hle h35
  · rw [hd5] at hd5'; cases hd5'
  · have hpc0 := zigzag_window3_props z (by omega) hc0
    have hsc2 := (Chan.Proofs.CenterBasics.seed_contains_core c0).2.2
    rw [hpc0.2.2.1] at hsc2
    have hov5 := (Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi _ _).mp he5
    have hle : (z.val.items[i + 5]'(by omega)).range.lo ≤ (z.val.items[i + 3]'(by omega)).range.hi := by
      rw [← h23hi]; exact le_trans hov5.2 hsc2.2
    exact not_lt_of_ge hle h35

theorem sm_implies_pBreakW7Down_p0_to_nLeavesUp_p3_proved :
    sm_implies_pBreakW7Down_p0_to_nLeavesUp_p3 := by
  intro P _ z i hi
  dsimp only
  intro hb7 hlu3
  obtain ⟨hd4, h46⟩ := leavesUp_props z (k := i + 3) (by omega) hlu3
  have ⟨hd5, _⟩ := (zigzag_adj z (j := i + 4) (by omega)).2 hd4
  have ⟨hd6, h56hi⟩ := (zigzag_adj z (j := i + 5) (by omega)).1 hd5
  obtain ⟨c0, _, hcases⟩ := (breakW7Down_iff z hi).mp hb7
  rcases hcases with ⟨_, hd4', _⟩ | ⟨_, he4, _, hlv5⟩ | ⟨_, _, _, hd6', _⟩
  · rw [hd4] at hd4'; cases hd4'
  · have hov4 := (Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi _ _).mp he4
    have hle : (z.val.items[i + 6]'(by omega)).range.lo ≤ (z.val.items[i + 4]'(by omega)).range.hi :=
      le_trans (z.val.items[i + 6]'(by omega)).range.ordered
        (by rw [← h56hi]; exact le_trans (le_of_lt hlv5) hov4.1)
    exact not_lt_of_ge hle h46
  · rw [hd6] at hd6'; cases hd6'

theorem sm_implies_nContains1_p3_to_nBreak4Down_p0_proved :
    sm_implies_nContains1_p3_to_nBreak4Down_p0 := by
  intro P _ z i hi
  dsimp only
  intro hncont hb4
  rw [List.getElem?_eq_getElem (by omega : i + 3 < z.val.items.length),
      List.getElem?_eq_getElem (by omega : i + 3 + 1 < z.val.items.length)] at hncont
  obtain ⟨c0, _, he3, hd4, hlv4⟩ := (break4Down_iff z hi).mp hb4
  have h34 := zigzag_adj z (j := i + 3) (by omega)
  have hd3 : (z.val.items[i + 3]'(by omega)).dir = .down := by
    cases hd : (z.val.items[i + 3]'(by omega)).dir with
    | down => rfl
    | up => have h := (h34.1 hd).1; rw [h] at hd4; cases hd4
  have h34lo := (h34.2 hd3).2
  have hov3 := (Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi _ _).mp he3
  exact hncont ⟨le_of_eq h34lo, le_trans (le_of_lt hlv4) hov3.1⟩

theorem sm_implies_nBreak4Down_p0_and_nGapDown2_p0_to_nLeavesDown_p1_proved :
    sm_implies_nBreak4Down_p0_and_nGapDown2_p0_to_nLeavesDown_p1 := by
  intro P _ z i hi
  dsimp only
  simp only [Nat.add_zero]
  rintro ⟨hnb4, hngap0⟩ hld1
  rw [List.getElem?_eq_getElem (by omega : i < z.val.items.length),
      List.getElem?_eq_getElem (by omega : i + 2 < z.val.items.length)] at hngap0
  obtain ⟨hd2, h42⟩ := leavesDown_props z (k := i + 1) hi hld1
  have ⟨hd3, h23hi⟩ := (zigzag_adj z (j := i + 2) (by omega)).1 hd2
  have ⟨hd4, h34lo⟩ := (zigzag_adj z (j := i + 3) (by omega)).2 hd3
  have hd1 : (z.val.items[i + 1]'(by omega)).dir = .down := by
    cases hd : (z.val.items[i + 1]'(by omega)).dir with
    | down => rfl
    | up => have h := ((zigzag_adj z (j := i + 1) (by omega)).1 hd).1; rw [h] at hd2; cases hd2
  have h12lo := ((zigzag_adj z (j := i + 1) (by omega)).2 hd1).2
  have hd0 : (z.val.items[i]'(by omega)).dir = .up := by
    cases hd : (z.val.items[i]'(by omega)).dir with
    | up => rfl
    | down => have h := ((zigzag_adj z (j := i) (by omega)).2 hd).1; rw [h] at hd1; cases hd1
  have h01hi := ((zigzag_adj z (j := i) (by omega)).1 hd0).2
  have hov02 : overlaps (z.val.items[i]'(by omega)).range (z.val.items[i + 2]'(by omega)).range :=
    (Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi _ _).mpr
      ⟨not_lt.mp hngap0, by rw [← h12lo, h01hi]; exact (z.val.items[i + 1]'(by omega)).range.ordered⟩
  have hseed0 := (zigzag_canSeed_iff_overlaps z (by omega)).mpr hov02
  obtain ⟨c0, hc0⟩ := Option.isSome_iff_exists.mp
    ((Chan.Proofs.CenterBasics.canSeedCenter_iff_window3 z.val.items i).mp hseed0)
  have hpc0 := zigzag_window3_props z (by omega) hc0
  have hlv4 : c0.leavesDown (z.val.items[i + 4]'(by omega)) := by
    dsimp only [Center.leavesDown, strictBelow]
    rw [hpc0.2.2.2.2.1]
    exact lt_of_lt_of_le h42 (le_max_right _ _)
  have he3 : c0.extendsWith (z.val.items[i + 3]'(by omega)) := by
    dsimp only [Center.extendsWith]
    rw [Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi]
    refine ⟨le_trans c0.core.ordered (by rw [hpc0.2.2.2.2.2.1, ← h23hi]; exact min_le_right _ _), ?_⟩
    rw [h34lo]
    exact le_trans (z.val.items[i + 4]'(by omega)).range.ordered (le_trans (le_of_lt hlv4) c0.core.ordered)
  exact hnb4 ((break4Down_iff z hi).mpr ⟨c0, hc0, he3, hd4, hlv4⟩)

theorem sm_implies_nExtendsWith_p1_and_nLeavesDown_p1_to_nBreak4Down_p0_proved :
    sm_implies_nExtendsWith_p1_and_nLeavesDown_p1_to_nBreak4Down_p0 := by
  intro P _ z i hi
  dsimp only
  rintro ⟨hnext1, hnld1⟩ hb4
  obtain ⟨c0, hc0, he3, hd4, _⟩ := (break4Down_iff z hi).mp hb4
  have hseed1 : Center.CanSeedCenter z.val.items (i + 1) = true := by
    by_contra hns1
    exact sm_implies_nSeed_p1_to_nExtendsWith_p0_proved z i (by omega) hns1
      (by simp only [Nat.add_zero, hc0, List.getElem?_eq_getElem (by omega : i + 3 < z.val.items.length)]; exact he3)
  obtain ⟨c1, hc1⟩ := Option.isSome_iff_exists.mp
    ((Chan.Proofs.CenterBasics.canSeedCenter_iff_window3 z.val.items (i + 1)).mp hseed1)
  rw [hc1, List.getElem?_eq_getElem (by omega : i + 1 + 3 < z.val.items.length)] at hnext1 hnld1
  have hlu1 : c1.leavesUp (z.val.items[i + 1 + 3]'(by omega)) := by
    rcases (Chan.Proofs.CenterBasics.not_extendsWith_iff c1 _).mp hnext1 with hu | hd
    · exact hu
    · exact False.elim (hnld1 hd)
  obtain ⟨hd2, _⟩ := leavesUp_props z (k := i + 1) hi
    (by rw [hc1, List.getElem?_eq_getElem (by omega : i + 1 + 3 < z.val.items.length)]; exact hlu1)
  have hd3 := ((zigzag_adj z (j := i + 2) (by omega)).2 hd2).1
  have hd4' := ((zigzag_adj z (j := i + 3) (by omega)).1 hd3).1
  rw [hd4'] at hd4; cases hd4

theorem sm_implies_nExtendsWith_p2_and_nLeavesDown_p1_to_nBreak4Down_p0_proved :
    sm_implies_nExtendsWith_p2_and_nLeavesDown_p1_to_nBreak4Down_p0 := by
  intro P _ z i hi
  dsimp only
  rintro ⟨hnext2, hnld1⟩ hb4
  obtain ⟨c0, hc0, _, hd4, hlv4⟩ := (break4Down_iff z (by omega)).mp hb4
  have h24le : (z.val.items[i + 2]'(by omega)).range.lo ≤ (z.val.items[i + 4]'(by omega)).range.hi :=
    not_leavesDown_imp_le z (k := i + 1) (by omega) hnld1
  have h34 := zigzag_adj z (j := i + 3) (by omega)
  have h23 := zigzag_adj z (j := i + 2) (by omega)
  have h45 := zigzag_adj z (j := i + 4) (by omega)
  have hd3 : (z.val.items[i + 3]'(by omega)).dir = .down := by
    cases hd : (z.val.items[i + 3]'(by omega)).dir with
    | down => rfl
    | up => have h := (h34.1 hd).1; rw [h] at hd4; cases hd4
  have h34lo := (h34.2 hd3).2
  have hd2 : (z.val.items[i + 2]'(by omega)).dir = .up := by
    cases hd : (z.val.items[i + 2]'(by omega)).dir with
    | up => rfl
    | down => have h := (h23.2 hd).1; rw [h] at hd3; cases hd3
  have h23hi := (h23.1 hd2).2
  have h45hi := (h45.1 hd4).2
  have hov24 : overlaps (z.val.items[i + 2]'(by omega)).range (z.val.items[i + 4]'(by omega)).range :=
    (Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi _ _).mpr
      ⟨h24le, by rw [← h34lo, h23hi]; exact (z.val.items[i + 3]'(by omega)).range.ordered⟩
  have hseed2 := (zigzag_canSeed_iff_overlaps z (j := i + 2) (by omega)).mpr hov24
  obtain ⟨c2, hc2⟩ := Option.isSome_iff_exists.mp
    ((Chan.Proofs.CenterBasics.canSeedCenter_iff_window3 z.val.items (i + 2)).mp hseed2)
  have hpc2 := zigzag_window3_props z (j := i + 2) (by omega) hc2
  have hpc0 := zigzag_window3_props z (by omega) hc0
  have hsc2 := (Chan.Proofs.CenterBasics.seed_contains_core c0).2.2
  rw [hpc0.2.2.1] at hsc2
  have h4hi_le_2hi : (z.val.items[i + 4]'(by omega)).range.hi ≤ (z.val.items[i + 2]'(by omega)).range.hi :=
    le_trans (le_of_lt hlv4) (le_trans c0.core.ordered hsc2.2)
  have hc2hi : c2.core.hi = (z.val.items[i + 4]'(by omega)).range.hi := by
    rw [hpc2.2.2.2.2.2.1, min_eq_right h4hi_le_2hi]
  rw [hc2, List.getElem?_eq_getElem (by omega : i + 2 + 3 < z.val.items.length)] at hnext2
  apply hnext2
  dsimp only [Center.extendsWith]
  rw [Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi]
  refine ⟨by rw [← h45hi, ← hc2hi]; exact c2.core.ordered,
    by rw [hc2hi, h45hi]; exact (z.val.items[i + 5]'(by omega)).range.ordered⟩

theorem sm_implies_nExtendsWith_p2_and_nLeavesDown_p2_to_nBreak5Down_p0_proved :
    sm_implies_nExtendsWith_p2_and_nLeavesDown_p2_to_nBreak5Down_p0 := by
  intro P _ z i hi
  dsimp only
  rintro ⟨hnext2, hnld2⟩ hb5
  obtain ⟨c0, hc0, _, he4, hd5, _⟩ := (break5Down_iff z hi).mp hb5
  have hpc0 := zigzag_window3_props z (by omega) hc0
  have hsc2 := (Chan.Proofs.CenterBasics.seed_contains_core c0).2.2
  rw [hpc0.2.2.1] at hsc2
  obtain ⟨p, hpc0m, hp4⟩ := (Chan.Proofs.OrderIntervals.overlaps_iff_exists_common _ _).mp he4
  have hov24 : overlaps (z.val.items[i + 2]'(by omega)).range (z.val.items[i + 4]'(by omega)).range :=
    (Chan.Proofs.OrderIntervals.overlaps_iff_exists_common _ _).mpr
      ⟨p, ⟨le_trans hsc2.1 hpc0m.1, le_trans hpc0m.2 hsc2.2⟩, hp4⟩
  have hseed2 := (zigzag_canSeed_iff_overlaps z (j := i + 2) (by omega)).mpr hov24
  obtain ⟨c2, hc2⟩ := Option.isSome_iff_exists.mp
    ((Chan.Proofs.CenterBasics.canSeedCenter_iff_window3 z.val.items (i + 2)).mp hseed2)
  rw [hc2, List.getElem?_eq_getElem (by omega : i + 2 + 3 < z.val.items.length)] at hnext2 hnld2
  have hlu2 : c2.leavesUp (z.val.items[i + 2 + 3]'(by omega)) := by
    rcases (Chan.Proofs.CenterBasics.not_extendsWith_iff c2 _).mp hnext2 with hu | hd
    · exact hu
    · exact False.elim (hnld2 hd)
  obtain ⟨hd3, _⟩ := leavesUp_props z (k := i + 2) hi
    (by rw [hc2, List.getElem?_eq_getElem (by omega : i + 2 + 3 < z.val.items.length)]; exact hlu2)
  have hd4 := ((zigzag_adj z (j := i + 3) (by omega)).2 hd3).1
  have hd5' := ((zigzag_adj z (j := i + 4) (by omega)).1 hd4).1
  rw [hd5'] at hd5; cases hd5

theorem sm_implies_nExtendsWith_p1_and_nLeavesDown_p0_to_nLeavesDown_p2_proved :
    sm_implies_nExtendsWith_p1_and_nLeavesDown_p0_to_nLeavesDown_p2 := by
  intro P _ z i hi
  dsimp only
  simp only [Nat.add_zero]
  rintro ⟨hnext1, hnld0⟩ hld2
  obtain ⟨hd3, h53⟩ := leavesDown_props z (k := i + 2) hi hld2
  have h13le : (z.val.items[i + 1]'(by omega)).range.lo ≤ (z.val.items[i + 3]'(by omega)).range.hi :=
    not_leavesDown_imp_le z (k := i) (by omega) hnld0
  have ⟨hd4, h34hi⟩ := (zigzag_adj z (j := i + 3) (by omega)).1 hd3
  have ⟨_, h45lo⟩ := (zigzag_adj z (j := i + 4) (by omega)).2 hd4
  have hd2 : (z.val.items[i + 2]'(by omega)).dir = .down := by
    cases hd : (z.val.items[i + 2]'(by omega)).dir with
    | down => rfl
    | up => have h := ((zigzag_adj z (j := i + 2) (by omega)).1 hd).1; rw [h] at hd3; cases hd3
  have h23lo := ((zigzag_adj z (j := i + 2) (by omega)).2 hd2).2
  have hd1 : (z.val.items[i + 1]'(by omega)).dir = .up := by
    cases hd : (z.val.items[i + 1]'(by omega)).dir with
    | up => rfl
    | down => have h := ((zigzag_adj z (j := i + 1) (by omega)).2 hd).1; rw [h] at hd2; cases hd2
  have h12hi := ((zigzag_adj z (j := i + 1) (by omega)).1 hd1).2
  have hov13 : overlaps (z.val.items[i + 1]'(by omega)).range (z.val.items[i + 3]'(by omega)).range :=
    (Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi _ _).mpr
      ⟨h13le, by rw [← h23lo, h12hi]; exact (z.val.items[i + 2]'(by omega)).range.ordered⟩
  have hseed1 := (zigzag_canSeed_iff_overlaps z (j := i + 1) (by omega)).mpr hov13
  obtain ⟨c1, hc1⟩ := Option.isSome_iff_exists.mp
    ((Chan.Proofs.CenterBasics.canSeedCenter_iff_window3 z.val.items (i + 1)).mp hseed1)
  have hpc1 := zigzag_window3_props z (j := i + 1) (by omega) hc1
  rw [hc1, List.getElem?_eq_getElem (by omega : i + 1 + 3 < z.val.items.length)] at hnext1
  apply hnext1
  dsimp only [Center.extendsWith]
  rw [Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi]
  refine ⟨le_trans c1.core.ordered (by rw [hpc1.2.2.2.2.2.1, ← h34hi]; exact min_le_right _ _), ?_⟩
  rw [h45lo]
  exact le_trans (z.val.items[i + 5]'(by omega)).range.ordered
    (le_trans (le_of_lt h53) (le_trans (by rw [hpc1.2.2.2.2.1]; exact le_max_right _ _) c1.core.ordered))

theorem sm_implies_nExtendsWith_p3_and_nLeavesDown_p2_to_nBreak5Down_p0_proved :
    sm_implies_nExtendsWith_p3_and_nLeavesDown_p2_to_nBreak5Down_p0 := by
  intro P _ z i hi
  dsimp only
  rintro ⟨hnext3, hnld2⟩ hb5
  obtain ⟨c0, _, he3, _, hd5, hlv5⟩ := (break5Down_iff z (by omega)).mp hb5
  have h35le : (z.val.items[i + 3]'(by omega)).range.lo ≤ (z.val.items[i + 5]'(by omega)).range.hi :=
    not_leavesDown_imp_le z (k := i + 2) (by omega) hnld2
  have h45 := zigzag_adj z (j := i + 4) (by omega)
  have h34 := zigzag_adj z (j := i + 3) (by omega)
  have h56 := zigzag_adj z (j := i + 5) (by omega)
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
  have h56hi := (h56.1 hd5).2
  have hov35 : overlaps (z.val.items[i + 3]'(by omega)).range (z.val.items[i + 5]'(by omega)).range :=
    (Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi _ _).mpr
      ⟨h35le, by rw [← h45lo, h34hi]; exact (z.val.items[i + 4]'(by omega)).range.ordered⟩
  have hseed3 := (zigzag_canSeed_iff_overlaps z (j := i + 3) (by omega)).mpr hov35
  obtain ⟨c3, hc3⟩ := Option.isSome_iff_exists.mp
    ((Chan.Proofs.CenterBasics.canSeedCenter_iff_window3 z.val.items (i + 3)).mp hseed3)
  have hpc3 := zigzag_window3_props z (j := i + 3) (by omega) hc3
  have hov3 := (Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi _ _).mp he3
  have h5hi_le_3hi : (z.val.items[i + 5]'(by omega)).range.hi ≤ (z.val.items[i + 3]'(by omega)).range.hi :=
    le_trans (le_of_lt hlv5) hov3.1
  have hc3hi : c3.core.hi = (z.val.items[i + 5]'(by omega)).range.hi := by
    rw [hpc3.2.2.2.2.2.1, min_eq_right h5hi_le_3hi]
  rw [hc3, List.getElem?_eq_getElem (by omega : i + 3 + 3 < z.val.items.length)] at hnext3
  apply hnext3
  dsimp only [Center.extendsWith]
  rw [Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi]
  refine ⟨by rw [← h56hi, ← hc3hi]; exact c3.core.ordered,
    by rw [hc3hi, h56hi]; exact (z.val.items[i + 6]'(by omega)).range.ordered⟩

theorem sm_implies_nExtendsWith_p3_and_nLeavesDown_p3_to_nBreak4Down_p0_proved :
    sm_implies_nExtendsWith_p3_and_nLeavesDown_p3_to_nBreak4Down_p0 := by
  intro P _ z i hi
  dsimp only
  rintro ⟨hnext3, hnld3⟩ hb4
  have hseed3 := break4Down_imp_seed3 z (by omega) hb4
  obtain ⟨c3, hc3⟩ := Option.isSome_iff_exists.mp
    ((Chan.Proofs.CenterBasics.canSeedCenter_iff_window3 z.val.items (i + 3)).mp hseed3)
  rw [hc3, List.getElem?_eq_getElem (by omega : i + 3 + 3 < z.val.items.length)] at hnext3 hnld3
  have hlu3 : c3.leavesUp (z.val.items[i + 3 + 3]'(by omega)) := by
    rcases (Chan.Proofs.CenterBasics.not_extendsWith_iff c3 _).mp hnext3 with hu | hd
    · exact hu
    · exact False.elim (hnld3 hd)
  have hb7 : match Center.window? (z.val.items.take (i + 7)) i (i + extRun (z.val.items.take (i + 7)) i) with
      | some c => (c.departureIndex? .down (z.val.items.take (i + 7))).isSome = true
      | none => False := by
    by_contra hnb7
    exact sm_implies_nBreakW7Down_p0_to_nBreak4Down_p0_proved z i hi hnb7 hb4
  exact sm_implies_pBreakW7Down_p0_to_nLeavesUp_p3_proved z i hi hb7
    (by rw [hc3, List.getElem?_eq_getElem (by omega : i + 3 + 3 < z.val.items.length)]; exact hlu3)

theorem sm_implies_nBreak5Down_p0_and_pExtendsWith_p0_to_nLeavesDown_p2_proved :
    sm_implies_nBreak5Down_p0_and_pExtendsWith_p0_to_nLeavesDown_p2 := by
  intro P _ z i hi
  dsimp only
  simp only [Nat.add_zero]
  rintro ⟨hnb5, hext0⟩ hld2
  cases hc0 : Center.window? z.val.items i (i + 3) with
  | none => rw [hc0] at hext0; exact hext0
  | some c0 =>
    rw [hc0, List.getElem?_eq_getElem (by omega : i + 3 < z.val.items.length)] at hext0
    obtain ⟨hd3, h53⟩ := leavesDown_props z (k := i + 2) hi hld2
    have ⟨hd4, h34hi⟩ := (zigzag_adj z (j := i + 3) (by omega)).1 hd3
    have ⟨hd5, h45lo⟩ := (zigzag_adj z (j := i + 4) (by omega)).2 hd4
    have hd2 : (z.val.items[i + 2]'(by omega)).dir = .down := by
      cases hd : (z.val.items[i + 2]'(by omega)).dir with
      | down => rfl
      | up => have h := ((zigzag_adj z (j := i + 2) (by omega)).1 hd).1; rw [h] at hd3; cases hd3
    have h23lo := ((zigzag_adj z (j := i + 2) (by omega)).2 hd2).2
    have hpc0 := zigzag_window3_props z (by omega) hc0
    have hlv5 : c0.leavesDown (z.val.items[i + 5]'(by omega)) := by
      dsimp only [Center.leavesDown, strictBelow]
      rw [hpc0.2.2.2.2.1, h23lo]
      exact lt_of_lt_of_le h53 (le_max_right _ _)
    have hov3 := (Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi _ _).mp hext0
    have he4 : c0.extendsWith (z.val.items[i + 4]'(by omega)) := by
      dsimp only [Center.extendsWith]
      rw [Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi]
      exact ⟨by rw [← h34hi]; exact hov3.1,
        by rw [h45lo]; exact le_trans (z.val.items[i + 5]'(by omega)).range.ordered (le_trans (le_of_lt hlv5) c0.core.ordered)⟩
    exact hnb5 ((break5Down_iff z hi).mpr ⟨c0, hc0, hext0, he4, hd5, hlv5⟩)

theorem sm_implies_nBreak5Down_p0_and_pExtRunGe5_p0_to_nLeavesDown_p2_proved :
    sm_implies_nBreak5Down_p0_and_pExtRunGe5_p0_to_nLeavesDown_p2 := by
  intro P _ z i hi
  dsimp only
  rintro ⟨hnb5, h5⟩ hld2
  have hext0 : match Center.window? z.val.items (i + 0) (i + 0 + 3), z.val.items[i + 0 + 3]? with
      | some c, some s => c.extendsWith s | _, _ => False :=
    (sm_iff_pExtendsWith_p0_to_pExtRunGe4_p0_proved z i (by omega)).mpr (by omega)
  exact sm_implies_nBreak5Down_p0_and_pExtendsWith_p0_to_nLeavesDown_p2_proved z i hi ⟨hnb5, hext0⟩ hld2

theorem sm_implies_nContains2_p3_and_pBreak5Down_p0_to_nContains1_p3_proved :
    sm_implies_nContains2_p3_and_pBreak5Down_p0_to_nContains1_p3 := by
  intro P _ z i hi
  dsimp only
  rintro ⟨hncont35, hb5⟩ hcont34
  rw [List.getElem?_eq_getElem (by omega : i + 3 < z.val.items.length),
      List.getElem?_eq_getElem (by omega : i + 3 + 2 < z.val.items.length)] at hncont35
  rw [List.getElem?_eq_getElem (by omega : i + 3 < z.val.items.length),
      List.getElem?_eq_getElem (by omega : i + 3 + 1 < z.val.items.length)] at hcont34
  obtain ⟨c0, _, he3, _, hd5, hlv5⟩ := (break5Down_iff z hi).mp hb5
  have h45 := zigzag_adj z (j := i + 4) (by omega)
  have hd4 : (z.val.items[i + 4]'(by omega)).dir = .down := by
    cases hd : (z.val.items[i + 4]'(by omega)).dir with
    | down => rfl
    | up => have h := (h45.1 hd).1; rw [h] at hd5; cases hd5
  have h45lo := (h45.2 hd4).2
  have hov3 := (Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi _ _).mp he3
  exact hncont35 ⟨by rw [← h45lo]; exact hcont34.1, le_trans (le_of_lt hlv5) hov3.1⟩

end

end ChanLab.Mined2634b
