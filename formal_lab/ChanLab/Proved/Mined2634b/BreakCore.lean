module

public import Chan.Defs.Alt.Zigzag
public import Chan.Defs.Center.Center
public import Chan.Defs.Level.Rule
import Chan.Proofs.CanonicalTowerBase
import Chan.Proofs.CenterBasics
import Chan.Proofs.CleanSplitBase
import Chan.Proofs.OrderIntervals
import ChanLab.Proved.Mined2634.Seeding
import ChanLab.Proved.Mined2634.Extension

namespace ChanLab.Mined2634b

open Chan.Defs Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Level
open ChanLab.Mined2634

universe u

@[expose] public section

def sm_implies_nExtendsWith_p0_to_nBreakW7Down_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match Center.window? (xs.take (i+7)) i (i + extRun (xs.take (i+7)) i) with | some z => (z.departureIndex? .down (xs.take (i+7))).isSome = true | none => False))

def sm_implies_pBreakW7Down_p0_to_nBreakW7Up_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? (xs.take (i+7)) i (i + extRun (xs.take (i+7)) i) with | some z => (z.departureIndex? .down (xs.take (i+7))).isSome = true | none => False)) → (¬ (match Center.window? (xs.take (i+7)) i (i + extRun (xs.take (i+7)) i) with | some z => (z.departureIndex? .up (xs.take (i+7))).isSome = true | none => False))

def sm_implies_pBreakW7Down_p0_to_nExtRunGe7_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? (xs.take (i+7)) i (i + extRun (xs.take (i+7)) i) with | some z => (z.departureIndex? .down (xs.take (i+7))).isSome = true | none => False)) → (¬ (7 ≤ extRun xs (i+0)))

def sm_implies_nExtendsWith_p0_to_nBreak4Down_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match Center.window? (xs.take (i+5)) i (i+4) with | some z => (z.departureIndex? .down (xs.take (i+5))).isSome = true | none => False))

def sm_implies_nUp_p0_to_nBreak4Down_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+0]? with | some s => s.dir = .up | none => False)) → (¬ (match Center.window? (xs.take (i+5)) i (i+4) with | some z => (z.departureIndex? .down (xs.take (i+5))).isSome = true | none => False))

def sm_implies_pBreak4Down_p0_to_nExtRunGe5_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? (xs.take (i+5)) i (i+4) with | some z => (z.departureIndex? .down (xs.take (i+5))).isSome = true | none => False)) → (¬ (5 ≤ extRun xs (i+0)))

def sm_implies_pBreak4Down_p0_to_nBreak5Down_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? (xs.take (i+5)) i (i+4) with | some z => (z.departureIndex? .down (xs.take (i+5))).isSome = true | none => False)) → (¬ (match Center.window? (xs.take (i+6)) i (i+5) with | some z => (z.departureIndex? .down (xs.take (i+6))).isSome = true | none => False))

def sm_implies_pBreak4Down_p0_to_nBreak5Up_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? (xs.take (i+5)) i (i+4) with | some z => (z.departureIndex? .down (xs.take (i+5))).isSome = true | none => False)) → (¬ (match Center.window? (xs.take (i+6)) i (i+5) with | some z => (z.departureIndex? .up (xs.take (i+6))).isSome = true | none => False))

def sm_implies_nExtRunGe5_p0_to_nBreak5Down_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (5 ≤ extRun xs (i+0))) → (¬ (match Center.window? (xs.take (i+6)) i (i+5) with | some z => (z.departureIndex? .down (xs.take (i+6))).isSome = true | none => False))

def sm_implies_nUp_p0_to_nBreak5Up_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+0]? with | some s => s.dir = .up | none => False)) → (¬ (match Center.window? (xs.take (i+6)) i (i+5) with | some z => (z.departureIndex? .up (xs.take (i+6))).isSome = true | none => False))

def sm_implies_nBreakW7Down_p0_to_nBreak4Down_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? (xs.take (i+7)) i (i + extRun (xs.take (i+7)) i) with | some z => (z.departureIndex? .down (xs.take (i+7))).isSome = true | none => False)) → (¬ (match Center.window? (xs.take (i+5)) i (i+4) with | some z => (z.departureIndex? .down (xs.take (i+5))).isSome = true | none => False))

def sm_implies_nBreakW7Down_p0_to_nBreak5Down_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? (xs.take (i+7)) i (i + extRun (xs.take (i+7)) i) with | some z => (z.departureIndex? .down (xs.take (i+7))).isSome = true | none => False)) → (¬ (match Center.window? (xs.take (i+6)) i (i+5) with | some z => (z.departureIndex? .down (xs.take (i+6))).isSome = true | none => False))

def sm_implies_nBreak5Down_p0_and_nUp_p0_to_nBreakW7Down_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? (xs.take (i+6)) i (i+5) with | some z => (z.departureIndex? .down (xs.take (i+6))).isSome = true | none => False)) ∧ (¬ (match xs[i+0]? with | some s => s.dir = .up | none => False)) → (¬ (match Center.window? (xs.take (i+7)) i (i + extRun (xs.take (i+7)) i) with | some z => (z.departureIndex? .down (xs.take (i+7))).isSome = true | none => False))

def sm_implies_nBreak4Down_p0_and_nExtRunGe5_p0_to_nBreakW7Down_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? (xs.take (i+5)) i (i+4) with | some z => (z.departureIndex? .down (xs.take (i+5))).isSome = true | none => False)) ∧ (¬ (5 ≤ extRun xs (i+0))) → (¬ (match Center.window? (xs.take (i+7)) i (i + extRun (xs.take (i+7)) i) with | some z => (z.departureIndex? .down (xs.take (i+7))).isSome = true | none => False))

def sm_implies_nBreak5Down_p0_and_nSeed_p3_to_nBreakW7Down_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? (xs.take (i+6)) i (i+5) with | some z => (z.departureIndex? .down (xs.take (i+6))).isSome = true | none => False)) ∧ (¬ (Center.CanSeedCenter xs (i+3) = true)) → (¬ (match Center.window? (xs.take (i+7)) i (i + extRun (xs.take (i+7)) i) with | some z => (z.departureIndex? .down (xs.take (i+7))).isSome = true | none => False))

end

public section

/-! ## 共享辅助引理 -/

theorem window?_take_eq {P : Type u} [LinearOrder P] (xs : List (Seg P)) {i j m : Nat}
    (hjm : j ≤ m) (hm : m ≤ xs.length) :
    Center.window? (xs.take m) i j = Center.window? xs i j := by
  have hex : (xs.take m).extract i j = xs.extract i j := by
    apply List.ext_getElem
    · simp [List.extract]; omega
    · intro n hn _
      simp only [List.extract, List.length_take, List.length_drop] at hn
      simp only [List.extract, List.getElem_take, List.getElem_drop]
  unfold Center.window?
  have h1 : ¬ (j > (xs.take m).length) := by simp; omega
  have h2 : ¬ (j > xs.length) := by omega
  simp only [h1, h2, ↓reduceIte, hex]

theorem window?_core_eq_window3 {P : Type u} [LinearOrder P] {xs : List (Seg P)} {i j : Nat}
    {c c0 : Center P} (hc : Center.window? xs i j = some c)
    (hc0 : Center.window? xs i (i + 3) = some c0) :
    c.core = c0.core := by
  have hwf := Chan.Proofs.CanonicalTower.win_fields hc
  have hwf0 := Chan.Proofs.CanonicalTower.win_fields hc0
  have hlen := hwf.2.2
  have hge := hwf.2.1
  have hcov : c.a :: c.b :: c.c :: c.more = xs.extract i j := hwf.1.symm
  have hcov0 : c0.a :: c0.b :: c0.c :: c0.more = xs.extract i (i + 3) := hwf0.1.symm
  have h0 : c.a = c0.a := by
    have ha := congrArg (·[0]?) hcov
    have hb := congrArg (·[0]?) hcov0
    simp only [List.getElem?_cons_zero, List.extract, List.getElem?_take, List.getElem?_drop] at ha hb
    have hlt1 : 0 < j - i := by omega
    have hlt2 : 0 < i + 3 - i := by omega
    simp only [hlt1, hlt2, ↓reduceIte] at ha hb
    exact Option.some.inj (ha.trans hb.symm)
  have h1 : c.b = c0.b := by
    have ha := congrArg (·[1]?) hcov
    have hb := congrArg (·[1]?) hcov0
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, List.extract, List.getElem?_take, List.getElem?_drop] at ha hb
    have hlt1 : 1 < j - i := by omega
    have hlt2 : 1 < i + 3 - i := by omega
    simp only [hlt1, hlt2, ↓reduceIte] at ha hb
    exact Option.some.inj (ha.trans hb.symm)
  have h2 : c.c = c0.c := by
    have ha := congrArg (·[2]?) hcov
    have hb := congrArg (·[2]?) hcov0
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, List.extract, List.getElem?_take, List.getElem?_drop] at ha hb
    have hlt1 : 2 < j - i := by omega
    have hlt2 : 2 < i + 3 - i := by omega
    simp only [hlt1, hlt2, ↓reduceIte] at ha hb
    exact Option.some.inj (ha.trans hb.symm)
  exact Chan.Proofs.InterfaceLaws.bar_ext (by simp [Center.core, h0, h1, h2]) (by simp [Center.core, h0, h1, h2])

theorem window?_eq_some_of_extRun_le {P : Type u} [LinearOrder P] {xs : List (Seg P)}
    {i n : Nat} (hi : i + 3 + n ≤ xs.length) :
    (∃ c, Center.window? xs i (i + 3 + n) = some c) ↔
      ∃ c0, Center.window? xs i (i + 3) = some c0 ∧
        ∀ k (hk : k < n), overlaps c0.core (xs[i + 3 + k]'(by omega)).range := by
  induction n with
  | zero =>
    simp only [Nat.add_zero]
    constructor
    · rintro ⟨c, hc⟩; exact ⟨c, hc, fun k hk => by omega⟩
    · rintro ⟨c0, hc0, _⟩; exact ⟨c0, hc0⟩
  | succ m ih =>
    constructor
    · rintro ⟨c, hc⟩
      have hle : i + 3 + (m + 1) ≤ i + extRun xs i := Chan.Proofs.CleanSplit.window?_eq_some_of_extRun hc
      have hge : 3 + (m + 1) ≤ extRun xs i := by omega
      exact (extRun_ge_iff xs hi).mp hge
    · rintro ⟨c0, hc0, hall⟩
      have ⟨cm, hcm⟩ := (ih (by omega)).mpr ⟨c0, hc0, fun k hk => hall k (by omega)⟩
      have hcore : cm.core = c0.core := window?_core_eq_window3 hcm hc0
      have hs : xs[i + 3 + m]? = some (xs[i + 3 + m]'(by omega)) := List.getElem?_eq_getElem (by omega)
      have his := (Chan.Proofs.CenterBasics.window?_succ_isSome_iff hcm hs).mpr (by
        dsimp only [Center.extendsWith]; rw [hcore]; exact hall m (by omega))
      obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp his
      exact ⟨c', by simpa [Nat.add_assoc] using hc'⟩

theorem zigzag_not_thirdShapeAt_stop {P : Type u} [LinearOrder P] (z : Zigzag P)
    {i j m : Nat} {c : Center P} (hjm : j ≤ m) (hm : m ≤ z.val.items.length)
    (hc : Center.window? (z.val.items.take m) i j = some c) (d : Dir) :
    c.thirdShapeAt d (z.val.items.take m) c.stop = false := by
  have hex_take : (z.val.items.take m).extract i j = z.val.items.extract i j := by
    apply List.ext_getElem
    · simp [List.extract]; omega
    · intro n hn _
      simp only [List.extract, List.length_take, List.length_drop] at hn
      simp only [List.extract, List.getElem_take, List.getElem_drop]
  have hwf := Chan.Proofs.CanonicalTower.win_fields hc
  have hstart : c.start = i := (Chan.Proofs.CenterBasics.window?_cover hc).1
  have hstop : c.stop = j := by
    have hlen : c.cover.length = j - i := by
      rw [← hwf.1]; simp [List.extract]; omega
    simp only [Center.stop, hstart, hlen]; omega
  have hge3 : i + 3 ≤ j := hwf.2.1
  cases hsh : c.thirdShapeAt d (z.val.items.take m) c.stop with
  | false => rfl
  | true =>
    exfalso
    cases d with
    | down =>
      obtain ⟨_, leave, back, hlv, hbk, hpos, _, hbkdir, _⟩ :=
        (Chan.Proofs.CenterBasics.thirdShapeAt_down_iff c (z.val.items.take m) c.stop).mp hsh
      rcases hpos with h1 | ⟨_, hlvdown⟩
      · omega
      · rw [hstop] at hlv hbk
        have hlt1 : j < m := by
          have h := (List.getElem?_eq_some_iff.mp hlv).1; simp at h; omega
        have hlt2 : j + 1 < m := by
          have h := (List.getElem?_eq_some_iff.mp hbk).1; simp at h; omega
        have hlv_eq : leave = z.val.items[j]'(by omega) := by
          have h := List.getElem?_eq_some_iff.mp hlv
          simpa [List.getElem_take] using h.2.symm
        have hbk_eq : back = z.val.items[j + 1]'(by omega) := by
          have h := List.getElem?_eq_some_iff.mp hbk
          simpa [List.getElem_take] using h.2.symm
        subst hlv_eq; subst hbk_eq
        have hj_adj := zigzag_adj z (j := j) (by omega)
        have hjm1_adj := zigzag_adj z (j := j - 1) (by omega)
        have hlv_dir : (z.val.items[j]'(by omega)).dir = .down := by
          cases hd : (z.val.items[j]'(by omega)).dir with
          | down => rfl
          | up => have h := (hj_adj.1 hd).1; rw [h] at hbkdir; cases hbkdir
        have hprev_dir : (z.val.items[j - 1]'(by omega)).dir = .up := by
          cases hd : (z.val.items[j - 1]'(by omega)).dir with
          | up => rfl
          | down =>
            have h := (hjm1_adj.2 hd).1
            have hidx : j - 1 + 1 = j := by omega
            simp only [hidx] at h
            rw [h] at hlv_dir; cases hlv_dir
        have hhi_eq : (z.val.items[j - 1]'(by omega)).range.hi = (z.val.items[j]'(by omega)).range.hi := by
          have h := (hjm1_adj.1 hprev_dir).2
          have hidx : j - 1 + 1 = j := by omega
          simpa only [hidx] using h
        have hmem_prev : z.val.items[j - 1]'(by omega) ∈ c.cover := by
          rw [← hwf.1, hex_take]
          have hlen_ex : j - 1 - i < (z.val.items.extract i j).length := by simp [List.extract]; omega
          have heq : (z.val.items.extract i j)[j - 1 - i]'hlen_ex = z.val.items[j - 1]'(by omega) := by
            simp only [List.extract, List.getElem_take, List.getElem_drop]
            congr 1; omega
          rw [← heq]
          exact List.getElem_mem hlen_ex
        have hov := (Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi _ _).mp
          (Chan.Proofs.CenterBasics.cover_overlaps_core c _ hmem_prev)
        have hle : c.core.lo ≤ (z.val.items[j]'(by omega)).range.hi := by
          rw [← hhi_eq]; exact hov.1
        exact not_lt_of_ge hle hlvdown
    | up =>
      obtain ⟨_, leave, back, hlv, hbk, hpos, _, hbkdir, _⟩ :=
        (Chan.Proofs.CenterBasics.thirdShapeAt_up_iff c (z.val.items.take m) c.stop).mp hsh
      rcases hpos with h1 | ⟨_, hlvup⟩
      · omega
      · rw [hstop] at hlv hbk
        have hlt1 : j < m := by
          have h := (List.getElem?_eq_some_iff.mp hlv).1; simp at h; omega
        have hlt2 : j + 1 < m := by
          have h := (List.getElem?_eq_some_iff.mp hbk).1; simp at h; omega
        have hlv_eq : leave = z.val.items[j]'(by omega) := by
          have h := List.getElem?_eq_some_iff.mp hlv
          simpa [List.getElem_take] using h.2.symm
        have hbk_eq : back = z.val.items[j + 1]'(by omega) := by
          have h := List.getElem?_eq_some_iff.mp hbk
          simpa [List.getElem_take] using h.2.symm
        subst hlv_eq; subst hbk_eq
        have hj_adj := zigzag_adj z (j := j) (by omega)
        have hjm1_adj := zigzag_adj z (j := j - 1) (by omega)
        have hlv_dir : (z.val.items[j]'(by omega)).dir = .up := by
          cases hd : (z.val.items[j]'(by omega)).dir with
          | up => rfl
          | down => have h := (hj_adj.2 hd).1; rw [h] at hbkdir; cases hbkdir
        have hprev_dir : (z.val.items[j - 1]'(by omega)).dir = .down := by
          cases hd : (z.val.items[j - 1]'(by omega)).dir with
          | down => rfl
          | up =>
            have h := (hjm1_adj.1 hd).1
            have hidx : j - 1 + 1 = j := by omega
            simp only [hidx] at h
            rw [h] at hlv_dir; cases hlv_dir
        have hlo_eq : (z.val.items[j - 1]'(by omega)).range.lo = (z.val.items[j]'(by omega)).range.lo := by
          have h := (hjm1_adj.2 hprev_dir).2
          have hidx : j - 1 + 1 = j := by omega
          simpa only [hidx] using h
        have hmem_prev : z.val.items[j - 1]'(by omega) ∈ c.cover := by
          rw [← hwf.1, hex_take]
          have hlen_ex : j - 1 - i < (z.val.items.extract i j).length := by simp [List.extract]; omega
          have heq : (z.val.items.extract i j)[j - 1 - i]'hlen_ex = z.val.items[j - 1]'(by omega) := by
            simp only [List.extract, List.getElem_take, List.getElem_drop]
            congr 1; omega
          rw [← heq]
          exact List.getElem_mem hlen_ex
        have hov := (Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi _ _).mp
          (Chan.Proofs.CenterBasics.cover_overlaps_core c _ hmem_prev)
        have hle : (z.val.items[j]'(by omega)).range.lo ≤ c.core.hi := by
          rw [← hlo_eq]; exact hov.2
        exact not_lt_of_ge hle hlvup

theorem zigzag_departure_down_iff {P : Type u} [LinearOrder P] (z : Zigzag P)
    {i j m : Nat} {c : Center P} (hjm : j ≤ m) (hm : m ≤ z.val.items.length)
    (hc : Center.window? (z.val.items.take m) i j = some c) :
    (c.departureIndex? .down (z.val.items.take m)).isSome = true ↔
      i + 4 ≤ j ∧ j < m ∧
        ∃ hj : j < z.val.items.length,
          (z.val.items[j]'hj).dir = .up ∧ c.leavesDown (z.val.items[j]'hj) := by
  have hwf := Chan.Proofs.CanonicalTower.win_fields hc
  have hge3 : i + 3 ≤ j := hwf.2.1
  have hstart : c.start = i := (Chan.Proofs.CenterBasics.window?_cover hc).1
  have hstop : c.stop = j := by
    have hlen : c.cover.length = j - i := by rw [← hwf.1]; simp [List.extract]; omega
    simp only [Center.stop, hstart, hlen]; omega
  constructor
  · intro his
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp his
    have hta := (Chan.Proofs.CenterBasics.departureIndex?_eq_some_iff c .down _ k).mp hk
    have hge := Chan.Proofs.CenterBasics.thirdAt_imp_start_add_three_le hta
    have hsh := Chan.Proofs.CenterBasics.thirdAt_imp_thirdShapeAt hta
    rcases Chan.Proofs.CenterBasics.thirdShapeAt_position hsh with h1 | h2
    · have hk_eq : k = j - 1 := by omega
      subst hk_eq
      obtain ⟨_, leave, back, _, hbk, _, _, hbkdir, hlv⟩ :=
        (Chan.Proofs.CenterBasics.thirdShapeAt_down_iff c (z.val.items.take m) (j - 1)).mp hsh
      have hsucc : j - 1 + 1 = j := by omega
      rw [hsucc] at hbk
      have hlt : j < m := by have h := (List.getElem?_eq_some_iff.mp hbk).1; simp at h; omega
      have hbk_eq : back = z.val.items[j]'(by omega) := by
        have h := List.getElem?_eq_some_iff.mp hbk
        simpa [List.getElem_take] using h.2.symm
      subst hbk_eq
      exact ⟨by omega, hlt, by omega, hbkdir, hlv⟩
    · rw [h2] at hsh
      rw [zigzag_not_thirdShapeAt_stop z hjm hm hc .down] at hsh
      cases hsh
  · rintro ⟨hge4, hlt, hj, hdir, hlv⟩
    rw [Option.isSome_iff_exists]
    refine ⟨j - 1, (Chan.Proofs.CenterBasics.departureIndex?_eq_some_iff c .down _ (j - 1)).mpr ?_⟩
    rw [Chan.Proofs.CenterBasics.thirdAt_iff]
    refine ⟨by omega, ?_, Or.inl (by omega)⟩
    rw [Chan.Proofs.CenterBasics.thirdShapeAt_down_iff]
    have hsucc : j - 1 + 1 = j := by omega
    have hlv_idx : (z.val.items.take m)[j - 1]? = some (z.val.items[j - 1]'(by omega)) := by
      rw [List.getElem?_eq_getElem (by simp; omega)]; simp [List.getElem_take]
    have hbk_idx : (z.val.items.take m)[j - 1 + 1]? = some (z.val.items[j]'hj) := by
      rw [hsucc, List.getElem?_eq_getElem (by simp; omega)]; simp [List.getElem_take]
    have hjm1_adj := zigzag_adj z (j := j - 1) (by omega)
    have hprev_dir : (z.val.items[j - 1]'(by omega)).dir = .down := by
      cases hd : (z.val.items[j - 1]'(by omega)).dir with
      | down => rfl
      | up =>
        have h := (hjm1_adj.1 hd).1
        simp only [hsucc] at h
        rw [h] at hdir; cases hdir
    have hlo_eq : (z.val.items[j - 1]'(by omega)).range.lo = (z.val.items[j]'hj).range.lo := by
      have h := (hjm1_adj.2 hprev_dir).2
      simpa only [hsucc] using h
    refine ⟨by rw [hstart, hstop]; exact hwf.1, z.val.items[j - 1]'(by omega), z.val.items[j]'hj,
      hlv_idx, hbk_idx, Or.inl (by omega), ?_, hdir, hlv⟩
    rw [hlo_eq]
    exact lt_of_le_of_lt (z.val.items[j]'hj).range.ordered hlv

theorem zigzag_departure_up_iff {P : Type u} [LinearOrder P] (z : Zigzag P)
    {i j m : Nat} {c : Center P} (hjm : j ≤ m) (hm : m ≤ z.val.items.length)
    (hc : Center.window? (z.val.items.take m) i j = some c) :
    (c.departureIndex? .up (z.val.items.take m)).isSome = true ↔
      i + 4 ≤ j ∧ j < m ∧
        ∃ hj : j < z.val.items.length,
          (z.val.items[j]'hj).dir = .down ∧ c.leavesUp (z.val.items[j]'hj) := by
  have hwf := Chan.Proofs.CanonicalTower.win_fields hc
  have hge3 : i + 3 ≤ j := hwf.2.1
  have hstart : c.start = i := (Chan.Proofs.CenterBasics.window?_cover hc).1
  have hstop : c.stop = j := by
    have hlen : c.cover.length = j - i := by rw [← hwf.1]; simp [List.extract]; omega
    simp only [Center.stop, hstart, hlen]; omega
  constructor
  · intro his
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp his
    have hta := (Chan.Proofs.CenterBasics.departureIndex?_eq_some_iff c .up _ k).mp hk
    have hge := Chan.Proofs.CenterBasics.thirdAt_imp_start_add_three_le hta
    have hsh := Chan.Proofs.CenterBasics.thirdAt_imp_thirdShapeAt hta
    rcases Chan.Proofs.CenterBasics.thirdShapeAt_position hsh with h1 | h2
    · have hk_eq : k = j - 1 := by omega
      subst hk_eq
      obtain ⟨_, leave, back, _, hbk, _, _, hbkdir, hlv⟩ :=
        (Chan.Proofs.CenterBasics.thirdShapeAt_up_iff c (z.val.items.take m) (j - 1)).mp hsh
      have hsucc : j - 1 + 1 = j := by omega
      rw [hsucc] at hbk
      have hlt : j < m := by have h := (List.getElem?_eq_some_iff.mp hbk).1; simp at h; omega
      have hbk_eq : back = z.val.items[j]'(by omega) := by
        have h := List.getElem?_eq_some_iff.mp hbk
        simpa [List.getElem_take] using h.2.symm
      subst hbk_eq
      exact ⟨by omega, hlt, by omega, hbkdir, hlv⟩
    · rw [h2] at hsh
      rw [zigzag_not_thirdShapeAt_stop z hjm hm hc .up] at hsh
      cases hsh
  · rintro ⟨hge4, hlt, hj, hdir, hlv⟩
    rw [Option.isSome_iff_exists]
    refine ⟨j - 1, (Chan.Proofs.CenterBasics.departureIndex?_eq_some_iff c .up _ (j - 1)).mpr ?_⟩
    rw [Chan.Proofs.CenterBasics.thirdAt_iff]
    refine ⟨by omega, ?_, Or.inl (by omega)⟩
    rw [Chan.Proofs.CenterBasics.thirdShapeAt_up_iff]
    have hsucc : j - 1 + 1 = j := by omega
    have hlv_idx : (z.val.items.take m)[j - 1]? = some (z.val.items[j - 1]'(by omega)) := by
      rw [List.getElem?_eq_getElem (by simp; omega)]; simp [List.getElem_take]
    have hbk_idx : (z.val.items.take m)[j - 1 + 1]? = some (z.val.items[j]'hj) := by
      rw [hsucc, List.getElem?_eq_getElem (by simp; omega)]; simp [List.getElem_take]
    have hjm1_adj := zigzag_adj z (j := j - 1) (by omega)
    have hprev_dir : (z.val.items[j - 1]'(by omega)).dir = .up := by
      cases hd : (z.val.items[j - 1]'(by omega)).dir with
      | up => rfl
      | down =>
        have h := (hjm1_adj.2 hd).1
        simp only [hsucc] at h
        rw [h] at hdir; cases hdir
    have hhi_eq : (z.val.items[j - 1]'(by omega)).range.hi = (z.val.items[j]'hj).range.hi := by
      have h := (hjm1_adj.1 hprev_dir).2
      simpa only [hsucc] using h
    refine ⟨by rw [hstart, hstop]; exact hwf.1, z.val.items[j - 1]'(by omega), z.val.items[j]'hj,
      hlv_idx, hbk_idx, Or.inl (by omega), ?_, hdir, hlv⟩
    rw [hhi_eq]
    exact lt_of_lt_of_le hlv (z.val.items[j]'hj).range.ordered

theorem break5Up_iff {P : Type u} [LinearOrder P] (z : Zigzag P) {i : Nat}
    (hi : i + 6 ≤ z.val.items.length) :
    (match Center.window? (z.val.items.take (i + 6)) i (i + 5) with
      | some c => (c.departureIndex? .up (z.val.items.take (i + 6))).isSome = true
      | none => False) ↔
      ∃ c0, Center.window? z.val.items i (i + 3) = some c0 ∧
        c0.extendsWith (z.val.items[i + 3]'(by omega)) ∧
        c0.extendsWith (z.val.items[i + 4]'(by omega)) ∧
        (z.val.items[i + 5]'(by omega)).dir = .down ∧
        c0.leavesUp (z.val.items[i + 5]'(by omega)) := by
  constructor
  · intro h
    cases hw : Center.window? (z.val.items.take (i + 6)) i (i + 5) with
    | none => rw [hw] at h; exact False.elim h
    | some c =>
      rw [hw] at h
      have hdep := (zigzag_departure_up_iff z (by omega) hi hw).mp h
      have hw' : Center.window? z.val.items i (i + 5) = some c := by
        rw [← window?_take_eq z.val.items (by omega) hi]; exact hw
      obtain ⟨c0, hc0, hall⟩ := (window?_eq_some_of_extRun_le (n := 2) (by omega)).mp ⟨c, hw'⟩
      have hcore : c.core = c0.core := window?_core_eq_window3 hw' hc0
      obtain ⟨_, _, _, hdir, hlv⟩ := hdep
      dsimp only [Center.leavesUp, strictAbove] at hlv
      rw [hcore] at hlv
      exact ⟨c0, hc0, hall 0 (by omega), hall 1 (by omega), hdir, hlv⟩
  · rintro ⟨c0, hc0, he3, he4, hdir, hlv⟩
    obtain ⟨c, hc⟩ := (window?_eq_some_of_extRun_le (n := 2) (by omega)).mpr ⟨c0, hc0, fun k hk => by
      rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
      · exact he3
      · exact he4⟩
    have hcore : c.core = c0.core := window?_core_eq_window3 hc hc0
    have hw : Center.window? (z.val.items.take (i + 6)) i (i + 5) = some c := by
      rw [window?_take_eq z.val.items (by omega) hi]; exact hc
    rw [hw]
    apply (zigzag_departure_up_iff z (by omega) hi hw).mpr
    refine ⟨by omega, by omega, by omega, hdir, ?_⟩
    dsimp only [Center.leavesUp, strictAbove]
    rw [hcore]; exact hlv

theorem break4Down_iff {P : Type u} [LinearOrder P] (z : Zigzag P) {i : Nat}
    (hi : i + 5 ≤ z.val.items.length) :
    (match Center.window? (z.val.items.take (i + 5)) i (i + 4) with
      | some c => (c.departureIndex? .down (z.val.items.take (i + 5))).isSome = true
      | none => False) ↔
      ∃ c0, Center.window? z.val.items i (i + 3) = some c0 ∧
        c0.extendsWith (z.val.items[i + 3]'(by omega)) ∧
        (z.val.items[i + 4]'(by omega)).dir = .up ∧
        c0.leavesDown (z.val.items[i + 4]'(by omega)) := by
  constructor
  · intro h
    cases hw : Center.window? (z.val.items.take (i + 5)) i (i + 4) with
    | none => rw [hw] at h; exact False.elim h
    | some c =>
      rw [hw] at h
      have hdep := (zigzag_departure_down_iff z (by omega) hi hw).mp h
      have hw' : Center.window? z.val.items i (i + 4) = some c := by
        rw [← window?_take_eq z.val.items (by omega) hi]; exact hw
      obtain ⟨c0, hc0, hall⟩ := (window?_eq_some_of_extRun_le (n := 1) (by omega)).mp ⟨c, hw'⟩
      have hcore : c.core = c0.core := window?_core_eq_window3 hw' hc0
      obtain ⟨_, _, _, hdir, hlv⟩ := hdep
      dsimp only [Center.leavesDown, strictBelow] at hlv
      rw [hcore] at hlv
      exact ⟨c0, hc0, hall 0 (by omega), hdir, hlv⟩
  · rintro ⟨c0, hc0, he3, hdir, hlv⟩
    obtain ⟨c, hc⟩ := (window?_eq_some_of_extRun_le (n := 1) (by omega)).mpr ⟨c0, hc0, fun k hk => by
      rcases (show k = 0 by omega) with rfl; exact he3⟩
    have hcore : c.core = c0.core := window?_core_eq_window3 hc hc0
    have hw : Center.window? (z.val.items.take (i + 5)) i (i + 4) = some c := by
      rw [window?_take_eq z.val.items (by omega) hi]; exact hc
    rw [hw]
    apply (zigzag_departure_down_iff z (by omega) hi hw).mpr
    refine ⟨by omega, by omega, by omega, hdir, ?_⟩
    dsimp only [Center.leavesDown, strictBelow]
    rw [hcore]; exact hlv

theorem break5Down_iff {P : Type u} [LinearOrder P] (z : Zigzag P) {i : Nat}
    (hi : i + 6 ≤ z.val.items.length) :
    (match Center.window? (z.val.items.take (i + 6)) i (i + 5) with
      | some c => (c.departureIndex? .down (z.val.items.take (i + 6))).isSome = true
      | none => False) ↔
      ∃ c0, Center.window? z.val.items i (i + 3) = some c0 ∧
        c0.extendsWith (z.val.items[i + 3]'(by omega)) ∧
        c0.extendsWith (z.val.items[i + 4]'(by omega)) ∧
        (z.val.items[i + 5]'(by omega)).dir = .up ∧
        c0.leavesDown (z.val.items[i + 5]'(by omega)) := by
  constructor
  · intro h
    cases hw : Center.window? (z.val.items.take (i + 6)) i (i + 5) with
    | none => rw [hw] at h; exact False.elim h
    | some c =>
      rw [hw] at h
      have hdep := (zigzag_departure_down_iff z (by omega) hi hw).mp h
      have hw' : Center.window? z.val.items i (i + 5) = some c := by
        rw [← window?_take_eq z.val.items (by omega) hi]; exact hw
      obtain ⟨c0, hc0, hall⟩ := (window?_eq_some_of_extRun_le (n := 2) (by omega)).mp ⟨c, hw'⟩
      have hcore : c.core = c0.core := window?_core_eq_window3 hw' hc0
      obtain ⟨_, _, _, hdir, hlv⟩ := hdep
      dsimp only [Center.leavesDown, strictBelow] at hlv
      rw [hcore] at hlv
      exact ⟨c0, hc0, hall 0 (by omega), hall 1 (by omega), hdir, hlv⟩
  · rintro ⟨c0, hc0, he3, he4, hdir, hlv⟩
    obtain ⟨c, hc⟩ := (window?_eq_some_of_extRun_le (n := 2) (by omega)).mpr ⟨c0, hc0, fun k hk => by
      rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
      · exact he3
      · exact he4⟩
    have hcore : c.core = c0.core := window?_core_eq_window3 hc hc0
    have hw : Center.window? (z.val.items.take (i + 6)) i (i + 5) = some c := by
      rw [window?_take_eq z.val.items (by omega) hi]; exact hc
    rw [hw]
    apply (zigzag_departure_down_iff z (by omega) hi hw).mpr
    refine ⟨by omega, by omega, by omega, hdir, ?_⟩
    dsimp only [Center.leavesDown, strictBelow]
    rw [hcore]; exact hlv

theorem breakW7Down_iff {P : Type u} [LinearOrder P] (z : Zigzag P) {i : Nat}
    (hi : i + 7 ≤ z.val.items.length) :
    (match Center.window? (z.val.items.take (i + 7)) i (i + extRun (z.val.items.take (i + 7)) i) with
      | some c => (c.departureIndex? .down (z.val.items.take (i + 7))).isSome = true
      | none => False) ↔
      ∃ c0, Center.window? z.val.items i (i + 3) = some c0 ∧
        ((c0.extendsWith (z.val.items[i + 3]'(by omega)) ∧
          (z.val.items[i + 4]'(by omega)).dir = .up ∧
          c0.leavesDown (z.val.items[i + 4]'(by omega))) ∨
         (c0.extendsWith (z.val.items[i + 3]'(by omega)) ∧
          c0.extendsWith (z.val.items[i + 4]'(by omega)) ∧
          (z.val.items[i + 5]'(by omega)).dir = .up ∧
          c0.leavesDown (z.val.items[i + 5]'(by omega))) ∨
         (c0.extendsWith (z.val.items[i + 3]'(by omega)) ∧
          c0.extendsWith (z.val.items[i + 4]'(by omega)) ∧
          c0.extendsWith (z.val.items[i + 5]'(by omega)) ∧
          (z.val.items[i + 6]'(by omega)).dir = .up ∧
          c0.leavesDown (z.val.items[i + 6]'(by omega)))) := by
  set ys := z.val.items.take (i + 7)
  set e := extRun ys i
  have hys_len : ys.length = i + 7 := by simp [ys]; omega
  constructor
  · intro h
    cases hw : Center.window? ys i (i + e) with
    | none => rw [hw] at h; exact False.elim h
    | some c =>
      rw [hw] at h
      have hle_m : i + e ≤ i + 7 := by
        have hwf := Chan.Proofs.CanonicalTower.win_fields hw
        have := hwf.2.2; omega
      have hdep := (zigzag_departure_down_iff z hle_m hi hw).mp h
      obtain ⟨hge4, hlt7, _, hdir, hlv⟩ := hdep
      have hw' : Center.window? z.val.items i (i + e) = some c := by
        rw [← window?_take_eq z.val.items hle_m hi]; exact hw
      rcases (show e = 4 ∨ e = 5 ∨ e = 6 by omega) with he | he | he
      · simp only [he] at hw' hdir hlv
        obtain ⟨c0, hc0, hall⟩ := (window?_eq_some_of_extRun_le (n := 1) (by omega)).mp ⟨c, hw'⟩
        have hcore := window?_core_eq_window3 hw' hc0
        dsimp only [Center.leavesDown, strictBelow] at hlv; rw [hcore] at hlv
        exact ⟨c0, hc0, Or.inl ⟨hall 0 (by omega), hdir, hlv⟩⟩
      · simp only [he] at hw' hdir hlv
        obtain ⟨c0, hc0, hall⟩ := (window?_eq_some_of_extRun_le (n := 2) (by omega)).mp ⟨c, hw'⟩
        have hcore := window?_core_eq_window3 hw' hc0
        dsimp only [Center.leavesDown, strictBelow] at hlv; rw [hcore] at hlv
        exact ⟨c0, hc0, Or.inr (Or.inl ⟨hall 0 (by omega), hall 1 (by omega), hdir, hlv⟩)⟩
      · simp only [he] at hw' hdir hlv
        obtain ⟨c0, hc0, hall⟩ := (window?_eq_some_of_extRun_le (n := 3) (by omega)).mp ⟨c, hw'⟩
        have hcore := window?_core_eq_window3 hw' hc0
        dsimp only [Center.leavesDown, strictBelow] at hlv; rw [hcore] at hlv
        exact ⟨c0, hc0, Or.inr (Or.inr ⟨hall 0 (by omega), hall 1 (by omega), hall 2 (by omega), hdir, hlv⟩)⟩
  · rintro ⟨c0, hc0, hcases⟩
    have hys0 : Center.window? ys i (i + 3) = some c0 := by
      rw [window?_take_eq z.val.items (by omega) hi]; exact hc0
    rcases hcases with ⟨he3, hdir, hlv⟩ | ⟨he3, he4, hdir, hlv⟩ | ⟨he3, he4, he5, hdir, hlv⟩
    · have he_ge : 4 ≤ e := by
        exact (extRun_ge_iff ys (n := 1) (by omega)).mpr ⟨c0, hys0, fun k hk => by
          rcases (show k = 0 by omega) with rfl
          simpa [ys, List.getElem_take] using he3⟩
      have he_lt : ¬ (5 ≤ e) := by
        intro h5
        obtain ⟨c0', hc0', hall⟩ := (extRun_ge_iff ys (n := 2) (by omega)).mp h5
        rw [hys0] at hc0'; cases hc0'
        have hov4 : c0.extendsWith (z.val.items[i + 4]'(by omega)) := by
          simpa [ys, List.getElem_take] using hall 1 (by omega)
        exact (Chan.Proofs.CenterBasics.not_extendsWith_iff c0 _).mpr (Or.inr hlv) hov4
      have he_eq : e = 4 := by omega
      obtain ⟨c, hc⟩ := (window?_eq_some_of_extRun_le (n := 1) (by omega)).mpr ⟨c0, hc0, fun k hk => by
        rcases (show k = 0 by omega) with rfl; exact he3⟩
      have hcore := window?_core_eq_window3 hc hc0
      have hw : Center.window? ys i (i + e) = some c := by
        rw [he_eq, window?_take_eq z.val.items (by omega) hi]; exact hc
      rw [hw]
      apply (zigzag_departure_down_iff z (by omega) hi hw).mpr
      refine ⟨by omega, by omega, by omega, ?_, ?_⟩
      · simpa only [he_eq] using hdir
      · dsimp only [Center.leavesDown, strictBelow]; rw [hcore]; simpa only [he_eq] using hlv
    · have he_ge : 5 ≤ e := by
        exact (extRun_ge_iff ys (n := 2) (by omega)).mpr ⟨c0, hys0, fun k hk => by
          rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
          · simpa [ys, List.getElem_take] using he3
          · simpa [ys, List.getElem_take] using he4⟩
      have he_lt : ¬ (6 ≤ e) := by
        intro h6
        obtain ⟨c0', hc0', hall⟩ := (extRun_ge_iff ys (n := 3) (by omega)).mp h6
        rw [hys0] at hc0'; cases hc0'
        have hov5 : c0.extendsWith (z.val.items[i + 5]'(by omega)) := by
          simpa [ys, List.getElem_take] using hall 2 (by omega)
        exact (Chan.Proofs.CenterBasics.not_extendsWith_iff c0 _).mpr (Or.inr hlv) hov5
      have he_eq : e = 5 := by omega
      obtain ⟨c, hc⟩ := (window?_eq_some_of_extRun_le (n := 2) (by omega)).mpr ⟨c0, hc0, fun k hk => by
        rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
        · exact he3
        · exact he4⟩
      have hcore := window?_core_eq_window3 hc hc0
      have hw : Center.window? ys i (i + e) = some c := by
        rw [he_eq, window?_take_eq z.val.items (by omega) hi]; exact hc
      rw [hw]
      apply (zigzag_departure_down_iff z (by omega) hi hw).mpr
      refine ⟨by omega, by omega, by omega, ?_, ?_⟩
      · simpa only [he_eq] using hdir
      · dsimp only [Center.leavesDown, strictBelow]; rw [hcore]; simpa only [he_eq] using hlv
    · have he_ge : 6 ≤ e := by
        exact (extRun_ge_iff ys (n := 3) (by omega)).mpr ⟨c0, hys0, fun k hk => by
          rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
          · simpa [ys, List.getElem_take] using he3
          · simpa [ys, List.getElem_take] using he4
          · simpa [ys, List.getElem_take] using he5⟩
      have he_lt : ¬ (7 ≤ e) := by
        intro h7
        obtain ⟨c0', hc0', hall⟩ := (extRun_ge_iff ys (n := 4) (by omega)).mp h7
        rw [hys0] at hc0'; cases hc0'
        have hov6 : c0.extendsWith (z.val.items[i + 6]'(by omega)) := by
          simpa [ys, List.getElem_take] using hall 3 (by omega)
        exact (Chan.Proofs.CenterBasics.not_extendsWith_iff c0 _).mpr (Or.inr hlv) hov6
      have he_eq : e = 6 := by omega
      obtain ⟨c, hc⟩ := (window?_eq_some_of_extRun_le (n := 3) (by omega)).mpr ⟨c0, hc0, fun k hk => by
        rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
        · exact he3
        · exact he4
        · exact he5⟩
      have hcore := window?_core_eq_window3 hc hc0
      have hw : Center.window? ys i (i + e) = some c := by
        rw [he_eq, window?_take_eq z.val.items (by omega) hi]; exact hc
      rw [hw]
      apply (zigzag_departure_down_iff z (by omega) hi hw).mpr
      refine ⟨by omega, by omega, by omega, ?_, ?_⟩
      · simpa only [he_eq] using hdir
      · dsimp only [Center.leavesDown, strictBelow]; rw [hcore]; simpa only [he_eq] using hlv

theorem break4Down_imp_seed3 {P : Type u} [LinearOrder P] (z : Zigzag P) {i : Nat}
    (hi : i + 6 ≤ z.val.items.length)
    (hb4 : match Center.window? (z.val.items.take (i + 5)) i (i + 4) with
      | some c => (c.departureIndex? .down (z.val.items.take (i + 5))).isSome = true
      | none => False) :
    Center.CanSeedCenter z.val.items (i + 3) = true := by
  obtain ⟨c0, _, he3, hd4, hlv4⟩ := (break4Down_iff z (by omega)).mp hb4
  have h34 := zigzag_adj z (j := i + 3) (by omega)
  have h45 := zigzag_adj z (j := i + 4) (by omega)
  have hd3 : (z.val.items[i + 3]'(by omega)).dir = .down := by
    cases hd : (z.val.items[i + 3]'(by omega)).dir with
    | down => rfl
    | up => have h := (h34.1 hd).1; rw [h] at hd4; cases hd4
  have h34lo : (z.val.items[i + 3]'(by omega)).range.lo = (z.val.items[i + 4]'(by omega)).range.lo :=
    (h34.2 hd3).2
  have h45hi : (z.val.items[i + 4]'(by omega)).range.hi = (z.val.items[i + 5]'(by omega)).range.hi :=
    (h45.1 hd4).2
  have hov3 := (Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi _ _).mp he3
  apply (zigzag_canSeed_iff_overlaps z (j := i + 3) hi).mpr
  rw [Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi]
  refine ⟨by rw [h34lo, ← h45hi]; exact (z.val.items[i + 4]'(by omega)).range.ordered, ?_⟩
  exact le_trans (z.val.items[i + 5]'(by omega)).range.ordered
    (by rw [← h45hi]; exact le_trans (le_of_lt hlv4) hov3.1)

/-! ## 中枢破坏核心候选定理证明 -/

theorem sm_implies_nExtendsWith_p0_to_nBreakW7Down_p0_proved :
    sm_implies_nExtendsWith_p0_to_nBreakW7Down_p0 := by
  intro P _ z i hi
  dsimp only
  simp only [Nat.add_zero]
  intro hnext hb7
  obtain ⟨c0, hc0, hcases⟩ := (breakW7Down_iff z hi).mp hb7
  rw [hc0, List.getElem?_eq_getElem (by omega : i + 3 < z.val.items.length)] at hnext
  rcases hcases with ⟨he3, _⟩ | ⟨he3, _⟩ | ⟨he3, _⟩ <;> exact hnext he3

theorem sm_implies_pBreakW7Down_p0_to_nBreakW7Up_p0_proved :
    sm_implies_pBreakW7Down_p0_to_nBreakW7Up_p0 := by
  intro P _ z i _
  dsimp only
  intro hdn hup
  cases hw : Center.window? (z.val.items.take (i + 7)) i (i + extRun (z.val.items.take (i + 7)) i) with
  | none => rw [hw] at hdn; exact hdn
  | some c =>
    rw [hw] at hdn hup
    exact Chan.Proofs.CenterBasics.departureIndex?_up_down_exclusive c _ ⟨hup, hdn⟩

theorem sm_implies_pBreakW7Down_p0_to_nExtRunGe7_p0_proved :
    sm_implies_pBreakW7Down_p0_to_nExtRunGe7_p0 := by
  intro P _ z i hi
  dsimp only
  simp only [Nat.add_zero]
  intro hb7 h7
  obtain ⟨c0, hc0, hcases⟩ := (breakW7Down_iff z hi).mp hb7
  obtain ⟨c0', hc0', hall⟩ := (extRun_ge_iff z.val.items (n := 4) (by omega)).mp h7
  rw [hc0] at hc0'; cases hc0'
  rcases hcases with ⟨_, _, hlv4⟩ | ⟨_, _, _, hlv5⟩ | ⟨_, _, _, _, hlv6⟩
  · exact (Chan.Proofs.CenterBasics.not_extendsWith_iff c0 _).mpr (Or.inr hlv4) (hall 1 (by omega))
  · exact (Chan.Proofs.CenterBasics.not_extendsWith_iff c0 _).mpr (Or.inr hlv5) (hall 2 (by omega))
  · exact (Chan.Proofs.CenterBasics.not_extendsWith_iff c0 _).mpr (Or.inr hlv6) (hall 3 (by omega))

theorem sm_implies_nExtendsWith_p0_to_nBreak4Down_p0_proved :
    sm_implies_nExtendsWith_p0_to_nBreak4Down_p0 := by
  intro P _ z i hi
  dsimp only
  simp only [Nat.add_zero]
  intro hnext hb4
  obtain ⟨c0, hc0, he3, _, _⟩ := (break4Down_iff z hi).mp hb4
  rw [hc0, List.getElem?_eq_getElem (by omega : i + 3 < z.val.items.length)] at hnext
  exact hnext he3

theorem sm_implies_nUp_p0_to_nBreak4Down_p0_proved :
    sm_implies_nUp_p0_to_nBreak4Down_p0 := by
  intro P _ z i hi
  dsimp only
  simp only [Nat.add_zero]
  intro hnup hb4
  rw [List.getElem?_eq_getElem (by omega : i < z.val.items.length)] at hnup
  obtain ⟨_, _, _, hd4, _⟩ := (break4Down_iff z hi).mp hb4
  have hd0 : (z.val.items[i]'(by omega)).dir = .down := by
    cases hd : (z.val.items[i]'(by omega)).dir with
    | down => rfl
    | up => exact False.elim (hnup hd)
  have hd1 := ((zigzag_adj z (j := i) (by omega)).2 hd0).1
  have hd2 := ((zigzag_adj z (j := i + 1) (by omega)).1 hd1).1
  have hd3 := ((zigzag_adj z (j := i + 2) (by omega)).2 hd2).1
  have hd4' := ((zigzag_adj z (j := i + 3) (by omega)).1 hd3).1
  rw [hd4'] at hd4; cases hd4

theorem sm_implies_pBreak4Down_p0_to_nExtRunGe5_p0_proved :
    sm_implies_pBreak4Down_p0_to_nExtRunGe5_p0 := by
  intro P _ z i hi
  dsimp only
  simp only [Nat.add_zero]
  intro hb4 h5
  obtain ⟨c0, hc0, _, _, hlv4⟩ := (break4Down_iff z hi).mp hb4
  obtain ⟨c0', hc0', hall⟩ := (extRun_ge_iff z.val.items (n := 2) (by omega)).mp h5
  rw [hc0] at hc0'; cases hc0'
  exact (Chan.Proofs.CenterBasics.not_extendsWith_iff c0 _).mpr (Or.inr hlv4) (hall 1 (by omega))

theorem sm_implies_pBreak4Down_p0_to_nBreak5Down_p0_proved :
    sm_implies_pBreak4Down_p0_to_nBreak5Down_p0 := by
  intro P _ z i hi
  dsimp only
  intro hb4 hb5
  obtain ⟨c0, hc0, _, _, hlv4⟩ := (break4Down_iff z (by omega)).mp hb4
  obtain ⟨c0', hc0', _, he4, _, _⟩ := (break5Down_iff z hi).mp hb5
  rw [hc0] at hc0'; cases hc0'
  exact (Chan.Proofs.CenterBasics.not_extendsWith_iff c0 _).mpr (Or.inr hlv4) he4

theorem sm_implies_pBreak4Down_p0_to_nBreak5Up_p0_proved :
    sm_implies_pBreak4Down_p0_to_nBreak5Up_p0 := by
  intro P _ z i hi
  dsimp only
  intro hb4 hb5
  obtain ⟨c0, hc0, _, _, hlv4⟩ := (break4Down_iff z (by omega)).mp hb4
  obtain ⟨c0', hc0', _, he4, _, _⟩ := (break5Up_iff z hi).mp hb5
  rw [hc0] at hc0'; cases hc0'
  exact (Chan.Proofs.CenterBasics.not_extendsWith_iff c0 _).mpr (Or.inr hlv4) he4

theorem sm_implies_nExtRunGe5_p0_to_nBreak5Down_p0_proved :
    sm_implies_nExtRunGe5_p0_to_nBreak5Down_p0 := by
  intro P _ z i hi
  dsimp only
  simp only [Nat.add_zero]
  intro hn5 hb5
  obtain ⟨c0, hc0, he3, he4, _, _⟩ := (break5Down_iff z hi).mp hb5
  apply hn5
  exact (extRun_ge_iff z.val.items (n := 2) (by omega)).mpr ⟨c0, hc0, fun k hk => by
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · exact he3
    · exact he4⟩

theorem sm_implies_nUp_p0_to_nBreak5Up_p0_proved :
    sm_implies_nUp_p0_to_nBreak5Up_p0 := by
  intro P _ z i hi
  dsimp only
  simp only [Nat.add_zero]
  intro hnup hb5
  rw [List.getElem?_eq_getElem (by omega : i < z.val.items.length)] at hnup
  obtain ⟨_, _, _, _, hd5, _⟩ := (break5Up_iff z hi).mp hb5
  have hd0 : (z.val.items[i]'(by omega)).dir = .down := by
    cases hd : (z.val.items[i]'(by omega)).dir with
    | down => rfl
    | up => exact False.elim (hnup hd)
  have hd1 := ((zigzag_adj z (j := i) (by omega)).2 hd0).1
  have hd2 := ((zigzag_adj z (j := i + 1) (by omega)).1 hd1).1
  have hd3 := ((zigzag_adj z (j := i + 2) (by omega)).2 hd2).1
  have hd4 := ((zigzag_adj z (j := i + 3) (by omega)).1 hd3).1
  have hd5' := ((zigzag_adj z (j := i + 4) (by omega)).2 hd4).1
  rw [hd5'] at hd5; cases hd5

theorem sm_implies_nBreakW7Down_p0_to_nBreak4Down_p0_proved :
    sm_implies_nBreakW7Down_p0_to_nBreak4Down_p0 := by
  intro P _ z i hi
  dsimp only
  intro hnb7 hb4
  obtain ⟨c0, hc0, he3, hd4, hlv4⟩ := (break4Down_iff z (by omega)).mp hb4
  exact hnb7 ((breakW7Down_iff z hi).mpr ⟨c0, hc0, Or.inl ⟨he3, hd4, hlv4⟩⟩)

theorem sm_implies_nBreakW7Down_p0_to_nBreak5Down_p0_proved :
    sm_implies_nBreakW7Down_p0_to_nBreak5Down_p0 := by
  intro P _ z i hi
  dsimp only
  intro hnb7 hb5
  obtain ⟨c0, hc0, he3, he4, hd5, hlv5⟩ := (break5Down_iff z (by omega)).mp hb5
  exact hnb7 ((breakW7Down_iff z hi).mpr ⟨c0, hc0, Or.inr (Or.inl ⟨he3, he4, hd5, hlv5⟩)⟩)

theorem sm_implies_nBreak5Down_p0_and_nUp_p0_to_nBreakW7Down_p0_proved :
    sm_implies_nBreak5Down_p0_and_nUp_p0_to_nBreakW7Down_p0 := by
  intro P _ z i hi
  dsimp only
  simp only [Nat.add_zero]
  rintro ⟨hnb5, hnup⟩ hb7
  rw [List.getElem?_eq_getElem (by omega : i < z.val.items.length)] at hnup
  have hd0 : (z.val.items[i]'(by omega)).dir = .down := by
    cases hd : (z.val.items[i]'(by omega)).dir with
    | down => rfl
    | up => exact False.elim (hnup hd)
  have hd1 := ((zigzag_adj z (j := i) (by omega)).2 hd0).1
  have hd2 := ((zigzag_adj z (j := i + 1) (by omega)).1 hd1).1
  have hd3 := ((zigzag_adj z (j := i + 2) (by omega)).2 hd2).1
  have hd4 := ((zigzag_adj z (j := i + 3) (by omega)).1 hd3).1
  have hd5 := ((zigzag_adj z (j := i + 4) (by omega)).2 hd4).1
  have hd6 := ((zigzag_adj z (j := i + 5) (by omega)).1 hd5).1
  obtain ⟨c0, hc0, hcases⟩ := (breakW7Down_iff z hi).mp hb7
  rcases hcases with ⟨_, hd4', _⟩ | ⟨he3, he4, hd5', hlv5⟩ | ⟨_, _, _, hd6', _⟩
  · rw [hd4] at hd4'; cases hd4'
  · exact hnb5 ((break5Down_iff z (by omega)).mpr ⟨c0, hc0, he3, he4, hd5', hlv5⟩)
  · rw [hd6] at hd6'; cases hd6'

theorem sm_implies_nBreak4Down_p0_and_nExtRunGe5_p0_to_nBreakW7Down_p0_proved :
    sm_implies_nBreak4Down_p0_and_nExtRunGe5_p0_to_nBreakW7Down_p0 := by
  intro P _ z i hi
  dsimp only
  simp only [Nat.add_zero]
  rintro ⟨hnb4, hn5⟩ hb7
  obtain ⟨c0, hc0, hcases⟩ := (breakW7Down_iff z hi).mp hb7
  rcases hcases with ⟨he3, hd4, hlv4⟩ | ⟨he3, he4, _, _⟩ | ⟨he3, he4, _, _, _⟩
  · exact hnb4 ((break4Down_iff z (by omega)).mpr ⟨c0, hc0, he3, hd4, hlv4⟩)
  · apply hn5
    exact (extRun_ge_iff z.val.items (n := 2) (by omega)).mpr ⟨c0, hc0, fun k hk => by
      rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
      · exact he3
      · exact he4⟩
  · apply hn5
    exact (extRun_ge_iff z.val.items (n := 2) (by omega)).mpr ⟨c0, hc0, fun k hk => by
      rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
      · exact he3
      · exact he4⟩

theorem sm_implies_nBreak5Down_p0_and_nSeed_p3_to_nBreakW7Down_p0_proved :
    sm_implies_nBreak5Down_p0_and_nSeed_p3_to_nBreakW7Down_p0 := by
  intro P _ z i hi
  dsimp only
  rintro ⟨hnb5, hns3⟩ hb7
  obtain ⟨c0, hc0, hcases⟩ := (breakW7Down_iff z hi).mp hb7
  rcases hcases with ⟨he3, hd4, hlv4⟩ | ⟨he3, he4, hd5, hlv5⟩ | ⟨he3, he4, he5, _, _⟩
  · exact hns3 (break4Down_imp_seed3 z (by omega) ((break4Down_iff z (by omega)).mpr ⟨c0, hc0, he3, hd4, hlv4⟩))
  · exact hnb5 ((break5Down_iff z (by omega)).mpr ⟨c0, hc0, he3, he4, hd5, hlv5⟩)
  · have h6 : 6 ≤ extRun z.val.items (i + 0) := by
      simp only [Nat.add_zero]
      exact (extRun_ge_iff z.val.items (n := 3) (by omega)).mpr ⟨c0, hc0, fun k hk => by
        rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
        · exact he3
        · exact he4
        · exact he5⟩
    have hco := (sm_iff_pCoresOverlap_p0_to_pExtRunGe6_p0_proved z i (by omega)).mpr h6
    cases hw0 : Center.window? z.val.items i (i + 3) with
    | none => rw [hw0] at hco; exact hco
    | some a =>
      cases hw3 : Center.window? z.val.items (i + 3) (i + 3 + 3) with
      | none => rw [hw0, hw3] at hco; exact hco
      | some b =>
        exact hns3 ((Chan.Proofs.CenterBasics.canSeedCenter_iff_window3 z.val.items (i + 3)).mpr (by rw [hw3]; rfl))

end

end ChanLab.Mined2634b
