module

public import Chan.Defs.Alt.Zigzag
public import Chan.Defs.Center.Center
public import Chan.Defs.Level.Rule
public import Chan.Defs.Order.IntervalAlg
import Chan.Proofs.AltBasics
import Chan.Proofs.CenterBasics
import Chan.Proofs.InterfaceLaws
import Chan.Proofs.OrderIntervals
import Chan.Proofs.SameLevelSearchLead

namespace ChanLab.Mined2634

open Chan.Defs Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Level

universe u

@[expose] public section

def sm_iff_pSeed_p0_to_pWindow3_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 3 ≤ z.val.items.length →
    let xs := z.val.items
    (((Center.CanSeedCenter xs (i+0) = true)) ↔ (((Center.window? xs (i+0) (i+0+3)).isSome = true)))

def sm_iff_pSeed_p0_to_pTriple_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 3 ≤ z.val.items.length →
    let xs := z.val.items
    (((Center.CanSeedCenter xs (i+0) = true)) ↔ ((overlapsList? (((xs.drop (i+0)).take 3).map Seg.range))))

def sm_iff_pSeed_p0_to_pEndOverlap_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 3 ≤ z.val.items.length →
    let xs := z.val.items
    (((Center.CanSeedCenter xs (i+0) = true)) ↔ ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)))

def sm_iff_pSeed_p0_to_pExtRunGe3_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 3 ≤ z.val.items.length →
    let xs := z.val.items
    (((Center.CanSeedCenter xs (i+0) = true)) ↔ ((3 ≤ extRun xs (i+0))))

def sm_implies_pGapDown2_p0_to_nSeed_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 3 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) → (¬ (Center.CanSeedCenter xs (i+0) = true))

def sm_implies_nGapDown2_p0_and_nGapUp2_p0_to_pSeed_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 3 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) ∧ (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) → ((Center.CanSeedCenter xs (i+0) = true))

def sm_implies_nUp_p0_to_nGapDown2_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 3 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+0]? with | some s => s.dir = .up | none => False)) → (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapDown a.range b.range | _, _ => False))

def sm_implies_nExtendsWith_p0_and_pSeed_p0_to_nSeed_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 4 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ ((Center.CanSeedCenter xs (i+0) = true)) → (¬ (Center.CanSeedCenter xs (i+1) = true))

end

public section

/-! ## 共享基础辅助引理 -/

theorem zigzag_adj {P : Type u} [LinearOrder P] (z : Zigzag P) {j : Nat}
    (hj : j + 1 < z.val.items.length) :
    ((z.val.items[j]'(by omega)).dir = .up →
      (z.val.items[j + 1]'hj).dir = .down ∧
      (z.val.items[j]'(by omega)).range.hi = (z.val.items[j + 1]'hj).range.hi) ∧
    ((z.val.items[j]'(by omega)).dir = .down →
      (z.val.items[j + 1]'hj).dir = .up ∧
      (z.val.items[j]'(by omega)).range.lo = (z.val.items[j + 1]'hj).range.lo) := by
  have ha : z.val.items[j]? = some (z.val.items[j]'(by omega)) := List.getElem?_eq_getElem (by omega)
  have hb : z.val.items[j + 1]? = some (z.val.items[j + 1]'hj) := List.getElem?_eq_getElem hj
  have hdir := Chan.Proofs.AltBasics.altSeq_adjacent_dir z.val ha hb
  have hlen : j < (z.val.items.zip z.val.items.tail).length := by
    simp [List.length_zip, List.length_tail]; omega
  have hjoin : (z.val.items[j]'(by omega)).zigEnd = (z.val.items[j + 1]'hj).zigStart := by
    have hmem := z.property _ (List.getElem_mem hlen)
    simpa [List.getElem_zip, List.getElem_tail] using hmem
  constructor
  · intro hup
    have hdn : (z.val.items[j + 1]'hj).dir = .down := by simpa [hup, Dir.flip] using hdir
    exact ⟨hdn, by simpa [Seg.zigEnd, Seg.zigStart, hup, hdn] using hjoin⟩
  · intro hdn
    have hup : (z.val.items[j + 1]'hj).dir = .up := by simpa [hdn, Dir.flip] using hdir
    exact ⟨hup, by simpa [Seg.zigEnd, Seg.zigStart, hdn, hup] using hjoin⟩

theorem zigzag_window3_props {P : Type u} [LinearOrder P] (z : Zigzag P) {j : Nat}
    (hj : j + 3 ≤ z.val.items.length) {c : Center P}
    (hc : Center.window? z.val.items j (j + 3) = some c) :
    c.a = z.val.items[j]'(by omega) ∧
    c.b = z.val.items[j + 1]'(by omega) ∧
    c.c = z.val.items[j + 2]'(by omega) ∧
    c.more = [] ∧
    c.core.lo = max (z.val.items[j]'(by omega)).range.lo (z.val.items[j + 2]'(by omega)).range.lo ∧
    c.core.hi = min (z.val.items[j]'(by omega)).range.hi (z.val.items[j + 2]'(by omega)).range.hi ∧
    c.zZone.core = c.core ∧
    c.zZone.hull.lo = min (z.val.items[j]'(by omega)).range.lo (z.val.items[j + 2]'(by omega)).range.lo ∧
    c.zZone.hull.hi = max (z.val.items[j]'(by omega)).range.hi (z.val.items[j + 2]'(by omega)).range.hi := by
  have hcov := (Chan.Proofs.CenterBasics.window?_cover hc).2
  have hex : z.val.items.extract j (j + 3) =
      [z.val.items[j]'(by omega), z.val.items[j + 1]'(by omega), z.val.items[j + 2]'(by omega)] := by
    apply List.ext_getElem
    · simp [List.extract]; omega
    · intro n hn _
      simp only [List.extract, List.length_take, List.length_drop] at hn
      rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl <;>
        simp [List.extract]
  have heq : c.cover = [z.val.items[j]'(by omega), z.val.items[j + 1]'(by omega), z.val.items[j + 2]'(by omega)] :=
    hcov.trans hex
  simp only [Center.cover, List.cons.injEq] at heq
  obtain ⟨ha, hb, hcc, hmore⟩ := heq
  have htb := Chan.Proofs.AltBasics.zigzag_triple_bounds z
    (List.getElem?_eq_getElem (by omega : j < z.val.items.length))
    (List.getElem?_eq_getElem (by omega : j + 1 < z.val.items.length))
    (List.getElem?_eq_getElem (by omega : j + 2 < z.val.items.length))
  have hclo : c.core.lo = max (z.val.items[j]'(by omega)).range.lo (z.val.items[j + 2]'(by omega)).range.lo := by
    change (Center.seedBounds c.a c.b c.c).1 = _
    rw [ha, hb, hcc]; exact htb.1
  have hchi : c.core.hi = min (z.val.items[j]'(by omega)).range.hi (z.val.items[j + 2]'(by omega)).range.hi := by
    change (Center.seedBounds c.a c.b c.c).2 = _
    rw [ha, hb, hcc]; exact htb.2
  have hzcore : c.zZone.core = c.core := Chan.Proofs.CenterBasics.zZone_core c
  have hzsegs : c.zSegs = [z.val.items[j]'(by omega), z.val.items[j + 2]'(by omega)] := by
    rw [Chan.Proofs.CenterBasics.window?_zSegs_eq_evens z.val hc, hex]
    rfl
  have hzhull : c.zZone.hull = hullInterval c.core [(z.val.items[j]'(by omega)).range, (z.val.items[j + 2]'(by omega)).range] := by
    rw [Chan.Proofs.CenterBasics.zZone_hull_eq, hzsegs]; rfl
  have hzhlo : c.zZone.hull.lo = min (z.val.items[j]'(by omega)).range.lo (z.val.items[j + 2]'(by omega)).range.lo := by
    rw [hzhull]; simp only [hullInterval, List.foldl_cons, List.foldl_nil, hclo]
    have h1 : (z.val.items[j]'(by omega)).range.lo ≤ max (z.val.items[j]'(by omega)).range.lo (z.val.items[j + 2]'(by omega)).range.lo := le_max_left _ _
    rw [min_eq_right h1]
  have hzhhi : c.zZone.hull.hi = max (z.val.items[j]'(by omega)).range.hi (z.val.items[j + 2]'(by omega)).range.hi := by
    rw [hzhull]; simp only [hullInterval, List.foldl_cons, List.foldl_nil, hchi]
    have h1 : min (z.val.items[j]'(by omega)).range.hi (z.val.items[j + 2]'(by omega)).range.hi ≤ (z.val.items[j]'(by omega)).range.hi := min_le_left _ _
    rw [max_eq_right h1]
  exact ⟨ha, hb, hcc, hmore, hclo, hchi, hzcore, hzhlo, hzhhi⟩

theorem zigzag_canSeed_iff_overlaps {P : Type u} [LinearOrder P] (z : Zigzag P) {j : Nat}
    (hj : j + 3 ≤ z.val.items.length) :
    Center.CanSeedCenter z.val.items j = true ↔
      overlaps (z.val.items[j]'(by omega)).range (z.val.items[j + 2]'(by omega)).range := by
  have ha := List.getElem?_eq_getElem (by omega : j < z.val.items.length)
  have hb := List.getElem?_eq_getElem (by omega : j + 1 < z.val.items.length)
  have hc := List.getElem?_eq_getElem (by omega : j + 2 < z.val.items.length)
  unfold Center.CanSeedCenter
  rw [ha, hb, hc]
  simp only [decide_eq_true_eq]
  exact Chan.Proofs.AltBasics.zigzag_triple_overlaps_iff z ha hb hc

theorem extRun_ge_iff {P : Type u} [LinearOrder P] (xs : List (Seg P)) {j n : Nat}
    (hj : j + 3 + n ≤ xs.length) :
    3 + n ≤ extRun xs j ↔
      ∃ c, Center.window? xs j (j + 3) = some c ∧
        ∀ k (hk : k < n), overlaps c.core (xs[j + 3 + k]'(by omega)).range := by
  have hdrop : xs.drop j =
      (xs[j]'(by omega)) :: (xs[j + 1]'(by omega)) :: (xs[j + 2]'(by omega)) :: xs.drop (j + 3) := by
    apply List.ext_getElem
    · simp only [List.length_drop, List.length_cons]; omega
    · intro m hm _
      simp only [List.length_drop] at hm
      rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ 3 ≤ m by omega) with rfl | rfl | rfl | h3
      · simp
      · simp
      · simp
      · cases m with
        | zero => omega
        | succ m1 =>
          cases m1 with
          | zero => omega
          | succ m2 =>
            cases m2 with
            | zero => omega
            | succ m3 =>
              simp only [List.getElem_drop, List.getElem_cons_succ]
              congr 1; omega
  have hex : xs.extract j (j + 3) =
      [xs[j]'(by omega), xs[j + 1]'(by omega), xs[j + 2]'(by omega)] := by
    apply List.ext_getElem
    · simp [List.extract]; omega
    · intro m hm _
      simp only [List.extract, List.length_take, List.length_drop] at hm
      rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with rfl | rfl | rfl <;> simp [List.extract]
  have htw : ∀ (p : Seg P → Bool) (l : List (Seg P)) (m : Nat) (_ : m ≤ l.length),
      m ≤ (l.takeWhile p).length ↔ ∀ k (hk : k < m), p (l[k]'(by omega)) = true := by
    intro p l
    induction l with
    | nil =>
      intro m hm
      have hm0 : m = 0 := by simp at hm; omega
      subst hm0; simp
    | cons x t ih =>
      intro m hm
      cases m with
      | zero => simp
      | succ m' =>
        simp only [List.length_cons] at hm
        cases hpx : p x with
        | false =>
          simp only [List.takeWhile_cons, hpx, Bool.false_eq_true, ↓reduceIte, List.length_nil]
          constructor
          · intro h; omega
          · intro hall
            have h0 := hall 0 (Nat.zero_lt_succ m')
            simp [hpx] at h0
        | true =>
          simp only [List.takeWhile_cons, hpx, ↓reduceIte, List.length_cons, Nat.add_le_add_iff_right]
          rw [ih m' (by omega)]
          constructor
          · intro hall k hk
            cases k with
            | zero => simpa using hpx
            | succ k' => exact hall k' (by omega)
          · intro hall k hk
            exact hall (k + 1) (by omega)
  unfold extRun
  rw [hdrop]
  dsimp only
  unfold Center.window?
  have hngt : ¬ (j + 3 > xs.length) := by omega
  simp only [hngt, ↓reduceIte, hex]
  by_cases hs : (Center.seedBounds (xs[j]'(by omega)) (xs[j + 1]'(by omega)) (xs[j + 2]'(by omega))).1 ≤
      (Center.seedBounds (xs[j]'(by omega)) (xs[j + 1]'(by omega)) (xs[j + 2]'(by omega))).2
  · simp only [hs, ↓reduceDIte]
    have hnil : ∀ s ∈ ([] : List (Seg P)),
        overlaps (⟨(Center.seedBounds (xs[j]'(by omega)) (xs[j + 1]'(by omega)) (xs[j + 2]'(by omega))).1,
          (Center.seedBounds (xs[j]'(by omega)) (xs[j + 1]'(by omega)) (xs[j + 2]'(by omega))).2, hs⟩ : Bar P) s.range := by
      simp
    rw [dite_eq_left hnil]
    simp only [Option.some.injEq, exists_eq_left']
    rw [Nat.add_le_add_iff_left, htw _ (xs.drop (j + 3)) n (by simp; omega)]
    simp only [List.getElem_drop, decide_eq_true_eq]
    rfl
  · simp only [hs, ↓reduceDIte]
    constructor
    · intro h; omega
    · rintro ⟨_, hc, _⟩; cases hc

theorem zigzag_not_separated {P : Type u} [LinearOrder P] (z : Zigzag P) {j : Nat}
    (hj : j + 6 ≤ z.val.items.length) :
    (¬ (match Center.window? z.val.items j (j + 3), Center.window? z.val.items (j + 3) (j + 3 + 3) with
      | some a, some b => relPos a.zZone b.zZone = .separatedDown | _, _ => False)) ∧
    (¬ (match Center.window? z.val.items j (j + 3), Center.window? z.val.items (j + 3) (j + 3 + 3) with
      | some a, some b => relPos a.zZone b.zZone = .separatedUp | _, _ => False)) := by
  have h23 := zigzag_adj z (j := j + 2) (by omega)
  constructor
  · intro h
    cases ha : Center.window? z.val.items j (j + 3) with
    | none => simp [ha] at h
    | some a =>
      cases hb : Center.window? z.val.items (j + 3) (j + 3 + 3) with
      | none => simp [ha, hb] at h
      | some b =>
        simp only [ha, hb] at h
        have hpa := zigzag_window3_props z (by omega) ha
        have hpb := zigzag_window3_props z (j := j + 3) (by omega) hb
        have hholds := (Chan.Proofs.OrderIntervals.relPos_holds_iff a.zZone b.zZone .separatedDown).mpr h
        dsimp only [RelPos.Holds, gapDown, gapUp] at hholds
        rw [hpa.2.2.2.2.2.2.2.1, hpb.2.2.2.2.2.2.2.2] at hholds
        have ho2 := (z.val.items[j + 2]'(by omega)).range.ordered
        have ho3 := (z.val.items[j + 3]'(by omega)).range.ordered
        cases hd : (z.val.items[j + 2]'(by omega)).dir with
        | up =>
          have hhi := (h23.1 hd).2
          have hle2 : (z.val.items[j + 2]'(by omega)).range.lo ≤ (z.val.items[j + 3]'(by omega)).range.hi := by
            rw [← hhi]; exact ho2
          exact not_lt_of_ge (le_trans (min_le_right _ _) (le_trans hle2 (le_max_left _ _))) hholds
        | down =>
          have hlo := (h23.2 hd).2
          have hle2 : (z.val.items[j + 2]'(by omega)).range.lo ≤ (z.val.items[j + 3]'(by omega)).range.hi := by
            rw [hlo]; exact ho3
          exact not_lt_of_ge (le_trans (min_le_right _ _) (le_trans hle2 (le_max_left _ _))) hholds
  · intro h
    cases ha : Center.window? z.val.items j (j + 3) with
    | none => simp [ha] at h
    | some a =>
      cases hb : Center.window? z.val.items (j + 3) (j + 3 + 3) with
      | none => simp [ha, hb] at h
      | some b =>
        simp only [ha, hb] at h
        have hpa := zigzag_window3_props z (by omega) ha
        have hpb := zigzag_window3_props z (j := j + 3) (by omega) hb
        have hholds := (Chan.Proofs.OrderIntervals.relPos_holds_iff a.zZone b.zZone .separatedUp).mpr h
        dsimp only [RelPos.Holds, gapUp] at hholds
        rw [hpa.2.2.2.2.2.2.2.2, hpb.2.2.2.2.2.2.2.1] at hholds
        have ho2 := (z.val.items[j + 2]'(by omega)).range.ordered
        have ho3 := (z.val.items[j + 3]'(by omega)).range.ordered
        cases hd : (z.val.items[j + 2]'(by omega)).dir with
        | up =>
          have hhi := (h23.1 hd).2
          have hle1 : (z.val.items[j + 3]'(by omega)).range.lo ≤ (z.val.items[j + 2]'(by omega)).range.hi := by
            rw [hhi]; exact ho3
          exact not_lt_of_ge (le_trans (min_le_left _ _) (le_trans hle1 (le_max_right _ _))) hholds
        | down =>
          have hlo := (h23.2 hd).2
          have hle1 : (z.val.items[j + 3]'(by omega)).range.lo ≤ (z.val.items[j + 2]'(by omega)).range.hi := by
            rw [← hlo]; exact ho2
          exact not_lt_of_ge (le_trans (min_le_left _ _) (le_trans hle1 (le_max_right _ _))) hholds

/-! ## 成核候选定理证明 -/

theorem sm_iff_pSeed_p0_to_pWindow3_p0_proved : sm_iff_pSeed_p0_to_pWindow3_p0 := by
  intro P _ z i _
  exact Chan.Proofs.CenterBasics.canSeedCenter_iff_window3 z.val.items (i + 0)

theorem sm_iff_pSeed_p0_to_pTriple_p0_proved : sm_iff_pSeed_p0_to_pTriple_p0 := by
  intro P _ z i hi
  dsimp only
  simp only [Nat.add_zero]
  have htake : (z.val.items.drop i).take 3 =
      [z.val.items[i]'(by omega), z.val.items[i + 1]'(by omega), z.val.items[i + 2]'(by omega)] := by
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop, List.length_cons, List.length_nil]; omega
    · intro n hn _
      simp only [List.length_take, List.length_drop] at hn
      rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl <;> simp
  rw [htake, List.map_cons, List.map_cons, List.map_cons, List.map_nil]
  unfold Center.CanSeedCenter
  rw [List.getElem?_eq_getElem (by omega : i < z.val.items.length),
      List.getElem?_eq_getElem (by omega : i + 1 < z.val.items.length),
      List.getElem?_eq_getElem (by omega : i + 2 < z.val.items.length)]
  simp only [decide_eq_true_eq]
  rfl

theorem sm_iff_pSeed_p0_to_pEndOverlap_p0_proved : sm_iff_pSeed_p0_to_pEndOverlap_p0 := by
  intro P _ z i hi
  dsimp only
  simp only [Nat.add_zero]
  rw [List.getElem?_eq_getElem (by omega : i < z.val.items.length),
      List.getElem?_eq_getElem (by omega : i + 2 < z.val.items.length)]
  exact zigzag_canSeed_iff_overlaps z hi

theorem sm_iff_pSeed_p0_to_pExtRunGe3_p0_proved : sm_iff_pSeed_p0_to_pExtRunGe3_p0 := by
  intro P _ z i hi
  dsimp only
  simp only [Nat.add_zero]
  rw [Chan.Proofs.CenterBasics.canSeedCenter_iff_window3,
      show (3 : Nat) = 3 + 0 from rfl, extRun_ge_iff z.val.items (n := 0) (by omega)]
  simp [Option.isSome_iff_exists]

theorem sm_implies_pGapDown2_p0_to_nSeed_p0_proved : sm_implies_pGapDown2_p0_to_nSeed_p0 := by
  intro P _ z i hi
  dsimp only
  intro hgap hseed
  simp only [Nat.add_zero] at hgap hseed
  rw [List.getElem?_eq_getElem (by omega : i < z.val.items.length),
      List.getElem?_eq_getElem (by omega : i + 2 < z.val.items.length)] at hgap
  have hov := (zigzag_canSeed_iff_overlaps z hi).mp hseed
  exact ((Chan.Proofs.OrderIntervals.overlaps_iff_not_gap _ _).mp hov).2 hgap

theorem sm_implies_nGapDown2_p0_and_nGapUp2_p0_to_pSeed_p0_proved :
    sm_implies_nGapDown2_p0_and_nGapUp2_p0_to_pSeed_p0 := by
  intro P _ z i hi
  dsimp only
  rintro ⟨hnd, hnu⟩
  simp only [Nat.add_zero] at hnd hnu ⊢
  rw [List.getElem?_eq_getElem (by omega : i < z.val.items.length),
      List.getElem?_eq_getElem (by omega : i + 2 < z.val.items.length)] at hnd hnu
  exact (zigzag_canSeed_iff_overlaps z hi).mpr
    ((Chan.Proofs.OrderIntervals.overlaps_iff_not_gap _ _).mpr ⟨hnu, hnd⟩)

theorem sm_implies_nUp_p0_to_nGapDown2_p0_proved : sm_implies_nUp_p0_to_nGapDown2_p0 := by
  intro P _ z i hi
  dsimp only
  intro hnup hgap
  simp only [Nat.add_zero] at hnup hgap
  rw [List.getElem?_eq_getElem (by omega : i < z.val.items.length)] at hnup hgap
  rw [List.getElem?_eq_getElem (by omega : i + 2 < z.val.items.length)] at hgap
  have hd0 : (z.val.items[i]'(by omega)).dir = .down := by
    cases h : (z.val.items[i]'(by omega)).dir with
    | up => exact False.elim (hnup h)
    | down => rfl
  have h01 := (zigzag_adj z (j := i) (by omega)).2 hd0
  have h12 := (zigzag_adj z (j := i + 1) (by omega)).1 h01.1
  have ho1 := (z.val.items[i + 1]'(by omega)).range.ordered
  have hle : (z.val.items[i]'(by omega)).range.lo ≤ (z.val.items[i + 2]'(by omega)).range.hi := by
    rw [h01.2, ← h12.2]; exact ho1
  exact not_lt_of_ge hle hgap

theorem sm_implies_nExtendsWith_p0_and_pSeed_p0_to_nSeed_p1_proved :
    sm_implies_nExtendsWith_p0_and_pSeed_p0_to_nSeed_p1 := by
  intro P _ z i hi
  dsimp only
  rintro ⟨hnext, hseed0⟩ hseed1
  simp only [Nat.add_zero] at hnext hseed0
  have hw0 := (Chan.Proofs.CenterBasics.canSeedCenter_iff_window3 z.val.items i).mp hseed0
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hw0
  rw [hc, List.getElem?_eq_getElem (by omega : i + 3 < z.val.items.length)] at hnext
  have hpc := zigzag_window3_props z (by omega) hc
  have hov1 := (zigzag_canSeed_iff_overlaps z (j := i + 1) (by omega)).mp hseed1
  have h01 := zigzag_adj z (j := i) (by omega)
  have h12 := zigzag_adj z (j := i + 1) (by omega)
  have h23 := zigzag_adj z (j := i + 2) (by omega)
  apply hnext
  dsimp only [Center.extendsWith]
  rw [Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi,
      hpc.2.2.2.2.1, hpc.2.2.2.2.2.1]
  have hov1' := (Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi _ _).mp hov1
  have ho2 := (z.val.items[i + 2]'(by omega)).range.ordered
  have ho3 := (z.val.items[i + 3]'(by omega)).range.ordered
  cases hd0 : (z.val.items[i]'(by omega)).dir with
  | up =>
    have ⟨hd1, h01hi⟩ := h01.1 hd0
    have ⟨hd2, _⟩ := h12.2 hd1
    have ⟨_, h23hi⟩ := h23.1 hd2
    have hseed0' := (Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi _ _).mp
      ((zigzag_canSeed_iff_overlaps z (by omega)).mp hseed0)
    exact ⟨max_le (by rw [← h23hi]; exact hseed0'.1) (by rw [← h23hi]; exact ho2),
      le_min (by rw [h01hi]; exact hov1'.2) (by rw [h23hi]; exact ho3)⟩
  | down =>
    have ⟨hd1, h01lo⟩ := h01.2 hd0
    have ⟨hd2, _⟩ := h12.1 hd1
    have ⟨_, h23lo⟩ := h23.2 hd2
    have hseed0' := (Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi _ _).mp
      ((zigzag_canSeed_iff_overlaps z (by omega)).mp hseed0)
    exact ⟨max_le (by rw [h01lo]; exact hov1'.1) (by rw [h23lo]; exact ho3),
      le_min (by rw [← h23lo]; exact hseed0'.2) (by rw [← h23lo]; exact ho2)⟩

end

end ChanLab.Mined2634
