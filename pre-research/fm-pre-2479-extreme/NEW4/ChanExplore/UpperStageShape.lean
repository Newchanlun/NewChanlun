import ChanExplore.BlockExtremeClass

namespace ChanExplore.UpperStage

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open ChanExplore.BlockExtreme

section UpperDefinitions

variable {P : Type _} [LinearOrder P]

/-- 底层段列的一个连续分块切点行，每块由主干 `BlockRule.coarsen ... .firstSegment` 真实粗化得到。 -/
structure CutRow (xs : List (Seg P)) (m : Nat) where
  cut : Nat → Nat
  anchored : cut 0 = 0
  strict : ∀ i < m, cut i < cut (i + 1)
  bounded : ∀ i ≤ m, cut i ≤ xs.length
  upper : Fin m → Seg P
  coarsened : ∀ i : Fin m, BlockRule.coarsen xs (cut i) (cut (i + 1)) .firstSegment = some (upper i)

def CutRow.items {xs : List (Seg P)} {m : Nat} (r : CutRow xs m) : List (Seg P) :=
  List.ofFn r.upper

def CutRow.first {xs : List (Seg P)} {m : Nat} (r : CutRow xs m) (i : Fin m) : Seg P :=
  xs[r.cut i]'(lt_of_lt_of_le (r.strict i i.isLt) (r.bounded (i + 1) (by omega)))

def CutRow.last {xs : List (Seg P)} {m : Nat} (r : CutRow xs m) (i : Fin m) : Seg P :=
  xs[r.cut (i + 1) - 1]'(by
    have := r.strict i i.isLt
    have := r.bounded (i + 1) (by omega)
    omega)

/-- 所有非末块长度为奇数。 -/
def OddNonfinal {xs : List (Seg P)} {m : Nat} (r : CutRow xs m) : Prop :=
  ∀ i, i + 1 < m → (r.cut (i + 1) - r.cut i) % 2 = 1

/-- 行内全部块长度为奇数。 -/
def AllOdd {xs : List (Seg P)} {m : Nat} (r : CutRow xs m) : Prop :=
  ∀ i < m, (r.cut (i + 1) - r.cut i) % 2 = 1

/-- 每块粗化段的凸包端点恰好等于底层块首末真实端点。 -/
def HullAtEnds {xs : List (Seg P)} {m : Nat} (r : CutRow xs m) : Prop :=
  ∀ i : Fin m, (r.upper i).zigStart = (r.first i).zigStart ∧
    (r.upper i).zigEnd = (r.last i).zigEnd

/-- 每块的首末真实端点不与首段方向逆向（即 `netRel ≠ .reversed`）。 -/
def NoReversed {xs : List (Seg P)} {m : Nat} (r : CutRow xs m) : Prop :=
  ∀ i : Fin m, match (r.first i).dir with
    | .up => (r.first i).zigStart ≤ (r.last i).zigEnd
    | .down => (r.last i).zigEnd ≤ (r.first i).zigStart

/-- 相邻段区间闭交非空（强接缝不断裂）。 -/
def AdjOverlap (ys : List (Seg P)) : Prop :=
  ∀ ⦃n a b⦄, ys[n]? = some a → ys[n + 1]? = some b → overlaps a.range b.range

/-- 逐对弱接缝单调（升段后接降段时后段高点不低于前段低点，降段后接升段时镜像）。 -/
def PairwiseSeam (ys : List (Seg P)) : Prop :=
  ∀ ⦃n a b⦄, ys[n]? = some a → ys[n + 1]? = some b →
    (a.dir = .up ∧ b.dir = .down → a.range.lo ≤ b.range.hi) ∧
    (a.dir = .down ∧ b.dir = .up → b.range.lo ≤ a.range.hi)

/-- 存在单调缝价链（对应 #2477 预研中的 `SeamMonotone`）：存在缝价位列 `p` 落于相邻两段闭区间交内，且向上段 `p i ≤ p (i+1)`、向下段 `p (i+1) ≤ p i`。 -/
def SeamMonotone (ys : List (Seg P)) : Prop :=
  ys = [] ∨ ∃ p : Nat → P, ∀ ⦃i s⦄, ys[i]? = some s →
    s.range.lo ≤ p i ∧ p i ≤ s.range.hi ∧
    s.range.lo ≤ p (i + 1) ∧ p (i + 1) ≤ s.range.hi ∧
    (match s.dir with | .up => p i ≤ p (i + 1) | .down => p (i + 1) ≤ p i)

end UpperDefinitions

section HierarchyAndB1Theorems

variable {P : Type _} [LinearOrder P]

/-- 层次关系 1：`Joined` 蕴含 `SeamMonotone`。 -/
theorem seamMonotone_of_joined {ys : List (Seg P)} (hj : Joined ys) : SeamMonotone ys := by
  cases ys with
  | nil => exact Or.inl rfl
  | cons a rest =>
    right
    let p : Nat → P := fun i =>
      match i with
      | 0 => a.zigStart
      | k + 1 =>
        match (a :: rest)[k]? with
        | some s => s.zigEnd
        | none => a.zigStart
    refine ⟨p, ?_⟩
    intro i s hi
    have hlo_s : s.range.lo ≤ s.zigStart ∧ s.zigStart ≤ s.range.hi := by
      cases hd : s.dir <;> simp [Seg.zigStart, hd, s.range.ordered]
    have hlo_e : s.range.lo ≤ s.zigEnd ∧ s.zigEnd ≤ s.range.hi := by
      cases hd : s.dir <;> simp [Seg.zigEnd, hd, s.range.ordered]
    have hpi : p i = s.zigStart := by
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        simp [p, hi]
      | succ k =>
        have hk_lt : k + 1 < (a :: rest).length := (List.getElem?_eq_some_iff.mp hi).1
        have hprev : (a :: rest)[k]? = some (a :: rest)[k] := List.getElem?_eq_getElem (by omega)
        simp only [p, hprev]
        exact hj hprev hi
    have hpi1 : p (i + 1) = s.zigEnd := by simp [p, hi]
    rw [hpi, hpi1]
    refine ⟨hlo_s.1, hlo_s.2, hlo_e.1, hlo_e.2, ?_⟩
    cases hd : s.dir <;> simp [Seg.zigStart, Seg.zigEnd, hd, s.range.ordered]

/-- 层次关系 2：`SeamMonotone` 蕴含 `AdjOverlap`。 -/
theorem adjOverlap_of_seamMonotone {ys : List (Seg P)} (hsm : SeamMonotone ys) : AdjOverlap ys := by
  intro n a b ha hb
  rcases hsm with rfl | ⟨p, hp⟩
  · simp at ha
  · have h1 := hp ha
    have h2 := hp hb
    show max a.range.lo b.range.lo ≤ min a.range.hi b.range.hi
    exact le_min (max_le (le_trans h1.2.2.1 h1.2.2.2.1) (le_trans h2.1 h1.2.2.2.1))
                 (max_le (le_trans h1.2.2.1 h2.2.1) (le_trans h2.1 h2.2.1))

/-- 层次关系 3：`AdjOverlap` 蕴含逐对弱接缝单调 `PairwiseSeam`。 -/
theorem pairwiseSeam_of_adjOverlap {ys : List (Seg P)} (hov : AdjOverlap ys) : PairwiseSeam ys := by
  intro n a b ha hb
  have h := hov ha hb
  constructor
  · intro _
    exact le_trans (le_max_left _ _) (le_trans h (min_le_right _ _))
  · intro _
    exact le_trans (le_max_right _ _) (le_trans h (min_le_left _ _))

/-- 底层共端 `Joined` 蕴含 `AdjOverlap`。 -/
theorem adjOverlap_of_joined {xs : List (Seg P)} (hj : Joined xs) : AdjOverlap xs :=
  adjOverlap_of_seamMonotone (seamMonotone_of_joined hj)

private theorem extract_getElem_eq {α : Type _} (xs : List α) (i j n : Nat)
    (hn : n < (xs.extract i j).length) (hin : i + n < xs.length) :
    (xs.extract i j)[n]'hn = xs[i + n]'hin := by
  have heq : xs.extract i j = (xs.drop i).take (j - i) := List.extract_eq_take_drop
  have hn' : n < ((xs.drop i).take (j - i)).length := heq ▸ hn
  calc
    (xs.extract i j)[n]'hn = ((xs.drop i).take (j - i))[n]'hn' := by grind
    _ = (xs.drop i)[n]'(by simp [List.length_drop]; omega) := List.getElem_take
    _ = xs[i + n]'hin := List.getElem_drop

/-- `CutRow` 中第 `i` 块粗化段的方向等于首段方向，且其值域包络首段与末段。 -/
theorem cutRow_upper_dir_and_contains {xs : List (Seg P)} {m : Nat} (r : CutRow xs m) (i : Fin m) :
    (r.upper i).dir = (r.first i).dir ∧
    (r.upper i).range.lo ≤ (r.first i).range.lo ∧ (r.first i).range.hi ≤ (r.upper i).range.hi ∧
    (r.upper i).range.lo ≤ (r.last i).range.lo ∧ (r.last i).range.hi ≤ (r.upper i).range.hi := by
  have hij := r.strict i i.isLt
  have hj := r.bounded (i + 1) (by omega)
  have hc := r.coarsened i
  have hlen : (xs.extract (r.cut i) (r.cut (i + 1))).length = r.cut (i + 1) - r.cut i := by
    simp; omega
  have hne : xs.extract (r.cut i) (r.cut (i + 1)) ≠ [] := by
    intro h; rw [h] at hlen; simp at hlen; omega
  cases hex : xs.extract (r.cut i) (r.cut (i + 1)) with
  | nil => exact False.elim (hne hex)
  | cons a tail =>
    unfold BlockRule.coarsen at hc
    simp only [hij, hj, and_self, ↓reduceIte, hex, Option.some.injEq] at hc
    have ha_eq : a = r.first i := by
      have h0 : (xs.extract (r.cut i) (r.cut (i + 1)))[0]'(by omega) = r.first i := by
        rw [extract_getElem_eq xs (r.cut i) (r.cut (i + 1)) 0 (by omega) (by omega)]
        simp [CutRow.first]
      have h0' : (xs.extract (r.cut i) (r.cut (i + 1)))[0]'(by omega) = a := by simp [hex]
      exact h0'.symm.trans h0
    have hlast_mem : r.last i ∈ a :: tail := by
      have hidx : r.cut (i + 1) - r.cut i - 1 < (xs.extract (r.cut i) (r.cut (i + 1))).length := by omega
      have hget : (xs.extract (r.cut i) (r.cut (i + 1)))[r.cut (i + 1) - r.cut i - 1]'hidx = r.last i := by
        have := extract_getElem_eq xs (r.cut i) (r.cut (i + 1)) (r.cut (i + 1) - r.cut i - 1) hidx (by omega)
        rw [this]; unfold CutRow.last; grind
      rw [← hget, ← hex]
      exact List.getElem_mem hidx
    have hfirst_hull := seg_mem_blockHull (blk := a :: tail) (by simp) (List.mem_cons_self)
    have hlast_hull := seg_mem_blockHull (blk := a :: tail) (by simp) hlast_mem
    rw [← hc]
    refine ⟨by simp [CoarseDirPolicy.dirOf, ha_eq], ?_, ?_, ?_, ?_⟩
    · simpa [blockHull, ha_eq] using hfirst_hull.1
    · simpa [blockHull, ha_eq] using hfirst_hull.2
    · simpa [blockHull] using hlast_hull.1
    · simpa [blockHull] using hlast_hull.2

/-- B.1 定理 1（奇偶律）：底层方向交替时，上层段列方向交替当且仅当所有非末块均为奇数长。 -/
theorem coarsen_alternating_iff_oddNonfinal {xs : List (Seg P)} {m : Nat}
    (r : CutRow xs m) (halt : Alternating xs) :
    Alternating r.items ↔ OddNonfinal r := by
  have hlen_items : r.items.length = m := by simp [CutRow.items]
  constructor
  · intro haltU i hi
    have ha : r.items[i]? = some (r.upper ⟨i, by omega⟩) := by
      simp [CutRow.items, show i < m by omega]
    have hb : r.items[i + 1]? = some (r.upper ⟨i + 1, hi⟩) := by
      simp [CutRow.items, hi]
    have hne : (r.upper ⟨i, by omega⟩).dir ≠ (r.upper ⟨i + 1, hi⟩).dir := haltU ha hb
    rw [(cutRow_upper_dir_and_contains r ⟨i, by omega⟩).1,
        (cutRow_upper_dir_and_contains r ⟨i + 1, hi⟩).1] at hne
    have h0 : 0 < xs.length := by
      have := r.strict i (by omega); have := r.bounded (i + 1) (by omega); omega
    have hci : r.cut i < xs.length := lt_of_lt_of_le (r.strict i (by omega)) (r.bounded (i + 1) (by omega))
    have hci1 : r.cut (i + 1) < xs.length := lt_of_lt_of_le (r.strict (i + 1) hi) (r.bounded (i + 2) (by omega))
    have hdi := alternating_dir_at halt hci h0
    have hdi1 := alternating_dir_at halt hci1 h0
    unfold CutRow.first at hne
    rw [hdi, hdi1] at hne
    by_cases hp1 : r.cut i % 2 = 0 <;> by_cases hp2 : r.cut (i + 1) % 2 = 0
    · simp [hp1, hp2] at hne
    · have := r.strict i (by omega); omega
    · have := r.strict i (by omega); omega
    · simp [hp1, hp2] at hne
  · intro hodd n a b ha hb
    have hn1 : n + 1 < m := by
      have := (List.getElem?_eq_some_iff.mp hb).1
      omega
    have ha' : a = r.upper ⟨n, by omega⟩ := by
      have hget : r.items[n]? = some (r.upper ⟨n, by omega⟩) := by simp [CutRow.items, show n < m by omega]
      exact Option.some.inj (ha.symm.trans hget)
    have hb' : b = r.upper ⟨n + 1, hn1⟩ := by
      have hget : r.items[n + 1]? = some (r.upper ⟨n + 1, hn1⟩) := by simp [CutRow.items, hn1]
      exact Option.some.inj (hb.symm.trans hget)
    subst ha'; subst hb'
    rw [(cutRow_upper_dir_and_contains r ⟨n, by omega⟩).1,
        (cutRow_upper_dir_and_contains r ⟨n + 1, hn1⟩).1]
    have h0 : 0 < xs.length := by
      have := r.strict n (by omega); have := r.bounded (n + 1) (by omega); omega
    have hci : r.cut n < xs.length := lt_of_lt_of_le (r.strict n (by omega)) (r.bounded (n + 1) (by omega))
    have hci1 : r.cut (n + 1) < xs.length := lt_of_lt_of_le (r.strict (n + 1) hn1) (r.bounded (n + 2) (by omega))
    have hdi := alternating_dir_at halt hci h0
    have hdi1 := alternating_dir_at halt hci1 h0
    unfold CutRow.first
    rw [hdi, hdi1]
    have hpar := hodd n hn1
    have hlt := r.strict n (by omega)
    by_cases hp1 : r.cut n % 2 = 0
    · have hp2 : r.cut (n + 1) % 2 ≠ 0 := by omega
      simp only [hp1, hp2, ↓reduceIte]
      cases xs[0].dir <;> decide
    · have hp2 : r.cut (n + 1) % 2 = 0 := by omega
      simp only [hp1, hp2, ↓reduceIte]
      cases xs[0].dir <;> decide

/-- B.1 推论：底层交替且全奇数块必保上层方向交替。 -/
theorem allOdd_implies_alternating_of_alt {xs : List (Seg P)} {m : Nat}
    (r : CutRow xs m) (halt : Alternating xs) (hodd : AllOdd r) :
    Alternating r.items :=
  (coarsen_alternating_iff_oddNonfinal r halt).mpr (fun i hi => hodd i (by omega))

/-- B.1 定理 2（凸包相邻重叠的逐层遗传性）：无论奇块偶块，只要下层满足 `AdjOverlap`，整块凸包粗化后的上层恒满足 `AdjOverlap` 与逐对弱接缝单调 `PairwiseSeam`。 -/
theorem coarsen_preserves_adjOverlap {xs : List (Seg P)} {m : Nat}
    (r : CutRow xs m) (hov : AdjOverlap xs) :
    AdjOverlap r.items ∧ PairwiseSeam r.items := by
  have hovU : AdjOverlap r.items := by
    intro n a b ha hb
    have hn1 : n + 1 < m := by
      have := (List.getElem?_eq_some_iff.mp hb).1
      simp only [CutRow.items, List.length_ofFn] at this; exact this
    have ha' : a = r.upper ⟨n, by omega⟩ := by
      have hget : r.items[n]? = some (r.upper ⟨n, by omega⟩) := by simp [CutRow.items, show n < m by omega]
      exact Option.some.inj (ha.symm.trans hget)
    have hb' : b = r.upper ⟨n + 1, hn1⟩ := by
      have hget : r.items[n + 1]? = some (r.upper ⟨n + 1, hn1⟩) := by simp [CutRow.items, hn1]
      exact Option.some.inj (hb.symm.trans hget)
    subst ha'; subst hb'
    have h1 := cutRow_upper_dir_and_contains r ⟨n, by omega⟩
    have h2 := cutRow_upper_dir_and_contains r ⟨n + 1, hn1⟩
    have hlt_last : r.cut (n + 1) - 1 < xs.length := by
      have := r.strict n (by omega); have := r.bounded (n + 1) (by omega); omega
    have hlt_next : r.cut (n + 1) < xs.length :=
      lt_of_lt_of_le (r.strict (n + 1) hn1) (r.bounded (n + 2) (by omega))
    have hpos : 0 < r.cut (n + 1) := by have := r.strict n (by omega); omega
    have hlast_get : xs[r.cut (n + 1) - 1]? = some (r.last ⟨n, by omega⟩) := by
      rw [List.getElem?_eq_getElem hlt_last]; rfl
    have hnext_get : xs[r.cut (n + 1) - 1 + 1]? = some (r.first ⟨n + 1, hn1⟩) := by
      have heq : r.cut (n + 1) - 1 + 1 = r.cut (n + 1) := by omega
      simp only [heq, CutRow.first]
      exact List.getElem?_eq_getElem hlt_next
    have hseam := hov hlast_get hnext_get
    -- `(r.last n).range ⊆ (r.upper n).range` 且 `(r.first (n+1)).range ⊆ (r.upper (n+1)).range`
    unfold overlaps at hseam ⊢
    exact le_trans (max_le (le_trans h1.2.2.2.1 (le_max_left _ _)) (le_trans h2.2.1 (le_max_right _ _)))
      (le_trans hseam (le_min (le_trans (min_le_left _ _) h1.2.2.2.2) (le_trans (min_le_right _ _) h2.2.2.1)))
  exact ⟨hovU, pairwiseSeam_of_adjOverlap hovU⟩

/-- B.1 推论：底层共端（`Joined`）上任意粗化（含偶数块）恒满足 `AdjOverlap` 与逐对弱接缝单调 `PairwiseSeam`。 -/
theorem coarsen_adjOverlap_of_joined {xs : List (Seg P)} {m : Nat}
    (r : CutRow xs m) (hj : Joined xs) :
    AdjOverlap r.items ∧ PairwiseSeam r.items :=
  coarsen_preserves_adjOverlap r (adjOverlap_of_joined hj)

/-- B.1 定理 3（强缝单调充分条件）：底层共端且每块不逆向（`NoReversed`，如所有 3 段成核块）时，上层恒满足 `SeamMonotone`。 -/
theorem coarsen_seamMonotone_of_noReversed {xs : List (Seg P)} {m : Nat}
    (r : CutRow xs m) (hj : Joined xs) (hnrev : NoReversed r) :
    SeamMonotone r.items := by
  match m with
  | 0 => exact Or.inl (by simp [CutRow.items])
  | m' + 1 =>
    right
    let p : Nat → P := fun i =>
      if hi : i < m' + 1 then (r.first ⟨i, hi⟩).zigStart
      else (r.last ⟨m', by omega⟩).zigEnd
    refine ⟨p, ?_⟩
    intro i s hs
    have hi : i < m' + 1 := by
      have := (List.getElem?_eq_some_iff.mp hs).1
      simp only [CutRow.items, List.length_ofFn] at this; exact this
    have hs_eq : s = r.upper ⟨i, hi⟩ := by
      have hget : r.items[i]? = some (r.upper ⟨i, hi⟩) := by
        unfold CutRow.items
        rw [List.getElem?_ofFn]
        simp [hi]
      exact Option.some.inj (hs.symm.trans hget)
    subst hs_eq
    have hcont := cutRow_upper_dir_and_contains r ⟨i, hi⟩
    have hpi : p i = (r.first ⟨i, hi⟩).zigStart := by simp [p, hi]
    have hpi1 : p (i + 1) = (r.last ⟨i, hi⟩).zigEnd := by
      by_cases hi1 : i + 1 < m' + 1
      · simp only [p, hi1, ↓reduceDIte]
        have hpos : 0 < r.cut (i + 1) := by have := r.strict i hi; omega
        have hlt_last : r.cut (i + 1) - 1 < xs.length := by
          have := r.bounded (i + 1) (by omega); omega
        have hlt_next : r.cut (i + 1) < xs.length :=
          lt_of_lt_of_le (r.strict (i + 1) hi1) (r.bounded (i + 2) (by omega))
        have hlast_get : xs[r.cut (i + 1) - 1]? = some (r.last ⟨i, hi⟩) := by
          rw [List.getElem?_eq_getElem hlt_last]; rfl
        have hnext_get : xs[r.cut (i + 1) - 1 + 1]? = some (r.first ⟨i + 1, hi1⟩) := by
          have heq : r.cut (i + 1) - 1 + 1 = r.cut (i + 1) := by omega
          simp only [heq, CutRow.first]
          exact List.getElem?_eq_getElem hlt_next
        exact (hj hlast_get hnext_get).symm
      · simp only [p, hi1, ↓reduceDIte]
        have him : m' = i := by omega
        have heq_idx : (⟨m', by omega⟩ : Fin (m' + 1)) = ⟨i, hi⟩ := Fin.ext him
        rw [heq_idx]
    have hfs : (r.first ⟨i, hi⟩).range.lo ≤ (r.first ⟨i, hi⟩).zigStart ∧
        (r.first ⟨i, hi⟩).zigStart ≤ (r.first ⟨i, hi⟩).range.hi := by
      cases hd : (r.first ⟨i, hi⟩).dir <;> simp [Seg.zigStart, hd, (r.first ⟨i, hi⟩).range.ordered]
    have hle : (r.last ⟨i, hi⟩).range.lo ≤ (r.last ⟨i, hi⟩).zigEnd ∧
        (r.last ⟨i, hi⟩).zigEnd ≤ (r.last ⟨i, hi⟩).range.hi := by
      cases hd : (r.last ⟨i, hi⟩).dir <;> simp [Seg.zigEnd, hd, (r.last ⟨i, hi⟩).range.ordered]
    rw [hpi, hpi1, hcont.1]
    exact ⟨le_trans hcont.2.1 hfs.1, le_trans hfs.2 hcont.2.2.1,
           le_trans hcont.2.2.2.1 hle.1, le_trans hle.2 hcont.2.2.2.2,
           hnrev ⟨i, hi⟩⟩

/-- B.1 定理 4（共端充分条件）：底层共端且 `HullAtEnds` 成立时，上层段列共端。 -/
theorem coarsen_joined_of_hullAtEnds {xs : List (Seg P)} {m : Nat}
    (r : CutRow xs m) (hj : Joined xs) (hhe : HullAtEnds r) :
    Joined r.items := by
  intro n a b ha hb
  have hn1 : n + 1 < m := by
    have := (List.getElem?_eq_some_iff.mp hb).1
    simp only [CutRow.items, List.length_ofFn] at this; exact this
  have ha' : a = r.upper ⟨n, by omega⟩ := by
    have hget : r.items[n]? = some (r.upper ⟨n, by omega⟩) := by simp [CutRow.items, show n < m by omega]
    exact Option.some.inj (ha.symm.trans hget)
  have hb' : b = r.upper ⟨n + 1, hn1⟩ := by
    have hget : r.items[n + 1]? = some (r.upper ⟨n + 1, hn1⟩) := by simp [CutRow.items, hn1]
    exact Option.some.inj (hb.symm.trans hget)
  subst ha'; subst hb'
  rw [(hhe ⟨n, by omega⟩).2, (hhe ⟨n + 1, hn1⟩).1]
  have hpos : 0 < r.cut (n + 1) := by have := r.strict n (by omega); omega
  have hlt_last : r.cut (n + 1) - 1 < xs.length := by
    have := r.bounded (n + 1) (by omega); omega
  have hlt_next : r.cut (n + 1) < xs.length :=
    lt_of_lt_of_le (r.strict (n + 1) hn1) (r.bounded (n + 2) (by omega))
  have hlast_get : xs[r.cut (n + 1) - 1]? = some (r.last ⟨n, by omega⟩) := by
    rw [List.getElem?_eq_getElem hlt_last]; rfl
  have hnext_get : xs[r.cut (n + 1) - 1 + 1]? = some (r.first ⟨n + 1, hn1⟩) := by
    have heq : r.cut (n + 1) - 1 + 1 = r.cut (n + 1) := by omega
    simp only [heq, CutRow.first]
    exact List.getElem?_eq_getElem hlt_next
  exact hj hlast_get hnext_get

/-- B.2 长度下界定理：底层共端上仅 2 块（`m ≤ 2`）粗化时，无论奇偶与逆向，`SeamMonotone` 恒成立（故破坏 `SeamMonotone` 至少需要 3 块）。 -/
theorem coarsen_seamMonotone_of_le_two {xs : List (Seg P)} {m : Nat}
    (r : CutRow xs m) (hj : Joined xs) (hm : m ≤ 2) :
    SeamMonotone r.items := by
  match m with
  | 0 => exact Or.inl (by simp [CutRow.items])
  | 1 =>
    right
    let s0 := r.upper ⟨0, by omega⟩
    let p : Nat → P := fun i =>
      if i = 0 then s0.zigStart else s0.zigEnd
    refine ⟨p, ?_⟩
    intro i s hs
    have hi0 : i = 0 := by
      have := (List.getElem?_eq_some_iff.mp hs).1
      simp only [CutRow.items, List.length_ofFn] at this; omega
    subst hi0
    have hs_eq : s = s0 := by
      have hget : r.items[0]? = some s0 := by simp [CutRow.items, s0]
      exact Option.some.inj (hs.symm.trans hget)
    subst hs_eq
    cases hd : s0.dir <;> simp [p, Seg.zigStart, Seg.zigEnd, hd, s0.range.ordered]
  | 2 =>
    right
    let s0 := r.upper ⟨0, by omega⟩
    let s1 := r.upper ⟨1, by omega⟩
    have hov : overlaps s0.range s1.range := by
      have h := (coarsen_adjOverlap_of_joined r hj).1
      exact h (n := 0) (a := s0) (b := s1) (by simp [CutRow.items, s0]) (by simp [CutRow.items, s1])
    let mid : P := max s0.range.lo s1.range.lo
    have hmid_s0_lo : s0.range.lo ≤ mid := le_max_left _ _
    have hmid_s1_lo : s1.range.lo ≤ mid := le_max_right _ _
    have hmid_s0_hi : mid ≤ s0.range.hi := le_trans hov (min_le_left _ _)
    have hmid_s1_hi : mid ≤ s1.range.hi := le_trans hov (min_le_right _ _)
    let p : Nat → P := fun i =>
      match i with
      | 0 => s0.zigStart
      | 1 => mid
      | _ => s1.zigEnd
    refine ⟨p, ?_⟩
    intro i s hs
    have hi : i = 0 ∨ i = 1 := by
      have := (List.getElem?_eq_some_iff.mp hs).1
      simp only [CutRow.items, List.length_ofFn] at this; omega
    rcases hi with rfl | rfl
    · have hs_eq : s = s0 := Option.some.inj (hs.symm.trans (by simp [CutRow.items, s0]))
      subst hs_eq
      cases hd : s0.dir <;>
        simp [p, Seg.zigStart, hd, s0.range.ordered, hmid_s0_lo, hmid_s0_hi]
    · have hs_eq : s = s1 := Option.some.inj (hs.symm.trans (by simp [CutRow.items, s1]))
      subst hs_eq
      cases hd : s1.dir <;>
        simp [p, Seg.zigEnd, hd, s1.range.ordered, hmid_s1_lo, hmid_s1_hi]

/-- 辅助引理：若连续三段满足 `s0.hi < s2.lo` 且 `s1.dir = .down`（或 `s2.hi < s0.lo` 且 `s1.dir = .up`），则 `¬ SeamMonotone`。 -/
theorem not_seamMonotone_of_mid_down_jump {ys : List (Seg P)} {s0 s1 s2 : Seg P}
    (h0 : ys[0]? = some s0) (h1 : ys[1]? = some s1) (h2 : ys[2]? = some s2)
    (hd : s1.dir = .down) (hgap : s0.range.hi < s2.range.lo) :
    ¬ SeamMonotone ys := by
  intro hsm
  rcases hsm with rfl | ⟨p, hp⟩
  · simp at h0
  · have hp0 := hp h0
    have hp1 := hp h1
    have hp2 := hp h2
    have hle1 : p 1 ≤ s0.range.hi := hp0.2.2.2.1
    have hge2 : s2.range.lo ≤ p 2 := hp2.1
    have hdn : p 2 ≤ p 1 := by simpa [hd] using hp1.2.2.2.2
    exact not_lt_of_ge (le_trans hge2 (le_trans hdn hle1)) hgap

theorem not_seamMonotone_of_mid_up_drop {ys : List (Seg P)} {s0 s1 s2 : Seg P}
    (h0 : ys[0]? = some s0) (h1 : ys[1]? = some s1) (h2 : ys[2]? = some s2)
    (hd : s1.dir = .up) (hgap : s2.range.hi < s0.range.lo) :
    ¬ SeamMonotone ys := by
  intro hsm
  rcases hsm with rfl | ⟨p, hp⟩
  · simp at h0
  · have hp0 := hp h0
    have hp1 := hp h1
    have hp2 := hp h2
    have hge1 : s0.range.lo ≤ p 1 := hp0.2.2.1
    have hle2 : p 2 ≤ s2.range.hi := hp2.2.1
    have hup : p 1 ≤ p 2 := by simpa [hd] using hp1.2.2.2.2
    exact not_lt_of_ge (le_trans hge1 (le_trans hup hle2)) hgap

end HierarchyAndB1Theorems

section MultiBlockWitnesses

/-- 从规范塔提取第 1 层粗化段列。 -/
def level1Of {r : BlockRule.{0}} {base : AltSeq Int} (t : LevelTower r .firstSegment base) :
    Option (List (Seg Int)) :=
  match t.stages? with
  | some ([_], top) => some top.items
  | some (_ :: (st1, _) :: _, _) => some st1.items
  | _ => none

/-- 构造双层切点塔（深度 2：底层 + 第 1 层 + 第 2 层）。 -/
def mkTower2 (r : BlockRule.{0}) (base : AltSeq Int)
    (row0 row1 : CutChain base.items.length)
    (hnest : ∀ j ∈ row1.marks, j ∈ row0.marks)
    (hanch0 : row0.anchoredZero) (hanch1 : row1.anchoredZero)
    (hreal : (realize .firstSegment (Stage.bottom base) [row0.marks, row1.marks]).isSome = true) :
    LevelTower r .firstSegment base :=
  ⟨⟨[row0, row1], by
      intro p hp; simp at hp; subst hp; exact hnest⟩,
   by
      intro row hrow; simp at hrow
      rcases hrow with rfl | rfl
      · exact hanch0
      · exact hanch1,
   hreal⟩

/-- 从列表构造 `AltSeq Int` 与 `Zigzag Int` 的可判定桥接。 -/
private theorem isChain_of_cb {α : Type _} {R : α → α → Prop} [DecidableRel R]
    {xs : List α} (h : chainBool (fun a b => decide (R a b)) xs = true) : xs.IsChain R := by
  rw [List.isChain_iff_getElem]
  intro i hi
  unfold chainBool at h
  have hlt_zip : i < (xs.zip xs.tail).length := by
    simp [List.length_zip, List.length_tail]; omega
  have hmem : (xs.zip xs.tail)[i]'hlt_zip ∈ xs.zip xs.tail := List.getElem_mem hlt_zip
  have hdec := List.all_eq_true.mp h _ hmem
  simp only [List.getElem_zip, List.getElem_tail, decide_eq_true_eq] at hdec
  exact hdec

private theorem joined_zip_of_cb {xs : List (Seg Int)}
    (h : chainBool (fun a b => decide (a.zigEnd = b.zigStart)) xs = true) :
    ∀ p ∈ xs.zip xs.tail, p.1.zigEnd = p.2.zigStart := by
  intro p hp
  have hd := List.all_eq_true.mp h p hp
  exact of_decide_eq_true hd

/-- B.1 见证 1（全奇数块、共端成立）：`sameLevelRule 0` 两块标准 3 段规范塔，第 1 层同时满足 `Alternating ∧ SeamMonotone ∧ Joined`。 -/
def base_B1_odd_joined : Zigzag Int :=
  mkZigzag [0, 2, 1, 3, 1, 2, 0] (isChain_of_cb (by decide +kernel)) (joined_zip_of_cb (by decide +kernel))

def tower_B1_odd_joined : LevelTower rSameLevel0 .firstSegment base_B1_odd_joined.val :=
  mkTower1 rSameLevel0 base_B1_odd_joined.val
    (mkCutChain _ [0, 3, 6] (by decide) (isChain_of_cb (by decide)) (by decide))
    rfl (by decide +kernel)

theorem wit_B1_odd_joined_canonical :
    ValidDecomp tower_B1_odd_joined = true ∧
    IsLocalCanonical tower_B1_odd_joined = true ∧
    tower_B1_odd_joined.cuts = [[0, 3, 6]] := by
  exact ⟨by decide +kernel, by decide +kernel, rfl⟩

theorem wit_B1_odd_joined_props :
    ∃ ys, level1Of tower_B1_odd_joined = some ys ∧
      Alternating ys ∧ SeamMonotone ys ∧ Joined ys := by
  have hys : level1Of tower_B1_odd_joined =
      some [⟨.up, ⟨0, 3, by decide⟩, ⟨0, 3, by decide⟩⟩,
            ⟨.down, ⟨0, 3, by decide⟩, ⟨3, 6, by decide⟩⟩] := by decide +kernel
  refine ⟨_, hys, ?_, ?_, ?_⟩
  · intro n a b ha hb
    match n with
    | 0 => simp at ha hb; rw [← ha, ← hb]; decide
    | n + 1 => simp at hb
  · apply seamMonotone_of_joined
    intro n a b ha hb
    match n with
    | 0 => simp at ha hb; rw [← ha, ← hb]; rfl
    | n + 1 => simp at hb
  · intro n a b ha hb
    match n with
    | 0 => simp at ha hb; rw [← ha, ← hb]; rfl
    | n + 1 => simp at hb

/-- B.1 见证 2（全奇数块、不共端）：`sameLevelRule 0` 两块 3 段规范塔（6 段底层，最短 2 块成核见证），全奇数长、`Alternating ∧ SeamMonotone`，但 `¬ Joined`。 -/
def base_B1_odd_not_joined : Zigzag Int :=
  mkZigzag [0, 3, 1, 2, 0, 1, 0] (isChain_of_cb (by decide +kernel)) (joined_zip_of_cb (by decide +kernel))

def tower_B1_odd_not_joined : LevelTower rSameLevel0 .firstSegment base_B1_odd_not_joined.val :=
  mkTower1 rSameLevel0 base_B1_odd_not_joined.val
    (mkCutChain _ [0, 3, 6] (by decide) (isChain_of_cb (by decide)) (by decide))
    rfl (by decide +kernel)

theorem wit_B1_odd_not_joined_canonical :
    ValidDecomp tower_B1_odd_not_joined = true ∧
    IsLocalCanonical tower_B1_odd_not_joined = true ∧
    tower_B1_odd_not_joined.cuts = [[0, 3, 6]] := by
  exact ⟨by decide +kernel, by decide +kernel, rfl⟩

theorem wit_B1_odd_not_joined_props :
    ∃ ys, level1Of tower_B1_odd_not_joined = some ys ∧
      Alternating ys ∧ AdjOverlap ys ∧ PairwiseSeam ys ∧ ¬ Joined ys := by
  have hys : level1Of tower_B1_odd_not_joined =
      some [⟨.up, ⟨0, 3, by decide⟩, ⟨0, 3, by decide⟩⟩,
            ⟨.down, ⟨0, 2, by decide⟩, ⟨3, 6, by decide⟩⟩] := by decide +kernel
  refine ⟨_, hys, ?_, ?_, ?_, ?_⟩
  · intro n a b ha hb
    match n with
    | 0 => simp at ha hb; rw [← ha, ← hb]; decide
    | n + 1 => simp at hb
  · intro n a b ha hb
    match n with
    | 0 => simp at ha hb; rw [← ha, ← hb]; decide
    | n + 1 => simp at hb
  · intro n a b ha hb
    match n with
    | 0 => simp at ha hb; rw [← ha, ← hb]; decide
    | n + 1 => simp at hb
  · intro hj
    have := hj (n := 0) rfl rfl
    simp [Seg.zigEnd, Seg.zigStart] at this

/-- B.1 见证 3a（无上限规则：第 0 层全奇数长 `[5, 5, 5]` 却打破第 1 层 `SeamMonotone`）：因中间块为 5 段奇数逆向块，`ys` 保持 `Alternating ∧ AdjOverlap ∧ PairwiseSeam`，但 `¬ SeamMonotone ∧ ¬ Joined`。 -/
def base_B1_odd_break_sm_NC : Zigzag Int :=
  mkZigzag [0, 4, 2, 4, 2, 6, 5, 14, 10, 12, 8, 9, 7, 8, 7, 10, 9]
    (isChain_of_cb (by decide +kernel)) (joined_zip_of_cb (by decide +kernel))

def tower_B1_odd_break_sm_NC : LevelTower rNoCap .firstSegment base_B1_odd_break_sm_NC.val :=
  mkTower1 rNoCap base_B1_odd_break_sm_NC.val
    (mkCutChain _ [0, 5, 10, 15] (by decide) (isChain_of_cb (by decide)) (by decide))
    rfl (by decide +kernel)

theorem wit_B1_odd_break_sm_NC_canonical :
    ValidDecomp tower_B1_odd_break_sm_NC = true ∧
    IsLocalCanonical tower_B1_odd_break_sm_NC = true ∧
    tower_B1_odd_break_sm_NC.cuts = [[0, 5, 10, 15]] := by
  exact ⟨by decide +kernel, by decide +kernel, rfl⟩

theorem wit_B1_odd_break_sm_NC_props :
    ∃ ys, level1Of tower_B1_odd_break_sm_NC = some ys ∧
      Alternating ys ∧ AdjOverlap ys ∧ PairwiseSeam ys ∧ ¬ SeamMonotone ys ∧ ¬ Joined ys := by
  have hys : level1Of tower_B1_odd_break_sm_NC =
      some [⟨.up, ⟨0, 6, by decide⟩, ⟨0, 5, by decide⟩⟩,
            ⟨.down, ⟨5, 14, by decide⟩, ⟨5, 10, by decide⟩⟩,
            ⟨.up, ⟨7, 10, by decide⟩, ⟨10, 15, by decide⟩⟩] := by decide +kernel
  refine ⟨_, hys, ?_, ?_, ?_, ?_, ?_⟩
  · intro n a b ha hb
    match n with
    | 0 => simp at ha hb; rw [← ha, ← hb]; decide
    | 1 => simp at ha hb; rw [← ha, ← hb]; decide
    | n + 2 => simp at hb
  · intro n a b ha hb
    match n with
    | 0 => simp at ha hb; rw [← ha, ← hb]; decide
    | 1 => simp at ha hb; rw [← ha, ← hb]; decide
    | n + 2 => simp at hb
  · intro n a b ha hb
    match n with
    | 0 => simp at ha hb; rw [← ha, ← hb]; decide
    | 1 => simp at ha hb; rw [← ha, ← hb]; decide
    | n + 2 => simp at hb
  · exact not_seamMonotone_of_mid_down_jump rfl rfl rfl rfl (by decide)
  · intro hj
    have := hj (n := 0) rfl rfl
    simp [Seg.zigEnd, Seg.zigStart] at this

/-- B.1 见证 3b（默认九段规则：第 0 层全奇数长 `[3, 9, 3]` 却打破第 1 层 `SeamMonotone`）：`ys` 保持 `Alternating ∧ AdjOverlap ∧ PairwiseSeam`，但 `¬ SeamMonotone ∧ ¬ Joined`。 -/
def base_B1_odd_break_sm_C9 : Zigzag Int :=
  mkZigzag [0, 6, 2, 8, 7, 16, 12, 14, 12, 18, 15, 17, 15, 19, 17, 21, 20]
    (isChain_of_cb (by decide +kernel)) (joined_zip_of_cb (by decide +kernel))

def tower_B1_odd_break_sm_C9 : LevelTower rCarryNine .firstSegment base_B1_odd_break_sm_C9.val :=
  mkTower1 rCarryNine base_B1_odd_break_sm_C9.val
    (mkCutChain _ [0, 3, 12, 15] (by decide) (isChain_of_cb (by decide)) (by decide))
    rfl (by decide +kernel)

theorem wit_B1_odd_break_sm_C9_canonical :
    ValidDecomp tower_B1_odd_break_sm_C9 = true ∧
    IsLocalCanonical tower_B1_odd_break_sm_C9 = true ∧
    tower_B1_odd_break_sm_C9.cuts = [[0, 3, 12, 15]] := by
  exact ⟨by decide +kernel, by decide +kernel, rfl⟩

theorem wit_B1_odd_break_sm_C9_props :
    ∃ ys, level1Of tower_B1_odd_break_sm_C9 = some ys ∧
      Alternating ys ∧ AdjOverlap ys ∧ PairwiseSeam ys ∧ ¬ SeamMonotone ys ∧ ¬ Joined ys := by
  have hys : level1Of tower_B1_odd_break_sm_C9 =
      some [⟨.up, ⟨0, 8, by decide⟩, ⟨0, 3, by decide⟩⟩,
            ⟨.down, ⟨7, 18, by decide⟩, ⟨3, 12, by decide⟩⟩,
            ⟨.up, ⟨15, 21, by decide⟩, ⟨12, 15, by decide⟩⟩] := by decide +kernel
  refine ⟨_, hys, ?_, ?_, ?_, ?_, ?_⟩
  · intro n a b ha hb
    match n with
    | 0 => simp at ha hb; rw [← ha, ← hb]; decide
    | 1 => simp at ha hb; rw [← ha, ← hb]; decide
    | n + 2 => simp at hb
  · intro n a b ha hb
    match n with
    | 0 => simp at ha hb; rw [← ha, ← hb]; decide
    | 1 => simp at ha hb; rw [← ha, ← hb]; decide
    | n + 2 => simp at hb
  · intro n a b ha hb
    match n with
    | 0 => simp at ha hb; rw [← ha, ← hb]; decide
    | 1 => simp at ha hb; rw [← ha, ← hb]; decide
    | n + 2 => simp at hb
  · exact not_seamMonotone_of_mid_down_jump rfl rfl rfl rfl (by decide)
  · intro hj
    have := hj (n := 0) rfl rfl
    simp [Seg.zigEnd, Seg.zigStart] at this

/-- B.1 见证 4（高层 `depth = 1` 全奇数长 `[3, 3]` 却在 `depth = 2` 打破 `Alternating`）：下层（第 0 层）含 1 个偶数块（长度 4）致第 1 层已不交替，即使第 1 层按 `sameLevelRule 1 rCarryNine` 全按奇数长度 3 切块，第 2 层仍出现同向相邻段 `[up, up]`。 -/
abbrev rSameLevel1C9 : BlockRule.{0} := sameLevelRule 1 rCarryNine

def base_B1_depth1_allOdd_breaks_d2_alt : Zigzag Int :=
  mkZigzag [20, 22, 20, 22, 10, 14, 11, 17, 16, 18, 10, 12, 11, 16, 14, 15, 10, 12, 11, 16, 14]
    (isChain_of_cb (by decide +kernel)) (joined_zip_of_cb (by decide +kernel))

def tower_B1_depth1_allOdd_breaks_d2_alt :
    LevelTower rSameLevel1C9 .firstSegment base_B1_depth1_allOdd_breaks_d2_alt.val :=
  mkTower2 rSameLevel1C9 base_B1_depth1_allOdd_breaks_d2_alt.val
    (mkCutChain _ [0, 4, 7, 10, 13, 16, 19] (by decide) (isChain_of_cb (by decide)) (by decide))
    (mkCutChain _ [0, 10, 19] (by decide) (isChain_of_cb (by decide)) (by decide))
    (by decide) rfl rfl (by decide +kernel)

theorem wit_B1_depth1_allOdd_breaks_d2_alt :
    ValidDecomp tower_B1_depth1_allOdd_breaks_d2_alt = true ∧
    IsLocalCanonical tower_B1_depth1_allOdd_breaks_d2_alt = true ∧
    ∃ top, (tower_B1_depth1_allOdd_breaks_d2_alt.stages?.map Prod.snd) = some top ∧
      top.items.length = 2 ∧ ¬ Alternating top.items := by
  have hval : ValidDecomp tower_B1_depth1_allOdd_breaks_d2_alt = true := by decide +kernel
  have hcan : IsLocalCanonical tower_B1_depth1_allOdd_breaks_d2_alt = true := by decide +kernel
  have htop : (tower_B1_depth1_allOdd_breaks_d2_alt.stages?.map (fun p => p.2.items)) =
      some [⟨.up, ⟨10, 22, by decide⟩, ⟨0, 10, by decide⟩⟩,
            ⟨.up, ⟨10, 16, by decide⟩, ⟨10, 19, by decide⟩⟩] := by decide +kernel
  refine ⟨hval, hcan, ?_⟩
  cases hs : tower_B1_depth1_allOdd_breaks_d2_alt.stages? with
  | none => simp [hs] at htop
  | some p =>
    simp only [hs, Option.map_some, Option.some.injEq] at htop
    refine ⟨p.2, by simp, by rw [htop]; rfl, ?_⟩
    rw [htop]
    intro halt
    have := halt (n := 0) rfl rfl
    exact this rfl

/-! ### B.2 含偶数长块的最坏情形与最短见证 -/

/-- B.2 下界定理：若某 `CutRow` 含至少一个非末偶数成核块（长度 ≥ 4），则底层总段数至少为 5；若其后紧跟另一成核块（长度 ≥ 3），则底层总段数至少为 7。 -/
theorem even_seeded_min_lengths {P : Type _} [LinearOrder P] {xs : List (Seg P)} {m : Nat}
    (r : CutRow xs m) {i : Nat} (hi : i + 1 < m)
    (heven : 4 ≤ r.cut (i + 1) - r.cut i) :
    5 ≤ xs.length ∧ (3 ≤ r.cut (i + 2) - r.cut (i + 1) → 7 ≤ xs.length) := by
  have h1 : r.cut (i + 1) < r.cut (i + 2) := by
    have := r.strict (i + 1) hi
    simpa [Nat.add_assoc] using this
  have h2 := r.bounded (i + 2) (by omega)
  exact ⟨by omega, fun h3 => by omega⟩

/-- B.2 见证 1（自由 `CutRow` 绝对最短 5 段见证，达到理论下界 `4 + 1 = 5`）：`[0, 4)` 与 `[4, 5)` 粗化后同向相邻且不共端（`¬ Alternating ∧ ¬ Joined`）。 -/
def xs_B2_min5 : List (Seg Int) := polyI [0, 2, 1, 2, 1, 2]

def row_B2_min5 : CutRow xs_B2_min5 2 where
  cut := fun i => if i = 0 then 0 else if i = 1 then 4 else 5
  anchored := rfl
  strict := fun i hi => by
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> decide
  bounded := fun i hi => by
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  upper := fun i => if i.val = 0 then ⟨.up, ⟨0, 2, by decide⟩, ⟨0, 4, by decide⟩⟩
    else ⟨.up, ⟨1, 2, by decide⟩, ⟨4, 5, by decide⟩⟩
  coarsened := fun i => by
    have : i = ⟨0, by decide⟩ ∨ i = ⟨1, by decide⟩ := by
      rcases i with ⟨v, hv⟩; have : v = 0 ∨ v = 1 := by omega
      rcases this with rfl | rfl <;> simp
    rcases this with rfl | rfl <;> decide +kernel

theorem wit_B2_min5_props :
    xs_B2_min5.length = 5 ∧ Alternating xs_B2_min5 ∧ Joined xs_B2_min5 ∧
    ¬ Alternating row_B2_min5.items ∧ ¬ Joined row_B2_min5.items := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · have hc := isChain_of_cb (xs := xs_B2_min5) (R := fun a b => a.dir ≠ b.dir) (by decide +kernel)
    intro n a b ha hb
    have hn1 := (List.getElem?_eq_some_iff.mp hb).1
    have ha' : xs_B2_min5[n] = a := Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans ha)
    have hb' : xs_B2_min5[n + 1] = b := Option.some.inj ((List.getElem?_eq_getElem hn1).symm.trans hb)
    rw [← ha', ← hb']; exact List.isChain_iff_getElem.mp hc n hn1
  · have hc := isChain_of_cb (xs := xs_B2_min5) (R := fun a b => a.zigEnd = b.zigStart) (by decide +kernel)
    intro n a b ha hb
    have hn1 := (List.getElem?_eq_some_iff.mp hb).1
    have ha' : xs_B2_min5[n] = a := Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans ha)
    have hb' : xs_B2_min5[n + 1] = b := Option.some.inj ((List.getElem?_eq_getElem hn1).symm.trans hb)
    rw [← ha', ← hb']; exact List.isChain_iff_getElem.mp hc n hn1
  · intro halt
    have h0 : row_B2_min5.items[0]? = some (row_B2_min5.upper ⟨0, by decide⟩) := by decide
    have h1 : row_B2_min5.items[1]? = some (row_B2_min5.upper ⟨1, by decide⟩) := by decide
    exact halt h0 h1 rfl
  · intro hj
    have h0 : row_B2_min5.items[0]? = some (row_B2_min5.upper ⟨0, by decide⟩) := by decide
    have h1 : row_B2_min5.items[1]? = some (row_B2_min5.upper ⟨1, by decide⟩) := by decide
    have := hj h0 h1
    simp [row_B2_min5, Seg.zigEnd, Seg.zigStart] at this

/-- B.2 见证 2a（默认九段规范塔最短同向相邻+不共端见证，8 段底层，切点 `[0, 4, 7]`，块长 `[4, 3]`）：打破 `Alternating` 与 `Joined`。 -/
def base_B2_alt_C9 : Zigzag Int :=
  mkZigzag [5, 6, 2, 4, 0, 1, 0, 5, 2]
    (isChain_of_cb (by decide +kernel)) (joined_zip_of_cb (by decide +kernel))

def tower_B2_alt_C9 : LevelTower rCarryNine .firstSegment base_B2_alt_C9.val :=
  mkTower1 rCarryNine base_B2_alt_C9.val
    (mkCutChain _ [0, 4, 7] (by decide) (isChain_of_cb (by decide)) (by decide))
    rfl (by decide +kernel)

theorem wit_B2_alt_C9_props :
    base_B2_alt_C9.val.items.length = 8 ∧
    ValidDecomp tower_B2_alt_C9 = true ∧
    IsLocalCanonical tower_B2_alt_C9 = true ∧
    ∃ ys, level1Of tower_B2_alt_C9 = some ys ∧ ¬ Alternating ys ∧ ¬ Joined ys := by
  have hys : level1Of tower_B2_alt_C9 =
      some [⟨.up, ⟨0, 6, by decide⟩, ⟨0, 4, by decide⟩⟩,
            ⟨.up, ⟨0, 5, by decide⟩, ⟨4, 7, by decide⟩⟩] := by decide +kernel
  refine ⟨rfl, by decide +kernel, by decide +kernel, _, hys, ?_, ?_⟩
  · intro halt; exact halt (n := 0) rfl rfl rfl
  · intro hj; have := hj (n := 0) rfl rfl; simp [Seg.zigEnd, Seg.zigStart] at this

/-- B.2 见证 2b（无上限规则规范塔最短同向相邻+不共端见证，9 段底层，切点 `[0, 4, 8]`，块长 `[4, 4]`）：打破 `Alternating` 与 `Joined`。 -/
def base_B2_alt_NC : Zigzag Int :=
  mkZigzag [4, 5, 2, 4, 2, 3, 1, 2, 0, 1]
    (isChain_of_cb (by decide +kernel)) (joined_zip_of_cb (by decide +kernel))

def tower_B2_alt_NC : LevelTower rNoCap .firstSegment base_B2_alt_NC.val :=
  mkTower1 rNoCap base_B2_alt_NC.val
    (mkCutChain _ [0, 4, 8] (by decide) (isChain_of_cb (by decide)) (by decide))
    rfl (by decide +kernel)

theorem wit_B2_alt_NC_props :
    base_B2_alt_NC.val.items.length = 9 ∧
    ValidDecomp tower_B2_alt_NC = true ∧
    IsLocalCanonical tower_B2_alt_NC = true ∧
    ∃ ys, level1Of tower_B2_alt_NC = some ys ∧ ¬ Alternating ys ∧ ¬ Joined ys := by
  have hys : level1Of tower_B2_alt_NC =
      some [⟨.up, ⟨2, 5, by decide⟩, ⟨0, 4, by decide⟩⟩,
            ⟨.up, ⟨0, 3, by decide⟩, ⟨4, 8, by decide⟩⟩] := by decide +kernel
  refine ⟨rfl, by decide +kernel, by decide +kernel, _, hys, ?_, ?_⟩
  · intro halt; exact halt (n := 0) rfl rfl rfl
  · intro hj; have := hj (n := 0) rfl rfl; simp [Seg.zigEnd, Seg.zigStart] at this

/-- B.2 见证 3a（默认九段规范塔最坏情况，11 段底层，切点 `[0, 3, 7, 10]`，块长 `[3, 4, 3]`）：同时打破 `Alternating`、`SeamMonotone` 与 `Joined`（且 `AdjOverlap` 仍恒成立）。 -/
def base_B2_worst_C9 : Zigzag Int :=
  mkZigzag [20, 14, 18, 12, 13, 10, 11, 2, 5, 3, 7, 6]
    (isChain_of_cb (by decide +kernel)) (joined_zip_of_cb (by decide +kernel))

def tower_B2_worst_C9 : LevelTower rCarryNine .firstSegment base_B2_worst_C9.val :=
  mkTower1 rCarryNine base_B2_worst_C9.val
    (mkCutChain _ [0, 3, 7, 10] (by decide) (isChain_of_cb (by decide)) (by decide))
    rfl (by decide +kernel)

theorem wit_B2_worst_C9_props :
    base_B2_worst_C9.val.items.length = 11 ∧
    ValidDecomp tower_B2_worst_C9 = true ∧
    IsLocalCanonical tower_B2_worst_C9 = true ∧
    ∃ ys, level1Of tower_B2_worst_C9 = some ys ∧
      ¬ Alternating ys ∧ ¬ SeamMonotone ys ∧ ¬ Joined ys ∧ AdjOverlap ys := by
  have hys : level1Of tower_B2_worst_C9 =
      some [⟨.down, ⟨12, 20, by decide⟩, ⟨0, 3, by decide⟩⟩,
            ⟨.up, ⟨2, 13, by decide⟩, ⟨3, 7, by decide⟩⟩,
            ⟨.up, ⟨2, 7, by decide⟩, ⟨7, 10, by decide⟩⟩] := by decide +kernel
  refine ⟨rfl, by decide +kernel, by decide +kernel, _, hys, ?_, ?_, ?_, ?_⟩
  · intro halt; exact halt (n := 1) rfl rfl rfl
  · exact not_seamMonotone_of_mid_up_drop rfl rfl rfl rfl (by decide)
  · intro hj; have := hj (n := 0) rfl rfl; simp [Seg.zigEnd, Seg.zigStart] at this
  · intro n a b ha hb
    match n with
    | 0 => simp at ha hb; rw [← ha, ← hb]; decide
    | 1 => simp at ha hb; rw [← ha, ← hb]; decide
    | n + 2 => simp at hb

/-- B.2 见证 3b（无上限规则规范塔最坏情况，15 段底层，切点 `[0, 5, 9, 14]`，块长 `[5, 4, 5]`）：同时打破 `Alternating`、`SeamMonotone` 与 `Joined`。 -/
def base_B2_worst_NC : Zigzag Int :=
  mkZigzag [14, 12, 13, 12, 13, 10, 11, 8, 10, 2, 4, 2, 3, 2, 5, 4]
    (isChain_of_cb (by decide +kernel)) (joined_zip_of_cb (by decide +kernel))

def tower_B2_worst_NC : LevelTower rNoCap .firstSegment base_B2_worst_NC.val :=
  mkTower1 rNoCap base_B2_worst_NC.val
    (mkCutChain _ [0, 5, 9, 14] (by decide) (isChain_of_cb (by decide)) (by decide))
    rfl (by decide +kernel)

theorem wit_B2_worst_NC_props :
    base_B2_worst_NC.val.items.length = 15 ∧
    ValidDecomp tower_B2_worst_NC = true ∧
    IsLocalCanonical tower_B2_worst_NC = true ∧
    ∃ ys, level1Of tower_B2_worst_NC = some ys ∧
      ¬ Alternating ys ∧ ¬ SeamMonotone ys ∧ ¬ Joined ys ∧ AdjOverlap ys := by
  have hys : level1Of tower_B2_worst_NC =
      some [⟨.down, ⟨10, 14, by decide⟩, ⟨0, 5, by decide⟩⟩,
            ⟨.up, ⟨2, 11, by decide⟩, ⟨5, 9, by decide⟩⟩,
            ⟨.up, ⟨2, 5, by decide⟩, ⟨9, 14, by decide⟩⟩] := by decide +kernel
  refine ⟨rfl, by decide +kernel, by decide +kernel, _, hys, ?_, ?_, ?_, ?_⟩
  · intro halt; exact halt (n := 1) rfl rfl rfl
  · exact not_seamMonotone_of_mid_up_drop rfl rfl rfl rfl (by decide)
  · intro hj; have := hj (n := 0) rfl rfl; simp [Seg.zigEnd, Seg.zigStart] at this
  · intro n a b ha hb
    match n with
    | 0 => simp at ha hb; rw [← ha, ← hb]; decide
    | 1 => simp at ha hb; rw [← ha, ← hb]; decide
    | n + 2 => simp at hb

end MultiBlockWitnesses

/-! ## B.3 替代粗化方案的数学对照（不重开 #2296 裁定第 4 项） -/
section AlternativeCoarsening

variable {P : Type _} [LinearOrder P]

/-- 方案 M1（纯首尾端点区间，丢弃内部凸包极值）：方向取首段或净方向（平端沿首段以保镜像等变）。 -/
def netDirWithTie (d0 : Dir) (p0 pn : P) : Dir :=
  if p0 < pn then .up else if pn < p0 then .down else d0

def endpointBar (p0 pn : P) : Bar P :=
  ⟨min p0 pn, max p0 pn, le_trans (min_le_left _ _) (le_max_left _ _)⟩

/-- M1a：区间取首尾端点 `[min p0 pn, max p0 pn]`，方向取首段方向。 -/
def coarsenM1a (xs : List (Seg P)) (i j : Nat) : Option (Seg P) :=
  if i < j ∧ j ≤ xs.length then
    match hblk : xs.extract i j with
    | [] => none
    | a :: tail =>
      let last := (a :: tail).getLast (by simp)
      some ⟨a.dir, endpointBar a.zigStart last.zigEnd,
        tail.foldl (fun src s => src.join s.source) a.source⟩
  else none

/-- M1b：区间取首尾端点 `[min p0 pn, max p0 pn]`，方向取净方向（平端回落首段）。 -/
def coarsenM1b (xs : List (Seg P)) (i j : Nat) : Option (Seg P) :=
  if i < j ∧ j ≤ xs.length then
    match hblk : xs.extract i j with
    | [] => none
    | a :: tail =>
      let last := (a :: tail).getLast (by simp)
      some ⟨netDirWithTie a.dir a.zigStart last.zigEnd, endpointBar a.zigStart last.zigEnd,
        tail.foldl (fun src s => src.join s.source) a.source⟩
  else none

/-- 方案 M2（双轨分离载体 `RichSeg`）：同时记录真实起止价 `(entry, exit)` 与整块凸包 `hull`。 -/
structure RichSeg (P : Type _) [LinearOrder P] where
  dir : Dir
  entry : P
  exit : P
  hull : Bar P
  entryInHull : hull.lo ≤ entry ∧ entry ≤ hull.hi
  exitInHull : hull.lo ≤ exit ∧ exit ≤ hull.hi
  source : Span
  deriving DecidableEq

/-- `RichSeg` 真实端点共端谓词。 -/
def RichActualJoined (rs : List (RichSeg P)) : Prop :=
  ∀ ⦃n a b⦄, rs[n]? = some a → rs[n + 1]? = some b → a.exit = b.entry

/-- `RichSeg` 方向与真实端点一致（等价于 `DirectedEndpoints.directed`）。 -/
def RichDirected (rs : List (RichSeg P)) : Prop :=
  ∀ r ∈ rs, match r.dir with | .up => r.entry ≤ r.exit | .down => r.exit ≤ r.entry

/-- `RichSeg` 方向交替谓词。 -/
def RichAlternating (rs : List (RichSeg P)) : Prop :=
  ∀ ⦃n a b⦄, rs[n]? = some a → rs[n + 1]? = some b → a.dir ≠ b.dir

/-- 将 `CutRow` 的各块用 M1a（首尾区间 + 首段方向）粗化。 -/
def rowM1a {xs : List (Seg P)} {m : Nat} (r : CutRow xs m) : List (Seg P) :=
  List.ofFn fun i : Fin m =>
    ⟨(r.first i).dir, endpointBar (r.first i).zigStart (r.last i).zigEnd, (r.upper i).source⟩

/-- 将 `CutRow` 的各块用 M1b（首尾区间 + 净方向）粗化。 -/
def rowM1b {xs : List (Seg P)} {m : Nat} (r : CutRow xs m) : List (Seg P) :=
  List.ofFn fun i : Fin m =>
    ⟨netDirWithTie (r.first i).dir (r.first i).zigStart (r.last i).zigEnd,
      endpointBar (r.first i).zigStart (r.last i).zigEnd, (r.upper i).source⟩

/-- 将 `CutRow` 的各块用 M2a（`RichSeg` + 首段方向 + 整块凸包）粗化。 -/
def rowM2a {xs : List (Seg P)} {m : Nat} (r : CutRow xs m) : List (RichSeg P) :=
  List.ofFn fun i : Fin m =>
    let hc := cutRow_upper_dir_and_contains r i
    let hfs : (r.first i).range.lo ≤ (r.first i).zigStart ∧
        (r.first i).zigStart ≤ (r.first i).range.hi := by
      cases hd : (r.first i).dir <;> simp [Seg.zigStart, hd, (r.first i).range.ordered]
    let hle : (r.last i).range.lo ≤ (r.last i).zigEnd ∧
        (r.last i).zigEnd ≤ (r.last i).range.hi := by
      cases hd : (r.last i).dir <;> simp [Seg.zigEnd, hd, (r.last i).range.ordered]
    ⟨(r.first i).dir, (r.first i).zigStart, (r.last i).zigEnd, (r.upper i).range,
      ⟨le_trans hc.2.1 hfs.1, le_trans hfs.2 hc.2.2.1⟩,
      ⟨le_trans hc.2.2.2.1 hle.1, le_trans hle.2 hc.2.2.2.2⟩,
      (r.upper i).source⟩

/-- 将 `CutRow` 的各块用 M2b（`RichSeg` + 净方向 + 整块凸包）粗化。 -/
def rowM2b {xs : List (Seg P)} {m : Nat} (r : CutRow xs m) : List (RichSeg P) :=
  List.ofFn fun i : Fin m =>
    let hc := cutRow_upper_dir_and_contains r i
    let hfs : (r.first i).range.lo ≤ (r.first i).zigStart ∧
        (r.first i).zigStart ≤ (r.first i).range.hi := by
      cases hd : (r.first i).dir <;> simp [Seg.zigStart, hd, (r.first i).range.ordered]
    let hle : (r.last i).range.lo ≤ (r.last i).zigEnd ∧
        (r.last i).zigEnd ≤ (r.last i).range.hi := by
      cases hd : (r.last i).dir <;> simp [Seg.zigEnd, hd, (r.last i).range.ordered]
    ⟨netDirWithTie (r.first i).dir (r.first i).zigStart (r.last i).zigEnd,
      (r.first i).zigStart, (r.last i).zigEnd, (r.upper i).range,
      ⟨le_trans hc.2.1 hfs.1, le_trans hfs.2 hc.2.2.1⟩,
      ⟨le_trans hc.2.2.2.1 hle.1, le_trans hle.2 hc.2.2.2.2⟩,
      (r.upper i).source⟩

private theorem cutRow_seam_eq {xs : List (Seg P)} {m : Nat} (r : CutRow xs m)
    (hj : Joined xs) {n : Nat} (hn1 : n + 1 < m) :
    (r.last ⟨n, by omega⟩).zigEnd = (r.first ⟨n + 1, hn1⟩).zigStart := by
  have hpos : 0 < r.cut (n + 1) := by have := r.strict n (by omega); omega
  have hlt_last : r.cut (n + 1) - 1 < xs.length := by
    have := r.bounded (n + 1) (by omega); omega
  have hlt_next : r.cut (n + 1) < xs.length :=
    lt_of_lt_of_le (r.strict (n + 1) hn1) (r.bounded (n + 2) (by omega))
  have hlast_get : xs[r.cut (n + 1) - 1]? = some (r.last ⟨n, by omega⟩) := by
    rw [List.getElem?_eq_getElem hlt_last]; rfl
  have hnext_get : xs[r.cut (n + 1) - 1 + 1]? = some (r.first ⟨n + 1, hn1⟩) := by
    have heq : r.cut (n + 1) - 1 + 1 = r.cut (n + 1) := by omega
    simp only [heq, CutRow.first]
    exact List.getElem?_eq_getElem hlt_next
  exact hj hlast_get hnext_get

/-- B.3 定理 1（M1a 性质）：在 `NoReversed` 下，M1a 无需 `HullAtEnds` 即恒保 `Joined` 与 `SeamMonotone`，且 `Alternating` 与 M0 相同（当且仅当 `OddNonfinal`）。 -/
theorem m1a_joined_and_seam_of_noReversed {xs : List (Seg P)} {m : Nat}
    (r : CutRow xs m) (hj : Joined xs) (hnrev : NoReversed r) :
    Joined (rowM1a r) ∧ SeamMonotone (rowM1a r) := by
  have hJ : Joined (rowM1a r) := by
    intro n a b ha hb
    have hn1 : n + 1 < m := by
      have := (List.getElem?_eq_some_iff.mp hb).1
      simp only [rowM1a, List.length_ofFn] at this; exact this
    have ha' : a = ⟨(r.first ⟨n, by omega⟩).dir,
        endpointBar (r.first ⟨n, by omega⟩).zigStart (r.last ⟨n, by omega⟩).zigEnd,
        (r.upper ⟨n, by omega⟩).source⟩ :=
      Option.some.inj (ha.symm.trans (by simp [rowM1a, show n < m by omega]))
    have hb' : b = ⟨(r.first ⟨n + 1, hn1⟩).dir,
        endpointBar (r.first ⟨n + 1, hn1⟩).zigStart (r.last ⟨n + 1, hn1⟩).zigEnd,
        (r.upper ⟨n + 1, hn1⟩).source⟩ :=
      Option.some.inj (hb.symm.trans (by simp [rowM1a, hn1]))
    subst ha'; subst hb'
    have h1 := hnrev ⟨n, by omega⟩
    have h2 := hnrev ⟨n + 1, hn1⟩
    have he1 : (⟨(r.first ⟨n, by omega⟩).dir,
        endpointBar (r.first ⟨n, by omega⟩).zigStart (r.last ⟨n, by omega⟩).zigEnd,
        (r.upper ⟨n, by omega⟩).source⟩ : Seg P).zigEnd = (r.last ⟨n, by omega⟩).zigEnd := by
      cases hd : (r.first ⟨n, by omega⟩).dir <;> simp only [Seg.zigEnd, endpointBar, hd] at h1 ⊢
      · exact max_eq_right h1
      · exact min_eq_right h1
    have hs2 : (⟨(r.first ⟨n + 1, hn1⟩).dir,
        endpointBar (r.first ⟨n + 1, hn1⟩).zigStart (r.last ⟨n + 1, hn1⟩).zigEnd,
        (r.upper ⟨n + 1, hn1⟩).source⟩ : Seg P).zigStart = (r.first ⟨n + 1, hn1⟩).zigStart := by
      cases hd : (r.first ⟨n + 1, hn1⟩).dir <;> simp only [Seg.zigStart, endpointBar, hd] at h2 ⊢
      · exact min_eq_left h2
      · exact max_eq_left h2
    rw [he1, hs2]
    exact cutRow_seam_eq r hj hn1
  exact ⟨hJ, seamMonotone_of_joined hJ⟩

/-- B.3 定理 2（M1b 性质）：无论奇偶块还是逆向块，只要底层 `Joined`，M1b 恒无条件保 `Joined` 与 `SeamMonotone`（以及 `AdjOverlap`、`PairwiseSeam`）。 -/
theorem m1b_always_joined_and_seamMonotone {xs : List (Seg P)} {m : Nat}
    (r : CutRow xs m) (hj : Joined xs) :
    Joined (rowM1b r) ∧ SeamMonotone (rowM1b r) ∧ AdjOverlap (rowM1b r) ∧ PairwiseSeam (rowM1b r) := by
  have hJ : Joined (rowM1b r) := by
    intro n a b ha hb
    have hn1 : n + 1 < m := by
      have := (List.getElem?_eq_some_iff.mp hb).1
      simp only [rowM1b, List.length_ofFn] at this; exact this
    have ha' : a = ⟨netDirWithTie (r.first ⟨n, by omega⟩).dir (r.first ⟨n, by omega⟩).zigStart (r.last ⟨n, by omega⟩).zigEnd,
        endpointBar (r.first ⟨n, by omega⟩).zigStart (r.last ⟨n, by omega⟩).zigEnd,
        (r.upper ⟨n, by omega⟩).source⟩ :=
      Option.some.inj (ha.symm.trans (by simp [rowM1b, show n < m by omega]))
    have hb' : b = ⟨netDirWithTie (r.first ⟨n + 1, hn1⟩).dir (r.first ⟨n + 1, hn1⟩).zigStart (r.last ⟨n + 1, hn1⟩).zigEnd,
        endpointBar (r.first ⟨n + 1, hn1⟩).zigStart (r.last ⟨n + 1, hn1⟩).zigEnd,
        (r.upper ⟨n + 1, hn1⟩).source⟩ :=
      Option.some.inj (hb.symm.trans (by simp [rowM1b, hn1]))
    subst ha'; subst hb'
    have hend : ∀ (d0 : Dir) (p0 pn : P) (src : Span),
        (⟨netDirWithTie d0 p0 pn, endpointBar p0 pn, src⟩ : Seg P).zigEnd = pn := by
      intro d0 p0 pn src
      unfold netDirWithTie
      by_cases h1 : p0 < pn
      · simp [h1, Seg.zigEnd, endpointBar, le_of_lt h1]
      · by_cases h2 : pn < p0
        · simp [h1, h2, Seg.zigEnd, endpointBar, le_of_lt h2]
        · have heq : p0 = pn := le_antisymm (le_of_not_gt h2) (le_of_not_gt h1)
          cases d0 <;> simp [heq, Seg.zigEnd, endpointBar]
    have hstart : ∀ (d0 : Dir) (p0 pn : P) (src : Span),
        (⟨netDirWithTie d0 p0 pn, endpointBar p0 pn, src⟩ : Seg P).zigStart = p0 := by
      intro d0 p0 pn src
      unfold netDirWithTie
      by_cases h1 : p0 < pn
      · simp [h1, Seg.zigStart, endpointBar, le_of_lt h1]
      · by_cases h2 : pn < p0
        · simp [h1, h2, Seg.zigStart, endpointBar, le_of_lt h2]
        · have heq : p0 = pn := le_antisymm (le_of_not_gt h2) (le_of_not_gt h1)
          cases d0 <;> simp [heq, Seg.zigStart, endpointBar]
    rw [hend, hstart]
    exact cutRow_seam_eq r hj hn1
  have hsm := seamMonotone_of_joined hJ
  have hov := adjOverlap_of_seamMonotone hsm
  exact ⟨hJ, hsm, hov, pairwiseSeam_of_adjOverlap hov⟩

/-- B.3 定理 3（M2a 性质：双轨 `RichSeg` + 首段方向）：无条件保真实端点共端 `RichActualJoined`、整块凸包与 `RichAlternating ↔ OddNonfinal`。 -/
theorem m2a_always_actualJoined_and_alt_iff {xs : List (Seg P)} {m : Nat}
    (r : CutRow xs m) (halt : Alternating xs) (hj : Joined xs) :
    RichActualJoined (rowM2a r) ∧ (RichAlternating (rowM2a r) ↔ OddNonfinal r) := by
  refine ⟨?_, ?_⟩
  · intro n a b ha hb
    have hn1 : n + 1 < m := by
      have := (List.getElem?_eq_some_iff.mp hb).1
      simp only [rowM2a, List.length_ofFn] at this; exact this
    have ha_exit : a.exit = (r.last ⟨n, by omega⟩).zigEnd := by
      have hget : (rowM2a r)[n]? = some ((rowM2a r)[n]'(by simp [rowM2a]; omega)) :=
        List.getElem?_eq_getElem (by simp [rowM2a]; omega)
      have heq := Option.some.inj (ha.symm.trans hget)
      simp [heq, rowM2a]
    have hb_entry : b.entry = (r.first ⟨n + 1, hn1⟩).zigStart := by
      have hget : (rowM2a r)[n + 1]? = some ((rowM2a r)[n + 1]'(by simp [rowM2a]; omega)) :=
        List.getElem?_eq_getElem (by simp [rowM2a]; omega)
      have heq := Option.some.inj (hb.symm.trans hget)
      simp [heq, rowM2a]
    rw [ha_exit, hb_entry]
    exact cutRow_seam_eq r hj hn1
  · rw [← coarsen_alternating_iff_oddNonfinal r halt]
    constructor
    · intro hra n a b ha hb
      have hn1 : n + 1 < m := by
        have := (List.getElem?_eq_some_iff.mp hb).1
        simp only [CutRow.items, List.length_ofFn] at this; exact this
      have ha' : a = r.upper ⟨n, by omega⟩ := Option.some.inj (ha.symm.trans (by simp [CutRow.items, show n < m by omega]))
      have hb' : b = r.upper ⟨n + 1, hn1⟩ := Option.some.inj (hb.symm.trans (by simp [CutRow.items, hn1]))
      subst ha'; subst hb'
      rw [(cutRow_upper_dir_and_contains r ⟨n, by omega⟩).1,
          (cutRow_upper_dir_and_contains r ⟨n + 1, hn1⟩).1]
      have h0 : (rowM2a r)[n]? = some ((rowM2a r)[n]'(by simp [rowM2a]; omega)) :=
        List.getElem?_eq_getElem (by simp [rowM2a]; omega)
      have h1 : (rowM2a r)[n + 1]? = some ((rowM2a r)[n + 1]'(by simp [rowM2a]; omega)) :=
        List.getElem?_eq_getElem (by simp [rowM2a]; omega)
      simpa [rowM2a] using hra h0 h1
    · intro haU n a b ha hb
      have hn1 : n + 1 < m := by
        have := (List.getElem?_eq_some_iff.mp hb).1
        simp only [rowM2a, List.length_ofFn] at this; exact this
      have ha_dir : a.dir = (r.first ⟨n, by omega⟩).dir := by
        have hget := List.getElem?_eq_getElem (l := rowM2a r) (i := n) (by simp [rowM2a]; omega)
        have heq := Option.some.inj (ha.symm.trans hget)
        simp [heq, rowM2a]
      have hb_dir : b.dir = (r.first ⟨n + 1, hn1⟩).dir := by
        have hget := List.getElem?_eq_getElem (l := rowM2a r) (i := n + 1) (by simp [rowM2a]; omega)
        have heq := Option.some.inj (hb.symm.trans hget)
        simp [heq, rowM2a]
      rw [ha_dir, hb_dir, ← (cutRow_upper_dir_and_contains r ⟨n, by omega⟩).1,
          ← (cutRow_upper_dir_and_contains r ⟨n + 1, hn1⟩).1]
      exact haU (n := n) (by simp [CutRow.items, show n < m by omega]) (by simp [CutRow.items, hn1])

/-- B.3 定理 4（M2b 性质：双轨 `RichSeg` + 净方向）：同时无条件保真实端点共端 `RichActualJoined`、方向端点一致 `RichDirected` 与整块凸包。 -/
theorem m2b_always_actualJoined_and_directed {xs : List (Seg P)} {m : Nat}
    (r : CutRow xs m) (hj : Joined xs) :
    RichActualJoined (rowM2b r) ∧ RichDirected (rowM2b r) := by
  refine ⟨?_, ?_⟩
  · intro n a b ha hb
    have hn1 : n + 1 < m := by
      have := (List.getElem?_eq_some_iff.mp hb).1
      simp only [rowM2b, List.length_ofFn] at this; exact this
    have ha_exit : a.exit = (r.last ⟨n, by omega⟩).zigEnd := by
      have hget := List.getElem?_eq_getElem (l := rowM2b r) (i := n) (by simp [rowM2b]; omega)
      have heq := Option.some.inj (ha.symm.trans hget)
      simp [heq, rowM2b]
    have hb_entry : b.entry = (r.first ⟨n + 1, hn1⟩).zigStart := by
      have hget := List.getElem?_eq_getElem (l := rowM2b r) (i := n + 1) (by simp [rowM2b]; omega)
      have heq := Option.some.inj (hb.symm.trans hget)
      simp [heq, rowM2b]
    rw [ha_exit, hb_entry]
    exact cutRow_seam_eq r hj hn1
  · intro x hx
    simp only [rowM2b, List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx
    dsimp only
    unfold netDirWithTie
    by_cases h1 : (r.first i).zigStart < (r.last i).zigEnd
    · simp [h1, le_of_lt h1]
    · by_cases h2 : (r.last i).zigEnd < (r.first i).zigStart
      · simp [h1, h2, le_of_lt h2]
      · have heq : (r.first i).zigStart = (r.last i).zigEnd :=
          le_antisymm (le_of_not_gt h2) (le_of_not_gt h1)
        cases (r.first i).dir <;> simp [heq]

/-! ### B.3 各替代方案的代价反例见证 -/

/-- 代价 1（M1a 与 M1b 丢弃内部凸包极值）：在 3 段块 `[1, 3, 0, 2]` 上，真实凸包为 `[0, 3]`，而首尾端点区间仅为 `[1, 2]`（丢弃高点 3 与低点 0）。 -/
theorem wit_M1_loses_hull :
    let blk := polyI [1, 3, 0, 2]
    BlockRule.coarsen blk 0 3 .firstSegment = some ⟨.up, ⟨0, 3, by decide⟩, ⟨0, 3, by decide⟩⟩ ∧
    coarsenM1a blk 0 3 = some ⟨.up, ⟨1, 2, by decide⟩, ⟨0, 3, by decide⟩⟩ ∧
    coarsenM1b blk 0 3 = some ⟨.up, ⟨1, 2, by decide⟩, ⟨0, 3, by decide⟩⟩ := by
  decide +kernel

/-- 代价 2（M1b 与 M2b 采用净方向时，即使全奇数块也破坏方向交替）：在全奇数块 `[5, 5, 5]` 折线 `base_B1_odd_break_sm_NC` 上，中间块（5 段向下逆向块）的净方向反转为向上，使上层方向变为 `[up, up, up]`。 -/
def row_B3_allOdd_netDir : CutRow base_B1_odd_break_sm_NC.val.items 3 where
  cut := fun i => match i with | 0 => 0 | 1 => 5 | 2 => 10 | _ => 15
  anchored := rfl
  strict := fun i hi => by
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  bounded := fun i hi => by
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  upper := fun i => match i.val with
    | 0 => ⟨.up, ⟨0, 6, by decide⟩, ⟨0, 5, by decide⟩⟩
    | 1 => ⟨.down, ⟨5, 14, by decide⟩, ⟨5, 10, by decide⟩⟩
    | _ => ⟨.up, ⟨7, 10, by decide⟩, ⟨10, 15, by decide⟩⟩
  coarsened := fun i => by
    have : i = ⟨0, by decide⟩ ∨ i = ⟨1, by decide⟩ ∨ i = ⟨2, by decide⟩ := by
      rcases i with ⟨v, hv⟩
      have : v = 0 ∨ v = 1 ∨ v = 2 := by omega
      rcases this with rfl | rfl | rfl <;> simp
    rcases this with rfl | rfl | rfl <;> decide +kernel

theorem wit_M1b_M2b_break_alt_even_allOdd :
    AllOdd row_B3_allOdd_netDir ∧
    ¬ Alternating (rowM1b row_B3_allOdd_netDir) ∧
    ¬ RichAlternating (rowM2b row_B3_allOdd_netDir) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  · intro halt
    have h0 : (rowM1b row_B3_allOdd_netDir)[0]?.map Seg.dir = some .up := by decide +kernel
    have h1 : (rowM1b row_B3_allOdd_netDir)[1]?.map Seg.dir = some .up := by decide +kernel
    cases g0 : (rowM1b row_B3_allOdd_netDir)[0]? with
    | none => simp [g0] at h0
    | some a =>
      cases g1 : (rowM1b row_B3_allOdd_netDir)[1]? with
      | none => simp [g1] at h1
      | some b =>
        simp [g0] at h0; simp [g1] at h1
        exact halt g0 g1 (h0.trans h1.symm)
  · intro halt
    have h0 : (rowM2b row_B3_allOdd_netDir)[0]?.map RichSeg.dir = some .up := by decide +kernel
    have h1 : (rowM2b row_B3_allOdd_netDir)[1]?.map RichSeg.dir = some .up := by decide +kernel
    cases g0 : (rowM2b row_B3_allOdd_netDir)[0]? with
    | none => simp [g0] at h0
    | some a =>
      cases g1 : (rowM2b row_B3_allOdd_netDir)[1]? with
      | none => simp [g1] at h1
      | some b =>
        simp [g0] at h0; simp [g1] at h1
        exact halt g0 g1 (h0.trans h1.symm)

/-- 代价 3（M2a 与 M1a 采用首段方向时，逆向块违反 `RichDirected` / `Joined`）：同一全奇数行 `row_B3_allOdd_netDir` 的中间块（向下逆向 `6 → 8`）使 `¬ RichDirected (rowM2a ...)` 且 `¬ Joined (rowM1a ...)`。 -/
theorem wit_M2a_breaks_directed_and_M1a_breaks_joined :
    AllOdd row_B3_allOdd_netDir ∧
    ¬ RichDirected (rowM2a row_B3_allOdd_netDir) ∧
    ¬ Joined (rowM1a row_B3_allOdd_netDir) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  · intro hdir
    have h1 : (rowM2a row_B3_allOdd_netDir)[1]? =
        some ⟨.down, 6, 8, ⟨5, 14, by decide⟩, by decide, by decide, ⟨5, 10, by decide⟩⟩ := by
      decide +kernel
    have hmem : ⟨.down, 6, 8, ⟨5, 14, by decide⟩, by decide, by decide, ⟨5, 10, by decide⟩⟩ ∈
        rowM2a row_B3_allOdd_netDir := List.mem_of_getElem? h1
    have := hdir _ hmem
    simp at this
  · intro hj
    have h0 : (rowM1a row_B3_allOdd_netDir)[0]? =
        some ⟨.up, ⟨0, 6, by decide⟩, ⟨0, 5, by decide⟩⟩ := by decide +kernel
    have h1 : (rowM1a row_B3_allOdd_netDir)[1]? =
        some ⟨.down, ⟨6, 8, by decide⟩, ⟨5, 10, by decide⟩⟩ := by decide +kernel
    have := hj h0 h1
    simp [Seg.zigEnd, Seg.zigStart] at this

end AlternativeCoarsening

end ChanExplore.UpperStage

