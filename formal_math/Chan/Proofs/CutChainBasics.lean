module

public import Chan.Defs.Alt.CutChain

/-!
# 切点链的块分解、层状族、多级地址与块数界

本模块定义单行块列表 `blocksOf`、跨行块列表 `allBlocks` 与相邻行三倍覆盖谓词 `ThreeFold`，证明单行块数与端点界、跨行层状性和 `MultiAddress` 的索引性质。相邻行三倍覆盖给出相邻行块数界；若首行每块另至少跨三个原始段，则有逐层块数界；若所考察行还有块，则有深度界。
-/

namespace Chan.Proofs.CutChainBasics

open Chan.Defs.Alt

@[expose] public section

/-! ## 辅助定义 -/

/-- 一行切点的相邻两点构成的左闭右开块。 -/
def blocksOf {n : Nat} (row : CutChain n) : List (Nat × Nat) :=
  row.marks.zip row.marks.tail

/-- 各行的块依行序拼接。 -/
def allBlocks {n : Nat} (cuts : NestedCuts n) : List (Nat × Nat) :=
  cuts.rows.flatMap blocksOf

/-- 按 `cuts.rows` 的顺序，后一行（上一级）的每个块，至少包含前一行（下一级）的三个块。 -/
def ThreeFold {n : Nat} (cuts : NestedCuts n) : Prop :=
  ∀ p ∈ cuts.rows.zip cuts.rows.tail, ∀ b ∈ blocksOf p.2,
    3 ≤ ((blocksOf p.1).filter (fun c => decide (b.1 ≤ c.1 ∧ c.2 ≤ b.2))).length

end

/-! ## 私有辅助引理 -/

private theorem zip_tail_length {α : Type*} (l : List α) :
    (l.zip l.tail).length = l.length - 1 := by
  cases l with
  | nil => simp
  | cons a t => simp

private theorem getElem?_zip_tail_eq_some {α : Type*} (l : List α) (k : Nat) (b : α × α) :
    (l.zip l.tail)[k]? = some b ↔ l[k]? = some b.1 ∧ l[k + 1]? = some b.2 := by
  induction l generalizing k with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons c u =>
      cases k with
      | zero =>
        cases b
        simp
      | succ k =>
        simpa using ih k

private theorem mem_zip_tail_of_isChain {α : Type*} {R : α → α → Prop} {l : List α}
    (h : l.IsChain R) : ∀ b ∈ l.zip l.tail, R b.1 b.2 := by
  induction l with
  | nil => intro b hb; simp at hb
  | cons a t ih =>
    cases t with
    | nil => intro b hb; simp at hb
    | cons c u =>
      rw [List.isChain_cons_cons] at h
      intro b hb
      simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at hb
      rcases hb with rfl | hb
      · exact h.1
      · exact ih h.2 b hb

private theorem mem_snd_of_mem_zip_tail {α : Type*} {l : List α} {b : α × α}
    (hb : b ∈ l.zip l.tail) : b.2 ∈ l := by
  have h2 : b.2 ∈ l.tail := (List.of_mem_zip hb).2
  exact List.mem_of_mem_tail h2

private theorem pairwise_lt_of_isChain {l : List Nat} (h : l.IsChain (· < ·)) :
    l.Pairwise (· < ·) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b u =>
      rw [List.isChain_cons_cons] at h
      have hp : (b :: u).Pairwise (· < ·) := ih h.2
      rw [List.pairwise_cons] at hp ⊢
      refine ⟨?_, List.pairwise_cons.mpr hp⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact h.1
      · exact Nat.lt_trans h.1 (hp.1 x hx')

private theorem getElem_le_of_pairwise_lt {l : List Nat} (h : l.Pairwise (· < ·))
    {i j : Nat} (hi : i < l.length) (hj : j < l.length) (hij : i ≤ j) :
    l[i] ≤ l[j] := by
  rcases Nat.eq_or_lt_of_le hij with rfl | hlt
  · exact Nat.le_refl _
  · exact Nat.le_of_lt ((List.pairwise_iff_getElem.mp h) i j hi hj hlt)

private theorem getElem?_le_of_pairwise_lt {l : List Nat} (h : l.Pairwise (· < ·))
    {i j x y : Nat} (hi : l[i]? = some x) (hj : l[j]? = some y) (hij : i ≤ j) :
    x ≤ y := by
  have hi' : i < l.length := by
    by_contra hge
    simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hi
  have hj' : j < l.length := by
    by_contra hge
    simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hj
  rw [List.getElem?_eq_getElem hi'] at hi
  rw [List.getElem?_eq_getElem hj'] at hj
  cases hi; cases hj
  exact getElem_le_of_pairwise_lt h hi' hj' hij

private theorem step_bound_aux {l : List Nat} {d : Nat} (hne : l ≠ [])
    (hstep : ∀ b ∈ l.zip l.tail, b.1 + d ≤ b.2) :
    l.head hne + d * (l.zip l.tail).length ≤ l.getLast hne := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b u =>
      have h1 : a + d ≤ b := hstep (a, b) (by simp)
      have hstep' : ∀ p ∈ (b :: u).zip (b :: u).tail, p.1 + d ≤ p.2 := by
        intro p hp
        exact hstep p (by simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons]; exact Or.inr hp)
      have h2 := ih (List.cons_ne_nil b u) hstep'
      simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil b u),
        List.tail_cons, List.zip_cons_cons, List.length_cons] at h2 ⊢
      rw [Nat.mul_add, Nat.mul_one]
      omega

private theorem mem_le_getLast_of_pairwise_lt {l : List Nat} (h : l.Pairwise (· < ·))
    {x hi : Nat} (hx : x ∈ l) (hhi : l.getLast? = some hi) : x ≤ hi := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
  have hne : l ≠ [] := by
    intro hnil; simp [hnil] at hk
  have hlast : l[l.length - 1]? = some hi := by
    rw [List.getLast?_eq_getElem?] at hhi
    exact hhi
  have hk' : l[k]? = some l[k] := List.getElem?_eq_getElem hk
  exact getElem?_le_of_pairwise_lt h hk' hlast (Nat.le_sub_one_of_lt hk)

private theorem head_le_mem_of_pairwise_lt {l : List Nat} (h : l.Pairwise (· < ·))
    {x lo : Nat} (hx : x ∈ l) (hlo : l.head? = some lo) : lo ≤ x := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
  have h0 : l[0]? = some lo := by
    rw [← List.head?_eq_getElem?]
    exact hlo
  have hk' : l[k]? = some l[k] := List.getElem?_eq_getElem hk
  exact getElem?_le_of_pairwise_lt h h0 hk' (Nat.zero_le k)

private theorem exists_block_of_bounds {l : List Nat} (i : Nat)
    (hlo : ∃ lo ∈ l.head?, lo ≤ i) (hhi : ∃ hi ∈ l.getLast?, i < hi) :
    ∃ b ∈ l.zip l.tail, b.1 ≤ i ∧ i < b.2 := by
  induction l with
  | nil =>
    rcases hlo with ⟨lo, hlo, _⟩
    simp at hlo
  | cons a t ih =>
    cases t with
    | nil =>
      rcases hlo with ⟨lo, hlo, h1⟩
      rcases hhi with ⟨hi, hhi, h2⟩
      simp at hlo hhi
      omega
    | cons b u =>
      rcases hlo with ⟨lo, hlo, h1⟩
      simp at hlo
      subst hlo
      by_cases hib : i < b
      · exact ⟨(a, b), by simp, h1, hib⟩
      · have hbi : b ≤ i := Nat.le_of_not_lt hib
        have hhi' : ∃ hi ∈ (b :: u).getLast?, i < hi := by
          rcases hhi with ⟨hi, hhi, h2⟩
          refine ⟨hi, ?_, h2⟩
          simpa [List.getLast?_cons_cons] using hhi
        obtain ⟨blk, hblk, hle, hlt⟩ := ih ⟨b, by simp, hbi⟩ hhi'
        exact ⟨blk, by simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons]; exact Or.inr hblk, hle, hlt⟩

private theorem mem_or_outside_block {l : List Nat} (hp : l.Pairwise (· < ·))
    {k : Nat} {c : Nat × Nat} (hc : (l.zip l.tail)[k]? = some c) {x : Nat} (hx : x ∈ l) :
    x ≤ c.1 ∨ c.2 ≤ x := by
  rw [getElem?_zip_tail_eq_some] at hc
  obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hx
  have hm' : l[m]? = some l[m] := List.getElem?_eq_getElem hm
  by_cases hmk : m ≤ k
  · exact Or.inl (getElem?_le_of_pairwise_lt hp hm' hc.1 hmk)
  · exact Or.inr (getElem?_le_of_pairwise_lt hp hc.2 hm' (Nat.succ_le_of_lt (Nat.lt_of_not_ge hmk)))

private theorem nested_trans_aux {n : Nat} (cuts : NestedCuts n) :
    ∀ (d r : Nat) {lower upper : CutChain n},
      cuts.rows[r]? = some lower →
      cuts.rows[r + d]? = some upper →
      ∀ j ∈ upper.marks, j ∈ lower.marks := by
  intro d
  induction d with
  | zero =>
    intro r lower upper hr hs j hj
    simp only [Nat.add_zero] at hs
    rw [hr] at hs
    cases hs
    exact hj
  | succ d ih =>
    intro r lower upper hr hs j hj
    have hlt : r + d + 1 < cuts.rows.length := by
      by_contra hge
      have hnone := List.getElem?_eq_none (Nat.le_of_not_lt hge)
      rw [show r + (d + 1) = r + d + 1 by omega] at hs
      rw [hnone] at hs
      cases hs
    have hmid_lt : r + d < cuts.rows.length := Nat.lt_of_succ_lt hlt
    let mid := cuts.rows[r + d]'hmid_lt
    have hmid : cuts.rows[r + d]? = some mid := List.getElem?_eq_getElem hmid_lt
    have hzip : (cuts.rows.zip cuts.rows.tail)[r + d]? = some (mid, upper) := by
      rw [getElem?_zip_tail_eq_some]
      exact ⟨hmid, by simpa [Nat.add_assoc] using hs⟩
    have hmem : (mid, upper) ∈ cuts.rows.zip cuts.rows.tail := List.mem_of_getElem? hzip
    have hj_mid : j ∈ mid.marks := cuts.nested (mid, upper) hmem j hj
    exact ih r hr hmid j hj_mid

private theorem upper_block_union_of_lower_aux {n : Nat} (cuts : NestedCuts n) {r s : Nat}
    {lower upper : CutChain n} (hrs : r ≤ s) (hr : cuts.rows[r]? = some lower)
    (hs : cuts.rows[s]? = some upper) :
    ∀ c ∈ blocksOf lower, ∀ b ∈ blocksOf upper,
      c.2 ≤ b.1 ∨ b.2 ≤ c.1 ∨ (b.1 ≤ c.1 ∧ c.2 ≤ b.2) := by
  have hsub : ∀ j ∈ upper.marks, j ∈ lower.marks := by
    have hs' : cuts.rows[r + (s - r)]? = some upper := by
      rwa [Nat.add_sub_of_le hrs]
    exact nested_trans_aux cuts (s - r) r hr hs'
  have hpl : lower.marks.Pairwise (· < ·) := pairwise_lt_of_isChain lower.increasing
  intro c hc b hb
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hc
  have hb1_u : b.1 ∈ upper.marks := (List.of_mem_zip hb).1
  have hb2_u : b.2 ∈ upper.marks := mem_snd_of_mem_zip_tail hb
  have hb1_l : b.1 ∈ lower.marks := hsub b.1 hb1_u
  have hb2_l : b.2 ∈ lower.marks := hsub b.2 hb2_u
  have h1 := mem_or_outside_block hpl hk hb1_l
  have h2 := mem_or_outside_block hpl hk hb2_l
  have hclt : c.1 < c.2 := mem_zip_tail_of_isChain lower.increasing c hc
  have hblt : b.1 < b.2 := mem_zip_tail_of_isChain upper.increasing b hb
  omega

private theorem pairwise_flatMap_of {α β : Type*} {R : β → β → Prop} {l : List α} {f : α → List β}
    (hwithin : ∀ x ∈ l, (f x).Pairwise R)
    (hbetween : l.Pairwise (fun x y => ∀ a ∈ f x, ∀ b ∈ f y, R a b)) :
    (l.flatMap f).Pairwise R := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    rw [List.pairwise_cons] at hbetween
    refine List.pairwise_append.mpr ⟨hwithin x (by simp), ?_, ?_⟩
    · exact ih (fun y hy => hwithin y (by simp [hy])) hbetween.2
    · intro a ha b hb
      rw [List.mem_flatMap] at hb
      rcases hb with ⟨y, hy, hby⟩
      exact hbetween.1 y hy a ha b hby

private theorem length_eq_filter_add_filter_not {α : Type*} (l : List α) (p : α → Bool) :
    l.length = (l.filter p).length + (l.filter (fun x => !p x)).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases hx : p x <;> simp [hx] <;> omega

private theorem filter_filter_eq_of_imp {α : Type*} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, q x = true → p x = true) :
    (l.filter p).filter q = l.filter q := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have ih' := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    cases hpx : p x <;> cases hqx : q x
    · simp [hpx, hqx, ih']
    · exfalso
      have htrue := h x (List.mem_cons_self ..) hqx
      rw [hpx] at htrue
      cases htrue
    · simp [hpx, hqx, ih']
    · simp [hpx, hqx, ih']

private theorem threeFold_count_aux (U L : List (Nat × Nat))
    (hL : ∀ c ∈ L, c.1 < c.2)
    (hU : U.Pairwise (fun b1 b2 => b1.2 ≤ b2.1))
    (h3 : ∀ b ∈ U, 3 ≤ (L.filter (fun c => decide (b.1 ≤ c.1 ∧ c.2 ≤ b.2))).length) :
    3 * U.length ≤ L.length := by
  induction U generalizing L with
  | nil => simp
  | cons b U' ih =>
    rw [List.pairwise_cons] at hU
    let p : Nat × Nat → Bool := fun c => decide (b.1 ≤ c.1 ∧ c.2 ≤ b.2)
    have hsplit := length_eq_filter_add_filter_not L p
    have hb3 : 3 ≤ (L.filter p).length := h3 b (List.mem_cons_self ..)
    let L' := L.filter (fun c => !p c)
    have hL' : ∀ c ∈ L', c.1 < c.2 := by
      intro c hc
      exact hL c (List.mem_of_mem_filter hc)
    have h3' : ∀ b' ∈ U', 3 ≤ (L'.filter (fun c => decide (b'.1 ≤ c.1 ∧ c.2 ≤ b'.2))).length := by
      intro b' hb'
      have hdisj : b.2 ≤ b'.1 := hU.1 b' hb'
      have heq : L'.filter (fun c => decide (b'.1 ≤ c.1 ∧ c.2 ≤ b'.2)) =
          L.filter (fun c => decide (b'.1 ≤ c.1 ∧ c.2 ≤ b'.2)) := by
        apply filter_filter_eq_of_imp
        intro c hc hq
        have hclt : c.1 < c.2 := hL c hc
        have hcb' : b'.1 ≤ c.1 ∧ c.2 ≤ b'.2 := of_decide_eq_true hq
        have hnot : ¬ (b.1 ≤ c.1 ∧ c.2 ≤ b.2) := by omega
        simp only [p]
        rw [decide_eq_false hnot]
        rfl
      rw [heq]
      exact h3 b' (List.mem_cons_of_mem b hb')
    have hih := ih L' hL' hU.2 h3'
    have hL'len : L'.length = (L.filter (fun x => !p x)).length := rfl
    simp only [List.length_cons]
    omega

private theorem threeFold_blocks_mul_le_aux {n : Nat} (cuts : NestedCuts n) (h3 : ThreeFold cuts)
    {r : Nat} {lower upper : CutChain n} (hr : cuts.rows[r]? = some lower)
    (hs : cuts.rows[r + 1]? = some upper) :
    3 * (blocksOf upper).length ≤ (blocksOf lower).length := by
  have hzip : (cuts.rows.zip cuts.rows.tail)[r]? = some (lower, upper) := by
    rw [getElem?_zip_tail_eq_some]
    exact ⟨hr, hs⟩
  have hmem : (lower, upper) ∈ cuts.rows.zip cuts.rows.tail := List.mem_of_getElem? hzip
  have hcover := h3 (lower, upper) hmem
  have hL : ∀ c ∈ blocksOf lower, c.1 < c.2 := mem_zip_tail_of_isChain lower.increasing
  have hU : (blocksOf upper).Pairwise (fun b1 b2 => b1.2 ≤ b2.1) := by
    have hp : upper.marks.Pairwise (· < ·) := pairwise_lt_of_isChain upper.increasing
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hi' : (upper.marks.zip upper.marks.tail)[i]? = some (blocksOf upper)[i] :=
      List.getElem?_eq_getElem hi
    have hj' : (upper.marks.zip upper.marks.tail)[j]? = some (blocksOf upper)[j] :=
      List.getElem?_eq_getElem hj
    rw [getElem?_zip_tail_eq_some] at hi' hj'
    exact getElem?_le_of_pairwise_lt hp hi'.2 hj'.1 (Nat.succ_le_of_lt hij)
  exact threeFold_count_aux (blocksOf upper) (blocksOf lower) hL hU hcover

private theorem threeFold_blocks_pow_mul_le {n : Nat} (cuts : NestedCuts n)
    (h3 : ThreeFold cuts)
    (h0 : ∀ first ∈ cuts.rows.take 1, ∀ b ∈ blocksOf first, b.1 + 3 ≤ b.2) :
    ∀ (r : Nat) {row : CutChain n}, cuts.rows[r]? = some row →
      3 ^ (r + 1) * (blocksOf row).length ≤ n := by
  intro r
  induction r with
  | zero =>
    intro row hr
    have hmem0 : row ∈ cuts.rows.take 1 := by
      cases hrows : cuts.rows with
      | nil => simp [hrows] at hr
      | cons a t =>
        simp [hrows] at hr
        subst hr
        simp
    have hstep : ∀ b ∈ row.marks.zip row.marks.tail, b.1 + 3 ≤ b.2 := h0 row hmem0
    have hbound := step_bound_aux row.nonempty hstep
    have hlast : row.marks.getLast row.nonempty ≤ n :=
      row.bounded _ (List.getLast_mem row.nonempty)
    have hpow : 3 ^ (0 + 1) = 3 := by decide
    rw [hpow]
    exact Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) hbound) hlast
  | succ r ih =>
    intro upper hs
    have hlt : r + 1 < cuts.rows.length := by
      by_contra hge
      simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hs
    have hr_lt : r < cuts.rows.length := Nat.lt_of_succ_lt hlt
    let lower := cuts.rows[r]'hr_lt
    have hr : cuts.rows[r]? = some lower := List.getElem?_eq_getElem hr_lt
    have hmul : 3 * (blocksOf upper).length ≤ (blocksOf lower).length :=
      threeFold_blocks_mul_le_aux cuts h3 hr hs
    have hih : 3 ^ (r + 1) * (blocksOf lower).length ≤ n := ih hr
    have hpow : 3 ^ (r + 1 + 1) * (blocksOf upper).length =
        3 ^ (r + 1) * (3 * (blocksOf upper).length) := by
      rw [Nat.pow_succ, Nat.mul_assoc]
    rw [hpow]
    exact Nat.le_trans (Nat.mul_le_mul_left (3 ^ (r + 1)) hmul) hih

public section

/-! ## 单行 -/

/-- 对任意切点行 `row`，其块列表 `blocksOf row` 的长度等于 `row.marks.length - 1`。 -/
theorem blocksOf_length {n : Nat} (row : CutChain n) :
    (blocksOf row).length = row.marks.length - 1 := by
  exact zip_tail_length row.marks

/-- 对任意切点行 `row`，其块列表 `blocksOf row` 中每个块 `b` 满足 `b.1 < b.2`。 -/
theorem blocksOf_lt {n : Nat} (row : CutChain n) : ∀ b ∈ blocksOf row, b.1 < b.2 := by
  exact mem_zip_tail_of_isChain row.increasing

/-- 对任意切点行 `row`，其块列表 `blocksOf row` 中每个块 `b` 的右端点满足 `b.2 ≤ n`。 -/
theorem blocksOf_bounded {n : Nat} (row : CutChain n) : ∀ b ∈ blocksOf row, b.2 ≤ n := by
  intro b hb
  exact row.bounded b.2 (mem_snd_of_mem_zip_tail hb)

/-- 对任意切点行 `row`，块列表 `blocksOf row` 满足前后块 `a.2 ≤ b.1` 的成对关系。 -/
theorem blocksOf_pairwise_disjoint {n : Nat} (row : CutChain n) :
    (blocksOf row).Pairwise (fun a b => a.2 ≤ b.1) := by
  have hp : row.marks.Pairwise (· < ·) := pairwise_lt_of_isChain row.increasing
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have hi' : (row.marks.zip row.marks.tail)[i]? = some (blocksOf row)[i] :=
    List.getElem?_eq_getElem hi
  have hj' : (row.marks.zip row.marks.tail)[j]? = some (blocksOf row)[j] :=
    List.getElem?_eq_getElem hj
  rw [getElem?_zip_tail_eq_some] at hi' hj'
  exact getElem?_le_of_pairwise_lt hp hi'.2 hj'.1 (Nat.succ_le_of_lt hij)

/-- 对任意切点行 `row`，其块列表 `blocksOf row` 的长度不超过 `n`。 -/
theorem blocksOf_length_le {n : Nat} (row : CutChain n) : (blocksOf row).length ≤ n := by
  have hstep : ∀ b ∈ row.marks.zip row.marks.tail, b.1 + 1 ≤ b.2 := by
    intro b hb
    exact Nat.succ_le_of_lt (blocksOf_lt row b hb)
  have hbound := step_bound_aux row.nonempty hstep
  have hlast : row.marks.getLast row.nonempty ≤ n :=
    row.bounded _ (List.getLast_mem row.nonempty)
  simp only [Nat.one_mul] at hbound
  exact Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) hbound) hlast

/-- 对切点行 `row` 与坐标 `i`，若索引 `k` 与 `k'` 处的块都满足 `b.1 ≤ i ∧ i < b.2`，则 `k = k'`。 -/
theorem blocksOf_unique_cover {n : Nat} (row : CutChain n) (i : Nat) {k k' : Nat}
    {b b' : Nat × Nat} (hk : (blocksOf row)[k]? = some b) (hk' : (blocksOf row)[k']? = some b')
    (hb : b.1 ≤ i ∧ i < b.2) (hb' : b'.1 ≤ i ∧ i < b'.2) : k = k' := by
  have hp := blocksOf_pairwise_disjoint row
  have hlt : ∀ {u v : Nat} {x y : Nat × Nat}, u < v →
      (blocksOf row)[u]? = some x → (blocksOf row)[v]? = some y → x.2 ≤ y.1 := by
    intro u v x y huv hu hv
    have hu_lt : u < (blocksOf row).length := by
      by_contra hge
      simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hu
    have hv_lt : v < (blocksOf row).length := by
      by_contra hge
      simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hv
    rw [List.getElem?_eq_getElem hu_lt] at hu
    rw [List.getElem?_eq_getElem hv_lt] at hv
    cases hu; cases hv
    exact (List.pairwise_iff_getElem.mp hp) u v hu_lt hv_lt huv
  rcases Nat.lt_trichotomy k k' with h1 | h2 | h3
  · have hle := hlt h1 hk hk'
    omega
  · exact h2
  · have hle := hlt h3 hk' hk
    omega

/-- 对切点行 `row` 与坐标 `i`，存在块 `b ∈ blocksOf row` 覆盖 `i`（即 `b.1 ≤ i ∧ i < b.2`），
等价于首切点不大于 `i` 且末切点严格大于 `i`。 -/
theorem blocksOf_cover_iff {n : Nat} (row : CutChain n) (i : Nat) :
    (∃ b ∈ blocksOf row, b.1 ≤ i ∧ i < b.2) ↔
      (∃ lo ∈ row.marks.head?, lo ≤ i) ∧ (∃ hi ∈ row.marks.getLast?, i < hi) := by
  have hp : row.marks.Pairwise (· < ·) := pairwise_lt_of_isChain row.increasing
  constructor
  · rintro ⟨b, hb, h1, h2⟩
    have hhead : row.marks.head? = some (row.marks.head row.nonempty) :=
      List.head?_eq_some_head row.nonempty
    have hlast : row.marks.getLast? = some (row.marks.getLast row.nonempty) :=
      List.getLast?_eq_some_getLast row.nonempty
    have hb1 : b.1 ∈ row.marks := (List.of_mem_zip hb).1
    have hb2 : b.2 ∈ row.marks := mem_snd_of_mem_zip_tail hb
    refine ⟨⟨row.marks.head row.nonempty, hhead, ?_⟩, ⟨row.marks.getLast row.nonempty, hlast, ?_⟩⟩
    · exact Nat.le_trans (head_le_mem_of_pairwise_lt hp hb1 hhead) h1
    · exact Nat.lt_of_lt_of_le h2 (mem_le_getLast_of_pairwise_lt hp hb2 hlast)
  · rintro ⟨hlo, hhi⟩
    exact exists_block_of_bounds i hlo hhi

/-! ## 层状族 -/

/-- 在嵌套切点族 `cuts` 中，当 `r ≤ s` 且第 `r`、`s` 行分别为 `lower`、`upper` 时，
`upper.marks` 中的每个切点都属于 `lower.marks`。 -/
theorem nested_trans {n : Nat} (cuts : NestedCuts n) {r s : Nat} {lower upper : CutChain n}
    (hrs : r ≤ s) (hr : cuts.rows[r]? = some lower) (hs : cuts.rows[s]? = some upper) :
    ∀ j ∈ upper.marks, j ∈ lower.marks := by
  have hs' : cuts.rows[r + (s - r)]? = some upper := by
    rwa [Nat.add_sub_of_le hrs]
  exact nested_trans_aux cuts (s - r) r hr hs'

/-- 对任意嵌套切点族 `cuts`，其跨行拼接得到的块列表 `allBlocks cuts` 满足层状性 `Laminar`。 -/
theorem nestedCuts_laminar {n : Nat} (cuts : NestedCuts n) : Laminar (allBlocks cuts) := by
  constructor
  · intro b hb
    rw [allBlocks, List.mem_flatMap] at hb
    rcases hb with ⟨row, _, hbr⟩
    exact blocksOf_lt row b hbr
  · apply pairwise_flatMap_of
    · intro row _
      exact (blocksOf_pairwise_disjoint row).imp (fun h => Or.inl h)
    · rw [List.pairwise_iff_getElem]
      intro r s hr hs hrs a ha b hb
      have hr' : cuts.rows[r]? = some cuts.rows[r] := List.getElem?_eq_getElem hr
      have hs' : cuts.rows[s]? = some cuts.rows[s] := List.getElem?_eq_getElem hs
      rcases upper_block_union_of_lower_aux cuts (Nat.le_of_lt hrs) hr' hs' a ha b hb with
        h1 | h2 | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inr h3))

/-- 在嵌套切点族 `cuts` 中，当 `r ≤ s` 且第 `r`、`s` 行分别为 `lower`、`upper` 时，
对任意下级块 `c ∈ blocksOf lower` 与上级块 `b ∈ blocksOf upper`，必满足 `c.2 ≤ b.1`、`b.2 ≤ c.1` 或 `b.1 ≤ c.1 ∧ c.2 ≤ b.2`。 -/
theorem upper_block_union_of_lower {n : Nat} (cuts : NestedCuts n) {r s : Nat}
    {lower upper : CutChain n} (hrs : r ≤ s) (hr : cuts.rows[r]? = some lower)
    (hs : cuts.rows[s]? = some upper) :
    ∀ c ∈ blocksOf lower, ∀ b ∈ blocksOf upper,
      c.2 ≤ b.1 ∨ b.2 ≤ c.1 ∨ (b.1 ≤ c.1 ∧ c.2 ≤ b.2) := by
  exact upper_block_union_of_lower_aux cuts hrs hr hs

/-! ## 多级地址 -/

/-- 对任意嵌套切点族 `cuts` 与底层位置 `i : Fin n`，多级地址 `MultiAddress cuts i` 的长度等于 `cuts.rows.length`。 -/
theorem multiAddress_length {n : Nat} (cuts : NestedCuts n) (i : Fin n) :
    (MultiAddress cuts i).length = cuts.rows.length := by
  simp [MultiAddress]

/-- 对嵌套切点族 `cuts`、底层位置 `i : Fin n`、层号 `r` 与块号 `k`，
多级地址在第 `r` 层取值 `some (some k)`，等价于存在第 `r` 行 `row` 与其第 `k` 个块 `b` 满足 `b.1 ≤ i.val ∧ i.val < b.2`。 -/
theorem multiAddress_some_iff {n : Nat} (cuts : NestedCuts n) (i : Fin n) (r k : Nat) :
    (MultiAddress cuts i)[r]? = some (some k) ↔
      ∃ row b, cuts.rows[r]? = some row ∧ (blocksOf row)[k]? = some b ∧
        b.1 ≤ i.val ∧ i.val < b.2 := by
  simp only [MultiAddress, List.getElem?_map]
  constructor
  · intro h
    cases hr : cuts.rows[r]? with
    | none => simp [hr] at h
    | some row =>
      simp only [hr, Option.map_some, Option.some.injEq] at h
      rw [List.findIdx?_eq_some_iff_getElem] at h
      rcases h with ⟨hk, htrue, _⟩
      refine ⟨row, (blocksOf row)[k]'hk, rfl, List.getElem?_eq_getElem hk, ?_⟩
      exact of_decide_eq_true htrue
  · rintro ⟨row, b, hr, hb, h1, h2⟩
    simp only [hr, Option.map_some, Option.some.injEq]
    have hk : k < (blocksOf row).length := by
      by_contra hge
      simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hb
    rw [List.getElem?_eq_getElem hk] at hb
    cases hb
    rw [List.findIdx?_eq_some_iff_getElem]
    refine ⟨hk, decide_eq_true ⟨h1, h2⟩, ?_⟩
    intro j hj
    by_contra htrue
    have hj_cov := of_decide_eq_true htrue
    have hj_eq := blocksOf_unique_cover row i.val
      (List.getElem?_eq_getElem (Nat.lt_trans hj hk))
      (List.getElem?_eq_getElem hk) hj_cov ⟨h1, h2⟩
    omega

/-- 对嵌套切点族 `cuts`、底层位置 `i : Fin n` 与层号 `r`，
多级地址在第 `r` 层取值 `some none`，等价于存在第 `r` 行 `row` 且 `blocksOf row` 中不存在覆盖 `i.val` 的块。 -/
theorem multiAddress_none_iff {n : Nat} (cuts : NestedCuts n) (i : Fin n) (r : Nat) :
    (MultiAddress cuts i)[r]? = some none ↔
      ∃ row, cuts.rows[r]? = some row ∧ ∀ b ∈ blocksOf row, ¬ (b.1 ≤ i.val ∧ i.val < b.2) := by
  simp only [MultiAddress, List.getElem?_map]
  constructor
  · intro h
    cases hr : cuts.rows[r]? with
    | none => simp [hr] at h
    | some row =>
      simp only [hr, Option.map_some, Option.some.injEq] at h
      rw [List.findIdx?_eq_none_iff] at h
      refine ⟨row, rfl, ?_⟩
      intro b hb hcov
      have hfalse := h b hb
      have htrue : decide (b.1 ≤ i.val ∧ i.val < b.2) = true := decide_eq_true hcov
      rw [htrue] at hfalse
      cases hfalse
  · rintro ⟨row, hr, hno⟩
    simp only [hr, Option.map_some, Option.some.injEq]
    rw [List.findIdx?_eq_none_iff]
    intro b hb
    exact decide_eq_false (hno b hb)

/-- 对嵌套切点族 `cuts` 与满足 `i ≤ j` 的底层位置 `i j : Fin n`，
若同一层 `r` 的多级地址分别给出 `some (some k)` 与 `some (some k')`，则 `k ≤ k'`。 -/
theorem multiAddress_mono {n : Nat} (cuts : NestedCuts n) {i j : Fin n} (hij : i ≤ j)
    {r k k' : Nat} (hi : (MultiAddress cuts i)[r]? = some (some k))
    (hj : (MultiAddress cuts j)[r]? = some (some k')) : k ≤ k' := by
  obtain ⟨row, b, hr, hb, hb1, hb2⟩ := (multiAddress_some_iff cuts i r k).mp hi
  obtain ⟨row', b', hr', hb', hb'1, hb'2⟩ := (multiAddress_some_iff cuts j r k').mp hj
  rw [hr] at hr'
  cases hr'
  by_contra hnot
  have hlt : k' < k := Nat.lt_of_not_ge hnot
  have hp := blocksOf_pairwise_disjoint row
  have hk'_lt : k' < (blocksOf row).length := by
    by_contra hge
    simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hb'
  have hk_lt : k < (blocksOf row).length := by
    by_contra hge
    simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hb
  rw [List.getElem?_eq_getElem hk'_lt] at hb'
  rw [List.getElem?_eq_getElem hk_lt] at hb
  cases hb'; cases hb
  have hdisj := (List.pairwise_iff_getElem.mp hp) k' k hk'_lt hk_lt hlt
  have hij_val : i.val ≤ j.val := hij
  omega

/-- 对嵌套切点族 `cuts` 与底层位置 `i : Fin n`，当 `r ≤ s` 且第 `s` 层多级地址为 `some (some k)` 时，
存在 `k'` 使得第 `r` 层多级地址为 `some (some k')`。 -/
theorem multiAddress_upper_some_imp_lower {n : Nat} (cuts : NestedCuts n) (i : Fin n)
    {r s k : Nat} (hrs : r ≤ s) (hs : (MultiAddress cuts i)[s]? = some (some k)) :
    ∃ k', (MultiAddress cuts i)[r]? = some (some k') := by
  obtain ⟨upper, b, hsu, hbk, hb1, hb2⟩ := (multiAddress_some_iff cuts i s k).mp hs
  have hs_lt : s < cuts.rows.length := by
    by_contra hge
    simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hsu
  have hr_lt : r < cuts.rows.length := Nat.lt_of_le_of_lt hrs hs_lt
  let lower := cuts.rows[r]'hr_lt
  have hrl : cuts.rows[r]? = some lower := List.getElem?_eq_getElem hr_lt
  have hsub := nested_trans cuts hrs hrl hsu
  have hb_mem : b ∈ blocksOf upper := List.mem_of_getElem? hbk
  have hb1_l : b.1 ∈ lower.marks := hsub b.1 (List.of_mem_zip hb_mem).1
  have hb2_l : b.2 ∈ lower.marks := hsub b.2 (mem_snd_of_mem_zip_tail hb_mem)
  have hpl : lower.marks.Pairwise (· < ·) := pairwise_lt_of_isChain lower.increasing
  have hhead : lower.marks.head? = some (lower.marks.head lower.nonempty) :=
    List.head?_eq_some_head lower.nonempty
  have hlast : lower.marks.getLast? = some (lower.marks.getLast lower.nonempty) :=
    List.getLast?_eq_some_getLast lower.nonempty
  have hlo : lower.marks.head lower.nonempty ≤ i.val :=
    Nat.le_trans (head_le_mem_of_pairwise_lt hpl hb1_l hhead) hb1
  have hhi : i.val < lower.marks.getLast lower.nonempty :=
    Nat.lt_of_lt_of_le hb2 (mem_le_getLast_of_pairwise_lt hpl hb2_l hlast)
  have hcov : ∃ c ∈ blocksOf lower, c.1 ≤ i.val ∧ i.val < c.2 :=
    (blocksOf_cover_iff lower i.val).mpr
      ⟨⟨lower.marks.head lower.nonempty, hhead, hlo⟩,
        ⟨lower.marks.getLast lower.nonempty, hlast, hhi⟩⟩
  rcases hcov with ⟨c, hc, hc1, hc2⟩
  obtain ⟨k', hk'⟩ := List.mem_iff_getElem?.mp hc
  exact ⟨k', (multiAddress_some_iff cuts i r k').mpr ⟨lower, c, hrl, hk', hc1, hc2⟩⟩

/-! ## 块数界 -/

/-- 在满足三倍覆盖条件 `ThreeFold cuts` 的嵌套切点族 `cuts` 中，
若第 `r` 行为 `lower` 且第 `r + 1` 行为 `upper`，则 `3 * (blocksOf upper).length ≤ (blocksOf lower).length`。 -/
theorem threeFold_blocks_mul_le {n : Nat} (cuts : NestedCuts n) (h3 : ThreeFold cuts)
    {r : Nat} {lower upper : CutChain n} (hr : cuts.rows[r]? = some lower)
    (hs : cuts.rows[r + 1]? = some upper) :
    3 * (blocksOf upper).length ≤ (blocksOf lower).length := by
  exact threeFold_blocks_mul_le_aux cuts h3 hr hs

/-- 在满足 `ThreeFold cuts` 且首行每个块至少跨三段（`b.1 + 3 ≤ b.2`）的嵌套切点族 `cuts` 中，
第 `r` 行切点 `row` 生成的是深度 `r + 1` 的块，其块数满足 `(blocksOf row).length ≤ n / 3 ^ (r + 1)`，界里的指数是 `r + 1`。 -/
theorem threeFold_blocks_pow_le {n : Nat} (cuts : NestedCuts n)
    (h3 : ThreeFold cuts)
    (h0 : ∀ first ∈ cuts.rows.take 1, ∀ b ∈ blocksOf first, b.1 + 3 ≤ b.2)
    {r : Nat} {row : CutChain n} (hr : cuts.rows[r]? = some row) :
    (blocksOf row).length ≤ n / 3 ^ (r + 1) := by
  have hmul := threeFold_blocks_pow_mul_le cuts h3 h0 r hr
  have hpos : 0 < 3 ^ (r + 1) := Nat.pow_pos (by decide)
  exact (Nat.le_div_iff_mul_le hpos).mpr (by rw [Nat.mul_comm]; exact hmul)

/-- 在满足 `ThreeFold cuts` 且首行每个块至少跨三段（`b.1 + 3 ≤ b.2`）的嵌套切点族 `cuts` 中，
第 `r` 行切点 `row` 生成的是深度 `r + 1` 的块，若该行块列表非空（`blocksOf row ≠ []`），则 `3 ^ (r + 1) ≤ n`，界里的指数是 `r + 1`。 -/
theorem threeFold_depth_bound {n : Nat} (cuts : NestedCuts n)
    (h3 : ThreeFold cuts)
    (h0 : ∀ first ∈ cuts.rows.take 1, ∀ b ∈ blocksOf first, b.1 + 3 ≤ b.2)
    {r : Nat} {row : CutChain n} (hr : cuts.rows[r]? = some row)
    (hne : blocksOf row ≠ []) : 3 ^ (r + 1) ≤ n := by
  have hmul := threeFold_blocks_pow_mul_le cuts h3 h0 r hr
  have hlen : 1 ≤ (blocksOf row).length := List.length_pos_of_ne_nil hne
  exact Nat.le_trans (by simpa using Nat.mul_le_mul_left (3 ^ (r + 1)) hlen) hmul

end

end Chan.Proofs.CutChainBasics
