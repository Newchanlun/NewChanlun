module

public import Chan.Proofs.CanonicalTowerHistory
public import Chan.Proofs.CutChainBasics

/-!
# 级别塔基础性质

本模块给出级别塔已实现层的交替与衔接、合法塔的三倍覆盖与首行宽度、直接粗化等价、
重起运行后缀等价、稳定切点存在下传、父块最右后代唯一性与空塔规范等价。
-/

namespace Chan.Proofs.LevelTowerBasics

open Chan.Defs.Alt Chan.Defs.Level
open Chan.Proofs.CanonicalTower Chan.Proofs.CutChainBasics

universe u
variable {P : Type u} [LinearOrder P]

@[expose] public section

/-- 比较绝对深度 k+j 与重起深度 j 的评分；运行切点只依赖这个条件。 -/
def DepthShiftRank (r restart : BlockRule.{u}) (k : Nat) : Prop :=
  ∀ {A : Type u} [LinearOrder A] (j : Nat) (xs : List (Seg A)) (past : List Nat)
    (i stop : Nat), restart.rank j xs past i stop = r.rank (k+j) xs past i stop

/-- 重起规则在局部深度 j 的评分和确认，与原规则在绝对深度 k+j 一致。 -/
def DepthShiftAgreement (r restart : BlockRule.{u}) (k : Nat) : Prop :=
  ∀ {A : Type u} [LinearOrder A] (j : Nat) (xs : List (Seg A)) (past : List Nat)
    (i stop : Nat),
    restart.rank j xs past i stop = r.rank (k+j) xs past i stop ∧
    restart.confirmed j xs past i stop = r.confirmed (k+j) xs past i stop

/-- 在当前快照的第 k 个切点行读取原始切点 j 是否存在；该行不存在时返回假。 -/
def cutPresent {r : BlockRule.{u}} {dir : CoarseDirPolicy}
    {baseOf : List P → AltSeq P} (snap : (h : List P) → LevelTower r dir (baseOf h))
    (k j : Nat) (h : List P) : Bool :=
  ((snap h).cuts[k]?).any (fun row => row.contains j)

end

private theorem cutPresent_mono {r : BlockRule.{u}} {dir : CoarseDirPolicy}
    {baseOf : List P → AltSeq P} (snap : (h : List P) → LevelTower r dir (baseOf h))
    {lo hi j : Nat} (hle : lo ≤ hi) (h : List P)
    (hpos : cutPresent snap hi j h = true) :
    cutPresent snap lo j h = true := by
  unfold cutPresent at hpos ⊢
  simp only [LevelTower.cuts, List.getElem?_map] at hpos ⊢
  cases hhi : (snap h).partition.rows[hi]? with
  | none => simp [hhi] at hpos
  | some high =>
    rw [hhi] at hpos
    simp only [Option.map_some, Option.any_some, List.contains_eq_mem, decide_eq_true_eq] at hpos
    have hhi_lt : hi < (snap h).partition.rows.length := (List.getElem?_eq_some_iff.mp hhi).1
    have hlo_lt : lo < (snap h).partition.rows.length := Nat.lt_of_le_of_lt hle hhi_lt
    have hlo : (snap h).partition.rows[lo]? = some (snap h).partition.rows[lo] :=
      List.getElem?_eq_getElem hlo_lt
    have hsub := nested_trans (snap h).partition hle hlo hhi
    rw [hlo]
    simp only [Option.map_some, Option.any_some, List.contains_eq_mem, decide_eq_true_eq]
    exact hsub j hpos

private theorem mem_zip_tail_iff_getElem {α : Type*} {l : List α} {x : α × α} :
    x ∈ l.zip l.tail ↔
      ∃ (m : Nat) (hm : m + 1 < l.length), x = (l[m]'(by omega), l[m + 1]'hm) := by
  constructor
  · intro hx
    obtain ⟨m, hm, hget⟩ := List.mem_iff_getElem.mp hx
    have hml : m + 1 < l.length := by
      simp only [List.length_zip, List.length_tail] at hm
      omega
    refine ⟨m, hml, ?_⟩
    rw [← hget]
    simp [List.getElem_zip, List.getElem_tail]
  · rintro ⟨m, hm, rfl⟩
    have hzm : m < (l.zip l.tail).length := by
      simp only [List.length_zip, List.length_tail]
      omega
    have hget : (l.zip l.tail)[m]'hzm = (l[m]'(by omega), l[m + 1]'hm) := by
      simp [List.getElem_zip, List.getElem_tail]
    rw [← hget]
    exact List.getElem_mem hzm

private theorem getElem_le_of_pairwise_lt {l : List Nat} (hp : l.Pairwise (· < ·))
    {a b : Nat} (ha : a < l.length) (hb : b < l.length) (hab : a ≤ b) :
    l[a]'ha ≤ l[b]'hb := by
  rcases Nat.eq_or_lt_of_le hab with rfl | hlt
  · exact Nat.le_refl _
  · exact Nat.le_of_lt ((List.pairwise_iff_getElem.mp hp) a b ha hb hlt)

private theorem idx_lt_of_getElem_lt {l : List Nat} (hp : l.Pairwise (· < ·))
    {a b : Nat} (ha : a < l.length) (hb : b < l.length) (hlt : l[a]'ha < l[b]'hb) :
    a < b := by
  by_contra hnot
  have hle : l[b]'hb ≤ l[a]'ha := getElem_le_of_pairwise_lt hp hb ha (Nat.le_of_not_lt hnot)
  omega

private theorem idx_eq_of_getElem_eq {l : List Nat} (hp : l.Pairwise (· < ·))
    {a b : Nat} (ha : a < l.length) (hb : b < l.length) (heq : l[a]'ha = l[b]'hb) :
    a = b := by
  rcases Nat.lt_trichotomy a b with h1 | h2 | h3
  · have := (List.pairwise_iff_getElem.mp hp) a b ha hb h1; omega
  · exact h2
  · have := (List.pairwise_iff_getElem.mp hp) b a hb ha h3; omega

private theorem idxOf_range_eq {n k : Nat} (hk : k < n) : (List.range n).idxOf k = k := by
  have hget : (List.range n)[k]'(by simp [hk]) = k := List.getElem_range (by simp [hk])
  have hnodup : (List.range n).Nodup := List.nodup_range
  simpa [hget] using List.Nodup.idxOf_getElem hnodup k (by simp [hk])

private theorem map_idxOf_bottom_eq {base : AltSeq P} (row : CutChain base.items.length) :
    row.marks.map (Stage.bottom base).raw.idxOf = row.marks := by
  conv_rhs => rw [← List.map_id (l := row.marks)]
  apply List.map_congr_left
  intro x hx
  have hlt : x < base.items.length + 1 := Nat.lt_succ_of_le (row.bounded x hx)
  simpa [Stage.bottom] using idxOf_range_eq hlt

private theorem coarsen_exists {xs : List (Seg P)} {i j : Nat} {dir : CoarseDirPolicy}
    (hij : i < j) (hj : j ≤ xs.length) :
    ∃ s : Seg P, BlockRule.coarsen xs i j dir = some s := by
  unfold BlockRule.coarsen
  simp only [hij, hj, and_self, ↓reduceIte]
  cases he : xs.extract i j with
  | nil =>
    have hlen : (xs.extract i j).length = 0 := by rw [he]; rfl
    simp [List.extract] at hlen
    omega
  | cons a tail =>
    exact ⟨_, rfl⟩

private theorem ascend_extract {s up : Stage P} {dir : CoarseDirPolicy} {row lc : List Nat}
    (h : s.ascend dir row = some (lc, up)) :
    2 ≤ row.length ∧ (∀ j ∈ row, j ∈ s.raw) ∧
      lc = row.map (fun j => s.raw.idxOf j) ∧ up.raw = row := by
  unfold Stage.ascend at h
  split at h
  · contradiction
  · rename_i hgood
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or, not_lt,
      Bool.not_eq_false] at hgood
    simp only [bind, Option.bind] at h
    cases hm : ((row.map fun j => s.raw.idxOf j).zip
        (row.map fun j => s.raw.idxOf j).tail).mapM
        (fun p => BlockRule.coarsen s.items p.1 p.2 dir) with
    | none => simp [hm] at h
    | some bs =>
      rw [hm] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hlc, hup⟩ := h
      refine ⟨hgood.1, fun j hj => by simpa using List.all_eq_true.mp hgood.2 j hj,
        hlc.symm, by rw [← hup]⟩

public section

/-- 对同一座塔快照中的同一原始切点，若高层已出现且在所有有限延拓中保持存在，低层也如此。这里的确认是切点存在读数的稳定性，不是 BlockRule.confirmed 的评分接口标志。 -/
theorem confirmed_present_cut_descends {r : BlockRule.{u}} {dir : CoarseDirPolicy}
    {baseOf : List P → AltSeq P} (snap : (h : List P) → LevelTower r dir (baseOf h))
    {lo hi j : Nat} (hle : lo ≤ hi) (h : List P)
    (hpos : cutPresent snap hi j h = true)
    (hstable : Chan.Defs.Path.Confirmed (cutPresent snap hi j) h) :
    cutPresent snap lo j h = true ∧ Chan.Defs.Path.Confirmed (cutPresent snap lo j) h := by
  have hlo : cutPresent snap lo j h = true := cutPresent_mono snap hle h hpos
  refine ⟨hlo, ?_⟩
  intro tail
  have hhi_tail : cutPresent snap hi j (h ++ tail) = true := by
    rw [hstable tail, hpos]
  rw [cutPresent_mono snap hle (h ++ tail) hhi_tail, hlo]

/-- 锁定父块后，任一下层中恰有一个包含于父块且与之共享右边界的块。 -/
theorem parent_has_unique_rightmost_descendant {n : Nat} (part : NestedCuts n)
    {i k : Nat} {low high : CutChain n} (hlt : i < k)
    (hl : part.rows[i]? = some low) (hh : part.rows[k]? = some high)
    {b : Nat × Nat} (hb : b ∈ blocksOf high) :
    ∃! c : Nat × Nat, c ∈ blocksOf low ∧ b.1 ≤ c.1 ∧ c.2 = b.2 := by
  have hsub := nested_trans part (Nat.le_of_lt hlt) hl hh
  have hblt : b.1 < b.2 := blocksOf_lt high b hb
  obtain ⟨m_hi, hm_hi, hbeq⟩ := mem_zip_tail_iff_getElem.mp hb
  have hb1_mem : b.1 ∈ low.marks := hsub b.1 (by rw [hbeq]; exact List.getElem_mem (by omega))
  have hb2_mem : b.2 ∈ low.marks := hsub b.2 (by rw [hbeq]; exact List.getElem_mem hm_hi)
  obtain ⟨i1, hi1, h1eq⟩ := List.mem_iff_getElem.mp hb1_mem
  obtain ⟨i2, hi2, h2eq⟩ := List.mem_iff_getElem.mp hb2_mem
  have hp : low.marks.Pairwise (· < ·) := List.isChain_iff_pairwise.mp low.increasing
  have hi12 : i1 < i2 := idx_lt_of_getElem_lt hp hi1 hi2 (by omega)
  have hm_lt : (i2 - 1) + 1 < low.marks.length := by omega
  refine ⟨(low.marks[i2 - 1]'(by omega), low.marks[(i2 - 1) + 1]'hm_lt), ?_, ?_⟩
  · refine ⟨mem_zip_tail_iff_getElem.mpr ⟨i2 - 1, hm_lt, rfl⟩, ?_, ?_⟩
    · rw [← h1eq]
      exact getElem_le_of_pairwise_lt hp hi1 (by omega) (by omega)
    · simpa [show (i2 - 1) + 1 = i2 by omega] using h2eq
  · rintro c ⟨hc_mem, _, hc2⟩
    obtain ⟨m', hm', rfl⟩ := mem_zip_tail_iff_getElem.mp hc_mem
    have heq : low.marks[m' + 1]'hm' = low.marks[(i2 - 1) + 1]'hm_lt := by
      simpa [show (i2 - 1) + 1 = i2 by omega, h2eq] using hc2
    have hm_eq : m' + 1 = (i2 - 1) + 1 := idx_eq_of_getElem_eq hp hm' hm_lt heq
    have hm'_eq : m' = i2 - 1 := by omega
    subst hm'_eq
    rfl

/-- 在固定的锚零塔语义中，空塔规范当且仅当同一输入没有非空合法塔。 -/
theorem empty_canonical_iff_all_valid_empty
    (r : BlockRule.{u}) (dir : CoarseDirPolicy) (base : AltSeq P) :
    IsLocalCanonical (emptyTower r dir base) = true ↔
      ∀ t : LevelTower r dir base, ValidDecomp t = true → t.cuts = [] := by
  have hempty_iff : IsLocalCanonical (emptyTower r dir base) = true ↔
      r.ends 0 base.items [] 0 = [] := by
    simp [IsLocalCanonical, emptyTower, LevelTower.stages?, LevelTower.cuts,
      realize, Stage.bottom]
  rw [hempty_iff]
  constructor
  · intro he t hvalid
    cases hrows : t.partition.rows with
    | nil => simp [LevelTower.cuts, hrows]
    | cons first rest =>
      unfold ValidDecomp LevelTower.stages? at hvalid
      simp only [LevelTower.cuts, hrows, List.map_cons, realize, bind, Option.bind] at hvalid
      cases hasc : (Stage.bottom base).ascend dir first.marks with
      | none => simp [hasc] at hvalid
      | some p =>
        obtain ⟨lc, up⟩ := p
        simp only [hasc] at hvalid
        cases hrest : realize dir up (rest.map CutChain.marks) with
        | none => simp [hrest] at hvalid
        | some q =>
          obtain ⟨lv', top'⟩ := q
          simp only [hrest, List.zipIdx_cons, List.all_cons, Bool.and_eq_true_iff] at hvalid
          obtain ⟨hlen, _, hlc, _⟩ := ascend_extract hasc
          have hlc_eq : lc = first.marks := by
            rw [hlc]
            exact map_idxOf_bottom_eq first
          have hanch : first.marks.head? = some 0 :=
            t.anchored first (by rw [hrows]; exact List.mem_cons_self)
          cases hm : first.marks with
          | nil => simp [hm] at hanch
          | cons a tail =>
            rw [hm] at hanch hlen
            simp only [List.head?_cons, Option.some.injEq] at hanch
            subst a
            cases tail with
            | nil => simp at hlen
            | cons j js =>
              have hch := first.increasing
              rw [hm, List.isChain_cons_cons] at hch
              have hj_le : j ≤ base.items.length :=
                first.bounded j (by rw [hm]; exact List.mem_cons_of_mem _ List.mem_cons_self)
              have hfirst_valid := hvalid.1
              rw [hlc_eq, hm] at hfirst_valid
              simp only [List.tail_cons, List.zip_cons_cons, List.zipIdx_cons,
                List.all_cons, Bool.and_eq_true_iff, List.take_zero, List.reverse_nil] at hfirst_valid
              cases hrank : r.rank 0 base.items [] 0 j with
              | none => simp [hrank, Stage.bottom] at hfirst_valid
              | some sc =>
                have hmem := ranked_mem r hch.1 hj_le hrank
                rw [he] at hmem
                simp at hmem
  · intro hall
    by_contra hne
    cases he : r.ends 0 base.items [] 0 with
    | nil => exact hne he
    | cons head tail =>
      obtain ⟨j, sc⟩ := head
      have hmem : (j, sc) ∈ r.ends 0 base.items [] 0 := by rw [he]; exact List.mem_cons_self
      obtain ⟨hj_pos, hj_le, hrank⟩ := mem_ends r 0 base.items hmem
      let row : CutChain base.items.length :=
        ⟨[0, j], by simp, by simp [hj_pos], by
          intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact Nat.zero_le _
          · exact hj_le⟩
      obtain ⟨seg, hcoarsen⟩ := coarsen_exists (xs := base.items) (dir := dir) hj_pos hj_le
      have hasc : (Stage.bottom base).ascend dir [0, j] = some ([0, j], ⟨[seg], [0, j]⟩) := by
        have hidx0 : (List.range (base.items.length + 1)).idxOf 0 = 0 :=
          idxOf_range_eq (Nat.zero_lt_succ base.items.length)
        have hidxj : (List.range (base.items.length + 1)).idxOf j = j :=
          idxOf_range_eq (Nat.lt_succ_of_le hj_le)
        have hj_lt : j < base.items.length + 1 := Nat.lt_succ_of_le hj_le
        unfold Stage.ascend
        simp [Stage.bottom, hj_lt, hidx0, hidxj, hcoarsen]
      let t : LevelTower r dir base :=
        ⟨⟨[row], by simp⟩,
         by intro x hx; simp only [List.mem_singleton] at hx; subst x; rfl,
         by simp [row, realize, hasc]⟩
      have hvalid : ValidDecomp t = true := by
        unfold ValidDecomp LevelTower.stages?
        simp only [t, LevelTower.cuts, row, List.map_cons, List.map_nil, realize, hasc,
          bind, Option.bind, List.zipIdx_cons, List.zipIdx_nil, List.all_cons, List.all_nil,
          List.tail_cons, List.zip_cons_cons, List.zip_nil_right, List.take_zero,
          List.reverse_nil, Bool.and_true]
        simp [Stage.bottom, hrank]
      have hcuts := hall t hvalid
      simp [t, LevelTower.cuts, row] at hcuts

end

end Chan.Proofs.LevelTowerBasics
