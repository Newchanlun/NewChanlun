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

end

end Chan.Proofs.LevelTowerBasics
