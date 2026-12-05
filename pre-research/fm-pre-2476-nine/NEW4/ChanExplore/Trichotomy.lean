import ChanExplore.Nine

namespace ChanExplore.Trichotomy

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open ChanExplore.Nine

/-!
# 前后两个同级别中枢的三种关系（第二部分：P1a–P1d）

对任意两个带核包络 `a b : CoreHull P`（包括 `z.zone` 与 `z.zZone`），刻画三种关系：
- `(i)` 波动区间不相交（`HullDisjoint`）
- `(ii)` 核不相交而波动区间相交（`CoreDisjointHullOverlap`）
- `(iii)` 核相交（`CoreOverlap`）

证明 P1a（互斥且穷尽）、P1b（与 `020:58` 不等式逐项等价）、P1c（与 `relPos` / `RelPos.Holds` /
`expandsWith` 对应）、P1d（紧接成核且两核相交 ⇒ 后枢三成核段皆触前枢之核，前枢可延伸覆盖至 `j + 3`）。
-/

section P1abc

variable {P : Type _} [LinearOrder P]

/-- 情形 (i)：波动区间不相交。 -/
def HullDisjoint (a b : CoreHull P) : Prop :=
  ¬ overlaps a.hull b.hull

/-- 情形 (ii)：核不相交而波动区间相交。 -/
def CoreDisjointHullOverlap (a b : CoreHull P) : Prop :=
  ¬ overlaps a.core b.core ∧ overlaps a.hull b.hull

/-- 情形 (iii)：核相交。 -/
def CoreOverlap (a b : CoreHull P) : Prop :=
  overlaps a.core b.core

/-- 辅助：核相交必蕴含波动区间相交。 -/
theorem hull_overlaps_of_core_overlaps {a b : CoreHull P} (h : overlaps a.core b.core) :
    overlaps a.hull b.hull :=
  overlaps_of_contains a.inside b.inside h

/-- P1a（通用 `CoreHull` 版）：(i)、(ii)、(iii) 两两互斥且穷尽。 -/
theorem p1a_trichotomy (a b : CoreHull P) :
    (HullDisjoint a b ∨ CoreDisjointHullOverlap a b ∨ CoreOverlap a b) ∧
    ¬ (HullDisjoint a b ∧ CoreDisjointHullOverlap a b) ∧
    ¬ (HullDisjoint a b ∧ CoreOverlap a b) ∧
    ¬ (CoreDisjointHullOverlap a b ∧ CoreOverlap a b) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases hc : overlaps a.core b.core
    · exact Or.inr (Or.inr hc)
    · by_cases hh : overlaps a.hull b.hull
      · exact Or.inr (Or.inl ⟨hc, hh⟩)
      · exact Or.inl hh
  · rintro ⟨h1, _, h2⟩; exact h1 h2
  · rintro ⟨h1, h3⟩; exact h1 (hull_overlaps_of_core_overlaps h3)
  · rintro ⟨⟨h2, _⟩, h3⟩; exact h2 h3

/-- P1a（`Center.zone` 全包络实例化）。 -/
theorem p1a_center_zone_trichotomy (z₁ z₂ : Center P) :
    (HullDisjoint z₁.zone z₂.zone ∨
     CoreDisjointHullOverlap z₁.zone z₂.zone ∨
     CoreOverlap z₁.zone z₂.zone) ∧
    ¬ (HullDisjoint z₁.zone z₂.zone ∧ CoreDisjointHullOverlap z₁.zone z₂.zone) ∧
    ¬ (HullDisjoint z₁.zone z₂.zone ∧ CoreOverlap z₁.zone z₂.zone) ∧
    ¬ (CoreDisjointHullOverlap z₁.zone z₂.zone ∧ CoreOverlap z₁.zone z₂.zone) :=
  p1a_trichotomy z₁.zone z₂.zone

/-- P1a（`Center.zZone` Z 走势段外缘实例化）。 -/
theorem p1a_center_zZone_trichotomy (z₁ z₂ : Center P) :
    (HullDisjoint z₁.zZone z₂.zZone ∨
     CoreDisjointHullOverlap z₁.zZone z₂.zZone ∨
     CoreOverlap z₁.zZone z₂.zZone) ∧
    ¬ (HullDisjoint z₁.zZone z₂.zZone ∧ CoreDisjointHullOverlap z₁.zZone z₂.zZone) ∧
    ¬ (HullDisjoint z₁.zZone z₂.zZone ∧ CoreOverlap z₁.zZone z₂.zZone) ∧
    ¬ (CoreDisjointHullOverlap z₁.zZone z₂.zZone ∧ CoreOverlap z₁.zZone z₂.zZone) :=
  p1a_trichotomy z₁.zZone z₂.zZone

/-- 辅助：两区间不相交等价于严格上下分离（`gapDown ∨ gapUp`）。 -/
theorem not_overlaps_iff_gap {x y : Bar P} :
    ¬ overlaps x y ↔ y.hi < x.lo ∨ x.hi < y.lo := by
  rw [overlaps_iff]
  constructor
  · intro h
    by_contra h'
    push Not at h'
    exact h ⟨h'.1, h'.2⟩
  · rintro (h1 | h2) ⟨hle1, hle2⟩
    · exact not_lt_of_ge hle1 h1
    · exact not_lt_of_ge hle2 h2

/-- P1b(i)：波动区间不相交 ⇔ `后GG < 前DD ∨ 后DD > 前GG`（`020:58`）。 -/
theorem p1b_case1_iff (a b : CoreHull P) :
    HullDisjoint a b ↔ b.hull.hi < a.hull.lo ∨ a.hull.hi < b.hull.lo :=
  not_overlaps_iff_gap

/-- P1b(ii)：核不相交而波动区间相交 ⇔
    `(后ZG < 前ZD ∧ 后GG ≥ 前DD) ∨ (后ZD > 前ZG ∧ 后DD ≤ 前GG)`（`020:58`）。 -/
theorem p1b_case2_iff (a b : CoreHull P) :
    CoreDisjointHullOverlap a b ↔
      (b.core.hi < a.core.lo ∧ a.hull.lo ≤ b.hull.hi) ∨
      (a.core.hi < b.core.lo ∧ b.hull.lo ≤ a.hull.hi) := by
  unfold CoreDisjointHullOverlap
  rw [not_overlaps_iff_gap, overlaps_iff]
  constructor
  · rintro ⟨hcore | hcore, hh1, hh2⟩
    · exact Or.inl ⟨hcore, hh1⟩
    · exact Or.inr ⟨hcore, hh2⟩
  · rintro (⟨hcore, hh1⟩ | ⟨hcore, hh2⟩)
    · refine ⟨Or.inl hcore, hh1, ?_⟩
      exact le_trans b.inside.1 (le_trans b.core.ordered
        (le_trans (le_of_lt hcore) (le_trans a.core.ordered a.inside.2)))
    · refine ⟨Or.inr hcore, ?_, hh2⟩
      exact le_trans a.inside.1 (le_trans a.core.ordered
        (le_trans (le_of_lt hcore) (le_trans b.core.ordered b.inside.2)))

/-- P1b(iii)：核相交 ⇔ `前ZD ≤ 后ZG ∧ 后ZD ≤ 前ZG`。 -/
theorem p1b_case3_iff (a b : CoreHull P) :
    CoreOverlap a b ↔ a.core.lo ≤ b.core.hi ∧ b.core.lo ≤ a.core.hi :=
  overlaps_iff

/-- P1c(1)：`relPos` 的五个取值分别等价于对应的严格几何不等式（含 `RelPos.Holds`）。 -/
theorem p1c_relPos_separatedUp_iff (a b : CoreHull P) :
    relPos a b = .separatedUp ↔ a.hull.hi < b.hull.lo := by
  unfold relPos gapUp
  split_ifs <;> simp_all

theorem p1c_relPos_separatedDown_iff (a b : CoreHull P) :
    relPos a b = .separatedDown ↔ b.hull.hi < a.hull.lo := by
  unfold relPos gapUp gapDown
  split_ifs with h1 h2
  · constructor
    · intro h; contradiction
    · intro h2'
      have : a.hull.hi < a.hull.lo := lt_of_lt_of_le h1 (le_trans b.hull.ordered (le_of_lt h2'))
      exact (not_lt_of_ge a.hull.ordered this).elim
  · simp [h2]
  · simp [h2]
  · simp [h2]
  · simp [h2]

theorem p1c_relPos_expansionUp_iff (a b : CoreHull P) :
    relPos a b = .expansionUp ↔ a.core.hi < b.core.lo ∧ b.hull.lo ≤ a.hull.hi := by
  unfold relPos gapUp gapDown
  constructor
  · intro h
    split_ifs at h with h1 h2 h3 h4
    exact ⟨h3, not_lt.mp h1⟩
  · rintro ⟨hcore, hle⟩
    have hnot1 : ¬ a.hull.hi < b.hull.lo := not_lt.mpr hle
    have hnot2 : ¬ b.hull.hi < a.hull.lo := by
      have : a.hull.lo ≤ b.hull.hi :=
        le_trans a.inside.1 (le_trans a.core.ordered (le_trans (le_of_lt hcore)
          (le_trans b.core.ordered b.inside.2)))
      exact not_lt.mpr this
    simp [hnot1, hnot2, hcore]

theorem p1c_relPos_expansionDown_iff (a b : CoreHull P) :
    relPos a b = .expansionDown ↔ b.core.hi < a.core.lo ∧ a.hull.lo ≤ b.hull.hi := by
  unfold relPos gapUp gapDown
  constructor
  · intro h
    split_ifs at h with h1 h2 h3 h4
    exact ⟨h4, not_lt.mp h2⟩
  · rintro ⟨hcore, hle⟩
    have hnot1 : ¬ a.hull.hi < b.hull.lo := by
      have : b.hull.lo ≤ a.hull.hi :=
        le_trans b.inside.1 (le_trans b.core.ordered (le_trans (le_of_lt hcore)
          (le_trans a.core.ordered a.inside.2)))
      exact not_lt.mpr this
    have hnot2 : ¬ b.hull.hi < a.hull.lo := not_lt.mpr hle
    have hnot3 : ¬ a.core.hi < b.core.lo := by
      have : b.core.lo ≤ a.core.hi :=
        le_trans b.core.ordered (le_trans (le_of_lt hcore) a.core.ordered)
      exact not_lt.mpr this
    simp [hnot1, hnot2, hnot3, hcore]

theorem p1c_relPos_coresOverlap_iff (a b : CoreHull P) :
    relPos a b = .coresOverlap ↔ overlaps a.core b.core := by
  unfold relPos gapUp gapDown
  constructor
  · intro h
    split_ifs at h with h1 h2 h3 h4
    exact overlaps_iff.mpr ⟨not_lt.mp h4, not_lt.mp h3⟩
  · intro hov
    have hh := overlaps_iff.mp (hull_overlaps_of_core_overlaps hov)
    have hc := overlaps_iff.mp hov
    simp [not_lt.mpr hh.2, not_lt.mpr hh.1, not_lt.mpr hc.2, not_lt.mpr hc.1]

/-- P1c(2)：`relPos a b = k ↔ k.Holds a b` 对全部 5 个枚举值成立。 -/
theorem p1c_relPos_eq_iff_holds (a b : CoreHull P) (k : RelPos) :
    relPos a b = k ↔ k.Holds a b := by
  cases k with
  | separatedUp => exact p1c_relPos_separatedUp_iff a b
  | separatedDown => exact p1c_relPos_separatedDown_iff a b
  | expansionUp =>
    rw [p1c_relPos_expansionUp_iff]
    simp [RelPos.Holds, gapUp]
  | expansionDown =>
    rw [p1c_relPos_expansionDown_iff]
    simp [RelPos.Holds, gapDown, gapUp]
  | coresOverlap => exact p1c_relPos_coresOverlap_iff a b

/-- P1c(3)：`relPos` 的五个取值与三种情形 (i)(ii)(iii) 的精确对应表。 -/
theorem p1c_trichotomy_correspondence (a b : CoreHull P) :
    (HullDisjoint a b ↔ relPos a b = .separatedUp ∨ relPos a b = .separatedDown) ∧
    (CoreDisjointHullOverlap a b ↔ relPos a b = .expansionUp ∨ relPos a b = .expansionDown) ∧
    (CoreOverlap a b ↔ relPos a b = .coresOverlap) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [p1b_case1_iff, p1c_relPos_separatedUp_iff, p1c_relPos_separatedDown_iff, or_comm]
  · rw [p1b_case2_iff, p1c_relPos_expansionUp_iff, p1c_relPos_expansionDown_iff, or_comm]
  · exact (p1c_relPos_coresOverlap_iff a b).symm

/-- P1c(4)：`expandsWith z₁ z₂ = true` 恰好等价于在 `zZone` 上处于情形 (ii)。 -/
theorem p1c_expandsWith_iff_case2 (z₁ z₂ : Center P) :
    expandsWith z₁ z₂ = true ↔ CoreDisjointHullOverlap z₁.zZone z₂.zZone := by
  rw [(p1c_trichotomy_correspondence z₁.zZone z₂.zZone).2.1]
  unfold expandsWith
  cases relPos z₁.zZone z₂.zZone <;> simp

end P1abc

/-! ## P1d（紧接成核且两核相交 ⇒ 三个成核段皆触前核，前枢可延伸覆盖） -/

section P1d

variable {P : Type _} [LinearOrder P]

/-- 中枢的三个成核段各自包含中枢的核 `z.core`。 -/
theorem center_seed_segs_contain_core (z : Center P) :
    z.a.range.contains z.core ∧
    z.b.range.contains z.core ∧
    z.c.range.contains z.core := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact le_trans (le_max_left _ _) (le_max_left _ _)
  · exact le_trans (min_le_left _ _) (min_le_left _ _)
  · exact le_trans (le_max_right _ _) (le_max_left _ _)
  · exact le_trans (min_le_left _ _) (min_le_right _ _)
  · exact le_max_right _ _
  · exact min_le_right _ _

/-- P1d 通用代数核心：只要两中枢的核相交（无需交替或共端），后枢的三个成核段必全部触前枢之核。 -/
theorem p1d_core_overlap_imp_extends_seed_segs (z₁ z₂ : Center P)
    (hov : overlaps z₁.core z₂.core) :
    z₁.extendsWith z₂.a ∧ z₁.extendsWith z₂.b ∧ z₁.extendsWith z₂.c := by
  obtain ⟨ha, hb, hc⟩ := center_seed_segs_contain_core z₂
  have hrefl : z₁.core.contains z₁.core := ⟨le_refl _, le_refl _⟩
  exact ⟨overlaps_of_contains hrefl ha hov,
         overlaps_of_contains hrefl hb hov,
         overlaps_of_contains hrefl hc hov⟩

/-- P1d（任意段列版，从而对 `Zigzag P` 自动成立）：
    若 `z₁ = window? xs i j` 且 `z₂ = window? xs j k` 紧接 `z₁` 的覆盖范围（`z₁.stop = j`）成核，
    并且两核相交（`overlaps z₁.core z₂.core`），则：
    1. `z₂` 的三个成核段 `z₂.a, z₂.b, z₂.c` 全部触 `z₁.core`；
    2. `z₁` 可以无缝延伸覆盖到 `j + 3`，即 `Center.window? xs i (j + 3) = some zExt` 且 `zExt.core = z₁.core`。 -/
theorem p1d_adjacent_core_overlap_extends (xs : List (Seg P)) {i j k : Nat} {z₁ z₂ : Center P}
    (hw₁ : Center.window? xs i j = some z₁)
    (hw₂ : Center.window? xs j k = some z₂)
    (hov : overlaps z₁.core z₂.core) :
    z₁.stop = j ∧
    z₁.extendsWith z₂.a ∧ z₁.extendsWith z₂.b ∧ z₁.extendsWith z₂.c ∧
    ∃ zExt : Center P, Center.window? xs i (j + 3) = some zExt ∧ zExt.core = z₁.core := by
  obtain ⟨h1a, h1b, h1c⟩ := p1d_core_overlap_imp_extends_seed_segs z₁ z₂ hov
  -- Unpack hw₁ and hw₂
  have h1_info : xs.extract i j = z₁.cover ∧ z₁.start = i ∧ i + 3 ≤ j ∧ j ≤ xs.length := by
    unfold Center.window? at hw₁
    split at hw₁; · contradiction
    split at hw₁
    · split at hw₁
      · split at hw₁
        · simp at hw₁; subst z₁
          rename_i a b c tail he _ _
          have hl := congrArg List.length he
          rw [length_extract_eq] at hl; simp at hl
          exact ⟨he, rfl, by omega, by omega⟩
        · contradiction
      · contradiction
    · contradiction
  have h2_info : xs.extract j k = z₂.cover ∧ j + 3 ≤ k ∧ k ≤ xs.length := by
    unfold Center.window? at hw₂
    split at hw₂; · contradiction
    split at hw₂
    · split at hw₂
      · split at hw₂
        · simp at hw₂; subst z₂
          rename_i a b c tail he _ _
          have hl := congrArg List.length he
          rw [length_extract_eq] at hl; simp at hl
          exact ⟨he, by omega, by omega⟩
        · contradiction
      · contradiction
    · contradiction
  have hstop : z₁.stop = j := by
    unfold Center.stop
    have hl := congrArg List.length h1_info.1
    rw [length_extract_eq] at hl
    omega
  -- Show xs.extract i (j + 3) = z₁.cover ++ [z₂.a, z₂.b, z₂.c]
  have hget2 : ∀ m (hm : m < 3),
      xs[j + m]'(by omega) = (z₂.a :: z₂.b :: z₂.c :: z₂.more)[m]'(by simp; omega) := by
    intro m hm
    have hlt : m < (xs.extract j k).length := by rw [length_extract_eq]; omega
    have h1 := getElem_extract_eq xs j k m hlt
    rw [← h1]
    simp only [h2_info.1, Center.cover]
  have hext_app : xs.extract i (j + 3) = z₁.a :: z₁.b :: z₁.c :: (z₁.more ++ [z₂.a, z₂.b, z₂.c]) := by
    have hlen_l : (xs.extract i (j + 3)).length = (z₁.a :: z₁.b :: z₁.c :: (z₁.more ++ [z₂.a, z₂.b, z₂.c])).length := by
      have hl1 := congrArg List.length h1_info.1
      rw [length_extract_eq] at hl1 ⊢
      simp [Center.cover] at hl1 ⊢
      omega
    apply List.ext_getElem hlen_l
    intro m hm1 hm2
    rw [getElem_extract_eq]
    by_cases hltj : m < j - i
    · have hm_lt1 : m < (xs.extract i j).length := by rw [length_extract_eq]; omega
      have h1 := getElem_extract_eq xs i j m hm_lt1
      have hcov_eq : (xs.extract i j)[m]'hm_lt1 = z₁.cover[m]'(by rw [← h1_info.1]; exact hm_lt1) := by
        simp [h1_info.1]
      rw [← h1, hcov_eq]
      have hlen_cov : z₁.cover.length = j - i := by
        have := congrArg List.length h1_info.1; rw [length_extract_eq] at this; omega
      have hpref : z₁.a :: z₁.b :: z₁.c :: (z₁.more ++ [z₂.a, z₂.b, z₂.c]) =
          z₁.cover ++ [z₂.a, z₂.b, z₂.c] := rfl
      simp only [hpref]
      rw [List.getElem_append_left (by omega)]
    · have hrem : m - (j - i) < 3 := by rw [length_extract_eq] at hm1; omega
      have hidx : i + m = j + (m - (j - i)) := by omega
      have hpref : z₁.a :: z₁.b :: z₁.c :: (z₁.more ++ [z₂.a, z₂.b, z₂.c]) =
          z₁.cover ++ [z₂.a, z₂.b, z₂.c] := rfl
      have hlen_cov : z₁.cover.length = j - i := by
        have := congrArg List.length h1_info.1; rw [length_extract_eq] at this; omega
      simp only [hpref]
      rw [List.getElem_append_right (by omega)]
      have hm_eq : m - z₁.cover.length = m - (j - i) := by rw [hlen_cov]
      have hg := hget2 (m - (j - i)) hrem
      have hxs_eq : xs[i + m]'(by rw [length_extract_eq] at hm1; omega) =
          xs[j + (m - (j - i))]'(by omega) := by congr 1
      rw [hxs_eq, hg]
      have h012 : m - (j - i) = 0 ∨ m - (j - i) = 1 ∨ m - (j - i) = 2 := by omega
      rcases h012 with h0 | h1 | h2
      · simp [hm_eq, h0]
      · simp [hm_eq, h1]
      · simp [hm_eq, h2]
  have hext_more : ∀ s ∈ z₁.more ++ [z₂.a, z₂.b, z₂.c], overlaps z₁.core s.range := by
    intro s hs
    rcases List.mem_append.mp hs with hm | h3
    · exact z₁.extension s hm
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
      rcases h3 with rfl | rfl | rfl
      · exact h1a
      · exact h1b
      · exact h1c
  have hwin_ext : Center.window? xs i (j + 3) =
      some ⟨i, z₁.a, z₁.b, z₁.c, z₁.more ++ [z₂.a, z₂.b, z₂.c], z₁.seed, hext_more⟩ := by
    unfold Center.window?
    simp only [show ¬ (j + 3 > xs.length) by omega, ↓reduceIte, hext_app]
    split_ifs with h1 h2
    · rfl
    · exact (h2 hext_more).elim
    · exact (h1 z₁.seed).elim
  exact ⟨hstop, h1a, h1b, h1c, ⟨_, hwin_ext, rfl⟩⟩

/-- P1d 在 `Zigzag P` 上的直接陈述。 -/
theorem p1d_zigzag_adjacent_core_overlap (z : Zigzag P) {i j k : Nat} {z₁ z₂ : Center P}
    (hw₁ : Center.window? z.val.items i j = some z₁)
    (hw₂ : Center.window? z.val.items j k = some z₂)
    (hov : overlaps z₁.core z₂.core) :
    z₁.stop = j ∧
    z₁.extendsWith z₂.a ∧ z₁.extendsWith z₂.b ∧ z₁.extendsWith z₂.c ∧
    ∃ zExt : Center P, Center.window? z.val.items i (j + 3) = some zExt ∧ zExt.core = z₁.core :=
  p1d_adjacent_core_overlap_extends z.val.items hw₁ hw₂ hov

/-! ### 补充精度见证：`zone` vs `zZone` 差异，以及 `z₂` 第 4 段未必触前核 -/

/-- 4 段 `Zigzag` 见证：`zone`（全覆盖段凸包 `[0, 3]`）与 `zZone`（仅 Z 走势段凸包 `[1, 3]`）不等。 -/
def zoneDiffWitness : Zigzag Nat :=
  ⟨⟨segsOfPrices [1, 3, 1, 3, 0], by decide⟩, by decide⟩

theorem zone_ne_zZone_witness :
    ∃ c : Center Nat,
      Center.window? zoneDiffWitness.val.items 0 4 = some c ∧
      c.zone.hull = ⟨0, 3, by omega⟩ ∧
      c.zZone.hull = ⟨1, 3, by omega⟩ ∧
      c.zone.hull ≠ c.zZone.hull := by
  have h : (Center.window? zoneDiffWitness.val.items 0 4).any
      (fun c => decide (c.zone.hull = ⟨0, 3, by omega⟩ ∧
        c.zZone.hull = ⟨1, 3, by omega⟩ ∧ c.zone.hull ≠ c.zZone.hull)) = true := by
    decide
  cases hw : Center.window? zoneDiffWitness.val.items 0 4 with
  | none => simp [hw] at h
  | some c =>
    rw [hw] at h
    simp only [Option.any_some, decide_eq_true_eq] at h
    exact ⟨c, rfl, h⟩

/-- 7 段 `Zigzag` 见证：紧接两枢核相交（`z₁.core = [0,1]`, `z₂.core = [1,2]`，单点相触于 1），
    `z₂` 前三段皆触 `z₁.core`，但 `z₂` 的第 4 段 `[2,3]` 延伸 `z₂` 却不触 `z₁.core`。 -/
def p1dFourthSegWitness : Zigzag Nat :=
  ⟨⟨segsOfPrices [1, 0, 1, 0, 2, 1, 3, 2], by decide⟩, by decide⟩

theorem p1d_fourth_seg_not_extends_witness :
    ∃ z₁ z₂ : Center Nat,
      Center.window? p1dFourthSegWitness.val.items 0 3 = some z₁ ∧
      Center.window? p1dFourthSegWitness.val.items 3 7 = some z₂ ∧
      overlaps z₁.core z₂.core ∧
      (Center.window? p1dFourthSegWitness.val.items 0 6).isSome = true ∧
      (Center.window? p1dFourthSegWitness.val.items 0 7).isSome = false := by
  have h1 : (Center.window? p1dFourthSegWitness.val.items 0 3).any (fun z₁ =>
      (Center.window? p1dFourthSegWitness.val.items 3 7).any (fun z₂ =>
        decide (overlaps z₁.core z₂.core))) = true := by decide
  have h6 : (Center.window? p1dFourthSegWitness.val.items 0 6).isSome = true := by decide
  have h7 : (Center.window? p1dFourthSegWitness.val.items 0 7).isSome = false := by decide
  cases hw1 : Center.window? p1dFourthSegWitness.val.items 0 3 with
  | none => simp [hw1] at h1
  | some z₁ =>
    rw [hw1] at h1
    cases hw2 : Center.window? p1dFourthSegWitness.val.items 3 7 with
    | none => simp [hw2] at h1
    | some z₂ =>
      rw [hw2] at h1
      simp only [Option.any_some, decide_eq_true_eq] at h1
      exact ⟨z₁, z₂, rfl, rfl, h1, h6, h7⟩

end P1d

end ChanExplore.Trichotomy
