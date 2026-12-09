module

public import Chan.Defs.Alt.Zigzag
public import Chan.Defs.Center.Center
import Chan.Proofs.CenterBasics
import Chan.Proofs.OrderIntervals

/-!
# 共端交替段列上中枢脱核与第三类离开自动成立（#2634 猜想 2）

本模块证明：对于中枢窗口 `Center.window? xs seed j = some zMax` 在 `j` 处脱核
（`xs[j]? = some leave` 且 `¬ zMax.extendsWith leave`），只要末覆盖段 `xs[j - 1]` 与脱核段 `xs[j]`
满足局部方向相反与定向共端（`JoinedAltPair`，主线 `Zigzag` 自动满足），则**不要求 `xs[j + 1]` 存在**：

1. 无论 `j` 的取值，纯几何首次形态定位 `firstShapeIndex?` 必在脱核一侧命中 `some (j - 1)`，
   而在对侧为 `none`；
2. 若 `j ≥ seed + 4`（中枢至少延伸过一段），前枢的第三类离开自动确立且精确落在 `some (j - 1)`：
   `zMax.departureIndex? .up xs <|> zMax.departureIndex? .down xs = some (j - 1)`；
3. 若 `j = seed + 3`（三段中枢第 4 段即脱核），因 `j - 1 = seed + 2 < seed + 3` 被时序门拦截，
   而 `j = seed + 3` 处被第一次原则拦截，故 `zMax.departureIndex? .up xs <|> zMax.departureIndex? .down xs = none`；
4. 在 `Zigzag` 上，任意窗口的第三类离开下标若存在必等于 `z.stop - 1`（绝不落在跳空位 `z.stop`）。
-/

namespace ChanLab.Tower

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Order
open Chan.Proofs.CenterBasics Chan.Proofs.OrderIntervals

universe u

@[expose] public section

/-- 相邻两段方向相反且定向共端（极小局部几何前提，`Zigzag` 在每处相邻段均自动满足）。 -/
def JoinedAltPair {P : Type u} [LinearOrder P] (s₁ s₂ : Seg P) : Prop :=
  s₁.dir ≠ s₂.dir ∧ s₁.zigEnd = s₂.zigStart

end

public section

variable {P : Type u} [LinearOrder P]

/-- `Zigzag` 的任意相邻两段均满足 `JoinedAltPair`。 -/
theorem zigzag_joinedAltPair (z : Zigzag P) {i : Nat} (hi : i + 1 < z.toAltSeq.items.length) :
    JoinedAltPair (z.toAltSeq.items[i]'(by omega)) (z.toAltSeq.items[i + 1]'hi) := by
  refine ⟨?_, ?_⟩
  · exact (List.isChain_iff_getElem.mp z.toAltSeq.alternating) i hi
  · have hzip : (z.toAltSeq.items[i]'(by omega), z.toAltSeq.items[i + 1]'hi) ∈
        z.toAltSeq.items.zip z.toAltSeq.items.tail := by
      have hlen : i < (z.toAltSeq.items.zip z.toAltSeq.items.tail).length := by
        simp only [List.length_zip, List.length_tail]
        omega
      have hget : (z.toAltSeq.items.zip z.toAltSeq.items.tail)[i]'hlen =
          (z.toAltSeq.items[i]'(by omega), z.toAltSeq.items[i + 1]'hi) := by
        simp [List.getElem_zip, List.getElem_tail]
      rw [← hget]
      exact List.getElem_mem hlen
    exact z.property _ hzip

/-- `Center.window?` 的覆盖段长度、终点与越界性质。 -/
theorem window?_info {xs : List (Seg P)} {seed j : Nat} {z : Center P}
    (hw : Center.window? xs seed j = some z) :
    z.start = seed ∧ z.stop = j ∧ seed + 3 ≤ j ∧ j ≤ xs.length ∧ xs.extract seed j = z.cover := by
  have hcov := window?_cover hw
  have hle : j ≤ xs.length := by
    unfold Center.window? at hw
    split at hw
    · contradiction
    · omega
  have hlen : z.cover.length = j - seed := by
    rw [hcov.2, List.extract_eq_take_drop, List.length_take, List.length_drop]
    omega
  have hge3 : 3 ≤ z.cover.length := by simp [Center.cover]
  have hstop : z.stop = j := by
    unfold Center.stop
    rw [hcov.1, hlen]
    omega
  exact ⟨hcov.1, hstop, by omega, hle, hcov.2.symm⟩

/-- `Center.window?` 覆盖的任意位置 `t ∈ [seed, j)` 的段均与核重叠。 -/
theorem window?_getElem?_overlaps {xs : List (Seg P)} {seed j t : Nat} {z : Center P}
    (hw : Center.window? xs seed j = some z) (ht1 : seed ≤ t) (ht2 : t < j) :
    ∃ s, xs[t]? = some s ∧ s ∈ z.cover ∧ overlaps z.core s.range := by
  obtain ⟨_, _, _, hle, hext⟩ := window?_info hw
  have ht_lt : t < xs.length := by omega
  have hmem : xs[t]'ht_lt ∈ z.cover := by
    rw [← hext, List.extract_eq_take_drop]
    have hk : t - seed < ((xs.drop seed).take (j - seed)).length := by
      simp only [List.length_take, List.length_drop]; omega
    have hget : ((xs.drop seed).take (j - seed))[t - seed]'hk = xs[t]'ht_lt := by
      simp [List.getElem_take, List.getElem_drop, Nat.add_sub_cancel' ht1]
    rw [← hget]
    exact List.getElem_mem hk
  exact ⟨xs[t]'ht_lt, List.getElem?_eq_getElem ht_lt, hmem, cover_overlaps_core z _ hmem⟩

/-- 不重叠闭区间必严格高于或严格低于中枢核。 -/
theorem not_extendsWith_iff_leaves (z : Center P) (s : Seg P) :
    ¬ z.extendsWith s ↔ z.leavesUp s ∨ z.leavesDown s := by
  unfold Center.extendsWith Center.leavesUp Center.leavesDown overlaps strictAbove strictBelow
  constructor
  · intro h
    have hlt : min z.core.hi s.range.hi < max z.core.lo s.range.lo := lt_of_not_ge h
    rcases lt_max_iff.mp hlt with h1 | h2
    · right
      rcases min_lt_iff.mp h1 with h1a | h1b
      · exact False.elim (not_lt_of_ge z.core.ordered h1a)
      · exact h1b
    · left
      rcases min_lt_iff.mp h2 with h2a | h2b
      · exact h2a
      · exact False.elim (not_lt_of_ge s.range.ordered h2b)
  · rintro (hup | hdn) hov
    · have h1 : s.range.lo ≤ z.core.hi :=
        le_trans (le_max_right _ _) (le_trans hov (min_le_left _ _))
      exact not_lt_of_ge h1 hup
    · have h1 : z.core.lo ≤ s.range.hi :=
        le_trans (le_max_left _ _) (le_trans hov (min_le_right _ _))
      exact not_lt_of_ge h1 hdn

/-- 向上脱核的局部几何：触核段 `s₁` 与向上脱核段 `s₂` 共端交替时，
必有 `s₁` 向上且上沿越核、`s₂` 向下，从而直接构成 `thirdBuyEvent`。 -/
theorem leavesUp_thirdBuyEvent_of_joinedAlt {z : Center P} {s₁ s₂ : Seg P}
    (hov : overlaps z.core s₁.range) (hup : z.leavesUp s₂) (hja : JoinedAltPair s₁ s₂) :
    s₁.dir = .up ∧ s₂.dir = .down ∧ z.thirdBuyEvent s₁ s₂ := by
  have hlo1 : s₁.range.lo ≤ z.core.hi :=
    le_trans (le_max_right _ _) (le_trans hov (min_le_left _ _))
  have hstart_ge : s₂.range.lo ≤ s₂.zigStart := by
    unfold Seg.zigStart
    cases s₂.dir
    · exact le_rfl
    · exact s₂.range.ordered
  have hend_gt : z.core.hi < s₁.zigEnd := by
    rw [hja.2]
    exact lt_of_lt_of_le hup hstart_ge
  have hd1 : s₁.dir = .up := by
    cases hd : s₁.dir with
    | up => rfl
    | down =>
      simp only [Seg.zigEnd, hd] at hend_gt
      exact False.elim (not_lt_of_ge hlo1 hend_gt)
  have hd2 : s₂.dir = .down := by
    cases h2 : s₂.dir with
    | down => rfl
    | up => exact False.elim (hja.1 (hd1.trans h2.symm))
  have hhi1 : z.core.hi < s₁.range.hi := by
    simpa [Seg.zigEnd, hd1] using hend_gt
  exact ⟨hd1, hd2, hhi1, hd2, hup⟩

/-- 向下脱核的局部几何：触核段 `s₁` 与向下脱核段 `s₂` 共端交替时，
必有 `s₁` 向下且下沿破核、`s₂` 向上，从而直接构成 `thirdSellEvent`。 -/
theorem leavesDown_thirdSellEvent_of_joinedAlt {z : Center P} {s₁ s₂ : Seg P}
    (hov : overlaps z.core s₁.range) (hdn : z.leavesDown s₂) (hja : JoinedAltPair s₁ s₂) :
    s₁.dir = .down ∧ s₂.dir = .up ∧ z.thirdSellEvent s₁ s₂ := by
  have hhi1 : z.core.lo ≤ s₁.range.hi :=
    le_trans (le_max_left _ _) (le_trans hov (min_le_right _ _))
  have hstart_le : s₂.zigStart ≤ s₂.range.hi := by
    unfold Seg.zigStart
    cases s₂.dir
    · exact s₂.range.ordered
    · exact le_rfl
  have hend_lt : s₁.zigEnd < z.core.lo := by
    rw [hja.2]
    exact lt_of_le_of_lt hstart_le hdn
  have hd1 : s₁.dir = .down := by
    cases hd : s₁.dir with
    | down => rfl
    | up =>
      simp only [Seg.zigEnd, hd] at hend_lt
      exact False.elim (not_lt_of_ge hhi1 hend_lt)
  have hd2 : s₂.dir = .up := by
    cases h2 : s₂.dir with
    | up => rfl
    | down => exact False.elim (hja.1 (hd1.trans h2.symm))
  have hlo1 : s₁.range.lo < z.core.lo := by
    simpa [Seg.zigEnd, hd1] using hend_lt
  exact ⟨hd1, hd2, hlo1, hd2, hdn⟩

/-- 脱核处的 `firstShapeIndex?` 精确刻画（无需 `xs[j + 1]` 存在）：
向上脱核时 `up` 侧首次几何定位为 `some (j - 1)`、`down` 侧为 `none`；向下脱核时对称。 -/
theorem firstShapeIndex?_of_break_joinedAlt {xs : List (Seg P)} {seed j : Nat}
    {zMax : Center P} {sPrev leave : Seg P}
    (hw : Center.window? xs seed j = some zMax)
    (hprev : xs[j - 1]? = some sPrev)
    (hlv : xs[j]? = some leave)
    (hnot : ¬ zMax.extendsWith leave)
    (hja : JoinedAltPair sPrev leave) :
    (zMax.leavesUp leave ∧ zMax.firstShapeIndex? .up xs = some (j - 1) ∧
      zMax.firstShapeIndex? .down xs = none) ∨
    (zMax.leavesDown leave ∧ zMax.firstShapeIndex? .up xs = none ∧
      zMax.firstShapeIndex? .down xs = some (j - 1)) := by
  obtain ⟨hst, hstop, hge3, _, hext⟩ := window?_info hw
  obtain ⟨sPrev', hprev', _, hov'⟩ := window?_getElem?_overlaps hw (t := j - 1) (by omega) (by omega)
  have hov : overlaps zMax.core sPrev.range := by
    have hsEq : sPrev' = sPrev := Option.some.inj (hprev'.symm.trans hprev)
    rwa [← hsEq]
  have hcov : xs.extract zMax.start zMax.stop = zMax.cover := by
    rw [hst, hstop]; exact hext
  have hj1 : j - 1 + 1 = j := by omega
  rcases (not_extendsWith_iff_leaves zMax leave).mp hnot with hup | hdn
  · left
    obtain ⟨_, _, hbuy⟩ := leavesUp_thirdBuyEvent_of_joinedAlt hov hup hja
    have hshapeUp : zMax.thirdShapeAt .up xs (j - 1) = true := by
      rw [thirdShapeAt_up_iff]
      refine ⟨hcov, sPrev, leave, hprev, ?_, Or.inl (by omega), hbuy⟩
      rwa [hj1]
    have hdn1 : zMax.thirdShapeAt .down xs (j - 1) = false := by
      cases h : zMax.thirdShapeAt .down xs (j - 1) with
      | false => rfl
      | true =>
        rw [thirdShapeAt_down_iff] at h
        obtain ⟨_, _, back, _, hback, _, _, _, hdn'⟩ := h
        rw [hj1, hlv] at hback
        cases hback
        exact False.elim (leavesUp_not_leavesDown zMax leave ⟨hup, hdn'⟩)
    have hdn2 : zMax.thirdShapeAt .down xs j = false := by
      cases h : zMax.thirdShapeAt .down xs j with
      | false => rfl
      | true =>
        rw [thirdShapeAt_down_iff] at h
        obtain ⟨_, lv, _, hlv', _, hpos, _⟩ := h
        rw [hlv] at hlv'
        cases hlv'
        rcases hpos with hbad | ⟨_, hdn'⟩
        · omega
        · exact False.elim (leavesUp_not_leavesDown zMax leave ⟨hup, hdn'⟩)
    refine ⟨hup, ?_, ?_⟩
    · simp [Center.firstShapeIndex?, hstop, hshapeUp]
    · simp [Center.firstShapeIndex?, hstop, hdn1, hdn2]
  · right
    obtain ⟨_, _, hsell⟩ := leavesDown_thirdSellEvent_of_joinedAlt hov hdn hja
    have hshapeDn : zMax.thirdShapeAt .down xs (j - 1) = true := by
      rw [thirdShapeAt_down_iff]
      refine ⟨hcov, sPrev, leave, hprev, ?_, Or.inl (by omega), hsell⟩
      rwa [hj1]
    have hup1 : zMax.thirdShapeAt .up xs (j - 1) = false := by
      cases h : zMax.thirdShapeAt .up xs (j - 1) with
      | false => rfl
      | true =>
        rw [thirdShapeAt_up_iff] at h
        obtain ⟨_, _, back, _, hback, _, _, _, hup'⟩ := h
        rw [hj1, hlv] at hback
        cases hback
        exact False.elim (leavesUp_not_leavesDown zMax leave ⟨hup', hdn⟩)
    have hup2 : zMax.thirdShapeAt .up xs j = false := by
      cases h : zMax.thirdShapeAt .up xs j with
      | false => rfl
      | true =>
        rw [thirdShapeAt_up_iff] at h
        obtain ⟨_, lv, _, hlv', _, hpos, _⟩ := h
        rw [hlv] at hlv'
        cases hlv'
        rcases hpos with hbad | ⟨_, hup'⟩
        · omega
        · exact False.elim (leavesUp_not_leavesDown zMax leave ⟨hup', hdn⟩)
    refine ⟨hdn, ?_, ?_⟩
    · simp [Center.firstShapeIndex?, hstop, hup1, hup2]
    · simp [Center.firstShapeIndex?, hstop, hshapeDn]

/-- **猜想 2 主定理（延伸后脱核，局部极小前提）**：
前枢最大窗口 `Center.window? xs seed j = some zMax` 在 `j` 处脱核，
且 `xs[j - 1]` 与 `xs[j]` 共端交替（不要求 `xs[j + 1]` 存在，也不要求 `seed` 是首个成核点）；
若 `seed + 4 ≤ j`，则前枢第三类离开自动确立且精确等于 `some (j - 1)`。 -/
theorem departureIndex?_or_eq_some_of_ge_four {xs : List (Seg P)} {seed j : Nat}
    {zMax : Center P} {sPrev leave : Seg P}
    (hw : Center.window? xs seed j = some zMax)
    (hprev : xs[j - 1]? = some sPrev)
    (hlv : xs[j]? = some leave)
    (hnot : ¬ zMax.extendsWith leave)
    (hja : JoinedAltPair sPrev leave)
    (hge4 : seed + 4 ≤ j) :
    (zMax.departureIndex? .up xs <|> zMax.departureIndex? .down xs) = some (j - 1) := by
  obtain ⟨hst, _, _, _, _⟩ := window?_info hw
  rcases firstShapeIndex?_of_break_joinedAlt hw hprev hlv hnot hja with
    ⟨_, hup, _⟩ | ⟨_, hup, hdn⟩
  · have ht : zMax.thirdAt .up xs (j - 1) = true := by
      simp [Center.thirdAt, hst, hup]; omega
    have hdepUp : zMax.departureIndex? .up xs = some (j - 1) :=
      (departureIndex?_eq_some_iff zMax .up xs (j - 1)).mpr ht
    simp [hdepUp]
  · have hdepUp : zMax.departureIndex? .up xs = none := by
      simp [Center.departureIndex?, Center.thirdAt, hup]
    have ht : zMax.thirdAt .down xs (j - 1) = true := by
      simp [Center.thirdAt, hst, hdn]; omega
    have hdepDn : zMax.departureIndex? .down xs = some (j - 1) :=
      (departureIndex?_eq_some_iff zMax .down xs (j - 1)).mpr ht
    simp [hdepUp, hdepDn]

/-- **猜想 2 主定理（三段中枢第 4 段即脱核，局部极小前提）**：
前枢最大窗口 `Center.window? xs seed (seed + 3) = some zMax` 在 `seed + 3` 处脱核，
且 `xs[seed + 2]` 与 `xs[seed + 3]` 共端交替（无论 `xs[seed + 4]` 是否存在）；
则前枢的第三类离开恒为 `none`。 -/
theorem departureIndex?_or_eq_none_of_eq_three {xs : List (Seg P)} {seed : Nat}
    {zMax : Center P} {sPrev leave : Seg P}
    (hw : Center.window? xs seed (seed + 3) = some zMax)
    (hprev : xs[seed + 2]? = some sPrev)
    (hlv : xs[seed + 3]? = some leave)
    (hnot : ¬ zMax.extendsWith leave)
    (hja : JoinedAltPair sPrev leave) :
    (zMax.departureIndex? .up xs <|> zMax.departureIndex? .down xs) = none := by
  obtain ⟨hst, hstop, _, _, _⟩ := window?_info hw
  have hprev' : xs[(seed + 3) - 1]? = some sPrev := by simpa using hprev
  rcases firstShapeIndex?_of_break_joinedAlt hw hprev' hlv hnot hja with
    ⟨_, hup, hdn⟩ | ⟨_, hup, hdn⟩
  · have ht1 : zMax.thirdAt .up xs (seed + 2) = false := by
      unfold Center.thirdAt
      have : ¬ (seed + 3 ≤ seed + 2) := by omega
      simp [hst, this]
    have ht2 : zMax.thirdAt .up xs (seed + 3) = false := by
      unfold Center.thirdAt
      simp [hup]
    have hdepUp : zMax.departureIndex? .up xs = none := by
      simp [Center.departureIndex?, hstop, ht1, ht2]
    have hdepDn : zMax.departureIndex? .down xs = none := by
      simp [Center.departureIndex?, Center.thirdAt, hdn]
    simp [hdepUp, hdepDn]
  · have hdepUp : zMax.departureIndex? .up xs = none := by
      simp [Center.departureIndex?, Center.thirdAt, hup]
    have ht1 : zMax.thirdAt .down xs (seed + 2) = false := by
      unfold Center.thirdAt
      have : ¬ (seed + 3 ≤ seed + 2) := by omega
      simp [hst, this]
    have ht2 : zMax.thirdAt .down xs (seed + 3) = false := by
      unfold Center.thirdAt
      simp [hdn]
    have hdepDn : zMax.departureIndex? .down xs = none := by
      simp [Center.departureIndex?, hstop, ht1, ht2]
    simp [hdepUp, hdepDn]

/-- `Zigzag` 特化（猜想 2 延伸情形）：`j ≥ seed + 4` 且 `xs[j]` 脱核时，第三类离开精确为 `some (j - 1)`。 -/
theorem zigzag_departureIndex?_or_eq_some_of_ge_four (zz : Zigzag P) {seed j : Nat}
    {zMax : Center P} {leave : Seg P}
    (hw : Center.window? zz.toAltSeq.items seed j = some zMax)
    (hlv : zz.toAltSeq.items[j]? = some leave)
    (hnot : ¬ zMax.extendsWith leave)
    (hge4 : seed + 4 ≤ j) :
    (zMax.departureIndex? .up zz.toAltSeq.items <|>
      zMax.departureIndex? .down zz.toAltSeq.items) = some (j - 1) := by
  have hj_lt : j < zz.toAltSeq.items.length := by
    by_contra h
    rw [List.getElem?_eq_none (by omega)] at hlv
    cases hlv
  have hprev : zz.toAltSeq.items[j - 1]? = some (zz.toAltSeq.items[j - 1]'(by omega)) :=
    List.getElem?_eq_getElem (by omega)
  have hja : JoinedAltPair (zz.toAltSeq.items[j - 1]'(by omega)) leave := by
    have hEq : zz.toAltSeq.items[j]'hj_lt = leave := by
      rw [List.getElem?_eq_getElem hj_lt] at hlv
      exact Option.some.inj hlv
    rw [← hEq]
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ j)] using
      zigzag_joinedAltPair zz (i := j - 1) (by omega)
  exact departureIndex?_or_eq_some_of_ge_four hw hprev hlv hnot hja hge4

/-- `Zigzag` 特化（猜想 2 三段脱核情形）：`j = seed + 3` 且 `xs[j]` 脱核时，第三类离开恒为 `none`。 -/
theorem zigzag_departureIndex?_or_eq_none_of_eq_three (zz : Zigzag P) {seed : Nat}
    {zMax : Center P} {leave : Seg P}
    (hw : Center.window? zz.toAltSeq.items seed (seed + 3) = some zMax)
    (hlv : zz.toAltSeq.items[seed + 3]? = some leave)
    (hnot : ¬ zMax.extendsWith leave) :
    (zMax.departureIndex? .up zz.toAltSeq.items <|>
      zMax.departureIndex? .down zz.toAltSeq.items) = none := by
  have hj_lt : seed + 3 < zz.toAltSeq.items.length := by
    by_contra h
    rw [List.getElem?_eq_none (by omega)] at hlv
    cases hlv
  have hprev : zz.toAltSeq.items[seed + 2]? = some (zz.toAltSeq.items[seed + 2]'(by omega)) :=
    List.getElem?_eq_getElem (by omega)
  have hja : JoinedAltPair (zz.toAltSeq.items[seed + 2]'(by omega)) leave := by
    have hEq : zz.toAltSeq.items[seed + 3]'hj_lt = leave := by
      rw [List.getElem?_eq_getElem hj_lt] at hlv
      exact Option.some.inj hlv
    rw [← hEq]
    exact zigzag_joinedAltPair zz (i := seed + 2) (by omega)
  exact departureIndex?_or_eq_none_of_eq_three hw hprev hlv hnot hja

/-- 推论（`Zigzag` 上无跳空离开）：若窗口 `z` 在 `xs`（来自 `Zigzag`）上确立了第三类离开 `k`，
则必有 `k = z.stop - 1` 且 `z.start + 4 ≤ z.stop`。 -/
theorem zigzag_departureIndex?_eq_stop_sub_one (zz : Zigzag P) {seed j k : Nat}
    {z : Center P} {d : Dir}
    (hw : Center.window? zz.toAltSeq.items seed j = some z)
    (hdep : z.departureIndex? d zz.toAltSeq.items = some k) :
    k = z.stop - 1 ∧ z.start + 4 ≤ z.stop := by
  obtain ⟨hst, hstop, hge3, _, _⟩ := window?_info hw
  have ht : z.thirdAt d zz.toAltSeq.items k = true :=
    (departureIndex?_eq_some_iff z d zz.toAltSeq.items k).mp hdep
  have htime : z.start + 3 ≤ k := thirdAt_imp_start_add_three_le ht
  have hsh : z.thirdShapeAt d zz.toAltSeq.items k = true := thirdAt_imp_thirdShapeAt ht
  rcases thirdShapeAt_position hsh with h1 | h2
  · exact ⟨by omega, by omega⟩
  · have hnot : ∃ leave, zz.toAltSeq.items[j]? = some leave ∧ ¬ z.extendsWith leave := by
      cases d with
      | up =>
        rw [thirdShapeAt_up_iff] at hsh
        obtain ⟨_, lv, _, hlv, _, hpos, _⟩ := hsh
        rcases hpos with hbad | ⟨_, hup⟩
        · omega
        · rw [h2, hstop] at hlv
          exact ⟨lv, hlv, (not_extendsWith_iff_leaves z lv).mpr (Or.inl hup)⟩
      | down =>
        rw [thirdShapeAt_down_iff] at hsh
        obtain ⟨_, lv, _, hlv, _, hpos, _⟩ := hsh
        rcases hpos with hbad | ⟨_, hdn⟩
        · omega
        · rw [h2, hstop] at hlv
          exact ⟨lv, hlv, (not_extendsWith_iff_leaves z lv).mpr (Or.inr hdn)⟩
    obtain ⟨leave, hlv, hnot_ext⟩ := hnot
    have hj_lt : j < zz.toAltSeq.items.length := by
      by_contra h
      rw [List.getElem?_eq_none (by omega)] at hlv
      cases hlv
    have hprev : zz.toAltSeq.items[j - 1]? = some (zz.toAltSeq.items[j - 1]'(by omega)) :=
      List.getElem?_eq_getElem (by omega)
    have hja : JoinedAltPair (zz.toAltSeq.items[j - 1]'(by omega)) leave := by
      have hEq : zz.toAltSeq.items[j]'hj_lt = leave := by
        rw [List.getElem?_eq_getElem hj_lt] at hlv
        exact Option.some.inj hlv
      rw [← hEq]
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ j)] using
        zigzag_joinedAltPair zz (i := j - 1) (by omega)
    have hfirst : z.firstShapeIndex? d zz.toAltSeq.items = some k := by
      unfold Center.thirdAt at ht
      simp only [Bool.and_eq_true, beq_iff_eq] at ht
      exact ht.2
    rcases firstShapeIndex?_of_break_joinedAlt hw hprev hlv hnot_ext hja with
      ⟨_, hup, hdn⟩ | ⟨_, hup, hdn⟩
    · cases d with
      | up => rw [hup] at hfirst; injection hfirst with heq; omega
      | down => rw [hdn] at hfirst; cases hfirst
    · cases d with
      | up => rw [hup] at hfirst; cases hfirst
      | down => rw [hdn] at hfirst; injection hfirst with heq; omega

end

end ChanLab.Tower
