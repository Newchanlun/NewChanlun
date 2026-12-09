module

public import ChanLab.Proved.Tower.RewriteJumpBounds
public import ChanLab.Proved.Tower.SettledParity
public import ChanLab.Proved.Tower.BlockLengthBounds
import Chan.Proofs.CenterBasics
import Chan.Proofs.OrderIntervals

/-!
# 结构保护价位与跌回核内失效修正定理（#2634 猜想第二批甲，猜想 1 与猜想 2 修正）

本模块针对默认九段规则 `R := carryNineRule CarryNineParams.default`，证明：

## 一、猜想 1（结构保护价位）
对任意价格线性序 `P : Type u`、任意前缀延长 `xs <+: ys`、任意起点 `i`、层深 `k` 与既往切点表 `past`：
1. **一般段列保护定理（向上 / 向下对偶）**：若 `winners R k xs past i = [j]`，
   `firstSeedFrom xs i = some seed`，`Center.window? xs seed j = some zMax`：
   - 向上保护：若 `ys` 从第 `j` 段起的所有段都满足 `zMax.zZone.hull.hi < s.range.lo`（严格高于 `GG`），
     则 `winners R k ys past i = [j]` 且 `(walkRow R k ys past i).head? = some j`；
   - 向下保护：若 `ys` 从第 `j` 段起的所有段都满足 `s.range.hi < zMax.zZone.hull.lo`（严格低于 `DD`），
     则 `winners R k ys past i = [j]` 且 `(walkRow R k ys past i).head? = some j`。
   该定理同时涵盖普通块与九段封顶升级块；对途径二升级块（已在 `xs` 上确认），块尾本就无条件冻结。
2. **统一块型保护定理**：不论 `xs` 上首块是普通块还是升级块，只要在 `Center.window? xs seed j = some zMax`
   存在时从 `j` 段起所有段严格高于 `GG`（或严格低于 `DD`），首块尾必保持为 `j`。
3. **`Zigzag` 有界 10 段与价位点版本**：在 `xs ys : Zigzag P` 上，只需保护 `[j, j + 10)` 内的段；
   且向上脱核时，「从 `j` 段起的全部段终点（即离开段 `j - 1` 之后的所有端点）严格高于 `GG`」
   自动推出「从 `j` 段起的全部段严格高于 `GG`」，从而首块尾保持为 `j`。

## 二、猜想 2 修正形式（跌回核内或触及 `GG` 在何种条件下必然改写）
原猜想 2 已被 9 段反例否证（见 `ChanLab.Refuted.Tower.CoreReturnInvalidatesThirdBuy`）。
本模块证明两条精确的修正充分条件（向上与向下对偶）：
1. **后枢延伸期触及 `GG`（含跌回核内）必然改写**：在 `Zigzag` 上，首块为 4 至 8 段向上脱核普通块
   （`seed + 4 ≤ j < seed + 9`），若存在首个后枢延伸窗口 `Center.window? ys n m = some next`
   （`firstSeedFrom ys j = some n`、`m ≤ n + 9`）、`next` 中某条 Z 段的低点 `≤ zMax.zZone.hull.hi`
   （特别地，落入 `[ZD, ZG]`）且合并区间满足 `blockExtWithin 9 (ys.extract i m) = true`，
   则 `ys` 上首块尾不再是 `j`；向下对偶同证；
2. **紧接回撤 `ys[j + 2]` 跌回核内必然改写**：在同一前提下，只要 `j + 3 ≤ ys.length`、
   `ys[j + 2]` 的低点 `≤ zMax.core.hi`（落入或击穿核上沿 `ZG`）且 `blockExtWithin 9 (ys.extract i (j + 3)) = true`，
   则 `j, j + 1, j + 2` 自动成核并扩张，首块尾必然不再是 `j`。
-/

namespace ChanLab.Tower

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open Chan.Proofs.CanonicalTower Chan.Proofs.CenterBasics Chan.Proofs.InterfaceLaws
open Chan.Proofs.OrderIntervals

universe u

public section

variable {P : Type u} [LinearOrder P]

/-! ## 辅助引理：`walkRow.head?`、`zZone` 上下界、`window?` 覆盖段与升级块竞争 -/

/-- 辅助引理：`winners r k xs past i = [j]` 推出 `(walkRow r k xs past i).head? = some j`。 -/
theorem walkRow_head?_of_winners {r : BlockRule.{u}} {k i j : Nat}
    {xs : List (Seg P)} {past : List Nat}
    (h : winners r k xs past i = [j]) :
    (walkRow r k xs past i).head? = some j := by
  rw [walkRow.eq_1, h]
  simp

/-- 若 `z` 的所有 Z 段低点均严格大于 `p`，则 `p < z.zZone.hull.lo`。 -/
theorem zZone_hull_lo_gt_of_zSegs {z : Center P} {p : P}
    (h : ∀ s ∈ z.zSegs, p < s.range.lo) :
    p < z.zZone.hull.lo := by
  have hfold : ∀ (acc : CoreHull P) (l : List (Seg P)),
      p < acc.hull.lo → (∀ s ∈ l, p < s.range.lo) →
      p < (l.foldl (fun x s => ⟨x.core,
        ⟨min x.hull.lo s.range.lo, max x.hull.hi s.range.hi,
          le_trans (min_le_left _ _) (le_trans x.hull.ordered (le_max_left _ _))⟩,
        le_trans (min_le_left _ _) x.inside.1, le_trans x.inside.2 (le_max_left _ _)⟩) acc).hull.lo := by
    intro acc l
    induction l generalizing acc with
    | nil => intro ha _; exact ha
    | cons s tl ih =>
      intro ha hl
      apply ih
      · exact lt_min ha (hl s (by simp))
      · intro s' hs'; exact hl s' (by simp [hs'])
  have ha_lt : p < z.a.range.lo := h z.a (a_mem_zSegs z)
  have hcore_lt : p < z.core.lo := lt_of_lt_of_le ha_lt (seed_contains_core z).1.1
  exact hfold ⟨z.core, z.core, le_refl _, le_refl _⟩ z.zSegs hcore_lt h

/-- 对偶引理：若 `z` 的所有 Z 段高点均严格小于 `p`，则 `z.zZone.hull.hi < p`。 -/
theorem zZone_hull_hi_lt_of_zSegs {z : Center P} {p : P}
    (h : ∀ s ∈ z.zSegs, s.range.hi < p) :
    z.zZone.hull.hi < p := by
  have hfold : ∀ (acc : CoreHull P) (l : List (Seg P)),
      acc.hull.hi < p → (∀ s ∈ l, s.range.hi < p) →
      (l.foldl (fun x s => ⟨x.core,
        ⟨min x.hull.lo s.range.lo, max x.hull.hi s.range.hi,
          le_trans (min_le_left _ _) (le_trans x.hull.ordered (le_max_left _ _))⟩,
        le_trans (min_le_left _ _) x.inside.1, le_trans x.inside.2 (le_max_left _ _)⟩) acc).hull.hi < p := by
    intro acc l
    induction l generalizing acc with
    | nil => intro ha _; exact ha
    | cons s tl ih =>
      intro ha hl
      apply ih
      · exact max_lt ha (hl s (by simp))
      · intro s' hs'; exact hl s' (by simp [hs'])
  have ha_lt : z.a.range.hi < p := h z.a (a_mem_zSegs z)
  have hcore_lt : z.core.hi < p := lt_of_le_of_lt (seed_contains_core z).1.2 ha_lt
  exact hfold ⟨z.core, z.core, le_refl _, le_refl _⟩ z.zSegs hcore_lt h

/-- 辅助引理：`Center.window? ys n m = some next` 中任意覆盖段都落在 `ys` 的 `[n, m)` 下标区间内。 -/
theorem mem_window?_cover_exists_idx {ys : List (Seg P)} {n m : Nat} {next : Center P} {s : Seg P}
    (hw : Center.window? ys n m = some next) (hs : s ∈ next.cover) :
    ∃ t, n ≤ t ∧ t < m ∧ ys[t]? = some s := by
  obtain ⟨_, _, _, hmlen, hext⟩ := window?_info hw
  rw [← hext] at hs
  obtain ⟨u, hu_lt0, hu_eq⟩ := List.mem_iff_getElem.mp hs
  have hu_lt : u < min (m - n) (ys.length - n) := by
    simpa [List.extract] using hu_lt0
  refine ⟨n + u, by omega, by omega, ?_⟩
  have hget : (ys.extract n m)[u]'hu_lt0 = ys[n + u]'(by omega) := by
    simp [List.extract]
  rw [List.getElem?_eq_getElem (by omega), ← hget, hu_eq]

/-- 辅助引理：若 `Center.window? ys seed j = some zMax`，则 `earlyTimingPullback ys seed j = false`。 -/
theorem earlyTimingPullback_false_at_window {ys : List (Seg P)} {seed j : Nat} {zMax : Center P}
    (hzy : Center.window? ys seed j = some zMax) :
    earlyTimingPullback ys seed j = false := by
  by_contra hne
  have htrue : earlyTimingPullback ys seed j = true := Bool.eq_true_of_not_eq_false hne
  unfold earlyTimingPullback at htrue
  obtain ⟨extra, _, hextra⟩ := List.any_eq_true.mp htrue
  cases hw_e : Center.window? (ys.take j) seed (seed + 3 + extra) with
  | none => simp [hw_e] at hextra
  | some z =>
    simp only [hw_e] at hextra
    have hlen_w := (window?_le_len hw_e).2
    have hle_j : seed + 3 + extra ≤ j := by
      simp only [List.length_take] at hlen_w; omega
    have hwy : Center.window? ys seed (seed + 3 + extra) = some z := by
      rw [window?_prefix (List.take_prefix j ys) hlen_w, hw_e]
    rcases Nat.lt_or_eq_of_le hle_j with hlt | heq
    · have hdu := departureIndex?_none_of_longer_window hwy hzy hlt .up (t := j)
      have hdd := departureIndex?_none_of_longer_window hwy hzy hlt .down (t := j)
      simp [hdu, hdd] at hextra
    · have hstop_j : z.stop = j := by rw [(window?_info hwy).2.1, heq]
      have hno_dep : ∀ d, z.departureIndex? d (ys.take j) = none := by
        intro d
        cases hd : z.departureIndex? d (ys.take j) with
        | none => rfl
        | some k =>
          exfalso
          have hth := (departureIndex?_eq_some_iff z d (ys.take j) k).mp hd
          have hsh := ((thirdAt_iff z d (ys.take j) k).mp hth).2.1
          have hpos := ((thirdAt_iff z d (ys.take j) k).mp hth).2.2
          have hlen_t : (ys.take j).length ≤ j := List.length_take_le j ys
          cases d with
          | up =>
            obtain ⟨_, _, _, _, hbk, _, _⟩ := (thirdShapeAt_up_iff z (ys.take j) k).mp hsh
            have hbk_lt := (List.getElem?_eq_some_iff.mp hbk).1
            omega
          | down =>
            obtain ⟨_, _, _, _, hbk, _, _⟩ := (thirdShapeAt_down_iff z (ys.take j) k).mp hsh
            have hbk_lt := (List.getElem?_eq_some_iff.mp hbk).1
            omega
      simp [hno_dep .up, hno_dep .down] at hextra

/-- 辅助引理：在 `ys` 上若 `carryClass default ys past i m = some 1`（存在升级候选），
而 `j` 处 `carryClass default ys past i j ≠ some 1`，则 `j` 不可能成为 `winners`。 -/
theorem winners_ne_of_upgrade_exists {ys : List (Seg P)} {k i j m : Nat} {past : List Nat}
    (hm_up : carryClass CarryNineParams.default ys past i m = some 1)
    (hj_not_up : carryClass CarryNineParams.default ys past i j ≠ some 1) :
    winners (carryNineRule CarryNineParams.default) k ys past i ≠ [j] := by
  intro hwin
  have hpref : (carryNineRule CarryNineParams.default).preferred k ys past i j = true := by
    have hmem : j ∈ winners (carryNineRule CarryNineParams.default) k ys past i := by simp [hwin]
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hmem
    exact (List.mem_filter.mp hp).2
  obtain ⟨sc', hsc', _, _, hmax⟩ := pref_info _ hpref
  change carryScore CarryNineParams.default ys past i j = some sc' at hsc'
  rcases carryScore_default_cases hsc' with ⟨_, rfl⟩ | ⟨hc1, _⟩
  · obtain ⟨u, _, _, hu2, _⟩ := exists_min_upgrade_score_two hm_up
    have ⟨hiu, hulen⟩ := carryNine_contracts CarryNineParams.default k ys past i u
      (by simp [carryNineRule, hu2])
    have hmem2 : (u, 2) ∈ (carryNineRule CarryNineParams.default).ends k ys past i :=
      ranked_mem (carryNineRule CarryNineParams.default) hiu hulen hu2
    have h2le := hmax (u, 2) hmem2
    omega
  · exact hj_not_up hc1

/-- 辅助引理：若 `ys` 在 `[j, t)` 上所有段均严格高于 `zMax.zZone.hull.hi`，
且 `zMax = window? ys seed j` 在 `j` 处脱核，则 `earlyTimingPullback ys seed t = false`。 -/
theorem earlyTimingPullback_false_of_above_GG {ys : List (Seg P)} {seed j t : Nat}
    {zMax : Center P} {leave : Seg P}
    (hzy : Center.window? ys seed j = some zMax)
    (hlvy : ys[j]? = some leave)
    (hnot : ¬ zMax.extendsWith leave)
    (hguard : ∀ idx, j ≤ idx → idx < t → ∀ s, ys[idx]? = some s → zMax.zZone.hull.hi < s.range.lo) :
    earlyTimingPullback ys seed t = false := by
  by_contra hne
  have htrue : earlyTimingPullback ys seed t = true := Bool.eq_true_of_not_eq_false hne
  unfold earlyTimingPullback at htrue
  obtain ⟨extra, _, hextra⟩ := List.any_eq_true.mp htrue
  cases hw_e : Center.window? (ys.take t) seed (seed + 3 + extra) with
  | none => simp [hw_e] at hextra
  | some z =>
    simp only [hw_e] at hextra
    have hlen_w := (window?_le_len hw_e).2
    have hwy : Center.window? ys seed (seed + 3 + extra) = some z := by
      rw [window?_prefix (List.take_prefix t ys) hlen_w, hw_e]
    have heq_j : seed + 3 + extra = j := by
      rcases Nat.lt_trichotomy (seed + 3 + extra) j with hlt | heq | hgt
      · exfalso
        have hdu := departureIndex?_none_of_longer_window hwy hzy hlt .up (t := t)
        have hdd := departureIndex?_none_of_longer_window hwy hzy hlt .down (t := t)
        simp [hdu, hdd] at hextra
      · exact heq
      · exfalso
        rw [window?_none_of_not_extendsWith hzy hlvy hnot hgt] at hwy
        cases hwy
    rw [heq_j, hzy] at hwy
    injection hwy with hz_eq
    subst hz_eq
    cases hdt : zMax.departureIndex? .up (ys.take t) <|> zMax.departureIndex? .down (ys.take t) with
    | none => simp [hdt] at hextra
    | some k =>
      simp only [hdt, Option.bind_some] at hextra
      have hstop_j : zMax.stop = j := (window?_info hzy).2.1
      have hk_ge : j ≤ k + 1 := by
        have hor : zMax.departureIndex? .up (ys.take t) = some k ∨
            zMax.departureIndex? .down (ys.take t) = some k := by
          cases hu : zMax.departureIndex? .up (ys.take t) with
          | some ku => rw [hu] at hdt; exact Or.inl (by rw [Option.some.inj hdt])
          | none => rw [hu] at hdt; exact Or.inr hdt
        rcases hor with hu | hd
        · have hth := (departureIndex?_eq_some_iff zMax .up (ys.take t) k).mp hu
          have hpos := ((thirdAt_iff zMax .up (ys.take t) k).mp hth).2.2
          omega
        · have hth := (departureIndex?_eq_some_iff zMax .down (ys.take t) k).mp hd
          have hpos := ((thirdAt_iff zMax .down (ys.take t) k).mp hth).2.2
          omega
      cases hnt : firstSeedFrom (ys.take t) (k + 1) with
      | none => simp [hnt] at hextra
      | some n =>
        simp only [hnt, Option.any_some] at hextra
        have hn_ge : k + 1 ≤ n := (firstSeedFrom_props hnt).1
        cases hwn : Center.window? (ys.take t) n t with
        | none => simp [hwn] at hextra
        | some next =>
          simp only [hwn, Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at hextra
          have hwf := window?_info hwn
          have hnext_y : Center.window? ys n t = some next := by
            rw [window?_prefix (List.take_prefix t ys) hwf.2.2.2.1, hwn]
          have hlo_gt : zMax.zZone.hull.hi < next.zZone.hull.lo := by
            apply zZone_hull_lo_gt_of_zSegs
            intro s hs
            have hcov : s ∈ next.cover := (zSegs_sublist next).subset hs
            obtain ⟨idx, hidx_ge, hidx_lt, hget⟩ := mem_window?_cover_exists_idx hnext_y hcov
            exact hguard idx (by omega) hidx_lt s hget
          have hrel : relPos zMax.zZone next.zZone = .separatedUp := by
            unfold relPos
            have hg : gapUp zMax.zZone.hull next.zZone.hull := hlo_gt
            simp [hg]
          have hfalse : expandsWith zMax next = false := by
            simp [expandsWith, hrel]
          rw [hfalse] at hextra
          cases hextra.2

/-- 对偶辅助引理：若 `ys` 在 `[j, t)` 上所有段均严格低于 `zMax.zZone.hull.lo`，
且 `zMax = window? ys seed j` 在 `j` 处脱核，则 `earlyTimingPullback ys seed t = false`。 -/
theorem earlyTimingPullback_false_of_below_DD {ys : List (Seg P)} {seed j t : Nat}
    {zMax : Center P} {leave : Seg P}
    (hzy : Center.window? ys seed j = some zMax)
    (hlvy : ys[j]? = some leave)
    (hnot : ¬ zMax.extendsWith leave)
    (hguard : ∀ idx, j ≤ idx → idx < t → ∀ s, ys[idx]? = some s → s.range.hi < zMax.zZone.hull.lo) :
    earlyTimingPullback ys seed t = false := by
  by_contra hne
  have htrue : earlyTimingPullback ys seed t = true := Bool.eq_true_of_not_eq_false hne
  unfold earlyTimingPullback at htrue
  obtain ⟨extra, _, hextra⟩ := List.any_eq_true.mp htrue
  cases hw_e : Center.window? (ys.take t) seed (seed + 3 + extra) with
  | none => simp [hw_e] at hextra
  | some z =>
    simp only [hw_e] at hextra
    have hlen_w := (window?_le_len hw_e).2
    have hwy : Center.window? ys seed (seed + 3 + extra) = some z := by
      rw [window?_prefix (List.take_prefix t ys) hlen_w, hw_e]
    have heq_j : seed + 3 + extra = j := by
      rcases Nat.lt_trichotomy (seed + 3 + extra) j with hlt | heq | hgt
      · exfalso
        have hdu := departureIndex?_none_of_longer_window hwy hzy hlt .up (t := t)
        have hdd := departureIndex?_none_of_longer_window hwy hzy hlt .down (t := t)
        simp [hdu, hdd] at hextra
      · exact heq
      · exfalso
        rw [window?_none_of_not_extendsWith hzy hlvy hnot hgt] at hwy
        cases hwy
    rw [heq_j, hzy] at hwy
    injection hwy with hz_eq
    subst hz_eq
    cases hdt : zMax.departureIndex? .up (ys.take t) <|> zMax.departureIndex? .down (ys.take t) with
    | none => simp [hdt] at hextra
    | some k =>
      simp only [hdt, Option.bind_some] at hextra
      have hstop_j : zMax.stop = j := (window?_info hzy).2.1
      have hk_ge : j ≤ k + 1 := by
        have hor : zMax.departureIndex? .up (ys.take t) = some k ∨
            zMax.departureIndex? .down (ys.take t) = some k := by
          cases hu : zMax.departureIndex? .up (ys.take t) with
          | some ku => rw [hu] at hdt; exact Or.inl (by rw [Option.some.inj hdt])
          | none => rw [hu] at hdt; exact Or.inr hdt
        rcases hor with hu | hd
        · have hth := (departureIndex?_eq_some_iff zMax .up (ys.take t) k).mp hu
          have hpos := ((thirdAt_iff zMax .up (ys.take t) k).mp hth).2.2
          omega
        · have hth := (departureIndex?_eq_some_iff zMax .down (ys.take t) k).mp hd
          have hpos := ((thirdAt_iff zMax .down (ys.take t) k).mp hth).2.2
          omega
      cases hnt : firstSeedFrom (ys.take t) (k + 1) with
      | none => simp [hnt] at hextra
      | some n =>
        simp only [hnt, Option.any_some] at hextra
        have hn_ge : k + 1 ≤ n := (firstSeedFrom_props hnt).1
        cases hwn : Center.window? (ys.take t) n t with
        | none => simp [hwn] at hextra
        | some next =>
          simp only [hwn, Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at hextra
          have hwf := window?_info hwn
          have hnext_y : Center.window? ys n t = some next := by
            rw [window?_prefix (List.take_prefix t ys) hwf.2.2.2.1, hwn]
          have hhi_lt : next.zZone.hull.hi < zMax.zZone.hull.lo := by
            apply zZone_hull_hi_lt_of_zSegs
            intro s hs
            have hcov : s ∈ next.cover := (zSegs_sublist next).subset hs
            obtain ⟨idx, hidx_ge, hidx_lt, hget⟩ := mem_window?_cover_exists_idx hnext_y hcov
            exact hguard idx (by omega) hidx_lt s hget
          have hnot_up : ¬ gapUp zMax.zZone.hull next.zZone.hull := by
            intro hg
            have hlt1 := lt_of_le_of_lt next.zZone.hull.ordered hhi_lt
            have hlt2 := lt_of_le_of_lt zMax.zZone.hull.ordered hg
            exact lt_asymm hlt1 hlt2
          have hrel : relPos zMax.zZone next.zZone = .separatedDown := by
            unfold relPos
            have hg : gapDown zMax.zZone.hull next.zZone.hull := hhi_lt
            simp [hnot_up, hg]
          have hfalse : expandsWith zMax next = false := by
            simp [expandsWith, hrel]
          rw [hfalse] at hextra
          cases hextra.2

/-! ## 一、猜想 1 主定理（结构保护价位） -/

/-- **猜想 1 主定理（向上结构保护价位，任意段列、任意起点与层深）**：
若 `xs <+: ys`，`winners R k xs past i = [j]`，`firstSeedFrom xs i = some seed`，
`Center.window? xs seed j = some zMax`，且 `ys` 从第 `j` 段起的所有段都严格高于 `zMax.zZone.hull.hi`（`GG`），
则 `winners R k ys past i = [j]`。 -/
theorem structural_stop_up_winners {xs ys : List (Seg P)} (hpre : xs <+: ys)
    {k i seed j : Nat} {past : List Nat} {zMax : Center P}
    (hx : winners (carryNineRule CarryNineParams.default) k xs past i = [j])
    (hseed : firstSeedFrom xs i = some seed)
    (hw : Center.window? xs seed j = some zMax)
    (hguard : ∀ t, j ≤ t → ∀ s, ys[t]? = some s → zMax.zZone.hull.hi < s.range.lo) :
    winners (carryNineRule CarryNineParams.default) k ys past i = [j] := by
  obtain ⟨j', hwy, hcase⟩ := rewrite_dichotomy hpre hx
  rcases hcase with rfl | ⟨_, _, seed', z', leave, hseed', _, _, hzw', hlv', hnot', hpull, _, _, _⟩
  · exact hwy
  · exfalso
    rw [hseed] at hseed'
    injection hseed' with hsEq
    subst hsEq
    rw [hw] at hzw'
    injection hzw' with hzEq
    subst hzEq
    have hjle := (window?_info hw).2.2.2.1
    have hjlt : j < xs.length := (List.getElem?_eq_some_iff.mp hlv').1
    have hzy : Center.window? ys seed j = some zMax := by
      rw [window?_prefix hpre hjle, hw]
    have hlvy : ys[j]? = some leave := by
      rw [← getElem?_of_prefix hpre hjlt, hlv']
    have hfalse := earlyTimingPullback_false_of_above_GG (t := j') hzy hlvy hnot'
      (fun idx hge _ s hget => hguard idx hge s hget)
    rw [hfalse] at hpull
    cases hpull

/-- **猜想 1 推论（向上保护，`walkRow.head?` 版）**。 -/
theorem structural_stop_up_head {xs ys : List (Seg P)} (hpre : xs <+: ys)
    {k i seed j : Nat} {past : List Nat} {zMax : Center P}
    (hx : (walkRow (carryNineRule CarryNineParams.default) k xs past i).head? = some j)
    (hseed : firstSeedFrom xs i = some seed)
    (hw : Center.window? xs seed j = some zMax)
    (hguard : ∀ t, j ≤ t → ∀ s, ys[t]? = some s → zMax.zZone.hull.hi < s.range.lo) :
    (walkRow (carryNineRule CarryNineParams.default) k ys past i).head? = some j := by
  have hwx := winners_of_walkRow_head?_some hx
  exact walkRow_head?_of_winners (structural_stop_up_winners hpre hwx hseed hw hguard)

/-- **猜想 1 主定理（向下结构保护价位，对偶版，任意段列）**：
若 `ys` 从第 `j` 段起的所有段都严格低于 `zMax.zZone.hull.lo`（`DD`），
则 `winners R k ys past i = [j]`。 -/
theorem structural_stop_down_winners {xs ys : List (Seg P)} (hpre : xs <+: ys)
    {k i seed j : Nat} {past : List Nat} {zMax : Center P}
    (hx : winners (carryNineRule CarryNineParams.default) k xs past i = [j])
    (hseed : firstSeedFrom xs i = some seed)
    (hw : Center.window? xs seed j = some zMax)
    (hguard : ∀ t, j ≤ t → ∀ s, ys[t]? = some s → s.range.hi < zMax.zZone.hull.lo) :
    winners (carryNineRule CarryNineParams.default) k ys past i = [j] := by
  obtain ⟨j', hwy, hcase⟩ := rewrite_dichotomy hpre hx
  rcases hcase with rfl | ⟨_, _, seed', z', leave, hseed', _, _, hzw', hlv', hnot', hpull, _, _, _⟩
  · exact hwy
  · exfalso
    rw [hseed] at hseed'
    injection hseed' with hsEq
    subst hsEq
    rw [hw] at hzw'
    injection hzw' with hzEq
    subst hzEq
    have hjle := (window?_info hw).2.2.2.1
    have hjlt : j < xs.length := (List.getElem?_eq_some_iff.mp hlv').1
    have hzy : Center.window? ys seed j = some zMax := by
      rw [window?_prefix hpre hjle, hw]
    have hlvy : ys[j]? = some leave := by
      rw [← getElem?_of_prefix hpre hjlt, hlv']
    have hfalse := earlyTimingPullback_false_of_below_DD (t := j') hzy hlvy hnot'
      (fun idx hge _ s hget => hguard idx hge s hget)
    rw [hfalse] at hpull
    cases hpull

/-- **猜想 1 推论（向下保护，`walkRow.head?` 版）**。 -/
theorem structural_stop_down_head {xs ys : List (Seg P)} (hpre : xs <+: ys)
    {k i seed j : Nat} {past : List Nat} {zMax : Center P}
    (hx : (walkRow (carryNineRule CarryNineParams.default) k xs past i).head? = some j)
    (hseed : firstSeedFrom xs i = some seed)
    (hw : Center.window? xs seed j = some zMax)
    (hguard : ∀ t, j ≤ t → ∀ s, ys[t]? = some s → s.range.hi < zMax.zZone.hull.lo) :
    (walkRow (carryNineRule CarryNineParams.default) k ys past i).head? = some j := by
  have hwx := winners_of_walkRow_head?_some hx
  exact walkRow_head?_of_winners (structural_stop_down_winners hpre hwx hseed hw hguard)

/-- **猜想 1 统一块型版（普通块与升级块全覆盖）**：
无论首块是普通脱核块、九段封顶块还是途径二升级块，只要在存在 `zMax = window? xs seed j` 时
`ys` 从 `j` 段起所有段严格高于 `zMax.zZone.hull.hi`，则首块尾恒保持为 `j`。 -/
theorem structural_stop_up_head_anyBlock {xs ys : List (Seg P)} (hpre : xs <+: ys)
    {k i j : Nat} {past : List Nat}
    (hx : (walkRow (carryNineRule CarryNineParams.default) k xs past i).head? = some j)
    (hguard : ∀ seed zMax,
      firstSeedFrom xs i = some seed →
      Center.window? xs seed j = some zMax →
      ∀ t, j ≤ t → ∀ s, ys[t]? = some s → zMax.zZone.hull.hi < s.range.lo) :
    (walkRow (carryNineRule CarryNineParams.default) k ys past i).head? = some j := by
  have hwx := winners_of_walkRow_head?_some hx
  obtain ⟨j', hwy, hcase⟩ := rewrite_dichotomy hpre hwx
  rcases hcase with rfl | ⟨_, _, seed, zMax, _, hseed, _, _, hzw, _, _, _, _, _, _⟩
  · exact walkRow_head?_of_winners hwy
  · exact structural_stop_up_head hpre hx hseed hzw (hguard seed zMax hseed hzw)

/-- **猜想 1 有界 10 段视野版（`Zigzag`）**：
在两条 `Zigzag` `xs <+: ys` 上，只需保护区间 `[j, j + 10)` 内的至多 10 段严格高于 `GG`，
首块尾就保持为 `j`。 -/
theorem structural_stop_up_head_bounded_ten_zigzag {xs ys : Zigzag P}
    (hpre : xs.toAltSeq.items <+: ys.toAltSeq.items)
    {k i seed j : Nat} {past : List Nat} {zMax : Center P}
    (hx : (walkRow (carryNineRule CarryNineParams.default) k xs.toAltSeq.items past i).head? = some j)
    (hseed : firstSeedFrom xs.toAltSeq.items i = some seed)
    (hw : Center.window? xs.toAltSeq.items seed j = some zMax)
    (hguard : ∀ t, j ≤ t → t < j + 10 → ∀ s, ys.toAltSeq.items[t]? = some s →
      zMax.zZone.hull.hi < s.range.lo) :
    (walkRow (carryNineRule CarryNineParams.default) k ys.toAltSeq.items past i).head? = some j := by
  have hwx := winners_of_walkRow_head?_some hx
  obtain ⟨j', hwy, hcase⟩ := rewrite_dichotomy hpre hwx
  rcases hcase with rfl | ⟨_, _, seed', z', leave, hseed', _, _, hzw', hlv', hnot', hpull, _, _, _⟩
  · exact walkRow_head?_of_winners hwy
  · exfalso
    have hne : j' ≠ j := by
      have hjlt : j < xs.toAltSeq.items.length := (List.getElem?_eq_some_iff.mp hlv').1
      omega
    have hj'le := rewrite_jump_le_ten_zigzag hpre hwx hwy hne
    rw [hseed] at hseed'
    injection hseed' with hsEq
    subst hsEq
    rw [hw] at hzw'
    injection hzw' with hzEq
    subst hzEq
    have hjle := (window?_info hw).2.2.2.1
    have hjlt : j < xs.toAltSeq.items.length := (List.getElem?_eq_some_iff.mp hlv').1
    have hzy : Center.window? ys.toAltSeq.items seed j = some zMax := by
      rw [window?_prefix hpre hjle, hw]
    have hlvy : ys.toAltSeq.items[j]? = some leave := by
      rw [← getElem?_of_prefix hpre hjlt, hlv']
    have hfalse := earlyTimingPullback_false_of_above_GG (t := j') hzy hlvy hnot'
      (fun idx hge hlt s hget => hguard idx hge (by omega) s hget)
    rw [hfalse] at hpull
    cases hpull

/-- **猜想 1 端点表述版（`Zigzag` 向上离开）**：
在 `Zigzag` 上，若 `zMax` 在 `j` 处向上脱核，且从段 `j` 起所有段的终点 `s.zigEnd`
（即离开段 `j - 1` 之后的所有端点，从回试段 `j` 的终点 `p_{j+1}` 起算）都严格高于 `zMax.zZone.hull.hi`，
则从段 `j` 起的所有段整体严格高于 `GG`，首块尾保持为 `j`。 -/
theorem zigzag_structural_stop_up_endpoints {xs ys : Zigzag P}
    (hpre : xs.toAltSeq.items <+: ys.toAltSeq.items)
    {k i seed j : Nat} {past : List Nat} {zMax : Center P} {leave : Seg P}
    (hx : (walkRow (carryNineRule CarryNineParams.default) k xs.toAltSeq.items past i).head? = some j)
    (hseed : firstSeedFrom xs.toAltSeq.items i = some seed)
    (hw : Center.window? xs.toAltSeq.items seed j = some zMax)
    (hlv : xs.toAltSeq.items[j]? = some leave)
    (hup : zMax.leavesUp leave)
    (hend : ∀ t, j ≤ t → ∀ s, ys.toAltSeq.items[t]? = some s → zMax.zZone.hull.hi < s.zigEnd) :
    (walkRow (carryNineRule CarryNineParams.default) k ys.toAltSeq.items past i).head? = some j := by
  have hjle := (window?_info hw).2.2.2.1
  have hge3 := (window?_info hw).2.2.1
  have hjlt_x : j < xs.toAltSeq.items.length := (List.getElem?_eq_some_iff.mp hlv).1
  have hlv_y : ys.toAltSeq.items[j]? = some leave := by
    rw [← getElem?_of_prefix hpre hjlt_x, hlv]
  obtain ⟨sPrev, hprev_x, _, hov_prev⟩ :=
    window?_getElem?_overlaps hw (t := j - 1) (by omega) (by omega)
  have hja0 := zigzag_joinedAltPair xs (i := j - 1) (by omega)
  have hprev_eq : xs.toAltSeq.items[j - 1]'(by omega) = sPrev := by
    rw [List.getElem?_eq_getElem (by omega)] at hprev_x; exact Option.some.inj hprev_x
  have hlv_eq : xs.toAltSeq.items[j]'hjlt_x = leave := by
    rw [List.getElem?_eq_getElem hjlt_x] at hlv; exact Option.some.inj hlv
  have hja0' : JoinedAltPair sPrev leave := by
    simpa only [show j - 1 + 1 = j by omega, hprev_eq, hlv_eq] using hja0
  have hlv_down : leave.dir = .down :=
    (leavesUp_thirdBuyEvent_of_joinedAlt hov_prev hup hja0').2.1
  apply structural_stop_up_head hpre hx hseed hw
  intro t ht s hget
  by_cases hteq : t = j
  · subst hteq
    rw [hlv_y] at hget
    injection hget with hs_eq
    subst hs_eq
    have hgt := hend t le_rfl leave hlv_y
    simpa [Seg.zigEnd, hlv_down] using hgt
  · have ht_gt : j < t := by omega
    have ht_lt : t < ys.toAltSeq.items.length := (List.getElem?_eq_some_iff.mp hget).1
    have hpred_lt : t - 1 < ys.toAltSeq.items.length := by omega
    let sPred := ys.toAltSeq.items[t - 1]'hpred_lt
    have hpred_get : ys.toAltSeq.items[t - 1]? = some sPred := List.getElem?_eq_getElem hpred_lt
    have hs_eq : ys.toAltSeq.items[t]'ht_lt = s := by
      rw [List.getElem?_eq_getElem ht_lt] at hget; exact Option.some.inj hget
    have hja := zigzag_joinedAltPair ys (i := t - 1) (by omega)
    have hjoin : sPred.zigEnd = s.zigStart := by
      simpa only [show t - 1 + 1 = t by omega, hs_eq] using hja.2
    have hgt1 : zMax.zZone.hull.hi < sPred.zigEnd := hend (t - 1) (by omega) sPred hpred_get
    have hgt2 : zMax.zZone.hull.hi < s.zigEnd := hend t ht s hget
    cases hd : s.dir with
    | up =>
      have hst : s.zigStart = s.range.lo := by simp [Seg.zigStart, hd]
      rw [← hst, ← hjoin]
      exact hgt1
    | down =>
      have hed : s.zigEnd = s.range.lo := by simp [Seg.zigEnd, hd]
      rw [← hed]
      exact hgt2

/-! ## 二、猜想 2 修正形式（后枢延伸期触及 `GG` 或紧接回撤跌回核内必然改写） -/

/-- 辅助引理：在 `ys` 上一旦 `earlyTimingPullback ys seed m = true` 且 `blockExtWithin 9 (ys.extract i m) = true`，
而前枢在 `j < seed + 9` 处脱核，则 `carryClass default ys past i m = some 1`。 -/
theorem carryClass_eq_one_of_pullback {ys : List (Seg P)} {i seed j m : Nat} {past : List Nat}
    {zMax : Center P} {leave : Seg P}
    (hsy : firstSeedFrom ys i = some seed)
    (hlt9 : j < seed + 9)
    (hzy : Center.window? ys seed j = some zMax)
    (hlvy : ys[j]? = some leave)
    (hnot : ¬ zMax.extendsWith leave)
    (hm_ge : seed + 3 ≤ m) (hm_le : m ≤ ys.length)
    (hpull : earlyTimingPullback ys seed m = true)
    (hbew : blockExtWithin 9 (ys.extract i m) = true) :
    carryClass CarryNineParams.default ys past i m = some 1 := by
  have hcap_none : Center.window? ys seed (seed + 9) = none :=
    window?_none_of_not_extendsWith hzy hlvy hnot hlt9
  unfold carryClass
  rw [carrySeed?_default, hsy]
  have hok : (decide (m > ys.length) || decide (m < seed + 3)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt]
    exact ⟨hm_le, hm_ge⟩
  simp only [Option.bind_eq_bind, Option.bind_some, hok, Bool.false_eq_true, ↓reduceIte,
    hcap_none, Option.isSome_none, Bool.and_false, hpull,
    CarryNineParams.carryBound, CarryNineParams.default, hbew, Bool.and_self]

/-- 辅助引理：在 `Zigzag` 上由后枢窗口 `window? ys n m = some next` 与 `expandsWith zMax next = true`
构造 `earlyTimingPullback ys seed m = true`。 -/
theorem earlyTimingPullback_true_of_post_center_zigzag {ys : Zigzag P}
    {seed j n m : Nat} {zMax next : Center P} {leave : Seg P}
    (hge4 : seed + 4 ≤ j) (hlt9 : j < seed + 9)
    (hzy : Center.window? ys.toAltSeq.items seed j = some zMax)
    (hlvy : ys.toAltSeq.items[j]? = some leave)
    (hnot : ¬ zMax.extendsWith leave)
    (hfn : firstSeedFrom ys.toAltSeq.items j = some n)
    (hwn : Center.window? ys.toAltSeq.items n m = some next)
    (hm_le : m ≤ n + 9)
    (hexp : expandsWith zMax next = true) :
    earlyTimingPullback ys.toAltSeq.items seed m = true := by
  have hwf_n := window?_info hwn
  have hm_ge_n3 : n + 3 ≤ m := hwf_n.2.2.1
  have hm_le_ys : m ≤ ys.toAltSeq.items.length := hwf_n.2.2.2.1
  have hn_ge_j : j ≤ n := (firstSeedFrom_props hfn).1
  have hyt_len : (ys.toAltSeq.items.take m).length = m := by
    simp [List.length_take, hm_le_ys]
  have hzy_m : Center.window? (ys.toAltSeq.items.take m) seed j = some zMax := by
    have hpre_m : ys.toAltSeq.items.take m <+: ys.toAltSeq.items := List.take_prefix m _
    rw [← window?_prefix hpre_m (by omega), hzy]
  have hlvy_m : (ys.toAltSeq.items.take m)[j]? = some leave := by
    have hpre_m : ys.toAltSeq.items.take m <+: ys.toAltSeq.items := List.take_prefix m _
    rw [getElem?_of_prefix hpre_m (by omega), hlvy]
  have hdep_m : (zMax.departureIndex? .up (ys.toAltSeq.items.take m) <|>
      zMax.departureIndex? .down (ys.toAltSeq.items.take m)) = some (j - 1) := by
    have hz_take : (zigzagTake ys m).toAltSeq.items = ys.toAltSeq.items.take m := rfl
    rw [← hz_take]
    exact zigzag_departureIndex?_or_eq_some_of_ge_four (zigzagTake ys m) hzy_m hlvy_m hnot hge4
  have hfn_m : firstSeedFrom (ys.toAltSeq.items.take m) j = some n := by
    have hpre_m : ys.toAltSeq.items.take m <+: ys.toAltSeq.items := List.take_prefix m _
    obtain ⟨_, _, hwin3, _⟩ := firstSeedFrom_props hfn
    have hwin3_m : (Center.window? (ys.toAltSeq.items.take m) n (n + 3)).isSome = true := by
      rw [← window?_prefix hpre_m (by omega)]
      exact hwin3
    have hcan_m : ∃ n', firstSeedFrom (ys.toAltSeq.items.take m) j = some n' := by
      cases h : firstSeedFrom (ys.toAltSeq.items.take m) j with
      | some n' => exact ⟨n', rfl⟩
      | none =>
        exfalso
        unfold firstSeedFrom at h
        have hall := List.find?_eq_none.mp h
        have hmem : n ∈ (List.range ((ys.toAltSeq.items.take m).length - j)).map (j + ·) := by
          simp only [List.mem_map, List.mem_range]
          exact ⟨n - j, by omega, by omega⟩
        have hfalse := hall n hmem
        simp [hwin3_m] at hfalse
    obtain ⟨n', hn'⟩ := hcan_m
    have hny := firstSeedFrom_prefix hpre_m hn'
    rw [hfn] at hny
    injection hny with hEq
    rw [hn', hEq]
  have hwn_m : Center.window? (ys.toAltSeq.items.take m) n m = some next := by
    have hpre_m : ys.toAltSeq.items.take m <+: ys.toAltSeq.items := List.take_prefix m _
    rw [← window?_prefix hpre_m (by omega), hwn]
  have hcov_len : next.cover.length = m - n := by
    have h := congrArg List.length hwf_n.2.2.2.2
    simp [List.extract] at h
    omega
  unfold earlyTimingPullback
  apply List.any_eq_true.mpr
  refine ⟨j - (seed + 3), List.mem_range.mpr (by omega), ?_⟩
  have hadd : seed + 3 + (j - (seed + 3)) = j := by omega
  rw [hadd, hzy_m]
  simp only [hdep_m, Option.bind_some, show j - 1 + 1 = j by omega, hfn_m, Option.any_some,
    hwn_m, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨by omega, hexp⟩

/-- 辅助引理：前枢在 `j < seed + 9` 处脱核时，`carryClass default ys past i j ≠ some 1`。 -/
theorem carryClass_ne_one_of_break_lt9 {ys : List (Seg P)} {i seed j : Nat} {past : List Nat}
    {zMax : Center P} {leave : Seg P}
    (hsy : firstSeedFrom ys i = some seed)
    (hlt9 : j < seed + 9)
    (hzy : Center.window? ys seed j = some zMax)
    (hlvy : ys[j]? = some leave)
    (hnot : ¬ zMax.extendsWith leave) :
    carryClass CarryNineParams.default ys past i j ≠ some 1 := by
  intro h1
  have hpb_j := earlyTimingPullback_false_at_window hzy
  have hcap_none := window?_none_of_not_extendsWith hzy hlvy hnot hlt9
  have hwf := window?_info hzy
  unfold carryClass at h1
  rw [carrySeed?_default, hsy] at h1
  have hok : (decide (j > ys.length) || decide (j < seed + 3)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt]
    exact ⟨hwf.2.2.2.1, hwf.2.2.1⟩
  simp only [Option.bind_eq_bind, Option.bind_some, hok, Bool.false_eq_true, ↓reduceIte,
    hcap_none, Option.isSome_none, Bool.and_false, hpb_j, Bool.false_and] at h1
  split at h1
  · cases h1
  · simp only [CarryNineParams.default, hzy, hlvy] at h1
    split at h1 <;> cases h1

/-- **猜想 2 修正主定理（后枢延伸期触及 `GG`，向上离开）**：
在 `Zigzag` 上，`xs <+: ys`，若首块是 4 至 8 段向上脱核普通块
（`seed + 4 ≤ j < seed + 9`、`zMax = window? xs seed j` 在 `j` 处向上脱核），
且在 `ys` 上首个后枢 `n = firstSeedFrom ys j` 存在长度不超过 9 段的延伸窗口
`Center.window? ys n m = some next`（`m ≤ n + 9`），其中某条 Z 段 `s ∈ next.zSegs`
的低点不高于 `zMax.zZone.hull.hi`（特别地，落入核 `[ZD, ZG]`），
并且合并区间满足 `blockExtWithin 9 (ys.extract i m) = true`，
则 `ys` 上首块尾必然不再是 `j`。 -/
theorem core_return_post_center_rewrites_up_zigzag {xs ys : Zigzag P}
    (hpre : xs.toAltSeq.items <+: ys.toAltSeq.items)
    {k i seed j n m : Nat} {past : List Nat} {zMax next : Center P} {leave s : Seg P}
    (hseed : firstSeedFrom xs.toAltSeq.items i = some seed)
    (hge4 : seed + 4 ≤ j) (hlt9 : j < seed + 9)
    (hw : Center.window? xs.toAltSeq.items seed j = some zMax)
    (hlv : xs.toAltSeq.items[j]? = some leave)
    (hup : zMax.leavesUp leave)
    (hfn : firstSeedFrom ys.toAltSeq.items j = some n)
    (hwn : Center.window? ys.toAltSeq.items n m = some next)
    (hm_le : m ≤ n + 9)
    (hs_mem : s ∈ next.zSegs)
    (hs_le : s.range.lo ≤ zMax.zZone.hull.hi)
    (hbew : blockExtWithin 9 (ys.toAltSeq.items.extract i m) = true) :
    (walkRow (carryNineRule CarryNineParams.default) k ys.toAltSeq.items past i).head? ≠ some j := by
  intro hhead
  have hwy := winners_of_walkRow_head?_some hhead
  have hjle := (window?_info hw).2.2.2.1
  have hjlt_x : j < xs.toAltSeq.items.length := (List.getElem?_eq_some_iff.mp hlv).1
  have hnot : ¬ zMax.extendsWith leave := (not_extendsWith_iff_leaves zMax leave).mpr (Or.inl hup)
  have hzy : Center.window? ys.toAltSeq.items seed j = some zMax := by
    rw [window?_prefix hpre hjle, hw]
  have hlvy : ys.toAltSeq.items[j]? = some leave := by
    rw [← getElem?_of_prefix hpre hjlt_x, hlv]
  have hsy : firstSeedFrom ys.toAltSeq.items i = some seed := firstSeedFrom_prefix hpre hseed
  have ⟨hgap_core, _⟩ := zigzag_next_seed_after_leavesUp ys hzy hlvy hup hfn hwn
  have hs_in_hull := zZone_hull_contains_zSegs next s hs_mem
  have hnot_gapUp : ¬ gapUp zMax.zZone.hull next.zZone.hull := fun hg =>
    not_lt_of_ge (le_trans hs_in_hull.1 hs_le) hg
  have hnot_gapDn : ¬ gapDown zMax.zZone.hull next.zZone.hull := by
    intro hg
    have hz_sub := zZone_hull_contains_core zMax
    have hn_sub := zZone_hull_contains_core next
    have hlt := lt_of_le_of_lt (le_trans hz_sub.1 zMax.core.ordered)
      (lt_of_lt_of_le hgap_core (le_trans next.core.ordered hn_sub.2))
    exact not_lt_of_ge (le_of_lt hlt) hg
  have hexp : expandsWith zMax next = true := by
    unfold expandsWith relPos
    simp [hnot_gapUp, hnot_gapDn, zZone_core, hgap_core]
  have hpull_m := earlyTimingPullback_true_of_post_center_zigzag hge4 hlt9 hzy hlvy hnot hfn hwn hm_le hexp
  have hm_ge_n3 := (window?_info hwn).2.2.1
  have hm_le_ys := (window?_info hwn).2.2.2.1
  have hn_ge_j : j ≤ n := (firstSeedFrom_props hfn).1
  have hcls_m := carryClass_eq_one_of_pullback (past := past) hsy hlt9 hzy hlvy hnot
    (by omega) hm_le_ys hpull_m hbew
  have hcls_j_ne1 := carryClass_ne_one_of_break_lt9 (past := past) hsy hlt9 hzy hlvy hnot
  exact winners_ne_of_upgrade_exists hcls_m hcls_j_ne1 hwy

/-- **猜想 2 修正主定理（后枢延伸期触及 `DD`，向下离开对偶版）**。 -/
theorem core_return_post_center_rewrites_down_zigzag {xs ys : Zigzag P}
    (hpre : xs.toAltSeq.items <+: ys.toAltSeq.items)
    {k i seed j n m : Nat} {past : List Nat} {zMax next : Center P} {leave s : Seg P}
    (hseed : firstSeedFrom xs.toAltSeq.items i = some seed)
    (hge4 : seed + 4 ≤ j) (hlt9 : j < seed + 9)
    (hw : Center.window? xs.toAltSeq.items seed j = some zMax)
    (hlv : xs.toAltSeq.items[j]? = some leave)
    (hdn : zMax.leavesDown leave)
    (hfn : firstSeedFrom ys.toAltSeq.items j = some n)
    (hwn : Center.window? ys.toAltSeq.items n m = some next)
    (hm_le : m ≤ n + 9)
    (hs_mem : s ∈ next.zSegs)
    (hs_ge : zMax.zZone.hull.lo ≤ s.range.hi)
    (hbew : blockExtWithin 9 (ys.toAltSeq.items.extract i m) = true) :
    (walkRow (carryNineRule CarryNineParams.default) k ys.toAltSeq.items past i).head? ≠ some j := by
  intro hhead
  have hwy := winners_of_walkRow_head?_some hhead
  have hjle := (window?_info hw).2.2.2.1
  have hjlt_x : j < xs.toAltSeq.items.length := (List.getElem?_eq_some_iff.mp hlv).1
  have hnot : ¬ zMax.extendsWith leave := (not_extendsWith_iff_leaves zMax leave).mpr (Or.inr hdn)
  have hzy : Center.window? ys.toAltSeq.items seed j = some zMax := by
    rw [window?_prefix hpre hjle, hw]
  have hlvy : ys.toAltSeq.items[j]? = some leave := by
    rw [← getElem?_of_prefix hpre hjlt_x, hlv]
  have hsy : firstSeedFrom ys.toAltSeq.items i = some seed := firstSeedFrom_prefix hpre hseed
  have ⟨hgap_core, _⟩ := zigzag_next_seed_after_leavesDown ys hzy hlvy hdn hfn hwn
  have hs_in_hull := zZone_hull_contains_zSegs next s hs_mem
  have hnot_gapDn : ¬ gapDown zMax.zZone.hull next.zZone.hull := fun hg =>
    not_lt_of_ge (le_trans hs_ge hs_in_hull.2) hg
  have hnot_gapUp : ¬ gapUp zMax.zZone.hull next.zZone.hull := by
    intro hg
    have hz_sub := zZone_hull_contains_core zMax
    have hn_sub := zZone_hull_contains_core next
    have hlt := lt_of_le_of_lt (le_trans hn_sub.1 next.core.ordered)
      (lt_of_lt_of_le hgap_core (le_trans zMax.core.ordered hz_sub.2))
    exact not_lt_of_ge (le_of_lt hlt) hg
  have hnot_coreUp : ¬ gapUp zMax.core next.core := fun hcu => gapUp_not_gapDown hcu hgap_core
  have hexp : expandsWith zMax next = true := by
    unfold expandsWith relPos
    simp [hnot_gapUp, hnot_gapDn, zZone_core, hnot_coreUp, hgap_core]
  have hpull_m := earlyTimingPullback_true_of_post_center_zigzag hge4 hlt9 hzy hlvy hnot hfn hwn hm_le hexp
  have hm_ge_n3 := (window?_info hwn).2.2.1
  have hm_le_ys := (window?_info hwn).2.2.2.1
  have hn_ge_j : j ≤ n := (firstSeedFrom_props hfn).1
  have hcls_m := carryClass_eq_one_of_pullback (past := past) hsy hlt9 hzy hlvy hnot
    (by omega) hm_le_ys hpull_m hbew
  have hcls_j_ne1 := carryClass_ne_one_of_break_lt9 (past := past) hsy hlt9 hzy hlvy hnot
  exact winners_ne_of_upgrade_exists hcls_m hcls_j_ne1 hwy

/-- **猜想 2 修正推论（紧接回撤 `ys[j + 2]` 跌回核内必然改写，向上离开）**：
在 `Zigzag` 上，`xs <+: ys`，若首块是 4 至 8 段向上脱核普通块（`seed + 4 ≤ j < seed + 9`），
`j + 3 ≤ ys.length`，紧接的向下回撤段 `ys[j + 2]` 的低点不高于 `zMax.core.hi`（即触及或跌入核内），
且 `blockExtWithin 9 (ys.extract i (j + 3)) = true`，
则 `ys[j], ys[j+1], ys[j+2]` 自动在 `j` 处成核并扩张，`ys` 上首块尾必然不再是 `j`。 -/
theorem core_return_immediate_rewrites_up_zigzag {xs ys : Zigzag P}
    (hpre : xs.toAltSeq.items <+: ys.toAltSeq.items)
    {k i seed j : Nat} {past : List Nat} {zMax : Center P} {leave s2 : Seg P}
    (hseed : firstSeedFrom xs.toAltSeq.items i = some seed)
    (hge4 : seed + 4 ≤ j) (hlt9 : j < seed + 9)
    (hw : Center.window? xs.toAltSeq.items seed j = some zMax)
    (hlv : xs.toAltSeq.items[j]? = some leave)
    (hup : zMax.leavesUp leave)
    (hs2 : ys.toAltSeq.items[j + 2]? = some s2)
    (hs2_le : s2.range.lo ≤ zMax.core.hi)
    (hbew : blockExtWithin 9 (ys.toAltSeq.items.extract i (j + 3)) = true) :
    (walkRow (carryNineRule CarryNineParams.default) k ys.toAltSeq.items past i).head? ≠ some j := by
  have hj2_lt : j + 2 < ys.toAltSeq.items.length := (List.getElem?_eq_some_iff.mp hs2).1
  have hjlt_x : j < xs.toAltSeq.items.length := (List.getElem?_eq_some_iff.mp hlv).1
  have hjle := (window?_info hw).2.2.2.1
  have hlvy : ys.toAltSeq.items[j]? = some leave := by
    rw [← getElem?_of_prefix hpre hjlt_x, hlv]
  obtain ⟨sPrev, hprev_x, _, hov_prev⟩ :=
    window?_getElem?_overlaps hw (t := j - 1) (by omega) (by omega)
  have hja0 := zigzag_joinedAltPair xs (i := j - 1) (by omega)
  have hprev_eq : xs.toAltSeq.items[j - 1]'(by omega) = sPrev := by
    rw [List.getElem?_eq_getElem (by omega)] at hprev_x; exact Option.some.inj hprev_x
  have hlv_eq_x : xs.toAltSeq.items[j]'hjlt_x = leave := by
    rw [List.getElem?_eq_getElem hjlt_x] at hlv; exact Option.some.inj hlv
  have hlv_down : leave.dir = .down :=
    (leavesUp_thirdBuyEvent_of_joinedAlt hov_prev hup
      (by simpa only [show j - 1 + 1 = j by omega, hprev_eq, hlv_eq_x] using hja0)).2.1
  let s1 := ys.toAltSeq.items[j + 1]'(by omega)
  have hlv_eq_y : ys.toAltSeq.items[j]'(by omega) = leave := by
    rw [List.getElem?_eq_getElem (by omega)] at hlvy; exact Option.some.inj hlvy
  have hs2_eq_y : ys.toAltSeq.items[j + 2]'hj2_lt = s2 := by
    rw [List.getElem?_eq_getElem hj2_lt] at hs2; exact Option.some.inj hs2
  have hja1 := zigzag_joinedAltPair ys (i := j) (by omega)
  have hja2 := zigzag_joinedAltPair ys (i := j + 1) (by omega)
  have hd_s1 : s1.dir = .up := by
    cases h : s1.dir with
    | up => rfl
    | down =>
      have hne := hja1.1
      rw [hlv_eq_y, hlv_down] at hne
      exact False.elim (hne (by simpa [s1] using h.symm))
  have hd_s2 : s2.dir = .down := by
    cases h : s2.dir with
    | down => rfl
    | up =>
      have hne := hja2.1
      change s1.dir ≠ (ys.toAltSeq.items[j + 2]'hj2_lt).dir at hne
      rw [hd_s1, hs2_eq_y, h] at hne
      exact False.elim (hne rfl)
  have hlo_s1 : s1.range.lo = leave.range.lo := by
    have hj := hja1.2
    rw [hlv_eq_y] at hj
    simpa [Seg.zigEnd, Seg.zigStart, hlv_down, hd_s1, s1] using hj.symm
  have hhi_s2 : s2.range.hi = s1.range.hi := by
    have hj := hja2.2
    change s1.zigEnd = (ys.toAltSeq.items[j + 2]'hj2_lt).zigStart at hj
    rw [hs2_eq_y] at hj
    simpa [Seg.zigEnd, Seg.zigStart, hd_s1, hd_s2] using hj.symm
  have hs2_lo_lt : s2.range.lo < leave.range.lo := lt_of_le_of_lt hs2_le hup
  have hseed_bounds : (Center.seedBounds leave s1 s2).1 ≤ (Center.seedBounds leave s1 s2).2 := by
    unfold Center.seedBounds
    rw [hlo_s1, hhi_s2]
    have hlv_le_s1 : leave.range.lo ≤ s1.range.hi := by
      rw [← hlo_s1]; exact s1.range.ordered
    exact max_le (max_le (le_min (le_min leave.range.ordered hlv_le_s1) hlv_le_s1)
      (le_min (le_min leave.range.ordered hlv_le_s1) hlv_le_s1))
      (le_trans (le_of_lt hs2_lo_lt) (le_min (le_min leave.range.ordered hlv_le_s1) hlv_le_s1))
  have hwin3_isSome : (Center.window? ys.toAltSeq.items j (j + 3)).isSome = true := by
    rw [window3_isSome_iff_canSeed]
    unfold Center.CanSeedCenter
    rw [List.getElem?_eq_getElem (by omega : j < ys.toAltSeq.items.length),
      List.getElem?_eq_getElem (by omega : j + 1 < ys.toAltSeq.items.length),
      List.getElem?_eq_getElem hj2_lt, hlv_eq_y, hs2_eq_y]
    simp [s1, hseed_bounds]
  obtain ⟨next, hwn⟩ := Option.isSome_iff_exists.mp hwin3_isSome
  have hfn : firstSeedFrom ys.toAltSeq.items j = some j := by
    unfold firstSeedFrom
    cases hrg : ys.toAltSeq.items.length - j with
    | zero => omega
    | succ r =>
      simp [List.range_succ_eq_map, hwin3_isSome]
  have hs2_mem_zSegs : s2 ∈ next.zSegs := by
    rw [mem_zSegs_iff]
    have hwf := window?_info hwn
    have hna : next.a = leave := by
      have := window?_a_eq hwn
      rw [hlv_eq_y] at this; exact this
    refine ⟨?_, ?_⟩
    · rw [← hwf.2.2.2.2]
      have h2lt : 2 < (ys.toAltSeq.items.extract j (j + 3)).length := by
        simp [List.extract]; omega
      have hget2 : (ys.toAltSeq.items.extract j (j + 3))[2]'h2lt = s2 := by
        simp [List.extract, hs2_eq_y]
      rw [← hget2]
      exact List.getElem_mem h2lt
    · rw [hna, hd_s2, hlv_down]
  have hs2_le_gg : s2.range.lo ≤ zMax.zZone.hull.hi :=
    le_trans hs2_le (zZone_hull_contains_core zMax).2
  exact core_return_post_center_rewrites_up_zigzag hpre hseed hge4 hlt9 hw hlv hup
    hfn hwn (by omega) hs2_mem_zSegs hs2_le_gg hbew

end

end ChanLab.Tower
