module

public import ChanLab.Proved.Signal.Certifier
public import ChanLab.Proved.Signal.FirstPointReachability
public import Chan.Proofs.TrendTypeBasics
public import Chan.Proofs.DirectionReadersReachability
import Chan.Proofs.CenterBasics
import Chan.Proofs.InterfaceLaws
import Chan.Proofs.OrderIntervals

/-!
# 门槛①：三条现行规则在规范块上取不到主线趋势分类（#2634 走势类型层，第 0 条）

本模块给出「载体需要重构」的退化证据（W4 M9 补票立项前置门槛）：
对三条现行主线规则：
1. `sameLevelRule 0 sub`（特例含 `sameLevelRule 0 noCapRule`）：在**任意宇宙 `Type u`、任意层深 `depth`、
   任意段列 `xs`、任意合法 `StageLedger`** 上，每个完成块 `b` 的主线 `classifyTrend b` 都只能是
   `some .consolidation` 或 `none`，绝不取 `.uptrend` 或 `.downtrend`
   （`sameLevel0_all_depths_classifyTrend_not_trend`）。
2. `noCapRule`：在**任意 `P : Type`、任意层深 `depth`、任意段列 `xs`、任意合法 `StageLedger`** 上，
   每个完成块 `b` 的主线 `classifyTrend b` 都只能是 `some .consolidation` 或 `none`
   （`noCap_all_depths_classifyTrend_not_trend`）。
3. `R := carryNineRule CarryNineParams.default`：在**任意宇宙 `Type u`、任意共端交替折线 `zz : Zigzag P`**
   与 `.maxExt` 最大延伸口径认证器下（覆盖规范塔深度 0 及一切仍保持 `Zigzag` 的层），
   每个完成块 `b` 要么至多含 1 个中枢（分类为 `none` 或 `some .consolidation`），要么是途径二扩张双枢块
   （含相邻 `expandsWith z0 nxt = true`，由 FM-24 `classifyTrend_eq_none_of_adjacent_expandsWith` 得分类为 `none`），
   故 `classifyTrend b` 绝不取趋势值（`carry_zigzag_maxExt_classifyTrend_not_trend` 与
   `carry_depth0_maxExt_classifyTrend_not_trend`）。
   注：若取消 `Zigzag` 限制进入 `R + .maxExt` 规范塔第 1 层，或取消 `.maxExt` 口径允许截短途径二后枢，
   均可出现趋势分类（分别见 `ChanLab.Refuted.TrendType.CarryDepth1MaxExtNeverTrend` 与
   `ChanLab.Signal.carry_depth0_firstPoint_reachable_general`），故此处前提已是最弱精准边界。
4. `three_rules_depth0_maxExt_no_trend`：将三条规则在 `.maxExt` 规范行完成块上的无趋势退化打包为单条引用定理。
-/

namespace ChanLab.TrendType

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Signal
open Chan.Proofs.CanonicalTower Chan.Proofs.TrendTypeBasics Chan.Proofs.InterfaceLaws
open Chan.Proofs.OrderIntervals ChanLab.Tower ChanLab.Signal

universe u

public section

/-- 辅助等价：主线 `classifyTrend b` 不取趋势值，等价于它只能是盘整或无值。 -/
theorem classifyTrend_not_trend_iff {P : Type u} [LinearOrder P] {xs : List (Seg P)}
    (b : Finished xs) :
    (classifyTrend b ≠ some .uptrend ∧ classifyTrend b ≠ some .downtrend) ↔
      (classifyTrend b = some .consolidation ∨ classifyTrend b = none) := by
  cases h : classifyTrend b with
  | none => simp
  | some k => cases k <;> simp

/-- **门槛①（其一，`sameLevelRule 0 sub` 全层深一般定理）**：
对任意宇宙 `Type u`、任意子规则 `sub`（含 `noCapRule`）、任意层深 `depth`、任意段列 `xs`、
任意切点表 `marks` 与任意合法 `StageLedger`，其中每个完成块 `b` 均满足
`classifyTrend b = some .consolidation ∨ classifyTrend b = none`（绝不为趋势）。 -/
theorem sameLevel0_all_depths_classifyTrend_not_trend {P : Type u} [LinearOrder P]
    (sub : BlockRule.{u}) (depth : Nat) {xs : List (Seg P)} {marks : List Nat}
    (L : StageLedger (sameLevelRule 0 sub) depth xs marks)
    {b : Finished xs} (hb : b ∈ L.completed) :
    classifyTrend b = some .consolidation ∨ classifyTrend b = none := by
  rw [← classifyTrend_not_trend_iff]
  have hmem_pair : (b.first, b.stop) ∈ marks.zip marks.tail := by
    rw [← L.aligned]; exact List.mem_map_of_mem hb
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem_pair
  have hleg := L.legal (((marks.zip marks.tail).zipIdx)[k]'(by rw [List.length_zipIdx]; exact hk))
    (List.getElem_mem _)
  simp only [List.getElem_zipIdx, hget, sameLevelRule] at hleg
  have hnotlt : ¬ (depth < 0) := Nat.not_lt_zero depth
  simp only [hnotlt, ↓reduceIte] at hleg
  split at hleg
  · rename_i hcond
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    have hstop : b.stop = b.first + 3 := hcond.1.2
    constructor <;> intro htr
    · have h6 := trend_len_ge_six b (Or.inl htr)
      omega
    · have h6 := trend_len_ge_six b (Or.inr htr)
      omega
  · simp at hleg

private theorem win_start_stop_local {P : Type u} [LinearOrder P] {xs : List (Seg P)}
    {s j : Nat} {z : Center P} (h : Center.window? xs s j = some z) :
    z.start = s ∧ z.stop = j ∧ xs.extract s j = z.cover ∧ j ≤ xs.length := by
  have hinfo := ChanLab.Tower.window?_info h
  exact ⟨hinfo.1, hinfo.2.1, hinfo.2.2.2.2, hinfo.2.2.2.1⟩

private theorem firstBreakOrExpand?_stop_le_local {P : Type} [LinearOrder P]
    {xs : List (Seg P)} {seed stop : Nat} {exp : Bool}
    (h : firstBreakOrExpand? xs seed false = some (stop, exp)) :
    ∃ z0 : Center P,
      Center.window? xs seed (seed + extRun xs seed) = some z0 ∧
      stop ≤ z0.stop := by
  unfold firstBreakOrExpand? at h
  cases hw : Center.window? xs seed (seed + extRun xs seed) with
  | none => simp [hw] at h
  | some z0 =>
    simp only [hw, bind, Option.bind] at h
    cases hnxt : xs[z0.stop]? with
    | none => simp [hnxt] at h
    | some nxt =>
      simp only [hnxt] at h
      split at h
      · simp at h
      · rename_i hnotext
        simp only [decide_eq_true_eq] at hnotext
        obtain ⟨_, k, _, _, hk, _⟩ := List.findSome?_eq_some_iff.mp h
        cases hlv : xs[k]? with
        | none => simp [hlv] at hk
        | some leave =>
          simp only [hlv] at hk
          cases hbk : xs[k + 1]? with
          | none => simp [hbk] at hk
          | some back =>
            simp only [hbk] at hk
            refine ⟨z0, rfl, ?_⟩
            cases hth : z0.thirdAt back.dir.flip xs k with
            | true =>
              simp only [hth, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hk
              unfold Center.thirdAt at hth
              simp only [Bool.and_eq_true, beq_iff_eq] at hth
              have hsh : z0.thirdShapeAt back.dir.flip xs k = true :=
                (List.find?_eq_some_iff_append.mp hth.2).1
              unfold Center.thirdShapeAt at hsh
              simp only [Bool.and_eq_true, hlv, hbk] at hsh
              cases hdir : back.dir.flip with
              | up =>
                simp only [hdir, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hsh hk
                rcases hsh.2.1 with h1 | ⟨h2, hgap⟩
                · rw [← hk.1]; split <;> omega
                · rw [← hk.1]; simp [hgap, h2]
              | down =>
                simp only [hdir, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hsh hk
                rcases hsh.2.1 with h1 | ⟨h2, hgap⟩
                · rw [← hk.1]; split <;> omega
                · rw [← hk.1]; simp [hgap, h2]
            | false =>
              simp only [hth, Bool.false_eq_true, ↓reduceIte] at hk
              cases hdir : back.dir.flip with
              | up =>
                simp only [hdir] at hk
                split at hk
                · rename_i hexp
                  simp only [Option.some.injEq, Prod.mk.injEq] at hk
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hexp
                  have hkle : k ≤ z0.stop := hexp.1.1.1.2
                  by_cases hkeq : k = z0.stop
                  · subst hkeq
                    rw [hnxt] at hlv; cases hlv
                    have hnotov : ¬ overlaps z0.core nxt.range := hnotext
                    unfold overlaps at hnotov
                    have hcr : z0.core.hi < nxt.range.hi := hexp.1.2
                    have hgap : z0.leavesUp nxt := by
                      unfold Center.leavesUp strictAbove
                      by_contra hle
                      have h1 : nxt.range.lo ≤ z0.core.hi := not_lt.mp hle
                      have h2 : z0.core.lo ≤ nxt.range.hi := le_trans z0.core.ordered (le_of_lt hcr)
                      exact hnotov (max_le (le_min z0.core.ordered h2) (le_min h1 nxt.range.ordered))
                    rw [← hk.1]; simp [hgap]
                  · rw [← hk.1]; split <;> omega
                · contradiction
              | down =>
                simp only [hdir] at hk
                split at hk
                · rename_i hexp
                  simp only [Option.some.injEq, Prod.mk.injEq] at hk
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hexp
                  have hkle : k ≤ z0.stop := hexp.1.1.1.2
                  by_cases hkeq : k = z0.stop
                  · subst hkeq
                    rw [hnxt] at hlv; cases hlv
                    have hnotov : ¬ overlaps z0.core nxt.range := hnotext
                    unfold overlaps at hnotov
                    have hcr : nxt.range.lo < z0.core.lo := hexp.1.2
                    have hgap : z0.leavesDown nxt := by
                      unfold Center.leavesDown strictBelow
                      by_contra hle
                      have h1 : z0.core.lo ≤ nxt.range.hi := not_lt.mp hle
                      have h2 : nxt.range.lo ≤ z0.core.hi := le_trans (le_of_lt hcr) z0.core.ordered
                      exact hnotov (max_le (le_min z0.core.ordered h1) (le_min h2 nxt.range.ordered))
                    rw [← hk.1]; simp [hgap]
                  · rw [← hk.1]; split <;> omega
                · contradiction

/-- **门槛①（其二，`noCapRule` 全层深一般定理）**：
对任意 `P : Type`、任意层深 `depth`、任意段列 `xs`、任意切点表 `marks` 与任意合法 `StageLedger`，
`noCapRule` 产出的每个完成块 `b` 均满足 `classifyTrend b = some .consolidation ∨ classifyTrend b = none`
（绝不为趋势，无需 `Zigzag` 或 `.maxExt` 限制）。 -/
theorem noCap_all_depths_classifyTrend_not_trend {P : Type} [LinearOrder P]
    (depth : Nat) {xs : List (Seg P)} {marks : List Nat}
    (L : StageLedger noCapRule depth xs marks)
    {b : Finished xs} (hb : b ∈ L.completed) :
    classifyTrend b = some .consolidation ∨ classifyTrend b = none := by
  have hmem_pair : (b.first, b.stop) ∈ marks.zip marks.tail := by
    rw [← L.aligned]; exact List.mem_map_of_mem hb
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem_pair
  have hleg := L.legal (((marks.zip marks.tail).zipIdx)[k]'(by rw [List.length_zipIdx]; exact hk))
    (List.getElem_mem _)
  simp only [List.getElem_zipIdx, hget, noCapRule] at hleg
  have hcomp : completesUncapped xs b.first b.stop = true := by
    by_cases h : completesUncapped xs b.first b.stop = true
    · exact h
    · simp [h] at hleg
  unfold completesUncapped at hcomp
  cases hf : firstSeedFrom xs b.first with
  | none => simp [hf] at hcomp
  | some seed =>
    simp only [hf] at hcomp
    cases hon : firstOnlineBreakOrExpand? xs seed false with
    | none => simp [hon] at hcomp
    | some res =>
      simp only [hon, Option.map_some, beq_iff_eq] at hcomp
      unfold firstOnlineBreakOrExpand? at hon
      obtain ⟨_, t, _, _, hft, _⟩ := List.findSome?_eq_some_iff.mp hon
      have hft' : firstBreakOrExpand? (xs.take t) seed false = some (b.stop, res.2) := by
        cases res with
        | mk r1 r2 =>
          simp only [Option.some.injEq] at hcomp
          subst hcomp
          exact hft
      obtain ⟨z0, hz0, hstople⟩ := firstBreakOrExpand?_stop_le_local hft'
      have hinfo := ChanLab.Tower.firstSeedFrom_props hf
      have hz0_ss := win_start_stop_local hz0
      cases hcs : b.centers with
      | nil => right; simp [classifyTrend, hcs]
      | cons c0 rest =>
        cases rest with
        | nil => left; simp [classifyTrend, hcs]
        | cons c1 rest2 =>
          right
          have hc0_in := b.inside c0 (by simp [hcs])
          have hc1_in := b.inside c1 (by simp [hcs])
          have hord := (List.pairwise_cons.mp (hcs ▸ b.ordered)).1 c1 (by simp)
          have hge_seed : ∀ c ∈ b.centers, seed ≤ c.start := by
            intro c hc
            by_contra hlt
            have hc_in := b.inside c hc
            have hno := hinfo.2.2.2 c.start hc_in.1 (by omega)
            have hw : (Center.window? xs c.start (c.start + 3)).isSome = true := by
              have hclen : c.start + 3 ≤ c.stop := by simp [Center.stop, Center.cover]
              have hlen3 : c.start + 3 ≤ xs.length := by have := b.bounded.2; omega
              have hex3 : xs.extract c.start (c.start + 3) = [c.a, c.b, c.c] := by
                have ht := congrArg (List.take 3) hc_in.2.2
                have htk : (xs.extract c.start c.stop).take 3 = xs.extract c.start (c.start + 3) := by
                  simp only [List.extract, List.take_take]; congr 1; omega
                rw [htk] at ht; simpa [Center.cover] using ht
              unfold Center.window?
              simp only [show ¬ (c.start + 3 > xs.length) by omega, ↓reduceIte, hex3]
              rw [dite_eq_left c.seed]
              have hem : ∀ x ∈ ([] : List (Seg P)),
                  overlaps (⟨(seedBounds c.a c.b c.c).1, (seedBounds c.a c.b c.c).2, c.seed⟩ : Bar P) x.range := by simp
              rw [dite_eq_left hem]; rfl
            rw [hw] at hno; contradiction
          have hc0_ge : seed ≤ c0.start := hge_seed c0 (by simp [hcs])
          have hc0_len : c0.start + 3 ≤ c0.stop := by simp [Center.stop, Center.cover]
          have hc1_len : c1.start + 3 ≤ c1.stop := by simp [Center.stop, Center.cover]
          have hseed_lt_stop : seed + 3 ≤ b.stop := by omega
          have hcan_seed : CanSeedCenter xs seed = true :=
            (Chan.Proofs.CenterBasics.canSeedCenter_iff_window3 xs seed).mpr hinfo.2.2.1
          have hacc := b.accounted seed (List.mem_range.mpr (by omega)) hinfo.1 hseed_lt_stop hcan_seed
          obtain ⟨cm, hcm_mem, hcm_ov⟩ := List.any_eq_true.mp hacc
          simp only [decide_eq_true_eq] at hcm_ov
          have hc0_lt3 : c0.start < seed + 3 := by
            rw [hcs] at hcm_mem
            rcases List.mem_cons.mp hcm_mem with rfl | hcm_rest
            · exact hcm_ov.2
            · have hle := (List.pairwise_cons.mp (hcs ▸ b.ordered)).1 cm hcm_rest
              omega
          have hz0_stop : z0.stop = seed + extRun (xs.take t) seed := hz0_ss.2.1
          have hz0_ex : (xs.take t).extract seed z0.stop = z0.cover := hz0_stop ▸ hz0_ss.2.2.1
          have hz0_len : z0.stop ≤ (xs.take t).length := hz0_stop ▸ hz0_ss.2.2.2
          have hz0_le_t : z0.stop ≤ t := by simp only [List.length_take] at hz0_len; omega
          have get_of_ex : ∀ {ys : List (Seg P)} {s' j' idx : Nat} {zs : List (Seg P)},
              ys.extract s' j' = zs → idx < zs.length → ys[s' + idx]? = zs[idx]? := by
            intro ys s' j' idx zs hex hidx
            have hlt : idx < j' - s' := by
              have hl : zs.length ≤ j' - s' := by rw [← hex]; simp [List.extract]
              omega
            rw [← hex, List.extract, List.getElem?_take_of_lt hlt, List.getElem?_drop]
          have hc0a_get : xs[c0.start]? = some c0.a := by
            have := get_of_ex hc0_in.2.2 (idx := 0) (by simp [Center.cover])
            simpa [Center.cover] using this
          have hc1a_get : xs[c1.start]? = some c1.a := by
            have := get_of_ex hc1_in.2.2 (idx := 0) (by simp [Center.cover])
            simpa [Center.cover] using this
          have hz0_cover_len : z0.cover.length = z0.stop - seed := by
            have hst : z0.stop = z0.start + z0.cover.length := rfl
            have hs0 : z0.start = seed := hz0_ss.1
            omega
          have htk_get : ∀ idx, idx < z0.stop → (xs.take t)[idx]? = xs[idx]? := fun idx hidx =>
            List.getElem?_take_of_lt (by omega)
          have hc0a_in_z0 : c0.a ∈ [z0.a, z0.b, z0.c] := by
            have hidx_lt : c0.start - seed < z0.cover.length := by omega
            have h1 := get_of_ex hz0_ex hidx_lt
            have hadd : seed + (c0.start - seed) = c0.start := by omega
            rw [hadd, htk_get c0.start (by omega), hc0a_get] at h1
            have hcases : c0.start - seed = 0 ∨ c0.start - seed = 1 ∨ c0.start - seed = 2 := by omega
            rcases hcases with h0 | h1' | h2
            · rw [h0] at h1; simp [Center.cover] at h1; simp [h1]
            · rw [h1'] at h1; simp [Center.cover] at h1; simp [h1]
            · rw [h2] at h1; simp [Center.cover] at h1; simp [h1]
          have hc0a_contains_core : c0.a.range.contains z0.core := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hc0a_in_z0
            rcases hc0a_in_z0 with heq | heq | heq <;> rw [heq]
            · exact ⟨le_trans (le_max_left _ _) (le_max_left _ _), le_trans (min_le_left _ _) (min_le_left _ _)⟩
            · exact ⟨le_trans (le_max_right _ _) (le_max_left _ _), le_trans (min_le_left _ _) (min_le_right _ _)⟩
            · exact ⟨le_max_right _ _, min_le_right _ _⟩
          have hc1a_in_z0 : c1.a ∈ z0.cover := by
            have hidx_lt : c1.start - seed < z0.cover.length := by omega
            have h1 := get_of_ex hz0_ex hidx_lt
            have hadd : seed + (c1.start - seed) = c1.start := by omega
            rw [hadd, htk_get c1.start (by omega), hc1a_get] at h1
            exact List.mem_of_getElem? h1.symm
          have hc1a_ov_core : overlaps z0.core c1.a.range := by
            simp only [Center.cover, List.mem_cons] at hc1a_in_z0
            rcases hc1a_in_z0 with heq | heq | heq | hmore
            · rw [heq]; exact (overlaps_iff_exists_common _ _).mpr ⟨z0.core.lo, ⟨le_rfl, z0.core.ordered⟩,
                ⟨le_trans (le_max_left _ _) (le_max_left _ _),
                 le_trans z0.core.ordered (le_trans (min_le_left _ _) (min_le_left _ _))⟩⟩
            · rw [heq]; exact (overlaps_iff_exists_common _ _).mpr ⟨z0.core.lo, ⟨le_rfl, z0.core.ordered⟩,
                ⟨le_trans (le_max_right _ _) (le_max_left _ _),
                 le_trans z0.core.ordered (le_trans (min_le_left _ _) (min_le_right _ _))⟩⟩
            · rw [heq]; exact (overlaps_iff_exists_common _ _).mpr ⟨z0.core.lo, ⟨le_rfl, z0.core.ordered⟩,
                ⟨le_max_right _ _, le_trans z0.core.ordered (min_le_right _ _)⟩⟩
            · exact z0.extension c1.a hmore
          have hc0_hull_c0a : c0.zZone.hull.contains c0.a.range :=
            Chan.Proofs.CenterBasics.zZone_hull_contains_zSegs c0 c0.a
              (Chan.Proofs.CenterBasics.a_mem_zSegs c0)
          have hc1_hull_c1a : c1.zZone.hull.contains c1.a.range :=
            Chan.Proofs.CenterBasics.zZone_hull_contains_zSegs c1 c1.a
              (Chan.Proofs.CenterBasics.a_mem_zSegs c1)
          have hov_hulls : overlaps c0.zZone.hull c1.zZone.hull := by
            rw [overlaps_iff_exists_common] at hc1a_ov_core ⊢
            obtain ⟨p, hpz, hpc1⟩ := hc1a_ov_core
            exact ⟨p,
              ⟨le_trans hc0_hull_c0a.1 (le_trans hc0a_contains_core.1 hpz.1),
               le_trans hpz.2 (le_trans hc0a_contains_core.2 hc0_hull_c0a.2)⟩,
              ⟨le_trans hc1_hull_c1a.1 hpc1.1, le_trans hpc1.2 hc1_hull_c1a.2⟩⟩
          exact classifyTrend_eq_none_of_adjacent_overlaps b (by rw [hcs]; exact List.mem_cons_self) hov_hulls

/-- 辅助结构引理：在共端交替折线 `zz : Zigzag P` 上，对默认九段规则 `R` 的任意合法块 `[a, b)`，
`.maxExt` 贪心器产出的中枢列表要么至多 1 个中枢，要么恰为 2 个满足 `expandsWith z1 z2 = true` 的扩张中枢。 -/
theorem greedyCenters_maxExt_carry_structure {P : Type u} [LinearOrder P]
    (zz : Zigzag P) {k a b : Nat} {past : List Nat} (hb : b ≤ zz.toAltSeq.items.length)
    (hrank : ((carryNineRule CarryNineParams.default).rank k zz.toAltSeq.items past a b).isSome = true) :
    let cs := greedyCenters .maxExt zz.toAltSeq.items a b
    cs.length ≤ 1 ∨ ∃ z1 z2, cs = [z1, z2] ∧ expandsWith z1 z2 = true ∧ z2.stop = b := by
  let xs := zz.toAltSeq.items
  have hcls_some : (carryClass CarryNineParams.default xs past a b).isSome = true := by
    change (carryScore CarryNineParams.default xs past a b).isSome = true at hrank
    unfold carryScore at hrank
    cases hc : carryClass CarryNineParams.default xs past a b <;> simp [hc] at hrank ⊢
  unfold carryClass at hcls_some
  rw [ChanLab.Tower.carrySeed?_default_eq] at hcls_some
  cases hseed : firstSeedFrom xs a with
  | none => simp [hseed] at hcls_some
  | some seed =>
    have hsp := ChanLab.Tower.firstSeedFrom_props hseed
    simp only [hseed, Bind.bind, Option.bind] at hcls_some
    split at hcls_some
    · simp at hcls_some
    · rename_i hrange
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hrange
      have hfs_ab : firstSeedIn xs a b = some seed := by
        have hf_tk : firstSeedFrom (xs.take b) a = some seed := by
          unfold firstSeedFrom
          rw [List.find?_eq_some_iff_append]
          have hlen_tk : (xs.take b).length = b := by simp [List.length_take]; omega
          have hwin_eq : ∀ t, t + 3 ≤ b →
              (Center.window? (xs.take b) t (t + 3)).isSome = (Center.window? xs t (t + 3)).isSome := by
            intro t ht
            cases hw : Center.window? (xs.take b) t (t + 3) with
            | some z => simp [ChanLab.Tower.window?_of_take hw]
            | none =>
              cases hw' : Center.window? xs t (t + 3) with
              | none => rfl
              | some z =>
                exfalso
                have hex : (xs.take b).extract t (t + 3) = xs.extract t (t + 3) := by
                  rw [List.extract_eq_take_drop, List.extract_eq_take_drop]
                  apply List.ext_getElem
                  · simp [List.length_take, List.length_drop]; omega
                  · intro idx hi1 _
                    simp only [List.length_take, List.length_drop] at hi1
                    simp [List.getElem_take, List.getElem_drop]
                unfold Center.window? at hw hw'
                have hn1 : ¬ (t + 3 > (xs.take b).length) := by rw [hlen_tk]; omega
                have hn2 : ¬ (t + 3 > xs.length) := by omega
                simp only [hn1, ↓reduceIte, hex] at hw
                simp only [hn2, ↓reduceIte] at hw'
                rw [hw] at hw'; cases hw'
          refine ⟨by rw [hwin_eq seed hrange.2]; exact hsp.2.2.1,
            (List.range (seed - a)).map (a + ·),
            (List.range (b - (seed + 1))).map ((seed + 1) + ·), ?_, ?_⟩
          · rw [hlen_tk]
            apply List.ext_getElem
            · simp; omega
            · intro idx h1 _
              simp only [List.length_map, List.length_range] at h1
              by_cases hlt : idx < seed - a
              · rw [List.getElem_append_left (by simp; omega)]; simp
              · rw [List.getElem_append_right (by simp; omega)]
                simp only [List.length_map, List.length_range]
                by_cases heq : idx = seed - a
                · subst heq; simp; omega
                · obtain ⟨m, hm⟩ : ∃ m, idx - (seed - a) = m + 1 := ⟨idx - (seed - a) - 1, by omega⟩
                  simp only [hm, List.getElem_cons_succ, List.getElem_map, List.getElem_range]
                  omega
          · intro t ht
            rw [List.mem_map] at ht
            obtain ⟨m, hm, rfl⟩ := ht
            rw [List.mem_range] at hm
            rw [hwin_eq (a + m) (by omega), hsp.2.2.2 (a + m) (by omega) (by omega)]
            rfl
        exact firstSeedIn_eq_of_firstSeedFrom hf_tk hb
      have hsingle_of_win : ∀ (hw : (Center.window? xs seed b).isSome = true),
          (greedyCenters .maxExt xs a b).length ≤ 1 := by
        intro hw
        obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hw
        have hext := extRun_ge_sub_of_window hz
        have hstop : centerStop .maxExt xs seed b = b := by dsimp only [centerStop]; omega
        have htail : greedyCenters .maxExt xs b b = [] := by
          unfold greedyCenters
          have hnone : firstSeedIn xs b b = none := by unfold firstSeedIn; simp
          split
          · rfl
          · rename_i s h; rw [hnone] at h; cases h
        have hgc : greedyCenters .maxExt xs a b = [z] := by
          unfold greedyCenters
          split
          · rename_i h; rw [hfs_ab] at h; cases h
          · rename_i s h
            rw [hfs_ab] at h; cases h
            dsimp only
            rw [hstop, hz]
            dsimp only
            have hab : a < b := by omega
            simp only [hab, ↓reduceDIte, htail]
        rw [hgc]; simp
      split at hcls_some
      · rename_i hcap
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcap
        split at hcls_some
        · simp at hcls_some
        · rename_i hne
          have hbeq : b = seed + 9 := by simpa using hne
          left
          exact hsingle_of_win (hbeq ▸ hcap.2)
      · split at hcls_some
        · rename_i hpb
          simp only [Bool.and_eq_true] at hpb
          have hetp := hpb.1
          unfold earlyTimingPullback at hetp
          rw [List.any_eq_true] at hetp
          obtain ⟨extra, _, hex_true⟩ := hetp
          cases hwz0 : Center.window? (xs.take b) seed (seed + 3 + extra) with
          | none => simp [hwz0] at hex_true
          | some z0 =>
            simp only [hwz0] at hex_true
            cases hdep : (z0.departureIndex? .up (xs.take b) <|> z0.departureIndex? .down (xs.take b)) with
            | none => simp [hdep] at hex_true
            | some k' =>
              simp only [hdep, Option.bind_some] at hex_true
              cases hn : firstSeedFrom (xs.take b) (k' + 1) with
              | none => simp [hn] at hex_true
              | some n =>
                simp only [hn, Option.any_some] at hex_true
                cases hwn : Center.window? (xs.take b) n b with
                | none => simp [hwn] at hex_true
                | some nxt =>
                  simp only [hwn, Option.any_some, Bool.and_eq_true] at hex_true
                  have hexp_eq : expandsWith z0 nxt = true := hex_true.2
                  let zzb := zigzagTake zz b
                  have hitems : zzb.toAltSeq.items = xs.take b := rfl
                  have hdep_one : z0.departureIndex? .up zzb.toAltSeq.items = some k' ∨
                      z0.departureIndex? .down zzb.toAltSeq.items = some k' := by
                    rw [hitems]
                    cases hu : z0.departureIndex? .up (xs.take b) with
                    | some k'' => simp [hu] at hdep; exact Or.inl (by rw [hdep])
                    | none => simp [hu] at hdep; exact Or.inr hdep
                  have hz0_stop_eq : z0.stop = seed + 3 + extra := (ChanLab.Tower.window?_info hwz0).2.1
                  have hdep_info : k' = z0.stop - 1 ∧ ∃ back, (xs.take b)[k' + 1]? = some back ∧ ¬ z0.extendsWith back := by
                    rcases hdep_one with hdu | hdd
                    · have h1 := ChanLab.Tower.zigzag_departureIndex?_eq_stop_sub_one zzb (by rw [hitems]; exact hwz0) hdu
                      have hth := (Chan.Proofs.CenterBasics.departureIndex?_eq_some_iff z0 .up zzb.toAltSeq.items k').mp hdu
                      have hsh : z0.thirdShapeAt .up zzb.toAltSeq.items k' = true := by
                        unfold Center.thirdAt at hth
                        simp only [Bool.and_eq_true, beq_iff_eq] at hth
                        exact (List.find?_eq_some_iff_append.mp hth.2).1
                      unfold Center.thirdShapeAt at hsh
                      simp only [Bool.and_eq_true] at hsh
                      cases hlv : zzb.toAltSeq.items[k']? with
                      | none => simp [hlv] at hsh
                      | some lv =>
                        cases hbk : zzb.toAltSeq.items[k' + 1]? with
                        | none => simp [hlv, hbk] at hsh
                        | some bk =>
                          simp only [hlv, hbk, Bool.and_eq_true, decide_eq_true_eq] at hsh
                          have hnot : ¬ z0.extendsWith bk := by
                            unfold Center.extendsWith overlaps
                            have hlu : z0.core.hi < bk.range.lo := hsh.2.2.2.2
                            exact not_le_of_gt (lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le hlu (le_max_right _ _)))
                          exact ⟨h1.1, bk, hbk, hnot⟩
                    · have h1 := ChanLab.Tower.zigzag_departureIndex?_eq_stop_sub_one zzb (by rw [hitems]; exact hwz0) hdd
                      have hth := (Chan.Proofs.CenterBasics.departureIndex?_eq_some_iff z0 .down zzb.toAltSeq.items k').mp hdd
                      have hsh : z0.thirdShapeAt .down zzb.toAltSeq.items k' = true := by
                        unfold Center.thirdAt at hth
                        simp only [Bool.and_eq_true, beq_iff_eq] at hth
                        exact (List.find?_eq_some_iff_append.mp hth.2).1
                      unfold Center.thirdShapeAt at hsh
                      simp only [Bool.and_eq_true] at hsh
                      cases hlv : zzb.toAltSeq.items[k']? with
                      | none => simp [hlv] at hsh
                      | some lv =>
                        cases hbk : zzb.toAltSeq.items[k' + 1]? with
                        | none => simp [hlv, hbk] at hsh
                        | some bk =>
                          simp only [hlv, hbk, Bool.and_eq_true, decide_eq_true_eq] at hsh
                          have hnot : ¬ z0.extendsWith bk := by
                            unfold Center.extendsWith overlaps
                            have hld : bk.range.hi < z0.core.lo := hsh.2.2.2.2
                            exact not_le_of_gt (lt_of_le_of_lt (min_le_right _ _) (lt_of_lt_of_le hld (le_max_left _ _)))
                          exact ⟨h1.1, bk, hbk, hnot⟩
                  obtain ⟨hk_eq, back, hback_tk, hnot_ext⟩ := hdep_info
                  have hkz0 : k' + 1 = z0.stop := by omega
                  have hback_lt : k' + 1 < b := by
                    have hlt := (List.getElem?_eq_some_iff.mp hback_tk).1
                    simp only [List.length_take] at hlt; omega
                  have hback_xs : xs[z0.stop]? = some back := by
                    rw [← hkz0]
                    have htk := List.getElem?_take_of_lt hback_lt (l := xs)
                    rw [← htk]; exact hback_tk
                  have hwz0_xs : Center.window? xs seed z0.stop = some z0 := by
                    rw [hz0_stop_eq]; exact ChanLab.Tower.window?_of_take hwz0
                  have hext1 : extRun xs seed = z0.stop - seed :=
                    extRun_eq_of_window_not_extends hwz0_xs hback_xs hnot_ext
                  have hstop1 : centerStop .maxExt xs seed b = k' + 1 := by dsimp only [centerStop]; omega
                  have hfs_n : firstSeedIn xs (k' + 1) b = some n :=
                    firstSeedIn_eq_of_firstSeedFrom hn hb
                  have hwn_xs : Center.window? xs n b = some nxt :=
                    ChanLab.Tower.window?_of_take hwn
                  have hext2 : b - n ≤ extRun xs n := extRun_ge_sub_of_window hwn_xs
                  have hstop2 : centerStop .maxExt xs n b = b := by dsimp only [centerStop]; omega
                  have hnxt_stop : nxt.stop = b := (ChanLab.Tower.window?_info hwn_xs).2.1
                  right
                  refine ⟨z0, nxt, ?_, hexp_eq, hnxt_stop⟩
                  have htail : greedyCenters .maxExt xs b b = [] := by
                    unfold greedyCenters
                    have hnone : firstSeedIn xs b b = none := by unfold firstSeedIn; simp
                    split
                    · rfl
                    · rename_i s h; rw [hnone] at h; cases h
                  have hgc2 : greedyCenters .maxExt xs (k' + 1) b = [nxt] := by
                    unfold greedyCenters
                    split
                    · rename_i h; rw [hfs_n] at h; cases h
                    · rename_i s h
                      rw [hfs_n] at h; cases h
                      dsimp only
                      rw [hstop2, hwn_xs]
                      dsimp only
                      simp only [hback_lt, ↓reduceDIte, htail]
                  unfold greedyCenters
                  split
                  · rename_i h; rw [hfs_ab] at h; cases h
                  · rename_i s h
                    rw [hfs_ab] at h; cases h
                    dsimp only
                    rw [hstop1, hkz0, hwz0_xs]
                    dsimp only
                    have hab : a < z0.stop := by omega
                    simp only [hab, ↓reduceDIte]
                    rw [← hkz0, hgc2]
        · split at hcls_some
          · simp at hcls_some
          · dsimp only [CarryNineParams.default] at hcls_some
            cases hw : Center.window? xs seed b with
            | none => simp [hw] at hcls_some
            | some z =>
              left
              exact hsingle_of_win (by simp [hw])

/-- **门槛①（其三，`R := carryNineRule CarryNineParams.default` 在共端折线与 `.maxExt` 认证器下的一般定理）**：
对任意宇宙 `Type u`、任意共端折线 `zz : Zigzag P`、任意层深 `depth`、任意 `origin` 与任意切点表 `marks`，
凡经 `certifyStage .maxExt R depth origin zz.toAltSeq.items marks` 成功认证的账本 `L`，
其中每个完成块 `b ∈ L.completed` 均满足 `classifyTrend b = some .consolidation ∨ classifyTrend b = none`
（绝不取趋势值）。 -/
theorem carry_zigzag_maxExt_classifyTrend_not_trend {P : Type u} [LinearOrder P]
    (zz : Zigzag P) (depth origin : Nat) {marks : List Nat}
    {L : StageLedger (carryNineRule CarryNineParams.default) depth zz.toAltSeq.items marks}
    (hcert : certifyStage .maxExt (carryNineRule CarryNineParams.default) depth origin zz.toAltSeq.items marks = some L)
    {b : Finished zz.toAltSeq.items} (hb : b ∈ L.completed) :
    classifyTrend b = some .consolidation ∨ classifyTrend b = none := by
  unfold certifyStage at hcert
  split at hcert
  · split at hcert
    · split at hcert
      · rename_i hOrg hValid hLegal
        simp only [Option.some.injEq] at hcert
        subst hcert
        have hmem_fin : ∀ (ps : List (Nat × Nat))
            (hps : ∀ p ∈ ps, p.1 < p.2 ∧ p.2 ≤ zz.toAltSeq.items.length)
            (x : Finished zz.toAltSeq.items),
            x ∈ mkFinishedList .maxExt zz.toAltSeq.items ps hps →
            (x.first, x.stop) ∈ ps ∧ x.centers = greedyCenters .maxExt zz.toAltSeq.items x.first x.stop := by
          intro ps
          induction ps with
          | nil => intro _ x hx; simp [mkFinishedList] at hx
          | cons p rest ih =>
            intro hps x hx
            rcases p with ⟨pa, pb⟩
            simp only [mkFinishedList, List.mem_cons] at hx
            rcases hx with rfl | hx'
            · exact ⟨List.mem_cons_self, rfl⟩
            · obtain ⟨hm, hc⟩ := ih (fun q hq => hps q (List.mem_cons_of_mem _ hq)) x hx'
              exact ⟨List.mem_cons_of_mem _ hm, hc⟩
        obtain ⟨hpair, hcs_eq⟩ := hmem_fin _ _ b hb
        obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hpair
        have hleg_k := hLegal (((marks.zip marks.tail).zipIdx)[k]'(by rw [List.length_zipIdx]; exact hk))
          (List.getElem_mem _)
        simp only [List.getElem_zipIdx] at hleg_k
        rw [hget] at hleg_k
        have hstruct := greedyCenters_maxExt_carry_structure zz b.bounded.2 hleg_k
        rw [← hcs_eq] at hstruct
        rcases hstruct with hlen1 | ⟨z1, z2, hcs2, hexp, _⟩
        · cases hcs : b.centers with
          | nil => right; simp [classifyTrend, hcs]
          | cons c1 rest =>
            cases rest with
            | nil => left; simp [classifyTrend, hcs]
            | cons c2 rest2 => simp [hcs] at hlen1
        · right
          exact classifyTrend_eq_none_of_adjacent_expandsWith b (by rw [hcs2]; exact List.mem_cons_self) hexp
      · cases hcert
    · cases hcert
  · cases hcert

/-- 推论：默认九段规则 `R` 在 `decompAtDepth0? .maxExt` 规范行分解下，任一完成块均取不到趋势分类。 -/
theorem carry_depth0_maxExt_classifyTrend_not_trend {P : Type u} [LinearOrder P]
    (zz : Zigzag P) (origin : Nat) {d : Decomposition P}
    (hd : decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) origin zz.toAltSeq.items = some d)
    {b : Finished d.steps} (hb : b ∈ d.ledger.completed) :
    classifyTrend b = some .consolidation ∨ classifyTrend b = none := by
  unfold decompAtDepth0? at hd
  dsimp only at hd
  cases hcert : certifyStage .maxExt (carryNineRule CarryNineParams.default) 0 origin zz.toAltSeq.items
      (0 :: walkRow (carryNineRule CarryNineParams.default) 0 zz.toAltSeq.items [] 0) with
  | none => rw [hcert] at hd; cases hd
  | some L =>
    rw [hcert] at hd
    simp only [Option.some.injEq] at hd
    subst hd
    exact carry_zigzag_maxExt_classifyTrend_not_trend zz 0 origin hcert hb

/-- **门槛①总合定理（三条现行规则无趋势退化）**：
对任意共端折线 `zz : Zigzag P` 与任意 `origin`，在三条现行规则
`R := carryNineRule CarryNineParams.default`、`noCapRule`、`sameLevelRule 0 noCapRule`
下，经 `.maxExt` 规范行分解得到的任意完成块上，主线 `classifyTrend` 都只能是盘整或无值，绝不为趋势
（其中 `noCapRule` 与 `sameLevelRule 0 noCapRule` 对任意层深与任意 `StageLedger` 亦成立）。 -/
theorem three_rules_depth0_maxExt_no_trend {P : Type} [LinearOrder P]
    (zz : Zigzag P) (origin : Nat) :
    (∀ d, decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) origin zz.toAltSeq.items = some d →
      ∀ b ∈ d.ledger.completed, classifyTrend b = some .consolidation ∨ classifyTrend b = none) ∧
    (∀ depth marks (L : StageLedger noCapRule depth zz.toAltSeq.items marks),
      ∀ b ∈ L.completed, classifyTrend b = some .consolidation ∨ classifyTrend b = none) ∧
    (∀ depth marks (L : StageLedger (sameLevelRule 0 noCapRule) depth zz.toAltSeq.items marks),
      ∀ b ∈ L.completed, classifyTrend b = some .consolidation ∨ classifyTrend b = none) :=
  ⟨fun _ hd _ hb => carry_depth0_maxExt_classifyTrend_not_trend zz origin hd hb,
   fun depth _ L _ hb => noCap_all_depths_classifyTrend_not_trend depth L hb,
   fun depth _ L _ hb => sameLevel0_all_depths_classifyTrend_not_trend noCapRule depth L hb⟩

end

end ChanLab.TrendType
