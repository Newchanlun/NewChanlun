module

public import ChanLab.Proved.Tower.StructuralStopLoss
import Chan.Proofs.CenterBasics
import Chan.Proofs.OrderIntervals

/-!
# 多级别中枢波动区间嵌套定理与成立条件（#2634 猜想第三批辛，T1）

在主线定义 `BlockRule.coarsen` 中，第 1 层（或任意上层）粗段 `S` 覆盖下层窗口 `[a, b)`，
其价格区间 `S.range` 为块内全部下层段 `range` 的凸包 `hullInterval`（即段内极值包络，而非仅取首尾端点），
起笔方向 `S.dir` 继承块首段方向（`CoarseDirPolicy.firstSegment`）。

原猜想 T1（按教义波动区间 `zZone.hull = [DD, GG]` 陈述）已被 10 段绝对最短反例否证
（见 `ChanLab.Refuted.Tower.Layer1ZZoneNestsLower`）：
当上层中枢 `z1` 中存在与成核首段 `z1.a` 反向的粗段 `S` 时，`S` 被排除在 `z1.zSegs` 之外，
该块内的下层中枢可突破 `[DD₁, GG₁]`。

本模块对任意价格线性序 `P : Type u`、任意两相邻层（`Stage.ascend`）、任意一般段列（无需 `Zigzag`）
证明三条精确正面嵌套定理，并证明 9 段及以内至多产出 2 个第 0 层块（从而 10 段反例为绝对最短）：

1. **全覆盖凸包无条件嵌套（`stage_ascend_zone_contains_lower_center`）**：
   上层中枢 `z1` 的全覆盖凸包 `z1.zone.hull` 无条件包含落在其时间范围内的每个下层中枢的
   `z0.zone.hull` 与教义波动区间 `z0.zZone.hull`（含跨块下层中枢）；
2. **教义波动区间 `zZone` 的同向块嵌套（`stage_ascend_zZone_contains_sameDir_block_center`）**：
   若下层中枢 `z0` 落在 `z1` 覆盖的某个与 `z1.a` 同向的上层段对应块内，则 `z1.zZone.hull`
   包含 `z0.zone.hull` 与 `z0.zZone.hull`；特别地 `z0.zZone.hull.hi ≤ z1.zZone.hull.hi`
   （给出 T2 中 `GG₁ ≥ GG₀` 成立的精确条件）；
3. **教义波动区间 `zZone` 的全同向充分条件（`stage_ascend_zZone_contains_all_of_all_sameDir`）**：
   若 `z1` 覆盖的全部上层段与 `z1.a` 同向，则 `z1.zZone.hull = z1.zone.hull`，包含落在该时间范围内的
   每个下层中枢；
4. **最短长度下界（`walkRow_length_le_two_of_le_nine`）**：
   默认九段规则在长度不超过 9 的任意段列上产出切点数至多为 2，故第 1 层中枢的最短底层长度至少为 10。
-/

namespace ChanLab.Tower

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open Chan.Proofs.CanonicalTower Chan.Proofs.CenterBasics Chan.Proofs.OrderIntervals

universe u

public section

variable {P : Type u} [LinearOrder P]

/-! ## 一、粗段凸包与 `Stage.ascend` 基础引理 -/

theorem mem_extract_of_getElem? {α : Type _} {xs : List α} {a b idx : Nat} {x : α}
    (ha : a ≤ idx) (hb : idx < b) (hget : xs[idx]? = some x) :
    x ∈ xs.extract a b := by
  have hlen : idx < xs.length := (List.getElem?_eq_some_iff.mp hget).1
  have hsub : idx - a < ((xs.drop a).take (b - a)).length := by
    simp only [List.length_take, List.length_drop]
    omega
  have heq : ((xs.drop a).take (b - a))[idx - a]'hsub = x := by
    rw [List.getElem_take, List.getElem_drop]
    have hadd : a + (idx - a) = idx := by omega
    have h1 := List.getElem?_eq_getElem hlen
    rw [hget] at h1
    simpa [hadd] using (Option.some.inj h1).symm
  rw [List.extract, ← heq]
  exact List.getElem_mem hsub

theorem exists_idx_of_mem_extract {α : Type _} {xs : List α} {a b : Nat} {x : α}
    (hm : x ∈ xs.extract a b) :
    ∃ idx, a ≤ idx ∧ idx < b ∧ xs[idx]? = some x := by
  rw [List.extract] at hm
  obtain ⟨k, hk, hgetk⟩ := List.getElem_of_mem hm
  simp only [List.length_take, List.length_drop] at hk
  rw [List.getElem_take, List.getElem_drop] at hgetk
  refine ⟨a + k, by omega, by omega, ?_⟩
  rw [List.getElem?_eq_getElem (by omega), hgetk]

/-- 粗化段 `S = BlockRule.coarsen xs a b dir` 的价格区间包含块内任意下层段 `xs[idx]`（`a ≤ idx < b`）。 -/
theorem coarsen_contains_getElem? {xs : List (Seg P)} {a b idx : Nat} {dir : CoarseDirPolicy}
    {S seg : Seg P}
    (hco : BlockRule.coarsen xs a b dir = some S)
    (ha : a ≤ idx) (hb : idx < b) (hget : xs[idx]? = some seg) :
    S.range.contains seg.range := by
  unfold BlockRule.coarsen at hco
  split at hco
  · cases hex : xs.extract a b with
    | nil => rw [hex] at hco; cases hco
    | cons hd tl =>
      rw [hex] at hco
      injection hco with hS
      subst hS
      have hmem : seg ∈ hd :: tl := by
        rw [← hex]
        exact mem_extract_of_getElem? ha hb hget
      rcases List.mem_cons.mp hmem with rfl | htl
      · exact hullInterval_contains_head seg.range (tl.map Seg.range)
      · exact hullInterval_contains_mem hd.range (tl.map Seg.range) (List.mem_map_of_mem htl)
  · cases hco

/-- 若块 `[a, b)` 内所有下层段低点均严格大于 `p`，则粗段 `S` 的低点也严格大于 `p`。 -/
theorem coarsen_lo_gt_of_all_lo_gt {xs : List (Seg P)} {a b : Nat} {dir : CoarseDirPolicy}
    {S : Seg P} {p : P}
    (hco : BlockRule.coarsen xs a b dir = some S)
    (hgt : ∀ idx, a ≤ idx → idx < b → ∀ seg, xs[idx]? = some seg → p < seg.range.lo) :
    p < S.range.lo := by
  unfold BlockRule.coarsen at hco
  split at hco
  · cases hex : xs.extract a b with
    | nil => rw [hex] at hco; cases hco
    | cons hd tl =>
      rw [hex] at hco
      injection hco with hS
      subst hS
      obtain ⟨r, hr_mem, hr_eq⟩ := hullInterval_lo_attained hd.range (tl.map Seg.range)
      have hseg_mem : ∃ seg ∈ hd :: tl, seg.range = r := by
        rcases List.mem_cons.mp hr_mem with rfl | htl
        · exact ⟨hd, List.mem_cons_self, rfl⟩
        · obtain ⟨seg, hsm, rfl⟩ := List.mem_map.mp htl
          exact ⟨seg, List.mem_cons_of_mem hd hsm, rfl⟩
      obtain ⟨seg, hsm, rfl⟩ := hseg_mem
      rw [← hex] at hsm
      obtain ⟨idx, ha, hb, hget⟩ := exists_idx_of_mem_extract hsm
      have hlt := hgt idx ha hb seg hget
      simpa [hr_eq] using hlt
  · cases hco

/-- 对偶引理：若块 `[a, b)` 内所有下层段高点均严格小于 `p`，则粗段 `S` 的高点也严格小于 `p`。 -/
theorem coarsen_hi_lt_of_all_hi_lt {xs : List (Seg P)} {a b : Nat} {dir : CoarseDirPolicy}
    {S : Seg P} {p : P}
    (hco : BlockRule.coarsen xs a b dir = some S)
    (hlt : ∀ idx, a ≤ idx → idx < b → ∀ seg, xs[idx]? = some seg → seg.range.hi < p) :
    S.range.hi < p := by
  unfold BlockRule.coarsen at hco
  split at hco
  · cases hex : xs.extract a b with
    | nil => rw [hex] at hco; cases hco
    | cons hd tl =>
      rw [hex] at hco
      injection hco with hS
      subst hS
      obtain ⟨r, hr_mem, hr_eq⟩ := hullInterval_hi_attained hd.range (tl.map Seg.range)
      have hseg_mem : ∃ seg ∈ hd :: tl, seg.range = r := by
        rcases List.mem_cons.mp hr_mem with rfl | htl
        · exact ⟨hd, List.mem_cons_self, rfl⟩
        · obtain ⟨seg, hsm, rfl⟩ := List.mem_map.mp htl
          exact ⟨seg, List.mem_cons_of_mem hd hsm, rfl⟩
      obtain ⟨seg, hsm, rfl⟩ := hseg_mem
      rw [← hex] at hsm
      obtain ⟨idx, ha, hb, hget⟩ := exists_idx_of_mem_extract hsm
      have hlt' := hlt idx ha hb seg hget
      simpa [hr_eq] using hlt'
  · cases hco

/-- 辅助引理：`List.mapM f l = some bs` 时，下标 `m` 处的元素满足 `f l[m] = some bs[m]`。 -/
theorem mapM_getElem?_eq {α β : Type _} {f : α → Option β} :
    ∀ {l : List α} {bs : List β}, l.mapM f = some bs →
      bs.length = l.length ∧
        ∀ (m : Nat) (a : α) (b : β), l[m]? = some a → bs[m]? = some b → f a = some b
  | [], bs, h => by
    cases h
    exact ⟨rfl, fun _ _ _ ha _ => by cases ha⟩
  | x :: xs, bs, h => by
    simp only [List.mapM_cons, bind_pure_comp] at h
    cases hx : f x with
    | none => simp [hx] at h
    | some b0 =>
      rw [hx] at h
      cases hxs : xs.mapM f with
      | none => rw [hxs] at h; cases h
      | some bt =>
        rw [hxs] at h
        cases h
        obtain ⟨hlen, hget⟩ := mapM_getElem?_eq hxs
        refine ⟨by simp [hlen], ?_⟩
        intro m a b ha hb
        cases m with
        | zero =>
          cases ha; cases hb
          exact hx
        | succ m' =>
          exact hget m' a b ha hb

/-- 从 `Stage.ascend` 提取第 `m` 条粗段的精确粗化方程与边界。 -/
theorem ascend_getElem?_coarsen {s up : Stage P} {dir : CoarseDirPolicy}
    {raw localCuts : List Nat}
    (hasc : s.ascend dir raw = some (localCuts, up))
    {m : Nat} {S : Seg P} (hS : up.items[m]? = some S) :
    ∃ a b, localCuts[m]? = some a ∧ localCuts[m + 1]? = some b ∧
      BlockRule.coarsen s.items a b dir = some S := by
  unfold Stage.ascend at hasc
  split at hasc
  · cases hasc
  · rename_i hcond
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or, not_lt] at hcond
    cases hmap : ((raw.map (fun j => s.raw.idxOf j)).zip
        (raw.map (fun j => s.raw.idxOf j)).tail).mapM
        (fun p => BlockRule.coarsen s.items p.1 p.2 dir) with
    | none =>
      simp only [Option.bind_eq_bind] at hasc
      rw [hmap] at hasc
      cases hasc
    | some blocks =>
      simp only [Option.bind_eq_bind] at hasc
      rw [hmap] at hasc
      simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hasc
      obtain ⟨hlc, hup⟩ := hasc
      subst hlc; subst hup
      obtain ⟨hlen, hget⟩ := mapM_getElem?_eq hmap
      have hm_lt : m < blocks.length := (List.getElem?_eq_some_iff.mp hS).1
      set lc := raw.map (fun j => s.raw.idxOf j)
      have hlc_len : 2 ≤ lc.length := by simpa [lc] using hcond.1
      have hzip_len : (lc.zip lc.tail).length = lc.length - 1 := by
        simp [List.length_zip, List.length_tail]
      have hm_lc : m < lc.length := by omega
      have hm1_lc : m + 1 < lc.length := by omega
      have hm_zip : m < (lc.zip lc.tail).length := by omega
      have ha : lc[m]? = some (lc[m]'hm_lc) := List.getElem?_eq_getElem hm_lc
      have hb : lc[m + 1]? = some (lc[m + 1]'hm1_lc) := List.getElem?_eq_getElem hm1_lc
      have hzip_m : (lc.zip lc.tail)[m]? = some (lc[m]'hm_lc, lc[m + 1]'hm1_lc) := by
        rw [List.getElem?_eq_getElem hm_zip, List.getElem_zip]
        simp [List.getElem_tail]
      exact ⟨lc[m]'hm_lc, lc[m + 1]'hm1_lc, ha, hb, hget m _ S hzip_m hS⟩

/-- 在局部切点表 `localCuts` 下，落在区间 `[localCuts[p], localCuts[q])` 内的每个下标 `idx`
都落在某个相邻块 `[localCuts[m], localCuts[m + 1])`（`p ≤ m < q`）内。 -/
theorem exists_block_of_mem_span {lc : List Nat} {p q idx a b : Nat}
    (hpq : p < q) (hq : q < lc.length)
    (ha : lc[p]? = some a) (hb : lc[q]? = some b)
    (hidx_ge : a ≤ idx) (hidx_lt : idx < b) :
    ∃ m l r, p ≤ m ∧ m < q ∧ lc[m]? = some l ∧ lc[m + 1]? = some r ∧ l ≤ idx ∧ idx < r := by
  obtain ⟨k, hk⟩ : ∃ k, q = p + k + 1 := ⟨q - p - 1, by omega⟩
  induction k generalizing q b with
  | zero =>
    have hq1 : q = p + 1 := by omega
    subst hq1
    exact ⟨p, a, b, le_rfl, by omega, ha, hb, hidx_ge, hidx_lt⟩
  | succ k ih =>
    have hmid_lt : p + k + 1 < lc.length := by omega
    let mid := lc[p + k + 1]'hmid_lt
    have hmid : lc[p + k + 1]? = some mid := List.getElem?_eq_getElem hmid_lt
    by_cases hlt : idx < mid
    · obtain ⟨m, l, r, hpm, hmq, hl, hr, hli, hir⟩ :=
        ih (q := p + k + 1) (b := mid) (by omega) hmid_lt hmid hlt rfl
      exact ⟨m, l, r, hpm, by omega, hl, hr, hli, hir⟩
    · refine ⟨p + k + 1, mid, b, by omega, by omega, hmid, ?_, by omega, hidx_lt⟩
      have heq_idx : p + k + 1 + 1 = q := by omega
      rw [heq_idx]
      exact hb

/-- 若中枢的所有覆盖段均与首段 `z.a` 同向，则 `z.zSegs = z.cover` 且 `z.zZone.hull = z.zone.hull`。 -/
theorem zZone_hull_eq_zone_hull_of_all_same_dir {z : Center P}
    (hdir : ∀ s ∈ z.cover, s.dir = z.a.dir) :
    z.zZone.hull = z.zone.hull := by
  have hzs : z.zSegs = z.cover := by
    unfold Center.zSegs
    exact List.filter_eq_self.mpr (fun s hs => decide_eq_true (hdir s hs))
  have h1 := zZone_hull_eq z
  have h2 := zone_hull_eq z
  rw [h1, h2, hzs]

/-! ## 二、T1 三条正面区间嵌套定理（任意层深、一般段列） -/

/-- **T1 定理一（全覆盖凸包无条件嵌套）**：
设 `up` 由 `s.ascend dir raw = some (localCuts, up)` 粗化得到，`z1 = Center.window? up.items p q`
为上层中枢（对应下层时间范围 `[tStart, tEnd)`，其中 `localCuts[p]? = some tStart`、
`localCuts[q]? = some tEnd`）。则对落在 `[tStart, tEnd)` 内的任意下层中枢
`z0 = Center.window? s.items a b`（`tStart ≤ a`、`b ≤ tEnd`），恒有
`z1.zone.hull.contains z0.zone.hull`（即 `z1.zone.hull.lo ≤ z0.zone.hull.lo ∧ z0.zone.hull.hi ≤ z1.zone.hull.hi`）。 -/
theorem stage_ascend_zone_contains_lower_center {s up : Stage P} {dir : CoarseDirPolicy}
    {raw localCuts : List Nat} {p q tStart tEnd a b : Nat} {z1 z0 : Center P}
    (hasc : s.ascend dir raw = some (localCuts, up))
    (hz1 : Center.window? up.items p q = some z1)
    (htS : localCuts[p]? = some tStart) (htE : localCuts[q]? = some tEnd)
    (hz0 : Center.window? s.items a b = some z0)
    (ha : tStart ≤ a) (hb : b ≤ tEnd) :
    z1.zone.hull.contains z0.zone.hull := by
  have hwf1 := window?_info hz1
  have hpq : p < q := by omega
  have hq_le_up : q ≤ up.items.length := hwf1.2.2.2.1
  have hq_lt_lc : q < localCuts.length := (List.getElem?_eq_some_iff.mp htE).1
  apply zone_hull_minimal z0 z1.zone.hull
  intro seg hseg
  obtain ⟨idx, hidx_ge, hidx_lt, hget_seg⟩ := mem_window?_cover_exists_idx hz0 hseg
  obtain ⟨m, l, r, hpm, hmq, hl, hr, hli, hir⟩ :=
    exists_block_of_mem_span (idx := idx) hpq hq_lt_lc htS htE (by omega) (by omega)
  have hm_lt_up : m < up.items.length := by omega
  let S := up.items[m]'hm_lt_up
  have hS_get : up.items[m]? = some S := List.getElem?_eq_getElem hm_lt_up
  obtain ⟨l', r', hl', hr', hco⟩ := ascend_getElem?_coarsen hasc hS_get
  rw [hl] at hl'; injection hl' with hleq; subst hleq
  rw [hr] at hr'; injection hr' with hreq; subst hreq
  have hS_sub : S.range.contains seg.range :=
    coarsen_contains_getElem? (idx := idx) hco hli hir hget_seg
  have hS_cov : S ∈ z1.cover := by
    rw [← hwf1.2.2.2.2]
    exact mem_extract_of_getElem? hpm hmq hS_get
  have hz1_sub : z1.zone.hull.contains S.range := zone_hull_contains_cover z1 S hS_cov
  exact ⟨le_trans hz1_sub.1 hS_sub.1, le_trans hS_sub.2 hz1_sub.2⟩

/-- **T1 定理一推论**：上层中枢的全覆盖凸包 `z1.zone.hull` 无条件包含落在该时间范围内的
每个下层中枢的教义波动区间 `z0.zZone.hull`（`[DD₀, GG₀]`）。 -/
theorem stage_ascend_zone_contains_lower_zZone {s up : Stage P} {dir : CoarseDirPolicy}
    {raw localCuts : List Nat} {p q tStart tEnd a b : Nat} {z1 z0 : Center P}
    (hasc : s.ascend dir raw = some (localCuts, up))
    (hz1 : Center.window? up.items p q = some z1)
    (htS : localCuts[p]? = some tStart) (htE : localCuts[q]? = some tEnd)
    (hz0 : Center.window? s.items a b = some z0)
    (ha : tStart ≤ a) (hb : b ≤ tEnd) :
    z1.zone.hull.contains z0.zZone.hull := by
  have h1 := stage_ascend_zone_contains_lower_center hasc hz1 htS htE hz0 ha hb
  have h2 := zone_hull_contains_zZone_hull z0
  exact ⟨le_trans h1.1 h2.1, le_trans h2.2 h1.2⟩

/-- **T1 定理二（教义波动区间 `zZone` 的同向块嵌套）**：
若下层中枢 `z0 = Center.window? s.items a b` 落在上层中枢 `z1 = Center.window? up.items p q`
覆盖的第 `m` 条粗段 `S = up.items[m]` 对应的下层块 `[l, r)` 内（`p ≤ m < q`、`l ≤ a`、`b ≤ r`），
且该粗段与 `z1.a` 同向（`S.dir = z1.a.dir`），则上层中枢的教义波动区间 `z1.zZone.hull`
（`[DD₁, GG₁]`）包含 `z0.zone.hull`（从而包含 `z0.zZone.hull = [DD₀, GG₀]`）。 -/
theorem stage_ascend_zZone_contains_sameDir_block_center {s up : Stage P} {dir : CoarseDirPolicy}
    {raw localCuts : List Nat} {p q m l r a b : Nat} {z1 z0 : Center P} {S : Seg P}
    (hasc : s.ascend dir raw = some (localCuts, up))
    (hz1 : Center.window? up.items p q = some z1)
    (hpm : p ≤ m) (hmq : m < q)
    (hS_get : up.items[m]? = some S)
    (hdir : S.dir = z1.a.dir)
    (hl : localCuts[m]? = some l) (hr : localCuts[m + 1]? = some r)
    (hz0 : Center.window? s.items a b = some z0)
    (ha : l ≤ a) (hb : b ≤ r) :
    z1.zZone.hull.contains z0.zone.hull ∧ z1.zZone.hull.contains z0.zZone.hull := by
  have hwf1 := window?_info hz1
  obtain ⟨l', r', hl', hr', hco⟩ := ascend_getElem?_coarsen hasc hS_get
  rw [hl] at hl'; injection hl' with hleq; subst hleq
  rw [hr] at hr'; injection hr' with hreq; subst hreq
  have hS_cov : S ∈ z1.cover := by
    rw [← hwf1.2.2.2.2]
    exact mem_extract_of_getElem? hpm hmq hS_get
  have hS_zseg : S ∈ z1.zSegs := (mem_zSegs_iff z1 S).mpr ⟨hS_cov, hdir⟩
  have hz1_S : z1.zZone.hull.contains S.range := zZone_hull_contains_zSegs z1 S hS_zseg
  have hzone : z1.zZone.hull.contains z0.zone.hull := by
    apply zone_hull_minimal z0 z1.zZone.hull
    intro seg hseg
    obtain ⟨idx, hidx_ge, hidx_lt, hget_seg⟩ := mem_window?_cover_exists_idx hz0 hseg
    have hS_seg : S.range.contains seg.range :=
      coarsen_contains_getElem? (idx := idx) hco (by omega) (by omega) hget_seg
    exact ⟨le_trans hz1_S.1 hS_seg.1, le_trans hS_seg.2 hz1_S.2⟩
  have hz2 := zone_hull_contains_zZone_hull z0
  exact ⟨hzone, ⟨le_trans hzone.1 hz2.1, le_trans hz2.2 hzone.2⟩⟩

/-- **T2 正面修正推论（同向块上界）**：若下层中枢 `z0` 落在上层中枢 `z1` 覆盖的某条同向粗段
（`S.dir = z1.a.dir`，例如第 `j₁ - 1` 块与 `z1.a` 同向）对应块内，则必有
`z0.zZone.hull.hi ≤ z1.zZone.hull.hi`（即 `GG₀ ≤ GG₁`）。 -/
theorem layer1_GG_ge_lower_GG_of_sameDir_block {s up : Stage P} {dir : CoarseDirPolicy}
    {raw localCuts : List Nat} {p q m l r a b : Nat} {z1 z0 : Center P} {S : Seg P}
    (hasc : s.ascend dir raw = some (localCuts, up))
    (hz1 : Center.window? up.items p q = some z1)
    (hpm : p ≤ m) (hmq : m < q)
    (hS_get : up.items[m]? = some S)
    (hdir : S.dir = z1.a.dir)
    (hl : localCuts[m]? = some l) (hr : localCuts[m + 1]? = some r)
    (hz0 : Center.window? s.items a b = some z0)
    (ha : l ≤ a) (hb : b ≤ r) :
    z0.zZone.hull.hi ≤ z1.zZone.hull.hi :=
  (stage_ascend_zZone_contains_sameDir_block_center hasc hz1 hpm hmq hS_get hdir hl hr hz0 ha hb).2.2

/-- **T1 定理三（教义波动区间 `zZone` 全同向充分条件）**：
若上层中枢 `z1` 覆盖的全部上层段均与 `z1.a` 同向，则 `z1.zZone.hull`（`[DD₁, GG₁]`）
无条件包含落在 `[tStart, tEnd)` 内的每个下层中枢的 `z0.zone.hull` 与 `z0.zZone.hull`（含跨块下层中枢）。 -/
theorem stage_ascend_zZone_contains_all_of_all_sameDir {s up : Stage P} {dir : CoarseDirPolicy}
    {raw localCuts : List Nat} {p q tStart tEnd a b : Nat} {z1 z0 : Center P}
    (hasc : s.ascend dir raw = some (localCuts, up))
    (hz1 : Center.window? up.items p q = some z1)
    (hallDir : ∀ S ∈ z1.cover, S.dir = z1.a.dir)
    (htS : localCuts[p]? = some tStart) (htE : localCuts[q]? = some tEnd)
    (hz0 : Center.window? s.items a b = some z0)
    (ha : tStart ≤ a) (hb : b ≤ tEnd) :
    z1.zZone.hull.contains z0.zone.hull ∧ z1.zZone.hull.contains z0.zZone.hull := by
  rw [zZone_hull_eq_zone_hull_of_all_same_dir hallDir]
  exact ⟨stage_ascend_zone_contains_lower_center hasc hz1 htS htE hz0 ha hb,
         stage_ascend_zone_contains_lower_zZone hasc hz1 htS htE hz0 ha hb⟩

/-! ## 三、最短长度下界：9 段及以内至多产出 2 个第 0 层块 -/

/-- 辅助引理：在默认九段规则下，若 `carryClass default xs past i xs.length = some cls`
（块尾到达序列末尾，无后续脱核段），则 `i + 6 ≤ xs.length`。 -/
theorem carryClass_at_end_len_ge_six {xs : List (Seg P)} {past : List Nat} {i cls : Nat}
    (h : carryClass CarryNineParams.default xs past i xs.length = some cls) :
    i + 6 ≤ xs.length := by
  unfold carryClass at h
  rw [carrySeed?_default] at h
  simp only [Option.bind_eq_bind] at h
  cases hs : firstSeedFrom xs i with
  | none => simp [hs] at h
  | some seed =>
    have hsi : i ≤ seed := (firstSeedFrom_props hs).1
    simp only [hs, Option.bind_some] at h
    split at h
    · cases h
    · split at h
      · rename_i hcap
        have h1 : seed + 9 ≤ xs.length := (Bool.and_eq_true _ _ ▸ hcap).1 |> of_decide_eq_true
        omega
      · split at h
        · rename_i hpull
          have hp : earlyTimingPullback xs seed xs.length = true :=
            (Bool.and_eq_true _ _ ▸ hpull).1
          unfold earlyTimingPullback at hp
          rw [List.take_length] at hp
          obtain ⟨extra, _, hextra⟩ := List.any_eq_true.mp hp
          cases hw : Center.window? xs seed (seed + 3 + extra) with
          | none => simp only [hw] at hextra; cases hextra
          | some z =>
            simp only [hw] at hextra
            cases hdep : z.departureIndex? .up xs <|> z.departureIndex? .down xs with
            | none => simp only [hdep, Option.bind_none, Option.any_none] at hextra; cases hextra
            | some k =>
              simp only [hdep, Option.bind_some] at hextra
              have hk_ge : seed + 3 ≤ k := by
                have hor : z.departureIndex? .up xs = some k ∨
                    z.departureIndex? .down xs = some k := by
                  cases hu : z.departureIndex? .up xs with
                  | some ku => rw [hu] at hdep; exact Or.inl (by rw [Option.some.inj hdep])
                  | none => rw [hu] at hdep; exact Or.inr hdep
                have hst := (window?_info hw).1
                rcases hor with hu | hd
                · have hth := (departureIndex?_eq_some_iff z .up xs k).mp hu
                  have hge := thirdAt_imp_start_add_three_le hth
                  omega
                · have hth := (departureIndex?_eq_some_iff z .down xs k).mp hd
                  have hge := thirdAt_imp_start_add_three_le hth
                  omega
              cases hn : firstSeedFrom xs (k + 1) with
              | none => rw [hn] at hextra; simp at hextra
              | some n =>
                rw [hn] at hextra
                simp only [Option.any_some] at hextra
                have hn_ge : k + 1 ≤ n := (firstSeedFrom_props hn).1
                cases hwn : Center.window? xs n xs.length with
                | none => rw [hwn] at hextra; simp at hextra
                | some next =>
                  have hwf := window?_info hwn
                  omega
        · split at h
          · cases h
          · simp only [CarryNineParams.default] at h
            cases hwn : Center.window? xs seed xs.length with
            | none => simp [hwn] at h
            | some z =>
              simp [hwn] at h

/-- **T1 最短长度下界定理**：在默认九段规则下，任意长度不超过 9 的段列上
`walkRow` 至多产出 2 个切点（故第 1 层至多 2 段，无法构成任何第 1 层中枢；
10 段是存在第 1 层中枢及否证 T1 的绝对最短长度）。 -/
theorem walkRow_length_le_two_of_le_nine {xs : List (Seg P)} (hlen : xs.length ≤ 9)
    {k : Nat} {past : List Nat} :
    (walkRow (carryNineRule CarryNineParams.default) k xs past 0).length ≤ 2 := by
  have hstep : ∀ {p : List Nat} {i j : Nat},
      winners (carryNineRule CarryNineParams.default) k xs p i = [j] →
      i + 3 ≤ j ∧ j ≤ xs.length ∧ (j = xs.length → i + 6 ≤ j) := by
    intro p i j hw
    obtain ⟨sc, hm⟩ := winner_mem _ k xs hw
    obtain ⟨hij, hjlen, hrank⟩ := mem_ends _ k xs hm
    have hmin3 : i + 3 ≤ j := by
      have h3 := carry_minThree k xs p i j sc hrank
      omega
    refine ⟨hmin3, hjlen, fun hjend => ?_⟩
    subst hjend
    change carryScore CarryNineParams.default xs p i xs.length = some sc at hrank
    unfold carryScore at hrank
    cases hc : carryClass CarryNineParams.default xs p i xs.length with
    | none => simp [hc] at hrank
    | some c => exact carryClass_at_end_len_ge_six hc
  rw [walkRow]
  split
  · rename_i j1 hw1
    obtain ⟨hj1_3, hj1_le, _⟩ := hstep hw1
    rw [walkRow]
    split
    · rename_i j2 hw2
      obtain ⟨hj2_3, hj2_le, _⟩ := hstep hw2
      rw [walkRow]
      split
      · rename_i j3 hw3
        obtain ⟨hj3_3, hj3_le, hj3_end⟩ := hstep hw3
        have hj3_eq : j3 = xs.length := by omega
        have h6 := hj3_end hj3_eq
        omega
      · simp
    · simp
  · simp

end

end ChanLab.Tower
