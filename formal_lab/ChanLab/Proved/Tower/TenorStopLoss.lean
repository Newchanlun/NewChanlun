module

public import ChanLab.Proved.Tower.TenorNesting
import Chan.Proofs.CenterBasics
import Chan.Proofs.InterfaceLaws
import Chan.Proofs.OrderIntervals

/-!
# 大一级结构保护价位翻成底层价格与两层止损嵌套刻画（#2634 猜想第三批辛，T2 与 T3）

本模块针对默认九段规则 `R := carryNineRule CarryNineParams.default` 证明 T2 与 T3 的全部正面定理：

## 一、T2：大一级结构保护价位翻成底层价格
1. **一般段列前缀版（向上与向下对偶）**（`layer1_structural_stop_up_base_segs`、
   `layer1_structural_stop_down_base_segs`）：
   若上层前缀 `upF` 与延拓上层 `upY` 均由 `Stage.ascend` 从底层 `xs <+: ys` 粗化得到且满足
   `upF.items <+: upY.items`、`upF.raw <+: upY.raw`（例如由已确认/已冻结第 0 层切点前缀粗化），
   记第 1 层首切点为 `j₁`、对应底层边界 `q = upF.raw[j₁]`、保护价位 `GG₁ = z1.zZone.hull.hi`
   （或向下 `DD₁ = z1.zZone.hull.lo`），只要从底层下标 `q` 起全部底层段严格高于 `GG₁`
   （或严格低于 `DD₁`），则在 `upY` 上第 1 层首切点恒保持为 `j₁` 且对应底层边界仍为 `q`；
2. **`Zigzag` 无需冻结第 `j₁` 块的底层段版**（`zigzag_layer1_structural_stop_up_base_segs`）：
   直接对 `xs <+: ys` 的完整第 0 层规范行粗化出的 `upX`、`upY` 成立！只要 `upX.items[j₁]?` 存在
   （无需第 `j₁` 块本身冻结，由非末块冻结定理自动锁定前 `j₁` 块与边界 `q = upX.raw[j₁]`），
   且从底层下标 `q` 起全部底层段严格高于 `GG₁`，则 `upY` 上第 1 层首切点恒仍为 `j₁` 且对应底层边界仍为 `q`；
3. **`Zigzag` 最紧底层端点版**（`zigzag_layer1_structural_stop_up_endpoints`）：
   在向上离开（`z1.leavesUp lv1`）时，甚至无需约束 `p_q`（第 `q` 段起点）：只要从第 `q` 段终点
   `ys[q].zigEnd`（即底层端点 `p_{q+1}`）起的全部底层段终点严格高于 `GG₁`，第 1 层首切点就恒为 `j₁`
   且底层边界仍为 `q`（`TenorCases.lean` 中 23 段见证表明再跳过 `p_{q+1}` 立即失效，故 `p_{q+1}` 为精确最紧起点）。

## 二、T3：两层止损的嵌套刻画与安全修正定理
1. **第 0 层失效而第 1 层成立的必要条件**（`tenor_l0_fail_l1_hold_implies_gg1_lt_gg0`）：
   当 `q₁ ≤ j₀` 时，「第 0 层保护失效（触及 `GG₀`）而第 1 层保护仍成立（从 `q₁` 起严格高于 `GG₁`）」
   必然蕴含 `GG₁ < GG₀`（价格回撤落入 `(GG₁, GG₀]` 夹层）；
2. **第 1 层失效而第 0 层成立的精确二分**（`tenor_l0_hold_l1_fail_dichotomy`）：
   「第 0 层保护仍成立（从 `j₀` 起严格高于 `GG₀`）而第 1 层保护失效（从 `q₁` 起某段触及 `GG₁`）」
   必然二选一：要么触及点落在 `[q₁, j₀)` 区间内（时间错位），要么 `GG₀ < GG₁`（价位倒挂）；
3. **T3 安全嵌套修正定理**（`zigzag_tenor_no_l1_rewrite_of_l0_hold_and_nested`）：
   当同时满足 `GG₁ ≤ GG₀`（价位正序嵌套）与 `j₀ ≤ q₁`（时间覆盖）时，只要从 `j₀` 起底层价格从未触及
   `GG₀`，第 1 层首切点绝不被改写（两条件缺一不可，分别由 `TenorCases.lean` 中机制一、机制二 23 段反例否证）。
-/

namespace ChanLab.Tower

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open Chan.Proofs.CanonicalTower Chan.Proofs.CenterBasics Chan.Proofs.InterfaceLaws Chan.Proofs.OrderIntervals

universe u

public section

variable {P : Type u} [LinearOrder P]

/-! ## 一、底层段转粗段与公共前缀保持引理 -/

/-- 若 `Stage.bottom base` 经 `ascend` 粗化出 `up`，则 `localCuts = raw` 且 `up.raw = raw`。 -/
theorem ascend_bottom_info {base : AltSeq P} {dir : CoarseDirPolicy}
    {raw localCuts : List Nat} {up : Stage P}
    (hasc : (Stage.bottom base).ascend dir raw = some (localCuts, up)) :
    up.raw = raw ∧ localCuts = raw ∧
      (∀ m S, up.items[m]? = some S →
        ∃ a b, raw[m]? = some a ∧ raw[m + 1]? = some b ∧
          BlockRule.coarsen base.items a b dir = some S) := by
  have hup_raw : up.raw = raw := by
    unfold Stage.ascend at hasc
    split at hasc
    · cases hasc
    · simp only [Option.bind_eq_bind] at hasc
      cases hmap : ((raw.map (fun j => (Stage.bottom base).raw.idxOf j)).zip
          (raw.map (fun j => (Stage.bottom base).raw.idxOf j)).tail).mapM
          (fun p => BlockRule.coarsen (Stage.bottom base).items p.1 p.2 dir) with
      | none => rw [hmap] at hasc; cases hasc
      | some bs =>
        rw [hmap] at hasc
        simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hasc
        rw [← hasc.2]
  have hlc_eq : localCuts = raw := by
    unfold Stage.ascend at hasc
    split at hasc
    · cases hasc
    · rename_i hcond
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or, not_lt] at hcond
      simp only [Option.bind_eq_bind] at hasc
      cases hmap : ((raw.map (fun j => (Stage.bottom base).raw.idxOf j)).zip
          (raw.map (fun j => (Stage.bottom base).raw.idxOf j)).tail).mapM
          (fun p => BlockRule.coarsen (Stage.bottom base).items p.1 p.2 dir) with
      | none => rw [hmap] at hasc; cases hasc
      | some bs =>
        rw [hmap] at hasc
        simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hasc
        rw [← hasc.1]
        have hall := List.all_eq_true.mp (Bool.eq_true_of_not_eq_false hcond.2)
        have hnd : (Stage.bottom base).raw.Nodup := by
          simpa [Stage.bottom] using List.nodup_range (n := base.items.length + 1)
        conv_rhs => rw [← List.map_id raw]
        apply List.map_congr_left
        intro x hx
        have hmem : x ∈ List.range (base.items.length + 1) := by
          have := hall x hx
          simpa [Stage.bottom] using this
        have hxlt : x < base.items.length + 1 := List.mem_range.mp hmem
        have hget : (List.range (base.items.length + 1))[x]'(by simp [hxlt]) = x := by
          simp
        simpa [Stage.bottom, hget] using hnd.idxOf_getElem x (by simpa [Stage.bottom] using hxlt)
  refine ⟨hup_raw, hlc_eq, ?_⟩
  intro m S hS
  obtain ⟨a, b, ha, hb, hco⟩ := ascend_getElem?_coarsen hasc hS
  rw [hlc_eq] at ha hb
  exact ⟨a, b, ha, hb, hco⟩

/-- 严格递增列表中下标不小于 `j` 处的值不小于下标 `j` 处的值。 -/
theorem pairwise_lt_le_of_le {l : List Nat} (hp : l.Pairwise (· < ·))
    {j t a b : Nat} (hjt : j ≤ t) (ha : l[j]? = some a) (hb : l[t]? = some b) :
    a ≤ b := by
  have hj : j < l.length := (List.getElem?_eq_some_iff.mp ha).1
  have ht : t < l.length := (List.getElem?_eq_some_iff.mp hb).1
  have ha' : l[j]'hj = a := Option.some.inj (by rw [← List.getElem?_eq_getElem hj, ha])
  have hb' : l[t]'ht = b := Option.some.inj (by rw [← List.getElem?_eq_getElem ht, hb])
  rcases Nat.lt_or_eq_of_le hjt with hlt | rfl
  · have := hp.rel_get_of_lt (a := ⟨j, hj⟩) (b := ⟨t, ht⟩) hlt
    simp only [List.get_eq_getElem] at this
    rw [ha', hb'] at this
    exact Nat.le_of_lt this
  · rw [← ha', ← hb']

/-- 严格递增列表中下标严格大于 `j` 处的值严格大于下标 `j` 处的值。 -/
theorem pairwise_lt_lt_of_lt {l : List Nat} (hp : l.Pairwise (· < ·))
    {j t a b : Nat} (hjt : j < t) (ha : l[j]? = some a) (hb : l[t]? = some b) :
    a < b := by
  have hj : j < l.length := (List.getElem?_eq_some_iff.mp ha).1
  have ht : t < l.length := (List.getElem?_eq_some_iff.mp hb).1
  have ha' : l[j]'hj = a := Option.some.inj (by rw [← List.getElem?_eq_getElem hj, ha])
  have hb' : l[t]'ht = b := Option.some.inj (by rw [← List.getElem?_eq_getElem ht, hb])
  have := hp.rel_get_of_lt (a := ⟨j, hj⟩) (b := ⟨t, ht⟩) hjt
  simp only [List.get_eq_getElem] at this
  simpa [ha', hb'] using this

/-! ## 二、T2 一般段列前缀版（直接套 `structural_stop_up_head` / `down_head`） -/

/-- **T2 定理一（向上一般段列前缀版）**：
设底层 `ys : AltSeq P` 经 `Stage.ascend` 由严格递增切点表 `rawY` 粗化出 `upY`，
`upF` 是 `upY` 的前缀（`upF.items <+: upY.items ∧ upF.raw <+: upY.raw`，例如由已确认或已冻结第 0 层前缀粗化）。
若在 `upF` 上第 1 层（或任意层深 `k`）首块尾为 `j₁`（`winners R k upF.items past i = [j₁]`），
首成核于 `seed₁`、`z1 = Center.window? upF.items seed₁ j₁`、`upF.raw[j₁]? = some q`，
且 `ys` 从底层下标 `q` 起全部底层段严格高于 `GG₁ = z1.zZone.hull.hi`，则：
`winners R k upY.items past i = [j₁]`、`(walkRow R k upY.items past i).head? = some j₁`
且 `upY.raw[j₁]? = some q`。 -/
theorem layer1_structural_stop_up_base_segs {ys : AltSeq P} {dir : CoarseDirPolicy}
    {rawY lcY : List Nat} {upF upY : Stage P}
    (hascY : (Stage.bottom ys).ascend dir rawY = some (lcY, upY))
    (hrawY_sorted : rawY.Pairwise (· < ·))
    (hpre_items : upF.items <+: upY.items) (hpre_raw : upF.raw <+: upY.raw)
    {k i seed1 j1 q : Nat} {past : List Nat} {z1 : Center P}
    (hx : winners (carryNineRule CarryNineParams.default) k upF.items past i = [j1])
    (hseed : firstSeedFrom upF.items i = some seed1)
    (hw : Center.window? upF.items seed1 j1 = some z1)
    (hq : upF.raw[j1]? = some q)
    (hguard : ∀ idx, q ≤ idx → ∀ s, ys.items[idx]? = some s → z1.zZone.hull.hi < s.range.lo) :
    winners (carryNineRule CarryNineParams.default) k upY.items past i = [j1] ∧
      (walkRow (carryNineRule CarryNineParams.default) k upY.items past i).head? = some j1 ∧
      upY.raw[j1]? = some q := by
  obtain ⟨hupY_raw, _, hcoY⟩ := ascend_bottom_info hascY
  have hj1_lt_rawF : j1 < upF.raw.length := (List.getElem?_eq_some_iff.mp hq).1
  have hqY : upY.raw[j1]? = some q := by
    rw [← getElem?_of_prefix hpre_raw hj1_lt_rawF, hq]
  have hq_rawY : rawY[j1]? = some q := by rwa [← hupY_raw]
  have hup_guard : ∀ t, j1 ≤ t → ∀ S, upY.items[t]? = some S → z1.zZone.hull.hi < S.range.lo := by
    intro t ht S hS
    obtain ⟨a, b, ha, _, hco⟩ := hcoY t S hS
    have hqa : q ≤ a := pairwise_lt_le_of_le hrawY_sorted ht hq_rawY ha
    exact coarsen_lo_gt_of_all_lo_gt hco (fun idx hia _ seg hget => hguard idx (le_trans hqa hia) seg hget)
  have hwinY := structural_stop_up_winners hpre_items hx hseed hw hup_guard
  exact ⟨hwinY, walkRow_head?_of_winners hwinY, hqY⟩

/-- **T2 定理一（向下对偶版）**：
与上同前提，若 `ys` 从底层下标 `q` 起全部底层段严格低于 `DD₁ = z1.zZone.hull.lo`，则：
`winners R k upY.items past i = [j₁]`、`(walkRow R k upY.items past i).head? = some j₁`
且 `upY.raw[j₁]? = some q`。 -/
theorem layer1_structural_stop_down_base_segs {ys : AltSeq P} {dir : CoarseDirPolicy}
    {rawY lcY : List Nat} {upF upY : Stage P}
    (hascY : (Stage.bottom ys).ascend dir rawY = some (lcY, upY))
    (hrawY_sorted : rawY.Pairwise (· < ·))
    (hpre_items : upF.items <+: upY.items) (hpre_raw : upF.raw <+: upY.raw)
    {k i seed1 j1 q : Nat} {past : List Nat} {z1 : Center P}
    (hx : winners (carryNineRule CarryNineParams.default) k upF.items past i = [j1])
    (hseed : firstSeedFrom upF.items i = some seed1)
    (hw : Center.window? upF.items seed1 j1 = some z1)
    (hq : upF.raw[j1]? = some q)
    (hguard : ∀ idx, q ≤ idx → ∀ s, ys.items[idx]? = some s → s.range.hi < z1.zZone.hull.lo) :
    winners (carryNineRule CarryNineParams.default) k upY.items past i = [j1] ∧
      (walkRow (carryNineRule CarryNineParams.default) k upY.items past i).head? = some j1 ∧
      upY.raw[j1]? = some q := by
  obtain ⟨hupY_raw, _, hcoY⟩ := ascend_bottom_info hascY
  have hj1_lt_rawF : j1 < upF.raw.length := (List.getElem?_eq_some_iff.mp hq).1
  have hqY : upY.raw[j1]? = some q := by
    rw [← getElem?_of_prefix hpre_raw hj1_lt_rawF, hq]
  have hq_rawY : rawY[j1]? = some q := by rwa [← hupY_raw]
  have hup_guard : ∀ t, j1 ≤ t → ∀ S, upY.items[t]? = some S → S.range.hi < z1.zZone.hull.lo := by
    intro t ht S hS
    obtain ⟨a, b, ha, _, hco⟩ := hcoY t S hS
    have hqa : q ≤ a := pairwise_lt_le_of_le hrawY_sorted ht hq_rawY ha
    exact coarsen_hi_lt_of_all_hi_lt hco (fun idx hia _ seg hget => hguard idx (le_trans hqa hia) seg hget)
  have hwinY := structural_stop_down_winners hpre_items hx hseed hw hup_guard
  exact ⟨hwinY, walkRow_head?_of_winners hwinY, hqY⟩

/-! ## 三、共同前缀 `take j₁` 保持引理（无需第 `j₁` 块冻结） -/

/-- 辅助引理：若 `xs.take m = ys.take m`、`firstSeedFrom (xs.take m) i = some seed` 且
`t < m`、`t < seed + 9`，则 `xs` 与 `ys` 上关于 `t` 的 `carryClass` 相等。 -/
theorem carryClass_eq_of_take_eq_lt {xs ys : List (Seg P)} {m i seed t : Nat}
    (htake : xs.take m = ys.take m) (hm_x : m ≤ xs.length) (hm_y : m ≤ ys.length)
    (hseed : firstSeedFrom (xs.take m) i = some seed)
    (ht : t < m) (ht9 : t < seed + 9) {past : List Nat} :
    carryClass CarryNineParams.default xs past i t =
      carryClass CarryNineParams.default ys past i t := by
  have hpx : xs.take m <+: xs := List.take_prefix m xs
  have hpy : ys.take m <+: ys := List.take_prefix m ys
  have hlen_m : (xs.take m).length = m := by simp [List.length_take, hm_x]
  have hlen_my : (ys.take m).length = m := by simp [List.length_take, hm_y]
  have hseed_y : firstSeedFrom (ys.take m) i = some seed := by rwa [← htake]
  have h1 := carryClass_le_prefix hpx hseed (j := t) (by omega) ht9 le_rfl past
  have h2 := carryClass_le_prefix hpy hseed_y (j := t) (by omega) ht9 le_rfl past
  rw [h1, h2, htake]

/-- 辅助引理：若 `u1.take j1 = u2.take j1`、`j1 ≤ u1.length`、`u2[j1]? = some lv2`、
在 `u1` 上 `winners R k u1 past i = [j1]`、`firstSeedFrom u1 i = some seed1`、
`Center.window? u1 seed1 j1 = some z1`、在 `u2` 上 `¬ z1.extendsWith lv2`，且对一切 `t > j1`
均有 `earlyTimingPullback u2 seed1 t = false`，则 `winners R k u2 past i = [j1]`。 -/
theorem winners_preserve_of_same_take_and_no_pullback {u1 u2 : List (Seg P)}
    {k i seed1 j1 : Nat} {past : List Nat} {z1 : Center P} {lv2 : Seg P}
    (htake : u1.take j1 = u2.take j1)
    (hj1_u1 : j1 ≤ u1.length)
    (hx : winners (carryNineRule CarryNineParams.default) k u1 past i = [j1])
    (hseed1 : firstSeedFrom u1 i = some seed1)
    (hw1 : Center.window? u1 seed1 j1 = some z1)
    (hlv2 : u2[j1]? = some lv2)
    (hnot2 : ¬ z1.extendsWith lv2)
    (hnopull : ∀ t, j1 < t → earlyTimingPullback u2 seed1 t = false) :
    winners (carryNineRule CarryNineParams.default) k u2 past i = [j1] := by
  have hwf1 := window?_info hw1
  have hge3 : seed1 + 3 ≤ j1 := hwf1.2.2.1
  have hsi : i ≤ seed1 := (firstSeedFrom_props hseed1).1
  have hj1_lt_u2 : j1 < u2.length := (List.getElem?_eq_some_iff.mp hlv2).1
  have hj1_le_u2 : j1 ≤ u2.length := Nat.le_of_lt hj1_lt_u2
  have hlen_t1 : (u1.take j1).length = j1 := by simp [List.length_take, hj1_u1]
  have hlen_t2 : (u2.take j1).length = j1 := by simp [List.length_take, hj1_le_u2]
  -- 1. `firstSeedFrom` 与 `window?` 在 `u2` 上不变
  have hseed_t1 : firstSeedFrom (u1.take j1) i = some seed1 := by
    have hwin3_u1 : (Center.window? u1 seed1 (seed1 + 3)).isSome = true :=
      (firstSeedFrom_props hseed1).2.2.1
    have hwin3_t1 : (Center.window? (u1.take j1) seed1 (seed1 + 3)).isSome = true := by
      rw [← window?_prefix (List.take_prefix j1 u1) (by omega)]
      exact hwin3_u1
    cases h : firstSeedFrom (u1.take j1) i with
    | none =>
      exfalso
      unfold firstSeedFrom at h
      have hall := List.find?_eq_none.mp h
      have hmem : seed1 ∈ (List.range ((u1.take j1).length - i)).map (i + ·) := by
        simp only [List.mem_map, List.mem_range]
        exact ⟨seed1 - i, by omega, by omega⟩
      have hf := hall seed1 hmem
      simp [hwin3_t1] at hf
    | some s' =>
      have hy := firstSeedFrom_prefix (List.take_prefix j1 u1) h
      rw [hseed1] at hy
      injection hy with hEq
      rw [hEq]
  have hseed2 : firstSeedFrom u2 i = some seed1 := by
    rw [htake] at hseed_t1
    exact firstSeedFrom_prefix (List.take_prefix j1 u2) hseed_t1
  have hw2 : Center.window? u2 seed1 j1 = some z1 := by
    have hwt1 : Center.window? (u1.take j1) seed1 j1 = some z1 := by
      rw [← window?_prefix (List.take_prefix j1 u1) (by omega), hw1]
    rw [htake] at hwt1
    rw [window?_prefix (List.take_prefix j1 u2) (by omega), hwt1]
  -- 2. 先证 `j1 ≤ seed1 + 9`
  obtain ⟨sc1, hm1⟩ := winner_mem _ k u1 hx
  obtain ⟨_, _, hrank1⟩ := mem_ends _ k u1 hm1
  change carryScore CarryNineParams.default u1 past i j1 = some sc1 at hrank1
  have hj1_le9 : j1 ≤ seed1 + 9 := by
    by_contra hgt9
    have hlt : seed1 + 9 < j1 := by omega
    have hcap1 : (Center.window? u1 seed1 (seed1 + 9)).isSome = true := by
      have hex9 : u1.extract seed1 (seed1 + 9) = z1.a :: z1.b :: z1.c :: (z1.more.take 6) := by
        have h1 : u1.extract seed1 (seed1 + 9) = (u1.extract seed1 j1).take 9 := by
          simp only [List.extract, List.take_take, show seed1 + 9 - seed1 = 9 by omega,
            Nat.min_eq_left (by omega : 9 ≤ j1 - seed1)]
        rw [h1, hwf1.2.2.2.2]
        rfl
      unfold Center.window?
      have hle9 : ¬ (seed1 + 9 > u1.length) := by omega
      simp only [hle9, ↓reduceIte, hex9, z1.seed, ↓reduceDIte]
      have hext9 : ∀ s ∈ z1.more.take 6, overlaps ⟨(Center.seedBounds z1.a z1.b z1.c).1,
          (Center.seedBounds z1.a z1.b z1.c).2, z1.seed⟩ s.range :=
        fun s hs => z1.extension s (List.mem_of_mem_take hs)
      rw [dite_eq_left hext9]
      rfl
    unfold carryScore at hrank1
    cases hc : carryClass CarryNineParams.default u1 past i j1 with
    | none => simp [hc] at hrank1
    | some c =>
      unfold carryClass at hc
      rw [carrySeed?_default, hseed1] at hc
      simp only [Option.bind_eq_bind, Option.bind_some] at hc
      have hok : (decide (j1 > u1.length) || decide (j1 < seed1 + 3)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt]
        exact ⟨hj1_u1, hge3⟩
      simp only [hok, Bool.false_eq_true, ↓reduceIte, decide_eq_true (Nat.le_of_lt hlt),
        hcap1, Bool.and_self, bne_iff_ne, ne_eq, Nat.ne_of_gt hlt, not_false_eq_true, ↓reduceIte] at hc
      cases hc
  -- 3. 在 `u1` 上无 `t < j1` 满足 `carryClass = some 1`（否则 `j1` 无法成为 `winners`，或 `j1` 自己就是首个升级块）
  have hno_lt_up1 : ∀ t < j1, carryClass CarryNineParams.default u1 past i t ≠ some 1 := by
    intro t ht hup
    obtain ⟨u, _, hule, hu2, _⟩ := exists_min_upgrade_score_two hup
    have hmem_j : j1 ∈ winners (carryNineRule CarryNineParams.default) k u1 past i := by simp [hx]
    obtain ⟨p, hp, hp_eq⟩ := List.mem_map.mp hmem_j
    have hpref : (carryNineRule CarryNineParams.default).preferred k u1 past i j1 = true := by
      rw [← hp_eq]; exact (List.mem_filter.mp hp).2
    obtain ⟨sc, hsc, _, _, hmax⟩ := pref_info _ hpref
    have ⟨hiu, hulen⟩ := carryNine_contracts CarryNineParams.default k u1 past i u
      (by simp [carryNineRule, hu2])
    have hmem2 : (u, 2) ∈ (carryNineRule CarryNineParams.default).ends k u1 past i :=
      ranked_mem (carryNineRule CarryNineParams.default) hiu hulen hu2
    have h2le := hmax (u, 2) hmem2
    change carryScore CarryNineParams.default u1 past i j1 = some sc at hsc
    rcases carryScore_default_cases hsc with ⟨_, rfl⟩ | ⟨_, hsc_eq⟩
    · omega
    · have hex : (List.range j1).any (fun x => carryClass CarryNineParams.default u1 past i x == some 1) = true :=
        List.any_eq_true.mpr ⟨t, List.mem_range.mpr ht, by simp [hup]⟩
      unfold carryScore at hsc
      cases hc : carryClass CarryNineParams.default u1 past i j1 with
      | none => rw [hc] at hsc; cases hsc
      | some c =>
        rw [hc] at hsc
        rcases c with _ | _ | _
        · cases hsc; omega
        · simp only [hex, ↓reduceIte, Option.some.injEq] at hsc; omega
        · cases hsc
  have hno_lt_up2 : ∀ t < j1, carryClass CarryNineParams.default u2 past i t ≠ some 1 := by
    intro t ht
    rw [← carryClass_eq_of_take_eq_lt htake hj1_u1 hj1_le_u2 hseed_t1 ht (by omega)]
    exact hno_lt_up1 t ht
  -- 4. 证明在 `u2` 上 `j1` 合法，且任何 `t ≠ j1` 都不具有更高或相等的分数
  have hcap_none_gt : ∀ t, j1 < t → Center.window? u2 seed1 t = none :=
    fun t ht => window?_none_of_not_extendsWith hw2 hlv2 hnot2 ht
  -- 对 `t > j1`，`carryClass default u2 past i t = none`
  have hnone_gt : ∀ t, j1 < t → carryClass CarryNineParams.default u2 past i t = none := by
    intro t ht
    unfold carryClass
    rw [carrySeed?_default, hseed2]
    simp only [Option.bind_eq_bind, Option.bind_some]
    split
    · rfl
    · split
      · rename_i hcap
        have hcap_is : (Center.window? u2 seed1 (seed1 + 9)).isSome = true :=
          (Bool.and_eq_true _ _ ▸ hcap).2
        split
        · rfl
        · rename_i hteq
          have ht9 : t = seed1 + 9 := by simpa using hteq
          have hnone9 := hcap_none_gt (seed1 + 9) (by omega)
          simp [hnone9] at hcap_is
      · split
        · rename_i hpull
          have hp : earlyTimingPullback u2 seed1 t = true := (Bool.and_eq_true _ _ ▸ hpull).1
          rw [hnopull t ht] at hp
          cases hp
        · split
          · rfl
          · simp only [CarryNineParams.default]
            rw [hcap_none_gt t ht]
  -- 对 `t < j1`，`carryClass default u2 past i t = none`（无升级且因 `hw2` 更长窗口存在所以不可能在 `t` 处脱核）
  have hnone_lt : ∀ t < j1, carryClass CarryNineParams.default u2 past i t = none := by
    intro t ht
    cases hc : carryClass CarryNineParams.default u2 past i t with
    | none => rfl
    | some c =>
      exfalso
      have hc1 : carryClass CarryNineParams.default u1 past i t = some c := by
        rw [carryClass_eq_of_take_eq_lt htake hj1_u1 hj1_le_u2 hseed_t1 ht (by omega)]; exact hc
      have hne1 : c ≠ 1 := fun h1 => hno_lt_up2 t ht (by rw [hc, h1])
      -- `c` 只能为 `0`，而 `t < j1 ≤ seed1 + 9` 时 `carryClass = some 0` 要求 `u2[t]` 不延伸前枢，矛盾于 `hw2`
      unfold carryClass at hc
      rw [carrySeed?_default, hseed2] at hc
      simp only [Option.bind_eq_bind, Option.bind_some] at hc
      split at hc
      · cases hc
      · split at hc
        · rename_i hcap
          have h9le : seed1 + 9 ≤ t := of_decide_eq_true (Bool.and_eq_true _ _ ▸ hcap).1
          omega
        · split at hc
          · injection hc with hc_eq; exact hne1 hc_eq.symm
          · split at hc
            · cases hc
            · simp only [CarryNineParams.default] at hc
              cases hwt : Center.window? u2 seed1 t with
              | none => simp [hwt] at hc
              | some zt =>
                cases hlvt : u2[t]? with
                | none => simp [hwt, hlvt] at hc
                | some lvt =>
                  simp only [hwt, hlvt] at hc
                  split at hc
                  · rename_i hnot_t
                    have hnot_t' : ¬ zt.extendsWith lvt := of_decide_eq_true hnot_t
                    have hnone_j := window?_none_of_not_extendsWith hwt hlvt hnot_t' ht
                    rw [hw2] at hnone_j
                    cases hnone_j
                  · cases hc
  -- 5. 证明在 `u2` 上 `carryClass default u2 past i j1` 非空（故 `ends` 恰只有一个元素 `j1`！）
  have hj1_class2 : (carryClass CarryNineParams.default u2 past i j1).isSome = true := by
    unfold carryClass
    rw [carrySeed?_default, hseed2]
    simp only [Option.bind_eq_bind, Option.bind_some]
    have hok : (decide (j1 > u2.length) || decide (j1 < seed1 + 3)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt]
      exact ⟨hj1_le_u2, hge3⟩
    simp only [hok, Bool.false_eq_true, ↓reduceIte]
    by_cases hj9 : j1 = seed1 + 9
    · have hcap_is : (Center.window? u2 seed1 (seed1 + 9)).isSome = true := by
        rw [← hj9, hw2]; rfl
      simp [hj9, hcap_is, CarryNineParams.default]
      split <;> rfl
    · have hlt9 : j1 < seed1 + 9 := by omega
      have hcap_f : (decide (seed1 + 9 ≤ j1) && (Center.window? u2 seed1 (seed1 + 9)).isSome) = false := by
        simp [Nat.not_le_of_lt hlt9]
      simp only [hcap_f, Bool.false_eq_true, ↓reduceIte]
      split
      · rfl
      · have hnot_le9 : ¬ (seed1 + 9 ≤ j1) := by omega
        simp [hnot_le9, CarryNineParams.default, hw2, hlv2, hnot2]
  obtain ⟨c2, hc2⟩ := Option.isSome_iff_exists.mp hj1_class2
  have hscore2 : ∃ sc2, carryScore CarryNineParams.default u2 past i j1 = some sc2 := by
    unfold carryScore
    rw [hc2]
    rcases c2 with _ | _ | c2'
    · exact ⟨0, rfl⟩
    · exact ⟨_, rfl⟩
    · exfalso
      -- `carryClass` 只可能返回 `some 0` 或 `some 1`
      unfold carryClass at hc2
      rw [carrySeed?_default, hseed2] at hc2
      simp only [Option.bind_eq_bind, Option.bind_some] at hc2
      split at hc2
      · cases hc2
      · split at hc2
        · split at hc2
          · cases hc2
          · split at hc2
            · cases hc2
            · split at hc2 <;> cases hc2
        · split at hc2
          · cases hc2
          · split at hc2
            · cases hc2
            · simp only [CarryNineParams.default] at hc2
              cases hw_c : Center.window? u2 seed1 j1 with
              | none => simp [hw_c] at hc2
              | some _ =>
                cases hl_c : u2[j1]? with
                | none => simp [hw_c, hl_c] at hc2
                | some _ =>
                  simp only [hw_c, hl_c] at hc2
                  split at hc2 <;> cases hc2
  obtain ⟨sc2, hsc2⟩ := hscore2
  have hmem_j2 : (j1, sc2) ∈ (carryNineRule CarryNineParams.default).ends k u2 past i :=
    ranked_mem (carryNineRule CarryNineParams.default) (by omega) hj1_le_u2 hsc2
  have hne2 : (carryNineRule CarryNineParams.default).ends k u2 past i ≠ [] :=
    List.ne_nil_of_mem hmem_j2
  have hlen_w2 : (winners (carryNineRule CarryNineParams.default) k u2 past i).length = 1 := by
    simpa [winners] using carry_det k u2 past i hne2
  obtain ⟨j', hj'⟩ := List.length_eq_one_iff.mp hlen_w2
  obtain ⟨sc', hm'⟩ := winner_mem _ k u2 hj'
  obtain ⟨_, _, hrank'⟩ := mem_ends _ k u2 hm'
  change carryScore CarryNineParams.default u2 past i j' = some sc' at hrank'
  have hj'_eq : j' = j1 := by
    rcases Nat.lt_trichotomy j' j1 with hlt | heq | hgt
    · exfalso
      unfold carryScore at hrank'
      rw [hnone_lt j' hlt] at hrank'
      cases hrank'
    · exact heq
    · exfalso
      unfold carryScore at hrank'
      rw [hnone_gt j' hgt] at hrank'
      cases hrank'
  rw [hj', hj'_eq]

/-! ## 四、T2 `Zigzag` 非末块冻结与底层端点最紧保护定理 -/

/-- 核心桥梁引理：在 `Zigzag` 前缀延长 `xs <+: ys` 上，若第 0 层完整规范行粗化出 `upX`、`upY`，
且 `upX.items[j1]? = some lv1`（第 `j1` 块存在），则：
1. `upX.raw.take (j1 + 1) <+: upY.raw`（从而 `upY.raw[j1]? = upX.raw[j1]?`）；
2. `upX.items.take j1 = upY.items.take j1`（前 `j1` 个粗段逐位相等）；
3. `j1 < upY.items.length`（`upY.items[j1]` 必然存在）。 -/
theorem zigzag_layer1_take_eq_of_getElem? {xs ys : Zigzag P}
    (hpre : xs.toAltSeq.items <+: ys.toAltSeq.items)
    {dir : CoarseDirPolicy} {lcX lcY : List Nat} {upX upY : Stage P} {j1 : Nat} {lv1 : Seg P}
    (hascX : (Stage.bottom xs.toAltSeq).ascend dir
      (0 :: walkRow (carryNineRule CarryNineParams.default) 0 xs.toAltSeq.items [] 0) = some (lcX, upX))
    (hascY : (Stage.bottom ys.toAltSeq).ascend dir
      (0 :: walkRow (carryNineRule CarryNineParams.default) 0 ys.toAltSeq.items [] 0) = some (lcY, upY))
    (hlv1 : upX.items[j1]? = some lv1) :
    upX.raw.take (j1 + 1) <+: upY.raw ∧
      upX.items.take j1 = upY.items.take j1 ∧
      j1 < upY.items.length := by
  set rowX := walkRow (carryNineRule CarryNineParams.default) 0 xs.toAltSeq.items [] 0
  set rowY := walkRow (carryNineRule CarryNineParams.default) 0 ys.toAltSeq.items [] 0
  obtain ⟨hupX_raw, hlcX_eq, hcoX⟩ := ascend_bottom_info hascX
  obtain ⟨hupY_raw, hlcY_eq, hcoY⟩ := ascend_bottom_info hascY
  have hlen_upX : upX.items.length = rowX.length := by
    have h1 := ascend_info (Stage.bottom xs.toAltSeq) (0 :: rowX) lcX upX hascX
    have h2 : lcX.length = (0 :: rowX).length := by rw [hlcX_eq]
    have h3 : upX.items.length = (lcX.zip lcX.tail).length := by
      unfold Stage.ascend at hascX
      split at hascX
      · cases hascX
      · simp only [Option.bind_eq_bind] at hascX
        cases hmap : (((0 :: rowX).map (fun j => (Stage.bottom xs.toAltSeq).raw.idxOf j)).zip
            ((0 :: rowX).map (fun j => (Stage.bottom xs.toAltSeq).raw.idxOf j)).tail).mapM
            (fun p => BlockRule.coarsen (Stage.bottom xs.toAltSeq).items p.1 p.2 dir) with
        | none => rw [hmap] at hascX; cases hascX
        | some bs =>
          rw [hmap] at hascX
          simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hascX
          have hbs : upX.items = bs := by rw [← hascX.2]
          have hlc : lcX = (0 :: rowX).map (fun j => (Stage.bottom xs.toAltSeq).raw.idxOf j) :=
            hascX.1.symm
          rw [hbs, hlc]
          -- length from mapM
          clear h1 h2 hascX hbs hlc hupX_raw hlcX_eq hcoX
          generalize ((0 :: rowX).map (fun j => (Stage.bottom xs.toAltSeq).raw.idxOf j)).zip
            ((0 :: rowX).map (fun j => (Stage.bottom xs.toAltSeq).raw.idxOf j)).tail = l at hmap
          induction l generalizing bs with
          | nil => cases hmap; rfl
          | cons hd tl ih =>
            simp only [List.mapM_cons, bind_pure_comp] at hmap
            cases hf : BlockRule.coarsen (Stage.bottom xs.toAltSeq).items hd.1 hd.2 dir with
            | none => rw [hf] at hmap; cases hmap
            | some b0 =>
              rw [hf] at hmap
              cases htl : tl.mapM (fun p => BlockRule.coarsen (Stage.bottom xs.toAltSeq).items p.1 p.2 dir) with
              | none => rw [htl] at hmap; cases hmap
              | some bt =>
                rw [htl] at hmap
                cases hmap
                simp [ih bt htl]
    rw [h3, List.length_zip, List.length_tail, h2]
    simp
  have hlen_upY : upY.items.length = rowY.length := by
    have h2 : lcY.length = (0 :: rowY).length := by rw [hlcY_eq]
    have h3 : upY.items.length = (lcY.zip lcY.tail).length := by
      unfold Stage.ascend at hascY
      split at hascY
      · cases hascY
      · simp only [Option.bind_eq_bind] at hascY
        cases hmap : (((0 :: rowY).map (fun j => (Stage.bottom ys.toAltSeq).raw.idxOf j)).zip
            ((0 :: rowY).map (fun j => (Stage.bottom ys.toAltSeq).raw.idxOf j)).tail).mapM
            (fun p => BlockRule.coarsen (Stage.bottom ys.toAltSeq).items p.1 p.2 dir) with
        | none => rw [hmap] at hascY; cases hascY
        | some bs =>
          rw [hmap] at hascY
          simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hascY
          have hbs : upY.items = bs := by rw [← hascY.2]
          have hlc : lcY = (0 :: rowY).map (fun j => (Stage.bottom ys.toAltSeq).raw.idxOf j) :=
            hascY.1.symm
          rw [hbs, hlc]
          clear h2 hascY hbs hlc hupY_raw hlcY_eq hcoY
          generalize ((0 :: rowY).map (fun j => (Stage.bottom ys.toAltSeq).raw.idxOf j)).zip
            ((0 :: rowY).map (fun j => (Stage.bottom ys.toAltSeq).raw.idxOf j)).tail = l at hmap
          induction l generalizing bs with
          | nil => cases hmap; rfl
          | cons hd tl ih =>
            simp only [List.mapM_cons, bind_pure_comp] at hmap
            cases hf : BlockRule.coarsen (Stage.bottom ys.toAltSeq).items hd.1 hd.2 dir with
            | none => rw [hf] at hmap; cases hmap
            | some b0 =>
              rw [hf] at hmap
              cases htl : tl.mapM (fun p => BlockRule.coarsen (Stage.bottom ys.toAltSeq).items p.1 p.2 dir) with
              | none => rw [htl] at hmap; cases hmap
              | some bt =>
                rw [htl] at hmap
                cases hmap
                simp [ih bt htl]
    rw [h3, List.length_zip, List.length_tail, h2]
    simp
  have hj1_lt_rowX : j1 < rowX.length := by
    rw [← hlen_upX]
    exact (List.getElem?_eq_some_iff.mp hlv1).1
  -- 非末块冻结定理：`rowX.dropLast <+: rowY`
  have hdl : rowX.dropLast <+: rowY := walkRow_dropLast_prefix_zigzag hpre 0 [] 0
  have htake_j1_pre : rowX.take j1 <+: rowY := by
    have h1 : rowX.take j1 <+: rowX.dropLast := by
      rw [List.dropLast_eq_take]
      have hle : j1 ≤ rowX.length - 1 := by omega
      have hmin : min j1 (rowX.length - 1) = j1 := Nat.min_eq_left hle
      rw [← hmin, ← List.take_take]
      exact List.take_prefix j1 (rowX.take (rowX.length - 1))
    exact List.IsPrefix.trans h1 hdl
  -- 证明 `j1 < rowY.length`（由 `walkRow_prefix_or_firstDiff_lt`）
  have hj1_lt_rowY : j1 < rowY.length := by
    have hdisj := walkRow_prefix_or_firstDiff_lt (k := 0) (past := []) (i := 0) hpre
    change rowX <+: rowY ∨ _ at hdisj
    rcases hdisj with hpf | ⟨m, a, b, _, hgetX, hgetY, hab, _⟩
    · have hle := hpf.length_le
      omega
    · have hm_lt_rowY : m < rowY.length := (List.getElem?_eq_some_iff.mp hgetY).1
      by_cases hm_lt_dl : m < rowX.dropLast.length
      · exfalso
        have h1 : rowX.dropLast[m]? = rowX[m]? := by
          rw [List.dropLast_eq_take, List.getElem?_take_of_lt (by simpa [List.length_dropLast] using hm_lt_dl)]
        have h2 : rowX.dropLast[m]? = rowY[m]? := getElem?_of_prefix hdl hm_lt_dl
        have h3 : rowX[m]? = rowY[m]? := h1.symm.trans h2
        rw [hgetX, hgetY] at h3
        have hab_eq : a = b := Option.some.inj h3
        omega
      · simp [List.length_dropLast] at hm_lt_dl
        omega
  -- 1. `upX.raw.take (j1 + 1) <+: upY.raw`
  have hraw_pre : upX.raw.take (j1 + 1) <+: upY.raw := by
    rw [hupX_raw, hupY_raw]
    simp only [List.take_succ_cons]
    exact List.cons_prefix_cons.mpr ⟨rfl, htake_j1_pre⟩
  -- 2. `upX.items.take j1 = upY.items.take j1`
  have hitems_take : upX.items.take j1 = upY.items.take j1 := by
    apply List.ext_getElem
    · simp [List.length_take, hlen_upX, hlen_upY]; omega
    · intro m hm1 hm2
      simp only [List.length_take, hlen_upX] at hm1
      have hm_lt_j1 : m < j1 := by omega
      have hm_lt_X : m < upX.items.length := by omega
      have hm_lt_Y : m < upY.items.length := by omega
      rw [List.getElem_take, List.getElem_take]
      have hSX : upX.items[m]? = some (upX.items[m]'hm_lt_X) := List.getElem?_eq_getElem hm_lt_X
      have hSY : upY.items[m]? = some (upY.items[m]'hm_lt_Y) := List.getElem?_eq_getElem hm_lt_Y
      obtain ⟨ax, bx, hax, hbx, hcox⟩ := hcoX m _ hSX
      obtain ⟨ay, by_, hay, hby, hcoy⟩ := hcoY m _ hSY
      have hax_eq : ax = ay := by
        have h1 : (upX.raw.take (j1 + 1))[m]? = some ax := by
          rw [List.getElem?_take_of_lt (by omega), hupX_raw, hax]
        have h2 := getElem?_of_prefix hraw_pre (i := m) (by
          simp [List.length_take, hupX_raw]; omega)
        rw [h1, hupY_raw, hay] at h2
        exact Option.some.inj h2
      have hbx_eq : bx = by_ := by
        have h1 : (upX.raw.take (j1 + 1))[m + 1]? = some bx := by
          rw [List.getElem?_take_of_lt (by omega), hupX_raw, hbx]
        have h2 := getElem?_of_prefix hraw_pre (i := m + 1) (by
          simp [List.length_take, hupX_raw]; omega)
        rw [h1, hupY_raw, hby] at h2
        exact Option.some.inj h2
      subst hax_eq; subst hbx_eq
      have hbx_le : bx ≤ xs.toAltSeq.items.length := by
        have hgeo := walkRow_geometry carry_det 0 xs.toAltSeq.items dir (past := []) (Nat.zero_le _)
        exact hgeo.2 bx (List.mem_of_getElem? hbx)
      have hco_eq := coarsen_of_prefix hpre dir (i := ax) (j := bx) hbx_le
      rw [hco_eq, hcoy] at hcox
      exact (Option.some.inj hcox).symm
  exact ⟨hraw_pre, hitems_take, by rw [hlen_upY]; exact hj1_lt_rowY⟩

/-- **T2 定理二（`Zigzag` 无需冻结第 `j₁` 块的底层段版）**：
在 `xs ys : Zigzag P`（`xs.toAltSeq.items <+: ys.toAltSeq.items`）上，分别由第 0 层完整规范行粗化出
`upX` 与 `upY`。若在 `upX` 上 `(walkRow R 1 upX.items [] 0).head? = some j₁`、
`firstSeedFrom upX.items 0 = some seed₁`、`Center.window? upX.items seed₁ j₁ = some z1`、
`upX.items[j₁]? = some lv1`（第 `j₁` 块存在，无需第 `j₁` 块冻结）、`upX.raw[j₁]? = some q`，
且 `ys` 从底层下标 `q` 起全部底层段严格高于 `GG₁ = z1.zZone.hull.hi`，则：
`(walkRow R 1 upY.items [] 0).head? = some j₁` 且 `upY.raw[j₁]? = some q`。 -/
theorem zigzag_layer1_structural_stop_up_base_segs {xs ys : Zigzag P}
    (hpre : xs.toAltSeq.items <+: ys.toAltSeq.items)
    {dir : CoarseDirPolicy} {lcX lcY : List Nat} {upX upY : Stage P}
    (hascX : (Stage.bottom xs.toAltSeq).ascend dir
      (0 :: walkRow (carryNineRule CarryNineParams.default) 0 xs.toAltSeq.items [] 0) = some (lcX, upX))
    (hascY : (Stage.bottom ys.toAltSeq).ascend dir
      (0 :: walkRow (carryNineRule CarryNineParams.default) 0 ys.toAltSeq.items [] 0) = some (lcY, upY))
    {seed1 j1 q : Nat} {z1 : Center P} {lv1 : Seg P}
    (hx : (walkRow (carryNineRule CarryNineParams.default) 1 upX.items [] 0).head? = some j1)
    (hseed : firstSeedFrom upX.items 0 = some seed1)
    (hw : Center.window? upX.items seed1 j1 = some z1)
    (hlv1 : upX.items[j1]? = some lv1)
    (hq : upX.raw[j1]? = some q)
    (hguard : ∀ idx, q ≤ idx → ∀ s, ys.toAltSeq.items[idx]? = some s → z1.zZone.hull.hi < s.range.lo) :
    (walkRow (carryNineRule CarryNineParams.default) 1 upY.items [] 0).head? = some j1 ∧
      upY.raw[j1]? = some q := by
  have hwx := winners_of_walkRow_head?_some hx
  obtain ⟨hraw_pre, htake, hj1_lt_Y⟩ := zigzag_layer1_take_eq_of_getElem? hpre hascX hascY hlv1
  obtain ⟨hupX_raw, _, _⟩ := ascend_bottom_info hascX
  obtain ⟨hupY_raw, _, hcoY⟩ := ascend_bottom_info hascY
  have hqY : upY.raw[j1]? = some q := by
    have h1 : (upX.raw.take (j1 + 1))[j1]? = some q := by
      rw [List.getElem?_take_of_lt (by omega), hq]
    have hj1_lt_rawX : j1 < upX.raw.length := (List.getElem?_eq_some_iff.mp hq).1
    have h2 := getElem?_of_prefix hraw_pre (i := j1) (by simp [List.length_take]; omega)
    rw [h1] at h2
    exact h2.symm
  have hq_rawY : (0 :: walkRow (carryNineRule CarryNineParams.default) 0 ys.toAltSeq.items [] 0)[j1]? = some q := by
    rwa [← hupY_raw]
  have hgeoY := walkRow_geometry carry_det 0 ys.toAltSeq.items dir (past := []) (Nat.zero_le _)
  have hrawY_sorted : (0 :: walkRow (carryNineRule CarryNineParams.default) 0 ys.toAltSeq.items [] 0).Pairwise (· < ·) :=
    List.isChain_iff_pairwise.mp hgeoY.1
  -- 所有 `t ≥ j1` 的 `upY.items[t]` 都严格高于 `GG₁`
  have hupY_gt : ∀ t, j1 ≤ t → ∀ S, upY.items[t]? = some S → z1.zZone.hull.hi < S.range.lo := by
    intro t ht S hS
    obtain ⟨a, b, ha, _, hco⟩ := hcoY t S hS
    have hqa : q ≤ a := pairwise_lt_le_of_le hrawY_sorted ht hq_rawY ha
    exact coarsen_lo_gt_of_all_lo_gt hco (fun idx hia _ seg hget => hguard idx (le_trans hqa hia) seg hget)
  let lv2 := upY.items[j1]'hj1_lt_Y
  have hlv2 : upY.items[j1]? = some lv2 := List.getElem?_eq_getElem hj1_lt_Y
  have hlv2_gt : z1.zZone.hull.hi < lv2.range.lo := hupY_gt j1 le_rfl lv2 hlv2
  have hcore_le_gg : z1.core.hi ≤ z1.zZone.hull.hi := (zZone_hull_contains_core z1).2
  have hnot2 : ¬ z1.extendsWith lv2 := by
    rw [not_extendsWith_iff_leaves]
    exact Or.inl (lt_of_le_of_lt hcore_le_gg hlv2_gt)
  have hj1_le_X : j1 ≤ upX.items.length := Nat.le_of_lt (List.getElem?_eq_some_iff.mp hlv1).1
  have hzy2 : Center.window? upY.items seed1 j1 = some z1 := by
    have hwt1 : Center.window? (upX.items.take j1) seed1 j1 = some z1 := by
      rw [← window?_prefix (List.take_prefix j1 upX.items) (by simp [List.length_take, hj1_le_X]), hw]
    rw [htake] at hwt1
    rw [window?_prefix (List.take_prefix j1 upY.items) (by simp [List.length_take]; omega), hwt1]
  have hnopull : ∀ t, j1 < t → earlyTimingPullback upY.items seed1 t = false :=
    fun t _ => earlyTimingPullback_false_of_above_GG hzy2 hlv2 hnot2
      (fun idx hge _ S hS => hupY_gt idx hge S hS)
  have hwinY := winners_preserve_of_same_take_and_no_pullback htake hj1_le_X hwx hseed hw hlv2 hnot2 hnopull
  exact ⟨walkRow_head?_of_winners hwinY, hqY⟩

/-- **T2 定理三（`Zigzag` 最紧底层端点版：只需从 `ys[q].zigEnd` 即端点 `p_{q+1}` 起严格高于 `GG₁`）**：
在定理二的同一前提下，取粗化方向策略为 `CoarseDirPolicy.firstSegment` 且第 1 层向上离开（`z1.leavesUp lv1`），
则甚至无需约束 `p_q`（第 `q` 段起点）：只要从第 `q` 段起所有底层段的终点 `s.zigEnd`
（即底层端点 `p_{q+1}, p_{q+2}, ...`）均严格高于 `GG₁ = z1.zZone.hull.hi`，
就有 `(walkRow R 1 upY.items [] 0).head? = some j₁` 且 `upY.raw[j₁]? = some q`。 -/
theorem zigzag_layer1_structural_stop_up_endpoints {xs ys : Zigzag P}
    (hpre : xs.toAltSeq.items <+: ys.toAltSeq.items)
    {lcX lcY : List Nat} {upX upY : Stage P}
    (hascX : (Stage.bottom xs.toAltSeq).ascend .firstSegment
      (0 :: walkRow (carryNineRule CarryNineParams.default) 0 xs.toAltSeq.items [] 0) = some (lcX, upX))
    (hascY : (Stage.bottom ys.toAltSeq).ascend .firstSegment
      (0 :: walkRow (carryNineRule CarryNineParams.default) 0 ys.toAltSeq.items [] 0) = some (lcY, upY))
    {seed1 j1 q : Nat} {z1 : Center P} {lv1 : Seg P}
    (hx : (walkRow (carryNineRule CarryNineParams.default) 1 upX.items [] 0).head? = some j1)
    (hseed : firstSeedFrom upX.items 0 = some seed1)
    (hw : Center.window? upX.items seed1 j1 = some z1)
    (hlv1 : upX.items[j1]? = some lv1)
    (hup : z1.leavesUp lv1)
    (hq : upX.raw[j1]? = some q)
    (hend : ∀ t, q ≤ t → ∀ s, ys.toAltSeq.items[t]? = some s → z1.zZone.hull.hi < s.zigEnd) :
    (walkRow (carryNineRule CarryNineParams.default) 1 upY.items [] 0).head? = some j1 ∧
      upY.raw[j1]? = some q := by
  -- 辅助事实：在 `Zigzag` 上，由 `hend` 直接推出对所有 `idx ≥ q + 1` 的段都有 `GG₁ < ys[idx].range.lo`
  have hseg_gt_after : ∀ idx, q + 1 ≤ idx → ∀ s, ys.toAltSeq.items[idx]? = some s →
      z1.zZone.hull.hi < s.range.lo := by
    intro idx hidx s hget
    have hidx_lt : idx < ys.toAltSeq.items.length := (List.getElem?_eq_some_iff.mp hget).1
    have hpred_lt : idx - 1 < ys.toAltSeq.items.length := by omega
    let sPred := ys.toAltSeq.items[idx - 1]'hpred_lt
    have hpred_get : ys.toAltSeq.items[idx - 1]? = some sPred := List.getElem?_eq_getElem hpred_lt
    have hs_eq : ys.toAltSeq.items[idx]'hidx_lt = s := by
      rw [List.getElem?_eq_getElem hidx_lt] at hget; exact Option.some.inj hget
    have hja := zigzag_joinedAltPair ys (i := idx - 1) (by omega)
    have hjoin : sPred.zigEnd = s.zigStart := by
      simpa only [show idx - 1 + 1 = idx by omega, hs_eq] using hja.2
    have hstart_gt : z1.zZone.hull.hi < s.zigStart := by
      rw [← hjoin]; exact hend (idx - 1) (by omega) sPred hpred_get
    have hend_gt : z1.zZone.hull.hi < s.zigEnd := hend idx (by omega) s hget
    cases hd : s.dir with
    | up => simpa [Seg.zigStart, hd] using hstart_gt
    | down => simpa [Seg.zigEnd, hd] using hend_gt
  -- 取得第 `q` 条底层段 `sq`
  obtain ⟨hupX_raw, _, hcoX⟩ := ascend_bottom_info hascX
  obtain ⟨aX, bX, haX, hbX, hco_lv1⟩ := hcoX j1 lv1 hlv1
  have haX_eq : aX = q := by
    rw [hupX_raw] at hq
    rw [hq] at haX
    exact (Option.some.inj haX).symm
  subst aX
  have hq_lt_bX : q < bX ∧ bX ≤ xs.toAltSeq.items.length := by
    unfold BlockRule.coarsen at hco_lv1
    split at hco_lv1
    · assumption
    · cases hco_lv1
  have hq_lt_xs : q < xs.toAltSeq.items.length := by omega
  have hq_lt_ys : q < ys.toAltSeq.items.length := lt_of_lt_of_le hq_lt_xs hpre.length_le
  let sq := ys.toAltSeq.items[q]'hq_lt_ys
  have hsq_y : ys.toAltSeq.items[q]? = some sq := List.getElem?_eq_getElem hq_lt_ys
  have hsq_x : xs.toAltSeq.items[q]? = some sq := by
    rw [getElem?_of_prefix hpre hq_lt_xs, hsq_y]
  -- 按 `sq.dir` 分两类讨论
  cases hdir_q : sq.dir with
  | down =>
    -- 情形 A：`sq.dir = .down`，则 `sq.range.lo = sq.zigEnd > GG₁`，所有从 `q` 起的段都 `> GG₁`
    apply zigzag_layer1_structural_stop_up_base_segs hpre hascX hascY hx hseed hw hlv1 hq
    intro idx hidx s hget
    rcases Nat.lt_or_eq_of_le hidx with hgt | rfl
    · exact hseg_gt_after idx hgt s hget
    · rw [hsq_y] at hget; injection hget with hseq; subst hseq
      have hgt_end := hend q le_rfl sq hsq_y
      simpa [Seg.zigEnd, hdir_q] using hgt_end
  | up =>
    -- 情形 B：`sq.dir = .up`，则 `lv2.dir = .up`，故 `k = j1 - 1` 不可能成第三类事件，
    -- 任何第三类离开只能落在 `k = j1`，后枢从 `j1 + 1` 起全严格高于 `GG₁`，仍不可能扩张改写！
    have hwx := winners_of_walkRow_head?_some hx
    obtain ⟨hraw_pre, htake, hj1_lt_Y⟩ := zigzag_layer1_take_eq_of_getElem? hpre hascX hascY hlv1
    obtain ⟨hupY_raw, _, hcoY⟩ := ascend_bottom_info hascY
    have hqY : upY.raw[j1]? = some q := by
      have h1 : (upX.raw.take (j1 + 1))[j1]? = some q := by
        rw [List.getElem?_take_of_lt (by omega), hq]
      have hj1_lt_rawX : j1 < upX.raw.length := (List.getElem?_eq_some_iff.mp hq).1
      have h2 := getElem?_of_prefix hraw_pre (i := j1) (by simp [List.length_take]; omega)
      rw [h1] at h2
      exact h2.symm
    have hq_rawY : (0 :: walkRow (carryNineRule CarryNineParams.default) 0 ys.toAltSeq.items [] 0)[j1]? = some q := by
      rwa [← hupY_raw]
    have hgeoY := walkRow_geometry carry_det 0 ys.toAltSeq.items .firstSegment (past := []) (Nat.zero_le _)
    have hrawY_sorted : (0 :: walkRow (carryNineRule CarryNineParams.default) 0 ys.toAltSeq.items [] 0).Pairwise (· < ·) :=
      List.isChain_iff_pairwise.mp hgeoY.1
    let lv2 := upY.items[j1]'hj1_lt_Y
    have hlv2 : upY.items[j1]? = some lv2 := List.getElem?_eq_getElem hj1_lt_Y
    obtain ⟨aY, bY, haY, hbY, hco_lv2⟩ := hcoY j1 lv2 hlv2
    have haY_eq : aY = q := by
      rw [hq_rawY] at haY
      exact (Option.some.inj haY).symm
    subst aY
    -- `sq` 在 `lv1` 内，故 `z1.core.hi < lv1.range.lo ≤ sq.range.lo`
    have hlv1_sub_sq : lv1.range.contains sq.range :=
      coarsen_contains_getElem? hco_lv1 le_rfl hq_lt_bX.1 hsq_x
    have hsq_gt_core : z1.core.hi < sq.range.lo := lt_of_lt_of_le hup hlv1_sub_sq.1
    have hcore_le_gg : z1.core.hi ≤ z1.zZone.hull.hi := (zZone_hull_contains_core z1).2
    -- 由此 `lv2` 块内每条底层段都 `> z1.core.hi`，故 `z1.leavesUp lv2`
    have hlv2_leavesUp : z1.leavesUp lv2 := by
      apply coarsen_lo_gt_of_all_lo_gt hco_lv2
      intro idx hq_le _ seg hget
      rcases Nat.lt_or_eq_of_le hq_le with hgt | rfl
      · exact lt_of_le_of_lt hcore_le_gg (hseg_gt_after idx hgt seg hget)
      · rw [hsq_y] at hget; injection hget with hseq; subst hseq
        exact hsq_gt_core
    have hnot2 : ¬ z1.extendsWith lv2 :=
      (not_extendsWith_iff_leaves z1 lv2).mpr (Or.inl hlv2_leavesUp)
    -- `lv2.dir = sq.dir = .up`
    have hlv2_dir : lv2.dir = .up := by
      unfold BlockRule.coarsen at hco_lv2
      split at hco_lv2
      · rename_i hb2
        cases hex : ys.toAltSeq.items.extract q bY with
        | nil => rw [hex] at hco_lv2; cases hco_lv2
        | cons hd tl =>
          rw [hex] at hco_lv2
          injection hco_lv2 with hlv2_eq
          have hhd_eq : hd = sq := by
            have h0 : 0 < (hd :: tl).length := by simp
            have hlen_ex : 0 < ((ys.toAltSeq.items.drop q).take (bY - q)).length := by
              simp [List.length_take, List.length_drop]; omega
            have hget0 : (ys.toAltSeq.items.extract q bY)[0]'(by rw [List.extract]; exact hlen_ex) = sq := by
              simp only [List.extract, List.getElem_take, List.getElem_drop, Nat.add_zero]
              rfl
            have h1 : (hd :: tl)[0]'h0 = hd := rfl
            have h2 : (hd :: tl)[0]'h0 = (ys.toAltSeq.items.extract q bY)[0]'(by rw [hex]; exact h0) := by
              simp [hex]
            rw [h1] at h2
            rw [h2, hget0]
          rw [← hlv2_eq]
          simp [CoarseDirPolicy.dirOf, hhd_eq, hdir_q]
      · cases hco_lv2
    -- 对所有 `m ≥ j1 + 1`，`upY.items[m]` 的所有底层段下标 `≥ q + 1`，故 `GG₁ < upY.items[m].range.lo`
    have hupY_gt_succ : ∀ m, j1 + 1 ≤ m → ∀ S, upY.items[m]? = some S → z1.zZone.hull.hi < S.range.lo := by
      intro m hm S hS
      obtain ⟨am, bm, ham, _, hcom⟩ := hcoY m S hS
      have hq_lt_am : q < am := pairwise_lt_lt_of_lt hrawY_sorted (by omega) hq_rawY ham
      exact coarsen_lo_gt_of_all_lo_gt hcom
        (fun idx hia _ seg hget => hseg_gt_after idx (by omega) seg hget)
    -- 证明对所有 `t > j1`，`earlyTimingPullback upY.items seed1 t = false`
    have hj1_le_X : j1 ≤ upX.items.length := Nat.le_of_lt (List.getElem?_eq_some_iff.mp hlv1).1
    have hzy2 : Center.window? upY.items seed1 j1 = some z1 := by
      have hwt1 : Center.window? (upX.items.take j1) seed1 j1 = some z1 := by
        rw [← window?_prefix (List.take_prefix j1 upX.items) (by simp [List.length_take, hj1_le_X]), hw]
      rw [htake] at hwt1
      rw [window?_prefix (List.take_prefix j1 upY.items) (by simp [List.length_take]; omega), hwt1]
    have hnopull : ∀ t, j1 < t → earlyTimingPullback upY.items seed1 t = false := by
      intro t ht
      by_contra hne
      have htrue : earlyTimingPullback upY.items seed1 t = true := Bool.eq_true_of_not_eq_false hne
      unfold earlyTimingPullback at htrue
      obtain ⟨extra, _, hextra⟩ := List.any_eq_true.mp htrue
      cases hw_e : Center.window? (upY.items.take t) seed1 (seed1 + 3 + extra) with
      | none => simp [hw_e] at hextra
      | some z =>
        simp only [hw_e] at hextra
        have hlen_w := (window?_le_len hw_e).2
        have hwy : Center.window? upY.items seed1 (seed1 + 3 + extra) = some z := by
          rw [window?_prefix (List.take_prefix t upY.items) hlen_w, hw_e]
        have heq_j : seed1 + 3 + extra = j1 := by
          rcases Nat.lt_trichotomy (seed1 + 3 + extra) j1 with hlt | heq | hgt
          · exfalso
            have hdu := departureIndex?_none_of_longer_window hwy hzy2 hlt .up (t := t)
            have hdd := departureIndex?_none_of_longer_window hwy hzy2 hlt .down (t := t)
            simp [hdu, hdd] at hextra
          · exact heq
          · exfalso
            rw [window?_none_of_not_extendsWith hzy2 hlv2 hnot2 hgt] at hwy
            cases hwy
        rw [heq_j, hzy2] at hwy
        injection hwy with hz_eq
        subst hz_eq
        cases hdt : z1.departureIndex? .up (upY.items.take t) <|>
            z1.departureIndex? .down (upY.items.take t) with
        | none => simp [hdt] at hextra
        | some k =>
          simp only [hdt, Option.bind_some] at hextra
          have hstop_j : z1.stop = j1 := (window?_info hzy2).2.1
          -- 关键一步：因 `lv2.dir = .up` 且 `z1.leavesUp lv2`，故 `k ≠ j1 - 1`，必有 `j1 ≤ k`（从而 `j1 + 1 ≤ k + 1`）！
          have hk_ge_j1 : j1 ≤ k := by
            have hor : z1.departureIndex? .up (upY.items.take t) = some k ∨
                z1.departureIndex? .down (upY.items.take t) = some k := by
              cases hu : z1.departureIndex? .up (upY.items.take t) with
              | some ku => rw [hu] at hdt; exact Or.inl (by rw [Option.some.inj hdt])
              | none => rw [hu] at hdt; exact Or.inr hdt
            have hlv2_take : (upY.items.take t)[j1]? = some lv2 := by
              rw [List.getElem?_take_of_lt ht, hlv2]
            rcases hor with hu | hd
            · have hth := (departureIndex?_eq_some_iff z1 .up (upY.items.take t) k).mp hu
              have hsh := ((thirdAt_iff z1 .up (upY.items.take t) k).mp hth).2.1
              have hpos := ((thirdAt_iff z1 .up (upY.items.take t) k).mp hth).2.2
              obtain ⟨_, _, back, _, hbk, _, _, hdir_bk, _⟩ :=
                (thirdShapeAt_up_iff z1 (upY.items.take t) k).mp hsh
              rcases hpos with hpred | heq
              · exfalso
                have hk1_eq : k + 1 = j1 := by omega
                rw [hk1_eq, hlv2_take] at hbk
                injection hbk with hbeq; subst hbeq
                rw [hlv2_dir] at hdir_bk
                cases hdir_bk
              · omega
            · have hth := (departureIndex?_eq_some_iff z1 .down (upY.items.take t) k).mp hd
              have hsh := ((thirdAt_iff z1 .down (upY.items.take t) k).mp hth).2.1
              have hpos := ((thirdAt_iff z1 .down (upY.items.take t) k).mp hth).2.2
              obtain ⟨_, _, back, _, hbk, _, _, _, hlv_dn⟩ :=
                (thirdShapeAt_down_iff z1 (upY.items.take t) k).mp hsh
              rcases hpos with hpred | heq
              · exfalso
                have hk1_eq : k + 1 = j1 := by omega
                rw [hk1_eq, hlv2_take] at hbk
                injection hbk with hbeq; subst hbeq
                have hcontra := lt_trans (lt_of_le_of_lt lv2.range.ordered hlv_dn)
                  (lt_of_le_of_lt z1.core.ordered hlv2_leavesUp)
                exact lt_irrefl _ hcontra
              · omega
          cases hnt : firstSeedFrom (upY.items.take t) (k + 1) with
          | none => simp [hnt] at hextra
          | some n =>
            simp only [hnt, Option.any_some] at hextra
            have hn_ge : k + 1 ≤ n := (firstSeedFrom_props hnt).1
            cases hwn : Center.window? (upY.items.take t) n t with
            | none => simp [hwn] at hextra
            | some next =>
              simp only [hwn, Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at hextra
              have hwf := window?_info hwn
              have hnext_y : Center.window? upY.items n t = some next := by
                rw [window?_prefix (List.take_prefix t upY.items) hwf.2.2.2.1, hwn]
              have hlo_gt : z1.zZone.hull.hi < next.zZone.hull.lo := by
                apply zZone_hull_lo_gt_of_zSegs
                intro S hS
                have hcov : S ∈ next.cover := (zSegs_sublist next).subset hS
                obtain ⟨idx, hidx_ge, _, hget⟩ := mem_window?_cover_exists_idx hnext_y hcov
                exact hupY_gt_succ idx (by omega) S hget
              have hrel : relPos z1.zZone next.zZone = .separatedUp := by
                unfold relPos
                have hg : gapUp z1.zZone.hull next.zZone.hull := hlo_gt
                simp [hg]
              have hfalse : expandsWith z1 next = false := by simp [expandsWith, hrel]
              rw [hfalse] at hextra
              cases hextra.2
    have hwinY := winners_preserve_of_same_take_and_no_pullback htake hj1_le_X hwx hseed hw hlv2 hnot2 hnopull
    exact ⟨walkRow_head?_of_winners hwinY, hqY⟩

/-! ## 五、T3 两层止损嵌套刻画与安全修正定理 -/

/-- **T3 刻画定理一（第 0 层保护失效而第 1 层保护仍成立的必要条件）**：
当 `q₁ ≤ j₀`（第 0 层保护起算点不早于第 1 层切点对应底层坐标）时，
若第 1 层保护成立（从 `q₁` 起所有底层段严格高于 `GG₁`）且第 0 层保护失效（存在 `t ≥ j₀` 触及 `GG₀`），
则必然有 `GG₁ < GG₀`（价格回撤落入 `(GG₁, GG₀]` 夹层）。 -/
theorem tenor_l0_fail_l1_hold_implies_gg1_lt_gg0 {ys : List (Seg P)}
    {q1 j0 : Nat} {gg1 gg0 : P}
    (hle : q1 ≤ j0)
    (hl1Hold : ∀ idx, q1 ≤ idx → ∀ s, ys[idx]? = some s → gg1 < s.range.lo)
    (hl0Fail : ∃ t s, j0 ≤ t ∧ ys[t]? = some s ∧ s.range.lo ≤ gg0) :
    gg1 < gg0 := by
  obtain ⟨t, s, ht, hget, htouch⟩ := hl0Fail
  exact lt_of_lt_of_le (hl1Hold t (le_trans hle ht) s hget) htouch

/-- **T3 刻画定理二（第 1 层保护失效而第 0 层保护仍成立的精确二分）**：
若第 0 层保护成立（从 `j₀` 起所有底层段严格高于 `GG₀`）而第 1 层保护失效（存在 `t ≥ q₁` 触及 `GG₁`），
则必然满足以下二者之一：
1. `t < j₀`（时间错位：触及 `GG₁` 的段落在 `[q₁, j₀)` 区间内，早于第 0 层保护起点）；
2. `GG₀ < GG₁`（价位倒挂：第 0 层保护价位低于第 1 层保护价位，价格停留在 `(GG₀, GG₁]` 夹层）。 -/
theorem tenor_l0_hold_l1_fail_dichotomy {ys : List (Seg P)}
    {q1 j0 : Nat} {gg1 gg0 : P}
    (hl0Hold : ∀ idx, j0 ≤ idx → ∀ s, ys[idx]? = some s → gg0 < s.range.lo)
    (hl1Fail : ∃ t s, q1 ≤ t ∧ ys[t]? = some s ∧ s.range.lo ≤ gg1) :
    (∃ t s, q1 ≤ t ∧ t < j0 ∧ ys[t]? = some s ∧ s.range.lo ≤ gg1) ∨ gg0 < gg1 := by
  obtain ⟨t, s, ht, hget, htouch⟩ := hl1Fail
  by_cases hlt : t < j0
  · exact Or.inl ⟨t, s, ht, hlt, hget, htouch⟩
  · exact Or.inr (lt_of_lt_of_le (hl0Hold t (Nat.le_of_not_lt hlt) s hget) htouch)

/-- **T3 安全嵌套修正定理（价位正序 + 时间覆盖下第 0 层守住 `GG₀` 自动锁定第 1 层首切点）**：
在 `xs ys : Zigzag P` 上，满足 T2 定理二的第 1 层前提，并设第 0 层保护起算点 `j₀` 与价位 `GG₀` 满足：
1. 价位正序嵌套：`z1.zZone.hull.hi ≤ gg0`（即 `GG₁ ≤ GG₀`）；
2. 时间覆盖：`j0 ≤ q`（即第 0 层保护起算点不晚于第 1 层切点对应底层坐标 `q`）。
则只要从 `j₀` 起底层价格从未触及 `GG₀`（`∀ idx, j0 ≤ idx → ∀ s, ys[idx]? = some s → gg0 < s.range.lo`），
第 1 层首切点绝不被改写（`(walkRow R 1 upY.items [] 0).head? = some j₁ ∧ upY.raw[j₁]? = some q`）。 -/
theorem zigzag_tenor_no_l1_rewrite_of_l0_hold_and_nested {xs ys : Zigzag P}
    (hpre : xs.toAltSeq.items <+: ys.toAltSeq.items)
    {dir : CoarseDirPolicy} {lcX lcY : List Nat} {upX upY : Stage P}
    (hascX : (Stage.bottom xs.toAltSeq).ascend dir
      (0 :: walkRow (carryNineRule CarryNineParams.default) 0 xs.toAltSeq.items [] 0) = some (lcX, upX))
    (hascY : (Stage.bottom ys.toAltSeq).ascend dir
      (0 :: walkRow (carryNineRule CarryNineParams.default) 0 ys.toAltSeq.items [] 0) = some (lcY, upY))
    {seed1 j1 q j0 : Nat} {z1 : Center P} {lv1 : Seg P} {gg0 : P}
    (hx : (walkRow (carryNineRule CarryNineParams.default) 1 upX.items [] 0).head? = some j1)
    (hseed : firstSeedFrom upX.items 0 = some seed1)
    (hw : Center.window? upX.items seed1 j1 = some z1)
    (hlv1 : upX.items[j1]? = some lv1)
    (hq : upX.raw[j1]? = some q)
    (hgg : z1.zZone.hull.hi ≤ gg0)
    (htime : j0 ≤ q)
    (hl0Hold : ∀ idx, j0 ≤ idx → ∀ s, ys.toAltSeq.items[idx]? = some s → gg0 < s.range.lo) :
    (walkRow (carryNineRule CarryNineParams.default) 1 upY.items [] 0).head? = some j1 ∧
      upY.raw[j1]? = some q :=
  zigzag_layer1_structural_stop_up_base_segs hpre hascX hascY hx hseed hw hlv1 hq
    (fun idx hq_le s hget => lt_of_le_of_lt hgg (hl0Hold idx (le_trans htime hq_le) s hget))

end

end ChanLab.Tower
