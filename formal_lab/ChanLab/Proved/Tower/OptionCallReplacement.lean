module

public import ChanLab.Proved.Tower.StructuralStopLoss
public import ChanLab.Proved.Tower.PostDepartureCoreShift
public import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Group.Basic
import Mathlib.Algebra.Order.Group.DenselyOrdered
import Chan.Proofs.CenterBasics
import Chan.Proofs.OrderIntervals

/-!
# 用看涨期权替代正股敞口的内在价值定理族（#2634 猜想第三批庚 R1 至 R4，含 O2 时间引理）

本模块针对默认九段规则 `R := carryNineRule CarryNineParams.default`，在任意线性序加法群
`[AddCommGroup P] [LinearOrder P] [IsOrderedAddMonoid P]` 上定义看涨期权内在价值
`callIntrinsic K s := max (s - K) 0`（及向下看跌对偶 `putIntrinsic K s := max (K - s) 0`），
将 R1 至 R4 作为期权到期极限情形建立如下一般定理：

1. **R1（结构最优替代行权价）**：
   - 充分性（`r1_call_replicates_under_protection`）：在结构保护成立的一切延长上
     （回试段 `j` 起全部段严格高于 `GG = zMax.zZone.hull.hi`），只要 `K ≤ GG`，
     首块切点保持为 `j`，且回试段起每个段端点 `s` 均严格价内（`0 < callIntrinsic K s`）
     并逐点精确复制正股盈亏：`callIntrinsic K s - callIntrinsic K p = s - p`；
   - 锐度与充要性（`r1_strike_gt_GG_breaks_replication_dense`、`r1_optimal_strike_iff_le_GG_dense`）：
     在稠密线性序加法群（`[DenselyOrdered P]`，如 `ℚ`、`ℝ`）上，对任意 `K > GG`
     及任意满足结构保护前提的 `Zigzag P` 前缀，均存在满足同一结构保护前提的 `Zigzag P` 延长，
     使看涨在某端点跌至严格价外（`callIntrinsic K s = 0`）或复制严格断开。
     从而保护区内能完全复制的最高行权价精确为 `GG`。
2. **R2（结构失效时替代看涨的状态，含 O2 时间引理）**：
   - 首次改写前缀精确刻画（`o2_first_rewrite_prefix_exact`）：当首块切点在 `xs <+: ys` 上
     由 `j` 改写为 `j' ≠ j` 时，`ys.take j'` 正是 `xs` 之后第一次观察到改写的最短前缀；
   - O2 时间引理（`o2_first_rewrite_touches_GG_seg`、`o2_first_rewrite_touches_GG_endpoint_zigzag`）：
     在首次改写前缀 `ys.take j'` 上，从回试段 `j` 起必存在某段 `ys[t]`（`j ≤ t < j'`）满足
     `s.range.lo ≤ GG`（在 `Zigzag` 上更满足端点 `s.zigEnd ≤ GG`；向下对偶 `DD ≤ s.zigEnd`）；
   - 双持仓对照定理（`r2_rewrite_call_vs_stock_comparison`）：在首次观察到结构失效的前缀 `ys.take j'` 上，
     必存在回试段起的段端点 `s` 满足：行权价 `GG` 的替代看涨已达平值或价外（`callIntrinsic GG s = 0`），
     同期正股自入场价 `p = leave.zigEnd` 起的回撤至少为 `p - GG`（`p - GG ≤ p - s`）；
     入场非价外（`GG ≤ p`）时，看涨内在价值回撤封顶于 `p - GG`，较正股少承受的下方亏损精确为 `GG - s`；
   - 锐度见证（`r2_eq_GG_rewrite_witness`）：7 段最短见证 `[1, 0, 1, 0, 3, 2, 3, 1]` 表明
     仅触及平值 `= GG` 即可触发改写，故不能把 `s ≤ GG` 加强为 `s < GG`。
3. **R3（趋势确立后全程价内，双起扫口径 `k + 1` 与 `k + 2`）**：
   - Z 段全程价内（`r3_separatedUp_zSegs_all_itm`）：无论 `k + 1` 还是 `k + 2` 起扫，
     只要 `relPos z.zZone next.zZone = .separatedUp`，后枢全部 Z 段两端点严格高于 `GG`，
     行权价 `GG` 的看涨在全部 Z 段端点严格价内且 1:1 复制正股；
   - 非 Z 段精确条件（`r3_k1_separatedUp_all_except_even_last_itm`、
     `r3_k2_separatedUp_all_except_even_last_itm`）：
     在 `Zigzag P` 上，从回试段 `k + 1` 到 `m - 1` 的全部段（含回试段与全部内部非 Z 段）均严格高于 `GG`；
     当且仅当避开「`n = k + 2` 且后枢长度 `m - n` 为偶数时的末段向下非 Z 段」
     （特别地，`k + 1` 口径下 `n = k + 1` 或后枢奇长，`k + 2` 口径下 `n = k + 3` 或后枢奇长），
     连末段 `ys[m - 1]` 也严格高于 `GG`，从而回试段至后枢结束的全部段端点全程严格价内。
     反例见 `Refuted/Tower/SeparatedUpAllNonZSegsAboveGG.lean`；
   - 扩张必触及 `GG`（`r3_k1_expansionUp_exists_endpoint_le_GG`、`r3_k2_expansionUp_exists_endpoint_le_GG`）：
     在 `k + 1` 与 `k + 2` 两种口径下，若首个后枢为 `.expansionUp`，则必存在 `t ∈ [k + 1, m)`
     使 `ys[t].zigEnd ≤ GG`（看涨在该端点已达平值或价外）。
4. **R4（滚动行权价单调）**：
   - 单步与链式单调（`r4_separatedUp_GG_strict_mono_step`、`r4_separatedUp_chain_GG_strict_mono`）：
     两两 `.separatedUp` 的中枢链，其 `GG = z.zZone.hull.hi` 严格递增（对偶 `.separatedDown` 下 `DD` 严格递减）；
   - 滚动复制与锁利（`r4_roll_replication_and_lockin`）：把行权价滚动到新中枢 `GG₂ > GG₁` 后，
     在 `z₂` 保护区内继续保持 R1 复制条件，且相对旧行权价抽出严格正内在价值差 `GG₂ - GG₁ > 0`；
   - `expansionUp` 打断滚动反例见 `Refuted/Tower/ExpansionUpGGMonotone.lean`（7 段最短反例 `GG₂ < GG₁`）。
-/

namespace ChanLab.Tower

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open Chan.Proofs.CanonicalTower Chan.Proofs.CenterBasics Chan.Proofs.InterfaceLaws
open Chan.Proofs.OrderIntervals

universe u

@[expose] public section

/-- 行权价 `K` 的看涨期权到期内在价值 `max (s - K) 0`。 -/
def callIntrinsic {P : Type u} [AddCommGroup P] [LinearOrder P] [IsOrderedAddMonoid P]
    (K s : P) : P :=
  max (s - K) 0

/-- 行权价 `K` 的看跌期权到期内在价值 `max (K - s) 0`（下跌对偶）。 -/
def putIntrinsic {P : Type u} [AddCommGroup P] [LinearOrder P] [IsOrderedAddMonoid P]
    (K s : P) : P :=
  max (K - s) 0

/-- R2 锐度 7 段最短见证：仅触及平值 `= GG` 即触发首块改写（`[1, 0, 1, 0, 3, 2, 3, 1]`）。 -/
def r2EqGGRewriteWit7 : Zigzag Nat :=
  ⟨⟨prices [1, 0, 1, 0, 3, 2, 3, 1], by decide +kernel⟩, by decide +kernel⟩

/-- R3 非 Z 末段 9 段最短见证（`k + 1` 与 `k + 2` 口径同时适用：`n = 5 = k + 2`, `m = 9` 偶长，末段低点 `0 ≤ 1 = GG`）。 -/
def r3NonZDipWit9 : Zigzag Nat :=
  ⟨⟨prices [1, 0, 1, 0, 3, 2, 5, 4, 5, 0], by decide +kernel⟩, by decide +kernel⟩

/-- R4 `expansionUp` 打断滚动 7 段最短见证（前枢 `GG₁ = 4`，后枢 `GG₂ = 3 < 4`）。 -/
def r4ExpansionUpGGLtWit7 : Zigzag Nat :=
  ⟨⟨prices [1, 0, 4, 0, 3, 2, 3, 0], by decide +kernel⟩, by decide +kernel⟩

end

/-! ## 基础内在价值代数引理 -/

public section

section IntrinsicAlgebra

variable {P : Type u} [AddCommGroup P] [LinearOrder P] [IsOrderedAddMonoid P]

/-- 当 `K ≤ s` 时，看涨内在价值等于 `s - K`。 -/
theorem callIntrinsic_of_le {K s : P} (h : K ≤ s) :
    callIntrinsic K s = s - K :=
  max_eq_left (sub_nonneg.mpr h)

/-- 当 `K < s` 时，看涨严格价内（内在价值严格大于 0）。 -/
theorem callIntrinsic_pos_of_lt {K s : P} (h : K < s) :
    0 < callIntrinsic K s := by
  rw [callIntrinsic_of_le (le_of_lt h)]
  exact sub_pos.mpr h

/-- 当 `s ≤ K` 时，看涨处于平值或价外，内在价值为 0。 -/
theorem callIntrinsic_eq_zero_of_le {K s : P} (h : s ≤ K) :
    callIntrinsic K s = 0 :=
  max_eq_right (sub_nonpos.mpr h)

/-- 当 `K ≤ p` 且 `K ≤ s` 时，看涨内在价值变动逐点精确等于正股盈亏 `s - p`。 -/
theorem callIntrinsic_replicates_of_le {K p s : P} (hp : K ≤ p) (hs : K ≤ s) :
    callIntrinsic K s - callIntrinsic K p = s - p := by
  rw [callIntrinsic_of_le hs, callIntrinsic_of_le hp]
  exact sub_sub_sub_cancel_right s p K

/-- 当 `s ≤ K` 且 `K ≤ p` 时，看涨内在价值回撤封顶于 `p - K`，较正股回撤 `p - s` 少承受 `K - s`。 -/
theorem callIntrinsic_drawdown_cap {K p s : P} (hp : K ≤ p) (hs : s ≤ K) :
    callIntrinsic K p - callIntrinsic K s = p - K ∧
    (p - s) - (callIntrinsic K p - callIntrinsic K s) = K - s := by
  rw [callIntrinsic_of_le hp, callIntrinsic_eq_zero_of_le hs, sub_zero]
  refine ⟨rfl, ?_⟩
  exact sub_sub_sub_cancel_left s K p

/-- 当 `s < K` 且 `K ≤ p` 时，看涨在 `s` 处跌入价外，与正股盈亏的复制严格断开。 -/
theorem callIntrinsic_breaks_of_lt_le {K p s : P} (hp : K ≤ p) (hs : s < K) :
    callIntrinsic K s - callIntrinsic K p ≠ s - p := by
  rw [callIntrinsic_eq_zero_of_le (le_of_lt hs), callIntrinsic_of_le hp, zero_sub, neg_sub]
  intro heq
  have h1 : K = s := by
    have := congrArg (· + p) heq
    simpa [sub_add_cancel] using this
  exact ne_of_lt hs h1.symm

/-- 当 `p < K` 且 `K < s` 时，入场价外、终价价内，复制同样严格断开。 -/
theorem callIntrinsic_breaks_of_lt_gt {K p s : P} (hp : p < K) (hs : K < s) :
    callIntrinsic K s - callIntrinsic K p ≠ s - p := by
  rw [callIntrinsic_of_le (le_of_lt hs), callIntrinsic_eq_zero_of_le (le_of_lt hp), sub_zero]
  intro heq
  have h1 : -K = -p := by
    have := congrArg (fun x => -s + x) heq
    simpa [sub_eq_add_neg, add_assoc] using this
  exact ne_of_lt hp (neg_inj.mp h1).symm

/-- 当 `s ≤ K` 时，看跌内在价值等于 `K - s`。 -/
theorem putIntrinsic_of_le {K s : P} (h : s ≤ K) :
    putIntrinsic K s = K - s :=
  max_eq_left (sub_nonneg.mpr h)

end IntrinsicAlgebra

/-- 辅助引理：任一段 `seg` 的两个端点 `zigStart`、`zigEnd` 均不低于 `seg.range.lo`。 -/
theorem seg_endpoints_ge_lo {P : Type u} [LinearOrder P] (seg : Seg P) :
    seg.range.lo ≤ seg.zigStart ∧ seg.range.lo ≤ seg.zigEnd := by
  cases h : seg.dir <;> simp [Seg.zigStart, Seg.zigEnd, h, seg.range.ordered]

/-! ## R1：结构最优替代行权价（保护区复制 + 稠密序锐度与充要性） -/

section R1

variable {P : Type u} [AddCommGroup P] [LinearOrder P] [IsOrderedAddMonoid P]

/-- **R1 充分性定理（任意有序加法群 `P`、任意一般段列）**：
在第二批甲 `structural_stop_up_head` 的结构保护前提下（`xs <+: ys`、首块为 `j`、
`zMax = window? xs seed j`、回试段 `j` 起 `ys` 全部段严格高于 `GG = zMax.zZone.hull.hi`），
对任意行权价 `K ≤ GG` 与回试段入场价 `p = leave.zigEnd`：
1. 首块切点保持为 `j`；
2. 对回试段起每一段 `ys[t]`（`j ≤ t`）的两个端点 `s ∈ {seg.zigStart, seg.zigEnd}`，
   看涨期权均严格处于价内（`0 < callIntrinsic K s`）且内在价值变动精确复制正股盈亏：
   `callIntrinsic K s - callIntrinsic K p = s - p`。 -/
theorem r1_call_replicates_under_protection {xs ys : List (Seg P)} (hpre : xs <+: ys)
    {k i seed j : Nat} {past : List Nat} {zMax : Center P} {leave : Seg P} {K : P}
    (hx : (walkRow (carryNineRule CarryNineParams.default) k xs past i).head? = some j)
    (hseed : firstSeedFrom xs i = some seed)
    (hw : Center.window? xs seed j = some zMax)
    (hlv : xs[j]? = some leave)
    (hguard : ∀ t, j ≤ t → ∀ s, ys[t]? = some s → zMax.zZone.hull.hi < s.range.lo)
    (hK : K ≤ zMax.zZone.hull.hi) :
    (walkRow (carryNineRule CarryNineParams.default) k ys past i).head? = some j ∧
    (∀ t, j ≤ t → ∀ seg, ys[t]? = some seg →
      0 < callIntrinsic K seg.zigStart ∧
      0 < callIntrinsic K seg.zigEnd ∧
      callIntrinsic K seg.zigStart - callIntrinsic K leave.zigEnd = seg.zigStart - leave.zigEnd ∧
      callIntrinsic K seg.zigEnd - callIntrinsic K leave.zigEnd = seg.zigEnd - leave.zigEnd) := by
  have hkeep := structural_stop_up_head hpre hx hseed hw hguard
  have hjlt : j < xs.length := (List.getElem?_eq_some_iff.mp hlv).1
  have hlvy : ys[j]? = some leave := by rw [← getElem?_of_prefix hpre hjlt, hlv]
  have hp_gt : zMax.zZone.hull.hi < leave.zigEnd :=
    lt_of_lt_of_le (hguard j le_rfl leave hlvy) (seg_endpoints_ge_lo leave).2
  have hKp : K ≤ leave.zigEnd := le_of_lt (lt_of_le_of_lt hK hp_gt)
  refine ⟨hkeep, ?_⟩
  intro t ht seg hseg
  have hlo := hguard t ht seg hseg
  have hst : K < seg.zigStart := lt_of_le_of_lt hK (lt_of_lt_of_le hlo (seg_endpoints_ge_lo seg).1)
  have hed : K < seg.zigEnd := lt_of_le_of_lt hK (lt_of_lt_of_le hlo (seg_endpoints_ge_lo seg).2)
  exact ⟨callIntrinsic_pos_of_lt hst, callIntrinsic_pos_of_lt hed,
    callIntrinsic_replicates_of_le hKp (le_of_lt hst),
    callIntrinsic_replicates_of_le hKp (le_of_lt hed)⟩

/-- 辅助构造：在非空 `Zigzag P` 末尾追加一段给定方向与高低端点的 `Seg P`。 -/
private def mkSegOf (d : Dir) (lo hi : P) (h : lo ≤ hi) : Seg P :=
  ⟨d, ⟨lo, hi, h⟩, ⟨0, 0, le_rfl⟩,
    (if d = .up then lo else hi), (if d = .up then hi else lo),
    by cases d <;> simp [h], by cases d <;> simp [h]⟩

private def zigzagSnocStep (zz : Zigzag P) (s : Seg P)
    (hne : zz.toAltSeq.items ≠ [])
    (hdir : (zz.toAltSeq.items.getLast hne).dir ≠ s.dir)
    (hjoin : (zz.toAltSeq.items.getLast hne).zigEnd = s.zigStart) : Zigzag P :=
  ⟨⟨zz.toAltSeq.items ++ [s], by
    have hch := zz.toAltSeq.alternating
    rw [List.isChain_iff_getElem] at hch ⊢
    intro idx hidx
    simp only [List.length_append, List.length_singleton] at hidx
    by_cases hlt : idx + 1 < zz.toAltSeq.items.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
      exact hch idx hlt
    · have hidx_eq : idx = zz.toAltSeq.items.length - 1 := by omega
      have hpos : 0 < zz.toAltSeq.items.length := List.length_pos_iff.mpr hne
      rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      simp only [show idx + 1 - zz.toAltSeq.items.length = 0 by omega, List.getElem_cons_zero]
      have hgl : zz.toAltSeq.items[idx]'(by omega) = zz.toAltSeq.items.getLast hne := by
        rw [List.getLast_eq_getElem]; congr 1
      rw [hgl]
      exact hdir⟩,
   by
    intro p hp
    have hzip : (zz.toAltSeq.items ++ [s]).zip (zz.toAltSeq.items ++ [s]).tail =
        zz.toAltSeq.items.zip zz.toAltSeq.items.tail ++ [(zz.toAltSeq.items.getLast hne, s)] := by
      have hzip_aux : ∀ (l : List (Seg P)) (hl : l ≠ []),
          (l ++ [s]).zip (l ++ [s]).tail = l.zip l.tail ++ [(l.getLast hl, s)] := by
        intro l hl
        cases l with
        | nil => exact absurd rfl hl
        | cons a tl =>
          induction tl generalizing a with
          | nil => simp
          | cons b rest ih =>
            simp only [List.cons_append, List.tail_cons, List.zip_cons_cons,
              List.getLast_cons (List.cons_ne_nil b rest)]
            congr 1
            exact ih b (List.cons_ne_nil b rest)
      exact hzip_aux zz.toAltSeq.items hne
    rw [hzip, List.mem_append, List.mem_singleton] at hp
    rcases hp with hp1 | rfl
    · exact zz.property p hp1
    · exact hjoin⟩

/-- **R1 锐度定理（稠密有序加法群 `[DenselyOrdered P]`，任意满足保护前提的 `Zigzag P` 前缀）**：
对任意满足保护前提的 `xs : Zigzag P`（`j` 处已有回试段 `leave` 且 `xs` 从 `j` 起全部段严格高于 `GG`），
只要行权价严格高于前枢外缘（`GG < K`），就存在一条同样满足结构保护前提的 `Zigzag P` 延长 `ys`
（`xs <+: ys`、回试段起 `ys` 全部段仍严格高于 `GG`、首块切点仍为 `j`）及某个 `t ≥ j` 的段 `seg`，
使行权价 `K` 的看涨期权与正股盈亏的复制严格断开（且在入场价 `p ≥ K` 时看涨在该端点跌到严格价外 `callIntrinsic K seg.zigEnd = 0`）。 -/
theorem r1_strike_gt_GG_breaks_replication_dense [DenselyOrdered P]
    {xs : Zigzag P} {k i seed j : Nat} {past : List Nat} {zMax : Center P} {leave : Seg P} {K : P}
    (hx : (walkRow (carryNineRule CarryNineParams.default) k xs.toAltSeq.items past i).head? = some j)
    (hseed : firstSeedFrom xs.toAltSeq.items i = some seed)
    (hw : Center.window? xs.toAltSeq.items seed j = some zMax)
    (hlv : xs.toAltSeq.items[j]? = some leave)
    (hguard_xs : ∀ t, j ≤ t → ∀ s, xs.toAltSeq.items[t]? = some s → zMax.zZone.hull.hi < s.range.lo)
    (hKgt : zMax.zZone.hull.hi < K) :
    ∃ (ys : Zigzag P),
      xs.toAltSeq.items <+: ys.toAltSeq.items ∧
      (∀ t, j ≤ t → ∀ s, ys.toAltSeq.items[t]? = some s → zMax.zZone.hull.hi < s.range.lo) ∧
      (walkRow (carryNineRule CarryNineParams.default) k ys.toAltSeq.items past i).head? = some j ∧
      ∃ t seg, j ≤ t ∧ ys.toAltSeq.items[t]? = some seg ∧
        callIntrinsic K seg.zigEnd - callIntrinsic K leave.zigEnd ≠ seg.zigEnd - leave.zigEnd ∧
        (K ≤ leave.zigEnd → seg.zigEnd < K ∧ callIntrinsic K seg.zigEnd = 0) := by
  have hjlt : j < xs.toAltSeq.items.length := (List.getElem?_eq_some_iff.mp hlv).1
  have hne : xs.toAltSeq.items ≠ [] := List.ne_nil_of_length_pos (by omega)
  let lastSeg := xs.toAltSeq.items.getLast hne
  have hlast_idx : xs.toAltSeq.items.length - 1 < xs.toAltSeq.items.length := by omega
  have hlast_get : xs.toAltSeq.items[xs.toAltSeq.items.length - 1]? = some lastSeg := by
    dsimp only [lastSeg]
    rw [List.getElem?_eq_getElem hlast_idx, List.getLast_eq_getElem]
  have hlast_gt : zMax.zZone.hull.hi < lastSeg.zigEnd :=
    lt_of_lt_of_le (hguard_xs (xs.toAltSeq.items.length - 1) (by omega) lastSeg hlast_get)
      (seg_endpoints_ge_lo lastSeg).2
  obtain ⟨q, hGGq, hqK⟩ := exists_between hKgt
  -- 取一个严格高于 `max lastSeg.zigEnd K` 的高价 `hiP`（使用 `a + (K - GG)` 保持严格大于，无需 `1 : P`）
  have hpos_step : 0 < K - zMax.zZone.hull.hi := sub_pos.mpr hKgt
  let hiP : P := max lastSeg.zigEnd K + (K - zMax.zZone.hull.hi)
  have hhi_gt_last : lastSeg.zigEnd < hiP :=
    lt_of_le_of_lt (le_max_left _ _) (lt_add_of_pos_right _ hpos_step)
  have hhi_gt_K : K < hiP :=
    lt_of_le_of_lt (le_max_right _ _) (lt_add_of_pos_right _ hpos_step)
  have hq_lt_hi : q < hiP := lt_trans hqK hhi_gt_K
  by_cases hpK : K ≤ leave.zigEnd
  · -- 入场价 ≥ K：构造延长使其终点落到 `q ∈ (GG, K)`（价外且断开复制）
    cases hld : lastSeg.dir with
    | up =>
      -- 末段向上，若 `q < lastSeg.zigEnd` 直接向下一步到 `q`；否则先向下到 `q` 不行需看大小
      by_cases hq_lt_e : q < lastSeg.zigEnd
      · let s1 := mkSegOf .down q lastSeg.zigEnd (le_of_lt hq_lt_e)
        have hd1 : lastSeg.dir ≠ s1.dir := by simp [hld, s1, mkSegOf]
        have hj1 : lastSeg.zigEnd = s1.zigStart := by simp [s1, mkSegOf, Seg.zigStart]
        let ys := zigzagSnocStep xs s1 hne hd1 hj1
        have hpre : xs.toAltSeq.items <+: ys.toAltSeq.items := List.prefix_append _ _
        have hguard_y : ∀ t, j ≤ t → ∀ s, ys.toAltSeq.items[t]? = some s → zMax.zZone.hull.hi < s.range.lo := by
          intro t ht s hs
          change (xs.toAltSeq.items ++ [s1])[t]? = some s at hs
          by_cases hlt : t < xs.toAltSeq.items.length
          · rw [List.getElem?_append_left hlt] at hs; exact hguard_xs t ht s hs
          · rw [List.getElem?_append_right (by omega)] at hs
            have ht0 : t - xs.toAltSeq.items.length = 0 := by
              have hlen := (List.getElem?_eq_some_iff.mp hs).1; simp at hlen; omega
            rw [ht0, List.getElem?_cons_zero] at hs
            injection hs with hseq; subst hseq
            simpa [s1, mkSegOf] using hGGq
        have hkeep := structural_stop_up_head hpre hx hseed hw hguard_y
        have hs1_get : ys.toAltSeq.items[xs.toAltSeq.items.length]? = some s1 := by
          change (xs.toAltSeq.items ++ [s1])[xs.toAltSeq.items.length]? = some s1
          simp
        refine ⟨ys, hpre, hguard_y, hkeep, xs.toAltSeq.items.length, s1, by omega, hs1_get, ?_, ?_⟩
        · have heq : s1.zigEnd = q := by simp [s1, mkSegOf, Seg.zigEnd]
          rw [heq]; exact callIntrinsic_breaks_of_lt_le hpK hqK
        · intro _
          have heq : s1.zigEnd = q := by simp [s1, mkSegOf, Seg.zigEnd]
          rw [heq]; exact ⟨hqK, callIntrinsic_eq_zero_of_le (le_of_lt hqK)⟩
      · -- `lastSeg.zigEnd ≤ q < K`：已处于 `(GG, K)` 内，无需追加任何段！
        have hltK : lastSeg.zigEnd < K := lt_of_le_of_lt (le_of_not_gt hq_lt_e) hqK
        exact ⟨xs, List.prefix_refl _, hguard_xs, hx, xs.toAltSeq.items.length - 1, lastSeg, by omega, hlast_get,
          callIntrinsic_breaks_of_lt_le hpK hltK, fun _ => ⟨hltK, callIntrinsic_eq_zero_of_le (le_of_lt hltK)⟩⟩
    | down =>
      -- 末段向下：先向上到 `hiP > max e K`，再向下到 `q ∈ (GG, K)`
      let s1 := mkSegOf .up lastSeg.zigEnd hiP (le_of_lt hhi_gt_last)
      have hd1 : lastSeg.dir ≠ s1.dir := by simp [hld, s1, mkSegOf]
      have hj1 : lastSeg.zigEnd = s1.zigStart := by simp [s1, mkSegOf, Seg.zigStart]
      let y1 := zigzagSnocStep xs s1 hne hd1 hj1
      have hy1_items : y1.toAltSeq.items = xs.toAltSeq.items ++ [s1] := rfl
      have hne1 : y1.toAltSeq.items ≠ [] := by
        rw [hy1_items]; exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
      have hgl1 : y1.toAltSeq.items.getLast hne1 = s1 := by
        simp only [hy1_items, List.getLast_append_singleton]
      let s2 := mkSegOf .down q hiP (le_of_lt hq_lt_hi)
      have hd2 : (y1.toAltSeq.items.getLast hne1).dir ≠ s2.dir := by rw [hgl1]; simp [s1, s2, mkSegOf]
      have hj2 : (y1.toAltSeq.items.getLast hne1).zigEnd = s2.zigStart := by
        rw [hgl1]; simp [s1, s2, mkSegOf, Seg.zigEnd, Seg.zigStart]
      let ys := zigzagSnocStep y1 s2 hne1 hd2 hj2
      have hys_items : ys.toAltSeq.items = xs.toAltSeq.items ++ [s1, s2] := by
        change (xs.toAltSeq.items ++ [s1]) ++ [s2] = _; simp [List.append_assoc]
      have hpre : xs.toAltSeq.items <+: ys.toAltSeq.items := by rw [hys_items]; exact List.prefix_append _ _
      have hguard_y : ∀ t, j ≤ t → ∀ s, ys.toAltSeq.items[t]? = some s → zMax.zZone.hull.hi < s.range.lo := by
        intro t ht s hs
        rw [hys_items] at hs
        by_cases hlt : t < xs.toAltSeq.items.length
        · rw [List.getElem?_append_left hlt] at hs; exact hguard_xs t ht s hs
        · rw [List.getElem?_append_right (by omega)] at hs
          have hlen := (List.getElem?_eq_some_iff.mp hs).1; simp at hlen
          rcases (show t - xs.toAltSeq.items.length = 0 ∨ t - xs.toAltSeq.items.length = 1 by omega) with h0 | h1
          · rw [h0, List.getElem?_cons_zero] at hs; injection hs with hseq; subst hseq
            simpa [s1, mkSegOf] using hlast_gt
          · rw [h1] at hs; simp at hs; subst hs
            simpa [s2, mkSegOf] using hGGq
      have hkeep := structural_stop_up_head hpre hx hseed hw hguard_y
      have hs2_get : ys.toAltSeq.items[xs.toAltSeq.items.length + 1]? = some s2 := by
        rw [hys_items, List.getElem?_append_right (by omega)]
        simp
      refine ⟨ys, hpre, hguard_y, hkeep, xs.toAltSeq.items.length + 1, s2, by omega, hs2_get, ?_, ?_⟩
      · have heq : s2.zigEnd = q := by simp [s2, mkSegOf, Seg.zigEnd]
        rw [heq]; exact callIntrinsic_breaks_of_lt_le hpK hqK
      · intro _
        have heq : s2.zigEnd = q := by simp [s2, mkSegOf, Seg.zigEnd]
        rw [heq]; exact ⟨hqK, callIntrinsic_eq_zero_of_le (le_of_lt hqK)⟩
  · -- 入场价 `leave.zigEnd < K`：构造延长使其终点落到 `hiP > K`（价内，从而与价外入场点复制断开）
    have hpltK : leave.zigEnd < K := lt_of_not_ge hpK
    cases hld : lastSeg.dir with
    | down =>
      let s1 := mkSegOf .up lastSeg.zigEnd hiP (le_of_lt hhi_gt_last)
      have hd1 : lastSeg.dir ≠ s1.dir := by simp [hld, s1, mkSegOf]
      have hj1 : lastSeg.zigEnd = s1.zigStart := by simp [s1, mkSegOf, Seg.zigStart]
      let ys := zigzagSnocStep xs s1 hne hd1 hj1
      have hpre : xs.toAltSeq.items <+: ys.toAltSeq.items := List.prefix_append _ _
      have hguard_y : ∀ t, j ≤ t → ∀ s, ys.toAltSeq.items[t]? = some s → zMax.zZone.hull.hi < s.range.lo := by
        intro t ht s hs
        change (xs.toAltSeq.items ++ [s1])[t]? = some s at hs
        by_cases hlt : t < xs.toAltSeq.items.length
        · rw [List.getElem?_append_left hlt] at hs; exact hguard_xs t ht s hs
        · rw [List.getElem?_append_right (by omega)] at hs
          have hlen := (List.getElem?_eq_some_iff.mp hs).1; simp at hlen
          have ht0 : t - xs.toAltSeq.items.length = 0 := by omega
          rw [ht0, List.getElem?_cons_zero] at hs; injection hs with hseq; subst hseq
          simpa [s1, mkSegOf] using hlast_gt
      have hkeep := structural_stop_up_head hpre hx hseed hw hguard_y
      have hs1_get : ys.toAltSeq.items[xs.toAltSeq.items.length]? = some s1 := by
        change (xs.toAltSeq.items ++ [s1])[xs.toAltSeq.items.length]? = some s1; simp
      refine ⟨ys, hpre, hguard_y, hkeep, xs.toAltSeq.items.length, s1, by omega, hs1_get, ?_, fun h => absurd h hpK⟩
      have heq : s1.zigEnd = hiP := by simp [s1, mkSegOf, Seg.zigEnd]
      rw [heq]; exact callIntrinsic_breaks_of_lt_gt hpltK hhi_gt_K
    | up =>
      -- 末段向上：若 `K < lastSeg.zigEnd` 已经断开；否则先向下到 `q' ∈ (GG, lastSeg.zigEnd)` 再向上到 `hiP > K`
      by_cases hK_lt_e : K < lastSeg.zigEnd
      · exact ⟨xs, List.prefix_refl _, hguard_xs, hx, xs.toAltSeq.items.length - 1, lastSeg, by omega, hlast_get,
          callIntrinsic_breaks_of_lt_gt hpltK hK_lt_e, fun h => absurd h hpK⟩
      · obtain ⟨q', hGGq', hq'e⟩ := exists_between hlast_gt
        have hq'_lt_hi : q' < hiP := lt_trans hq'e hhi_gt_last
        let s1 := mkSegOf .down q' lastSeg.zigEnd (le_of_lt hq'e)
        have hd1 : lastSeg.dir ≠ s1.dir := by simp [hld, s1, mkSegOf]
        have hj1 : lastSeg.zigEnd = s1.zigStart := by simp [s1, mkSegOf, Seg.zigStart]
        let y1 := zigzagSnocStep xs s1 hne hd1 hj1
        have hy1_items : y1.toAltSeq.items = xs.toAltSeq.items ++ [s1] := rfl
        have hne1 : y1.toAltSeq.items ≠ [] := by
          rw [hy1_items]; exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
        have hgl1 : y1.toAltSeq.items.getLast hne1 = s1 := by
          simp only [hy1_items, List.getLast_append_singleton]
        let s2 := mkSegOf .up q' hiP (le_of_lt hq'_lt_hi)
        have hd2 : (y1.toAltSeq.items.getLast hne1).dir ≠ s2.dir := by rw [hgl1]; simp [s1, s2, mkSegOf]
        have hj2 : (y1.toAltSeq.items.getLast hne1).zigEnd = s2.zigStart := by
          rw [hgl1]; simp [s1, s2, mkSegOf, Seg.zigEnd, Seg.zigStart]
        let ys := zigzagSnocStep y1 s2 hne1 hd2 hj2
        have hys_items : ys.toAltSeq.items = xs.toAltSeq.items ++ [s1, s2] := by
          change (xs.toAltSeq.items ++ [s1]) ++ [s2] = _; simp [List.append_assoc]
        have hpre : xs.toAltSeq.items <+: ys.toAltSeq.items := by rw [hys_items]; exact List.prefix_append _ _
        have hguard_y : ∀ t, j ≤ t → ∀ s, ys.toAltSeq.items[t]? = some s → zMax.zZone.hull.hi < s.range.lo := by
          intro t ht s hs
          rw [hys_items] at hs
          by_cases hlt : t < xs.toAltSeq.items.length
          · rw [List.getElem?_append_left hlt] at hs; exact hguard_xs t ht s hs
          · rw [List.getElem?_append_right (by omega)] at hs
            have hlen := (List.getElem?_eq_some_iff.mp hs).1; simp at hlen
            rcases (show t - xs.toAltSeq.items.length = 0 ∨ t - xs.toAltSeq.items.length = 1 by omega) with h0 | h1
            · rw [h0, List.getElem?_cons_zero] at hs; injection hs with hseq; subst hseq
              simpa [s1, mkSegOf] using hGGq'
            · rw [h1] at hs; simp at hs; subst hs
              simpa [s2, mkSegOf] using hGGq'
        have hkeep := structural_stop_up_head hpre hx hseed hw hguard_y
        have hs2_get : ys.toAltSeq.items[xs.toAltSeq.items.length + 1]? = some s2 := by
          rw [hys_items, List.getElem?_append_right (by omega)]; simp
        refine ⟨ys, hpre, hguard_y, hkeep, xs.toAltSeq.items.length + 1, s2, by omega, hs2_get, ?_, fun h => absurd h hpK⟩
        have heq : s2.zigEnd = hiP := by simp [s2, mkSegOf, Seg.zigEnd]
        rw [heq]; exact callIntrinsic_breaks_of_lt_gt hpltK hhi_gt_K

/-- **R1 主定理（当且仅当刻画，稠密有序加法群 `[DenselyOrdered P]`）**：
在结构保护成立的一切 `Zigzag P` 延长上，行权价 `K` 的看涨内在价值在每个端点 `s` 处都与正股盈亏完全同步，
当且仅当 `K ≤ GG`（保护区内能完全复制的最高行权价精确为 `GG`）。 -/
theorem r1_optimal_strike_iff_le_GG_dense [DenselyOrdered P]
    {xs : Zigzag P} {k i seed j : Nat} {past : List Nat} {zMax : Center P} {leave : Seg P} (K : P)
    (hx : (walkRow (carryNineRule CarryNineParams.default) k xs.toAltSeq.items past i).head? = some j)
    (hseed : firstSeedFrom xs.toAltSeq.items i = some seed)
    (hw : Center.window? xs.toAltSeq.items seed j = some zMax)
    (hlv : xs.toAltSeq.items[j]? = some leave)
    (hguard_xs : ∀ t, j ≤ t → ∀ s, xs.toAltSeq.items[t]? = some s → zMax.zZone.hull.hi < s.range.lo) :
    K ≤ zMax.zZone.hull.hi ↔
      ∀ (ys : Zigzag P),
        xs.toAltSeq.items <+: ys.toAltSeq.items →
        (∀ t, j ≤ t → ∀ s, ys.toAltSeq.items[t]? = some s → zMax.zZone.hull.hi < s.range.lo) →
        ∀ t seg, j ≤ t → ys.toAltSeq.items[t]? = some seg →
          callIntrinsic K seg.zigEnd - callIntrinsic K leave.zigEnd = seg.zigEnd - leave.zigEnd := by
  constructor
  · intro hK ys hpre hguard t seg ht hseg
    exact ((r1_call_replicates_under_protection hpre hx hseed hw hlv hguard hK).2 t ht seg hseg).2.2.2
  · intro hall
    by_contra hnot
    have hgt : zMax.zZone.hull.hi < K := lt_of_not_ge hnot
    obtain ⟨ys, hpre, hguard, _, t, seg, ht, hseg, hbrk, _⟩ :=
      r1_strike_gt_GG_breaks_replication_dense hx hseed hw hlv hguard_xs hgt
    exact hbrk (hall ys hpre hguard t seg ht hseg)

end R1

/-! ## R2 与 O2 时间引理：结构失效首次可观察前缀上的状态与持仓对照 -/

section R2

variable {P : Type u} [LinearOrder P]

/-- **O2 时间引理一（改写首次可观察前缀精确刻画，任意段列）**：
若 `xs <+: ys` 上首块切点由 `j` 改写为 `j' ≠ j`，则：
1. 对一切满足 `xs.length ≤ t < j'` 的中间前缀 `ys.take t`，首块切点仍保持为 `j`（尚未观察到改写）；
2. 在前缀 `ys.take j'` 上，首块切点首次变为 `j'`（且已获原规则确认）。 -/
theorem o2_first_rewrite_prefix_exact {xs ys : List (Seg P)} (hpre : xs <+: ys)
    {k i j j' : Nat} {past : List Nat}
    (hx : winners (carryNineRule CarryNineParams.default) k xs past i = [j])
    (hy : winners (carryNineRule CarryNineParams.default) k ys past i = [j'])
    (hne : j' ≠ j) :
    xs.length < j' ∧ j' ≤ ys.length ∧
    (∀ t, xs.length ≤ t → t < j' →
      winners (carryNineRule CarryNineParams.default) k (ys.take t) past i = [j]) ∧
    winners (carryNineRule CarryNineParams.default) k (ys.take j') past i = [j'] := by
  obtain ⟨w, hww, hcase⟩ := rewrite_dichotomy hpre hx
  rw [hy] at hww
  injection hww with hwEq
  subst hwEq
  rcases hcase with rfl | ⟨hgt_xs, _, seed, zMax, leave, hseed, hj3, hj9, hzw, hlv, hnot,
      hpull, hbew, hsc2, _⟩
  · exact False.elim (hne rfl)
  · have hj'le : j' ≤ ys.length :=
      (carryNine_contracts CarryNineParams.default k ys past i j' (by simp [carryNineRule, hsc2])).2
    have hcls_min : ∀ u < j', carryClass CarryNineParams.default ys past i u ≠ some 1 := by
      rcases carryScore_default_cases hsc2 with ⟨_, h0⟩ | ⟨_, h12⟩
      · cases h0
      · rcases h12 with h1 | ⟨_, hmin⟩
        · cases h1
        · exact hmin
    have htake_pre_x : ∀ t, xs.length ≤ t → xs <+: ys.take t := by
      intro t ht
      obtain ⟨r, rfl⟩ := hpre
      refine ⟨r.take (t - xs.length), ?_⟩
      rw [List.take_append, List.take_of_length_le ht]
    have hfirst_before : ∀ t, xs.length ≤ t → t < j' →
        winners (carryNineRule CarryNineParams.default) k (ys.take t) past i = [j] := by
      intro t ht hlt
      have hpx : xs <+: ys.take t := htake_pre_x t ht
      have hpy : ys.take t <+: ys := List.take_prefix t ys
      obtain ⟨w1, hw1, hcase1⟩ := rewrite_dichotomy hpx hx
      rcases hcase1 with rfl | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hsc2_t, _⟩
      · exact hw1
      · exfalso
        have hw1_le : w1 ≤ (ys.take t).length :=
          (carryNine_contracts CarryNineParams.default k (ys.take t) past i w1
            (by simp [carryNineRule, hsc2_t])).2
        have hw1_lt : w1 < j' := by
          have : (ys.take t).length ≤ t := List.length_take_le t ys; omega
        have hcls_t1 : carryClass CarryNineParams.default (ys.take t) past i w1 = some 1 := by
          rcases carryScore_default_cases hsc2_t with ⟨_, h0⟩ | ⟨h1, _⟩
          · cases h0
          · exact h1
        have hseed_t : firstSeedFrom (ys.take t) i = some seed := firstSeedFrom_prefix hpx hseed
        have hcls_y1 : carryClass CarryNineParams.default ys past i w1 = some 1 :=
          (carryClass_eq_one_prefix hpy (p := CarryNineParams.default) (i := i)
            (by simpa [carrySeed?, carryStart, CarryNineParams.default] using hseed_t) hw1_le).mpr hcls_t1
        exact hcls_min w1 hw1_lt hcls_y1
    have hat_j' : winners (carryNineRule CarryNineParams.default) k (ys.take j') past i = [j'] := by
      have hpx : xs <+: ys.take j' := htake_pre_x j' (by omega)
      have hpy : ys.take j' <+: ys := List.take_prefix j' ys
      have hseed_j' : firstSeedFrom (ys.take j') i = some seed := firstSeedFrom_prefix hpx hseed
      have hlen_j' : j' ≤ (ys.take j').length := by simp [List.length_take, hj'le]
      have hcls_y1 : carryClass CarryNineParams.default ys past i j' = some 1 := by
        rcases carryScore_default_cases hsc2 with ⟨_, h0⟩ | ⟨h1, _⟩
        · cases h0
        · exact h1
      have hcls_j'1 : carryClass CarryNineParams.default (ys.take j') past i j' = some 1 :=
        (carryClass_eq_one_prefix hpy (p := CarryNineParams.default) (i := i)
          (by simpa [carrySeed?, carryStart, CarryNineParams.default] using hseed_j') hlen_j').mp hcls_y1
      have hsc_j'2 : carryScore CarryNineParams.default (ys.take j') past i j' = some 2 := by
        have hno : ((List.range j').any fun u =>
            carryClass CarryNineParams.default (ys.take j') past i u == some 1) = false := by
          apply Bool.eq_false_iff.mpr
          intro ha
          obtain ⟨u, hu, hcu⟩ := List.any_eq_true.mp ha
          have hult : u < j' := List.mem_range.mp hu
          have huy := (carryClass_eq_one_prefix hpy (p := CarryNineParams.default) (i := i)
            (by simpa [carrySeed?, carryStart, CarryNineParams.default] using hseed_j') (by omega)).mpr
            (beq_iff_eq.mp hcu)
          exact hcls_min u hult huy
        simp [carryScore, hcls_j'1, hno]
      have hij' : i < j' :=
        (carryNine_contracts CarryNineParams.default k ys past i j' (by simp [carryNineRule, hsc2])).1
      have hmem_j' : (j', 2) ∈ (carryNineRule CarryNineParams.default).ends k (ys.take j') past i :=
        ranked_mem (carryNineRule CarryNineParams.default) hij' hlen_j' hsc_j'2
      have hpref_j' : (carryNineRule CarryNineParams.default).preferred k (ys.take j') past i j' = true := by
        unfold BlockRule.preferred
        simp only [carryNineRule, hsc_j'2, hij', hlen_j', and_self, decide_true, Bool.true_and]
        apply List.all_eq_true.mpr
        intro e he
        exact decide_eq_true (carryScore_le_two (mem_ends _ k (ys.take j') he).2.2)
      have hwin_mem : j' ∈ winners (carryNineRule CarryNineParams.default) k (ys.take j') past i :=
        List.mem_map.mpr ⟨(j', 2), List.mem_filter.mpr ⟨hmem_j', hpref_j'⟩, rfl⟩
      have hlen1 : (winners (carryNineRule CarryNineParams.default) k (ys.take j') past i).length = 1 := by
        simpa [winners] using carry_det k (ys.take j') past i (List.ne_nil_of_mem hmem_j')
      obtain ⟨w, hw'⟩ := List.length_eq_one_iff.mp hlen1
      rw [hw'] at hwin_mem ⊢
      simp only [List.mem_singleton] at hwin_mem
      subst hwin_mem
      rfl
    exact ⟨hgt_xs, hj'le, hfirst_before, hat_j'⟩

/-- **O2 时间引理二（一般段列版，双向）**：
若 `xs <+: ys` 上首块切点由 `j` 改写为 `j' ≠ j`，`firstSeedFrom xs i = some seed`、
`Center.window? xs seed j = some zMax`，则在首次改写前缀 `ys.take j'` 上：
1. 必存在回试段起的段下标 `t`（`j ≤ t < j'`）使 `ys[t]` 的低点不高于 `GG = zMax.zZone.hull.hi`；
2. 对偶地，也必存在回试段起的段下标 `t'`（`j ≤ t' < j'`）使 `ys[t']` 的高点不低于 `DD = zMax.zZone.hull.lo`。 -/
theorem o2_first_rewrite_touches_GG_seg {xs ys : List (Seg P)} (hpre : xs <+: ys)
    {k i seed j j' : Nat} {past : List Nat} {zMax : Center P}
    (hx : winners (carryNineRule CarryNineParams.default) k xs past i = [j])
    (hy : winners (carryNineRule CarryNineParams.default) k ys past i = [j'])
    (hne : j' ≠ j)
    (hseed : firstSeedFrom xs i = some seed)
    (hw : Center.window? xs seed j = some zMax) :
    (∃ t s, j ≤ t ∧ t < j' ∧ ys[t]? = some s ∧ s.range.lo ≤ zMax.zZone.hull.hi) ∧
    (∃ t s, j ≤ t ∧ t < j' ∧ ys[t]? = some s ∧ zMax.zZone.hull.lo ≤ s.range.hi) := by
  obtain ⟨w, hww, hcase⟩ := rewrite_dichotomy hpre hx
  rw [hy] at hww; injection hww with hwEq; subst hwEq
  rcases hcase with rfl | ⟨_, _, seed', z', leave, hseed', _, _, hzw', hlv', hnot', hpull, _, _, _⟩
  · exact False.elim (hne rfl)
  · rw [hseed] at hseed'; injection hseed' with hsEq; subst hsEq
    rw [hw] at hzw'; injection hzw' with hzEq; subst hzEq
    have hjle := (window?_info hw).2.2.2.1
    have hjlt : j < xs.length := (List.getElem?_eq_some_iff.mp hlv').1
    have hzy : Center.window? ys seed j = some zMax := by rw [window?_prefix hpre hjle, hw]
    have hlvy : ys[j]? = some leave := by rw [← getElem?_of_prefix hpre hjlt, hlv']
    constructor
    · by_contra hno
      push Not at hno
      have hfalse := earlyTimingPullback_false_of_above_GG (t := j') hzy hlvy hnot'
        (fun idx hge hlt s hget => hno idx s hge hlt hget)
      rw [hfalse] at hpull; cases hpull
    · by_contra hno
      push Not at hno
      have hfalse := earlyTimingPullback_false_of_below_DD (t := j') hzy hlvy hnot'
        (fun idx hge hlt s hget => hno idx s hge hlt hget)
      rw [hfalse] at hpull; cases hpull

/-- **O2 时间引理三（`Zigzag P` 端点版，向上离开）**：
在 `xs ys : Zigzag P` 上，若首块在 `j` 处向上脱核（`zMax.leavesUp leave`）且在 `ys` 上被改写为 `j' ≠ j`，
则在首次观察到改写的前缀 `ys.take j'` 内，存在回试段起的段下标 `t`（`j ≤ t < j'`）
使得段终点 `seg.zigEnd ≤ zMax.zZone.hull.hi`（以段端点计已触及平值或实值/价外边界 `GG`）。 -/
theorem o2_first_rewrite_touches_GG_endpoint_zigzag {xs ys : Zigzag P}
    (hpre : xs.toAltSeq.items <+: ys.toAltSeq.items)
    {k i seed j j' : Nat} {past : List Nat} {zMax : Center P} {leave : Seg P}
    (hx : winners (carryNineRule CarryNineParams.default) k xs.toAltSeq.items past i = [j])
    (hy : winners (carryNineRule CarryNineParams.default) k ys.toAltSeq.items past i = [j'])
    (hne : j' ≠ j)
    (hseed : firstSeedFrom xs.toAltSeq.items i = some seed)
    (hw : Center.window? xs.toAltSeq.items seed j = some zMax)
    (hlv : xs.toAltSeq.items[j]? = some leave)
    (hup : zMax.leavesUp leave) :
    ∃ t seg, j ≤ t ∧ t < j' ∧ ys.toAltSeq.items[t]? = some seg ∧
      seg.zigEnd ≤ zMax.zZone.hull.hi := by
  obtain ⟨⟨t, s, hjt, htj', hget, hlo⟩, _⟩ :=
    o2_first_rewrite_touches_GG_seg hpre hx hy hne hseed hw
  have hjle := (window?_info hw).2.2.2.1
  have hge3 := (window?_info hw).2.2.1
  have hjlt_x : j < xs.toAltSeq.items.length := (List.getElem?_eq_some_iff.mp hlv).1
  obtain ⟨sPrev, hprev_x, _, hov_prev⟩ := window?_getElem?_overlaps hw (t := j - 1) (by omega) (by omega)
  have hja0 := zigzag_joinedAltPair xs (i := j - 1) (by omega)
  have hprev_eq : xs.toAltSeq.items[j - 1]'(by omega) = sPrev := by
    rw [List.getElem?_eq_getElem (by omega)] at hprev_x; exact Option.some.inj hprev_x
  have hlv_eq : xs.toAltSeq.items[j]'hjlt_x = leave := by
    rw [List.getElem?_eq_getElem hjlt_x] at hlv; exact Option.some.inj hlv
  have hja0' : JoinedAltPair sPrev leave := by
    simpa only [show j - 1 + 1 = j by omega, hprev_eq, hlv_eq] using hja0
  have hlv_down : leave.dir = .down := (leavesUp_thirdBuyEvent_of_joinedAlt hov_prev hup hja0').2.1
  cases hd : s.dir with
  | down =>
    exact ⟨t, s, hjt, htj', hget, by simpa [Seg.zigEnd, hd] using hlo⟩
  | up =>
    have hgt_j : j < t := by
      by_contra hle
      have hteq : t = j := by omega
      subst hteq
      have hlvy : ys.toAltSeq.items[t]? = some leave := by rw [← getElem?_of_prefix hpre hjlt_x, hlv]
      rw [hlvy] at hget; injection hget with hseq; subst hseq
      rw [hlv_down] at hd; cases hd
    have ht_lt : t < ys.toAltSeq.items.length := (List.getElem?_eq_some_iff.mp hget).1
    have hpred_lt : t - 1 < ys.toAltSeq.items.length := by omega
    let sPred := ys.toAltSeq.items[t - 1]'hpred_lt
    have hpred_get : ys.toAltSeq.items[t - 1]? = some sPred := List.getElem?_eq_getElem hpred_lt
    have hs_eq : ys.toAltSeq.items[t]'ht_lt = s := by
      rw [List.getElem?_eq_getElem ht_lt] at hget; exact Option.some.inj hget
    have hja := zigzag_joinedAltPair ys (i := t - 1) (by omega)
    have hjoin : sPred.zigEnd = s.zigStart := by
      simpa only [show t - 1 + 1 = t by omega, hs_eq] using hja.2
    refine ⟨t - 1, sPred, by omega, by omega, hpred_get, ?_⟩
    rw [hjoin]
    simpa [Seg.zigStart, hd] using hlo

end R2

section R2Comparison

variable {P : Type u} [AddCommGroup P] [LinearOrder P] [IsOrderedAddMonoid P]

/-- **R2 主定理（结构失效首次可观察时刻的两个持仓对照，任意有序加法群 `P`）**：
在 `xs ys : Zigzag P` 上，若首块在 `j` 处向上脱核（回试段 `leave = xs[j]`，入场价 `p := leave.zigEnd`）
并在 `ys` 上改写为 `j' ≠ j`，则在改写第一次可观察的前缀 `ys.take j'` 上：
1. `ys.take j'` 确为首个观察到改写的最短前缀（`xs.length ≤ t < j'` 上仍为 `j`）；
2. 存在回试段起的段下标 `t`（`j ≤ t < j'`）与端点价 `s = seg.zigEnd` 满足：
   - `s ≤ GG`（已触及或跌破行权价 `GG = zMax.zZone.hull.hi`）；
   - **替代看涨期权**：内在价值 `callIntrinsic GG s = 0`（已到平值或价外）；
   - **持正股者**：自入场价 `p` 起的回撤至少为 `p - GG`（`p - GG ≤ p - s`）；
   - 若入场时非价外（`GG ≤ p`），看涨内在价值回撤封顶于 `p - GG`，较正股少承受的下方亏损精确为 `GG - s ≥ 0`。 -/
theorem r2_rewrite_call_vs_stock_comparison {xs ys : Zigzag P}
    (hpre : xs.toAltSeq.items <+: ys.toAltSeq.items)
    {k i seed j j' : Nat} {past : List Nat} {zMax : Center P} {leave : Seg P}
    (hx : winners (carryNineRule CarryNineParams.default) k xs.toAltSeq.items past i = [j])
    (hy : winners (carryNineRule CarryNineParams.default) k ys.toAltSeq.items past i = [j'])
    (hne : j' ≠ j)
    (hseed : firstSeedFrom xs.toAltSeq.items i = some seed)
    (hw : Center.window? xs.toAltSeq.items seed j = some zMax)
    (hlv : xs.toAltSeq.items[j]? = some leave)
    (hup : zMax.leavesUp leave) :
    (∀ t, xs.toAltSeq.items.length ≤ t → t < j' →
      winners (carryNineRule CarryNineParams.default) k (ys.toAltSeq.items.take t) past i = [j]) ∧
    winners (carryNineRule CarryNineParams.default) k (ys.toAltSeq.items.take j') past i = [j'] ∧
    ∃ t seg, j ≤ t ∧ t < j' ∧ ys.toAltSeq.items[t]? = some seg ∧
      seg.zigEnd ≤ zMax.zZone.hull.hi ∧
      callIntrinsic zMax.zZone.hull.hi seg.zigEnd = 0 ∧
      leave.zigEnd - zMax.zZone.hull.hi ≤ leave.zigEnd - seg.zigEnd ∧
      (zMax.zZone.hull.hi ≤ leave.zigEnd →
        callIntrinsic zMax.zZone.hull.hi leave.zigEnd - callIntrinsic zMax.zZone.hull.hi seg.zigEnd =
          leave.zigEnd - zMax.zZone.hull.hi ∧
        (leave.zigEnd - seg.zigEnd) -
          (callIntrinsic zMax.zZone.hull.hi leave.zigEnd - callIntrinsic zMax.zZone.hull.hi seg.zigEnd) =
          zMax.zZone.hull.hi - seg.zigEnd) := by
  obtain ⟨_, _, hbefore, hat⟩ := o2_first_rewrite_prefix_exact hpre hx hy hne
  obtain ⟨t, seg, hjt, htj', hget, hle⟩ :=
    o2_first_rewrite_touches_GG_endpoint_zigzag hpre hx hy hne hseed hw hlv hup
  refine ⟨hbefore, hat, t, seg, hjt, htj', hget, hle, callIntrinsic_eq_zero_of_le hle,
    sub_le_sub_left hle leave.zigEnd, fun hp => callIntrinsic_drawdown_cap hp hle⟩

end R2Comparison

/-- **R2 锐度见证（7 段平值 `= GG` 即触发改写）**：
在 7 段折线 `r2EqGGRewriteWit7`（`[1, 0, 1, 0, 3, 2, 3, 1]`）上，5 段前缀首块尾为 `j = 4`（`GG = 1`），
7 段全长改写为 `j' = 7`，且 `[4, 7)` 内各段低点最小恰为 `1 = GG`（无任何段严格低于 `GG`）。 -/
theorem r2_eq_GG_rewrite_witness :
    winners (carryNineRule CarryNineParams.default) 0 (r2EqGGRewriteWit7.toAltSeq.items.take 5) [] 0 = [4] ∧
    winners (carryNineRule CarryNineParams.default) 0 r2EqGGRewriteWit7.toAltSeq.items [] 0 = [7] ∧
    ∃ zMax, Center.window? r2EqGGRewriteWit7.toAltSeq.items 0 4 = some zMax ∧
      zMax.zZone.hull.hi = 1 ∧
      ((r2EqGGRewriteWit7.toAltSeq.items.extract 4 7).all fun s => decide (1 ≤ s.range.lo)) = true := by
  have hk : (match Center.window? r2EqGGRewriteWit7.toAltSeq.items 0 4 with
    | some zMax => zMax.zZone.hull.hi == 1
    | none => false) = true := by decide +kernel
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  cases hz : Center.window? r2EqGGRewriteWit7.toAltSeq.items 0 4 with
  | none => simp [hz] at hk
  | some zMax =>
    simp only [hz, beq_iff_eq] at hk
    exact ⟨zMax, rfl, hk, by decide +kernel⟩

/-! ## R3：趋势确立后全程价内（Z 段与非 Z 段分核，双起扫口径 `k + 1` 与 `k + 2`） -/

section R3

variable {P : Type u} [LinearOrder P]

/-- **R3 主定理一（Z 段全程严格高于 `GG`，两种起扫口径共用，任意段列）**：
只要 `relPos z.zZone next.zZone = .separatedUp`，则后枢所有 Z 段 `s ∈ next.zSegs`
均满足 `z.zZone.hull.hi < s.range.lo`（两端点 `zigStart` 与 `zigEnd` 均严格高于 `GG`）。 -/
theorem r3_separatedUp_zSegs_all_gt_GG {z next : Center P}
    (hsep : relPos z.zZone next.zZone = .separatedUp) :
    ∀ s ∈ next.zSegs,
      z.zZone.hull.hi < s.range.lo ∧
      z.zZone.hull.hi < s.zigStart ∧
      z.zZone.hull.hi < s.zigEnd := by
  have hall := (relPos_separatedUp_iff_forall_zSegs_gt z next).mp hsep
  intro s hs
  have hlo := hall s hs
  exact ⟨hlo, lt_of_lt_of_le hlo (seg_endpoints_ge_lo s).1, lt_of_lt_of_le hlo (seg_endpoints_ge_lo s).2⟩

/-- 辅助引理：在 `Zigzag P` 上，若 `Center.window? ys n m = some next` 且 `relPos z.zZone next.zZone = .separatedUp`，
则窗口 `[n, m)` 内除可能为偶长末段 `m - 1` 外的所有段（含全部内部非 Z 段）均严格高于 `GG`；
若 `(m - n) % 2 = 1` 或 `next.a.dir = .down`，则连末段 `m - 1` 也严格高于 `GG`！ -/
theorem zigzag_separatedUp_window_segs_gt_GG (ys : Zigzag P) {z next : Center P} {n m : Nat}
    (hwn : Center.window? ys.toAltSeq.items n m = some next)
    (hsep : relPos z.zZone next.zZone = .separatedUp) :
    (∀ t, n ≤ t → t + 1 < m → ∀ s, ys.toAltSeq.items[t]? = some s → z.zZone.hull.hi < s.range.lo) ∧
    (((m - n) % 2 = 1 ∨ next.a.dir = .down) →
      ∀ t, n ≤ t → t < m → ∀ s, ys.toAltSeq.items[t]? = some s → z.zZone.hull.hi < s.range.lo) := by
  obtain ⟨_, _, hge3, hmle, _⟩ := window?_info hwn
  have hzSeg_gt := (relPos_separatedUp_iff_forall_zSegs_gt z next).mp hsep
  have hna := window?_a_eq hwn
  -- 辅助：偶数偏移段必属 `next.zSegs`，故严格高于 GG
  have heven_gt : ∀ t, n ≤ t → t < m → (t - n) % 2 = 0 →
      ∀ s, ys.toAltSeq.items[t]? = some s → z.zZone.hull.hi < s.range.lo := by
    intro t ht1 ht2 hev s hs
    obtain ⟨s', hs', hcov, _⟩ := window?_getElem?_overlaps hwn ht1 ht2
    rw [hs] at hs'; injection hs' with hseq; subst hseq
    have ht_lt : t < ys.toAltSeq.items.length := by omega
    have hs_val : ys.toAltSeq.items[t]'ht_lt = s := by
      rw [List.getElem?_eq_getElem ht_lt] at hs; exact Option.some.inj hs
    have hdir : s.dir = next.a.dir := by
      rw [hna, ← hs_val]
      exact (altSeq_dir_eq_of_even_diff ys.toAltSeq (by omega) ht_lt ht1 hev).symm
    exact hzSeg_gt s ((mem_zSegs_iff next s).mpr ⟨hcov, hdir⟩)
  -- 辅助：奇数偏移内部段（`t + 1 < m`）两端夹在相邻 Z 段 `t - 1` 与 `t + 1` 之间，必严格高于 GG
  have hodd_inner_gt : ∀ t, n ≤ t → t + 1 < m → (t - n) % 2 = 1 →
      ∀ s, ys.toAltSeq.items[t]? = some s → z.zZone.hull.hi < s.range.lo := by
    intro t ht1 ht2 hodd s hs
    have ht_lt : t < ys.toAltSeq.items.length := by omega
    have hs_val : ys.toAltSeq.items[t]'ht_lt = s := by
      rw [List.getElem?_eq_getElem ht_lt] at hs; exact Option.some.inj hs
    cases hd : s.dir with
    | up =>
      have hpred_lt : t - 1 < ys.toAltSeq.items.length := by omega
      let sPrev := ys.toAltSeq.items[t - 1]'hpred_lt
      have hprev_gt : z.zZone.hull.hi < sPrev.range.lo :=
        heven_gt (t - 1) (by omega) (by omega) (by omega) sPrev (List.getElem?_eq_getElem hpred_lt)
      have hja := zigzag_joinedAltPair ys (i := t - 1) (by omega)
      have hjoin : sPrev.zigEnd = s.zigStart := by
        simpa only [show t - 1 + 1 = t by omega, hs_val] using hja.2
      have hlo : s.range.lo = sPrev.zigEnd := by simpa [Seg.zigStart, hd] using hjoin.symm
      rw [hlo]
      exact lt_of_lt_of_le hprev_gt (seg_endpoints_ge_lo sPrev).2
    | down =>
      have hnext_lt : t + 1 < ys.toAltSeq.items.length := by omega
      let sNext := ys.toAltSeq.items[t + 1]'hnext_lt
      have hnext_gt : z.zZone.hull.hi < sNext.range.lo :=
        heven_gt (t + 1) (by omega) ht2 (by omega) sNext (List.getElem?_eq_getElem hnext_lt)
      have hja := zigzag_joinedAltPair ys (i := t) hnext_lt
      have hjoin : s.zigEnd = sNext.zigStart := by simpa only [hs_val] using hja.2
      have hlo : s.range.lo = sNext.zigStart := by simpa [Seg.zigEnd, hd] using hjoin
      rw [hlo]
      exact lt_of_lt_of_le hnext_gt (seg_endpoints_ge_lo sNext).1
  constructor
  · intro t ht1 ht2 s hs
    rcases Nat.mod_two_eq_zero_or_one (t - n) with hev | hodd
    · exact heven_gt t ht1 (by omega) hev s hs
    · exact hodd_inner_gt t ht1 ht2 hodd s hs
  · intro hcond t ht1 ht2 s hs
    rcases Nat.mod_two_eq_zero_or_one (t - n) with hev | hodd
    · exact heven_gt t ht1 ht2 hev s hs
    · by_cases hlt : t + 1 < m
      · exact hodd_inner_gt t ht1 hlt hodd s hs
      · have hteq : t = m - 1 := by omega
        rcases hcond with hlen_odd | hdown
        · exfalso; omega
        · -- `next.a.dir = .down` 且 `t - n` 为奇数 ⟹ `s.dir = .up`，低点等于前一条 Z 段 `t - 1` 的终点
          have ht_lt : t < ys.toAltSeq.items.length := by omega
          have hpred_lt : t - 1 < ys.toAltSeq.items.length := by omega
          let sPrev := ys.toAltSeq.items[t - 1]'hpred_lt
          have hprev_gt : z.zZone.hull.hi < sPrev.range.lo :=
            heven_gt (t - 1) (by omega) (by omega) (by omega) sPrev (List.getElem?_eq_getElem hpred_lt)
          have hprev_dir : sPrev.dir = next.a.dir := by
            rw [hna]
            exact (altSeq_dir_eq_of_even_diff ys.toAltSeq (by omega) hpred_lt (by omega) (by omega)).symm
          have hja := zigzag_joinedAltPair ys (i := t - 1) (by omega)
          have hs_val : ys.toAltSeq.items[t]'ht_lt = s := by
            rw [List.getElem?_eq_getElem ht_lt] at hs; exact Option.some.inj hs
          have hs_up : s.dir = .up := by
            cases hd : s.dir with
            | up => rfl
            | down =>
              have hne := hja.1
              have hne' : sPrev.dir ≠ s.dir := by
                simpa only [show t - 1 + 1 = t by omega, hs_val] using hne
              rw [hprev_dir, hdown, hd] at hne'
              exact False.elim (hne' rfl)
          have hjoin : sPrev.zigEnd = s.zigStart := by
            simpa only [show t - 1 + 1 = t by omega, hs_val] using hja.2
          have hlo : s.range.lo = sPrev.zigEnd := by simpa [Seg.zigStart, hs_up] using hjoin.symm
          rw [hlo]
          exact lt_of_lt_of_le hprev_gt (seg_endpoints_ge_lo sPrev).2

/-- **R3 主定理二（主线 `k + 1` 口径，趋势确立后全段精确条件）**：
在 `Zigzag P` 上，三类向上离开确立后按 `firstSeedFrom ys (k + 1) = some n` 扫描到首个后枢
`Center.window? ys n m = some next`，若 `relPos z.zZone next.zZone = .separatedUp`，则：
1. 从回试段 `k + 1` 至 `m - 1` 的全部段（含回试段 `ys[k + 1]`、全部 Z 段与全部内部非 Z 段）均严格高于 `GG`；
2. 若 `n = k + 1` 或 `(m - n) % 2 = 1`（避开 `n = k + 2` 且后枢偶长的末段向下非 Z 段），
   则从回试段 `k + 1` 至后枢结束 `m` 的**所有段**（含全部 Z 段与非 Z 段）全部严格高于 `GG`。 -/
theorem r3_k1_separatedUp_all_except_even_last_gt_GG (ys : Zigzag P)
    {z next : Center P} {k n m : Nat}
    (hdep : z.departureIndex? .up ys.toAltSeq.items = some k)
    (hfn : firstSeedFrom ys.toAltSeq.items (k + 1) = some n)
    (hwn : Center.window? ys.toAltSeq.items n m = some next)
    (hsep : relPos z.zZone next.zZone = .separatedUp) :
    (∀ t, k + 1 ≤ t → t + 1 < m → ∀ s, ys.toAltSeq.items[t]? = some s → z.zZone.hull.hi < s.range.lo) ∧
    ((n = k + 1 ∨ (m - n) % 2 = 1) →
      ∀ t, k + 1 ≤ t → t < m → ∀ s, ys.toAltSeq.items[t]? = some s → z.zZone.hull.hi < s.range.lo) := by
  have hdep_take : z.departureIndex? .up (ys.toAltSeq.items.take ys.toAltSeq.items.length) = some k := by
    simpa [List.take_length] using hdep
  obtain ⟨_, _, hn_mem, _, _, back, _, hbk, hbuy, hna_lo⟩ :=
    zigzag_departure_up_next_geometry ys (List.prefix_refl _) hdep_take hfn hwn
  have hna_gt : z.zZone.hull.hi < next.a.range.lo :=
    (r3_separatedUp_zSegs_all_gt_GG hsep next.a (a_mem_zSegs next)).1
  have hbk_gt : z.zZone.hull.hi < back.range.lo := hna_lo ▸ hna_gt
  obtain ⟨hwin_inner, hwin_all⟩ := zigzag_separatedUp_window_segs_gt_GG ys hwn hsep
  constructor
  · intro t ht1 ht2 s hs
    rcases hn_mem with rfl | rfl
    · exact hwin_inner t ht1 ht2 s hs
    · by_cases hteq : t = k + 1
      · subst hteq; rw [hbk] at hs; injection hs with hseq; subst hseq; exact hbk_gt
      · exact hwin_inner t (by omega) ht2 s hs
  · intro hcond t ht1 ht2 s hs
    rcases hn_mem with rfl | rfl
    · have hna_dn : next.a.dir = .down := by
        have hna := window?_a_eq hwn
        have hbk_lt : k + 1 < ys.toAltSeq.items.length := (List.getElem?_eq_some_iff.mp hbk).1
        have hbk_val : ys.toAltSeq.items[k + 1]'hbk_lt = back := by
          rw [List.getElem?_eq_getElem hbk_lt] at hbk; exact Option.some.inj hbk
        rw [hna, hbk_val]; exact hbuy.2.1
      exact hwin_all (Or.inr hna_dn) t ht1 ht2 s hs
    · have hodd : (m - (k + 2)) % 2 = 1 := by
        rcases hcond with h | h
        · omega
        · exact h
      by_cases hteq : t = k + 1
      · subst hteq; rw [hbk] at hs; injection hs with hseq; subst hseq; exact hbk_gt
      · exact hwin_all (Or.inl hodd) t (by omega) ht2 s hs

/-- **R3 主定理三（Z-5 `k + 2` 口径，趋势确立后全段精确条件）**：
在 `Zigzag P` 上，三类向上离开确立后按 `firstSeedFrom ys (k + 2) = some n` 扫描到首个后枢
`Center.window? ys n m = some next`，若 `relPos z.zZone next.zZone = .separatedUp`，则：
1. 从回试段 `k + 1` 至 `m - 1` 的全部段（含回试段 `ys[k + 1]`、连接段 `ys[k + 2]` 与全部内部非 Z 段）均严格高于 `GG`；
2. 若 `n = k + 3` 或 `(m - n) % 2 = 1`（避开 `n = k + 2` 且后枢偶长的末段向下非 Z 段），
   则从回试段 `k + 1` 至后枢结束 `m` 的**所有段**（含全部 Z 段与非 Z 段）全部严格高于 `GG`。 -/
theorem r3_k2_separatedUp_all_except_even_last_gt_GG (ys : Zigzag P)
    {z next : Center P} {k n m : Nat}
    (hdep : z.departureIndex? .up ys.toAltSeq.items = some k)
    (hfn : firstSeedFrom ys.toAltSeq.items (k + 2) = some n)
    (hwn : Center.window? ys.toAltSeq.items n m = some next)
    (hsep : relPos z.zZone next.zZone = .separatedUp) :
    (∀ t, k + 1 ≤ t → t + 1 < m → ∀ s, ys.toAltSeq.items[t]? = some s → z.zZone.hull.hi < s.range.lo) ∧
    ((n = k + 3 ∨ (m - n) % 2 = 1) →
      ∀ t, k + 1 ≤ t → t < m → ∀ s, ys.toAltSeq.items[t]? = some s → z.zZone.hull.hi < s.range.lo) := by
  obtain ⟨hn_mem, _⟩ := zigzag_k2_post_departure_n_eq_k2_core_shift_up ys hdep hfn hwn
  have hna_gt : z.zZone.hull.hi < next.a.range.lo :=
    (r3_separatedUp_zSegs_all_gt_GG hsep next.a (a_mem_zSegs next)).1
  obtain ⟨hwin_inner, hwin_all⟩ := zigzag_separatedUp_window_segs_gt_GG ys hwn hsep
  have hk2_lt : k + 2 < ys.toAltSeq.items.length := by
    have := (window?_info hwn).2.2.1; have := (window?_info hwn).2.2.2.1; omega
  obtain ⟨back, seg2, hbk, hseg2, hd_bk, hd_s2, hlo_s2, _⟩ :=
    zigzag_departure_up_k2_seg_props ys hdep hk2_lt
  rcases hn_mem with rfl | rfl
  · -- `n = k + 2`
    have hna := window?_a_eq hwn
    have hs2_val : ys.toAltSeq.items[k + 2]'hk2_lt = seg2 := by
      rw [List.getElem?_eq_getElem hk2_lt] at hseg2; exact Option.some.inj hseg2
    have hbk_gt : z.zZone.hull.hi < back.range.lo := by
      rw [← hlo_s2, ← hs2_val, ← hna]; exact hna_gt
    constructor
    · intro t ht1 ht2 s hs
      by_cases hteq : t = k + 1
      · subst hteq; rw [hbk] at hs; injection hs with hseq; subst hseq; exact hbk_gt
      · exact hwin_inner t (by omega) ht2 s hs
    · intro hcond t ht1 ht2 s hs
      have hodd : (m - (k + 2)) % 2 = 1 := by
        rcases hcond with h | h
        · omega
        · exact h
      by_cases hteq : t = k + 1
      · subst hteq; rw [hbk] at hs; injection hs with hseq; subst hseq; exact hbk_gt
      · exact hwin_all (Or.inl hodd) t (by omega) ht2 s hs
  · -- `n = k + 3`：因 `k+2, k+3, k+4` 不成核，`seg3.lo < seg4.hi < seg2.lo = back.lo`，故 `GG < seg3.lo < back.lo`
    have hk3_lt : k + 3 < ys.toAltSeq.items.length := by
      have := (window?_info hwn).2.2.1; have := (window?_info hwn).2.2.2.1; omega
    have hk4_lt : k + 4 < ys.toAltSeq.items.length := by
      have := (window?_info hwn).2.2.1; have := (window?_info hwn).2.2.2.1; omega
    let seg3 := ys.toAltSeq.items[k + 3]'hk3_lt
    let seg4 := ys.toAltSeq.items[k + 4]'hk4_lt
    have hs2_val : ys.toAltSeq.items[k + 2]'hk2_lt = seg2 := by
      rw [List.getElem?_eq_getElem hk2_lt] at hseg2; exact Option.some.inj hseg2
    have hja23 := zigzag_joinedAltPair ys (i := k + 2) hk3_lt
    have hja34 := zigzag_joinedAltPair ys (i := k + 3) hk4_lt
    have hd_s3 : seg3.dir = .down := by
      cases hd : seg3.dir with
      | down => rfl
      | up =>
        have hne := hja23.1; rw [hs2_val, hd_s2] at hne
        exact False.elim (hne (by simpa [seg3] using hd.symm))
    have hd_s4 : seg4.dir = .up := by
      cases hd : seg4.dir with
      | up => rfl
      | down =>
        have hne := hja34.1; change seg3.dir ≠ seg4.dir at hne
        rw [hd_s3, hd] at hne; exact False.elim (hne rfl)
    have hhi23 : seg2.range.hi = seg3.range.hi := by
      have hj := hja23.2; rw [hs2_val] at hj
      simpa [Seg.zigEnd, Seg.zigStart, hd_s2, hd_s3, seg3] using hj
    have hlo34 : seg3.range.lo = seg4.range.lo := by
      have hj := hja34.2; change seg3.zigEnd = seg4.zigStart at hj
      simpa [Seg.zigEnd, Seg.zigStart, hd_s3, hd_s4] using hj
    have hno_seed2 : Center.CanSeedCenter ys.toAltSeq.items (k + 2) = false := by
      rw [← window3_isSome_iff_canSeed]
      exact (firstSeedFrom_props hfn).2.2.2 (k + 2) le_rfl (by omega)
    have hgt_sb : min (min seg2.range.hi seg3.range.hi) seg4.range.hi <
        max (max seg2.range.lo seg3.range.lo) seg4.range.lo := by
      unfold Center.CanSeedCenter Center.seedBounds at hno_seed2
      rw [List.getElem?_eq_getElem hk2_lt, List.getElem?_eq_getElem hk3_lt,
          List.getElem?_eq_getElem hk4_lt] at hno_seed2
      simp only [decide_eq_false_iff_not, not_le] at hno_seed2
      simpa [hs2_val, seg3, seg4] using hno_seed2
    have hs4hi_lt_s2lo : seg4.range.hi < seg2.range.lo := by
      by_contra hge
      have hle : seg2.range.lo ≤ seg4.range.hi := le_of_not_gt hge
      have hok : max (max seg2.range.lo seg3.range.lo) seg4.range.lo ≤
          min (min seg2.range.hi seg3.range.hi) seg4.range.hi := by
        rw [← hhi23, ← hlo34]
        have hs3_ord : seg3.range.lo ≤ seg2.range.hi := by rw [hhi23]; exact seg3.range.ordered
        have hs4_ord : seg3.range.lo ≤ seg4.range.hi := by rw [hlo34]; exact seg4.range.ordered
        exact max_le (max_le (le_min (le_min seg2.range.ordered seg2.range.ordered) hle)
          (le_min (le_min hs3_ord hs3_ord) hs4_ord))
          (le_min (le_min hs3_ord hs3_ord) hs4_ord)
      exact not_lt_of_ge hok hgt_sb
    have hna : next.a = seg3 := window?_a_eq hwn
    have hs3_gt : z.zZone.hull.hi < seg3.range.lo := by rwa [← hna]
    have hs2_gt : z.zZone.hull.hi < seg2.range.lo :=
      lt_trans hs3_gt (lt_of_le_of_lt (hlo34 ▸ seg4.range.ordered) hs4hi_lt_s2lo)
    have hbk_gt : z.zZone.hull.hi < back.range.lo := hlo_s2 ▸ hs2_gt
    have hna_dn : next.a.dir = .down := by rw [hna]; exact hd_s3
    have hall_from_k1 : ∀ t, k + 1 ≤ t → t < m → ∀ s, ys.toAltSeq.items[t]? = some s →
        z.zZone.hull.hi < s.range.lo := by
      intro t ht1 ht2 s hs
      by_cases h1 : t = k + 1
      · subst h1; rw [hbk] at hs; injection hs with hseq; subst hseq; exact hbk_gt
      · by_cases h2 : t = k + 2
        · subst h2; rw [hseg2] at hs; injection hs with hseq; subst hseq; exact hs2_gt
        · exact hwin_all (Or.inr hna_dn) t (by omega) ht2 s hs
    exact ⟨fun t ht1 ht2 s hs => hall_from_k1 t ht1 (by omega) s hs, fun _ => hall_from_k1⟩

/-- **R3 主定理四（扩张必触及 `GG`，`k + 1` 与 `k + 2` 两种起扫口径统一定理）**：
在 `Zigzag P` 上，三类向上离开确立后，无论从 `k + 1` 还是 `k + 2` 起扫（`k + 1 ≤ n`），
若首个后枢 `Center.window? ys n m = some next` 与前枢满足 `relPos z.zZone next.zZone = .expansionUp`
（事实上只要 `relPos z.zZone next.zZone ≠ .separatedUp`），
则必存在 `t ∈ [k + 1, m)` 使段终点 `seg.zigEnd ≤ z.zZone.hull.hi`（行权价 `GG` 的看涨已到平值或价外）。 -/
theorem r3_expansionUp_exists_endpoint_le_GG (ys : Zigzag P)
    {z next : Center P} {k n m : Nat}
    (hdep : z.departureIndex? .up ys.toAltSeq.items = some k)
    (hn_ge : k + 1 ≤ n)
    (hwn : Center.window? ys.toAltSeq.items n m = some next)
    (hnot_sep : relPos z.zZone next.zZone ≠ .separatedUp) :
    ∃ t seg, k + 1 ≤ t ∧ t < m ∧ ys.toAltSeq.items[t]? = some seg ∧
      seg.zigEnd ≤ z.zZone.hull.hi := by
  have hex : ∃ s ∈ next.zSegs, s.range.lo ≤ z.zZone.hull.hi := by
    by_contra hno
    push Not at hno
    exact hnot_sep ((relPos_separatedUp_iff_forall_zSegs_gt z next).mpr hno)
  obtain ⟨s, hs_z, hlo⟩ := hex
  have hs_cov : s ∈ next.cover := (zSegs_sublist next).subset hs_z
  obtain ⟨t, ht1, ht2, hget⟩ := mem_window?_cover_exists_idx hwn hs_cov
  have hdep_take : z.departureIndex? .up (ys.toAltSeq.items.take ys.toAltSeq.items.length) = some k := by
    simpa [List.take_length] using hdep
  obtain ⟨_, _, _, back, _, hbk, hbuy⟩ :=
    departureIndex?_imp_window?_and_dep (List.prefix_refl ys.toAltSeq.items) hdep_take
  cases hd : s.dir with
  | down =>
    exact ⟨t, s, by omega, ht2, hget, by simpa [Seg.zigEnd, hd] using hlo⟩
  | up =>
    have hgt : k + 1 < t := by
      by_contra hle
      have hteq : t = k + 1 := by omega
      subst hteq
      rw [hbk] at hget; injection hget with hseq; subst hseq
      rw [hbuy.2.1] at hd; cases hd
    have ht_lt : t < ys.toAltSeq.items.length := (List.getElem?_eq_some_iff.mp hget).1
    have hpred_lt : t - 1 < ys.toAltSeq.items.length := by omega
    let sPred := ys.toAltSeq.items[t - 1]'hpred_lt
    have hpred_get : ys.toAltSeq.items[t - 1]? = some sPred := List.getElem?_eq_getElem hpred_lt
    have hs_val : ys.toAltSeq.items[t]'ht_lt = s := by
      rw [List.getElem?_eq_getElem ht_lt] at hget; exact Option.some.inj hget
    have hja := zigzag_joinedAltPair ys (i := t - 1) (by omega)
    have hjoin : sPred.zigEnd = s.zigStart := by
      simpa only [show t - 1 + 1 = t by omega, hs_val] using hja.2
    refine ⟨t - 1, sPred, by omega, by omega, hpred_get, ?_⟩
    rw [hjoin]
    simpa [Seg.zigStart, hd] using hlo

end R3

/-! ## R4：滚动行权价单调与复制锁利 -/

section R4

variable {P : Type u} [LinearOrder P]

/-- **R4 引理一（单步 `GG` 严格递增，任意线性序 `P`）**：
若两中枢满足 `relPos z₁.zZone z₂.zZone = .separatedUp`，则 `z₁.zZone.hull.hi < z₂.zZone.hull.hi`
（前枢 `GG <` 后枢 `GG`）；下跌对偶 `.separatedDown` 下 `z₂.zZone.hull.lo < z₁.zZone.hull.lo`（`DD` 严格递减）。 -/
theorem r4_separatedUp_GG_strict_mono_step {z₁ z₂ : Center P}
    (hsep : relPos z₁.zZone z₂.zZone = .separatedUp) :
    z₁.zZone.hull.hi < z₂.zZone.hull.hi := by
  have hgu : gapUp z₁.zZone.hull z₂.zZone.hull := (relPos_separatedUp_iff z₁.zZone z₂.zZone).mp hsep
  exact lt_of_lt_of_le hgu z₂.zZone.hull.ordered

/-- **R4 引理一（下跌对偶，`DD` 严格递减）**。 -/
theorem r4_separatedDown_DD_strict_anti_step {z₁ z₂ : Center P}
    (hsep : relPos z₁.zZone z₂.zZone = .separatedDown) :
    z₂.zZone.hull.lo < z₁.zZone.hull.lo := by
  have hgd : gapDown z₁.zZone.hull z₂.zZone.hull := by
    unfold relPos at hsep
    split at hsep
    · cases hsep
    · split at hsep
      · assumption
      · split at hsep
        · cases hsep
        · split at hsep <;> cases hsep
  exact lt_of_le_of_lt z₂.zZone.hull.ordered hgd

/-- **R4 主定理一（链式滚动行权价严格递增，任意线性序 `P`）**：
对任意连续若干个两两满足 `relPos z_m.zZone z_{m+1}.zZone = .separatedUp` 的中枢列 `zs`，
其行权价序列 `zs.map (fun z => z.zZone.hull.hi)` 严格递增（既是 `IsChain (· < ·)`，也是 `Pairwise (· < ·)`）。 -/
theorem r4_separatedUp_chain_GG_strict_mono (zs : List (Center P))
    (hch : zs.IsChain (fun a b => relPos a.zZone b.zZone = .separatedUp)) :
    (zs.map (fun z => z.zZone.hull.hi)).IsChain (· < ·) ∧
    (zs.map (fun z => z.zZone.hull.hi)).Pairwise (· < ·) := by
  have hlt : (zs.map (fun z => z.zZone.hull.hi)).IsChain (· < ·) := by
    induction zs with
    | nil => simp
    | cons a tl ih =>
      cases tl with
      | nil => simp
      | cons b rest =>
        obtain ⟨hab, htail⟩ := List.isChain_cons_cons.mp hch
        exact List.isChain_cons_cons.mpr ⟨r4_separatedUp_GG_strict_mono_step hab, ih htail⟩
  exact ⟨hlt, List.isChain_iff_pairwise.mp hlt⟩

end R4

section R4Lockin

variable {P : Type u} [AddCommGroup P] [LinearOrder P] [IsOrderedAddMonoid P]

/-- **R4 主定理二（滚动复制与锁利，任意有序加法群 `P`）**：
两中枢满足 `relPos z₁.zZone z₂.zZone = .separatedUp` 时，把替代看涨行权价从 `GG₁` 滚动至 `GG₂`：
1. 行权价严格上移 `GG₁ < GG₂`；
2. 对 `z₂` 保护区内的任意端点 `s > GG₂` 与新入场价 `p₂ > GG₂`，新看涨继续严格价内并 1:1 复制正股变动；
3. 同一端点 `s > GG₂` 上，旧看涨与新看涨的内在价值之差精确等于锁定差额 `GG₂ - GG₁ > 0`。 -/
theorem r4_roll_replication_and_lockin {z₁ z₂ : Center P}
    (hsep : relPos z₁.zZone z₂.zZone = .separatedUp) {p₂ s : P}
    (hp₂ : z₂.zZone.hull.hi < p₂) (hs : z₂.zZone.hull.hi < s) :
    z₁.zZone.hull.hi < z₂.zZone.hull.hi ∧
    0 < callIntrinsic z₂.zZone.hull.hi s ∧
    callIntrinsic z₂.zZone.hull.hi s - callIntrinsic z₂.zZone.hull.hi p₂ = s - p₂ ∧
    callIntrinsic z₁.zZone.hull.hi s - callIntrinsic z₂.zZone.hull.hi s =
      z₂.zZone.hull.hi - z₁.zZone.hull.hi ∧
    0 < z₂.zZone.hull.hi - z₁.zZone.hull.hi := by
  have hlt := r4_separatedUp_GG_strict_mono_step hsep
  have hs1 : z₁.zZone.hull.hi < s := lt_trans hlt hs
  refine ⟨hlt, callIntrinsic_pos_of_lt hs,
    callIntrinsic_replicates_of_le (le_of_lt hp₂) (le_of_lt hs), ?_, sub_pos.mpr hlt⟩
  rw [callIntrinsic_of_le (le_of_lt hs1), callIntrinsic_of_le (le_of_lt hs)]
  exact sub_sub_sub_cancel_left z₁.zZone.hull.hi z₂.zZone.hull.hi s

end R4Lockin

/-! ## R3 与 R4 的最短内核反例见证 -/

/-- R3 9 段非 Z 末段跌破 `GG` 见证（`k + 1` 与 `k + 2` 口径同时命中）。 -/
theorem r3_nonZ_dip_wit9_kernel :
    ∃ z next lastSeg,
      Center.window? r3NonZDipWit9.toAltSeq.items 0 4 = some z ∧
      z.departureIndex? .up r3NonZDipWit9.toAltSeq.items = some 3 ∧
      firstSeedFrom r3NonZDipWit9.toAltSeq.items 4 = some 5 ∧
      firstSeedFrom r3NonZDipWit9.toAltSeq.items 5 = some 5 ∧
      Center.window? r3NonZDipWit9.toAltSeq.items 5 9 = some next ∧
      relPos z.zZone next.zZone = .separatedUp ∧
      r3NonZDipWit9.toAltSeq.items[8]? = some lastSeg ∧
      lastSeg.zigEnd ≤ z.zZone.hull.hi := by
  have hk : (match Center.window? r3NonZDipWit9.toAltSeq.items 0 4,
      Center.window? r3NonZDipWit9.toAltSeq.items 5 9,
      r3NonZDipWit9.toAltSeq.items[8]? with
    | some z, some next, some lastSeg =>
      (z.departureIndex? .up r3NonZDipWit9.toAltSeq.items == some 3) &&
      (relPos z.zZone next.zZone == .separatedUp) &&
      decide (lastSeg.zigEnd ≤ z.zZone.hull.hi)
    | _, _, _ => false) = true := by decide +kernel
  cases hz : Center.window? r3NonZDipWit9.toAltSeq.items 0 4 with
  | none => simp [hz] at hk
  | some z =>
    cases hn : Center.window? r3NonZDipWit9.toAltSeq.items 5 9 with
    | none => simp [hz, hn] at hk
    | some next =>
      cases hl : r3NonZDipWit9.toAltSeq.items[8]? with
      | none => simp [hz, hn, hl] at hk
      | some lastSeg =>
        simp only [hz, hn, hl, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hk
        exact ⟨z, next, lastSeg, rfl, hk.1.1, by decide +kernel, by decide +kernel, rfl, hk.1.2, rfl, hk.2⟩

/-- R4 7 段 `expansionUp` 打断滚动导致 `GG₂ < GG₁` 见证。 -/
theorem r4_expansionUp_gg_lt_wit7_kernel :
    ∃ z₁ z₂,
      Center.window? r4ExpansionUpGGLtWit7.toAltSeq.items 0 4 = some z₁ ∧
      z₁.departureIndex? .up r4ExpansionUpGGLtWit7.toAltSeq.items = some 3 ∧
      firstSeedFrom r4ExpansionUpGGLtWit7.toAltSeq.items 4 = some 4 ∧
      Center.window? r4ExpansionUpGGLtWit7.toAltSeq.items 4 7 = some z₂ ∧
      relPos z₁.zZone z₂.zZone = .expansionUp ∧
      z₂.zZone.hull.hi < z₁.zZone.hull.hi := by
  have hk : (match Center.window? r4ExpansionUpGGLtWit7.toAltSeq.items 0 4,
      Center.window? r4ExpansionUpGGLtWit7.toAltSeq.items 4 7 with
    | some z₁, some z₂ =>
      (z₁.departureIndex? .up r4ExpansionUpGGLtWit7.toAltSeq.items == some 3) &&
      (relPos z₁.zZone z₂.zZone == .expansionUp) &&
      decide (z₂.zZone.hull.hi < z₁.zZone.hull.hi)
    | _, _ => false) = true := by decide +kernel
  cases hz1 : Center.window? r4ExpansionUpGGLtWit7.toAltSeq.items 0 4 with
  | none => simp [hz1] at hk
  | some z₁ =>
    cases hz2 : Center.window? r4ExpansionUpGGLtWit7.toAltSeq.items 4 7 with
    | none => simp [hz1, hz2] at hk
    | some z₂ =>
      simp only [hz1, hz2, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hk
      exact ⟨z₁, z₂, rfl, hk.1.1, by decide +kernel, rfl, hk.1.2, hk.2⟩

end

end ChanLab.Tower
