module

public import ChanLab.Proved.Tower.GGRewrite
public import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Group.Basic
import Mathlib.Algebra.Order.Group.DenselyOrdered
import Chan.Proofs.CenterBasics
import Chan.Proofs.OrderIntervals

/-! # 看涨替代的行权价、回撤与滚动复制

R1 给出保护区内可精确复制的最高行权价 GG；R2 比较首次改写时的两种持仓，
R4 给出上移行权价后的复制与锁利。首次改写的前缀、端点及中枢间 GG 的次序见 `Tower.GGRewrite`。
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

end

end ChanLab.Tower
