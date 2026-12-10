module

public import ChanLab.Proved.Tower.TrendFormingReliability
import Chan.Proofs.AltBasics
import Chan.Proofs.CenterBasics
import Chan.Proofs.InterfaceLaws
import Chan.Proofs.OrderIntervals
import Chan.Proofs.TrendTypeBasics

/-!
# 三买后价格重心上移：主线 `k + 1` 与定义正本 Z-5 `k + 2` 双口径定理（#2634 猜想第三批庚 O4，供 #2732 第 2 问）

本模块针对第三类离开确立后首个后枢核与前枢核的相对高低（价格重心是否严格上移，即后 `ZD >` 前 `ZG`），
对比主线 `firstSeedFrom (k + 1)` 与定义正本 Z-5 `firstSeedFrom (k + 2)` 两种起扫口径，证明：

1. **主线 `k + 1` 口径无条件成立**（`zigzag_k1_post_departure_core_shift_up` / `_down`）：
   在任意 `Zigzag P` 上，三类向上离开 `z.departureIndex? .up ys = some k` 确立后，
   按 `firstSeedFrom ys (k + 1) = some n` 扫描到的首个后枢的任意合法窗口 `next`
   （无论与前枢呈 `.separatedUp` 还是 `.expansionUp`），恒满足 `gapUp z.core next.core`（`z.core.hi < next.core.lo`）；
   下跌对偶恒满足 `gapDown z.core next.core`（`next.core.hi < z.core.lo`）。
2. **Z-5 `k + 2` 口径的精确二分与边界**（`zigzag_k2_post_departure_n_eq_k2_core_shift_up` /
   `zigzag_k2_post_departure_never_separatedDown`）：
   在 `Zigzag P` 上，`firstSeedFrom ys (k + 2) = some n` 必落在 `{k + 2, k + 3}`：
   - 若 `n = k + 2`（即 `ys[k + 2..k + 5)` 可三段成核），因 `next.a.range.lo = back.range.lo > z.core.hi`，
     仍恒满足 `gapUp z.core next.core`；
   - 若 `n = k + 3`（即 `ys[k + 2..k + 5)` 不成核），重心上移可能失效并产生 `.coresOverlap` 或 `.expansionDown`
     （9 段最短反例见本文件内核见证与 `Refuted/Tower/Z5ScanCoreShiftUp.lean`）；
   - 即便重心上移失效，三类向上离开后在 `k + 2` 口径下仍永不出现 `.separatedDown`
     （向下离开对偶永不出现 `.separatedUp`）。
-/

namespace ChanLab.Tower

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open Chan.Proofs.AltBasics Chan.Proofs.CanonicalTower Chan.Proofs.CenterBasics
open Chan.Proofs.InterfaceLaws Chan.Proofs.OrderIntervals Chan.Proofs.TrendTypeBasics

universe u

@[expose] public section

/-- 9 段最短反例（Z-5 `k + 2` 口径出现 `.coresOverlap`，`seed = 0, zStop = 4, k = 3, n2 = 6`）。 -/
def z5CoresOverlapWit9 : Zigzag Nat :=
  ⟨⟨prices [1, 0, 1, 0, 3, 2, 3, 0, 1, 0], by decide +kernel⟩, by decide +kernel⟩

/-- 9 段最短反例（Z-5 `k + 2` 口径出现 `.expansionDown`，`seed = 0, zStop = 4, k = 3, n2 = 6`）。 -/
def z5ExpansionDownWit9 : Zigzag Nat :=
  ⟨⟨prices [2, 0, 3, 2, 4, 3, 4, 0, 1, 0], by decide +kernel⟩, by decide +kernel⟩

end

public section

variable {P : Type u} [LinearOrder P]

/-! ## 一、主线 `k + 1` 口径：重心严格上移（及下跌对偶） -/

/-- **O4 主定理一（主线 `k + 1` 口径，上涨）**：
在任意 `Zigzag P` 上，三类向上离开 `z.departureIndex? .up ys = some k` 确立后，
按主线 `firstSeedFrom ys (k + 1) = some n` 所得首个后枢的任意合法窗口 `next`
（无论趋势确立 `.separatedUp` 还是扩张 `.expansionUp`），其核均严格高于前枢核：
`z.core.hi < next.core.lo`（后 `ZD >` 前 `ZG`）。 -/
theorem zigzag_k1_post_departure_core_shift_up (ys : Zigzag P)
    {z next : Center P} {k n m : Nat}
    (hdep : z.departureIndex? .up ys.toAltSeq.items = some k)
    (hfn : firstSeedFrom ys.toAltSeq.items (k + 1) = some n)
    (hwn : Center.window? ys.toAltSeq.items n m = some next) :
    gapUp z.core next.core := by
  have hdep_take : z.departureIndex? .up (ys.toAltSeq.items.take ys.toAltSeq.items.length) = some k := by
    simpa [List.take_length] using hdep
  exact (zigzag_departure_up_next_geometry ys (List.prefix_refl _) hdep_take hfn hwn).2.2.2.1

/-- **O4 主定理一（主线 `k + 1` 口径，下跌对偶）**：
在任意 `Zigzag P` 上，三类向下离开确立后，按 `firstSeedFrom ys (k + 1) = some n` 所得首个后枢
任意合法窗口 `next` 的核均严格低于前枢核：`next.core.hi < z.core.lo`（后 `ZG <` 前 `ZD`）。 -/
theorem zigzag_k1_post_departure_core_shift_down (ys : Zigzag P)
    {z next : Center P} {k n m : Nat}
    (hdep : z.departureIndex? .down ys.toAltSeq.items = some k)
    (hfn : firstSeedFrom ys.toAltSeq.items (k + 1) = some n)
    (hwn : Center.window? ys.toAltSeq.items n m = some next) :
    gapDown z.core next.core := by
  have hdep' : z.dual.departureIndex? .up (dualZigzag ys).toAltSeq.items = some k := by
    change z.dual.departureIndex? .up (ys.toAltSeq.items.map dualSeg) = some k
    rw [departureIndex?_dual]; exact hdep
  have hfn' : firstSeedFrom (dualZigzag ys).toAltSeq.items (k + 1) = some n := by
    change firstSeedFrom (ys.toAltSeq.items.map dualSeg) (k + 1) = some n
    rw [firstSeedFrom_dual]; exact hfn
  have hwn' : Center.window? (dualZigzag ys).toAltSeq.items n m = some next.dual := by
    change Center.window? (ys.toAltSeq.items.map dualSeg) n m = some next.dual
    rw [window?_dual, hwn]; rfl
  have hgap := zigzag_k1_post_departure_core_shift_up (dualZigzag ys) hdep' hfn' hwn'
  have hz_hi : z.dual.core.hi = OrderDual.toDual z.core.lo := by
    have h := congrArg CoreHull.core (zZone_dual z)
    rw [zZone_core] at h
    rw [h]
    simp only [dualCoreHull, zZone_core]
    rfl
  have hn_lo : next.dual.core.lo = OrderDual.toDual next.core.hi := by
    have h := congrArg CoreHull.core (zZone_dual next)
    rw [zZone_core] at h
    rw [h]
    simp only [dualCoreHull, zZone_core]
    rfl
  unfold gapUp at hgap
  rw [hz_hi, hn_lo] at hgap
  exact OrderDual.toDual_lt_toDual.mp hgap

/-! ## 二、定义正本 Z-5 `k + 2` 口径：精确条件与无反向分离定理 -/

/-- 辅助引理：在 `Zigzag P` 上，`z.departureIndex? .up ys = some k` 且 `ys[k + 2]` 存在时，
`ys[k + 2]` 必向上且其低点等于回试段 `ys[k + 1]` 的低点，从而严格高于 `z.core.hi`。 -/
theorem zigzag_departure_up_k2_seg_props (ys : Zigzag P) {z : Center P} {k : Nat}
    (hdep : z.departureIndex? .up ys.toAltSeq.items = some k)
    (hk2 : k + 2 < ys.toAltSeq.items.length) :
    ∃ back seg2,
      ys.toAltSeq.items[k + 1]? = some back ∧
      ys.toAltSeq.items[k + 2]? = some seg2 ∧
      back.dir = .down ∧
      seg2.dir = .up ∧
      seg2.range.lo = back.range.lo ∧
      z.core.hi < seg2.range.lo := by
  have hdep_take : z.departureIndex? .up (ys.toAltSeq.items.take ys.toAltSeq.items.length) = some k := by
    simpa [List.take_length] using hdep
  obtain ⟨_, _, _, back, _, hbk, hbuy⟩ :=
    departureIndex?_imp_window?_and_dep (List.prefix_refl ys.toAltSeq.items) hdep_take
  have hbk_lt : k + 1 < ys.toAltSeq.items.length := by omega
  have hbk_val : ys.toAltSeq.items[k + 1]'hbk_lt = back := by
    rw [List.getElem?_eq_getElem hbk_lt] at hbk; exact Option.some.inj hbk
  let seg2 := ys.toAltSeq.items[k + 2]'hk2
  have hseg2_get : ys.toAltSeq.items[k + 2]? = some seg2 := List.getElem?_eq_getElem hk2
  have hja := zigzag_joinedAltPair ys (i := k + 1) hk2
  have hd_bk : back.dir = .down := hbuy.2.1
  have hd_s2 : seg2.dir = .up := by
    cases hd : seg2.dir with
    | up => rfl
    | down =>
      have hne := hja.1
      rw [hbk_val, hd_bk] at hne
      exact False.elim (hne (by simpa [seg2] using hd.symm))
  have hjoin : back.zigEnd = seg2.zigStart := by
    simpa [hbk_val, seg2] using hja.2
  have hlo_eq : seg2.range.lo = back.range.lo := by
    simpa [Seg.zigEnd, Seg.zigStart, hd_bk, hd_s2] using hjoin.symm
  exact ⟨back, seg2, hbk, hseg2_get, hd_bk, hd_s2, hlo_eq, hlo_eq ▸ hbuy.2.2⟩

/-- **O4 主定理二（Z-5 `k + 2` 口径，精确成核条件，上涨）**：
在 `Zigzag P` 上按 `firstSeedFrom ys (k + 2) = some n` 起扫，必有 `n = k + 2 ∨ n = k + 3`；
且只要 `n = k + 2`（即 `k + 2` 处直接三段成核），任意后枢窗口 `next` 仍恒满足 `gapUp z.core next.core`。 -/
theorem zigzag_k2_post_departure_n_eq_k2_core_shift_up (ys : Zigzag P)
    {z next : Center P} {k n m : Nat}
    (hdep : z.departureIndex? .up ys.toAltSeq.items = some k)
    (hfn : firstSeedFrom ys.toAltSeq.items (k + 2) = some n)
    (hwn : Center.window? ys.toAltSeq.items n m = some next) :
    (n = k + 2 ∨ n = k + 3) ∧ (n = k + 2 → gapUp z.core next.core) := by
  have hcases : n = k + 2 ∨ n = k + 3 := by
    rcases zigzag_firstSeedFrom_le_succ ys hfn with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  refine ⟨hcases, ?_⟩
  intro hn
  subst hn
  have hk2 : k + 2 < ys.toAltSeq.items.length := by
    have := (window?_info hwn).2.2.1
    have := (window?_info hwn).2.2.2.1
    omega
  obtain ⟨_, seg2, _, hseg2, _, _, _, hgt⟩ := zigzag_departure_up_k2_seg_props ys hdep hk2
  have hna := window?_a_eq hwn
  have hseg2_val : ys.toAltSeq.items[k + 2]'hk2 = seg2 := by
    rw [List.getElem?_eq_getElem hk2] at hseg2; exact Option.some.inj hseg2
  have hsub := (seed_contains_core next).1
  rw [hna, hseg2_val] at hsub
  exact lt_of_lt_of_le hgt hsub.1

/-- **O4 主定理三（Z-5 `k + 2` 口径永不出现反向分离，上涨）**：
在 `Zigzag P` 上，三类向上离开确立后，即便按 `firstSeedFrom ys (k + 2) = some n` 起扫落入 `n = k + 3`
导致重心上移失效，首个后枢任意窗口 `next` 也永不出现 `.separatedDown`
（即五类 `RelPos` 中至多出现 `.separatedUp`、`.expansionUp`、`.coresOverlap`、`.expansionDown` 四类）。 -/
theorem zigzag_k2_post_departure_never_separatedDown (ys : Zigzag P)
    {z next : Center P} {k n m : Nat}
    (hdep : z.departureIndex? .up ys.toAltSeq.items = some k)
    (hfn : firstSeedFrom ys.toAltSeq.items (k + 2) = some n)
    (hwn : Center.window? ys.toAltSeq.items n m = some next) :
    relPos z.zZone next.zZone ≠ .separatedDown := by
  obtain ⟨hcases, hshift⟩ := zigzag_k2_post_departure_n_eq_k2_core_shift_up ys hdep hfn hwn
  rcases hcases with rfl | rfl
  · have hgap := hshift rfl
    have hzc : gapUp z.zZone.core next.zZone.core := by rwa [zZone_core, zZone_core]
    rcases relPos_up_of_core_gapUp hzc with h | h <;> simp [h]
  · have hk3 : k + 3 < ys.toAltSeq.items.length := by
      have := (window?_info hwn).2.2.1
      have := (window?_info hwn).2.2.2.1
      omega
    obtain ⟨_, seg2, _, hseg2, _, hd2, _, hgt2⟩ :=
      zigzag_departure_up_k2_seg_props ys hdep (by omega)
    have hseg2_val : ys.toAltSeq.items[k + 2]'(by omega) = seg2 := by
      rw [List.getElem?_eq_getElem (by omega)] at hseg2; exact Option.some.inj hseg2
    have hja := zigzag_joinedAltPair ys (i := k + 2) hk3
    let seg3 := ys.toAltSeq.items[k + 3]'hk3
    have hd3 : seg3.dir = .down := by
      cases hd : seg3.dir with
      | down => rfl
      | up =>
        have hne := hja.1
        rw [hseg2_val, hd2] at hne
        exact False.elim (hne (by simpa [seg3] using hd.symm))
    have hjoin : seg2.zigEnd = seg3.zigStart := by
      simpa [hseg2_val, seg3] using hja.2
    have hhi_eq : seg3.range.hi = seg2.range.hi := by
      simpa [Seg.zigEnd, Seg.zigStart, hd2, hd3] using hjoin.symm
    have hna : next.a = seg3 := window?_a_eq hwn
    have hna_in : next.zZone.hull.contains next.a.range :=
      zZone_hull_contains_zSegs next next.a (a_mem_zSegs next)
    have hz_in : z.zZone.hull.contains z.core := zZone_hull_contains_core z
    have hlt_lo_hi : z.zZone.hull.lo < next.zZone.hull.hi := by
      have h1 : z.zZone.hull.lo ≤ z.core.hi := le_trans hz_in.1 z.core.ordered
      have h2 : z.core.hi < seg2.range.hi := lt_of_lt_of_le hgt2 seg2.range.ordered
      have h3 : seg2.range.hi ≤ next.zZone.hull.hi := by
        rw [← hhi_eq, ← hna]; exact hna_in.2
      exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)
    intro hsep
    have hgd : gapDown z.zZone.hull next.zZone.hull := by
      unfold relPos at hsep
      split at hsep
      · cases hsep
      · split at hsep
        · assumption
        · split at hsep
          · cases hsep
          · split at hsep <;> cases hsep
    exact not_lt_of_ge (le_of_lt hlt_lo_hi) hgd

/-- **O4 最短反例内核见证（9 段 `.coresOverlap` 与 9 段 `.expansionDown`）**：
证明在定义正本 Z-5 的 `firstSeedFrom (k + 2)` 口径下，9 段即同时存在 `.coresOverlap`
与 `.expansionDown` 两类重心上移失败反例。 -/
theorem o4_z5_k2_min_counterexamples_kernel :
    (∃ z next,
      Center.window? z5CoresOverlapWit9.toAltSeq.items 0 4 = some z ∧
      z.departureIndex? .up z5CoresOverlapWit9.toAltSeq.items = some 3 ∧
      firstSeedFrom z5CoresOverlapWit9.toAltSeq.items 5 = some 6 ∧
      Center.window? z5CoresOverlapWit9.toAltSeq.items 6 9 = some next ∧
      next.core.lo ≤ z.core.hi ∧
      relPos z.zZone next.zZone = .coresOverlap) ∧
    (∃ z next,
      Center.window? z5ExpansionDownWit9.toAltSeq.items 0 4 = some z ∧
      z.departureIndex? .up z5ExpansionDownWit9.toAltSeq.items = some 3 ∧
      firstSeedFrom z5ExpansionDownWit9.toAltSeq.items 5 = some 6 ∧
      Center.window? z5ExpansionDownWit9.toAltSeq.items 6 9 = some next ∧
      next.core.hi < z.core.lo ∧
      relPos z.zZone next.zZone = .expansionDown) := by
  have h1 : (match Center.window? z5CoresOverlapWit9.toAltSeq.items 0 4,
      Center.window? z5CoresOverlapWit9.toAltSeq.items 6 9 with
    | some z, some next =>
      (z.departureIndex? .up z5CoresOverlapWit9.toAltSeq.items == some 3) &&
      (firstSeedFrom z5CoresOverlapWit9.toAltSeq.items 5 == some 6) &&
      decide (next.core.lo ≤ z.core.hi) &&
      (relPos z.zZone next.zZone == .coresOverlap)
    | _, _ => false) = true := by decide +kernel
  have h2 : (match Center.window? z5ExpansionDownWit9.toAltSeq.items 0 4,
      Center.window? z5ExpansionDownWit9.toAltSeq.items 6 9 with
    | some z, some next =>
      (z.departureIndex? .up z5ExpansionDownWit9.toAltSeq.items == some 3) &&
      (firstSeedFrom z5ExpansionDownWit9.toAltSeq.items 5 == some 6) &&
      decide (next.core.hi < z.core.lo) &&
      (relPos z.zZone next.zZone == .expansionDown)
    | _, _ => false) = true := by decide +kernel
  constructor
  · cases hz : Center.window? z5CoresOverlapWit9.toAltSeq.items 0 4 with
    | none => simp [hz] at h1
    | some z =>
      cases hn : Center.window? z5CoresOverlapWit9.toAltSeq.items 6 9 with
      | none => simp [hz, hn] at h1
      | some next =>
        simp only [hz, hn, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
        exact ⟨z, next, rfl, h1.1.1.1, h1.1.1.2, rfl, h1.1.2, h1.2⟩
  · cases hz : Center.window? z5ExpansionDownWit9.toAltSeq.items 0 4 with
    | none => simp [hz] at h2
    | some z =>
      cases hn : Center.window? z5ExpansionDownWit9.toAltSeq.items 6 9 with
      | none => simp [hz, hn] at h2
      | some next =>
        simp only [hz, hn, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h2
        exact ⟨z, next, rfl, h2.1.1.1, h2.1.1.2, rfl, h2.1.2, h2.2⟩

end

end ChanLab.Tower
