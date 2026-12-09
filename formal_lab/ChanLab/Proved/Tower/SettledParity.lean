module

public import ChanLab.Proved.Tower.BlockLengthBounds
public import ChanLab.Proved.Tower.SettledConfirm
import Chan.Proofs.CenterBasics
import Chan.Proofs.OrderIntervals

/-!
# 后枢停延普通块的前枢长度奇偶律与一般扩张定理（#2634 猜想 3）

本模块给出 `isSettledOrdinary` 成立时前枢长度 `j - seed` 必为偶数（只取 4、6、8）的一般原因并证明：

1. **交替方向奇偶引理**（`altSeq_dir_eq_of_even_diff`）：在任意方向交替序列 `AltSeq` 上，
   下标差为偶数的两段方向相同。由此，当前枢最大窗口 `zMax` 长度为奇数（`j - seed` 为奇数）时，
   末覆盖段 `xs[j - 1]` 与成核首段 `xs[seed]` 方向相同，必属 `zMax.zSegs`，
   从而 `zMax.zZone.hull` 包含 `xs[j - 1].range`（延伸至离开极值）；
2. **一般奇数前枢扩张定理**（`zigzag_odd_center_next_seed_expands`）：在 `Zigzag` 上，
   若前枢最大窗口 `Center.window? xs seed j = some zMax` 在 `j` 处脱核（`¬ zMax.extendsWith xs[j]`）
   且前枢长度 `j - seed` 为奇数，则从 `j` 起首个成核点 `n = firstSeedFrom xs j`
   （`n = j` 或 `n = j + 1`）的**任意**后枢窗口 `Center.window? xs n t = some next`
   均满足：核严格分离（与离开方向同侧），而两枢的 `zZone` 波动区间必相交，
   因此 **`expandsWith zMax next = true`**；
3. **奇偶律主定理**（`zigzag_isSettledOrdinary_even_len` / `zigzag_isSettledOrdinary_len_mem`）：
   在 `Zigzag` 上，若 `firstSeedFrom xs i = some seed` 且 `isSettledOrdinary xs i j = true`，
   则 `(j - seed) % 2 = 0`，进而 `j - seed = 4 ∨ j - seed = 6 ∨ j - seed = 8`
   （其中 `j - seed = 3` 另先被猜想 2 的无第三类离开拦截，`5` 与 `7` 被第 2 条的必然扩张拦截）。
-/

namespace ChanLab.Tower

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open Chan.Proofs.CenterBasics Chan.Proofs.OrderIntervals

universe u

public section

variable {P : Type u} [LinearOrder P]

/-- 方向只有两种：两次反向必回到原方向。 -/
theorem dir_eq_of_ne_ne {a b c : Dir} (h1 : a ≠ b) (h2 : b ≠ c) : a = c := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- 窗口首段 `z.a` 等于 `xs[seed]`。 -/
theorem window?_a_eq {xs : List (Seg P)} {seed j : Nat} {z : Center P}
    (hw : Center.window? xs seed j = some z) :
    z.a = xs[seed]'(by have := (window?_info hw).2.2.1; have := (window?_info hw).2.2.2.1; omega) := by
  obtain ⟨_, _, hge3, hle, hext⟩ := window?_info hw
  have hget : z.cover[0]? = (xs.extract seed j)[0]? := congrArg (·[0]?) hext.symm
  rw [List.extract_eq_take_drop, List.getElem?_eq_getElem (by simp [Center.cover]),
      List.getElem?_eq_getElem (by simp [List.length_take, List.length_drop]; omega)] at hget
  simpa [Center.cover, List.getElem_take, List.getElem_drop] using Option.some.inj hget

/-- 窗口第二段 `z.b` 等于 `xs[seed + 1]`。 -/
theorem window?_b_eq {xs : List (Seg P)} {seed j : Nat} {z : Center P}
    (hw : Center.window? xs seed j = some z) :
    z.b = xs[seed + 1]'(by have := (window?_info hw).2.2.1; have := (window?_info hw).2.2.2.1; omega) := by
  obtain ⟨_, _, hge3, hle, hext⟩ := window?_info hw
  have hget : z.cover[1]? = (xs.extract seed j)[1]? := congrArg (·[1]?) hext.symm
  rw [List.extract_eq_take_drop, List.getElem?_eq_getElem (by simp [Center.cover]),
      List.getElem?_eq_getElem (by simp [List.length_take, List.length_drop]; omega)] at hget
  simpa [Center.cover, List.getElem_take, List.getElem_drop] using Option.some.inj hget

/-- 在 `AltSeq` 上，下标相距偶数步的两段方向相同。 -/
theorem altSeq_dir_eq_of_even_diff (s : AltSeq P) {a b : Nat}
    (ha : a < s.items.length) (hb : b < s.items.length)
    (hle : a ≤ b) (heven : (b - a) % 2 = 0) :
    (s.items[a]'ha).dir = (s.items[b]'hb).dir := by
  obtain ⟨k, hk⟩ : ∃ k, b = a + 2 * k := ⟨(b - a) / 2, by omega⟩
  subst hk
  induction k with
  | zero => simp
  | succ m ih =>
    have hm_lt : a + 2 * m < s.items.length := by omega
    have hm1_lt : a + 2 * m + 1 < s.items.length := by omega
    have hchain := List.isChain_iff_getElem.mp s.alternating
    have h1 : (s.items[a + 2 * m]'hm_lt).dir ≠ (s.items[a + 2 * m + 1]'hm1_lt).dir :=
      hchain (a + 2 * m) hm1_lt
    have h2 : (s.items[a + 2 * m + 1]'hm1_lt).dir ≠ (s.items[a + 2 * (m + 1)]'hb).dir := by
      simpa [Nat.mul_add, Nat.add_assoc] using hchain (a + 2 * m + 1) (by omega)
    exact (ih hm_lt (by omega) (by omega)).trans (dir_eq_of_ne_ne h1 h2)

/-- 辅助引理：前枢长度为奇数时，`AltSeq` 上末覆盖段 `xs[j - 1]` 属于 `zMax.zSegs`，
从而 `zMax.zZone.hull` 包含其区间。 -/
theorem altSeq_last_mem_zSegs_of_odd (s : AltSeq P) {seed j : Nat} {zMax : Center P}
    (hw : Center.window? s.items seed j = some zMax)
    (hodd : (j - seed) % 2 = 1) :
    ∃ sPrev, s.items[j - 1]? = some sPrev ∧ sPrev ∈ zMax.zSegs ∧
      zMax.zZone.hull.contains sPrev.range := by
  obtain ⟨_, _, hge3, hle, _⟩ := window?_info hw
  obtain ⟨sPrev, hprev, hmem_cov, _⟩ := window?_getElem?_overlaps hw (t := j - 1) (by omega) (by omega)
  have hza := window?_a_eq hw
  have hsp : sPrev = s.items[j - 1]'(by omega) := by
    rw [List.getElem?_eq_getElem (by omega)] at hprev
    exact (Option.some.inj hprev).symm
  have hdir : sPrev.dir = zMax.a.dir := by
    rw [hza, hsp]
    exact (altSeq_dir_eq_of_even_diff s (a := seed) (b := j - 1) (by omega) (by omega) (by omega)
      (by omega)).symm
  have hmem_z : sPrev ∈ zMax.zSegs := (mem_zSegs_iff zMax sPrev).mpr ⟨hmem_cov, hdir⟩
  exact ⟨sPrev, hprev, hmem_z, zZone_hull_contains_zSegs zMax sPrev hmem_z⟩

/-- 辅助引理（向上脱核后首个后枢核与前枢核严格分离，且后枢首段下沿不超过前枢末段上沿）：
若 `zMax` 在 `j` 处向上脱核，且 `firstSeedFrom xs j = some n`、`Center.window? xs n t = some next`，
则 `gapUp zMax.core next.core` 且 `next.a.range.lo ≤ (xs[j - 1]).range.hi`。 -/
theorem zigzag_next_seed_after_leavesUp (zz : Zigzag P) {seed j n t : Nat}
    {zMax next : Center P} {leave : Seg P}
    (hw : Center.window? zz.toAltSeq.items seed j = some zMax)
    (hlv : zz.toAltSeq.items[j]? = some leave)
    (hup : zMax.leavesUp leave)
    (hfn : firstSeedFrom zz.toAltSeq.items j = some n)
    (hwn : Center.window? zz.toAltSeq.items n t = some next) :
    gapUp zMax.core next.core ∧
      next.a.range.lo ≤ (zz.toAltSeq.items[j - 1]'(by
        have := (window?_info hw).2.2.1; have := (window?_info hw).2.2.2.1; omega)).range.hi := by
  obtain ⟨_, _, hge3, hle, _⟩ := window?_info hw
  have hj_lt : j < zz.toAltSeq.items.length := by
    by_contra h
    rw [List.getElem?_eq_none (by omega)] at hlv; cases hlv
  have hlv_eq : zz.toAltSeq.items[j]'hj_lt = leave := by
    rw [List.getElem?_eq_getElem hj_lt] at hlv; exact Option.some.inj hlv
  obtain ⟨sPrev, hprev, _, hov⟩ := window?_getElem?_overlaps hw (t := j - 1) (by omega) (by omega)
  have hsp_eq : zz.toAltSeq.items[j - 1]'(by omega) = sPrev := by
    rw [List.getElem?_eq_getElem (by omega)] at hprev; exact Option.some.inj hprev
  have hja0 : JoinedAltPair sPrev leave := by
    rw [← hsp_eq, ← hlv_eq]
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ j)] using zigzag_joinedAltPair zz (i := j - 1) (by omega)
  obtain ⟨hd_prev, hd_lv, _⟩ := leavesUp_thirdBuyEvent_of_joinedAlt hov hup hja0
  have hpeak_eq : sPrev.range.hi = leave.range.hi := by
    have hj := hja0.2
    simpa [Seg.zigEnd, Seg.zigStart, hd_prev, hd_lv] using hj
  have hna_eq := window?_a_eq hwn
  rcases zigzag_firstSeedFrom_le_succ zz hfn with rfl | rfl
  · have hna : next.a = leave := by rw [hna_eq, hlv_eq]
    have hsub := (seed_contains_core next).1
    rw [hna] at hsub
    refine ⟨lt_of_lt_of_le hup hsub.1, ?_⟩
    rw [hna, hsp_eq, hpeak_eq]
    exact leave.range.ordered
  · obtain ⟨_, hlen_n, _, hbefore⟩ := firstSeedFrom_props hfn
    have hja1 := zigzag_joinedAltPair zz (i := j) (by omega)
    have hja2 := zigzag_joinedAltPair zz (i := j + 1) (by omega)
    let s1 := zz.toAltSeq.items[j + 1]'(by omega)
    let s2 := zz.toAltSeq.items[j + 2]'(by omega)
    have hd_s1 : s1.dir = .up := by
      cases h : s1.dir with
      | up => rfl
      | down =>
        have hne := hja1.1
        rw [hlv_eq, hd_lv] at hne
        exact False.elim (hne (by simpa [s1] using h.symm))
    have hd_s2 : s2.dir = .down := by
      cases h : s2.dir with
      | down => rfl
      | up =>
        have hne := hja2.1
        change s1.dir ≠ s2.dir at hne
        rw [hd_s1, h] at hne
        exact False.elim (hne rfl)
    have hlo_s1 : s1.range.lo = leave.range.lo := by
      have hj := hja1.2
      rw [hlv_eq] at hj
      simpa [Seg.zigEnd, Seg.zigStart, hd_lv, hd_s1, s1] using hj.symm
    have hhi_s2 : s2.range.hi = s1.range.hi := by
      have hj := hja2.2
      change s1.zigEnd = s2.zigStart at hj
      simpa [Seg.zigEnd, Seg.zigStart, hd_s1, hd_s2] using hj.symm
    have hno_seed_j : Center.CanSeedCenter zz.toAltSeq.items j = false := by
      rw [← window3_isSome_iff_canSeed]
      exact hbefore j le_rfl (by omega)
    have hgt : min (min leave.range.hi s1.range.hi) s2.range.hi <
        max (max leave.range.lo s1.range.lo) s2.range.lo := by
      unfold Center.CanSeedCenter Center.seedBounds at hno_seed_j
      rw [List.getElem?_eq_getElem hj_lt,
          List.getElem?_eq_getElem (by omega : j + 1 < zz.toAltSeq.items.length),
          List.getElem?_eq_getElem (by omega : j + 2 < zz.toAltSeq.items.length)] at hno_seed_j
      simp only [decide_eq_false_iff_not, not_le] at hno_seed_j
      simpa [hlv_eq, s1, s2] using hno_seed_j
    have hlv_lt_s2lo : leave.range.hi < s2.range.lo := by
      by_contra hle_s2
      have hs2_le : s2.range.lo ≤ leave.range.hi := le_of_not_gt hle_s2
      have hmax_le : max (max leave.range.lo s1.range.lo) s2.range.lo ≤
          min (min leave.range.hi s1.range.hi) s2.range.hi := by
        rw [hlo_s1, hhi_s2]
        have hs1_ord : leave.range.lo ≤ s1.range.hi := by rw [← hlo_s1]; exact s1.range.ordered
        have hs2_ord : s2.range.lo ≤ s1.range.hi := by rw [← hhi_s2]; exact s2.range.ordered
        exact max_le (max_le (le_min (le_min leave.range.ordered hs1_ord) hs1_ord)
          (le_min (le_min leave.range.ordered hs1_ord) hs1_ord))
          (le_min (le_min hs2_le hs2_ord) hs2_ord)
      exact not_lt_of_ge hmax_le hgt
    have hnb_eq : next.b = s2 := window?_b_eq hwn
    have hsub_b : s2.range.contains next.core := by
      rw [← hnb_eq]; exact (seed_contains_core next).2.1
    refine ⟨lt_of_lt_of_le (lt_trans (lt_of_lt_of_le hup leave.range.ordered) hlv_lt_s2lo) hsub_b.1, ?_⟩
    rw [hna_eq, hsp_eq, hpeak_eq]
    exact le_trans (le_of_eq hlo_s1) leave.range.ordered

/-- 辅助引理（向下脱核对偶版）：若 `zMax` 在 `j` 处向下脱核，且 `firstSeedFrom xs j = some n`、
`Center.window? xs n t = some next`，则 `gapDown zMax.core next.core` 且 `(xs[j - 1]).range.lo ≤ next.a.range.hi`。 -/
theorem zigzag_next_seed_after_leavesDown (zz : Zigzag P) {seed j n t : Nat}
    {zMax next : Center P} {leave : Seg P}
    (hw : Center.window? zz.toAltSeq.items seed j = some zMax)
    (hlv : zz.toAltSeq.items[j]? = some leave)
    (hdn : zMax.leavesDown leave)
    (hfn : firstSeedFrom zz.toAltSeq.items j = some n)
    (hwn : Center.window? zz.toAltSeq.items n t = some next) :
    gapDown zMax.core next.core ∧
      (zz.toAltSeq.items[j - 1]'(by
        have := (window?_info hw).2.2.1; have := (window?_info hw).2.2.2.1; omega)).range.lo ≤
        next.a.range.hi := by
  obtain ⟨_, _, hge3, hle, _⟩ := window?_info hw
  have hj_lt : j < zz.toAltSeq.items.length := by
    by_contra h
    rw [List.getElem?_eq_none (by omega)] at hlv; cases hlv
  have hlv_eq : zz.toAltSeq.items[j]'hj_lt = leave := by
    rw [List.getElem?_eq_getElem hj_lt] at hlv; exact Option.some.inj hlv
  obtain ⟨sPrev, hprev, _, hov⟩ := window?_getElem?_overlaps hw (t := j - 1) (by omega) (by omega)
  have hsp_eq : zz.toAltSeq.items[j - 1]'(by omega) = sPrev := by
    rw [List.getElem?_eq_getElem (by omega)] at hprev; exact Option.some.inj hprev
  have hja0 : JoinedAltPair sPrev leave := by
    rw [← hsp_eq, ← hlv_eq]
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ j)] using zigzag_joinedAltPair zz (i := j - 1) (by omega)
  obtain ⟨hd_prev, hd_lv, _⟩ := leavesDown_thirdSellEvent_of_joinedAlt hov hdn hja0
  have htrough_eq : sPrev.range.lo = leave.range.lo := by
    have hj := hja0.2
    simpa [Seg.zigEnd, Seg.zigStart, hd_prev, hd_lv] using hj
  have hna_eq := window?_a_eq hwn
  rcases zigzag_firstSeedFrom_le_succ zz hfn with rfl | rfl
  · have hna : next.a = leave := by rw [hna_eq, hlv_eq]
    have hsub := (seed_contains_core next).1
    rw [hna] at hsub
    refine ⟨lt_of_le_of_lt hsub.2 hdn, ?_⟩
    rw [hna, hsp_eq, htrough_eq]
    exact leave.range.ordered
  · obtain ⟨_, hlen_n, _, hbefore⟩ := firstSeedFrom_props hfn
    have hja1 := zigzag_joinedAltPair zz (i := j) (by omega)
    have hja2 := zigzag_joinedAltPair zz (i := j + 1) (by omega)
    let s1 := zz.toAltSeq.items[j + 1]'(by omega)
    let s2 := zz.toAltSeq.items[j + 2]'(by omega)
    have hd_s1 : s1.dir = .down := by
      cases h : s1.dir with
      | down => rfl
      | up =>
        have hne := hja1.1
        rw [hlv_eq, hd_lv] at hne
        exact False.elim (hne (by simpa [s1] using h.symm))
    have hd_s2 : s2.dir = .up := by
      cases h : s2.dir with
      | up => rfl
      | down =>
        have hne := hja2.1
        change s1.dir ≠ s2.dir at hne
        rw [hd_s1, h] at hne
        exact False.elim (hne rfl)
    have hhi_s1 : s1.range.hi = leave.range.hi := by
      have hj := hja1.2
      rw [hlv_eq] at hj
      simpa [Seg.zigEnd, Seg.zigStart, hd_lv, hd_s1, s1] using hj.symm
    have hlo_s2 : s2.range.lo = s1.range.lo := by
      have hj := hja2.2
      change s1.zigEnd = s2.zigStart at hj
      simpa [Seg.zigEnd, Seg.zigStart, hd_s1, hd_s2] using hj.symm
    have hno_seed_j : Center.CanSeedCenter zz.toAltSeq.items j = false := by
      rw [← window3_isSome_iff_canSeed]
      exact hbefore j le_rfl (by omega)
    have hgt : min (min leave.range.hi s1.range.hi) s2.range.hi <
        max (max leave.range.lo s1.range.lo) s2.range.lo := by
      unfold Center.CanSeedCenter Center.seedBounds at hno_seed_j
      rw [List.getElem?_eq_getElem hj_lt,
          List.getElem?_eq_getElem (by omega : j + 1 < zz.toAltSeq.items.length),
          List.getElem?_eq_getElem (by omega : j + 2 < zz.toAltSeq.items.length)] at hno_seed_j
      simp only [decide_eq_false_iff_not, not_le] at hno_seed_j
      simpa [hlv_eq, s1, s2] using hno_seed_j
    have hs2hi_lt_lvlo : s2.range.hi < leave.range.lo := by
      by_contra hle_s2
      have hs2_ge : leave.range.lo ≤ s2.range.hi := le_of_not_gt hle_s2
      have hmax_le : max (max leave.range.lo s1.range.lo) s2.range.lo ≤
          min (min leave.range.hi s1.range.hi) s2.range.hi := by
        rw [hhi_s1, hlo_s2]
        have hs1_ord : s1.range.lo ≤ leave.range.hi := by rw [← hhi_s1]; exact s1.range.ordered
        have hs2_ord : s1.range.lo ≤ s2.range.hi := by rw [← hlo_s2]; exact s2.range.ordered
        exact max_le (max_le (le_min (le_min leave.range.ordered leave.range.ordered) hs2_ge)
          (le_min (le_min hs1_ord hs1_ord) hs2_ord))
          (le_min (le_min hs1_ord hs1_ord) hs2_ord)
      exact not_lt_of_ge hmax_le hgt
    have hnb_eq : next.b = s2 := window?_b_eq hwn
    have hsub_b : s2.range.contains next.core := by
      rw [← hnb_eq]; exact (seed_contains_core next).2.1
    refine ⟨lt_of_le_of_lt hsub_b.2 (lt_trans hs2hi_lt_lvlo (lt_of_le_of_lt leave.range.ordered hdn)), ?_⟩
    rw [hna_eq, hsp_eq, htrough_eq]
    exact le_trans leave.range.ordered (le_of_eq hhi_s1.symm)

/-- **猜想 3 一般扩张定理（主控猜测的精确形式，对一切奇数前枢长度成立）**：
在 `Zigzag` 上，若前枢最大窗口 `Center.window? xs seed j = some zMax` 在 `j` 处脱核
且前枢长度 `j - seed` 为奇数，则从 `j` 起首个成核点 `n = firstSeedFrom xs j` 的任意后枢窗口
`Center.window? xs n t = some next` 必满足 `expandsWith zMax next = true`。 -/
theorem zigzag_odd_center_next_seed_expands (zz : Zigzag P) {seed j n t : Nat}
    {zMax next : Center P} {leave : Seg P}
    (hw : Center.window? zz.toAltSeq.items seed j = some zMax)
    (hlv : zz.toAltSeq.items[j]? = some leave)
    (hnot : ¬ zMax.extendsWith leave)
    (hodd : (j - seed) % 2 = 1)
    (hfn : firstSeedFrom zz.toAltSeq.items j = some n)
    (hwn : Center.window? zz.toAltSeq.items n t = some next) :
    expandsWith zMax next = true := by
  obtain ⟨sPrev, hprev, _, hzhull⟩ := altSeq_last_mem_zSegs_of_odd zz.toAltSeq hw hodd
  have hsp_eq : zz.toAltSeq.items[j - 1]'(by
      have := (window?_info hw).2.2.2.1; have := (window?_info hw).2.2.1; omega) = sPrev := by
    rw [List.getElem?_eq_getElem (by
      have := (window?_info hw).2.2.2.1; have := (window?_info hw).2.2.1; omega)] at hprev
    exact Option.some.inj hprev
  have hna_in : next.zZone.hull.contains next.a.range :=
    zZone_hull_contains_zSegs next next.a (a_mem_zSegs next)
  have hzc : zMax.zZone.core = zMax.core := zZone_core zMax
  have hnc : next.zZone.core = next.core := zZone_core next
  have hz_sub : zMax.zZone.hull.contains zMax.core := zZone_hull_contains_core zMax
  have hn_sub : next.zZone.hull.contains next.core := zZone_hull_contains_core next
  rcases (not_extendsWith_iff_leaves zMax leave).mp hnot with hup | hdn
  · obtain ⟨hgap, hle_peak⟩ := zigzag_next_seed_after_leavesUp zz hw hlv hup hfn hwn
    rw [hsp_eq] at hle_peak
    have hnot_gapUp : ¬ gapUp zMax.zZone.hull next.zZone.hull := by
      intro hg
      have h1 : next.zZone.hull.lo ≤ zMax.zZone.hull.hi :=
        le_trans hna_in.1 (le_trans hle_peak hzhull.2)
      exact not_lt_of_ge h1 hg
    have hnot_gapDn : ¬ gapDown zMax.zZone.hull next.zZone.hull := by
      intro hg
      have h1 : zMax.zZone.hull.lo < next.zZone.hull.hi :=
        lt_of_le_of_lt (le_trans hz_sub.1 zMax.core.ordered)
          (lt_of_lt_of_le hgap (le_trans next.core.ordered hn_sub.2))
      exact not_lt_of_ge (le_of_lt h1) hg
    unfold expandsWith relPos
    simp [hnot_gapUp, hnot_gapDn, hzc, hnc, hgap]
  · obtain ⟨hgap, hge_trough⟩ := zigzag_next_seed_after_leavesDown zz hw hlv hdn hfn hwn
    rw [hsp_eq] at hge_trough
    have hnot_gapUp : ¬ gapUp zMax.zZone.hull next.zZone.hull := by
      intro hg
      have h1 : next.zZone.hull.lo < zMax.zZone.hull.hi :=
        lt_of_le_of_lt (le_trans hn_sub.1 next.core.ordered)
          (lt_of_lt_of_le hgap (le_trans zMax.core.ordered hz_sub.2))
      exact not_lt_of_ge (le_of_lt h1) hg
    have hnot_gapDn : ¬ gapDown zMax.zZone.hull next.zZone.hull := by
      intro hg
      have h1 : zMax.zZone.hull.lo ≤ next.zZone.hull.hi :=
        le_trans hzhull.1 (le_trans hge_trough hna_in.2)
      exact not_lt_of_ge h1 hg
    have hnot_coreUp : ¬ gapUp zMax.core next.core :=
      fun hcu => gapUp_not_gapDown hcu hgap
    unfold expandsWith relPos
    simp [hnot_gapUp, hnot_gapDn, hzc, hnc, hnot_coreUp, hgap]

/-- **猜想 3 奇偶律主定理（`Zigzag`）**：
若 `firstSeedFrom zz.toAltSeq.items i = some seed` 且 `isSettledOrdinary zz.toAltSeq.items i j = true`，
则前枢长度 `j - seed` 必为偶数（`(j - seed) % 2 = 0`）。 -/
theorem zigzag_isSettledOrdinary_even_len (zz : Zigzag P) {i j seed : Nat}
    (hseed : firstSeedFrom zz.toAltSeq.items i = some seed)
    (hs : isSettledOrdinary zz.toAltSeq.items i j = true) :
    (j - seed) % 2 = 0 := by
  obtain ⟨seed', k, n, m, zMax, nextMax, leave, nextLeave,
    hseed', hge3, hlt9, hwz, hlv, hnot, hdep, hfn, _hm, hwnMax, _, _, hnoexp⟩ :=
    isSettledOrdinary_causes hs
  rw [hseed] at hseed'
  injection hseed' with hsEq
  subst hsEq
  by_contra hnot_even
  have hodd : (j - seed) % 2 = 1 := by omega
  by_cases h3 : j = seed + 3
  · subst h3
    have hnone := zigzag_departureIndex?_or_eq_none_of_eq_three zz hwz hlv hnot
    rw [hnone] at hdep
    cases hdep
  · have hge4 : seed + 4 ≤ j := by omega
    have hdep_eq := zigzag_departureIndex?_or_eq_some_of_ge_four zz hwz hlv hnot hge4
    rw [hdep_eq] at hdep
    injection hdep with hkEq
    have hk1 : k + 1 = j := by omega
    rw [hk1] at hfn
    have hlen_m := (window?_info hwnMax).2.2.1
    have hwn3_isSome := (firstSeedFrom_props hfn).2.2.1
    cases hwn3 : Center.window? zz.toAltSeq.items n (n + 3) with
    | none => simp [hwn3] at hwn3_isSome
    | some next3 =>
      have hexp := zigzag_odd_center_next_seed_expands zz hwz hlv hnot hodd hfn hwn3
      have hno0 := hnoexp 0 (by omega) next3 (by simpa using hwn3)
      rw [hexp] at hno0
      cases hno0

/-- 推论：`isSettledOrdinary` 成立时，`j - seed` 只取 4、6、8。 -/
theorem zigzag_isSettledOrdinary_len_mem (zz : Zigzag P) {i j seed : Nat}
    (hseed : firstSeedFrom zz.toAltSeq.items i = some seed)
    (hs : isSettledOrdinary zz.toAltSeq.items i j = true) :
    j - seed = 4 ∨ j - seed = 6 ∨ j - seed = 8 := by
  have hev := zigzag_isSettledOrdinary_even_len zz hseed hs
  obtain ⟨seed', _, _, _, _, _, _, _, hseed', hge3, hlt9, _⟩ := isSettledOrdinary_causes hs
  rw [hseed] at hseed'
  injection hseed' with hsEq
  subst hsEq
  omega

end

end ChanLab.Tower
