module

public import ChanLab.Proved.Tower.StructuralStopLoss
public import ChanLab.Proved.Tower.PostDepartureCoreShift
import Chan.Proofs.CenterBasics
import Chan.Proofs.OrderIntervals

/-! # 中枢边界 GG 的首次改写、分离与扩张

本模块只读段、中枢及切点；三个数值见证均沿用 `Chan.Proofs.CanonicalTower.prices`。
-/

namespace ChanLab.Tower

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open Chan.Proofs.CanonicalTower Chan.Proofs.CenterBasics Chan.Proofs.InterfaceLaws
open Chan.Proofs.OrderIntervals

universe u

@[expose] public section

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

public section

/-- 辅助引理：任一段 `seg` 的两个端点 `zigStart`、`zigEnd` 均不低于 `seg.range.lo`。 -/
theorem seg_endpoints_ge_lo {P : Type u} [LinearOrder P] (seg : Seg P) :
    seg.range.lo ≤ seg.zigStart ∧ seg.range.lo ≤ seg.zigEnd := by
  cases h : seg.dir <;> simp [Seg.zigStart, Seg.zigEnd, h, seg.range.ordered]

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

/-! ## R3：后枢段与 GG 的位置（Z 段与非 Z 段分核，双起扫口径 `k + 1` 与 `k + 2`） -/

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

/-! ## R4：分离中枢链的 GG 与 DD -/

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
