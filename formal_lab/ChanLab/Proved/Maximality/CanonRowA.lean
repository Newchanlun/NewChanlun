module

public import ChanLab.Proved.Maximality.ForcedB
import ChanLab.Proved.Maximality.LedgerC
public import ChanLab.Proved.Tower.Evaluator
import ChanLab.Proved.Mined2634.Seeding
import ChanLab.Proved.Mined2634b.BreakCore
import ChanLab.Proved.Signal.FirstPointReachability
import ChanLab.Proved.Tower.LiveTail
import ChanLab.Proved.Tower.MinConfirmDelay
import ChanLab.Proved.Tower.TrendFormingReliability
import ChanLab.Proved.Tower.DepartureAuto
import ChanLab.Proved.Tower.BlockLengthBounds
import Chan.Proofs.CenterBasics
import Chan.Proofs.CanonicalTowerBase
import Chan.Proofs.OrderIntervals
import Mathlib.Tactic.Order

/-!
# #2755 推断 A：规范切点行上候选 A 合法账本没有一类点

W5 主控推断：在规范切点行（`walkRow R 0 xs [] 0`，`Zigzag` 输入）上，任何候选 A 合法账本的一买恒假。

本模块证明它，并且两侧（一买、一卖）都成立：默认九段规则 `R`、深度 0、段表为共端折线、切点行为规范行、
每个完成块的中枢在块界 `b.stop` 下满足候选 A（`finMaximalA`），则主线 `firstPoint` 对任意力度判据、
任意观察起点与切点恒假。账本读法（`maximalA`）同样成立。

左端自由的 A 账本在非规范切点行上可以有一买（W5 判例 `WF2VcandA.hit_candidateA_firstBuy`），
所以规范行前提不可省；它进入证明的唯一一处是途径二块的块尾极小性（首个升级块尾）。

证明要点（买侧，卖侧镜像）：
1. 末枢 `Z` 止于块尾前，A 要求其后一段不触核；共端折线上 `c` 恰两段，`Z.stop = e - 2`，
   `x[e-2]` 向上整段在 `Z` 核下（`tail_buy_of_leave`）。
2. 首枢 `c1` 覆盖块内首个成核点 `seed`，`seed ≤ c1.start ≤ seed + 2`（`Finished.accounted`）。
3. 块的规则类别：若首核窗口覆盖到块尾（普通块、九段封顶块），A 合法中枢不能起于 `seed`，
   `e ≥ seed + 10` 与 `e ≤ seed + 9` 矛盾。
4. 途径二块（前枢 `z0`、离开 `k = z0.stop - 1`、后枢窗口 `[n, e)`）：
   - `Z.start ≤ k`：`Z` 首段触 `z0` 核，`c1` 首段是 `z0` 成核段之一，下降链 `Z` 外缘在 `c1` 外缘之下，矛盾；
   - `k < Z.start ≤ n`：只能 `Z.start = n`，`n` 处 A 合法中枢止于块尾，矛盾；
   - `Z.start > n`：后枢窗口 `[n, e-1)` 已与 `z0` 扩张，`e - 1` 已是升级块尾，违背规范行的首个升级块尾。
-/

namespace ChanLab.Maximality

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Signal
open Chan.Proofs.CanonicalTower

universe u

@[expose] public section

/-- 一类点所需的完成趋势：一买对下跌，一卖对上涨。 -/
def sideTrend : Dir → TrendKind
  | .up => .downtrend
  | .down => .uptrend

/-- 推断 A（完成块读法）：规范切点行上候选 A 合法账本的一类点恒假。 -/
def CanonRowAFirstPointFalse : Prop :=
  ∀ {P : Type} [LinearOrder P] (zz : Zigzag P) (d : Decomposition P),
    d.depth = 0 → d.rule = carryR → d.steps = zz.toAltSeq.items →
    d.marks = 0 :: ChanLab.Tower.walkRow carryR 0 zz.toAltSeq.items [] 0 →
    finMaximalA d = true →
    ∀ (judge : StrengthJudge P) (side : Dir) (cut : Nat), firstPoint d judge side cut = false

/-- 推断 A（账本读法）：同上，候选 A 取 `maximalA`。 -/
def CanonRowALedgerFirstPointFalse : Prop :=
  ∀ {P : Type} [LinearOrder P] (zz : Zigzag P) (d : Decomposition P),
    d.depth = 0 → d.rule = carryR → d.steps = zz.toAltSeq.items →
    d.marks = 0 :: ChanLab.Tower.walkRow carryR 0 zz.toAltSeq.items [] 0 →
    maximalA d = true →
    ∀ (judge : StrengthJudge P) (side : Dir) (cut : Nat), firstPoint d judge side cut = false

end

public section

variable {P : Type u} [LinearOrder P]

/-! ### 一、单枢与尾段 -/

/-- 候选 A 合法（块界 `e`）的实际中枢，止点要么是块尾，要么是最大延伸止点。 -/
theorem aLegal_stop {xs : List (Seg P)} {e : Nat} {w : Center P}
    (hact : xs.extract w.start w.stop = w.cover) (hle : w.stop ≤ e) (he : e ≤ xs.length)
    (hA : canExtA xs e w = false) :
    w.stop ≤ w.start + extRun xs w.start ∧ (w.stop = e ∨ w.stop = w.start + extRun xs w.start) := by
  have hw : Center.window? xs w.start w.stop = some w :=
    ChanLab.Tower.window?_of_extract_eq_cover (by omega) hact
  have hge := ChanLab.Signal.extRun_ge_sub_of_window hw
  have hst := center_start_add_three_le w
  refine ⟨by omega, ?_⟩
  by_contra hcon
  have hlt1 : w.stop < e := by omega
  have hk : w.stop + 1 - w.start ≤ extRun xs w.start := by omega
  have hsome := (ChanLab.Tower.extRun_ge_iff_window?_isSome (xs := xs) (s := w.start)
    (k := w.stop + 1 - w.start) (by omega)).mp hk
  rw [show w.start + (w.stop + 1 - w.start) = w.stop + 1 by omega] at hsome
  have hlen : w.stop < xs.length := by omega
  have hext := (Chan.Proofs.CenterBasics.window?_succ_isSome_iff hw
    (List.getElem?_eq_getElem hlen)).mp hsome
  unfold canExtA at hA
  rw [List.getElem?_eq_getElem hlen] at hA
  simp only [Option.any_some, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hA
  rcases hA with h | h
  · exact h hlt1
  · exact h hext

/-- 买侧尾段：末枢后第一段不触核、收笔向下且触底低于核下沿、其间不可成核，则 `c` 恰两段，
其第一段向上且整段在核下。 -/
theorem tail_buy_of_leave (zz : Zigzag P) (z : Center P) (cut : Nat)
    (hact : zz.val.items.extract z.start z.stop = z.cover)
    (hzc : z.stop < cut) (hcut : cut ≤ zz.val.items.length)
    (hclose : (zz.val.items[cut - 1]'(by omega)).dir = .down)
    (hlow : (zz.val.items[cut - 1]'(by omega)).range.lo < z.core.lo)
    (hnoseed : ∀ p, z.stop ≤ p → p + 3 ≤ cut → CanSeedCenter zz.val.items p = false)
    (hext : ¬ z.extendsWith (zz.val.items[z.stop]'(by omega))) :
    z.stop + 2 = cut ∧ (zz.val.items[z.stop]'(by omega)).dir = .up ∧
      (zz.val.items[z.stop]'(by omega)).range.hi < z.core.lo := by
  have hst := center_start_add_three_le z
  have hm : z.stop < zz.val.items.length := by omega
  have hprev := overlaps_core_of_actual hact (i := z.stop - 1) (by omega) (by omega) (by omega)
  have hcore := z.core.ordered
  have hc4 : cut < z.stop + 4 := by
    by_contra hcon
    rcases zigzag_seed_or_next zz (j := z.stop) (by omega) with h | h
    · rw [hnoseed z.stop le_rfl (by omega)] at h; cases h
    · rw [hnoseed (z.stop + 1) (by omega) (by omega)] at h; cases h
  have aPrev := ChanLab.Mined2634.zigzag_adj zz (j := z.stop - 1) (by omega)
  have oPrev := (zz.val.items[z.stop - 1]'(by omega)).range.ordered
  have oM := (zz.val.items[z.stop]'hm).range.ordered
  simp only [overlaps, max_le_iff, le_min_iff] at hprev
  have hsucc : z.stop - 1 + 1 = z.stop := by omega
  have hleave := (Chan.Proofs.CenterBasics.not_extendsWith_iff z _).mp hext
  cases hpd : (zz.val.items[z.stop - 1]'(by omega)).dir with
  | up =>
    obtain ⟨hmd, ehi⟩ := aPrev.1 hpd
    simp only [hsucc] at hmd ehi
    have hup : z.leavesUp (zz.val.items[z.stop]'hm) := by
      rcases hleave with h | h
      · exact h
      · exfalso
        simp only [Center.leavesDown, strictBelow] at h
        order
    simp only [Center.leavesUp, strictAbove] at hup
    exfalso
    rcases (show cut = z.stop + 1 ∨ cut = z.stop + 2 ∨ cut = z.stop + 3 by omega)
      with hc | hc | hc
    · have : cut - 1 = z.stop := by omega
      simp only [this] at hlow
      order
    · have aM := ChanLab.Mined2634.zigzag_adj zz (j := z.stop) (by omega)
      have : cut - 1 = z.stop + 1 := by omega
      simp only [this] at hclose
      rw [(aM.2 hmd).1] at hclose; cases hclose
    · have hs : ¬ overlaps (zz.val.items[z.stop]'hm).range (zz.val.items[z.stop + 2]'(by omega)).range := by
        intro hov
        have h := (ChanLab.Mined2634.zigzag_canSeed_iff_overlaps zz (j := z.stop) (by omega)).mpr hov
        rw [hnoseed z.stop le_rfl (by omega)] at h; cases h
      have aM := ChanLab.Mined2634.zigzag_adj zz (j := z.stop) (by omega)
      obtain ⟨hd1, e01⟩ := aM.2 hmd
      have aM1 := ChanLab.Mined2634.zigzag_adj zz (j := z.stop + 1) (by omega)
      obtain ⟨_, e12⟩ := aM1.1 hd1
      have : cut - 1 = z.stop + 2 := by omega
      simp only [this] at hlow
      have o1 := (zz.val.items[z.stop + 1]'(by omega)).range.ordered
      have o2 := (zz.val.items[z.stop + 2]'(by omega)).range.ordered
      apply hs
      simp only [overlaps, max_le_iff, le_min_iff]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> order
  | down =>
    obtain ⟨hmu, elo⟩ := aPrev.2 hpd
    simp only [hsucc] at hmu elo
    have hdn : z.leavesDown (zz.val.items[z.stop]'hm) := by
      rcases hleave with h | h
      · exfalso
        simp only [Center.leavesUp, strictAbove] at h
        order
      · exact h
    simp only [Center.leavesDown, strictBelow] at hdn
    refine ⟨?_, hmu, hdn⟩
    rcases (show cut = z.stop + 1 ∨ cut = z.stop + 2 ∨ cut = z.stop + 3 by omega)
      with hc | hc | hc
    · exfalso
      have : cut - 1 = z.stop := by omega
      simp only [this] at hclose
      rw [hmu] at hclose; cases hclose
    · omega
    · exfalso
      have aM := ChanLab.Mined2634.zigzag_adj zz (j := z.stop) (by omega)
      have aM1 := ChanLab.Mined2634.zigzag_adj zz (j := z.stop + 1) (by omega)
      have hd2 := (aM1.2 (aM.1 hmu).1).1
      have : cut - 1 = z.stop + 1 + 1 := by omega
      simp only [this] at hclose
      rw [hd2] at hclose; cases hclose

/-- 卖侧尾段（买侧镜像）。 -/
theorem tail_sell_of_leave (zz : Zigzag P) (z : Center P) (cut : Nat)
    (hact : zz.val.items.extract z.start z.stop = z.cover)
    (hzc : z.stop < cut) (hcut : cut ≤ zz.val.items.length)
    (hclose : (zz.val.items[cut - 1]'(by omega)).dir = .up)
    (hhigh : z.core.hi < (zz.val.items[cut - 1]'(by omega)).range.hi)
    (hnoseed : ∀ p, z.stop ≤ p → p + 3 ≤ cut → CanSeedCenter zz.val.items p = false)
    (hext : ¬ z.extendsWith (zz.val.items[z.stop]'(by omega))) :
    z.stop + 2 = cut ∧ (zz.val.items[z.stop]'(by omega)).dir = .down ∧
      z.core.hi < (zz.val.items[z.stop]'(by omega)).range.lo := by
  have hst := center_start_add_three_le z
  have hm : z.stop < zz.val.items.length := by omega
  have hprev := overlaps_core_of_actual hact (i := z.stop - 1) (by omega) (by omega) (by omega)
  have hcore := z.core.ordered
  have hc4 : cut < z.stop + 4 := by
    by_contra hcon
    rcases zigzag_seed_or_next zz (j := z.stop) (by omega) with h | h
    · rw [hnoseed z.stop le_rfl (by omega)] at h; cases h
    · rw [hnoseed (z.stop + 1) (by omega) (by omega)] at h; cases h
  have aPrev := ChanLab.Mined2634.zigzag_adj zz (j := z.stop - 1) (by omega)
  have oPrev := (zz.val.items[z.stop - 1]'(by omega)).range.ordered
  have oM := (zz.val.items[z.stop]'hm).range.ordered
  simp only [overlaps, max_le_iff, le_min_iff] at hprev
  have hsucc : z.stop - 1 + 1 = z.stop := by omega
  have hleave := (Chan.Proofs.CenterBasics.not_extendsWith_iff z _).mp hext
  cases hpd : (zz.val.items[z.stop - 1]'(by omega)).dir with
  | down =>
    obtain ⟨hmu, elo⟩ := aPrev.2 hpd
    simp only [hsucc] at hmu elo
    have hdn : z.leavesDown (zz.val.items[z.stop]'hm) := by
      rcases hleave with h | h
      · exfalso
        simp only [Center.leavesUp, strictAbove] at h
        order
      · exact h
    simp only [Center.leavesDown, strictBelow] at hdn
    exfalso
    rcases (show cut = z.stop + 1 ∨ cut = z.stop + 2 ∨ cut = z.stop + 3 by omega)
      with hc | hc | hc
    · have : cut - 1 = z.stop := by omega
      simp only [this] at hhigh
      order
    · have aM := ChanLab.Mined2634.zigzag_adj zz (j := z.stop) (by omega)
      have : cut - 1 = z.stop + 1 := by omega
      simp only [this] at hclose
      rw [(aM.1 hmu).1] at hclose; cases hclose
    · have hs : ¬ overlaps (zz.val.items[z.stop]'hm).range (zz.val.items[z.stop + 2]'(by omega)).range := by
        intro hov
        have h := (ChanLab.Mined2634.zigzag_canSeed_iff_overlaps zz (j := z.stop) (by omega)).mpr hov
        rw [hnoseed z.stop le_rfl (by omega)] at h; cases h
      have aM := ChanLab.Mined2634.zigzag_adj zz (j := z.stop) (by omega)
      obtain ⟨hd1, e01⟩ := aM.1 hmu
      have aM1 := ChanLab.Mined2634.zigzag_adj zz (j := z.stop + 1) (by omega)
      obtain ⟨_, e12⟩ := aM1.2 hd1
      have : cut - 1 = z.stop + 2 := by omega
      simp only [this] at hhigh
      have o1 := (zz.val.items[z.stop + 1]'(by omega)).range.ordered
      have o2 := (zz.val.items[z.stop + 2]'(by omega)).range.ordered
      apply hs
      simp only [overlaps, max_le_iff, le_min_iff]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> order
  | up =>
    obtain ⟨hmd, ehi⟩ := aPrev.1 hpd
    simp only [hsucc] at hmd ehi
    have hup : z.leavesUp (zz.val.items[z.stop]'hm) := by
      rcases hleave with h | h
      · exact h
      · exfalso
        simp only [Center.leavesDown, strictBelow] at h
        order
    simp only [Center.leavesUp, strictAbove] at hup
    refine ⟨?_, hmd, hup⟩
    rcases (show cut = z.stop + 1 ∨ cut = z.stop + 2 ∨ cut = z.stop + 3 by omega)
      with hc | hc | hc
    · exfalso
      have : cut - 1 = z.stop := by omega
      simp only [this] at hclose
      rw [hmd] at hclose; cases hclose
    · omega
    · exfalso
      have aM := ChanLab.Mined2634.zigzag_adj zz (j := z.stop) (by omega)
      have aM1 := ChanLab.Mined2634.zigzag_adj zz (j := z.stop + 1) (by omega)
      have hd2 := (aM1.1 (aM.2 hmd).1).1
      have : cut - 1 = z.stop + 1 + 1 := by omega
      simp only [this] at hclose
      rw [hd2] at hclose; cases hclose

/-! ### 二、趋势链与首枢 -/

/-- 下降链：相邻两枢教义外缘逐对下移，则末枢外缘整体低于首枢外缘。 -/
theorem chain_gapDown_last (a : Center P) (l : List (Center P)) (z : Center P)
    (hlast : (a :: l).getLast? = some z) (hne : l ≠ [])
    (hall : ∀ p ∈ (a :: l).zip l, gapDown p.1.zZone.hull p.2.zZone.hull) :
    z.zZone.hull.hi < a.zZone.hull.lo := by
  induction l generalizing a with
  | nil => exact absurd rfl hne
  | cons b l ih =>
    have hab : gapDown a.zZone.hull b.zZone.hull := hall (a, b) (by simp)
    simp only [gapDown, gapUp] at hab
    cases l with
    | nil =>
      simp at hlast
      subst hlast
      exact hab
    | cons c l' =>
      have h1 := ih b (by simpa using hlast) (by simp) (fun p hp => hall p (by simp_all))
      have := b.zZone.hull.ordered
      order

/-- 上升链（下降链的镜像）。 -/
theorem chain_gapUp_last (a : Center P) (l : List (Center P)) (z : Center P)
    (hlast : (a :: l).getLast? = some z) (hne : l ≠ [])
    (hall : ∀ p ∈ (a :: l).zip l, gapUp p.1.zZone.hull p.2.zZone.hull) :
    a.zZone.hull.hi < z.zZone.hull.lo := by
  induction l generalizing a with
  | nil => exact absurd rfl hne
  | cons b l ih =>
    have hab : gapUp a.zZone.hull b.zZone.hull := hall (a, b) (by simp)
    simp only [gapUp] at hab
    cases l with
    | nil =>
      simp at hlast
      subst hlast
      exact hab
    | cons c l' =>
      have h1 := ih b (by simpa using hlast) (by simp) (fun p hp => hall p (by simp_all))
      have := b.zZone.hull.ordered
      order

/-- 深度 0、共端折线上一类点为真时的展开。 -/
theorem firstPoint_unpack (zz : Zigzag P) (d : Decomposition P) (hd0 : d.depth = 0)
    (hs : d.steps = zz.val.items) (judge : StrengthJudge P) (side : Dir) (cut : Nat)
    (h : firstPoint d judge side cut = true) :
    ∃ b ∈ d.ledger.completed, b.stop = cut ∧
      classifyTrend b = some (sideTrend side) ∧
      ∃ z prev rest, b.centers.reverse = z :: prev :: rest ∧ z.stop < cut ∧ prev.stop < z.start ∧
        ∃ (hc : cut - 1 < zz.val.items.length) (v : P),
          (zz.val.items[cut - 1]'hc).dir = side.flip ∧
          (zz.val.items[cut - 1]'hc).range.lo ≤ v ∧ v ≤ (zz.val.items[cut - 1]'hc).range.hi ∧
          firstExit z side.flip v = true := by
  unfold firstPoint at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  obtain ⟨_, b, hb, ⟨hstop, htr⟩, hm⟩ := h
  refine ⟨b, hb, hstop, by cases side <;> exact htr, ?_⟩
  split at hm
  · rename_i z prev rest closing a lastPrice hrev hcl hpr
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hm
    obtain ⟨⟨⟨hzc, hpz, hclosing⟩, hexit⟩, _⟩ := hm
    refine ⟨z, prev, rest, hrev, hzc, hpz, ?_⟩
    have hbnd := b.bounded
    have hcut1 : cut - 1 < d.steps.length := by omega
    have hc : cut - 1 < zz.val.items.length := by rw [← hs]; exact hcut1
    rw [d.closingAtBase hd0, List.getElem?_eq_getElem hcut1] at hcl
    simp only [Option.map_some, Option.some.injEq] at hcl
    unfold Decomposition.prices? at hpr
    simp only [hcut1, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hpr
    obtain ⟨_, hlp⟩ := hpr
    have hin := (d.ledger.price ⟨cut - 1, hcut1⟩).exitInside
    rw [hlp] at hin
    have hget : d.steps[cut - 1]'hcut1 = zz.val.items[cut - 1]'hc := by simp only [hs]
    rw [hget] at hcl hin
    exact ⟨hc, lastPrice, hcl.trans hclosing, hin.1, hin.2, hexit⟩
  · cases hm

/-- 实际中枢的首段就是段表在起点处的段，且起点可成核。 -/
theorem actual_head {xs : List (Seg P)} {u : Center P}
    (hact : xs.extract u.start u.stop = u.cover) (hlen : u.stop ≤ xs.length) :
    ∃ h : u.start < xs.length, xs[u.start]'h = u.a ∧
      (Center.window? xs u.start (u.start + 3)).isSome = true := by
  have hst := center_start_add_three_le u
  have hw : Center.window? xs u.start u.stop = some u :=
    ChanLab.Tower.window?_of_extract_eq_cover hlen hact
  have hge := ChanLab.Signal.extRun_ge_sub_of_window hw
  have h3 := (ChanLab.Tower.extRun_ge_iff_window?_isSome (xs := xs) (s := u.start) (k := 3)
    (le_refl 3)).mp (by omega)
  refine ⟨by omega, ?_, h3⟩
  have hl : 0 < (xs.extract u.start u.stop).length := by
    simp only [List.extract, List.length_take, List.length_drop]; omega
  have h0 : (xs.extract u.start u.stop)[0]'hl = xs[u.start]'(by omega) := by
    simp [List.extract, List.getElem_take, List.getElem_drop]
  rw [← h0]
  simp only [hact, Center.cover, List.getElem_cons_zero]

/-- 块内各中枢起于首个成核点之后，首枢起点距首个成核点至多两段。 -/
theorem centers_near_seed {xs : List (Seg P)} (b : Finished xs) {seed : Nat}
    (hseed : firstSeedFrom xs b.first = some seed) (hs3 : seed + 3 ≤ b.stop)
    {c1 : Center P} {tl : List (Center P)} (hcs : b.centers = c1 :: tl) :
    (∀ u ∈ b.centers, seed ≤ u.start) ∧ c1.start ≤ seed + 2 := by
  have hp := ChanLab.Tower.firstSeedFrom_props hseed
  have hall : ∀ u ∈ b.centers, seed ≤ u.start := by
    intro u hu
    have hin := b.inside u hu
    have hbnd := b.bounded
    obtain ⟨_, _, h3⟩ := actual_head hin.2.2 (by omega)
    by_contra hlt
    have := hp.2.2.2 u.start hin.1 (by omega)
    rw [h3] at this; cases this
  refine ⟨hall, ?_⟩
  have hcan : CanSeedCenter xs seed = true := by
    rw [← ChanLab.Tower.window3_isSome_iff_canSeed]; exact hp.2.2.1
  have hacc := b.accounted seed (List.mem_range.mpr (by omega)) hp.1 hs3 hcan
  obtain ⟨w, hw, hcond⟩ := List.any_eq_true.mp hacc
  simp only [decide_eq_true_eq] at hcond
  rw [hcs] at hw
  rcases List.mem_cons.mp hw with rfl | hw'
  · omega
  · have hord := b.ordered
    rw [hcs] at hord
    have := (List.pairwise_cons.mp hord).1 w hw'
    have := center_start_add_three_le c1
    omega

/-- `carryClass` 有值时块尾不早于块首后三段。 -/
theorem carryClass_some_bounds {xs : List (Seg P)} {past : List Nat} {a e c : Nat}
    (h : carryClass CarryNineParams.default xs past a e = some c) :
    ∃ seed, firstSeedFrom xs a = some seed ∧ seed + 3 ≤ e ∧ e ≤ xs.length := by
  unfold carryClass at h
  rw [ChanLab.Tower.carrySeed?_default_eq] at h
  cases hseed : firstSeedFrom xs a with
  | none => simp [hseed] at h
  | some seed =>
    simp only [hseed, Bind.bind, Option.bind] at h
    split at h
    · simp at h
    · rename_i hrange
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hrange
      exact ⟨seed, rfl, hrange.2, hrange.1⟩

/-- `carryClass` 的两类块：首核窗口覆盖到块尾（且块尾不超过九段封顶），或途径二升级块。 -/
theorem carryClass_some_cases {xs : List (Seg P)} {past : List Nat} {a e c : Nat}
    (h : carryClass CarryNineParams.default xs past a e = some c) :
    ∃ seed, firstSeedFrom xs a = some seed ∧ seed + 3 ≤ e ∧ e ≤ xs.length ∧
      ((e ≤ seed + 9 ∧ (Center.window? xs seed e).isSome = true) ∨
       (c = 1 ∧ earlyTimingPullback xs seed e = true ∧ blockExtWithin 9 (xs.extract a e) = true ∧
         ¬ (seed + 9 ≤ e ∧ (Center.window? xs seed (seed + 9)).isSome = true))) := by
  unfold carryClass at h
  rw [ChanLab.Tower.carrySeed?_default_eq] at h
  cases hseed : firstSeedFrom xs a with
  | none => simp [hseed] at h
  | some seed =>
    simp only [hseed, Bind.bind, Option.bind] at h
    split at h
    · simp at h
    · rename_i hrange
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hrange
      refine ⟨seed, rfl, hrange.2, hrange.1, ?_⟩
      split at h
      · rename_i hcap
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcap
        split at h
        · simp at h
        · rename_i hne
          have hbeq : e = seed + 9 := by simpa using hne
          left
          exact ⟨by omega, hbeq ▸ hcap.2⟩
      · rename_i hcap
        split at h
        · rename_i hpb
          simp only [Bool.and_eq_true] at hpb
          simp only [Option.some.injEq] at h
          right
          refine ⟨h.symm, hpb.1, hpb.2, ?_⟩
          simpa [Bool.and_eq_true, decide_eq_true_eq] using hcap
        · split at h
          · simp at h
          · rename_i hcap2
            dsimp only [CarryNineParams.default] at h
            cases hw : Center.window? xs seed e with
            | none => simp [hw] at h
            | some z =>
              left
              simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at hcap
              exact ⟨by omega, by simp⟩

/-! ### 三、规范切点行的首个升级块尾 -/

/-- 规范切点行的相邻切点对由唯一占优块尾给出。 -/
theorem walkRow_pair_winners (r : BlockRule.{u}) (k : Nat) (xs : List (Seg P)) :
    ∀ (m : Nat) (past : List Nat) (i : Nat), xs.length - i = m →
    ∀ p ∈ (i :: ChanLab.Tower.walkRow r k xs past i).zip (ChanLab.Tower.walkRow r k xs past i),
      ∃ q, winners r k xs q p.1 = [p.2] := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro past i hm p hp
    rw [ChanLab.Tower.walkRow] at hp
    split at hp
    · rename_i j hw
      simp only [List.zip_cons_cons, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact ⟨past, hw⟩
      · obtain ⟨_, hmem⟩ := winner_mem r k xs hw
        obtain ⟨hij, hjlen, _⟩ := mem_ends r k xs hmem
        exact ih (xs.length - j) (by omega) (i :: past) j rfl p hp
    · simp at hp

/-- 规范切点行上，若块尾 `e` 是升级块尾，则更早的块尾都不是升级块尾。 -/
theorem canon_no_earlier_one {xs : List (Seg P)} {a e : Nat}
    (hp : (a, e) ∈ (0 :: ChanLab.Tower.walkRow (carryR : BlockRule.{u}) 0 xs [] 0).zip
      (ChanLab.Tower.walkRow (carryR : BlockRule.{u}) 0 xs [] 0))
    (he : carryClass CarryNineParams.default xs [] a e = some 1) :
    ∀ t, t < e → carryClass CarryNineParams.default xs [] a t ≠ some 1 := by
  obtain ⟨q, hw⟩ := walkRow_pair_winners (carryR : BlockRule.{u}) 0 xs _ [] 0 rfl (a, e) hp
  have hmem : e ∈ winners (carryR : BlockRule.{u}) 0 xs q a := by simp [hw]
  obtain ⟨⟨e', sc⟩, hf, heq⟩ := List.mem_map.mp hmem
  simp only at heq
  subst heq
  have hpref := (List.mem_filter.mp hf).2
  intro t ht hcls
  have hex : ∃ t, carryClass CarryNineParams.default xs [] a t = some 1 := ⟨t, hcls⟩
  classical
  let ts := Nat.find hex
  have hts : carryClass CarryNineParams.default xs [] a ts = some 1 := Nat.find_spec hex
  have hmin : ∀ t', t' < ts → carryClass CarryNineParams.default xs [] a t' ≠ some 1 :=
    fun t' h => Nat.find_min hex h
  have htle : ts ≤ t := Nat.find_min' hex hcls
  have hpast : ∀ t', carryClass CarryNineParams.default xs q a t' =
      carryClass CarryNineParams.default xs [] a t' := fun _ => rfl
  have hrank_ts : (carryR : BlockRule.{u}).rank 0 xs q a ts = some 2 := by
    change carryScore CarryNineParams.default xs q a ts = some 2
    unfold carryScore
    rw [hpast, hts]
    simp only [Option.some.injEq, ite_eq_right_iff]
    intro hany
    exfalso
    obtain ⟨t', ht', ht'eq⟩ := List.any_eq_true.mp hany
    rw [List.mem_range] at ht'
    rw [hpast] at ht'eq
    exact hmin t' ht' (by simpa using ht'eq)
  have hrank_e : (carryR : BlockRule.{u}).rank 0 xs q a e' = some 1 := by
    change carryScore CarryNineParams.default xs q a e' = some 1
    unfold carryScore
    rw [hpast, he]
    simp only [Option.some.injEq, ite_eq_left_iff]
    intro hnone
    exfalso
    apply hnone
    apply List.any_eq_true.mpr
    exact ⟨ts, List.mem_range.mpr (by omega), by rw [hpast, hts]; rfl⟩
  obtain ⟨seed, hseed, hs3, hslen⟩ := carryClass_some_bounds hts
  have hsp := ChanLab.Tower.firstSeedFrom_props hseed
  have hends : (ts, 2) ∈ (carryR : BlockRule.{u}).ends 0 xs q a := by
    unfold BlockRule.ends
    apply List.mem_filterMap.mpr
    refine ⟨ts, List.mem_range.mpr (by omega), ?_⟩
    have hlt : a < ts := by omega
    simp [hlt, hrank_ts]
  unfold BlockRule.preferred at hpref
  rw [hrank_e] at hpref
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hpref
  have := hpref.2 _ hends
  simp at this

/-! ### 四、截短段表与途径二重建 -/

theorem extract_take_eq (xs : List (Seg P)) {i j m : Nat} (hjm : j ≤ m) :
    (xs.take m).extract i j = xs.extract i j := by
  apply List.ext_getElem
  · simp [List.extract]; omega
  · intro n hn _
    simp only [List.extract, List.length_take, List.length_drop] at hn
    simp only [List.extract, List.getElem_take, List.getElem_drop]

theorem thirdShapeAt_take (z : Center P) (d : Dir) (xs : List (Seg P)) {m k : Nat}
    (hk : k + 1 < m) (hz : z.stop ≤ m) :
    z.thirdShapeAt d (xs.take m) k = z.thirdShapeAt d xs k := by
  unfold Center.thirdShapeAt
  rw [extract_take_eq xs hz, List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt hk]

theorem departureIndex?_take (z : Center P) (d : Dir) (xs : List (Seg P)) {m : Nat}
    (hm : z.stop + 2 ≤ m) :
    z.departureIndex? d (xs.take m) = z.departureIndex? d xs := by
  have h1 := thirdShapeAt_take z d xs (m := m) (k := z.stop - 1) (by omega) (by omega)
  have h2 := thirdShapeAt_take z d xs (m := m) (k := z.stop) (by omega) (by omega)
  simp only [Center.departureIndex?, Center.thirdAt, Center.firstShapeIndex?, List.find?_cons,
    List.find?_nil, h1, h2]

/-- `firstSeedFrom` 的刻画：起点之后首个可成核位置。 -/
theorem firstSeedFrom_of_props {ys : List (Seg P)} {s n : Nat} (hsn : s ≤ n)
    (hlen : n + 3 ≤ ys.length) (hw : (Center.window? ys n (n + 3)).isSome = true)
    (hbefore : ∀ t, s ≤ t → t < n → (Center.window? ys t (t + 3)).isSome = false) :
    firstSeedFrom ys s = some n := by
  unfold firstSeedFrom
  rw [List.find?_eq_some_iff_append]
  refine ⟨hw, (List.range (n - s)).map (s + ·),
    (List.range (ys.length - (n + 1))).map ((n + 1) + ·), ?_, ?_⟩
  · apply List.ext_getElem
    · simp; omega
    · intro idx h1 _
      simp only [List.length_map, List.length_range] at h1
      by_cases hlt : idx < n - s
      · rw [List.getElem_append_left (by simp; omega)]; simp
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_map, List.length_range]
        by_cases heq : idx = n - s
        · subst heq; simp; omega
        · obtain ⟨q, hq⟩ : ∃ q, idx - (n - s) = q + 1 := ⟨idx - (n - s) - 1, by omega⟩
          simp only [hq, List.getElem_cons_succ, List.getElem_map, List.getElem_range]
          omega
  · intro t ht
    rw [List.mem_map] at ht
    obtain ⟨q, hq, rfl⟩ := ht
    rw [List.mem_range] at hq
    rw [hbefore (s + q) (by omega) (by omega)]
    rfl

theorem firstSeedFrom_take_shrink {xs : List (Seg P)} {s n j m : Nat}
    (h : firstSeedFrom (xs.take j) s = some n) (hm : n + 3 ≤ m) (hmj : m ≤ j)
    (hj : j ≤ xs.length) :
    firstSeedFrom (xs.take m) s = some n := by
  have hp := ChanLab.Tower.firstSeedFrom_props h
  apply firstSeedFrom_of_props hp.1 (by simp; omega)
  · rw [ChanLab.Mined2634b.window?_take_eq xs (by omega) (by omega)]
    rw [ChanLab.Mined2634b.window?_take_eq xs (by omega) (by omega)] at hp
    exact hp.2.2.1
  · intro t ht1 ht2
    have := hp.2.2.2 t ht1 ht2
    rw [ChanLab.Mined2634b.window?_take_eq xs (by omega) (by omega)] at this ⊢
    exact this

/-- 途径二的组成部分重建升级块尾。 -/
theorem carryClass_one_of_pullback {xs : List (Seg P)} {a seed j extra k n : Nat}
    {z0 nxt : Center P}
    (hseed : firstSeedFrom xs a = some seed) (hj3 : seed + 3 ≤ j) (hjlen : j ≤ xs.length)
    (hcap : ¬ (seed + 9 ≤ j ∧ (Center.window? xs seed (seed + 9)).isSome = true))
    (hextra : extra < 7) (hz0j : seed + 3 + extra ≤ j)
    (hz0 : Center.window? xs seed (seed + 3 + extra) = some z0)
    (hdep : (z0.departureIndex? .up (xs.take j) <|> z0.departureIndex? .down (xs.take j)) = some k)
    (hn : firstSeedFrom (xs.take j) (k + 1) = some n)
    (hnxt : Center.window? xs n j = some nxt) (hcov : nxt.cover.length ≤ 9)
    (hexp : expandsWith z0 nxt = true)
    (hblk : blockExtWithin 9 (xs.extract a j) = true) :
    carryClass CarryNineParams.default xs [] a j = some 1 := by
  have hpb : earlyTimingPullback xs seed j = true := by
    unfold earlyTimingPullback
    apply List.any_eq_true.mpr
    refine ⟨extra, List.mem_range.mpr hextra, ?_⟩
    rw [ChanLab.Mined2634b.window?_take_eq xs hz0j hjlen, hz0]
    dsimp only
    rw [hdep, Option.bind_some, hn]
    simp only [Option.any_some]
    rw [ChanLab.Mined2634b.window?_take_eq xs (le_refl j) hjlen, hnxt]
    simp [hcov, hexp]
  unfold carryClass
  rw [ChanLab.Tower.carrySeed?_default_eq, hseed]
  simp only [Bind.bind, Option.bind]
  have hr : ¬ ((j > xs.length || j < seed + 3) = true) := by simp; omega
  have hc : ¬ ((decide (seed + 9 ≤ j) && (Center.window? xs seed (seed + 9)).isSome) = true) := by
    simpa [Bool.and_eq_true, decide_eq_true_eq] using hcap
  have hcb : CarryNineParams.default.carryBound = 9 := rfl
  simp only [hr, hc, ↓reduceIte, hpb, hcb, hblk, Bool.true_and, Bool.false_eq_true]

/-- `expandsWith` 的几何刻画：两枢教义外缘相交、核分离。 -/
theorem expandsWith_iff (z w : Center P) :
    expandsWith z w = true ↔
      ¬ gapUp z.zZone.hull w.zZone.hull ∧ ¬ gapDown z.zZone.hull w.zZone.hull ∧
        (gapUp z.core w.core ∨ gapDown z.core w.core) := by
  unfold expandsWith relPos
  rw [Chan.Proofs.CenterBasics.zZone_core, Chan.Proofs.CenterBasics.zZone_core]
  by_cases h1 : gapUp z.zZone.hull w.zZone.hull
  · simp [h1]
  · by_cases h2 : gapDown z.zZone.hull w.zZone.hull
    · simp [h1, h2]
    · by_cases h3 : gapUp z.core w.core
      · simp [h1, h2, h3]
      · by_cases h4 : gapDown z.core w.core
        · simp [h1, h2, h3, h4]
        · simp [h1, h2, h3, h4]

/-- 窗口右延一段后的教义外缘：新段不是 Z 段，或被给定区间包含时，外缘仍在该区间内。 -/
theorem zZone_hull_succ_contained {xs : List (Seg P)} {n j : Nat} {w w' : Center P}
    (hw : Center.window? xs n j = some w) (hw' : Center.window? xs n (j + 1) = some w')
    (hj : j < xs.length) (bar : Bar P) (hb : bar.contains w.zZone.hull)
    (hx : (xs[j]'hj).dir = w.a.dir → bar.contains (xs[j]'hj).range) :
    bar.contains w'.zZone.hull := by
  have hcov := Chan.Proofs.CenterBasics.window?_succ_cover hw (List.getElem?_eq_getElem hj) hw'
  have ha : w'.a = w.a := by
    have : w'.cover.head? = w.cover.head? := by rw [hcov]; simp [Center.cover]
    simpa [Center.cover] using this
  apply Chan.Proofs.CenterBasics.zZone_hull_minimal
  intro s hs
  rw [Chan.Proofs.CenterBasics.mem_zSegs_iff, hcov, ha] at hs
  rcases List.mem_append.mp hs.1 with hin | hin
  · exact Chan.Proofs.OrderIntervals.contains_trans hb
      (Chan.Proofs.CenterBasics.zZone_hull_contains_zSegs w s
        ((Chan.Proofs.CenterBasics.mem_zSegs_iff w s).mpr ⟨hin, hs.2⟩))
  · rw [List.mem_singleton] at hin
    subst hin
    exact hx hs.2

/-! ### 五、主定理 -/

theorem get_mem_cover {xs : List (Seg P)} {u : Center P}
    (hact : xs.extract u.start u.stop = u.cover) {i : Nat} (h1 : u.start ≤ i) (h2 : i < u.stop)
    (hi : i < xs.length) : xs[i]'hi ∈ u.cover := by
  rw [← hact]
  have hlen : i - u.start < (xs.extract u.start u.stop).length := by
    simp only [List.extract, List.length_take, List.length_drop]
    omega
  have hget : (xs.extract u.start u.stop)[i - u.start]'hlen = xs[i]'hi := by
    simp only [List.extract, List.getElem_take, List.getElem_drop]
    congr 1
    omega
  rw [← hget]
  exact List.getElem_mem hlen

theorem actual_get_b {xs : List (Seg P)} {u : Center P}
    (hact : xs.extract u.start u.stop = u.cover) (hi : u.start + 1 < xs.length) :
    xs[u.start + 1]'hi = u.b := by
  have hst := center_start_add_three_le u
  have hlen : 1 < (xs.extract u.start u.stop).length := by
    rw [hact]; simp [Center.cover]
  have hget : (xs.extract u.start u.stop)[1]'hlen = xs[u.start + 1]'hi := by
    simp [List.extract, List.getElem_take, List.getElem_drop]
  rw [← hget]
  simp only [hact, Center.cover, List.getElem_cons_succ, List.getElem_cons_zero]

theorem actual_get_c {xs : List (Seg P)} {u : Center P}
    (hact : xs.extract u.start u.stop = u.cover) (hi : u.start + 2 < xs.length) :
    xs[u.start + 2]'hi = u.c := by
  have hlen : 2 < (xs.extract u.start u.stop).length := by
    rw [hact]; simp [Center.cover]
  have hget : (xs.extract u.start u.stop)[2]'hlen = xs[u.start + 2]'hi := by
    simp [List.extract, List.getElem_take, List.getElem_drop]
  rw [← hget]
  simp only [hact, Center.cover, List.getElem_cons_succ, List.getElem_cons_zero]

theorem extract_prefix_pred (xs : List (Seg P)) (a e : Nat) :
    xs.extract a (e - 1) <+: xs.extract a e := by
  have h : xs.extract a (e - 1) = (xs.extract a e).take (e - 1 - a) := by
    simp only [List.extract, List.take_take]
    congr 1
    omega
  rw [h]
  exact List.take_prefix _ _

-- 单个声明内完成全部情形分析，默认心跳上限不够。
set_option maxHeartbeats 1000000 in
/-- 规范行上的单块核心：候选 A 合法（块界取块尾）时一类点不成立。 -/
theorem canonA_firstPoint_false (zz : Zigzag P) (d : Decomposition P) (hd0 : d.depth = 0)
    (hrule : d.rule = carryR) (hs : d.steps = zz.val.items)
    (hmarks : d.marks = 0 :: ChanLab.Tower.walkRow (carryR : BlockRule.{u}) 0 zz.val.items [] 0)
    (hfin : ∀ b ∈ d.ledger.completed, ∀ w ∈ b.centers, canExtA d.steps b.stop w = false)
    (judge : StrengthJudge P) (side : Dir) (cut : Nat)
    (h : firstPoint d judge side cut = true) : False := by
  obtain ⟨b, hb, hstop, htr, Z, prev, rest, hrev, hZc, hpZ, hc, v, hdir, hvlo, hvhi, hexit⟩ :=
    firstPoint_unpack zz d hd0 hs judge side cut h
  -- 记号
  have hbnd := b.bounded
  have hlenE : b.stop ≤ zz.val.items.length := by rw [← hs]; exact hbnd.2
  have hcsZ : b.centers = rest.reverse ++ [prev, Z] := by
    have := List.reverse_eq_cons_iff.mp hrev
    simpa using this
  obtain ⟨c1, tl, hcs⟩ : ∃ c1 tl, b.centers = c1 :: tl := by
    cases hcl : b.centers with
    | nil => rw [hcl] at hcsZ; simp at hcsZ
    | cons c1 tl => exact ⟨c1, tl, rfl⟩
  have hZmem : Z ∈ b.centers := by rw [hcsZ]; simp
  have hPmem : prev ∈ b.centers := by rw [hcsZ]; simp
  have hc1mem : c1 ∈ b.centers := by rw [hcs]; simp
  have hord := b.ordered
  have hc1before : ∀ u ∈ tl, c1.stop ≤ u.start := by
    rw [hcs] at hord; exact (List.pairwise_cons.mp hord).1
  have hZtl : Z ∈ tl := by
    have hlen2 : 2 ≤ b.centers.length := by rw [hcsZ]; simp
    rw [hcs] at hZmem
    rcases List.mem_cons.mp hZmem with heq | hin
    · exfalso
      have hPin : prev ∈ c1 :: tl := by rw [← hcs]; exact hPmem
      have hsp := center_start_add_three_le prev
      have hsz := center_start_add_three_le Z
      rcases List.mem_cons.mp hPin with hpeq | hpin
      · rw [hpeq, ← heq] at hpZ; omega
      · have := hc1before prev hpin
        rw [← heq] at this
        omega
    · exact hin
  have hc1Z : c1.stop ≤ Z.start := hc1before Z hZtl
  have hc1P : c1.stop ≤ prev.stop := by
    have hPin : prev ∈ c1 :: tl := by rw [← hcs]; exact hPmem
    rcases List.mem_cons.mp hPin with hpeq | hpin
    · subst hpeq; exact le_rfl
    · have := hc1before prev hpin
      have := center_start_add_three_le prev
      omega
  have hlast : (c1 :: tl).getLast? = some Z := by
    rw [← hcs, hcsZ]; simp
  have htlne : tl ≠ [] := by
    intro hnil; rw [hnil] at hZtl; simp at hZtl
  -- 中枢的实际覆盖与候选 A
  obtain ⟨hZf, hZe, hZact⟩ := b.inside Z hZmem
  obtain ⟨h1f, h1e, h1act⟩ := b.inside c1 hc1mem
  rw [hs] at hZact h1act
  have hinZ : b.first ≤ Z.start ∧ Z.stop ≤ b.stop ∧ zz.val.items.extract Z.start Z.stop = Z.cover :=
    ⟨hZf, hZe, hZact⟩
  have hin1 : b.first ≤ c1.start ∧ c1.stop ≤ b.stop ∧ zz.val.items.extract c1.start c1.stop = c1.cover :=
    ⟨h1f, h1e, h1act⟩
  have hAZ : canExtA zz.val.items b.stop Z = false := by rw [← hs]; exact hfin b hb Z hZmem
  have hA1 : canExtA zz.val.items b.stop c1 = false := by rw [← hs]; exact hfin b hb c1 hc1mem
  have hstZ := center_start_add_three_le Z
  have hst1 := center_start_add_three_le c1
  have hZext : ¬ Z.extendsWith (zz.val.items[Z.stop]'(by omega)) := by
    intro hext
    unfold canExtA at hAZ
    rw [List.getElem?_eq_getElem (by omega)] at hAZ
    simp only [Option.any_some, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hAZ
    rcases hAZ with h' | h'
    · exact h' (by omega)
    · exact h' hext
  have hnoseed := no_seed_after_last b hrev
  rw [hstop, hs] at hnoseed
  -- 尾段：c 恰两段
  have hZstop2 : Z.stop + 2 = cut := by
    cases side with
    | up =>
      have hlow : (zz.val.items[cut - 1]'hc).range.lo < Z.core.lo := by
        simp only [firstExit, ahead, edge, Dir.flip] at hexit
        exact lt_of_le_of_lt hvlo (of_decide_eq_true hexit)
      exact (tail_buy_of_leave zz Z cut hinZ.2.2 hZc (by omega) hdir hlow hnoseed hZext).1
    | down =>
      have hhigh : Z.core.hi < (zz.val.items[cut - 1]'hc).range.hi := by
        simp only [firstExit, ahead, edge, Dir.flip] at hexit
        exact lt_of_lt_of_le (of_decide_eq_true hexit) hvhi
      exact (tail_sell_of_leave zz Z cut hinZ.2.2 hZc (by omega) hdir hhigh hnoseed hZext).1
  -- 块的规则类别
  obtain ⟨past, hrank⟩ := completed_rank_isSome d hb
  rw [hrule, carryR_rank_eq] at hrank
  have hrank' : ((carryR : BlockRule.{u}).rank 0 zz.val.items [] b.first b.stop).isSome = true := by
    rw [← hs]; exact hrank
  obtain ⟨cls, hcls⟩ : ∃ cls, carryClass CarryNineParams.default zz.val.items [] b.first b.stop =
      some cls := by
    change (carryScore CarryNineParams.default zz.val.items [] b.first b.stop).isSome = true at hrank'
    unfold carryScore at hrank'
    cases hcc : carryClass CarryNineParams.default zz.val.items [] b.first b.stop with
    | none => simp [hcc] at hrank'
    | some c => exact ⟨c, rfl⟩
  obtain ⟨seed, hseed, hs3, _, hcase⟩ := carryClass_some_cases hcls
  have hbs : firstSeedFrom zz.val.items b.first = some seed := hseed
  have hbs' : firstSeedFrom d.steps b.first = some seed := by
    have h' := hbs; rw [← hs] at h'; exact h'
  obtain ⟨hallseed, hc1near⟩ := centers_near_seed b hbs' (by omega) hcs
  have hZseed := hallseed Z hZmem
  have hc1seed := hallseed c1 hc1mem
  rcases hcase with ⟨hle9, hwin⟩ | ⟨hc1eq, hpb, hblk, hcap⟩
  · -- 首核窗口覆盖到块尾：计数矛盾
    obtain ⟨zs, hzs⟩ := Option.isSome_iff_exists.mp hwin
    have hexs := ChanLab.Signal.extRun_ge_sub_of_window hzs
    have hc1s : c1.start ≠ seed := by
      intro heq
      obtain ⟨_, hor⟩ := aLegal_stop hin1.2.2 hin1.2.1 hlenE hA1
      rw [heq] at hor
      have := hin1.2.1
      omega
    omega
  · -- 途径二块
    subst hc1eq
    unfold earlyTimingPullback at hpb
    obtain ⟨extra, hexm, hext⟩ := List.any_eq_true.mp hpb
    rw [List.mem_range] at hexm
    set xs := zz.val.items with hxs
    set e := b.stop with he
    cases hwz0 : Center.window? (xs.take e) seed (seed + 3 + extra) with
    | none => simp [hwz0] at hext
    | some z0 =>
      simp only [hwz0] at hext
      cases hdep : (z0.departureIndex? .up (xs.take e) <|> z0.departureIndex? .down (xs.take e)) with
      | none => simp [hdep] at hext
      | some k =>
        simp only [hdep, Option.bind_some] at hext
        cases hn : firstSeedFrom (xs.take e) (k + 1) with
        | none => simp [hn] at hext
        | some n =>
          simp only [hn, Option.any_some] at hext
          cases hwn : Center.window? (xs.take e) n e with
          | none => simp [hwn] at hext
          | some nxt =>
            simp only [hwn, Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at hext
            obtain ⟨hcov9, hexp⟩ := hext
            -- 前枢、离开与后枢窗口
            have hz0xs : Center.window? xs seed (seed + 3 + extra) = some z0 :=
              ChanLab.Tower.window?_of_take hwz0
            have hnxs : Center.window? xs n e = some nxt := ChanLab.Tower.window?_of_take hwn
            obtain ⟨hz0s, hz0stop, _, hz0len, hz0cov⟩ := ChanLab.Tower.window?_info hz0xs
            obtain ⟨hns, hnstop, hn3, _, hncov⟩ := ChanLab.Tower.window?_info hnxs
            have hz0act : xs.extract z0.start z0.stop = z0.cover := by
              rw [hz0s, hz0stop]; exact hz0cov
            let zzb := ChanLab.Tower.zigzagTake zz e
            have hitems : zzb.toAltSeq.items = xs.take e := rfl
            have hwz0b : Center.window? zzb.toAltSeq.items seed (seed + 3 + extra) = some z0 := by
              rw [hitems]; exact hwz0
            have hk : k = z0.stop - 1 := by
              cases hu : z0.departureIndex? .up (xs.take e) with
              | some k' =>
                simp [hu] at hdep
                subst hdep
                exact (ChanLab.Tower.zigzag_departureIndex?_eq_stop_sub_one zzb hwz0b
                  (by rw [hitems]; exact hu)).1
              | none =>
                simp [hu] at hdep
                exact (ChanLab.Tower.zigzag_departureIndex?_eq_stop_sub_one zzb hwz0b
                  (by rw [hitems]; exact hdep)).1
            have hnp := ChanLab.Tower.firstSeedFrom_props hn
            simp only [List.length_take] at hnp
            -- 前枢右端：其后一段（回试）不触核
            have hz0next : ¬ z0.extendsWith (xs[z0.stop]'(by omega)) := by
              have hdk : z0.departureIndex? .up xs = some k ∨ z0.departureIndex? .down xs = some k := by
                rw [← departureIndex?_take z0 .up xs (m := e) (by omega),
                  ← departureIndex?_take z0 .down xs (m := e) (by omega)]
                cases hu : z0.departureIndex? .up (xs.take e) with
                | some k' => simp [hu] at hdep; exact Or.inl (by rw [hdep])
                | none => simp [hu] at hdep; exact Or.inr hdep
              intro hext0
              have hz0w : Center.window? xs z0.start z0.stop = some z0 := by
                rw [hz0s, hz0stop]; exact hz0xs
              rcases hdk with hdu | hdd
              · have ht := (Chan.Proofs.CenterBasics.departureIndex?_eq_some_iff z0 .up xs k).mp hdu
                have hsh := Chan.Proofs.CenterBasics.thirdAt_imp_thirdShapeAt ht
                rw [Chan.Proofs.CenterBasics.thirdShapeAt_up_iff] at hsh
                obtain ⟨_, lv, bk, _, hbk, _, _, _, hlu⟩ := hsh
                rw [show k + 1 = z0.stop by omega, List.getElem?_eq_getElem (by omega)] at hbk
                cases hbk
                simp only [Center.extendsWith, Center.leavesUp, strictAbove, overlaps,
                  max_le_iff, le_min_iff] at hext0 hlu
                have := (xs[z0.stop]'(by omega)).range.ordered
                order
              · have ht := (Chan.Proofs.CenterBasics.departureIndex?_eq_some_iff z0 .down xs k).mp hdd
                have hsh := Chan.Proofs.CenterBasics.thirdAt_imp_thirdShapeAt ht
                rw [Chan.Proofs.CenterBasics.thirdShapeAt_down_iff] at hsh
                obtain ⟨_, lv, bk, _, hbk, _, _, _, hld⟩ := hsh
                rw [show k + 1 = z0.stop by omega, List.getElem?_eq_getElem (by omega)] at hbk
                cases hbk
                simp only [Center.extendsWith, Center.leavesDown, strictBelow, overlaps,
                  max_le_iff, le_min_iff] at hext0 hld
                have := (xs[z0.stop]'(by omega)).range.ordered
                order
            have hz0w : Center.window? xs seed z0.stop = some z0 := by rw [hz0stop]; exact hz0xs
            have hrun0 : extRun xs seed = z0.stop - seed :=
              ChanLab.Signal.extRun_eq_of_window_not_extends hz0w
                (List.getElem?_eq_getElem (by omega)) hz0next
            have hrunN := ChanLab.Signal.extRun_ge_sub_of_window hnxs
            -- 按末枢起点分三种情形
            rcases Nat.lt_or_ge k Z.start with hkZ | hZk
            · rcases Nat.lt_or_ge n Z.start with hnZ | hZn
              · -- (c) 末枢起于后枢起点之后：`e - 1` 已是升级块尾
                have hm2 : Z.stop + 2 = e := by omega
                have hrunN' : Z.stop + 1 - n ≤ extRun xs n := by omega
                have hsome' := (ChanLab.Tower.extRun_ge_iff_window?_isSome (xs := xs) (s := n)
                  (k := Z.stop + 1 - n) (by omega)).mp hrunN'
                rw [show n + (Z.stop + 1 - n) = Z.stop + 1 by omega] at hsome'
                obtain ⟨nxt', hnxt'⟩ := Option.isSome_iff_exists.mp hsome'
                have hnxt1 : Center.window? xs n (Z.stop + 1 + 1) = some nxt := by
                  rw [show Z.stop + 1 + 1 = e by omega]; exact hnxs
                have hcore' := Chan.Proofs.CenterBasics.window?_succ_core hnxt' hnxt1
                obtain ⟨hn's, hn'stop, _, _, hn'cov⟩ := ChanLab.Tower.window?_info hnxt'
                have hn'act : xs.extract nxt'.start nxt'.stop = nxt'.cover := by
                  rw [hn's, hn'stop]; exact hn'cov
                obtain ⟨hn'lt, hn'a, _⟩ := actual_head hn'act (by omega)
                obtain ⟨hgu, hgd, hcores⟩ := (expandsWith_iff z0 nxt).mp hexp
                have hcores' : gapUp z0.core nxt'.core ∨ gapDown z0.core nxt'.core := by
                  rw [← hcore']; exact hcores
                -- 末枢首两段之一与后枢窗口同向，属于后枢 Z 段
                have hZs1 : Z.start + 1 < xs.length := by omega
                have aZ := ChanLab.Mined2634.zigzag_adj zz (j := Z.start) hZs1
                obtain ⟨t, ht1, ht2, htlt, htdir⟩ : ∃ t, Z.start ≤ t ∧ t ≤ Z.start + 1 ∧
                    ∃ h : t < xs.length, (xs[t]'h).dir = nxt'.a.dir := by
                  by_cases hd : (xs[Z.start]'(by omega)).dir = nxt'.a.dir
                  · exact ⟨Z.start, le_rfl, by omega, by omega, hd⟩
                  · refine ⟨Z.start + 1, by omega, le_rfl, hZs1, ?_⟩
                    cases h1 : (xs[Z.start]'(by omega)).dir with
                    | up =>
                      rw [(aZ.1 h1).1]
                      rw [h1] at hd
                      cases h2 : nxt'.a.dir with
                      | up => rw [h2] at hd; exact absurd rfl hd
                      | down => rfl
                    | down =>
                      rw [(aZ.2 h1).1]
                      rw [h1] at hd
                      cases h2 : nxt'.a.dir with
                      | up => rfl
                      | down => rw [h2] at hd; exact absurd rfl hd
                have htN : nxt'.zZone.hull.contains (xs[t]'htlt).range :=
                  Chan.Proofs.CenterBasics.zZone_hull_contains_zSegs nxt' _
                    ((Chan.Proofs.CenterBasics.mem_zSegs_iff nxt' _).mpr
                      ⟨get_mem_cover hn'act (by omega) (by omega) htlt, htdir⟩)
                have htZ := overlaps_core_of_actual hinZ.2.2 (i := t) (by omega) (by omega) htlt
                have hZcore := Chan.Proofs.CenterBasics.zZone_hull_contains_core Z
                have hz0core := Chan.Proofs.CenterBasics.zZone_hull_contains_core z0
                obtain ⟨h1lt, hc1a, _⟩ := actual_head hin1.2.2 (by omega)
                have hc1h := Chan.Proofs.CenterBasics.zZone_hull_contains_zSegs c1 c1.a
                  (Chan.Proofs.CenterBasics.a_mem_zSegs c1)
                rw [← hc1a] at hc1h
                have hc1t := overlaps_core_of_actual hz0act (i := c1.start) (by omega) (by omega) h1lt
                simp only [overlaps, max_le_iff, le_min_iff] at htZ hc1t
                -- 末枢最后一段与后枢窗口的最后一段同向
                have hZm1 : Z.stop - 1 < xs.length := by omega
                have hlastZ := overlaps_core_of_actual hinZ.2.2 (i := Z.stop - 1) (by omega) (by omega) hZm1
                simp only [overlaps, max_le_iff, le_min_iff] at hlastZ
                have aP := ChanLab.Mined2634.zigzag_adj zz (j := Z.stop - 1) (by omega)
                have aM := ChanLab.Mined2634.zigzag_adj zz (j := Z.stop) (by omega)
                have hsucc : Z.stop - 1 + 1 = Z.stop := by omega
                simp only [hsucc] at aP
                have hmemPrev : (xs[Z.stop - 1]'hZm1) ∈ nxt'.cover :=
                  get_mem_cover hn'act (by omega) (by omega) hZm1
                have hexp' : expandsWith z0 nxt' = true := by
                  rw [expandsWith_iff]
                  cases side with
                  | up =>
                    have hlow : (xs[cut - 1]'hc).range.lo < Z.core.lo := by
                      simp only [firstExit, ahead, edge, Dir.flip] at hexit
                      exact lt_of_le_of_lt hvlo (of_decide_eq_true hexit)
                    obtain ⟨_, hmdir, hmhi⟩ := tail_buy_of_leave zz Z cut hinZ.2.2 hZc (by omega) hdir
                      hlow hnoseed hZext
                    have hall : ∀ p ∈ (c1 :: tl).zip tl, gapDown p.1.zZone.hull p.2.zZone.hull := by
                      unfold classifyTrend at htr
                      rw [hcs] at htr
                      cases tl with
                      | nil => exact absurd rfl htlne
                      | cons c2 tl' =>
                        simp only [sideTrend] at htr
                        split_ifs at htr with hup hdn
                        all_goals first
                          | (intro p hp
                             exact of_decide_eq_true (List.all_eq_true.mp hdn p (by simpa using hp)))
                          | cases htr
                    have hch := chain_gapDown_last c1 tl Z hlast htlne hall
                    refine ⟨?_, ?_, hcores'⟩
                    · -- 后枢窗口外缘下沿不高于前枢外缘上沿
                      simp only [gapUp, not_lt]
                      obtain ⟨_, _⟩ := htN
                      obtain ⟨_, _⟩ := hZcore
                      obtain ⟨_, _⟩ := hz0core
                      obtain ⟨_, _⟩ := hc1h
                      order
                    · -- 后枢窗口末段的上端不超过截短窗口的外缘上沿
                      have hPdir : (xs[Z.stop - 1]'hZm1).dir = .down := by
                        cases hpd : (xs[Z.stop - 1]'hZm1).dir with
                        | down => rfl
                        | up => rw [(aP.1 hpd).1] at hmdir; cases hmdir
                      obtain ⟨hm1dir, hmeq⟩ := aM.1 hmdir
                      have hbar : (min nxt'.zZone.hull.lo (xs[Z.stop + 1]'(by omega)).range.lo) ≤
                          nxt'.zZone.hull.hi :=
                        le_trans (min_le_left _ _) nxt'.zZone.hull.ordered
                      have hcont := zZone_hull_succ_contained hnxt' hnxt1 (by omega)
                        ⟨_, _, hbar⟩ ⟨min_le_left _ _, le_rfl⟩ (by
                          intro hdx
                          refine ⟨min_le_right _ _, ?_⟩
                          have hPz : (xs[Z.stop - 1]'hZm1) ∈ nxt'.zSegs :=
                            (Chan.Proofs.CenterBasics.mem_zSegs_iff nxt' _).mpr
                              ⟨hmemPrev, by rw [hPdir, ← hdx, hm1dir]⟩
                          have hPN := Chan.Proofs.CenterBasics.zZone_hull_contains_zSegs nxt' _ hPz
                          obtain ⟨_, _⟩ := hPN
                          have := (xs[Z.stop]'(by omega)).range.ordered
                          dsimp only
                          order)
                      simp only [gapDown, gapUp, not_lt] at hgd ⊢
                      obtain ⟨_, _⟩ := hcont
                      order
                  | down =>
                    have hhigh : Z.core.hi < (xs[cut - 1]'hc).range.hi := by
                      simp only [firstExit, ahead, edge, Dir.flip] at hexit
                      exact lt_of_lt_of_le (of_decide_eq_true hexit) hvhi
                    obtain ⟨_, hmdir, hmlo⟩ := tail_sell_of_leave zz Z cut hinZ.2.2 hZc (by omega) hdir
                      hhigh hnoseed hZext
                    have hall : ∀ p ∈ (c1 :: tl).zip tl, gapUp p.1.zZone.hull p.2.zZone.hull := by
                      unfold classifyTrend at htr
                      rw [hcs] at htr
                      cases tl with
                      | nil => exact absurd rfl htlne
                      | cons c2 tl' =>
                        simp only [sideTrend] at htr
                        split_ifs at htr with hup
                        all_goals first
                          | (intro p hp
                             exact of_decide_eq_true (List.all_eq_true.mp hup p (by simpa using hp)))
                          | cases htr
                    have hch := chain_gapUp_last c1 tl Z hlast htlne hall
                    refine ⟨?_, ?_, hcores'⟩
                    · -- 截短窗口外缘下沿不高于前枢外缘上沿
                      have hPdir : (xs[Z.stop - 1]'hZm1).dir = .up := by
                        cases hpd : (xs[Z.stop - 1]'hZm1).dir with
                        | up => rfl
                        | down => rw [(aP.2 hpd).1] at hmdir; cases hmdir
                      obtain ⟨hm1dir, hmeq⟩ := aM.2 hmdir
                      have hbar : nxt'.zZone.hull.lo ≤
                          max nxt'.zZone.hull.hi (xs[Z.stop + 1]'(by omega)).range.hi :=
                        le_trans nxt'.zZone.hull.ordered (le_max_left _ _)
                      have hcont := zZone_hull_succ_contained hnxt' hnxt1 (by omega)
                        ⟨_, _, hbar⟩ ⟨le_rfl, le_max_left _ _⟩ (by
                          intro hdx
                          refine ⟨?_, le_max_right _ _⟩
                          have hPz : (xs[Z.stop - 1]'hZm1) ∈ nxt'.zSegs :=
                            (Chan.Proofs.CenterBasics.mem_zSegs_iff nxt' _).mpr
                              ⟨hmemPrev, by rw [hPdir, ← hdx, hm1dir]⟩
                          have hPN := Chan.Proofs.CenterBasics.zZone_hull_contains_zSegs nxt' _ hPz
                          obtain ⟨_, _⟩ := hPN
                          have := (xs[Z.stop]'(by omega)).range.ordered
                          dsimp only
                          order)
                      simp only [gapUp, not_lt] at hgu ⊢
                      obtain ⟨_, _⟩ := hcont
                      order
                    · -- 后枢窗口外缘上沿不低于前枢外缘下沿
                      simp only [gapDown, gapUp, not_lt]
                      obtain ⟨_, _⟩ := htN
                      obtain ⟨_, _⟩ := hZcore
                      obtain ⟨_, _⟩ := hz0core
                      obtain ⟨_, _⟩ := hc1h
                      order
                -- 重建 `Z.stop + 1` 处的升级块尾
                have hstopN' : nxt'.cover.length ≤ 9 := by
                  have h1 : nxt'.stop = nxt'.start + nxt'.cover.length := rfl
                  have h2 : nxt.stop = nxt.start + nxt.cover.length := rfl
                  omega
                have hdep' : (z0.departureIndex? .up (xs.take (Z.stop + 1)) <|>
                    z0.departureIndex? .down (xs.take (Z.stop + 1))) = some k := by
                  rw [departureIndex?_take z0 .up xs (m := Z.stop + 1) (by omega),
                    departureIndex?_take z0 .down xs (m := Z.stop + 1) (by omega)]
                  rw [departureIndex?_take z0 .up xs (m := e) (by omega),
                    departureIndex?_take z0 .down xs (m := e) (by omega)] at hdep
                  exact hdep
                have hn' := firstSeedFrom_take_shrink hn (m := Z.stop + 1) (by omega) (by omega)
                  (by omega)
                have hblk' : blockExtWithin 9 (xs.extract b.first (Z.stop + 1)) = true := by
                  by_contra hneg
                  have hpre := extract_prefix_pred xs b.first e
                  rw [show e - 1 = Z.stop + 1 by omega] at hpre
                  have := ChanLab.Tower.blockExtWithin_false_of_prefix hpre (by simpa using hneg)
                  rw [hblk] at this
                  cases this
                have hcap' : ¬ (seed + 9 ≤ Z.stop + 1 ∧
                    (Center.window? xs seed (seed + 9)).isSome = true) := by
                  intro ⟨h1, h2⟩
                  exact hcap ⟨by omega, h2⟩
                have hcls' := carryClass_one_of_pullback hbs (by omega) (by omega) hcap' hexm
                  (by omega) hz0xs hdep' hn' hnxt' hstopN' hexp' hblk'
                have hpair : (b.first, e) ∈ (0 :: ChanLab.Tower.walkRow (carryR : BlockRule.{u}) 0 xs [] 0).zip
                    (ChanLab.Tower.walkRow (carryR : BlockRule.{u}) 0 xs [] 0) := by
                  have := d.ledger.aligned
                  have hmem : (b.first, b.stop) ∈ d.marks.zip d.marks.tail := by
                    rw [← d.ledger.aligned]; exact List.mem_map_of_mem hb
                  rw [hmarks] at hmem
                  simpa using hmem
                exact canon_no_earlier_one hpair hcls (Z.stop + 1) (by omega) hcls'
              · -- (b) 末枢起于离开段与后枢起点之间
                obtain ⟨_, _, hZ3⟩ := actual_head hinZ.2.2 (by omega)
                rcases Nat.lt_or_ge Z.start n with hlt | hge
                · have := hnp.2.2.2 Z.start (by omega) hlt
                  rw [ChanLab.Mined2634b.window?_take_eq xs (by omega) (by omega), hZ3] at this
                  cases this
                · have hZn' : Z.start = n := by omega
                  obtain ⟨_, hor⟩ := aLegal_stop hinZ.2.2 hinZ.2.1 hlenE hAZ
                  rw [hZn'] at hor
                  omega
            · -- (a) 末枢起于前枢之内
              have hc1lt : c1.stop ≤ k := by omega
              rcases Nat.lt_or_ge seed c1.start with hc1gt | hc1le
              · -- 首枢首段是前枢成核段之一
                obtain ⟨h1lt, hc1a, _⟩ := actual_head hin1.2.2 (by omega)
                obtain ⟨hZlt, hZa, _⟩ := actual_head hinZ.2.2 (by omega)
                have hcore1 : (xs[c1.start]'h1lt).range.contains z0.core := by
                  rcases (show c1.start = seed + 1 ∨ c1.start = seed + 2 by omega) with h1 | h2
                  · have := actual_get_b hz0act (by omega)
                    simp only [hz0s] at this
                    simp only [h1, this]
                    exact (Chan.Proofs.CenterBasics.seed_contains_core z0).2.1
                  · have := actual_get_c hz0act (by omega)
                    simp only [hz0s] at this
                    simp only [h2, this]
                    exact (Chan.Proofs.CenterBasics.seed_contains_core z0).2.2
                have htouch := overlaps_core_of_actual hz0act (i := Z.start) (by omega) (by omega)
                  (by omega)
                simp only [overlaps, max_le_iff, le_min_iff] at htouch
                have hc1h := Chan.Proofs.CenterBasics.zZone_hull_contains_zSegs c1 c1.a
                  (Chan.Proofs.CenterBasics.a_mem_zSegs c1)
                have hZh := Chan.Proofs.CenterBasics.zZone_hull_contains_zSegs Z Z.a
                  (Chan.Proofs.CenterBasics.a_mem_zSegs Z)
                rw [← hc1a] at hc1h
                rw [← hZa] at hZh
                cases side with
                | up =>
                  have hall : ∀ p ∈ (c1 :: tl).zip tl, gapDown p.1.zZone.hull p.2.zZone.hull := by
                    unfold classifyTrend at htr
                    rw [hcs] at htr
                    cases tl with
                    | nil => exact absurd rfl htlne
                    | cons c2 tl' =>
                      simp only [sideTrend] at htr
                      split_ifs at htr with hup hdn
                      all_goals first
                        | (intro p hp
                           exact of_decide_eq_true (List.all_eq_true.mp hdn p (by simpa using hp)))
                        | cases htr
                  have hch := chain_gapDown_last c1 tl Z hlast htlne hall
                  obtain ⟨_, _⟩ := hcore1
                  obtain ⟨_, _⟩ := hc1h
                  obtain ⟨_, _⟩ := hZh
                  order
                | down =>
                  have hall : ∀ p ∈ (c1 :: tl).zip tl, gapUp p.1.zZone.hull p.2.zZone.hull := by
                    unfold classifyTrend at htr
                    rw [hcs] at htr
                    cases tl with
                    | nil => exact absurd rfl htlne
                    | cons c2 tl' =>
                      simp only [sideTrend] at htr
                      split_ifs at htr with hup
                      all_goals first
                        | (intro p hp
                           exact of_decide_eq_true (List.all_eq_true.mp hup p (by simpa using hp)))
                        | cases htr
                  have hch := chain_gapUp_last c1 tl Z hlast htlne hall
                  obtain ⟨_, _⟩ := hcore1
                  obtain ⟨_, _⟩ := hc1h
                  obtain ⟨_, _⟩ := hZh
                  order
              · -- 首枢起于首个成核点：止点不早于前枢右端
                have hc1s : c1.start = seed := by omega
                obtain ⟨_, hor⟩ := aLegal_stop hin1.2.2 hin1.2.1 hlenE hA1
                rw [hc1s, hrun0] at hor
                omega

theorem CanonRowAFirstPointFalse_proved : CanonRowAFirstPointFalse := by
  intro P _ zz d hd0 hrule hs hmarks hfin judge side cut
  cases h : firstPoint d judge side cut with
  | false => rfl
  | true =>
    exfalso
    refine canonA_firstPoint_false zz d hd0 hrule hs hmarks ?_ judge side cut h
    intro b hb w hw
    unfold finMaximalA at hfin
    have := List.all_eq_true.mp (List.all_eq_true.mp hfin b hb) w hw
    simpa using this

theorem CanonRowALedgerFirstPointFalse_proved : CanonRowALedgerFirstPointFalse := by
  intro P _ zz d hd0 hrule hs hmarks hled judge side cut
  cases h : firstPoint d judge side cut with
  | false => rfl
  | true =>
    exfalso
    refine canonA_firstPoint_false zz d hd0 hrule hs hmarks ?_ judge side cut h
    intro b hb w hw
    have hwl : w ∈ d.ledger.centers := by
      have hacc := d.ledger.accounts b hb
      rw [← hacc] at hw
      exact (List.mem_filter.mp hw).1
    have := List.all_eq_true.mp hled w hwl
    rw [ledgerBound_eq_of_block d hb hw] at this
    simpa using this

end

end ChanLab.Maximality
