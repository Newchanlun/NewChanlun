module

public import ChanLab.Proved.Maximality.Defs
public import Chan.Defs.Alt.Zigzag
import ChanLab.Proved.Mined2634.Seeding
import Chan.Proofs.CenterBasics
import Mathlib.Tactic.Order

/-!
# #2755 推断 B：强制式 B 下深度 0 一类点的形状

W5 主控推断：强制式 B（`legalBx`，有三类离开形就必须截在离开段之前）加上现行 `firstPoint` 与
`Finished.accounted`，使深度 0 上含正式三类点的一买不可达。

本模块证明它的精确形式，并且不依赖块规则与切点行：深度 0、段表为共端折线时，若一类点在切点 `cut`
为真，则止于 `cut` 的完成块的末枢恰为三段、`c` 恰为两段，末枢在离开方向上没有正式三类事件
（`departureIndex? side.flip = none`）。即使有一类点，它也只能出现在离开发生于成核三段之内、
`thirdAt` 的时序门 `z.start + 3 ≤ k` 不通过的账本上。

两种账本读法分别陈述：`ForcedBFirstPointShape`（完成块读法 `finMaximalBx`）与
`ForcedBLedgerFirstPointShape`（账本读法 `maximalBx`）。

证明要点：
1. `zigzag_seed_or_next`：共端折线上相邻两个位置 `j`、`j + 1`（`j + 4 ≤ 段数`）至少一个可成核。
   `accounted` 禁止末枢之后的位置成核，所以 `c` 至多三段。
2. 逐一排除：离开段触核时 `departsAt` 的两类事件都与收笔方向或 `firstExit` 冲突；
   离开段不触核且向下时，`c` 的三段必成核；只剩离开段向上整段在核下，此时末两段构成三类卖形，
   强制式 B 要求末枢恰为三段。
-/

namespace ChanLab.Maximality

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Signal

universe u

@[expose] public section

/-- 推断 B（完成块读法）：深度 0、共端折线，每个完成块的中枢在块界 `b.stop` 下满足强制式 B，
则一类点为真时，止于切点的完成块末枢恰三段、`c` 恰两段、末枢在离开方向上没有正式三类事件。 -/
def ForcedBFirstPointShape : Prop :=
  ∀ {P : Type} [LinearOrder P] (zz : Zigzag P) (d : Decomposition P),
    d.depth = 0 → d.steps = zz.toAltSeq.items → finMaximalBx d = true →
    ∀ (judge : StrengthJudge P) (side : Dir) (cut : Nat), firstPoint d judge side cut = true →
    ∃ b ∈ d.ledger.completed, b.stop = cut ∧
      ∃ z, b.centers.getLast? = some z ∧ z.stop = z.start + 3 ∧ z.stop + 2 = cut ∧
        z.departureIndex? side.flip d.steps = none

/-- 推断 B（账本读法）：同上，强制式 B 的块界取 `ledgerBound`（`maximalBx`）。 -/
def ForcedBLedgerFirstPointShape : Prop :=
  ∀ {P : Type} [LinearOrder P] (zz : Zigzag P) (d : Decomposition P),
    d.depth = 0 → d.steps = zz.toAltSeq.items → maximalBx d = true →
    ∀ (judge : StrengthJudge P) (side : Dir) (cut : Nat), firstPoint d judge side cut = true →
    ∃ b ∈ d.ledger.completed, b.stop = cut ∧
      ∃ z, b.centers.getLast? = some z ∧ z.stop = z.start + 3 ∧ z.stop + 2 = cut ∧
        z.departureIndex? side.flip d.steps = none

end

public section

variable {P : Type u} [LinearOrder P]

theorem center_start_add_three_le (z : Center P) : z.start + 3 ≤ z.stop := by
  simp only [Center.stop, Center.cover, List.length_cons]
  omega

/-- 实际覆盖的中枢，其任一覆盖下标处的段属于覆盖并与核相交。 -/
theorem overlaps_core_of_actual {xs : List (Seg P)} {z : Center P}
    (hact : xs.extract z.start z.stop = z.cover) {i : Nat} (h1 : z.start ≤ i) (h2 : i < z.stop)
    (hi : i < xs.length) : overlaps z.core (xs[i]'hi).range := by
  apply Chan.Proofs.CenterBasics.cover_overlaps_core z
  rw [← hact]
  have hlen : i - z.start < (xs.extract z.start z.stop).length := by
    simp only [List.extract, List.length_take, List.length_drop]
    omega
  have hget : (xs.extract z.start z.stop)[i - z.start]'hlen = xs[i]'hi := by
    simp only [List.extract, List.getElem_take, List.getElem_drop]
    congr 1
    omega
  rw [← hget]
  exact List.getElem_mem hlen

/-- 共端折线上相邻两个位置至少一个可成核。 -/
theorem zigzag_seed_or_next (zz : Zigzag P) {j : Nat} (hj : j + 4 ≤ zz.val.items.length) :
    CanSeedCenter zz.val.items j = true ∨ CanSeedCenter zz.val.items (j + 1) = true := by
  rw [ChanLab.Mined2634.zigzag_canSeed_iff_overlaps zz (by omega),
    ChanLab.Mined2634.zigzag_canSeed_iff_overlaps zz (by omega)]
  have a0 := ChanLab.Mined2634.zigzag_adj zz (j := j) (by omega)
  have a1 := ChanLab.Mined2634.zigzag_adj zz (j := j + 1) (by omega)
  have a2 := ChanLab.Mined2634.zigzag_adj zz (j := j + 2) (by omega)
  have o0 := (zz.val.items[j]'(by omega)).range.ordered
  have o1 := (zz.val.items[j + 1]'(by omega)).range.ordered
  have o2 := (zz.val.items[j + 2]'(by omega)).range.ordered
  have o3 := (zz.val.items[j + 3]'(by omega)).range.ordered
  simp only [overlaps, max_le_iff, le_min_iff]
  cases hd : (zz.val.items[j]'(by omega)).dir with
  | up =>
    obtain ⟨hd1, e01⟩ := a0.1 hd
    obtain ⟨hd2, e12⟩ := a1.2 hd1
    obtain ⟨_, e23⟩ := a2.1 hd2
    by_cases h : (zz.val.items[j]'(by omega)).range.lo ≤ (zz.val.items[j + 2]'(by omega)).range.hi
    · left
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> order
    · right
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> order
  | down =>
    obtain ⟨hd1, e01⟩ := a0.2 hd
    obtain ⟨hd2, e12⟩ := a1.1 hd1
    obtain ⟨_, e23⟩ := a2.2 hd2
    by_cases h : (zz.val.items[j + 2]'(by omega)).range.lo ≤ (zz.val.items[j]'(by omega)).range.hi
    · left
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> order
    · right
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> order

/-- 强制式 B 的展开：离开段触核时 `departsAt` 成立，且末两段不构成三类离开形或末枢恰三段。 -/
theorem legalBx_cases {xs : List (Seg P)} {B : Nat} {z : Center P} (hzB : z.stop < B)
    (hlen : z.stop < xs.length) (h : legalBx xs B z = true) :
    (z.extendsWith (xs[z.stop]'hlen) →
      z.stop + 1 < B ∧ ∃ h1 : z.stop + 1 < xs.length,
        z.thirdBuyEvent (xs[z.stop]'hlen) (xs[z.stop + 1]'h1) ∨
          z.thirdSellEvent (xs[z.stop]'hlen) (xs[z.stop + 1]'h1)) ∧
    (z.start + 3 < z.stop → ∀ h0 : z.stop - 1 < xs.length,
      ¬ (z.thirdBuyEvent (xs[z.stop - 1]'h0) (xs[z.stop]'hlen) ∨
          z.thirdSellEvent (xs[z.stop - 1]'h0) (xs[z.stop]'hlen))) := by
  unfold legalBx legalB canExtendAt departsAt endsWithDeparture at h
  rw [List.getElem?_eq_getElem hlen] at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Option.any_some,
    decide_eq_true_eq] at h
  obtain ⟨hB, hE⟩ := h
  constructor
  · intro hext
    rcases hB with hB | hB
    · simp [hzB, hext] at hB
    · obtain ⟨hlt, hm⟩ := hB
      refine ⟨hlt, ?_⟩
      by_cases h1 : z.stop + 1 < xs.length
      · refine ⟨h1, ?_⟩
        rw [List.getElem?_eq_getElem h1] at hm
        simpa [Bool.or_eq_true, decide_eq_true_eq] using hm
      · rw [List.getElem?_eq_none (by omega)] at hm
        simp at hm
  · intro hlong h0 hev
    rw [List.getElem?_eq_getElem h0] at hE
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at hE
    rcases hE with hE | hE
    · exact hE hlong
    · simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hE
      rcases hev with hev | hev
      · exact hE.1 hev
      · exact hE.2 hev

/-- 买侧核心：末枢 `z` 之后到 `cut` 的段落在共端折线上，收笔向下且触底低于核下沿，其间没有可成核位置，
`z` 在块界 `B ≤ cut` 下满足强制式 B，则末枢恰三段、`c` 恰两段，末两段构成三类卖形。 -/
theorem forcedB_tail_buy (zz : Zigzag P) (z : Center P) (B cut : Nat)
    (hact : zz.val.items.extract z.start z.stop = z.cover)
    (hzB : z.stop < B) (hBc : B ≤ cut) (hcut : cut ≤ zz.val.items.length)
    (hclose : (zz.val.items[cut - 1]'(by omega)).dir = .down)
    (hlow : (zz.val.items[cut - 1]'(by omega)).range.lo < z.core.lo)
    (hnoseed : ∀ p, z.stop ≤ p → p + 3 ≤ cut → CanSeedCenter zz.val.items p = false)
    (hbx : legalBx zz.val.items B z = true) :
    z.stop = z.start + 3 ∧ z.stop + 2 = cut ∧
      ∃ (h0 : z.stop - 1 < zz.val.items.length) (h1 : z.stop < zz.val.items.length),
        z.thirdSellEvent (zz.val.items[z.stop - 1]'h0) (zz.val.items[z.stop]'h1) := by
  have hst := center_start_add_three_le z
  have hm : z.stop < zz.val.items.length := by omega
  obtain ⟨hdep, hend⟩ := legalBx_cases hzB hm hbx
  have hprev := overlaps_core_of_actual hact (i := z.stop - 1) (by omega) (by omega) (by omega)
  have hcore := z.core.ordered
  -- 末枢之后不能有两个相邻的可检位置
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
  by_cases hext : z.extendsWith (zz.val.items[z.stop]'hm)
  · -- 离开段触核：`departsAt` 必须成立
    obtain ⟨hB1, h1, hev⟩ := hdep hext
    have aM := ChanLab.Mined2634.zigzag_adj zz (j := z.stop) h1
    rcases hev with ⟨hcross, hbd, hbu⟩ | ⟨hcross, hbu, hbd⟩
    · -- 三类买形：离开向上，回试向下且整段在核上
      have hmup : (zz.val.items[z.stop]'hm).dir = .up := by
        cases hmd : (zz.val.items[z.stop]'hm).dir with
        | up => rfl
        | down => rw [(aM.2 hmd).1] at hbd; cases hbd
      exfalso
      rcases (show cut = z.stop + 2 ∨ cut = z.stop + 3 by omega) with hc | hc
      · have : cut - 1 = z.stop + 1 := by omega
        simp only [this] at hlow
        simp only [Center.leavesUp, strictAbove] at hbu
        order
      · have aM1 := ChanLab.Mined2634.zigzag_adj zz (j := z.stop + 1) (by omega)
        have hd2 := (aM1.2 hbd).1
        have : cut - 1 = z.stop + 1 + 1 := by omega
        simp only [this] at hclose
        rw [hd2] at hclose; cases hclose
    · -- 三类卖形：离开向下，回试向上且整段在核下
      have hmdn : (zz.val.items[z.stop]'hm).dir = .down := by
        cases hmd : (zz.val.items[z.stop]'hm).dir with
        | down => rfl
        | up => rw [(aM.1 hmd).1] at hbu; cases hbu
      exfalso
      rcases (show cut = z.stop + 2 ∨ cut = z.stop + 3 by omega) with hc | hc
      · have : cut - 1 = z.stop + 1 := by omega
        simp only [this] at hclose
        rw [hbu] at hclose; cases hclose
      · -- c 三段：位置 z.stop 必成核
        have hs : ¬ overlaps (zz.val.items[z.stop]'hm).range (zz.val.items[z.stop + 2]'(by omega)).range := by
          intro hov
          have h := (ChanLab.Mined2634.zigzag_canSeed_iff_overlaps zz (j := z.stop) (by omega)).mpr hov
          rw [hnoseed z.stop le_rfl (by omega)] at h; cases h
        have aM1 := ChanLab.Mined2634.zigzag_adj zz (j := z.stop + 1) (by omega)
        obtain ⟨_, e01⟩ := aM.2 hmdn
        obtain ⟨_, e12⟩ := aM1.1 hbu
        have : cut - 1 = z.stop + 2 := by omega
        simp only [this] at hlow
        have o1 := (zz.val.items[z.stop + 1]'h1).range.ordered
        have o2 := (zz.val.items[z.stop + 2]'(by omega)).range.ordered
        simp only [Center.extendsWith, overlaps, max_le_iff, le_min_iff] at hext
        apply hs
        simp only [overlaps, max_le_iff, le_min_iff]
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> order
  · -- 离开段不触核
    have hleave := (Chan.Proofs.CenterBasics.not_extendsWith_iff z _).mp hext
    cases hpd : (zz.val.items[z.stop - 1]'(by omega)).dir with
    | up =>
      -- 末覆盖段向上，离开段向下且整段在核上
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
      -- 末覆盖段向下，离开段向上且整段在核下
      obtain ⟨hmu, elo⟩ := aPrev.2 hpd
      simp only [hsucc] at hmu elo
      have hdn : z.leavesDown (zz.val.items[z.stop]'hm) := by
        rcases hleave with h | h
        · exfalso
          simp only [Center.leavesUp, strictAbove] at h
          order
        · exact h
      have hsell : z.thirdSellEvent (zz.val.items[z.stop - 1]'(by omega)) (zz.val.items[z.stop]'hm) := by
        refine ⟨?_, hmu, hdn⟩
        simp only [Center.leavesDown, strictBelow] at hdn
        order
      have hthree : z.stop = z.start + 3 := by
        by_contra hne
        exact hend (by omega) (by omega) (Or.inr hsell)
      refine ⟨hthree, ?_, by omega, hm, hsell⟩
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

/-- 卖侧核心（买侧的镜像）：收笔向上且触顶高于核上沿，则末枢恰三段、`c` 恰两段，末两段构成三类买形。 -/
theorem forcedB_tail_sell (zz : Zigzag P) (z : Center P) (B cut : Nat)
    (hact : zz.val.items.extract z.start z.stop = z.cover)
    (hzB : z.stop < B) (hBc : B ≤ cut) (hcut : cut ≤ zz.val.items.length)
    (hclose : (zz.val.items[cut - 1]'(by omega)).dir = .up)
    (hhigh : z.core.hi < (zz.val.items[cut - 1]'(by omega)).range.hi)
    (hnoseed : ∀ p, z.stop ≤ p → p + 3 ≤ cut → CanSeedCenter zz.val.items p = false)
    (hbx : legalBx zz.val.items B z = true) :
    z.stop = z.start + 3 ∧ z.stop + 2 = cut ∧
      ∃ (h0 : z.stop - 1 < zz.val.items.length) (h1 : z.stop < zz.val.items.length),
        z.thirdBuyEvent (zz.val.items[z.stop - 1]'h0) (zz.val.items[z.stop]'h1) := by
  have hst := center_start_add_three_le z
  have hm : z.stop < zz.val.items.length := by omega
  obtain ⟨hdep, hend⟩ := legalBx_cases hzB hm hbx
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
  by_cases hext : z.extendsWith (zz.val.items[z.stop]'hm)
  · obtain ⟨hB1, h1, hev⟩ := hdep hext
    have aM := ChanLab.Mined2634.zigzag_adj zz (j := z.stop) h1
    rcases hev with ⟨hcross, hbd, hbu⟩ | ⟨hcross, hbu, hbd⟩
    · -- 三类买形：离开向上，回试向下且整段在核上；收笔须向上，c 只能三段而三段成核
      have hmup : (zz.val.items[z.stop]'hm).dir = .up := by
        cases hmd : (zz.val.items[z.stop]'hm).dir with
        | up => rfl
        | down => rw [(aM.2 hmd).1] at hbd; cases hbd
      exfalso
      rcases (show cut = z.stop + 2 ∨ cut = z.stop + 3 by omega) with hc | hc
      · have : cut - 1 = z.stop + 1 := by omega
        simp only [this] at hclose
        rw [hbd] at hclose; cases hclose
      · have hs : ¬ overlaps (zz.val.items[z.stop]'hm).range (zz.val.items[z.stop + 2]'(by omega)).range := by
          intro hov
          have h := (ChanLab.Mined2634.zigzag_canSeed_iff_overlaps zz (j := z.stop) (by omega)).mpr hov
          rw [hnoseed z.stop le_rfl (by omega)] at h; cases h
        have aM1 := ChanLab.Mined2634.zigzag_adj zz (j := z.stop + 1) (by omega)
        obtain ⟨_, e01⟩ := aM.1 hmup
        obtain ⟨_, e12⟩ := aM1.2 hbd
        have : cut - 1 = z.stop + 2 := by omega
        simp only [this] at hhigh
        have o1 := (zz.val.items[z.stop + 1]'h1).range.ordered
        have o2 := (zz.val.items[z.stop + 2]'(by omega)).range.ordered
        simp only [Center.extendsWith, overlaps, max_le_iff, le_min_iff] at hext
        apply hs
        simp only [overlaps, max_le_iff, le_min_iff]
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> order
    · -- 三类卖形：离开向下，回试向上且整段在核下
      have hmdn : (zz.val.items[z.stop]'hm).dir = .down := by
        cases hmd : (zz.val.items[z.stop]'hm).dir with
        | down => rfl
        | up => rw [(aM.1 hmd).1] at hbu; cases hbu
      exfalso
      rcases (show cut = z.stop + 2 ∨ cut = z.stop + 3 by omega) with hc | hc
      · have : cut - 1 = z.stop + 1 := by omega
        simp only [this] at hhigh
        simp only [Center.leavesDown, strictBelow] at hbd
        order
      · have aM1 := ChanLab.Mined2634.zigzag_adj zz (j := z.stop + 1) (by omega)
        have hd2 := (aM1.1 hbu).1
        have : cut - 1 = z.stop + 1 + 1 := by omega
        simp only [this] at hclose
        rw [hd2] at hclose; cases hclose
  · have hleave := (Chan.Proofs.CenterBasics.not_extendsWith_iff z _).mp hext
    cases hpd : (zz.val.items[z.stop - 1]'(by omega)).dir with
    | down =>
      -- 末覆盖段向下，离开段向上且整段在核下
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
      -- 末覆盖段向上，离开段向下且整段在核上
      obtain ⟨hmd, ehi⟩ := aPrev.1 hpd
      simp only [hsucc] at hmd ehi
      have hup : z.leavesUp (zz.val.items[z.stop]'hm) := by
        rcases hleave with h | h
        · exact h
        · exfalso
          simp only [Center.leavesDown, strictBelow] at h
          order
      have hbuy : z.thirdBuyEvent (zz.val.items[z.stop - 1]'(by omega)) (zz.val.items[z.stop]'hm) := by
        refine ⟨?_, hmd, hup⟩
        simp only [Center.leavesUp, strictAbove] at hup
        order
      have hthree : z.stop = z.start + 3 := by
        by_contra hne
        exact hend (by omega) (by omega) (Or.inl hbuy)
      refine ⟨hthree, ?_, by omega, hm, hbuy⟩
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

/-- 末枢恰三段且末两段构成指定方向的三类形时，末枢在该方向上没有正式三类事件。 -/
theorem departureIndex?_none_of_three {xs : List (Seg P)} {z : Center P} {d : Dir}
    (h3 : z.stop = z.start + 3)
    (hshape : z.thirdShapeAt d xs (z.stop - 1) = true) :
    z.departureIndex? d xs = none := by
  cases hk : z.departureIndex? d xs with
  | none => rfl
  | some k =>
    have ht := (Chan.Proofs.CenterBasics.departureIndex?_eq_some_iff z d xs k).mp hk
    have hge := Chan.Proofs.CenterBasics.thirdAt_imp_start_add_three_le ht
    have hpos := Chan.Proofs.CenterBasics.thirdShapeAt_position
      (Chan.Proofs.CenterBasics.thirdAt_imp_thirdShapeAt ht)
    have hfirst := Chan.Proofs.CenterBasics.thirdAt_imp_first ht (z.stop - 1) (by omega)
    rw [hshape] at hfirst
    cases hfirst

/-- 块内末枢之后、块尾之前的位置都不能成核（`Finished.accounted` 与时间序）。 -/
theorem no_seed_after_last {xs : List (Seg P)} (b : Finished xs) {z : Center P} {rest : List (Center P)}
    (hrev : b.centers.reverse = z :: rest) :
    ∀ p, z.stop ≤ p → p + 3 ≤ b.stop → CanSeedCenter xs p = false := by
  intro p hp hp3
  have hcs : b.centers = rest.reverse ++ [z] := List.reverse_eq_cons_iff.mp hrev
  have hzmem : z ∈ b.centers := by rw [hcs]; simp
  have hzin := b.inside z hzmem
  have hst := center_start_add_three_le z
  cases hseed : CanSeedCenter xs p with
  | false => rfl
  | true =>
    exfalso
    have hacc := b.accounted p (List.mem_range.mpr (by omega)) (by omega) hp3 hseed
    obtain ⟨w, hw, hcond⟩ := List.any_eq_true.mp hacc
    simp only [decide_eq_true_eq] at hcond
    have hord := b.ordered
    rw [hcs] at hord hw
    rcases List.mem_append.mp hw with hw' | hw'
    · have := (List.pairwise_append.mp hord).2.2 w hw' z (by simp)
      omega
    · rw [List.mem_singleton] at hw'
      subst hw'
      omega

/-- 主定理（带块界的一般形）：深度 0、段表为共端折线，止于切点的完成块末枢若在某个块界
`z.stop < B ≤ b.stop` 下满足强制式 B，则一类点为真时末枢恰三段、`c` 恰两段、没有正式三类事件。 -/
theorem firstPoint_forcedB_shape (zz : Zigzag P) (d : Decomposition P) (hd0 : d.depth = 0)
    (hs : d.steps = zz.val.items)
    (hB : ∀ b ∈ d.ledger.completed, ∀ z ∈ b.centers, z.stop < b.stop →
      ∃ B, z.stop < B ∧ B ≤ b.stop ∧ legalBx d.steps B z = true)
    (judge : StrengthJudge P) (side : Dir) (cut : Nat) (h : firstPoint d judge side cut = true) :
    ∃ b ∈ d.ledger.completed, b.stop = cut ∧
      ∃ z, b.centers.getLast? = some z ∧ z.stop = z.start + 3 ∧ z.stop + 2 = cut ∧
        z.departureIndex? side.flip d.steps = none := by
  unfold firstPoint at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  obtain ⟨_, b, hb, ⟨hstop, _⟩, hm⟩ := h
  refine ⟨b, hb, hstop, ?_⟩
  split at hm
  · rename_i z prev rest closing a lastPrice hrev hcl hpr
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hm
    obtain ⟨⟨⟨hzc, _, hclosing⟩, hexit⟩, _⟩ := hm
    have hlast : b.centers.getLast? = some z := by
      rw [← List.head?_reverse, hrev]; rfl
    have hzmem : z ∈ b.centers := List.mem_of_getLast? hlast
    have hzin := b.inside z hzmem
    have hbnd := b.bounded
    obtain ⟨B, hzB, hBb, hbx⟩ := hB b hb z hzmem (by omega)
    have hnoseed := no_seed_after_last b hrev
    rw [hstop] at hnoseed hBb
    have hlen : cut ≤ zz.val.items.length := by rw [← hs, ← hstop]; exact hbnd.2
    have hcut1 : cut - 1 < d.steps.length := by rw [hs]; omega
    rw [d.closingAtBase hd0, List.getElem?_eq_getElem hcut1] at hcl
    simp only [Option.map_some, Option.some.injEq] at hcl
    unfold Decomposition.prices? at hpr
    simp only [hcut1, ↓reduceDIte] at hpr
    simp only [Option.some.injEq, Prod.mk.injEq] at hpr
    obtain ⟨_, hlp⟩ := hpr
    have hin := (d.ledger.price ⟨cut - 1, hcut1⟩).exitInside
    rw [hlp] at hin
    have hget : d.steps[cut - 1]'hcut1 = zz.val.items[cut - 1]'(by omega) := by
      simp only [hs]
    rw [hget] at hcl hin
    rw [hs] at hnoseed hbx
    have hact : zz.val.items.extract z.start z.stop = z.cover := by rw [← hs]; exact hzin.2.2
    cases side with
    | up =>
      simp only [Dir.flip] at hclosing hexit
      subst hclosing
      have hlow : (zz.val.items[cut - 1]'(by omega)).range.lo < z.core.lo := by
        simp only [firstExit, ahead, edge] at hexit
        exact lt_of_le_of_lt hin.1 (of_decide_eq_true hexit)
      obtain ⟨h3, h2, h0, h1, hev⟩ := forcedB_tail_buy zz z B cut hact hzB hBb hlen hcl hlow
        hnoseed hbx
      refine ⟨z, hlast, h3, h2, ?_⟩
      apply departureIndex?_none_of_three h3
      show z.thirdShapeAt .down d.steps (z.stop - 1) = true
      rw [Chan.Proofs.CenterBasics.thirdShapeAt_down_iff]
      refine ⟨by rw [hs]; exact hact, _, _, ?_, ?_, Or.inl (by omega), hev⟩
      · rw [hs]; exact List.getElem?_eq_getElem h0
      · rw [hs, show z.stop - 1 + 1 = z.stop by omega]; exact List.getElem?_eq_getElem h1
    | down =>
      simp only [Dir.flip] at hclosing hexit
      subst hclosing
      have hhigh : z.core.hi < (zz.val.items[cut - 1]'(by omega)).range.hi := by
        simp only [firstExit, ahead, edge] at hexit
        exact lt_of_lt_of_le (of_decide_eq_true hexit) hin.2
      obtain ⟨h3, h2, h0, h1, hev⟩ := forcedB_tail_sell zz z B cut hact hzB hBb hlen hcl hhigh
        hnoseed hbx
      refine ⟨z, hlast, h3, h2, ?_⟩
      apply departureIndex?_none_of_three h3
      show z.thirdShapeAt .up d.steps (z.stop - 1) = true
      rw [Chan.Proofs.CenterBasics.thirdShapeAt_up_iff]
      refine ⟨by rw [hs]; exact hact, _, _, ?_, ?_, Or.inl (by omega), hev⟩
      · rw [hs]; exact List.getElem?_eq_getElem h0
      · rw [hs, show z.stop - 1 + 1 = z.stop by omega]; exact List.getElem?_eq_getElem h1
  · cases hm

/-- 完成块中枢的账本块界恰为块尾。 -/
theorem ledgerBound_eq_of_block (d : Decomposition P) {b : Finished d.steps}
    (hb : b ∈ d.ledger.completed) {z : Center P} (hz : z ∈ b.centers) :
    ledgerBound d.marks d.steps.length z = b.stop := by
  have hpair : (b.first, b.stop) ∈ d.marks.zip d.marks.tail := by
    rw [← d.ledger.aligned]; exact List.mem_map_of_mem hb
  have hch := d.ledger.validMarks.2.1
  have hzin := b.inside z hz
  have hst := center_start_add_three_le z
  have hstopmem : b.stop ∈ d.marks := List.mem_of_mem_tail (List.of_mem_zip hpair).2
  unfold ledgerBound
  cases hf : d.marks.find? (fun j => decide (z.stop ≤ j)) with
  | none =>
    rw [List.find?_eq_none] at hf
    exact absurd (decide_eq_true (by omega : z.stop ≤ b.stop)) (hf b.stop hstopmem)
  | some m0 =>
    simp only [Option.getD_some]
    have hm0 : z.stop ≤ m0 := by simpa using List.find?_some hf
    have hm0mem := List.mem_of_find?_eq_some hf
    rcases ChanLab.Signal.mem_lt_or_ge_of_pair hch hpair hm0mem with hle | hge
    · omega
    · obtain ⟨_, as, bs, hsplit, hfail⟩ := List.find?_eq_some_iff_append.mp hf
      have hpw := ChanLab.Signal.isChain_lt_trans hch
      rw [hsplit] at hstopmem hpw
      rcases List.mem_append.mp hstopmem with hin | hin
      · have := hfail b.stop hin
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at this
        omega
      · rcases List.mem_cons.mp hin with heq | hin'
        · omega
        · have hlt := (List.pairwise_cons.mp (List.pairwise_append.mp hpw).2.1).1 b.stop hin'
          omega

theorem ForcedBFirstPointShape_proved : ForcedBFirstPointShape := by
  intro P _ zz d hd0 hs hfin judge side cut h
  refine firstPoint_forcedB_shape zz d hd0 hs ?_ judge side cut h
  intro b hb z hz hzs
  refine ⟨b.stop, hzs, le_rfl, ?_⟩
  unfold finMaximalBx at hfin
  exact List.all_eq_true.mp (List.all_eq_true.mp hfin b hb) z hz

theorem ForcedBLedgerFirstPointShape_proved : ForcedBLedgerFirstPointShape := by
  intro P _ zz d hd0 hs hled judge side cut h
  refine firstPoint_forcedB_shape zz d hd0 hs ?_ judge side cut h
  intro b hb z hz hzs
  refine ⟨b.stop, hzs, le_rfl, ?_⟩
  have hzl : z ∈ d.ledger.centers := by
    have hacc := d.ledger.accounts b hb
    rw [← hacc] at hz
    exact (List.mem_filter.mp hz).1
  have := List.all_eq_true.mp hled z hzl
  rwa [ledgerBound_eq_of_block d hb hz] at this

end

end ChanLab.Maximality
