module

public import ChanLab.Proved.Signal.CrossBlockFirstBuy

/-!
# 已否证：跨块一买未跌破时未必在首个后续同级中枢前回到下跌末枢（#2634 猜想第二批丙，11b）

默认九段规则 `R := carryNineRule CarryNineParams.default` 深度 0、`.maxExt` 认证器与幅度代理
`ampStrengthNat` 下，以 11 段折线 `cbNoReturn11`（`[20, 24, 21, 25, 10, 15, 8, 12, 4, 7, 5, 7]`）
同时否证两个口径：
1. `CrossBlockReturnsCoreBeforeNextCenter`（回核 `[ZD, ZG]`）：切点 8 成立跨块一买（`p1 = 4`），
   其后三段 `(4,7), (7,5), (5,7)` 不跌破 `4`，在 `[8, 11)` 形成首个后续同级中枢，最高价 `7 < 10 = ZD`。
2. `CrossBlockReturnsHullBeforeNextCenter`（放宽到回教义外缘 `[DD, GG] = z2.zZone.hull`）：同一折线
   末枢教义外缘为 `[8, 15]`（`DD = 8`），三段最高价 `7 < 8 = DD`，即背驰后没回中枢就先在下方成枢。
-/

namespace ChanLab.Signal

open Chan.Defs Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Level Chan.Defs.Signal

@[expose] public section

/-- 被否证陈述（11b 核口径 `[ZD, ZG]`）：跨块一买成立、一买后至首个后续同级中枢成核前未跌破一买价时，
期间必存在一段与下跌末枢核 `[ZD, ZG]` 相交。 -/
def CrossBlockReturnsCoreBeforeNextCenter : Prop :=
  ∀ (xs : Zigzag Nat) (cut : Nat) (d : Decomposition Nat) (z1 z2 zNew : Center Nat)
    (connIdx leaveIdx p1 : Nat),
    decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0 xs.toAltSeq.items = some d →
    crossBlockFirstBuyDetail? d ampStrengthNat cut = some (z1, z2, connIdx, leaveIdx) →
    (d.prices? (cut - 1)).map Prod.snd = some p1 →
    d.ledger.centers.find? (fun c => cut ≤ c.start) = some zNew →
    (∀ i, cut ≤ i → i < zNew.start + 3 →
      match d.steps[i]? with | some s => p1 ≤ s.range.lo | none => False) →
    ∃ i, cut ≤ i ∧ i < zNew.start + 3 ∧
      match d.steps[i]? with | some s => overlaps z2.core s.range | none => False

/-- 被否证陈述（11b 外缘口径 `[DD, GG]`）：同上前提放宽到下跌末枢教义外缘 `z2.zZone.hull = [DD, GG]`，
期间必存在一段与 `[DD, GG]` 相交。 -/
def CrossBlockReturnsHullBeforeNextCenter : Prop :=
  ∀ (xs : Zigzag Nat) (cut : Nat) (d : Decomposition Nat) (z1 z2 zNew : Center Nat)
    (connIdx leaveIdx p1 : Nat),
    decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0 xs.toAltSeq.items = some d →
    crossBlockFirstBuyDetail? d ampStrengthNat cut = some (z1, z2, connIdx, leaveIdx) →
    (d.prices? (cut - 1)).map Prod.snd = some p1 →
    d.ledger.centers.find? (fun c => cut ≤ c.start) = some zNew →
    (∀ i, cut ≤ i → i < zNew.start + 3 →
      match d.steps[i]? with | some s => p1 ≤ s.range.lo | none => False) →
    ∃ i, cut ≤ i ∧ i < zNew.start + 3 ∧
      match d.steps[i]? with | some s => overlaps z2.zZone.hull s.range | none => False

end

public section

/-- 内核否定证明：以 11 段折线 `cbNoReturn11` 否证 `CrossBlockReturnsCoreBeforeNextCenter`。 -/
theorem CrossBlockReturnsCoreBeforeNextCenter_refuted : ¬ CrossBlockReturnsCoreBeforeNextCenter := by
  intro h
  have hw := crossBlockFirstBuy_no_return_before_next_center_witness
  cases hd : decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0 cbNoReturn11.toAltSeq.items with
  | none => rw [hd] at hw; cases hw
  | some d =>
    rw [hd] at hw
    dsimp only at hw
    cases hfb : crossBlockFirstBuyDetail? d ampStrengthNat 8 with
    | none => rw [hfb] at hw; simp at hw
    | some det =>
      rcases det with ⟨z1, z2, connIdx, leaveIdx⟩
      cases hz : d.ledger.centers.find? (fun c => 8 ≤ c.start) with
      | none => rw [hfb, hz] at hw; simp at hw
      | some zNew =>
        rw [hfb, hz] at hw
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
        obtain ⟨hp1, hzs, hall⟩ := hw
        have hno_brk : ∀ i, 8 ≤ i → i < zNew.start + 3 →
            match d.steps[i]? with | some s => 4 ≤ s.range.lo | none => False := by
          intro i hi1 hi2
          have hk : i - 8 ∈ List.range (zNew.start + 3 - 8) := by
            rw [List.mem_range]; omega
          have hitem := List.all_eq_true.mp hall (i - 8) hk
          have heq : 8 + (i - 8) = i := by omega
          rw [heq] at hitem
          cases hs : d.steps[i]? with
          | none => rw [hs] at hitem; cases hitem
          | some s =>
            rw [hs] at hitem
            exact (of_decide_eq_true hitem).1
        obtain ⟨i, hi1, hi2, hov⟩ := h cbNoReturn11 8 d z1 z2 zNew connIdx leaveIdx 4 hd hfb hp1 hz hno_brk
        have hk : i - 8 ∈ List.range (zNew.start + 3 - 8) := by
          rw [List.mem_range]; omega
        have hitem := List.all_eq_true.mp hall (i - 8) hk
        have heq : 8 + (i - 8) = i := by omega
        rw [heq] at hitem
        cases hs : d.steps[i]? with
        | none => rw [hs] at hov; exact hov
        | some s =>
          rw [hs] at hitem hov
          exact (of_decide_eq_true hitem).2.1 hov

/-- 内核否定证明：以 11 段折线 `cbNoReturn11` 否证 `CrossBlockReturnsHullBeforeNextCenter`。 -/
theorem CrossBlockReturnsHullBeforeNextCenter_refuted : ¬ CrossBlockReturnsHullBeforeNextCenter := by
  intro h
  have hw := crossBlockFirstBuy_no_return_before_next_center_witness
  cases hd : decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0 cbNoReturn11.toAltSeq.items with
  | none => rw [hd] at hw; cases hw
  | some d =>
    rw [hd] at hw
    dsimp only at hw
    cases hfb : crossBlockFirstBuyDetail? d ampStrengthNat 8 with
    | none => rw [hfb] at hw; simp at hw
    | some det =>
      rcases det with ⟨z1, z2, connIdx, leaveIdx⟩
      cases hz : d.ledger.centers.find? (fun c => 8 ≤ c.start) with
      | none => rw [hfb, hz] at hw; simp at hw
      | some zNew =>
        rw [hfb, hz] at hw
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
        obtain ⟨hp1, hzs, hall⟩ := hw
        have hno_brk : ∀ i, 8 ≤ i → i < zNew.start + 3 →
            match d.steps[i]? with | some s => 4 ≤ s.range.lo | none => False := by
          intro i hi1 hi2
          have hk : i - 8 ∈ List.range (zNew.start + 3 - 8) := by
            rw [List.mem_range]; omega
          have hitem := List.all_eq_true.mp hall (i - 8) hk
          have heq : 8 + (i - 8) = i := by omega
          rw [heq] at hitem
          cases hs : d.steps[i]? with
          | none => rw [hs] at hitem; cases hitem
          | some s =>
            rw [hs] at hitem
            exact (of_decide_eq_true hitem).1
        obtain ⟨i, hi1, hi2, hov⟩ := h cbNoReturn11 8 d z1 z2 zNew connIdx leaveIdx 4 hd hfb hp1 hz hno_brk
        have hk : i - 8 ∈ List.range (zNew.start + 3 - 8) := by
          rw [List.mem_range]; omega
        have hitem := List.all_eq_true.mp hall (i - 8) hk
        have heq : 8 + (i - 8) = i := by omega
        rw [heq] at hitem
        cases hs : d.steps[i]? with
        | none => rw [hs] at hov; exact hov
        | some s =>
          rw [hs] at hitem hov
          exact (of_decide_eq_true hitem).2.2 hov

end

end ChanLab.Signal
