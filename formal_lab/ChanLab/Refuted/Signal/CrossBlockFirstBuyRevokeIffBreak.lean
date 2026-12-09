module

public import ChanLab.Proved.Signal.CrossBlockFirstBuy

/-!
# 已否证：跨块一买「撤销等价于跌破」两方向均不成立（#2634 猜想第二批丙，11a）

默认九段规则 `R := carryNineRule CarryNineParams.default` 深度 0、`.maxExt` 认证器与幅度代理
`ampStrengthNat` 下，对共端交替段列 `Zigzag Nat` 否证「一买撤销当且仅当后续端点严格低于一买价」
的两个方向：
1. `CrossBlockRevokeImpliesBreak`（撤销 ⟹ 跌破）：被 9 段前缀 `cbFirstBuyBase9` 延长至 11 段
   `cbRevNoBreak11` 否证。所有新增端点均 `≥ 4` 从未跌破一买价，却因上涨拉回前枢波动区触发途径二
   扩张合并，把切点行从 `[0, 4, 8]` 改写为 `[0, 4, 11]`，导致切点 8 的跨块一买被撤销。
2. `CrossBlockBreakImpliesRevoke`（跌破 ⟹ 撤销）：被 9 段前缀 `cbFirstBuyBase9` 延长至 10 段
   `cbBreakNoRev10` 否证。新增向下段 `(7, 0)` 严格跌破一买价 `4`，但既有块切点 `[0, 4, 8]` 不变，
   切点 8 的跨块一买未被撤销。
-/

namespace ChanLab.Signal

open Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Signal

@[expose] public section

/-- 被否证陈述（11a 方向一：撤销 ⟹ 跌破）：跨块一买在 `R`（`.maxExt`）下于切点 `cut` 成立，
若在某延长 `ys` 上被撤销，则必存在后续某段低点严格低于一买价。 -/
def CrossBlockRevokeImpliesBreak : Prop :=
  ∀ (xs ys : Zigzag Nat) (cut : Nat) (d0 d1 : Decomposition Nat) (p1 : Nat),
    ys.toAltSeq.items.take xs.toAltSeq.items.length = xs.toAltSeq.items →
    decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0 xs.toAltSeq.items = some d0 →
    decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0 ys.toAltSeq.items = some d1 →
    crossBlockFirstBuy d0 ampStrengthNat cut = true →
    (d0.prices? (cut - 1)).map Prod.snd = some p1 →
    crossBlockFirstBuy d1 ampStrengthNat cut = false →
    ∃ i, xs.toAltSeq.items.length ≤ i ∧
      match ys.toAltSeq.items[i]? with
      | some s => s.range.lo < p1
      | none => False

/-- 被否证陈述（11a 方向二：跌破 ⟹ 撤销）：跨块一买在 `R`（`.maxExt`）下于切点 `cut` 成立，
若在某延长 `ys` 上存在后续某段低点严格低于一买价，则该跨块一买必被撤销。 -/
def CrossBlockBreakImpliesRevoke : Prop :=
  ∀ (xs ys : Zigzag Nat) (cut : Nat) (d0 d1 : Decomposition Nat) (p1 : Nat),
    ys.toAltSeq.items.take xs.toAltSeq.items.length = xs.toAltSeq.items →
    decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0 xs.toAltSeq.items = some d0 →
    decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0 ys.toAltSeq.items = some d1 →
    crossBlockFirstBuy d0 ampStrengthNat cut = true →
    (d0.prices? (cut - 1)).map Prod.snd = some p1 →
    (∃ i, xs.toAltSeq.items.length ≤ i ∧
      match ys.toAltSeq.items[i]? with
      | some s => s.range.lo < p1
      | none => False) →
    crossBlockFirstBuy d1 ampStrengthNat cut = false

end

public section

/-- 内核否定证明：以 9 段至 11 段延长 `cbRevNoBreak11` 否证 `CrossBlockRevokeImpliesBreak`。 -/
theorem CrossBlockRevokeImpliesBreak_refuted : ¬ CrossBlockRevokeImpliesBreak := by
  intro h
  have hw := crossBlockFirstBuy_revoke_no_break_witness
  have hp := crossBlockFirstBuy_witness9_ok
  cases hd0 : decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0 cbFirstBuyBase9.toAltSeq.items with
  | none => rw [hd0] at hp; cases hp
  | some d0 =>
    cases hd1 : decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0 cbRevNoBreak11.toAltSeq.items with
    | none => rw [hd0, hd1] at hw; cases hw.2.2
    | some d1 =>
      rw [hd0] at hp
      rw [hd0, hd1] at hw
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hp hw
      have hprice : (d0.prices? (8 - 1)).map Prod.snd = some 4 := by
        simp [hp.1.2]
      have hbrk := h cbFirstBuyBase9 cbRevNoBreak11 8 d0 d1 4 hw.1 hd0 hd1 hw.2.2.1.1 hprice hw.2.2.2
      obtain ⟨i, hi, hlt⟩ := hbrk
      have hge := hw.2.1 i hi
      cases hs : cbRevNoBreak11.toAltSeq.items[i]? with
      | none => rw [hs] at hlt; exact hlt
      | some s =>
        rw [hs] at hlt hge
        simp only [Option.all_some, decide_eq_true_eq] at hge
        omega

/-- 内核否定证明：以 9 段至 10 段延长 `cbBreakNoRev10` 否证 `CrossBlockBreakImpliesRevoke`。 -/
theorem CrossBlockBreakImpliesRevoke_refuted : ¬ CrossBlockBreakImpliesRevoke := by
  intro h
  have hw := crossBlockFirstBuy_break_no_revoke_witness
  have hp := crossBlockFirstBuy_witness9_ok
  cases hd0 : decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0 cbFirstBuyBase9.toAltSeq.items with
  | none => rw [hd0] at hp; cases hp
  | some d0 =>
    cases hd1 : decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0 cbBreakNoRev10.toAltSeq.items with
    | none => rw [hd0, hd1] at hw; cases hw.2.2
    | some d1 =>
      rw [hd0] at hp
      rw [hd0, hd1] at hw
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp hw
      have hprice : (d0.prices? (8 - 1)).map Prod.snd = some 4 := by
        simp [hp.1.2]
      have hbrk_ex : ∃ i, cbFirstBuyBase9.toAltSeq.items.length ≤ i ∧
          match cbBreakNoRev10.toAltSeq.items[i]? with | some s => s.range.lo < 4 | none => False := by
        obtain ⟨i, hi, hany⟩ := hw.2.1
        refine ⟨i, hi, ?_⟩
        cases hs : cbBreakNoRev10.toAltSeq.items[i]? with
        | none => rw [hs] at hany; cases hany
        | some s => rw [hs] at hany; simpa using hany
      have hrev := h cbFirstBuyBase9 cbBreakNoRev10 8 d0 d1 4 hw.1 hd0 hd1 hw.2.2.1 hprice hbrk_ex
      rw [hw.2.2.2] at hrev
      cases hrev

end

end ChanLab.Signal
