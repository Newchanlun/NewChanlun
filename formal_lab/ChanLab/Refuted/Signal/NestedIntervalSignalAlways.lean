module

public import ChanLab.Proved.Signal.NestedIntervalEntry

/-!
# 已否证：第 1 层块尾或第 1 层第三类买卖点对应的底层下标必有第 0 层交易信号（#2634 猜想第三批己，S2）

弱版区间套（底层必有第 0 层切点）已证于 `ChanLab.Proved.Signal.NestedIntervalEntry`。
但强版区间套（第 1 层块尾或第 1 层第三类买卖点对应的底层原始坐标 `c` 上，
必存在第 0 层交易信号：类三买卖点或确认版震荡买卖点，即便限制在内部切点 `c < xs.length`）
在默认九段规则 `R := carryNineRule CarryNineParams.default`、`.maxExt`、`.firstSegment` 下均不成立：

1. `NestedL1BlockHasL0Signal`（第 1 层块尾对应的底层内部切点 `c < xs.length` 必有第 0 层交易信号）：
   被 **19 段**反例 `[12, 14, 12, 16, 15, 17, 6, 13, 6, 13, 7, 11, 7, 11, 7, 10, 8, 10, 6, 7]` 否证。
   其第 0 层切点行 `[3, 6, 15, 18]`，第 1 层 `canonicalCuts` 第 1 行尾含底层下标 `c = 15 < 19`
   （对应第 1 层局部切点 `3`）。块 `[6, 15)` 是 9 段升级块，其末段停留在中枢核心之内，
   故在 `c = 15` 处第 0 层 4 项交易信号（类三买、类三卖、确认版震荡买、确认版震荡卖）全为 `false`。
2. `NestedL1ThirdHasL0Signal`（第 1 层第三类买卖点对应的底层内部切点 `c < xs.length` 必有第 0 层交易信号）：
   被 **22 段**反例 `[14, 12, 14, 10, 11, 9, 14, 13, 15, 11, 12, 11, 25, 20, 25, 20, 24, 21, 24, 21, 24, 22, 23]` 否证。
   其第 0 层切点行 `[3, 6, 9, 12, 21]`，第 1 层在 `cut1 = 5` 触发 `isThirdBuy d1 5 = true`，
   映射回底层坐标 `c = 21 < 22`，但收尾第 0 层块 `[12, 21)` 是 9 段升级块且末段停在核内，
   故 `hasLevel0TradingSignal d0 21 = false`（若不要求 `c < xs.length`，19 段即可于末端 `c = 19` 构造反例）。
-/

namespace ChanLab.Signal

open Chan.Defs Chan.Defs.Alt Chan.Defs.Path Chan.Defs.Center Chan.Defs.Level Chan.Defs.Signal
open Chan.Proofs.CanonicalTower ChanLab.Tower

@[expose] public section

/-- 被否证陈述（S2 第 1 层块尾强版区间套）：
在默认规则 `R`、`.maxExt`、`.firstSegment` 下，任意 `Zigzag Nat` 若存在第 1 层规范切点行 `raw1`，
则每个属于 `raw1.tail` 且满足 `c < xs.length` 的第 1 层块尾底层坐标 `c` 处，
必存在第 0 层交易信号（类三买卖点或确认版震荡买卖点）。 -/
def NestedL1BlockHasL0Signal : Prop :=
  ∀ (zz : Zigzag Nat) (d0 : Decomposition Nat)
    (raw0 raw1 : List Nat) (rest : List (List Nat)) (c : Nat),
    decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0 zz.toAltSeq.items = some d0 →
    canonicalCuts (carryNineRule CarryNineParams.default) .firstSegment zz.toAltSeq =
      raw0 :: raw1 :: rest →
    c ∈ raw1.tail →
    c < zz.toAltSeq.items.length →
    hasLevel0TradingSignal d0 c = true

/-- 被否证陈述（S2 第 1 层第三类买卖点强版区间套）：
在默认规则 `R`、`.maxExt`、`.firstSegment` 下，任意 `Zigzag Nat` 若在第 1 层切点 `cut1` 触发
第 1 层第三类买点或卖点，且其对应底层坐标 `c := level1RawMap R zz.toAltSeq cut1` 为内部切点
（`c < xs.length`），则在 `c` 处必存在第 0 层交易信号（类三买卖点或确认版震荡买卖点）。 -/
def NestedL1ThirdHasL0Signal : Prop :=
  ∀ (zz : Zigzag Nat) (d0 d1 : Decomposition Nat) (cut1 : Nat),
    decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0 zz.toAltSeq.items = some d0 →
    decompAtDepth1? .maxExt (carryNineRule CarryNineParams.default) .firstSegment 0 zz.toAltSeq =
      some d1 →
    (isThirdBuy d1 cut1 = true ∨ isThirdSell d1 cut1 = true) →
    level1RawMap (carryNineRule CarryNineParams.default) zz.toAltSeq cut1 <
      zz.toAltSeq.items.length →
    hasLevel0TradingSignal d0
      (level1RawMap (carryNineRule CarryNineParams.default) zz.toAltSeq cut1) = true

end

public section

/-- 内核否定证明：以 19 段反例否证 `NestedL1BlockHasL0Signal`。 -/
theorem NestedL1BlockHasL0Signal_refuted : ¬ NestedL1BlockHasL0Signal := by
  intro h
  let nestedL1BlockWit19 : Zigzag Nat :=
    ⟨⟨prices [12, 14, 12, 16, 15, 17, 6, 13, 6, 13, 7, 11, 7, 11, 7, 10, 8, 10, 6, 7],
      by decide +kernel⟩, by decide +kernel⟩
  have hdec : (match decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0
          nestedL1BlockWit19.toAltSeq.items,
        canonicalCuts (carryNineRule CarryNineParams.default) .firstSegment
          nestedL1BlockWit19.toAltSeq with
      | some d0, _ :: raw1 :: _ =>
        decide (15 ∈ raw1.tail) &&
        decide (15 < nestedL1BlockWit19.toAltSeq.items.length) &&
        !hasLevel0TradingSignal d0 15
      | _, _ => false) = true := by decide +kernel
  cases hd0 : decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0
      nestedL1BlockWit19.toAltSeq.items with
  | none => rw [hd0] at hdec; cases hdec
  | some d0 =>
    rw [hd0] at hdec
    cases hc : canonicalCuts (carryNineRule CarryNineParams.default) .firstSegment
        nestedL1BlockWit19.toAltSeq with
    | nil => rw [hc] at hdec; cases hdec
    | cons raw0 tail =>
      rw [hc] at hdec
      cases tail with
      | nil => cases hdec
      | cons raw1 rest =>
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hdec
        have hsig := h nestedL1BlockWit19 d0 raw0 raw1 rest 15 hd0 hc hdec.1.1 hdec.1.2
        rw [hdec.2] at hsig
        cases hsig

/-- 内核否定证明：以 22 段内部切点反例否证 `NestedL1ThirdHasL0Signal`。 -/
theorem NestedL1ThirdHasL0Signal_refuted : ¬ NestedL1ThirdHasL0Signal := by
  intro h
  let nestedL1ThirdWit22 : Zigzag Nat :=
    ⟨⟨prices [14, 12, 14, 10, 11, 9, 14, 13, 15, 11, 12, 11, 25, 20, 25, 20, 24, 21, 24, 21, 24, 22, 23],
      by decide +kernel⟩, by decide +kernel⟩
  have hdec : (match decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0
          nestedL1ThirdWit22.toAltSeq.items,
        decompAtDepth1? .maxExt (carryNineRule CarryNineParams.default) .firstSegment 0
          nestedL1ThirdWit22.toAltSeq with
      | some d0, some d1 =>
        isThirdBuy d1 5 &&
        decide (level1RawMap (carryNineRule CarryNineParams.default)
          nestedL1ThirdWit22.toAltSeq 5 < nestedL1ThirdWit22.toAltSeq.items.length) &&
        !hasLevel0TradingSignal d0
          (level1RawMap (carryNineRule CarryNineParams.default) nestedL1ThirdWit22.toAltSeq 5)
      | _, _ => false) = true := by decide +kernel
  cases hd0 : decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0
      nestedL1ThirdWit22.toAltSeq.items with
  | none => rw [hd0] at hdec; cases hdec
  | some d0 =>
    rw [hd0] at hdec
    cases hd1 : decompAtDepth1? .maxExt (carryNineRule CarryNineParams.default) .firstSegment 0
        nestedL1ThirdWit22.toAltSeq with
    | none => rw [hd1] at hdec; cases hdec
    | some d1 =>
      rw [hd1] at hdec
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hdec
      have hsig := h nestedL1ThirdWit22 d0 d1 5 hd0 hd1 (Or.inl hdec.1.1) hdec.1.2
      rw [hdec.2] at hsig
      cases hsig

end

end ChanLab.Signal
