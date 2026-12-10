module

public import ChanLab.Proved.Signal.OptionCounterexampleCases

/-!
# 已否证：存在时间损耗或隐含波动率漂移时期权图结构仍与正股图一致（#2634 猜想第三批壬，K4）

本文件仅含四条被否证陈述及其内核否定证明，见证见
`ChanLab.Proved.Signal.OptionCounterexampleCases`。
-/

namespace ChanLab.Signal

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open Chan.Defs.Signal ChanLab.Tower ChanLab.Signal.OptionGreeks ChanLab.Signal.AmericanCRR

@[expose] public section

/-- 被否证陈述（K4 线性时间衰减中枢）：对任意正股 `Zigzag` 与正斜率线性时间衰减 `M * S - θ * t`
（`M > 0, θ ≥ 0`），只要映射后仍是 `Zigzag`，贪心中枢个数不变。 -/
def TimeDriftPreservesCenters : Prop :=
  ∀ (pts : List Int) (M θ : Int) (xs ys : Zigzag Int),
    0 < M → 0 ≤ θ →
    xs.toAltSeq.items = segsOfPts pts →
    ys.toAltSeq.items = segsOfPts (applyLinearDrift M θ pts) →
    (greedyCenters .maxExt ys.toAltSeq.items 0 ys.toAltSeq.items.length).length =
    (greedyCenters .maxExt xs.toAltSeq.items 0 xs.toAltSeq.items.length).length

/-- 被否证陈述（K4 美式 CRR 时间衰减中枢）：对任意美式 CRR 参数 `P` 与正股 `Zigzag ℚ`
（即使全程 `S ≥ P.K`），沿剩余步数递减 `n0 - t` 映射后的美式看涨 `Zigzag` 保持贪心中枢个数不变。 -/
def AmerCRRTimeDriftPreservesCenters : Prop :=
  ∀ (P : CRRParams) (n0 : Nat) (pts : List ℚ) (xs ys : Zigzag ℚ),
    (∀ s ∈ pts, P.K ≤ s) →
    xs.toAltSeq.items = segsOfPts pts →
    ys.toAltSeq.items = segsOfPts (applyAmerCallDecay P n0 pts) →
    (greedyCenters .maxExt ys.toAltSeq.items 0 ys.toAltSeq.items.length).length =
    (greedyCenters .maxExt xs.toAltSeq.items 0 xs.toAltSeq.items.length).length

/-- 被否证陈述（K4 类三买保持）：在正斜率线性时间衰减 `M * S - θ * t` 下，
0 层 `isPseudoThirdBuy` 逐切点保持不变。 -/
def TimeDriftPreservesPseudoThirdBuy : Prop :=
  ∀ (pts : List Int) (M θ : Int) (xs ys : Zigzag Int) (dS dO : Decomposition Int) (cut : Nat),
    0 < M → 0 ≤ θ →
    xs.toAltSeq.items = segsOfPts pts →
    ys.toAltSeq.items = segsOfPts (applyLinearDrift M θ pts) →
    decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0 xs.toAltSeq.items = some dS →
    decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0 ys.toAltSeq.items = some dO →
    isPseudoThirdBuy dO cut = isPseudoThirdBuy dS cut

/-- 被否证陈述（K4 极性不翻转）：在正斜率线性时间衰减 `M * S - θ * t` 下，
若正股在某切点给出向上类三买且全程无向下类三卖，则期权图不会出现向下类三卖。 -/
def DriftNeverFlipsThirdBuyToThirdSell : Prop :=
  ∀ (pts : List Int) (M θ : Int) (xs ys : Zigzag Int) (dS dO : Decomposition Int),
    0 < M → 0 ≤ θ →
    xs.toAltSeq.items = segsOfPts pts →
    ys.toAltSeq.items = segsOfPts (applyLinearDrift M θ pts) →
    decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0 xs.toAltSeq.items = some dS →
    decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0 ys.toAltSeq.items = some dO →
    (∃ c, isPseudoThirdBuy dS c = true) →
    (∀ c, isPseudoThirdSell dS c = false) →
    ∀ c, isPseudoThirdSell dO c = false

end

public section

/-- 内核否定证明：以 3 段最小反例 `k4CenterStock` / `k4CenterOpt` 否证 `TimeDriftPreservesCenters`。 -/
theorem TimeDriftPreservesCenters_refuted : ¬ TimeDriftPreservesCenters := by
  intro h
  have h1 := h [0, 1, 0, 1] 10 4 k4CenterStock k4CenterOpt (by decide) (by decide) rfl rfl
  have hk := k4Center_kernel
  rw [hk.1, hk.2] at h1
  exact Nat.zero_ne_one h1

/-- 内核否定证明：以 4 步美式 CRR 反例 `k4CRRCenterStock` / `k4CRRCenterOpt`
否证 `AmerCRRTimeDriftPreservesCenters`。 -/
theorem AmerCRRTimeDriftPreservesCenters_refuted : ¬ AmerCRRTimeDriftPreservesCenters := by
  intro h
  have hge : ∀ s ∈ ([10, 11, 10, 11] : List ℚ), crrDriftParams.K ≤ s := by
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> decide
  have h1 := h crrDriftParams 4 [10, 11, 10, 11] k4CRRCenterStock k4CRRCenterOpt hge rfl rfl
  have hk := k4CRRCenter_kernel
  rw [hk.1, hk.2] at h1
  exact Nat.zero_ne_one h1

/-- 内核否定证明：以 5 段最小反例 `k4P3bLostStock` / `k4P3bLostOpt` 否证 `TimeDriftPreservesPseudoThirdBuy`。 -/
theorem TimeDriftPreservesPseudoThirdBuy_refuted : ¬ TimeDriftPreservesPseudoThirdBuy := by
  intro h
  have hk := k4P3bLost_kernel
  cases hS : decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0
      k4P3bLostStock.toAltSeq.items with
  | none =>
    have h1 := hk.1; rw [hS] at h1; cases h1
  | some dS =>
    cases hO : decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0
        k4P3bLostOpt.toAltSeq.items with
    | none =>
      have h2 := hk.2; rw [hO] at h2; cases h2
    | some dO =>
      have h1 := hk.1; have h2 := hk.2
      rw [hS] at h1; rw [hO] at h2
      simp only [Option.map_some, Option.some.injEq] at h1 h2
      have heq := h [1, 0, 1, 0, 3, 2] 10 4 k4P3bLostStock k4P3bLostOpt dS dO 5
        (by decide) (by decide) rfl rfl hS hO
      rw [h1, h2] at heq
      cases heq

/-- 内核否定证明：以 8 段最小反例 `k4FlipStock` / `k4FlipOpt` 否证 `DriftNeverFlipsThirdBuyToThirdSell`。 -/
theorem DriftNeverFlipsThirdBuyToThirdSell_refuted : ¬ DriftNeverFlipsThirdBuyToThirdSell := by
  intro h
  have hk := k4Flip_kernel
  cases hS : decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0
      k4FlipStock.toAltSeq.items with
  | none =>
    have h1 := hk.1; rw [hS] at h1; cases h1
  | some dS =>
    cases hO : decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0
        k4FlipOpt.toAltSeq.items with
    | none =>
      have h3 := hk.2.2; rw [hO] at h3; cases h3
    | some dO =>
      have h1 := hk.1; have h2 := hk.2.1; have h3 := hk.2.2
      rw [hS] at h1 h2; rw [hO] at h3
      simp only [Option.map_some, Option.some.injEq] at h1 h2 h3
      have hlen_dS : dS.steps.length = 8 := by
        have hsteps : dS.steps = k4FlipStock.toAltSeq.items := by
          unfold decompAtDepth0? at hS
          dsimp only at hS
          split at hS
          · cases hS
          · cases hS; rfl
        rw [hsteps]
        decide +kernel
      have hnoSell : ∀ c, isPseudoThirdSell dS c = false := by
        intro c
        by_cases hc : c < 12
        · have hall := List.all_eq_true.mp h2 c (List.mem_range.mpr hc)
          simpa using hall
        · exact isPseudoThirdSell_gt_len (by omega)
      have hres := h [0, 1, 0, 1, 0, 1, 0, 3, 2] 10 3 k4FlipStock k4FlipOpt dS dO
        (by decide) (by decide) rfl rfl hS hO ⟨8, h1⟩ hnoSell 5
      rw [h3] at hres
      cases hres

end

end ChanLab.Signal
