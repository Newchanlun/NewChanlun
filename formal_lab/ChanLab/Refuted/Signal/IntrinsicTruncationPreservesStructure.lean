module

public import ChanLab.Proved.Signal.OptionCounterexampleCases

/-!
# 已否证：看涨内在价值截断 `max(S - K, 0)` 无条件保持中枢、切点与买卖点（#2634 猜想第三批壬，K3）

当正股路径存在低于行权价 `K` 的端点时，看涨到期内在价值 `S ↦ max (S - K) 0` 将价外部分压平为 `0`，
破坏严格单调性并产生人为并列。本文件仅含三条被否证陈述及其内核否定证明，见证见
`ChanLab.Proved.Signal.OptionCounterexampleCases`。
-/

namespace ChanLab.Signal

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open Chan.Defs.Signal ChanLab.Tower ChanLab.Signal.OptionGreeks

@[expose] public section

/-- 被否证陈述（K3 中枢）：看涨内在价值截断 `callIntrinsicSeg K` 无条件保持贪心中枢个数。 -/
def IntrinsicTruncationPreservesCenters : Prop :=
  ∀ (xs : Zigzag Int) (K : Int),
    let ys := xs.toAltSeq.items.map (callIntrinsicSeg K)
    (greedyCenters .maxExt ys 0 ys.length).length =
    (greedyCenters .maxExt xs.toAltSeq.items 0 xs.toAltSeq.items.length).length

/-- 被否证陈述（K3 切点）：看涨内在价值截断 `callIntrinsicSeg K` 在默认九段晋升规则下无条件保持切点列表。 -/
def IntrinsicTruncationPreservesCuts : Prop :=
  ∀ (xs : Zigzag Int) (K : Int),
    walkRow (carryNineRule CarryNineParams.default) 0
        (xs.toAltSeq.items.map (callIntrinsicSeg K)) [] 0 =
    walkRow (carryNineRule CarryNineParams.default) 0 xs.toAltSeq.items [] 0

/-- 被否证陈述（K3 类三买）：看涨内在价值截断 `callIntrinsicSeg K` 无条件保持 0 层 `isPseudoThirdBuy`。 -/
def IntrinsicTruncationPreservesPseudoThirdBuy : Prop :=
  ∀ (xs : Zigzag Int) (K : Int) (dS dO : Decomposition Int) (cut : Nat),
    decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0 xs.toAltSeq.items = some dS →
    decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0
        (xs.toAltSeq.items.map (callIntrinsicSeg K)) = some dO →
    isPseudoThirdBuy dO cut = isPseudoThirdBuy dS cut

end

public section

/-- 内核否定证明：以 3 段最小反例 `k3CenterWitness`（`K = 2`）否证 `IntrinsicTruncationPreservesCenters`。 -/
theorem IntrinsicTruncationPreservesCenters_refuted :
    ¬ IntrinsicTruncationPreservesCenters := by
  intro h
  have h1 := h k3CenterWitness 2
  have hk := k3CenterWitness_kernel
  dsimp only at h1
  rw [hk.1, hk.2] at h1
  exact Nat.one_ne_zero h1

/-- 内核否定证明：以 4 段最小反例 `k3CutWitness`（`K = 2`）否证 `IntrinsicTruncationPreservesCuts`。 -/
theorem IntrinsicTruncationPreservesCuts_refuted :
    ¬ IntrinsicTruncationPreservesCuts := by
  intro h
  have h1 := h k3CutWitness 2
  have hk := k3CutWitness_kernel
  rw [hk.1, hk.2] at h1
  cases h1

/-- 内核否定证明：以 5 段最小反例 `k3P3bWitness`（`K = 2`）否证 `IntrinsicTruncationPreservesPseudoThirdBuy`。 -/
theorem IntrinsicTruncationPreservesPseudoThirdBuy_refuted :
    ¬ IntrinsicTruncationPreservesPseudoThirdBuy := by
  intro h
  have hk := k3P3bWitness_kernel
  cases hS : decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0
      k3P3bWitness.toAltSeq.items with
  | none =>
    have h1 := hk.1
    rw [hS] at h1
    cases h1
  | some dS =>
    cases hO : decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0
        (k3P3bWitness.toAltSeq.items.map (callIntrinsicSeg 2)) with
    | none =>
      have h2 := hk.2
      rw [hO] at h2
      cases h2
    | some dO =>
      have h1 := hk.1
      have h2 := hk.2
      rw [hS] at h1
      rw [hO] at h2
      simp only [Option.map_some, Option.some.injEq] at h1 h2
      have heq := h k3P3bWitness 2 dS dO 5 hS hO
      rw [h1, h2] at heq
      cases heq

end

end ChanLab.Signal
