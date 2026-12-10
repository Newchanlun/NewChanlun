module

public import ChanLab.Proved.Signal.SignalGapBound

/-!
# 已否证：中枢生存期内 `K = 6` 不成立，以及一般交替段列上无条件空窗上界不存在（#2634 猜想第二批丙，13）

本文件以内核证明否证两项陈述：
1. `SignalGapBoundSix`：在 `R`（`.maxExt`, `origin = 0`）下，声称中枢生存期内连续 `K = 6` 个切点
   就必有信号。由 10 段缩幅震荡折线 `gapSixWitness10`（`[0, 10, 0, 10, 1, 9, 2, 8, 3, 7, 4]`）否证：
   切点 `4, 5, 6, 7, 8, 9` 连续 6 处均无信号，证明 `carry_maxExt_signal_gap_bound_seven` 的 `K = 7` 是最小可行常数。
2. `UnconditionalSignalGapBound`：不加中枢前提、在一般交替段列 `AltSeq Nat`（段端极值）上声称存在
   全局常数 `K` 使任意连续 `K` 个切点必有信号。由任意长度的单调抬升不交段列 `risingAltSeq K` 否证：
   永不成核，账本中枢列恒为空，全部切点均无信号。
-/

namespace ChanLab.Signal

open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Signal

@[expose] public section

/-- 被否证陈述（13 紧界）：在 `R`（`.maxExt`, `origin = 0`）下，中枢生存期内连续 `K = 6` 个切点
就必包含一个主线信号。 -/
def SignalGapBoundSix : Prop :=
  ∀ (zz : Zigzag Nat) (d : Decomposition Nat) (z : Center Nat) (k : Nat),
    decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0 zz.toAltSeq.items = some d →
    EndAtExtremes d →
    z ∈ d.ledger.centers →
    z.start + 3 < d.steps.length →
    z.start + 1 ≤ k →
    k + 5 ≤ z.stop →
    ∃ c, k ≤ c ∧ c ≤ k + 5 ∧ hasSignalAt d ampStrengthNat c = true

/-- 被否证陈述（13 无条件空窗）：不加中枢存在前提，存在全局常数 `K ≥ 1`，使得对任意交替段列
`xs : AltSeq Nat`（段端极值）及其 `R`（`.maxExt`, `origin = 0`）深度 0 分解，任意连续 `K` 个切点
（`k + K ≤ xs.items.length`）内必至少有一个主线信号。 -/
def UnconditionalSignalGapBound : Prop :=
  ∃ K : Nat, 1 ≤ K ∧
    ∀ (xs : AltSeq Nat) (d : Decomposition Nat) (k : Nat),
      decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0 xs.items = some d →
      EndAtExtremes d →
      k + K ≤ xs.items.length →
      ∃ c, k ≤ c ∧ c < k + K ∧ hasSignalAt d ampStrengthNat c = true

end

public section

/-- 内核否定证明：以 10 段折线 `gapSixWitness10` 否证 `SignalGapBoundSix`。 -/
theorem SignalGapBoundSix_refuted : ¬ SignalGapBoundSix := by
  intro h
  obtain ⟨d, z, hd, hend, hz_mem, hz0, hz9, hnext, hnosig⟩ :=
    carry_maxExt_signal_gap_six_attained ampStrengthNat
  obtain ⟨c, hc1, hc2, hsig⟩ := h gapSixWitness10 d z 4 hd hend hz_mem hnext (by omega) (by omega)
  have hfalse := hnosig c hc1 hc2
  rw [hfalse] at hsig
  cases hsig

/-- 否定证明：以单调抬升不交交替段列 `risingAltSeq K` 否证 `UnconditionalSignalGapBound`。 -/
theorem UnconditionalSignalGapBound_refuted : ¬ UnconditionalSignalGapBound := by
  rintro ⟨K, _, hbound⟩
  obtain ⟨d, hd, hend, _, hnosig⟩ := risingAltSeq_no_signal K ampStrengthNat
  have hlen : (risingAltSeq K).items.length = K := by simp [risingAltSeq]
  obtain ⟨c, _, _, hsig⟩ := hbound (risingAltSeq K) d 0 hd hend (by omega)
  rw [hnosig c] at hsig
  cases hsig

end

end ChanLab.Signal
