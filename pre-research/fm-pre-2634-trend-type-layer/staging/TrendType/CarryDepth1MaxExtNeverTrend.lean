module

public import ChanLab.Proved.Signal.Certifier
public import Chan.Proofs.CanonicalTowerExistence

/-!
# 已否证：默认九段规则在 `.maxExt` 口径下的规范塔第 1 层完成块永不为趋势（#2634 门槛①边界）

在 `ChanLab.Proved.TrendType.ThresholdZero` 中，已对 `sameLevelRule 0 sub`（任意层深、任意账本）、
`noCapRule`（任意层深、任意账本）及 `R := carryNineRule CarryNineParams.default`（任意 `Zigzag` 深度 0、
`.maxExt` 口径）证明完成块上主线 `classifyTrend` 绝不取趋势值。

本文件以 58 段共端折线内核判例否证「把 `R + .maxExt` 的无趋势结论无条件推广到规范塔第 1 层」：
在第 1 层粗化段列上（不再是交替共端折线），途径二扩张块 `[0, 9)` 的前枢 `z0 = [0, 3)` 发生
跳空离开（离开段下标 `k = 3 = z0.stop`），且 `[3, 6)` 本身成核；`earlyTimingPullback` 从 `k + 1 = 4`
扫后枢而 `.maxExt` 贪心器从 `z0.stop = 3` 扫后枢，错位一格后两个中枢 `[0, 3)` 与 `[3, 9)`
的教义外缘满足 `gapUp`，导致主线 `classifyTrend` 返回 `some .uptrend`。
-/

namespace ChanLab.TrendType

open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Signal
open Chan.Proofs.CanonicalTower ChanLab.Signal

@[expose] public section

/-- 58 段共端折线见证：在 `R := carryNineRule CarryNineParams.default` 与 `.maxExt` 认证器下，
规范塔第 1 层切点 `[0, 9]` 的完成块 `[0, 9)` 经主线 `classifyTrend` 判为 `.uptrend`。 -/
def carryDepth1TrendWitness58 : Zigzag Nat :=
  ⟨⟨prices [500, 519, 516, 533, 528, 562, 550, 569, 540, 570, 535, 553, 528, 558, 524, 531,
            525, 562, 537, 550, 539, 562, 551, 584, 572, 582, 563, 566, 540, 578, 555, 580,
            556, 595, 563, 582, 554, 589, 558, 588, 587, 588, 574, 582, 549, 587, 554, 560,
            557, 577, 558, 563, 531, 554, 550, 551, 513, 540, 535],
    by decide +kernel⟩, by decide +kernel⟩

/-- 被否证陈述：对所有共端交替折线，默认九段规则 `R` 在 `.maxExt` 认证器下提取的规范塔第 1 层完成块上，
主线 `classifyTrend` 均只能是盘整或无值（绝不为趋势）。 -/
def CarryDepth1MaxExtNeverTrend : Prop :=
  ∀ (zz : Zigzag Nat) (d : Decomposition Nat),
    decompAtDepth1? .maxExt (carryNineRule CarryNineParams.default) .firstSegment 0 zz.toAltSeq = some d →
    ∀ b ∈ d.ledger.completed,
      classifyTrend b = some .consolidation ∨ classifyTrend b = none

end

public section

private theorem carryDepth1TrendWitness58_kernel :
    (match decompAtDepth1? .maxExt (carryNineRule CarryNineParams.default) .firstSegment 0
        carryDepth1TrendWitness58.toAltSeq with
    | none => false
    | some d => d.ledger.completed.any fun b => classifyTrend b == some TrendKind.uptrend) = true := by
  decide +kernel

/-- 内核否定证明：58 段见证 `carryDepth1TrendWitness58` 在规范塔第 1 层产出 `classifyTrend = some .uptrend`，
否证 `CarryDepth1MaxExtNeverTrend`。 -/
theorem CarryDepth1MaxExtNeverTrend_refuted : ¬ CarryDepth1MaxExtNeverTrend := by
  intro h
  have hk := carryDepth1TrendWitness58_kernel
  cases hd : decompAtDepth1? .maxExt (carryNineRule CarryNineParams.default) .firstSegment 0
      carryDepth1TrendWitness58.toAltSeq with
  | none => rw [hd] at hk; simp at hk
  | some d =>
    rw [hd] at hk
    obtain ⟨b, hb, hup⟩ := List.any_eq_true.mp hk
    have hcl : classifyTrend b = some TrendKind.uptrend := beq_iff_eq.mp hup
    rcases h carryDepth1TrendWitness58 d hd b hb with hc | hn
    · rw [hcl] at hc; cases hc
    · rw [hcl] at hn; cases hn

end

end ChanLab.TrendType
