module

public import ChanLab.Proved.Tower.StopLossCases

/-!
# 已否证：跌回中枢即三买失败不成立（#2634 猜想第二批甲，猜想 2）

3 到 8 段全量 250,666 条序型无反例；9 段出现绝对最短反例 `coreReturnNoFail9`
（`[1, 0, 1, 0, 5, 4, 5, 2, 3, 1]`）及其 5 段前缀 `coreReturnNoFail5`（`[1, 0, 1, 0, 5, 4]`）：
前枢 `0..4` 核为 `[0, 1]`，`GG = 1`，向上三买确立于 `k = 3`（回试段 `k + 1 = 4`），
第 9 段（下标 8）终点 `1 ∈ [0, 1]` 落入前枢核内，但因后枢 `4..7` 已于第 8 段向下脱核停延且波动分离，
`isSettledOrdinary = true` 已永久锁定首块尾 `4`，延长后首块尾仍为 `4`（且任意再延长永不改写）。
-/

namespace ChanLab.Tower

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order

@[expose] public section

/-- 被否证陈述：向上三买已确立后，只要在 `k + 1` 之后存在某段终点落入前枢核 `[ZD, ZG]`，
延长后首块尾就不再是 `j`。 -/
def CoreReturnInvalidatesThirdBuy : Prop :=
  ∀ (xs ys : Zigzag Nat) (seed j k : Nat) (zMax : Center Nat),
    xs.toAltSeq.items <+: ys.toAltSeq.items →
    (walkRow (carryNineRule CarryNineParams.default) 0 xs.toAltSeq.items [] 0).head? = some j →
    firstSeedFrom xs.toAltSeq.items 0 = some seed →
    Center.window? xs.toAltSeq.items seed j = some zMax →
    zMax.departureIndex? .up xs.toAltSeq.items = some k →
    (∃ t s, k + 1 < t ∧ ys.toAltSeq.items[t]? = some s ∧
      zMax.core.lo ≤ s.zigEnd ∧ s.zigEnd ≤ zMax.core.hi) →
    (walkRow (carryNineRule CarryNineParams.default) 0 ys.toAltSeq.items [] 0).head? ≠ some j

end

public section

/-- 内核否定证明：以 9 段绝对最短反例 `coreReturnNoFail9` 否证 `CoreReturnInvalidatesThirdBuy`。 -/
theorem CoreReturnInvalidatesThirdBuy_refuted : ¬ CoreReturnInvalidatesThirdBuy := by
  intro h
  have hwit := coreReturnNoFail9_kernel
  cases hwin : Center.window? coreReturnNoFail5.toAltSeq.items 0 4 with
  | none =>
    have h4 := hwit.2.2.2.2.2.1
    simp [hwin] at h4
  | some zMax =>
    have h4 := hwit.2.2.2.2.2.1
    rw [hwin] at h4
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h4
    have hzd : zMax.core.lo = 0 := h4.1
    have hzg : zMax.core.hi = 1 := h4.2.1
    have hdep : zMax.departureIndex? .up coreReturnNoFail5.toAltSeq.items = some 3 := h4.2.2
    have hhead5 : (walkRow (carryNineRule CarryNineParams.default) 0
        coreReturnNoFail5.toAltSeq.items [] 0).head? = some 4 := by
      rw [hwit.2.2.1]; rfl
    cases hs8 : coreReturnNoFail9.toAltSeq.items[8]? with
    | none =>
      have h8 := hwit.2.2.2.2.2.2.1
      simp [hs8] at h8
    | some s8 =>
      have h8 := hwit.2.2.2.2.2.2.1
      rw [hs8] at h8
      have hend : s8.zigEnd = 1 := Option.some.inj h8
      have hne := h coreReturnNoFail5 coreReturnNoFail9 0 4 3 zMax hwit.1 hhead5
        hwit.2.2.2.2.1 hwin hdep ⟨8, s8, by omega, hs8, by omega, by omega⟩
      apply hne
      rw [hwit.2.2.2.1]
      rfl

end

end ChanLab.Tower
