module

public import ChanLab.Proved.Signal.OscillationCountBound

/-!
# 已否证：同一中枢内确认版震荡买点价格单调（依次不低于前一个或依次不高于前一个）（#2634 猜想第三批己，S3）

在默认九段规则 `R := carryNineRule CarryNineParams.default` 与 `.maxExt` 中枢口径（`origin = 0`）下，
同一中枢覆盖生存期 `[z.start + 3, z.stop]` 内相邻两个确认版震荡买点的实价（段出口价）既不必然单调不降，
也不必然单调不升。

两项最小反例均在 **6 段** 处取得（3 至 5 段内单中枢至多 1 个确认版震荡买点，故 6 段为精确最短长度）：
1. `OscillationBuyPriceNonDecreasing`（依次不低于前一个）：
   6 段折线 `[1, 0, 2, 1, 2, 0, 1]`，中枢 `z = [0, 6)` 核 `[1, 2]`，
   在切点 `3` 触发确认版震荡买点（实价 `1`），在切点 `5` 再次触发确认版震荡买点（实价 `0 < 1`）。
2. `OscillationBuyPriceNonIncreasing`（依次不高于前一个）：
   6 段折线 `[2, 1, 2, 0, 2, 1, 2]`，中枢 `z = [0, 6)` 核 `[1, 2]`，
   在切点 `3` 触发确认版震荡买点（实价 `0`），在切点 `5` 再次触发确认版震荡买点（实价 `1 > 0`）。
-/

namespace ChanLab.Signal

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Signal
open Chan.Proofs.CanonicalTower

@[expose] public section

/-- 被否证陈述（S3 买点价格单调不降）：在 `R`（`.maxExt`, `origin = 0`）下，
同一已登记中枢 `z` 覆盖生存期 `[z.start + 3, z.stop]` 内的任意两个确认版震荡买点
（`c1 < c2`），后一个买点的实价不低于前一个买点（`p1 ≤ p2`）。 -/
def OscillationBuyPriceNonDecreasing : Prop :=
  ∀ (zz : Zigzag Nat) (d : Decomposition Nat) (z : Center Nat) (c1 c2 p1 p2 : Nat),
    decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0 zz.toAltSeq.items = some d →
    z ∈ d.ledger.centers →
    z.start + 3 ≤ c1 → c1 < c2 → c2 ≤ z.stop →
    isConfirmedOscillationBuy d c1 = true →
    isConfirmedOscillationBuy d c2 = true →
    (d.prices? (c1 - 1)).map Prod.snd = some p1 →
    (d.prices? (c2 - 1)).map Prod.snd = some p2 →
    p1 ≤ p2

/-- 被否证陈述（S3 买点价格单调不升）：在 `R`（`.maxExt`, `origin = 0`）下，
同一已登记中枢 `z` 覆盖生存期 `[z.start + 3, z.stop]` 内的任意两个确认版震荡买点
（`c1 < c2`），后一个买点的实价不高于前一个买点（`p2 ≤ p1`）。 -/
def OscillationBuyPriceNonIncreasing : Prop :=
  ∀ (zz : Zigzag Nat) (d : Decomposition Nat) (z : Center Nat) (c1 c2 p1 p2 : Nat),
    decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0 zz.toAltSeq.items = some d →
    z ∈ d.ledger.centers →
    z.start + 3 ≤ c1 → c1 < c2 → c2 ≤ z.stop →
    isConfirmedOscillationBuy d c1 = true →
    isConfirmedOscillationBuy d c2 = true →
    (d.prices? (c1 - 1)).map Prod.snd = some p1 →
    (d.prices? (c2 - 1)).map Prod.snd = some p2 →
    p2 ≤ p1

end

public section

/-- 内核否定证明：以 6 段最短反例 `[1, 0, 2, 1, 2, 0, 1]` 否证 `OscillationBuyPriceNonDecreasing`。 -/
theorem OscillationBuyPriceNonDecreasing_refuted : ¬ OscillationBuyPriceNonDecreasing := by
  intro h
  let oscBuyNonDecWit6 : Zigzag Nat :=
    ⟨⟨prices [1, 0, 2, 1, 2, 0, 1], by decide +kernel⟩, by decide +kernel⟩
  have hdec : (match decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0
        oscBuyNonDecWit6.toAltSeq.items with
      | some d =>
        d.ledger.centers.any (fun z => decide (z.start = 0 ∧ z.stop = 6)) &&
        isConfirmedOscillationBuy d 3 &&
        isConfirmedOscillationBuy d 5 &&
        ((d.prices? 2).map Prod.snd == some 1) &&
        ((d.prices? 4).map Prod.snd == some 0)
      | none => false) = true := by decide +kernel
  cases hd : decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0
      oscBuyNonDecWit6.toAltSeq.items with
  | none => rw [hd] at hdec; cases hdec
  | some d =>
    rw [hd] at hdec
    simp only [Bool.and_eq_true, beq_iff_eq] at hdec
    obtain ⟨⟨⟨⟨hz_any, hb3⟩, hb5⟩, hp3⟩, hp5⟩ := hdec
    obtain ⟨z, hz_mem, hz_eq⟩ := List.any_eq_true.mp hz_any
    have hz06 := of_decide_eq_true hz_eq
    have hle := h oscBuyNonDecWit6 d z 3 5 1 0 hd hz_mem (by omega) (by omega) (by omega)
      hb3 hb5 hp3 hp5
    omega

/-- 内核否定证明：以 6 段最短反例 `[2, 1, 2, 0, 2, 1, 2]` 否证 `OscillationBuyPriceNonIncreasing`。 -/
theorem OscillationBuyPriceNonIncreasing_refuted : ¬ OscillationBuyPriceNonIncreasing := by
  intro h
  let oscBuyNonIncWit6 : Zigzag Nat :=
    ⟨⟨prices [2, 1, 2, 0, 2, 1, 2], by decide +kernel⟩, by decide +kernel⟩
  have hdec : (match decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0
        oscBuyNonIncWit6.toAltSeq.items with
      | some d =>
        d.ledger.centers.any (fun z => decide (z.start = 0 ∧ z.stop = 6)) &&
        isConfirmedOscillationBuy d 3 &&
        isConfirmedOscillationBuy d 5 &&
        ((d.prices? 2).map Prod.snd == some 0) &&
        ((d.prices? 4).map Prod.snd == some 1)
      | none => false) = true := by decide +kernel
  cases hd : decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0
      oscBuyNonIncWit6.toAltSeq.items with
  | none => rw [hd] at hdec; cases hdec
  | some d =>
    rw [hd] at hdec
    simp only [Bool.and_eq_true, beq_iff_eq] at hdec
    obtain ⟨⟨⟨⟨hz_any, hb3⟩, hb5⟩, hp3⟩, hp5⟩ := hdec
    obtain ⟨z, hz_mem, hz_eq⟩ := List.any_eq_true.mp hz_any
    have hz06 := of_decide_eq_true hz_eq
    have hle := h oscBuyNonIncWit6 d z 3 5 0 1 hd hz_mem (by omega) (by omega) (by omega)
      hb3 hb5 hp3 hp5
    omega

end

end ChanLab.Signal
