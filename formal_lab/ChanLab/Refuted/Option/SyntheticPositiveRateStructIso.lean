module

public import ChanLab.Proved.Option.RatioWitnesses
import Chan.Proofs.InterfaceLaws

/-!
# 已否证：`r > 0` 时满足无股息美式平价不等式的合成正股 `C - P` 仍与正股结构同构或对偶同构（#2634 猜想第三批癸，P3 锐度）

在无股息美式平价不等式 `S - K ≤ C - P ≤ S - K·D`（其中 `0 < D = e^{-rτ} < 1`）下，
当正股价差未超过带宽 `K·(1 - D)` 时，看跌提前行权溢价在带内的变动即可颠倒端点次序并破坏中枢核心。
最短 3 段反例：`K = 100, D = 9/10`（带宽 `10`），正股 `parityStock3 = [125, 145, 100, 126]` 成核（核心 `[125, 126]`），
合成正股 `paritySynth3 = [35, 50, 5, 26]` 逐点落在 `[S - 100, S - 90]` 内，
但第 3 根看跌提前行权溢价拉满带宽，把 `S_3 = 126 > S_0 = 125` 翻转为 `Y_3 = 26 < Y_0 = 35`，使三段彻底不成核。
因此 `r > 0` 时的合成正股既不在正股结构同构类里，也不在其对偶同构类里。
-/

namespace ChanLab.Option.Ratio

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order Chan.Defs.Path
open Chan.Proofs.InterfaceLaws

@[expose] public section

/-- 被否证陈述：对任意行权价 `K > 0` 与贴现因子 `0 < D < 1`（对应 `r > 0`），
只要合成正股折线 `ys` 逐端点落在无股息美式平价带 `[S - K, S - K·D]` 内，
`ys` 就必与正股 `xs` 满足 `StructIso RRule` 或 `StructDualIso RRule`。 -/
def SyntheticPositiveRateStructIso : Prop :=
  ∀ (K D : ℚ) (_hK : 0 < K) (_hD0 : 0 < D) (_hD1 : D < 1)
    (xs ys : List (Seg ℚ)) (hlen : xs.length = ys.length),
    (∀ i (hi : i < xs.length),
      xs[i].entry - K ≤ (ys[i]'(by omega)).entry ∧
      (ys[i]'(by omega)).entry ≤ xs[i].entry - K * D ∧
      xs[i].exit - K ≤ (ys[i]'(by omega)).exit ∧
      (ys[i]'(by omega)).exit ≤ xs[i].exit - K * D) →
    StructIso RRule.{0} xs ys ∨ StructDualIso RRule.{0} xs ys

end

public section

/-- 内核否定证明：以 3 段反例 `parityStock3 = [125, 145, 100, 126]` 与 `paritySynth3 = [35, 50, 5, 26]`
（`K = 100, D = 9/10`）否证 `SyntheticPositiveRateStructIso`。 -/
theorem SyntheticPositiveRateStructIso_refuted : ¬ SyntheticPositiveRateStructIso := by
  intro h
  let lift : OrderEmb Nat ℚ :=
    OrderEmb.strict (fun n => (n : ℚ)) (by intro a b hlt; dsimp only; exact_mod_cast hlt)
  let xs : List (Seg ℚ) := parityStock3.map (Seg.mapEmb lift)
  let ys : List (Seg ℚ) := paritySynth3.map (Seg.mapEmb lift)
  have hlen : xs.length = ys.length := by decide +kernel
  have hband : ∀ i (hi : i < xs.length),
      xs[i].entry - 100 ≤ (ys[i]'(by omega)).entry ∧
      (ys[i]'(by omega)).entry ≤ xs[i].entry - 100 * (9 / 10 : ℚ) ∧
      xs[i].exit - 100 ≤ (ys[i]'(by omega)).exit ∧
      (ys[i]'(by omega)).exit ≤ xs[i].exit - 100 * (9 / 10 : ℚ) := by
    intro i hi
    rcases i with _ | _ | _ | k
    · show (lift.apply (parityStock3[0]'(by decide +kernel)).entry) - 100 ≤ (lift.apply (paritySynth3[0]'(by decide +kernel)).entry) ∧
        (lift.apply (paritySynth3[0]'(by decide +kernel)).entry) ≤ (lift.apply (parityStock3[0]'(by decide +kernel)).entry) - 100 * (9 / 10 : ℚ) ∧
        (lift.apply (parityStock3[0]'(by decide +kernel)).exit) - 100 ≤ (lift.apply (paritySynth3[0]'(by decide +kernel)).exit) ∧
        (lift.apply (paritySynth3[0]'(by decide +kernel)).exit) ≤ (lift.apply (parityStock3[0]'(by decide +kernel)).exit) - 100 * (9 / 10 : ℚ)
      dsimp only [lift, OrderEmb.strict]; norm_num [parityStock3, paritySynth3, segsOfPricesNat, mkSegNat]
    · show (lift.apply (parityStock3[1]'(by decide +kernel)).entry) - 100 ≤ (lift.apply (paritySynth3[1]'(by decide +kernel)).entry) ∧
        (lift.apply (paritySynth3[1]'(by decide +kernel)).entry) ≤ (lift.apply (parityStock3[1]'(by decide +kernel)).entry) - 100 * (9 / 10 : ℚ) ∧
        (lift.apply (parityStock3[1]'(by decide +kernel)).exit) - 100 ≤ (lift.apply (paritySynth3[1]'(by decide +kernel)).exit) ∧
        (lift.apply (paritySynth3[1]'(by decide +kernel)).exit) ≤ (lift.apply (parityStock3[1]'(by decide +kernel)).exit) - 100 * (9 / 10 : ℚ)
      dsimp only [lift, OrderEmb.strict]; norm_num [parityStock3, paritySynth3, segsOfPricesNat, mkSegNat]
    · show (lift.apply (parityStock3[2]'(by decide +kernel)).entry) - 100 ≤ (lift.apply (paritySynth3[2]'(by decide +kernel)).entry) ∧
        (lift.apply (paritySynth3[2]'(by decide +kernel)).entry) ≤ (lift.apply (parityStock3[2]'(by decide +kernel)).entry) - 100 * (9 / 10 : ℚ) ∧
        (lift.apply (parityStock3[2]'(by decide +kernel)).exit) - 100 ≤ (lift.apply (paritySynth3[2]'(by decide +kernel)).exit) ∧
        (lift.apply (paritySynth3[2]'(by decide +kernel)).exit) ≤ (lift.apply (parityStock3[2]'(by decide +kernel)).exit) - 100 * (9 / 10 : ℚ)
      dsimp only [lift, OrderEmb.strict]; norm_num [parityStock3, paritySynth3, segsOfPricesNat, mkSegNat]
    · exfalso; simp [xs, parityStock3, segsOfPricesNat, mkSegNat] at hi; omega
  have hdisj := h 100 (9 / 10) (by norm_num) (by norm_num) (by norm_num) xs ys hlen hband
  have hxs_some : (Center.window? xs 0 3).isSome = true := by
    have hstep := structIso_of_mapEmb carryNine_default_interfaceLaws lift parityStock3
    rw [← hstep.2.2.2.2.1 0 3]
    exact threeSeg_separation_kernels.2.2.2.1
  have hys_none : (Center.window? ys 0 3).isSome = false := by
    have hstep := structIso_of_mapEmb carryNine_default_interfaceLaws lift paritySynth3
    rw [← hstep.2.2.2.2.1 0 3]
    exact threeSeg_separation_kernels.2.2.2.2.1
  rcases hdisj with hiso | hdual
  · have hw := hiso.2.2.2.2.1 0 3
    rw [hxs_some, hys_none] at hw
    cases hw
  · have hw := hdual.2.2.2.2.1 0 3
    rw [hxs_some, hys_none] at hw
    cases hw

end

end ChanLab.Option.Ratio
