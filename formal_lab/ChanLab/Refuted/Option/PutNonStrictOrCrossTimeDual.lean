module

public import ChanLab.Proved.Option.RatioWitnesses
import Chan.Proofs.InterfaceLaws
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# 已否证：美式看跌离开提前行权区跨时间持有时，即使逐时刻严格递减（`Δ_P < 0`）仍与正股结构对偶同构（#2634 猜想第三批癸，P3b 锐度）

在提前行权区内，美式看跌满足 `P = K - S`，与时间 `τ` 和隐含波动率 `σ` 无关，故跨时间仍严格对偶同构。
一旦离开行权区进入持有区，即使每一时刻定价函数仍满足正值与严格递减（`Δ_P ∈ (-1, 0)`），
跨时间的时间价值衰减也会破坏对偶同构。
最短 3 段反例：正股 `holdStock3 = [6, 8, 2, 4]` 不成核（`Center.window? 0 3 = none`），
逐时刻持有区看跌 `P_t(S) = c_t - S / 2`（`c = [10, 9, 8, 5]` 纯单调衰减，`Δ_P = -1/2`）
将其映成合法交替看跌折线 `holdPut3 = [7, 5, 7, 3]`，三段 `[5,7], [5,7], [3,7]` 成核（`Center.window? 0 3 = some _`）。
-/

namespace ChanLab.Option.Ratio

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order Chan.Defs.Path
open Chan.Proofs.InterfaceLaws

@[expose] public section

/-- 被否证陈述：若每个时刻 `t` 的持有区看跌定价函数 `P_t` 均严格递减且满足 `-1 ≤ Δ_P < 0`，
且随时间单调衰减（同一正股价下 `P_{t+1}(S) ≤ P_t(S)`），则跨时间看跌折线仍与正股折线结构对偶同构。 -/
def PutNonStrictOrCrossTimeDual : Prop :=
  ∀ (P : Nat → ℚ → ℚ)
    (_hdelta : ∀ t s1 s2, s1 < s2 → -1 ≤ (P t s2 - P t s1) / (s2 - s1) ∧
      (P t s2 - P t s1) / (s2 - s1) < 0)
    (_hdecay : ∀ t s, P (t + 1) s ≤ P t s)
    (ps : List ℚ)
    (xs ys : List (Seg ℚ))
    (hxlen : xs.length + 1 = ps.length)
    (hylen : ys.length + 1 = ps.length),
    (∀ i (hi : i < xs.length),
      xs[i].entry = ps[i]'(by omega) ∧ xs[i].exit = ps[i + 1]'(by omega)) →
    (∀ i (hi : i < ys.length),
      ys[i].entry = P i (ps[i]'(by omega)) ∧ ys[i].exit = P (i + 1) (ps[i + 1]'(by omega))) →
    StructDualIso RRule.{0} xs ys

end

public section

/-- 内核否定证明：以 3 段不成核正股 `holdStock3 = [6, 8, 2, 4]` 与衰减持有区看跌 `holdPut3 = [7, 5, 7, 3]`
否证 `PutNonStrictOrCrossTimeDual`。 -/
theorem PutNonStrictOrCrossTimeDual_refuted : ¬ PutNonStrictOrCrossTimeDual := by
  intro h
  let c : Nat → ℚ
    | 0 => 10
    | 1 => 9
    | 2 => 8
    | _ => 5
  let P : Nat → ℚ → ℚ := fun t s => c t - s / 2
  have hdelta : ∀ t s1 s2, s1 < s2 → -1 ≤ (P t s2 - P t s1) / (s2 - s1) ∧
      (P t s2 - P t s1) / (s2 - s1) < 0 := by
    intro t s1 s2 hlt
    dsimp only [P]
    have hsub : s2 - s1 ≠ 0 := ne_of_gt (sub_pos.mpr hlt)
    have hcalc : (c t - s2 / 2 - (c t - s1 / 2)) / (s2 - s1) = -(1 / 2 : ℚ) := by
      field_simp [hsub]
      ring
    rw [hcalc]
    constructor <;> norm_num
  have hdecay : ∀ t s, P (t + 1) s ≤ P t s := by
    intro t s
    dsimp only [P]
    have hc : c (t + 1) ≤ c t := by
      rcases t with _ | _ | _ | k <;> dsimp only [c] <;> norm_num
    linarith
  let ps : List ℚ := [6, 8, 2, 4]
  let lift : OrderEmb Nat ℚ :=
    OrderEmb.strict (fun n => (n : ℚ)) (by intro a b hlt; dsimp only; exact_mod_cast hlt)
  let xs : List (Seg ℚ) := holdStock3.map (Seg.mapEmb lift)
  let ys : List (Seg ℚ) := holdPut3.map (Seg.mapEmb lift)
  have hxs_len : xs.length + 1 = ps.length := by decide +kernel
  have hys_len : ys.length + 1 = ps.length := by decide +kernel
  have hxs_end : ∀ i (hi : i < xs.length),
      xs[i].entry = ps[i]'(by omega) ∧ xs[i].exit = ps[i + 1]'(by omega) := by
    intro i hi
    rcases i with _ | _ | _ | k
    · show (lift.apply (holdStock3[0]'(by decide +kernel)).entry) = 6 ∧
        (lift.apply (holdStock3[0]'(by decide +kernel)).exit) = 8
      dsimp only [lift, OrderEmb.strict]; norm_num [holdStock3, segsOfPricesNat, mkSegNat]
    · show (lift.apply (holdStock3[1]'(by decide +kernel)).entry) = 8 ∧
        (lift.apply (holdStock3[1]'(by decide +kernel)).exit) = 2
      dsimp only [lift, OrderEmb.strict]; norm_num [holdStock3, segsOfPricesNat, mkSegNat]
    · show (lift.apply (holdStock3[2]'(by decide +kernel)).entry) = 2 ∧
        (lift.apply (holdStock3[2]'(by decide +kernel)).exit) = 4
      dsimp only [lift, OrderEmb.strict]; norm_num [holdStock3, segsOfPricesNat, mkSegNat]
    · exfalso; simp [xs, holdStock3, segsOfPricesNat, mkSegNat] at hi; omega
  have hys_end : ∀ i (hi : i < ys.length),
      ys[i].entry = P i (ps[i]'(by omega)) ∧ ys[i].exit = P (i + 1) (ps[i + 1]'(by omega)) := by
    intro i hi
    rcases i with _ | _ | _ | k
    · show (lift.apply (holdPut3[0]'(by decide +kernel)).entry) = P 0 6 ∧
        (lift.apply (holdPut3[0]'(by decide +kernel)).exit) = P 1 8
      dsimp only [lift, OrderEmb.strict, P, c]; norm_num [holdPut3, segsOfPricesNat, mkSegNat]
    · show (lift.apply (holdPut3[1]'(by decide +kernel)).entry) = P 1 8 ∧
        (lift.apply (holdPut3[1]'(by decide +kernel)).exit) = P 2 2
      dsimp only [lift, OrderEmb.strict, P, c]; norm_num [holdPut3, segsOfPricesNat, mkSegNat]
    · show (lift.apply (holdPut3[2]'(by decide +kernel)).entry) = P 2 2 ∧
        (lift.apply (holdPut3[2]'(by decide +kernel)).exit) = P 3 4
      dsimp only [lift, OrderEmb.strict, P, c]; norm_num [holdPut3, segsOfPricesNat, mkSegNat]
    · exfalso; simp [ys, holdPut3, segsOfPricesNat, mkSegNat] at hi; omega
  have hdual := h P hdelta hdecay ps xs ys hxs_len hys_len hxs_end hys_end
  have hwin := hdual.2.2.2.2.1 0 3
  have hxs_none : (Center.window? xs 0 3).isSome = false := by
    have hstep := structIso_of_mapEmb carryNine_default_interfaceLaws lift holdStock3
    rw [← hstep.2.2.2.2.1 0 3]
    exact threeSeg_separation_kernels.2.2.2.2.2.1
  have hys_some : (Center.window? ys 0 3).isSome = true := by
    have hstep := structIso_of_mapEmb carryNine_default_interfaceLaws lift holdPut3
    rw [← hstep.2.2.2.2.1 0 3]
    exact threeSeg_separation_kernels.2.2.2.2.2.2.1
  rw [hxs_none, hys_some] at hwin
  cases hwin

end

end ChanLab.Option.Ratio
