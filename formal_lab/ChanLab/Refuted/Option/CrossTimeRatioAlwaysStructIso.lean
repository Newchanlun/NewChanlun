module

public import ChanLab.Proved.Option.RatioWitnesses
import Chan.Proofs.InterfaceLaws
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# 已否证：跨时间下即使每个时刻均满足严格 `Ω > 1`，比价 `C_t/S_t` 仍与正股结构同构（#2634 猜想第三批癸，Q2 / 原 P5 锐度）

跨时间（无正股价差裕度控制）时，纯时间衰减即可翻转不同时刻之间的比价次序并破坏中枢结构。
最短 3 段反例：正股 `stockSeed3 = [2, 4, 1, 3]` 成核（核心 `[2, 3]`）；
逐时刻定价 `C_t(S) = a_t · S²`（`a = [8, 5, 4, 3]` 严格随时间递减，且每一时刻处处 `C_t > 0` 与 `Ω > 1`）
将其映成比价 `crossTimeRatio3 = [16, 20, 4, 9]`（合法交替折线，但不成核 `Center.window? 0 3 = none`）。
这说明 Q2 / 原 P5 中跨时间裕度条件不可或缺。
-/

namespace ChanLab.Option.Ratio

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order Chan.Defs.Path
open Chan.Proofs.InterfaceLaws

@[expose] public section

/-- 被否证陈述：若每个时刻 `t` 的看涨定价函数 `C_t` 均满足 `C_t > 0` 与严格 `Ω > 1`，
且随时间单调衰减（同一正股价下 `C_{t+1}(S) ≤ C_t(S)`），则跨时间比价折线仍与正股折线结构同构。 -/
def CrossTimeRatioAlwaysStructIso : Prop :=
  ∀ (C : Nat → Pos ℚ → ℚ)
    (_hpos : ∀ t s, 0 < C t s)
    (_hΩ : ∀ t (s1 s2 : Pos ℚ), s1.1 < s2.1 → 1 < secantOmega (C t) s1 s2)
    (_hdecay : ∀ t (s : Pos ℚ), C (t + 1) s ≤ C t s)
    (ps : List (Pos ℚ))
    (xs ys : List (Seg ℚ))
    (hxlen : xs.length + 1 = ps.length)
    (hylen : ys.length + 1 = ps.length),
    (∀ i (hi : i < xs.length),
      xs[i].entry = (ps[i]'(by omega)).1 ∧ xs[i].exit = (ps[i + 1]'(by omega)).1) →
    (∀ i (hi : i < ys.length),
      ys[i].entry = priceRatio (C i) (ps[i]'(by omega)) ∧
      ys[i].exit = priceRatio (C (i + 1)) (ps[i + 1]'(by omega))) →
    StructIso RRule.{0} xs ys

end

public section

/-- 内核否定证明：以 3 段成核正股 `S = [2, 4, 1, 3]` 与纯衰减定价 `C_t(S) = a_t * S^2` 否证 `CrossTimeRatioAlwaysStructIso`。 -/
theorem CrossTimeRatioAlwaysStructIso_refuted : ¬ CrossTimeRatioAlwaysStructIso := by
  intro h
  let coeff : Nat → ℚ
    | 0 => 8
    | 1 => 5
    | 2 => 4
    | _ => 3
  let C : Nat → Pos ℚ → ℚ := fun t s => coeff t * (s.1 * s.1)
  have hcoeff_pos : ∀ t, (0 : ℚ) < coeff t := by
    intro t; rcases t with _ | _ | _ | t <;> dsimp only [coeff] <;> norm_num
  have hpos : ∀ t s, 0 < C t s := by
    intro t s; dsimp only [C]; have hc := hcoeff_pos t; have hs := s.2; positivity
  have hΩ : ∀ t (s1 s2 : Pos ℚ), s1.1 < s2.1 → 1 < secantOmega (C t) s1 s2 := by
    intro t s1 s2 hlt
    unfold secantOmega secantDelta
    dsimp only [C]
    have hc : coeff t ≠ 0 := ne_of_gt (hcoeff_pos t)
    have hsub : s2.1 - s1.1 ≠ 0 := ne_of_gt (sub_pos.mpr hlt)
    have hs1 : s1.1 ≠ 0 := ne_of_gt s1.2
    have hcalc : (coeff t * (s2.1 * s2.1) - coeff t * (s1.1 * s1.1)) / (s2.1 - s1.1) * s1.1 /
        (coeff t * (s1.1 * s1.1)) = (s2.1 + s1.1) / s1.1 := by
      field_simp [hc, hsub, hs1]
      ring
    rw [hcalc, one_lt_div s1.2]
    linarith [s2.2]
  have hdecay : ∀ t (s : Pos ℚ), C (t + 1) s ≤ C t s := by
    intro t s
    dsimp only [C]
    have hsq : 0 ≤ s.1 * s.1 := mul_nonneg (le_of_lt s.2) (le_of_lt s.2)
    apply mul_le_mul_of_nonneg_right _ hsq
    rcases t with _ | _ | _ | t <;> dsimp only [coeff] <;> norm_num
  let ps : List (Pos ℚ) :=
    [⟨2, by norm_num⟩, ⟨4, by norm_num⟩, ⟨1, by norm_num⟩, ⟨3, by norm_num⟩]
  let lift : OrderEmb Nat ℚ :=
    OrderEmb.strict (fun n => (n : ℚ)) (by intro a b hlt; dsimp only; exact_mod_cast hlt)
  let xs : List (Seg ℚ) := stockSeed3.map (Seg.mapEmb lift)
  let ys : List (Seg ℚ) := crossTimeRatio3.map (Seg.mapEmb lift)
  have hxs_len : xs.length + 1 = ps.length := by decide +kernel
  have hys_len : ys.length + 1 = ps.length := by decide +kernel
  have hxs_end : ∀ i (hi : i < xs.length),
      xs[i].entry = (ps[i]'(by omega)).1 ∧ xs[i].exit = (ps[i + 1]'(by omega)).1 := by
    intro i hi
    rcases i with _ | _ | _ | k
    · show (lift.apply (stockSeed3[0]'(by decide +kernel)).entry) = 2 ∧
        (lift.apply (stockSeed3[0]'(by decide +kernel)).exit) = 4
      dsimp only [lift, OrderEmb.strict]; norm_num [stockSeed3, segsOfPricesNat, mkSegNat]
    · show (lift.apply (stockSeed3[1]'(by decide +kernel)).entry) = 4 ∧
        (lift.apply (stockSeed3[1]'(by decide +kernel)).exit) = 1
      dsimp only [lift, OrderEmb.strict]; norm_num [stockSeed3, segsOfPricesNat, mkSegNat]
    · show (lift.apply (stockSeed3[2]'(by decide +kernel)).entry) = 1 ∧
        (lift.apply (stockSeed3[2]'(by decide +kernel)).exit) = 3
      dsimp only [lift, OrderEmb.strict]; norm_num [stockSeed3, segsOfPricesNat, mkSegNat]
    · exfalso; simp [xs, stockSeed3, segsOfPricesNat, mkSegNat] at hi; omega
  have hys_end : ∀ i (hi : i < ys.length),
      ys[i].entry = priceRatio (C i) (ps[i]'(by omega)) ∧
      ys[i].exit = priceRatio (C (i + 1)) (ps[i + 1]'(by omega)) := by
    intro i hi
    rcases i with _ | _ | _ | k
    · show (lift.apply (crossTimeRatio3[0]'(by decide +kernel)).entry) = priceRatio (C 0) (ps[0]'(by decide +kernel)) ∧
        (lift.apply (crossTimeRatio3[0]'(by decide +kernel)).exit) = priceRatio (C 1) (ps[1]'(by decide +kernel))
      unfold priceRatio; dsimp only [lift, OrderEmb.strict, C, coeff, ps]; norm_num [crossTimeRatio3, segsOfPricesNat, mkSegNat]
    · show (lift.apply (crossTimeRatio3[1]'(by decide +kernel)).entry) = priceRatio (C 1) (ps[1]'(by decide +kernel)) ∧
        (lift.apply (crossTimeRatio3[1]'(by decide +kernel)).exit) = priceRatio (C 2) (ps[2]'(by decide +kernel))
      unfold priceRatio; dsimp only [lift, OrderEmb.strict, C, coeff, ps]; norm_num [crossTimeRatio3, segsOfPricesNat, mkSegNat]
    · show (lift.apply (crossTimeRatio3[2]'(by decide +kernel)).entry) = priceRatio (C 2) (ps[2]'(by decide +kernel)) ∧
        (lift.apply (crossTimeRatio3[2]'(by decide +kernel)).exit) = priceRatio (C 3) (ps[3]'(by decide +kernel))
      unfold priceRatio; dsimp only [lift, OrderEmb.strict, C, coeff, ps]; norm_num [crossTimeRatio3, segsOfPricesNat, mkSegNat]
    · exfalso; simp [ys, crossTimeRatio3, segsOfPricesNat, mkSegNat] at hi; omega
  have hiso := h C hpos hΩ hdecay ps xs ys hxs_len hys_len hxs_end hys_end
  have hwin := hiso.2.2.2.2.1 0 3
  have hxs_some : (Center.window? xs 0 3).isSome = true := by
    have hstep := structIso_of_mapEmb carryNine_default_interfaceLaws lift stockSeed3
    rw [← hstep.2.2.2.2.1 0 3]
    exact threeSeg_separation_kernels.2.1
  have hys_none : (Center.window? ys 0 3).isSome = false := by
    have hstep := structIso_of_mapEmb carryNine_default_interfaceLaws lift crossTimeRatio3
    rw [← hstep.2.2.2.2.1 0 3]
    exact threeSeg_separation_kernels.2.2.1
  rw [hxs_some, hys_none] at hwin
  cases hwin

end

end ChanLab.Option.Ratio
