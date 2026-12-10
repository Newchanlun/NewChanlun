module

public import ChanLab.Proved.Option.RatioWitnesses
import Chan.Proofs.InterfaceLaws

/-!
# 已否证：仅满足有效杠杆 `Ω ≥ 1`（允许 `Ω = 1` 退化）时，看涨比价 `C/S` 仍与正股结构同构（#2634 猜想第三批癸，Q2 / 原 P1 锐度）

同 `(τ, σ)` 下，当仅要求 `Ω ≥ 1` 而非严格 `Ω > 1` 时，线性定价 `C(S) = S` 满足 `C > 0` 与 `Ω = 1 ≥ 1`，
但比价 `C(S)/S ≡ 1` 退化为常数。
3 段不成核正股 `[3, 4, 1, 2]`（`Center.window? 0 3 = none`）经其映射后全部退化为 `[1, 1]` 并成核，
直接否证 `StructIso`。这表明 Q2/原 P1 定理中严格不等式 `Ω > 1` 不可放宽为 `Ω ≥ 1`。
-/

namespace ChanLab.Option.Ratio

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order Chan.Defs.Path
open Chan.Proofs.InterfaceLaws

@[expose] public section

/-- 被否证陈述：对任意正值定价函数 `C : Pos ℚ → ℚ`，只要差分有效杠杆处处满足 `1 ≤ Ω`，
比价 `C/S` 逐段映射后的段列就与正股段列满足 `StructIso RRule`。 -/
def RatioOmegaGeOneStructIso : Prop :=
  ∀ (C : Pos ℚ → ℚ)
    (_hpos : ∀ s, 0 < C s)
    (_hΩ : ∀ s1 s2 : Pos ℚ, s1.1 < s2.1 → 1 ≤ secantOmega C s1 s2)
    (xs : List (Seg (Pos ℚ))),
    let f : Pos ℚ → ℚ := priceRatio C
    let ys : List (Seg ℚ) := xs.map fun s =>
      let a := f s.entry
      let b := f s.exit
      ⟨s.dir, ⟨min a b, max a b, min_le_max⟩, s.source, a, b,
        ⟨min_le_left a b, le_max_left a b⟩, ⟨min_le_right a b, le_max_right a b⟩⟩
    StructIso RRule.{0} xs ys

end

public section

/-- 内核否定证明：以线性定价 `C(S) = S`（处处 `Ω = 1`）与 3 段不成核正股 `stockNoSeed3 = [3, 4, 1, 2]` 否证 `RatioOmegaGeOneStructIso`。 -/
theorem RatioOmegaGeOneStructIso_refuted : ¬ RatioOmegaGeOneStructIso := by
  intro h
  let liftNatToPosQ : OrderEmb Nat (Pos ℚ) :=
    OrderEmb.strict (fun n => ⟨(n : ℚ) + 1, by positivity⟩) (by
      intro a b hlt
      show ((a : ℚ) + 1) < ((b : ℚ) + 1)
      exact_mod_cast Nat.succ_lt_succ hlt)
  let C : Pos ℚ → ℚ := fun s => s.1
  have hpos : ∀ s : Pos ℚ, 0 < C s := fun s => s.2
  have hΩ : ∀ s1 s2 : Pos ℚ, s1.1 < s2.1 → 1 ≤ secantOmega C s1 s2 := by
    intro s1 s2 hlt
    unfold secantOmega secantDelta
    dsimp only [C]
    have hsub : s2.1 - s1.1 ≠ 0 := ne_of_gt (sub_pos.mpr hlt)
    have hs1 : s1.1 ≠ 0 := ne_of_gt s1.2
    rw [div_self hsub, one_mul, div_self hs1]
  let xs : List (Seg (Pos ℚ)) := stockNoSeed3.map (Seg.mapEmb liftNatToPosQ)
  have hiso := h C hpos hΩ xs
  have hwin := hiso.2.2.2.2.1 0 3
  have hxs_none : (Center.window? xs 0 3).isSome = false := by
    have hstep := structIso_of_mapEmb carryNine_default_interfaceLaws liftNatToPosQ stockNoSeed3
    rw [← hstep.2.2.2.2.1 0 3]
    exact threeSeg_separation_kernels.1
  have hys_some : (Center.window? (xs.map fun s =>
      let a := priceRatio C s.entry
      let b := priceRatio C s.exit
      ⟨s.dir, ⟨min a b, max a b, min_le_max⟩, s.source, a, b,
        ⟨min_le_left a b, le_max_left a b⟩, ⟨min_le_right a b, le_max_right a b⟩⟩) 0 3).isSome = true := by
    have hpr : ∀ x : Pos ℚ, priceRatio C x = 1 := fun x => div_self (ne_of_gt x.2)
    have hlen : stockNoSeed3.length = 3 := by decide +kernel
    simp only [hpr, min_self, max_self]
    unfold Center.window?
    simp only [xs, stockNoSeed3, segsOfPricesNat, mkSegNat, List.extract, List.drop, seedBounds]
    norm_num
  rw [hxs_none, hys_some] at hwin
  cases hwin

end

end ChanLab.Option.Ratio
