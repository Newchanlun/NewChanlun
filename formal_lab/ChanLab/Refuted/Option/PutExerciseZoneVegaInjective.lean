module

public import ChanLab.Proved.Option.RatioWitnesses

/-!
# 已否证：美式看跌期权在提前行权区内仍对隐含波动率保持单射（#2634 猜想第三批癸，Q3 边界）

Q3 的正定理表明，在差分 Vega 严格为正的持有区内，期权价格与隐含波动率一一对应且严格单调。
但对处于提前行权区的美式看跌期权，`P(S, K, τ, σ) = K - S` 与隐含波动率 `σ` 无关，
两个不同隐含波动率给出同一期权价格，故隐含波动率无法由期权价唯一反演。
这标定了 Q3 类比定理的精确边界：必须限定在严格正 Vega 的持有区内。
-/

namespace ChanLab.Option.Ratio

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order

@[expose] public section

/-- 被否证陈述：对任意满足美式看跌提前行权区等式 `P(σ) = K - S`（对一切 `σ > 0`）的定价函数，
价格对隐含波动率 `σ` 仍为单射。 -/
def PutExerciseZoneVegaInjective : Prop :=
  ∀ (K S : ℚ) (P : Pos ℚ → ℚ),
    S < K →
    (∀ sig : Pos ℚ, P sig = K - S) →
    Function.Injective P

end

public section

/-- 内核否定证明：取 `K = 140, S = 100` 与常数定价 `P(σ) = 40`，两个不同波动率 `σ_1 = 1/5 ≠ 2/5 = σ_2` 同值。 -/
theorem PutExerciseZoneVegaInjective_refuted : ¬ PutExerciseZoneVegaInjective := by
  intro h
  have hinj := h 140 100 (fun _ => 40) (by norm_num) (fun _ => by norm_num)
  have heq : (⟨(1 : ℚ) / 5, by norm_num⟩ : Pos ℚ) = ⟨(2 : ℚ) / 5, by norm_num⟩ :=
    hinj rfl
  have hval : (1 : ℚ) / 5 = (2 : ℚ) / 5 := congrArg Subtype.val heq
  norm_num at hval

end

end ChanLab.Option.Ratio
