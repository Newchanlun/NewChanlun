module

public import ChanLab.Proved.Option.RatioWitnesses

/-!
# 已否证：看涨期权到期内在价值 `max(S - K, 0)` 总落在正股结构同构类或对偶同构类中（#2634 猜想第三批癸，结构同构类归属 / 原 P4）

到期内在价值 `S ↦ max(S - K, 0)` 在虚值区（`S ≤ K`）被截断为常数 `0`，不是严格单调映射。
最短 3 段反例：取行权价 `K = 10` 与 3 段不成核正股 `expiryStock3 = [10, 12, 5, 7]`
（三段 `[10, 12], [5, 12], [5, 7]` 无公共重叠，`Center.window? 0 3 = none`）；
到期内在价值将其映为 `[0, 2], [0, 2], [0, 0]`，在 `0` 线重合而成核（`Center.window? 0 3 = some _`）。
因而到期内在价值既不在正股结构同构类中，也不在正股对偶同构类中。
-/

namespace ChanLab.Option.Ratio

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order

@[expose] public section

/-- 被否证陈述：对任意行权价 `K` 与正股段列 `xs`，看涨期权到期内在价值（截断减法 `s ↦ s - K`）
逐段映射所得的段列必落在正股的结构同构类或对偶同构类中。 -/
def ExpiryIntrinsicInClass : Prop :=
  ∀ (K : Nat) (xs : List (Seg Nat)),
    let ys := xs.map (mapSegTotalNat (fun s => s - K))
    StructIso RRule.{0} xs ys ∨ StructDualIso RRule.{0} xs ys

end

public section

/-- 内核否定证明：以 `K = 10` 与 3 段不成核正股 `expiryStock3 = [10, 12, 5, 7]` 否证 `ExpiryIntrinsicInClass`。 -/
theorem ExpiryIntrinsicInClass_refuted : ¬ ExpiryIntrinsicInClass := by
  intro h
  have hdisj := h 10 expiryStock3
  have hxs_none : (Center.window? expiryStock3 0 3).isSome = false :=
    threeSeg_separation_kernels.2.2.2.2.2.2.2.1
  have hys_some : (Center.window? expiryIntrinsic3 0 3).isSome = true :=
    threeSeg_separation_kernels.2.2.2.2.2.2.2.2
  rcases hdisj with hiso | hdual
  · have hw := hiso.2.2.2.2.1 0 3
    rw [hxs_none] at hw
    change false = (Center.window? expiryIntrinsic3 0 3).isSome at hw
    rw [hys_some] at hw
    cases hw
  · have hw := hdual.2.2.2.2.1 0 3
    rw [hxs_none] at hw
    change (Center.window? expiryIntrinsic3 0 3).isSome = false at hw
    rw [hys_some] at hw
    cases hw

end

end ChanLab.Option.Ratio
