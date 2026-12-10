module

public import ChanLab.Proved.Option.RatioWitnesses

/-!
# 已否证：一般两独立正价标的按取法 (a) 端点相除构出的比价 K 线与真实盘中极值法 (b) 缠论成核一致（#2634 猜想第三批癸，Q1）

据原文 `009:30` 构造比价 K 线时，若两个标的在一根 K 线内部无共同单调联动，
即便每根 K 线按取法 (a) 均满足合法区间 `ratioLowA ≤ ratioHighA`，
取法 (a) 仍可能丢失盘中真实极值并改变缠论中枢成核结构。
最短 3 根同步 K 线反例 `q1IndepBar0/1/2` 中，取法 (a) 的 3 段区间 `[3,4], [1,2], [3,4]` 不成核（`CanSeedCenter = false`），
而取法 (b) 的真实 3 段区间 `[3,4], [1/2,4], [3,4]` 构成核心 `[3,4]` 的中枢（`CanSeedCenter = true`）。
-/

namespace ChanLab.Option.Ratio

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order

@[expose] public section

/-- 被否证陈述：对任意 3 根满足取法 (a) 区间合法且交替方向的两独立正价同步 K 线，
取法 (a) 构造的 3 段列与取法 (b) 真实盘中极值构造的 3 段列在 3 段成核 `CanSeedCenter` 上总一致。 -/
def Q1IndependentRatioBarAStructIso : Prop :=
  ∀ (b0 b1 b2 : SyncBar ℚ)
    (h0 : b0.ratioLowA ≤ b0.ratioHighA)
    (h1 : b1.ratioLowA ≤ b1.ratioHighA)
    (h2 : b2.ratioLowA ≤ b2.ratioHighA)
    (hb0 : b0.ratioLowB ≤ b0.ratioHighB)
    (hb1 : b1.ratioLowB ≤ b1.ratioHighB)
    (hb2 : b2.ratioLowB ≤ b2.ratioHighB),
    CanSeedCenter (mkIndepSegsA b0 b1 b2 h0 h1 h2) 0 =
      CanSeedCenter (mkIndepSegsB b0 b1 b2 hb0 hb1 hb2) 0

end

public section

/-- 内核否定证明：以 3 根 2-tick 同步 K 线 `q1IndepBar0/1/2` 否证 `Q1IndependentRatioBarAStructIso`。 -/
theorem Q1IndependentRatioBarAStructIso_refuted : ¬ Q1IndependentRatioBarAStructIso := by
  intro h
  rcases q1Indep_kernel with ⟨h0, h1, h2, hb0, hb1, hb2, hA, hB⟩
  have heq := h q1IndepBar0 q1IndepBar1 q1IndepBar2 h0 h1 h2 hb0 hb1 hb2
  rw [hA, hB] at heq
  cases heq

end

end ChanLab.Option.Ratio
