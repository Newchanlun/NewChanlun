module

public import ChanLab.Proved.Option.RatioWitnesses
import Mathlib.Tactic.Linarith

/-!
# 已否证：看跌期权与正股反向联动时，端点相除法 (a) 与真实盘中极值法 (b) 一致且不倒挂（#2634 猜想第三批癸，Q1）

据原文 `009:30` 构造比价 K 线时，取法 (a)（端点相除 `P.high / S.high`、`P.low / S.low`）
对看跌与正股反向联动（`P > 0` 且差分 `Δ_P ≤ 0`）不成立。
最短反例 `q1PutBar` 仅需单根 2-tick 同步 K 线：正股 `S = [1, 4]`、看跌 `P = [3, 2]`（`Δ_P = -1/3 ∈ [-1, 0]`）。
取法 (a) 给出 `ratioHighA = 3/4 < 2 = ratioLowA`，不仅偏离真实盘中极值 `ratioHighB = 3` 与 `ratioLowB = 1/2`，
而且直接发生高低倒挂，破坏合法 K 线区间条件 `lo ≤ hi`。
-/

namespace ChanLab.Option.Ratio

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order Chan.Defs.Path

@[expose] public section

/-- 被否证陈述：对任意单根同步 K 线与严格递减正值看跌定价函数 `P`（满足 `Δ_P ≤ 0`），
端点相除法 (a) 给出的高点等于真实盘中最高比价且满足 `ratioLowA ≤ ratioHighA`。 -/
def Q1PutRatioBarAExact : Prop :=
  ∀ (P : Pos ℚ → Pos ℚ) (s0 : Pos ℚ) (rest : List (Pos ℚ)),
    (∀ s1 s2 : Pos ℚ, s1.1 < s2.1 → secantDelta (fun x => (P x).1) s1 s2 ≤ 0) →
    (SyncBar.ofDerived P s0 rest).ratioHighA = (SyncBar.ofDerived P s0 rest).ratioHighB ∧
    (SyncBar.ofDerived P s0 rest).ratioLowA ≤ (SyncBar.ofDerived P s0 rest).ratioHighA

end

public section

/-- 内核否定证明：以 2-tick 算例 `S = [1, 4], P = [3, 2]` 否证 `Q1PutRatioBarAExact`。 -/
theorem Q1PutRatioBarAExact_refuted : ¬ Q1PutRatioBarAExact := by
  intro h
  let P : Pos ℚ → Pos ℚ := fun s =>
    if hs : s.1 ≤ 4 then ⟨(10 - s.1) / 3, by have := s.2; linarith⟩
    else ⟨8 / s.1, by have := s.2; positivity⟩
  have hdelta : ∀ s1 s2 : Pos ℚ, s1.1 < s2.1 → secantDelta (fun x => (P x).1) s1 s2 ≤ 0 := by
    intro s1 s2 hlt
    unfold secantDelta
    have hsub : 0 < s2.1 - s1.1 := sub_pos.mpr hlt
    apply div_nonpos_of_nonpos_of_nonneg _ (le_of_lt hsub)
    dsimp only [P]
    split_ifs with h1 h2 h2
    · linarith
    · exfalso; linarith
    · have hs2 : 0 < s2.1 := s2.2
      have hgt : (4 : ℚ) < s2.1 := not_le.mp h1
      have hdiv : 8 / s2.1 < 2 := by
        rw [div_lt_iff₀ hs2]; linarith
      have hge2 : (2 : ℚ) ≤ (10 - s1.1) / 3 := by linarith
      linarith
    · have hs1 : 0 < s1.1 := s1.2
      have hs2 : 0 < s2.1 := s2.2
      have hle : 8 / s2.1 ≤ 8 / s1.1 := by
        rw [div_le_div_iff₀ hs2 hs1]
        linarith
      linarith
  have hbar : SyncBar.ofDerived P ⟨1, by norm_num⟩ [⟨4, by norm_num⟩] = q1PutBar := by
    unfold SyncBar.ofDerived q1PutBar
    dsimp only [P]
    simp only [List.map]
    have h1 : (⟨(10 - (1 : ℚ)) / 3, by norm_num⟩ : Pos ℚ) = ⟨3, by norm_num⟩ := by
      apply Subtype.ext; norm_num
    have h4 : (⟨(10 - (4 : ℚ)) / 3, by norm_num⟩ : Pos ℚ) = ⟨2, by norm_num⟩ := by
      apply Subtype.ext; norm_num
    have h1c : (1 : ℚ) ≤ 4 := by norm_num
    have h4c : (4 : ℚ) ≤ 4 := by norm_num
    simp only [h1c, h4c, ↓reduceDIte, h1, h4]
  have hres := h P ⟨1, by norm_num⟩ [⟨4, by norm_num⟩] hdelta
  rw [hbar] at hres
  have hk := q1PutBar_kernel
  linarith [hres.2, hk.1]

end

end ChanLab.Option.Ratio
