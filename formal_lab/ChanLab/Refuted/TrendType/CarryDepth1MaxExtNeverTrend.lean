module

public import ChanLab.Proved.TrendType.CarryDepth1Cases

/-!
# 已否证：默认九段规则在 `.maxExt` 口径下的规范塔第 1 层完成块永不为趋势（#2634）

58 段见证在规范塔第 1 层切点 `[0,9]` 上产生主线 `classifyTrend = some .uptrend`。
-/

namespace ChanLab.TrendType

open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Signal
open Chan.Proofs.CanonicalTower ChanLab.Signal

@[expose] public section

def CarryDepth1MaxExtNeverTrend : Prop :=
  ∀ (zz : Zigzag Nat) (d : Decomposition Nat),
    decompAtDepth1? .maxExt (carryNineRule CarryNineParams.default) .firstSegment 0 zz.toAltSeq = some d →
    ∀ b ∈ d.ledger.completed,
      classifyTrend b = some .consolidation ∨ classifyTrend b = none

end

public section

theorem CarryDepth1MaxExtNeverTrend_refuted : ¬ CarryDepth1MaxExtNeverTrend := by
  intro h
  have hk := carryDepth1TrendWitness58_kernel
  cases hd : decompAtDepth1? .maxExt (carryNineRule CarryNineParams.default) .firstSegment 0
      carryDepth1TrendWitness58.toAltSeq with
  | none => rw [hd] at hk; simp at hk
  | some d =>
    rw [hd] at hk
    obtain ⟨b, hb, hup⟩ := List.any_eq_true.mp hk
    have hcl : classifyTrend b = some TrendKind.uptrend := beq_iff_eq.mp hup
    rcases h carryDepth1TrendWitness58 d hd b hb with hc | hn
    · rw [hcl] at hc; cases hc
    · rw [hcl] at hn; cases hn

end

end ChanLab.TrendType
