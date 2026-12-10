module

public import ChanLab.Proved.TrendType.UpperAlternationCases

/-!
# TT2 已否证：走势类型净方向粗化不自动恢复上层接口（#2634 走势类型层）

三个七段见证取自规范行；仅在规范行的双向稠密序型枚举中，7 是三类失败首现的段数。
全称命题允许任意原子块列；后两条另须上层可构成 `AltSeq`。此处不主张任意原子块域的最短性。
本文件只保留被否证陈述与对应否定定理，见证数据在 `Proved/TrendType/UpperAlternationCases.lean`。
-/

namespace ChanLab.TrendType

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Chan.Proofs.BaseInstanceBasics

@[expose] public section

def TrendTypeUpperAlwaysAlternates : Prop :=
  ∀ (xs : List (Seg Nat)) (abs : List (AtomicBlock xs)),
    (trendTypeUpperSegs xs (splitMaximalGroups false abs)).IsChain (fun a b => a.dir ≠ b.dir)

def TrendTypeUpperAlwaysStrictPriceDir : Prop :=
  ∀ (xs : List (Seg Nat)) (abs : List (AtomicBlock xs)) (s : AltSeq Nat),
    s.items = trendTypeUpperSegs xs (splitMaximalGroups false abs) → HasStrictPriceDir s

def TrendTypeUpperAlwaysZigzag : Prop :=
  ∀ (xs : List (Seg Nat)) (abs : List (AtomicBlock xs)) (s : AltSeq Nat),
    s.items = trendTypeUpperSegs xs (splitMaximalGroups false abs) → IsZigzagAlt s

end

public section

theorem TrendTypeUpperAlwaysAlternates_refuted : ¬ TrendTypeUpperAlwaysAlternates := by
  intro h
  exact tt2AltWitness7_kernel.2.2 (h tt2AltWitness7.toAltSeq.items tt2AltAbs)

theorem TrendTypeUpperAlwaysStrictPriceDir_refuted : ¬ TrendTypeUpperAlwaysStrictPriceDir := by
  intro h
  exact tt2StrictWitness7_kernel.2.2
    (h tt2StrictWitness7.toAltSeq.items tt2StrictAbs tt2StrictAltSeq rfl)

theorem TrendTypeUpperAlwaysZigzag_refuted : ¬ TrendTypeUpperAlwaysZigzag := by
  intro h
  exact tt2ZigzagWitness7_kernel.2.2.2.2
    (h tt2ZigzagWitness7.toAltSeq.items tt2Zigzag7Abs tt2Zigzag7AltSeq rfl)

end

end ChanLab.TrendType
