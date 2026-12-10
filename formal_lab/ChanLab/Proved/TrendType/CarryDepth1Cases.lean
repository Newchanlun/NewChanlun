module

public import ChanLab.Proved.Signal.Certifier
public import Chan.Proofs.CanonicalTowerExistence

/-!
# 默认九段规则第 1 层趋势分类反例数据（#2634 走势类型层）
-/

namespace ChanLab.TrendType

open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Signal
open Chan.Proofs.CanonicalTower ChanLab.Signal

@[expose] public section

def carryDepth1TrendWitness58 : Zigzag Nat :=
  ⟨⟨prices [500, 519, 516, 533, 528, 562, 550, 569, 540, 570, 535, 553, 528, 558, 524, 531,
            525, 562, 537, 550, 539, 562, 551, 584, 572, 582, 563, 566, 540, 578, 555, 580,
            556, 595, 563, 582, 554, 589, 558, 588, 587, 588, 574, 582, 549, 587, 554, 560,
            557, 577, 558, 563, 531, 554, 550, 551, 513, 540, 535],
    by decide +kernel⟩, by decide +kernel⟩

end

public section

theorem carryDepth1TrendWitness58_kernel :
    (match decompAtDepth1? .maxExt (carryNineRule CarryNineParams.default) .firstSegment 0
        carryDepth1TrendWitness58.toAltSeq with
    | none => false
    | some d => d.ledger.completed.any fun b => classifyTrend b == some TrendKind.uptrend) = true := by
  decide +kernel

end

end ChanLab.TrendType
