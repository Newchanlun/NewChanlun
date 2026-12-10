module

public import ChanLab.Proved.TrendType.Upper

/-!
# TT4、TT5 的规范行 10 段反例数据与内核求值（#2634 走势类型层）
-/

namespace ChanLab.TrendType

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Chan.Proofs.CanonicalTower ChanLab.Tower ChanLab.Signal

@[expose] public section

def absorptionWitness10 : Zigzag Nat :=
  ⟨⟨prices [32, 52, 50, 70, 66, 73, 61, 65, 64, 83, 76],
    by decide +kernel⟩, by decide +kernel⟩

def absorptionZ0 : Center Nat :=
  (Center.window? absorptionWitness10.toAltSeq.items 0 3).get (by decide +kernel)

def absorptionZ1 : Center Nat :=
  (Center.window? absorptionWitness10.toAltSeq.items 3 6).get (by decide +kernel)

def absorptionZ2 : Center Nat :=
  (Center.window? absorptionWitness10.toAltSeq.items 6 9).get (by decide +kernel)

def absorptionA0 : AtomicBlock absorptionWitness10.toAltSeq.items :=
  ⟨0, 3, by decide +kernel, absorptionZ0, by decide +kernel, by decide +kernel, by decide +kernel⟩

def absorptionA1 : AtomicBlock absorptionWitness10.toAltSeq.items :=
  ⟨3, 6, by decide +kernel, absorptionZ1, by decide +kernel, by decide +kernel, by decide +kernel⟩

def absorptionA2 : AtomicBlock absorptionWitness10.toAltSeq.items :=
  ⟨6, 9, by decide +kernel, absorptionZ2, by decide +kernel, by decide +kernel, by decide +kernel⟩

def absorptionAbs : List (AtomicBlock absorptionWitness10.toAltSeq.items) :=
  [absorptionA0, absorptionA1, absorptionA2]

end

public section

theorem absorptionWitness10_kernel :
    walkRow (carryNineRule CarryNineParams.default) 0 absorptionWitness10.toAltSeq.items [] 0 = [3, 6, 9] ∧
    greedyCenters .maxExt absorptionWitness10.toAltSeq.items 0 3 = [absorptionZ0] ∧
    greedyCenters .maxExt absorptionWitness10.toAltSeq.items 3 6 = [absorptionZ1] ∧
    greedyCenters .maxExt absorptionWitness10.toAltSeq.items 6 9 = [absorptionZ2] ∧
    expandsWith absorptionA0.center absorptionA1.center = true ∧
    splitMaximalGroups false absorptionAbs = [[absorptionA0], [absorptionA1], [absorptionA2]] ∧
    3 ≤ (atomicUpperSegs absorptionWitness10.toAltSeq.items absorptionAbs).length ∧
    absorbedAt (atomicUpperSegs absorptionWitness10.toAltSeq.items absorptionAbs) 0 = false ∧
    3 ≤ (trendTypeUpperSegs absorptionWitness10.toAltSeq.items
      (splitMaximalGroups false absorptionAbs)).length ∧
    absorbedAt (trendTypeUpperSegs absorptionWitness10.toAltSeq.items
      (splitMaximalGroups false absorptionAbs)) 0 = false := by
  decide +kernel

end

end ChanLab.TrendType
