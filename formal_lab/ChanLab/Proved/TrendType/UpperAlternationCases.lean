module

public import ChanLab.Proved.TrendType.Upper

/-!
# TT2 反例数据与内核求值（#2634 走势类型层）

本模块只承载可复用见证，否证陈述本身位于 `ChanLab.Refuted.TrendType.UpperAlternation`。
-/

namespace ChanLab.TrendType

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Chan.Proofs.CanonicalTower Chan.Proofs.BaseInstanceBasics ChanLab.Tower ChanLab.Signal

@[expose] public section

def tt2AltWitness7 : Zigzag Nat :=
  ⟨⟨prices [0, 4, 3, 4, 1, 2, 0, 2], by decide +kernel⟩, by decide +kernel⟩

def tt2AltZ0 : Center Nat :=
  (Center.window? tt2AltWitness7.toAltSeq.items 0 4).get (by decide +kernel)

def tt2AltZ1 : Center Nat :=
  (Center.window? tt2AltWitness7.toAltSeq.items 4 7).get (by decide +kernel)

def tt2AltA0 : AtomicBlock tt2AltWitness7.toAltSeq.items :=
  ⟨0, 4, by decide +kernel, tt2AltZ0, by decide +kernel, by decide +kernel, by decide +kernel⟩

def tt2AltA1 : AtomicBlock tt2AltWitness7.toAltSeq.items :=
  ⟨4, 7, by decide +kernel, tt2AltZ1, by decide +kernel, by decide +kernel, by decide +kernel⟩

def tt2AltAbs : List (AtomicBlock tt2AltWitness7.toAltSeq.items) := [tt2AltA0, tt2AltA1]

def tt2StrictWitness7 : Zigzag Nat :=
  ⟨⟨prices [0, 3, 2, 3, 0, 1, 0, 1], by decide +kernel⟩, by decide +kernel⟩

def tt2StrictZ0 : Center Nat :=
  (Center.window? tt2StrictWitness7.toAltSeq.items 0 4).get (by decide +kernel)

def tt2StrictZ1 : Center Nat :=
  (Center.window? tt2StrictWitness7.toAltSeq.items 4 7).get (by decide +kernel)

def tt2StrictA0 : AtomicBlock tt2StrictWitness7.toAltSeq.items :=
  ⟨0, 4, by decide +kernel, tt2StrictZ0, by decide +kernel, by decide +kernel, by decide +kernel⟩

def tt2StrictA1 : AtomicBlock tt2StrictWitness7.toAltSeq.items :=
  ⟨4, 7, by decide +kernel, tt2StrictZ1, by decide +kernel, by decide +kernel, by decide +kernel⟩

def tt2StrictAbs : List (AtomicBlock tt2StrictWitness7.toAltSeq.items) := [tt2StrictA0, tt2StrictA1]

def tt2StrictAltSeq : AltSeq Nat :=
  ⟨trendTypeUpperSegs tt2StrictWitness7.toAltSeq.items (splitMaximalGroups false tt2StrictAbs),
    by decide +kernel⟩

def tt2ZigzagWitness7 : Zigzag Nat :=
  ⟨⟨prices [0, 1, 0, 3, 2, 4, 0, 1], by decide +kernel⟩, by decide +kernel⟩

def tt2Zigzag7Z0 : Center Nat :=
  (Center.window? tt2ZigzagWitness7.toAltSeq.items 0 3).get (by decide +kernel)

def tt2Zigzag7Z1 : Center Nat :=
  (Center.window? tt2ZigzagWitness7.toAltSeq.items 3 6).get (by decide +kernel)

def tt2Zigzag7A0 : AtomicBlock tt2ZigzagWitness7.toAltSeq.items :=
  ⟨0, 3, by decide +kernel, tt2Zigzag7Z0, by decide +kernel, by decide +kernel, by decide +kernel⟩

def tt2Zigzag7A1 : AtomicBlock tt2ZigzagWitness7.toAltSeq.items :=
  ⟨3, 6, by decide +kernel, tt2Zigzag7Z1, by decide +kernel, by decide +kernel, by decide +kernel⟩

def tt2Zigzag7Abs : List (AtomicBlock tt2ZigzagWitness7.toAltSeq.items) :=
  [tt2Zigzag7A0, tt2Zigzag7A1]

def tt2Zigzag7AltSeq : AltSeq Nat :=
  ⟨trendTypeUpperSegs tt2ZigzagWitness7.toAltSeq.items (splitMaximalGroups false tt2Zigzag7Abs),
    by decide +kernel⟩

end

public section

theorem tt2AltWitness7_kernel :
    walkRow (carryNineRule CarryNineParams.default) 0 tt2AltWitness7.toAltSeq.items [] 0 = [7] ∧
    greedyCenters .maxExt tt2AltWitness7.toAltSeq.items 0 7 = [tt2AltZ0, tt2AltZ1] ∧
    ¬ (trendTypeUpperSegs tt2AltWitness7.toAltSeq.items
      (splitMaximalGroups false tt2AltAbs)).IsChain (fun a b => a.dir ≠ b.dir) := by
  decide +kernel

theorem tt2StrictWitness7_kernel :
    walkRow (carryNineRule CarryNineParams.default) 0 tt2StrictWitness7.toAltSeq.items [] 0 = [7] ∧
    greedyCenters .maxExt tt2StrictWitness7.toAltSeq.items 0 7 = [tt2StrictZ0, tt2StrictZ1] ∧
    ¬ HasStrictPriceDir tt2StrictAltSeq := by
  unfold HasStrictPriceDir
  decide +kernel

theorem tt2ZigzagWitness7_kernel :
    walkRow (carryNineRule CarryNineParams.default) 0 tt2ZigzagWitness7.toAltSeq.items [] 0 = [3, 6] ∧
    greedyCenters .maxExt tt2ZigzagWitness7.toAltSeq.items 0 3 = [tt2Zigzag7Z0] ∧
    greedyCenters .maxExt tt2ZigzagWitness7.toAltSeq.items 3 6 = [tt2Zigzag7Z1] ∧
    HasJoinedEndpoints tt2Zigzag7AltSeq ∧ ¬ IsZigzagAlt tt2Zigzag7AltSeq := by
  unfold HasJoinedEndpoints IsZigzagAlt
  decide +kernel

end

end ChanLab.TrendType
