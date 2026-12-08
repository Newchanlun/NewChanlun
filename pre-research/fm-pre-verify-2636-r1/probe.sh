#!/bin/bash
set -eu
cd '/var/tmp/fm-pre-verify-2636-r1/repo/formal_math'
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH"
export LEAN_NUM_THREADS=4
cat > '/var/tmp/fm-pre-verify-2636-r1/Probe.lean' <<'LEAN'
import Chan.Audit.Cases.SegmentStandardizationCase
import Chan.Audit.Separation.Fm80UpperScan
import Chan.Audit.Separation.Fm80Centers
import Chan.Audit.Separation.Fm80Decomp
import Chan.Audit.Math.Fm80FixedExpansion
import Chan.Audit.Separation.Fm80Base
import Chan.Audit.Cases.Fm82BottomThirdSell
import Chan.Audit.Cases.Fm82Lesson54
import Chan.Audit.Separation.Fm82WeakSafety
import Chan.Audit.Separation.SegmentRuleSeparation
open Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Order Chan.Defs.Signal Chan.Defs.Level
open Chan.Audit.Separation Chan.Audit.Math Chan.Audit.Cases
namespace Review
open SegmentBoundaryRefutation
def xs := risingChainBars 0 [15,10,16,12,14,11,20,6]
def partialPens (n : Nat) := parsePens oldPenRule (klineNormalize ⟨.up⟩ (xs.take n))
#eval ([25,26,27] : List Nat).map fun n => (n,(xs.take n).getLast?.map (·.lo), (partialPens n).length, (segmentTrace .main (partialPens n) 0).map fun s => (s.firstPen,s.penSpan.last,s.endedBy.isSome))
#eval (risingChainBars 0 [0]).map (·.lo)
#eval (risingChainPens 0 [0]).length
#eval (risingChainPens 0 [-1,1,-2,2,-3]).map fun p => (p.start.pivot.extreme,p.stop.pivot.extreme)
#eval Fm80UpperScan.upper?.map fun xs => xs.map fun u => (u.range.lo,u.range.hi)
#eval Chan.Proofs.Fm10bExpandBranch.ceS0_P1P2.map fun u => (u.range.lo,u.range.hi)
#eval (IsLocalCanonical Fm80UpperScan.tower,IsLocalCanonical Fm80FixedExpansion.nineTower,IsLocalCanonical Fm80FixedExpansion.sevenTower)
#eval Fm80Centers.upperGapCenter?.map fun z => (z.zSegs.map (fun s => (s.range.lo,s.range.hi)),z.cover.zipIdx.filterMap (fun (s,i) => if i%2==0 then some (s.range.lo,s.range.hi) else none))
#eval (((segmentBase (P := Int) ⟨.up⟩).build Fm80Base.bars).seq.items.length,Fm80Base.ticks.length,Fm80Base.bars.length)
#eval (Fm82ThirdPoints.baseStage.depth,Fm82Lesson54.counterBase.depth,Fm82BottomThirdSell.oldView.depth,Fm82BottomThirdSell.newView.depth)
#eval (Fm82BottomThirdSell.oldView.marks,Fm82BottomThirdSell.newView.marks,Fm82BottomThirdSell.oldView.origin,Fm82BottomThirdSell.newView.origin)
#eval Fm82SecondBuy.completedPairPrices? (Fm82SecondBuy.turnStage .higherRetest) (Fm82SecondBuy.judge .higherRetest) 10
#eval ((Fm82SecondBuy.turnStage .higherRetest).ledger.completed.map fun b => (b.first,b.stop))
#eval Fm80Decomp.splitTower.stages?.map fun (_,s) => s.raw.idxOf? 15
#eval Fm80Decomp.mergedTower.stages?.map fun (_,s) => s.raw.idxOf? 15
#eval (Fm82WeakSafety.exitHistory, (Fm82SecondBuy.steps .equalExit)[7]?.map (fun s => s.dir == .down),(Fm82SecondBuy.steps .equalExit)[8]?.map (fun s => s.dir == .down))
end Review
LEAN
lake env lean '/var/tmp/fm-pre-verify-2636-r1/Probe.lean'
