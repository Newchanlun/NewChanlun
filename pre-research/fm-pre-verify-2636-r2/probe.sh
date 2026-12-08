#!/bin/bash
set -eu
cd '/var/tmp/fm-pre-verify-2636-r2/repo/formal_math'
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH"
target='/var/tmp/fm-pre-verify-2636-r2/Probe.lean'
cat > "$target" <<'LEAN'
import Chan.Audit.Cases.SegmentStandardizationCase
import Chan.Audit.Separation.Fm80UpperScan
import Chan.Audit.Separation.Fm82SecondBuy
open Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Center Chan.Defs.Level
open Chan.Audit.Math.SegmentBoundaryRefutation (risingChainBars risingChainPens)
open Chan.Proofs.Fm10bExpandBranch
namespace Review2636
def bars := risingChainBars 0 [15, 10, 16, 12, 14, 11, 20, 6]
def ps (n : Nat) := parsePens oldPenRule (klineNormalize ⟨.up⟩ (bars.take n))
def state (n : Nat) := ((bars.take n).getLast?.map (·.lo), (ps n).length,
  (segmentTrace .main (ps n) 0).map fun s => s.endedBy.isSome)
example : (ps bars.length).length = 8 ∧
    (segmentTrace .main ((ps bars.length).take 6) 0).head?.bind (·.endedBy) = some .noGap ∧
    state 26 = (some 44, 5, [false]) ∧ state 27 = (some 53, 6, [true,false]) := by decide +kernel
#eval (state 26, state 27, (ps bars.length).length)
def b6bars := (risingChainBars 0 [8, 4, 12, 5, 20, 3, 11, 1]).map (·.lo)
example : b6bars.take 3 = [1,0,8] ∧ b6bars.reverse.take 3 = [5,4,14] ∧
    Chan.Audit.Math.SegmentBoundaryRefutation.pens.length = 8 ∧
    (risingChainBars 0 [0]).map (·.lo) = [1,0,0,0,0,0,1] ∧
    (risingChainPens 0 [0]).length = 0 := by decide +kernel
#eval (b6bars.take 3, b6bars.reverse.take 3, (risingChainBars 0 [0]).map (·.lo))
open Chan.Audit.Separation.Fm80UpperScan
def zones (xs : List (Seg Int)) := xs.map fun s => (s.range.lo, s.range.hi)
example : ceS0_P1P2.length = 10 ∧
    upper?.map zones = some ((zones ceS0_P1P2).map fun (lo,hi) => (10*lo,10*hi)) ∧
    (upper?.bind fun xs => (scanHitS0? xs 0 false).map fun hit => hit.k) = some 6 := by decide +kernel
#eval (zones ceS0_P1P2, upper?.map zones)
open Chan.Audit.Separation.Fm82SecondBuy
def prices (e : PathCase) (cut : Nat) := completedPairPrices? (turnStage e) (judge e) cut
example : prices .lowerRetest 10 = some (14,17,13) ∧
    prices .higherRetest 10 = some (14,17,15) ∧ prices .atBuy 10 = none ∧
    prices .equalExit 10 = none ∧ prices .lowerRetest 2 = none := by decide +kernel
#eval (prices .lowerRetest 10, prices .higherRetest 10, prices .atBuy 10, prices .equalExit 10)
end Review2636
LEAN
lake env lean "$target"
