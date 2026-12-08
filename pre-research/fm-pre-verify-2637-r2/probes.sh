#!/bin/bash
set -eu
cd formal_math
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH"
cat > ../../Probe.lean <<'LEAN'
import Chan.Audit.Separation.Fm83Windows
import Chan.Audit.Math.Fm83Return
import Chan.Audit.Math.Fm84B31
import Chan.Audit.Cases.Fm85AuthorCases

open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Dynamics Chan.Defs.Signal Chan.Defs.Order
set_option maxRecDepth 4000
set_option maxHeartbeats 6000000

section
open Chan.Audit.Separation.Fm83Turn
example : hW1.length = 13 ∧ frame1_hW1.stage.ledger.completed.length = 0 ∧
    (frame1_fullW1.stage.ledger.completed.map fun b => (b.first,b.stop)) = [(0,8),(8,11)] ∧
    classifyTrend finA_W1 = some .uptrend ∧ classifyTrend finB_W1 = some .consolidation ∧
    ((steps1_fullW1.extract 7 9).map fun s => (s.source.first,s.source.last,s.entry,s.exit)) =
      [(7,12,4,10),(12,13,10,5)] ∧
    ([.divergentExit,.internalReversal,.reverseThird].map fun tag =>
      trendEndClassify anySeededRule analyseW1 1 0 hW1 tailW1 .up bigSpecW1 .strict tag) =
      [false,false,false] := by decide +kernel
example : Center.CanSeedCenter steps0_hW1 1 ∧ anySeededRule.rank 0 steps0_hW1 [] 0 4 = some 0 ∧
    anySeededRule.rank 0 steps0_hW1 [] 0 5 = none ∧ anySeededRule.rank 0 steps0_hW1 [] 0 2 = none ∧
    anySeededRule.confirmed 0 steps0_hW1 [] 0 4 = false := by decide +kernel
end

section
open Chan.Audit.Separation.Fm83Windows
open Chan.Audit.Separation.Fm83Turn (anySeededRule)
open Chan.Audit.Separation.Fm83Consol (witnessRule)
example : (stage false).marks = [0,9] ∧ (stage true).marks = [0,9] ∧
    (stage false).steps.length = 9 ∧
    ((finished false).centers.map fun z => (z.start,z.stop)) = [(0,3),(5,8)] ∧
    ((finished true).centers.map fun z => (z.start,z.stop)) = [(0,4),(5,8)] ∧
    extended = history ++ [11] ∧ history[1]? = some 2 ∧ w16PH[1]? = some 3 ∧
    trendEndClassify anySeededRule analysis 0 0 history [11] .up cSpec .strict .divergentExit = true ∧
    trendEndClassify witnessRule directAnalysis 0 0 w16PH [8,9] .up directSpec .strict .reverseThird = true := by decide +kernel
end

section
open Chan.Audit.Math.Fm83Return
example : ([0,1].map fun k => (List.range 8).filter fun j => (baseRule.rank k (bookT []) [] 0 j).isSome) = [[3],[]] := by decide +kernel
example : (rawSeg [] 0).entry = 0 ∧ (rawSeg [] 0).exit = 0 ∧
    (rawSeg [5] 0).entry = 5 ∧ (rawSeg [5] 0).exit = 0 ∧
    ((observedFrom [5,6,7,8,9] 1).map fun s => (s.source.first,s.entry,s.exit)) = [(1,6,7),(2,7,8)] := by decide +kernel
end

section
open Chan.Audit.Math.Fm84B31
example : (center.map fun z => (z.core.lo,z.core.hi)) = some (12,14) ∧
    observations = some (9,4,true,false) ∧
    ((xs.drop 8).map fun s => (s.source.first,s.source.last,s.entry,s.exit)) = [(8,9,16,15)] ∧
    path[6]? = some 13 := by decide +kernel
end

section
open Chan.Audit.Cases.Fm85AuthorCases
def windowRead (v : List Nat) := [0,1].map fun i =>
  (Center.window? (legs 0 v) i 5).map fun z => (z.core.lo,z.core.hi,z.departureIndex? .down ((legs 0 v).take 6))
example : turns026[0]? = some 1850 ∧ turns026[1]? = turns026[4]? ∧ turns026[3]? = turns026[8]? ∧
    turns026[5]? = some 1844 ∧ turns026[6]? = some 1847 ∧ turns026[7]? = some 1843 ∧
    windowRead turns026 = [some (1848,1849,some 4),some (1848,1848,some 4)] ∧
    windowRead (turns026.set 7 1845) = windowRead turns026 := by decide +kernel
end
LEAN
lake env lean ../../Probe.lean
echo '七处说明的见证断言均经 Lean 内核通过。'

