import ChanTest.Fm2556NestedAndLimitsWitnesses
open Chan.Defs.Alt Chan.Defs.Dynamics ChanTest.Fm2556NestedAndLimitsWitnesses
open Chan.Proofs.DivergenceLimitsNestedRightEnd
def options : List Span :=
 (List.range 7).flatMap fun a => (List.range 7).filterMap fun b =>
   if h : a ≤ b then some ⟨a,b,h⟩ else none
def checkNested : IO Unit := do
 let mut total := 0
 let mut bare := 0
 let mut pinned := 0
 for a in options do
  for b in options do
   total := total+1
   let chain := [(1,a),(0,b)]
   if NestedDivChain ruleN analyseNest 0 hNest .up specNest .strict chain then
    bare := bare+1
    if PinnedNestedDivChain ruleN analyseNest 0 hNest .up specNest .strict chain then pinned := pinned+1
    IO.println s!"上层={a.first},{a.last} 下层={b.first},{b.last}"
 IO.println s!"候选={total} 成立={bare} 同尾={pinned}"
#eval checkNested
