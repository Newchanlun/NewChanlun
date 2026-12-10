import First
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec R2.Wipe
namespace R2.SegChecks
abbrev raw (v:List Nat) (l r:Nat):List (Bar F):=([l]++R2.BarPen.interp v++[r]).map fun x=>pt (price x)
def observed (h:List (Bar F)):List Nat × List Bool:=
 let bars:=klineNormalize ⟨.up⟩ h
 let ps:=parsePens oldPenRule bars .preferEarlier
 ((penPivots oldPenRule bars .preferEarlier).map (fun f=>f.extreme.val),(segmentTrace .main ps 0).map (fun s=>s.endedBy.isSome))
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000
theorem strictOpen:observed (raw [5,10,0,6] 6 5)=([5,10,0,6],[false]):=by decide +kernel
theorem boundaryBlank:observed (raw [5,10,1,5] 6 4)=([5,10,1,5],[]):=by decide +kernel
theorem delayedOpen:observed (raw [5,10,1,5,0,8] 6 7)=([5,10,1,5,0,8],[false]):=by decide +kernel
theorem gapEvenWithLaterHigh:observed (raw [5,10,0,4,0,9] 6 8)=([5,10,0,4,0,9],[]):=by decide +kernel
theorem strictShock:observed ((raw [5,10,0,6] 6 5)++[pt 1])=([5,10,0,6],[false]):=by decide +kernel
#print axioms strictOpen
#print axioms boundaryBlank
#print axioms delayedOpen
#print axioms gapEvenWithLaterHigh
#print axioms strictShock
end R2.SegChecks
