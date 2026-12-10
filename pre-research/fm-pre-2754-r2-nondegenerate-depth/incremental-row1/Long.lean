import Prices
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level ChanLab.Tower R2.CanonDeep R2.StreamDepth R2.RowZero
namespace R2.RowOne
def descent (x:ℚ):List ℚ:=[x+1,x-15,x-1,x-15,x-1,x-15,x-1,x-15,x-1,x-15]
def qu (x:ℚ) (up:Bool):List ℚ:=
 ([4,1,5,2,7,6,9,8,10]:List ℚ).map fun u=>if up then x+u else x+10-u
def longHistory (n:Nat):List ℚ:=
 [19+15*(n:ℚ)]++(List.range n).flatMap (fun i=>descent (19+15*((n-i:Nat):ℚ)))++
 (List.range 9).flatMap (fun j=>qu 19 (j%2==0))++[28]
def sample (h:List ℚ):=let d:=(ticks h).levels
 (marksOf d.low,marksOf d.high,rowRead d,d.high.pending.map fun x=>(x.1.length,x.2))
#eval sample (longHistory 21)
#eval sample ((longHistory 21).take 192)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1800000 in
theorem firstAt29 :
 let h:=longHistory 21
 let early:=(ticks (h.take 192)).levels
 let late:=(ticks h).levels
 early.high.pending.map (fun s=>s.1.length)=some 19 ∧ rowRead early=none ∧
 marksOf late.high=[0,29] ∧ rowRead late=some [0,282] := by decide +kernel
theorem trueLate :
 (confirmedCuts rule .firstSegment (closedTicks ((longHistory 21).take 192)))[1]?=none ∧
 (confirmedCuts rule .firstSegment (closedTicks (longHistory 21)))[1]?=some [0,282] := by
 rw [←actual,←actual];exact ⟨firstAt29.2.1,firstAt29.2.2.2⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1800000 in
theorem firstPrice :
 let h:=longHistory 21
 (h.all fun v=>0<v)=true ∧
 rowRead (ticks (h.take 283)).levels=none ∧
 rowRead (ticks (h.take 284)).levels=some [0,282] := by decide +kernel
#print axioms firstPrice
#print axioms trueLate
end R2.RowOne
