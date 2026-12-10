import Envelope
open R2.RowZero
namespace R2.RowZero
-- ShapeCases.upgradeLen19Zigzag 的逐笔端价；再到 10 是封第19段的首笔反转。
def tip : List ℚ:=[4,5,0,3,1,3,1,3,1,9,6,12,10,12,10,12,10,12,5,11,10]
theorem tight19 : asRow (fromPrices (tip.take 20)).row=none ∧ asRow (fromPrices tip).row=some [0,19] := by decide +kernel
def stairsUp (i:Nat):ℚ := if i%2=0 then (2*i:Nat) else 2*i+5
def stopHistory := R2.CanonDeep.vlist 21 stairsUp
theorem strictDead : (fromPrices stopHistory).row.pending.isNone=true ∧ asRow (fromPrices stopHistory).row=none := by decide +kernel
#eval (stopHistory,(fromPrices stopHistory).row.pending.isNone,asRow (fromPrices stopHistory).row)
#eval ((fromPrices (tip.take 20)).row.pending.map (fun v=>v.1.length),asRow (fromPrices tip).row)
#print axioms tight19
end R2.RowZero
