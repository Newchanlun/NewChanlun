import Next
open R2.StreamDepth R2.CanonDeep R2.RowZero
namespace FinGrid.Cases
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
def ticks (n:Nat) := vlist n (fun t=>if t%6≤3 then t%6 else 6-t%6)
def four (n:Nat):List ℚ := (ticks n).map (fun t=>(t:ℚ))
/-- 4 档，邻笔异价。第 29 笔刚发首块；19 笔后仍等待，实际等到第 56 笔（再 27 笔）。 -/
theorem fourCase :
 (four 56).IsChain (·≠·) ∧ (∀ x∈four 56,x=0 ∨ x=1 ∨ x=2 ∨ x=3) ∧
 (reader.val.confirmedOn 0 (four 28)=[]) ∧
 (reader.val.confirmedOn 0 (four 29)=[(0,9)]) ∧
 (reader.val.confirmedOn 0 (four 48)=[(0,9)]) ∧
 (reader.val.confirmedOn 0 (four 55)=[(0,9)]) ∧
 (reader.val.confirmedOn 0 (four 56)=[(0,9),(9,18)]) := by decide +kernel
/-- 在真实的第 19 个封段才发首块，不能把段界改成 18。 -/
theorem lastChance : reader.val.confirmedOn 0 (tip.take 20)=[] ∧
   reader.val.confirmedOn 0 tip=[(0,19)] := by decide +kernel

def deadAfter := ([1,0,1,0,1,0,1,0,1]:List ℚ)++stopHistory
theorem stoppedHere :
 (fromPrices deadAfter).row.pending.isNone=true ∧
 readPairs (fromPrices deadAfter).row=[(0,9)] ∧
 (∀ v∈deadAfter, ∃ i:Fin 44,(i.val:ℚ)=v) ∧ deadAfter.IsChain (·≠·) ∧
 (reader.val.confirmedOn 0 (deadAfter.take 10)=[]) ∧
 (reader.val.confirmedOn 0 (deadAfter.take 11)=[(0,9)]) := by decide +kernel
/-- 有第一块的四十四档行情仍可能永久不发下一块，哪怕以后每笔均严格异价。 -/
theorem permanentlySilent (later:List ℚ) :
    reader.val.confirmedOn 0 (deadAfter++later)=[(0,9)] := by
 have live:=row0AtEveryPrefix (deadAfter++later) (deadAfter++later).length
 simp only [List.take_length] at live
 rw [←live]
 have e:fromPrices (deadAfter++later)=later.foldl addPrice (fromPrices deadAfter):=by
   simp [fromPrices,List.foldl_append]
 rw [e,stillStopped _ (Option.isNone_iff_eq_none.mp stoppedHere.1),stoppedHere.2.1]
#eval ([28,29,48,55,56]:List Nat).map fun n=>(n,reader.val.confirmedOn 0 (four n))
#print axioms FinGrid.afterStrictMove
#print axioms FinGrid.fromStart
#print axioms permanentlySilent
end FinGrid.Cases
