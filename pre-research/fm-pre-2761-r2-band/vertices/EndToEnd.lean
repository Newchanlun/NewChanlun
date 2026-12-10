import PricingCase
import FinVertex
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Order ChanLab.Tower R2.CanonDeep
open R2.Vertices R2.Vertices.Case
namespace R2.Vertices.EndToEnd
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
def stockQ (i:V):ℚ:=stock i
def optionQ (i:V):ℚ:=option i
theorem optionLaw : ∀i:V, optionQ i=max (stockQ i-500) 0+5*(81-(i.val:ℚ)) := by decide +kernel
theorem vQ : VAgree 20 stockQ optionQ := by
 intro i j h
 exact Nat.cast_le.trans ((v20 i j h).trans Nat.cast_le.symm)
def qBase (p:V→ℚ) (alt:(ChanLab.Signal.segsOfPts (List.ofFn p)).IsChain (fun a b=>a.dir≠b.dir)) : AltSeq ℚ :=
 ⟨ChanLab.Signal.segsOfPts (List.ofFn p),alt⟩
def bS := qBase stockQ (by decide +kernel)
def bO := qBase optionQ (by decide +kernel)
theorem towers :
 (canonicalCuts rule .firstSegment bS).take 2 = [0::fineCuts,[0,72]] ∧
 (canonicalCuts rule .firstSegment bO).take 2 = [0::fineCuts,[0,81]] ∧
 (confirmedCuts rule .firstSegment bS).take 2 = [0::fineCuts,[0,72]] ∧
 (confirmedCuts rule .firstSegment bO).take 2 = [0::fineCuts,[0,81]] := by decide +kernel
def equalStock : Fin 3→Nat := ![10,12,10]
def splitQuote : Fin 3→Nat := ![10,12,9]
theorem tieControl :
 (∀ i j:Fin 3,equalStock i<equalStock j→splitQuote i<splitQuote j) ∧
 (equalStock 0=equalStock 2 ∧ splitQuote 2<splitQuote 0) ∧
 ¬ VAgree 20 equalStock splitQuote := by
 refine ⟨by decide +kernel,by decide +kernel,?_⟩
 intro h
 exact (by decide +kernel : ¬splitQuote 0 ≤ splitQuote 2) ((h 0 2 (by decide)).mp (by decide))
theorem flatStep :
 (ChanLab.Signal.segsOfPts ([10,10,8]:List Nat)).map (fun s=>(s.dir,s.source.first,s.source.last,s.entry,s.exit))
 =[(.down,0,1,10,10),(.down,1,2,10,8)] := by decide +kernel
#print axioms towers
#print axioms tieControl
#print axioms vQ
end R2.Vertices.EndToEnd
