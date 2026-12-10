import Aligned
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Center Chan.Defs.Signal ChanLab.Maximality
open R2.CanonicalMotif
namespace R2.CanonLedger
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
def make (shape : List (Nat × Nat)) (k : Nat) (ys : List (Seg Nat)) (ms : List Nat) :
    Option (StageLedger r k ys ms) := do
  let bs ← ms.dropLast.mapM fun i => R2.MaxLift.certified ys i shape
  let zs := bs.flatMap Finished.centers
  if hv : ms ≠ [] ∧ ms.IsChain (· < ·) ∧ ∀ j ∈ ms, j ≤ ys.length then
   if hl : ∀ p ∈ (ms.zip ms.tail).zipIdx, (r.rank k ys (ms.take p.2).reverse p.1.1 p.1.2).isSome = true then
    if ha : bs.map (fun b => (b.first,b.stop)) = ms.zip ms.tail then
     if ho : zs.Pairwise (fun a b => a.stop ≤ b.start) then
      if hx : ∀ z ∈ zs, z.stop ≤ ys.length ∧ ys.extract z.start z.stop = z.cover then
       if hi : ∀ z ∈ zs, ∀ j ∈ ms, j ≤ z.start ∨ z.stop ≤ j then
        if hc : ∀ b ∈ bs, zs.filter (fun z => decide (b.first ≤ z.start ∧ z.stop ≤ b.stop)) = b.centers then
         some ⟨hv,fun i => DirectedEndpoints.fromSeg ys[i.val],hl,bs,ha,zs,ho,hx,hi,hc,0,Nat.zero_le _⟩
        else none
       else none
      else none
     else none
    else none
   else none
  else none
def extracted (shape : List (Nat × Nat)) (k : Nat) :=
  Decomposition.ofTowerStage? tow k (make shape k)
def states (shape : List (Nat × Nat)) (k : Nat) :=
  (extracted shape k).map fun d => (maximalA d, maximalBx d, isLedgerC d,
    d.ledger.completed.all (fun b => (classifyTrend b).any (fun t => t != TrendKind.consolidation)))
def kinds (shape : List (Nat×Nat)) (k : Nat) :=
 (extracted shape k).map (fun d => d.ledger.completed.map classifyTrend)
def updown := bs.map classifyTrend
def onlyUp := us.map classifyTrend
def aShape := [(1,5),(6,9)]
def bShape := [(1,4),(6,9)]
def cShape := [(0,5),(6,9)]
theorem maximalALedgers :
  states aShape 0 = some (true,false,false,true) ∧ states aShape 1 = some (true,false,false,true) ∧
  kinds aShape 0 = some updown ∧ kinds aShape 1 = some onlyUp := by decide +kernel
theorem forcedBLedgers :
  states bShape 0 = some (false,true,false,true) ∧ states bShape 1 = some (false,true,false,true) ∧
  kinds bShape 0 = some updown ∧ kinds bShape 1 = some onlyUp := by decide +kernel
theorem greedyCLedgers :
  states cShape 0 = some (true,false,true,false) ∧ states cShape 1 = some (true,false,true,false) ∧
  kinds cShape 0 = some (List.replicate 9 none) ∧ kinds cShape 1 = some [none] := by decide +kernel
#print axioms maximalALedgers
#print axioms forcedBLedgers
#print axioms greedyCLedgers
end R2.CanonLedger
