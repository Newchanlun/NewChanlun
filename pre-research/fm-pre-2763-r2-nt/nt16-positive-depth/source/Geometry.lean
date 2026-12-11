import Path
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Order Chan.Defs.Center Chan.Defs.Signal
open ChanLab.Signal
namespace Fund7a
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 4096

/-- Center 的身份取起点与三段确立窗；尾部随可见信息延伸。 -/
def seedID (z : Center ℚ) := (z.start, z.cover.take 3)
def zinfo (z : Center ℚ) := (z.start,z.stop,z.core.lo,z.core.hi)
def centerAt (d : Decomposition ℚ) (cut : Nat) := d.recent d.origin cut
def pricesTrue (ps : List ℚ) (s : Seg ℚ) : Bool :=
  ps[s.source.first]? == some s.entry && ps[s.source.last]? == some s.exit
def actual (ps : List ℚ) (d : Decomposition ℚ) : Bool :=
  d.steps.zipIdx.all fun (s,i) => pricesTrue ps s && d.prices? i == some (s.entry,s.exit)
def blocks (d : Decomposition ℚ) :=
  d.ledger.completed.map fun b => (b.first,b.stop,b.centers.map zinfo)
abbrev ZRead := Nat × Nat × ℚ × ℚ
structure View where
  depth : Nat
  origin : Nat
  count : Nat
  marks : List Nat
  blocks : List (Nat × Nat × List ZRead)
  centers : List ZRead
  deriving DecidableEq, Repr
def look (d : Decomposition ℚ) : View :=
  ⟨d.depth,d.origin,d.steps.length,d.marks,blocks d,d.ledger.centers.map zinfo⟩

theorem raw : prices.length = 83 ∧ (∀ p ∈ prices, 0 < p) ∧
    (base prices).items.length = 81 ∧ (base prices).items.all (pricesTrue prices) = true ∧
    ([21,48,75,83].map fun n => ((pre n).getLast?, (base (pre n)).items.length)) =
    [(some 10,19),(some (56/5),46),(some (58/5),73),(some 12,81)] := by decide +kernel

theorem cutRows :
    ([48,75,83].map fun n => (tower (pre n)).val.cuts) =
      [[[0,9,18,27,36,45]], [[0,9,18,27,36,45,54,63,72],[0,63]],
       [[0,9,18,27,36,45,54,63,72,81],[0,63]]] := by decide +kernel

theorem canSell : (atTime 48).isSome := by decide +kernel
theorem canBuy : (atTime 75).isSome := by decide +kernel
theorem canFinal : (atTime 83).isSome := by decide +kernel
def sellD := (atTime 48).get canSell
def buyD := (atTime 75).get canBuy
def finalD := (atTime 83).get canFinal
theorem ledgers :
    look sellD = ⟨1,0,5,[0],[],[(0,5,10,11)]⟩ ∧
    look buyD = ⟨1,0,8,[0,7],[(0,7,[(0,7,10,11)])],[(0,7,10,11)]⟩ ∧
    look finalD = ⟨1,0,9,[0,7],[(0,7,[(0,7,10,11)])],[(0,7,10,11)]⟩ := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

theorem boundPrices :
    actual (pre 48) sellD = true ∧ actual (pre 75) buyD = true ∧ actual (pre 83) finalD = true ∧
    finalD.steps.map (fun s => (s.entry,s.exit)) = quotes.zip quotes.tail ∧
    sellD.steps = finalD.steps.take 5 ∧ buyD.steps = finalD.steps.take 8 ∧
    sellD.steps = buyD.steps.take 5 := by decide +kernel

theorem readings :
    phaseAt sellD 5 = some .oscillation ∧ isOscillationSell sellD 5 = true ∧
    sellD.prices? 4 = some (10,56/5) ∧ (centerAt sellD 5).map zinfo = some (0,5,10,11) ∧
    phaseAt buyD 6 = some .oscillation ∧ phaseAt buyD 8 = some .departure ∧
    isThirdBuy buyD 8 = true ∧ buyD.prices? 7 = some (25/2,58/5) ∧
    (centerAt buyD 8).map zinfo = some (0,7,10,11) ∧
    (centerAt sellD 5).map seedID = (centerAt buyD 8).map seedID ∧
    (List.range 8).all (fun i => !isThirdBuy buyD i) = true ∧
    phaseAt finalD 5 = some .oscillation ∧ phaseAt finalD 6 = some .oscillation ∧
    phaseAt finalD 8 = some .departure ∧ isThirdBuy finalD 8 = true ∧
    (centerAt finalD 5) = centerAt finalD 8 := by decide +kernel

end Fund7a
