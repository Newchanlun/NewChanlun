import Chan.Proofs.AltBasics
import Chan.Proofs.RhythmBasics
import ChanTest.RhythmWitnesses
open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Signal
open ChanTest.RhythmWitnesses
private def path : Zigzag Nat :=
  ⟨⟨segs [4,6,1,3], by decide⟩, by decide⟩
example :
    let a := path.val.items[0]'(by decide)
    let b := path.val.items[1]'(by decide)
    let c := path.val.items[2]'(by decide)
    max (max a.range.lo b.range.lo) c.range.lo = 4 ∧
    min (min a.range.hi b.range.hi) c.range.hi = 3 ∧
    ¬overlapsList a.range [b.range,c.range] := by decide
set_option maxRecDepth 16384
example : isThirdBuy buyDone 14 = false ∧ isPseudoThirdBuy buyDone 14 = true ∧
    constructionOutcome? buyDone j .up 14 = some .completed := by decide +kernel
example : isThirdSell buyFail 13 = false ∧ isPseudoThirdSell buyFail 13 = true ∧
    constructionOutcome? buyFail j .up 13 = some .failed := by decide +kernel
example : ∀ k, isThirdBuy buyDone k = false := by intro k; rfl
example : ∀ k, isThirdSell buyFail k = false := by intro k; rfl

