import Chan.Proofs.OrderIntervals
import Chan.Proofs.AltBasics
import Chan.Audit.Literal.OrderAndCenter
import Chan.Audit.Literal.DynamicsAndAudit
import Mathlib.Data.Stream.Defs
#check Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi
#check Chan.Proofs.OrderIntervals.overlaps_of_touch
#check Chan.Proofs.OrderIntervals.overlaps_iff_not_gap
#check Chan.Proofs.OrderIntervals.gapUp_not_gapDown
#check Chan.Proofs.OrderIntervals.hullInterval_contains_head
#check Chan.Proofs.OrderIntervals.hullInterval_contains_mem
#check Chan.Proofs.OrderIntervals.hullInterval_least
#check Chan.Audit.Literal.segExtractOddPosElems
#check Chan.Audit.Literal.b37_validSubOscillation
#check Chan.Audit.Literal.b37_midpointExitsBand
#check Array.getEvenElems
#check Stream'.even
example : (([0,1,2,3,4] : List Nat).toArray.getEvenElems.toList) = [0,2,4] := by decide
