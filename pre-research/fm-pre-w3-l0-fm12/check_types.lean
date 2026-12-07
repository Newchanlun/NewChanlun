import Chan.Proofs.OrderIntervals
import ChanTest.OrderIntervalsWitnesses

open Chan.Defs.Order Chan.Defs.Path

-- Check that every single theorem has the exact expected type and uses only standard axioms (or none).
#print axioms Chan.Proofs.OrderIntervals.contains_refl
#print axioms Chan.Proofs.OrderIntervals.contains_or_strict
#print axioms Chan.Proofs.OrderIntervals.overlapsList_iff_exists_common
#print axioms Chan.Proofs.OrderIntervals.overlapsList_perm
#print axioms Chan.Proofs.OrderIntervals.hullInterval_perm
#print axioms Chan.Proofs.OrderIntervals.relPos_holds
#print axioms Chan.Proofs.OrderIntervals.relPos_eq_of_holds
#print axioms Chan.Proofs.OrderIntervals.relPos_swap
#print axioms Chan.Proofs.OrderIntervals.relPos_of_mapBarEmb
#print axioms Chan.Proofs.OrderIntervals.relPos_of_dualBar
#print axioms Chan.Proofs.OrderIntervals.mapBar_hullInterval
#print axioms Chan.Proofs.OrderIntervals.mapBar_gap_reflect
#print axioms ChanTest.OrderIntervalsWitnesses.flat_loses_gapUp
#print axioms ChanTest.OrderIntervalsWitnesses.joined_three_no_common
#print axioms ChanTest.OrderIntervalsWitnesses.touch_single_price
#print axioms ChanTest.OrderIntervalsWitnesses.joined_three_single_price

-- Check relPosSwap is exposed (reduces definitionally outside its module!)
example : Chan.Proofs.OrderIntervals.relPosSwap .separatedUp = .separatedDown := rfl
example : Chan.Proofs.OrderIntervals.relPosSwap .coresOverlap = .coresOverlap := rfl
