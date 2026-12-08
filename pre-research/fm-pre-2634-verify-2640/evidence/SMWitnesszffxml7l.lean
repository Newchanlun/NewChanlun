import Chan.Defs.Alt.Zigzag
import Chan.Proofs.CanonicalTowerExistence
import ChanLabTools.SmallModel
import ChanLabTools.SmallModelSamples

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem smallModelWitness :
  let xs := Chan.Proofs.CanonicalTower.prices [1, 0, 3, 2]
  let z : Chan.Defs.Alt.Zigzag Nat := ⟨⟨xs, by decide⟩, by decide⟩
  ChanLabTools.SmallModelSamples.allTriplesOverlap z.val.items ≠ true := by decide +kernel
