import Chan.Defs.Alt.Zigzag
import Chan.Proofs.CanonicalTowerExistence
import ChanLabTools.SmallModel
import ChanLab.Open.Seed.TwoPlusTwo
import ChanLab.Proved.Units2493.Interface
import ChanLab.Refuted.Seed.OneEqualsZero
import ChanLabTools.BuildAnchor
import ChanLabTools.SmallModelSamples

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem smallModelWitness :
  let xs := Chan.Proofs.CanonicalTower.prices [0, 2, 1, 2]
  let z : Chan.Defs.Alt.Zigzag Nat := ⟨⟨xs, by decide⟩, by decide⟩
  ChanLabTools.SmallModelSamples.coreLow z.val.items ≠ ChanLabTools.SmallModelSamples.hullLow z.val.items := by decide +kernel
