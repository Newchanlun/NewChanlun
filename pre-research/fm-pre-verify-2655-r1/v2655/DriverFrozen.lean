import ChanExplore.V2655.Dump
import ChanExplore.V2655.Fm21Frozen
import ChanExplore.V2655.Fm21Witnesses
import ChanExplore.V2655.Fm31Frozen
import ChanExplore.V2655.Fm31Witnesses
import ChanExplore.V2655.Fm40cFrozen
import ChanExplore.V2655.Fm40cWitnesses
import ChanExplore.V2655.Fm40cOnlineWitness

run_cmd (v2655Dump
  [`ChanExplore.V2655.Fm21Frozen, `ChanExplore.V2655.Fm21Witnesses,
   `ChanExplore.V2655.Fm31Frozen, `ChanExplore.V2655.Fm31Witnesses,
   `ChanExplore.V2655.Fm40cFrozen, `ChanExplore.V2655.Fm40cWitnesses,
   `ChanExplore.V2655.Fm40cOnlineWitness]
  [("ChanExplore.V2655.Fm21Frozen", "Chan.Proofs.LevelTowerBasics"),
   ("ChanExplore.V2655.Fm21Witnesses", "ChanTest.LevelTowerWitnesses"),
   ("ChanExplore.V2655.Fm31Frozen", "Chan.Proofs.FractalBasics"),
   ("ChanExplore.V2655.Fm31Witnesses", "ChanTest.FractalBasicsWitnesses"),
   ("ChanExplore.V2655.Fm40cFrozen", "Chan.Proofs.ForceSpecBasics"),
   ("ChanExplore.V2655.Fm40cWitnesses", "ChanTest.ForceSpecWitnesses"),
   ("ChanExplore.V2655.Fm40cOnlineWitness", "ChanTest.ForceSpecOnlineWitness"),
   ("IndependentOnline", "ChanTest.ForceSpecOnlineWitness")]
  "/var/tmp/fm-pre-verify-2655-r1/dump-frozen.tsv")
