import ChanExplore.V2655.Dump
import Chan.Proofs.LevelTowerBasics
import ChanTest.LevelTowerWitnesses
import Chan.Proofs.FractalBasics
import ChanTest.FractalBasicsWitnesses
import Chan.Proofs.ForceSpecBasics
import ChanTest.ForceSpecWitnesses
import ChanTest.ForceSpecOnlineWitness

run_cmd (v2655Dump
  [`Chan.Proofs.LevelTowerBasics, `ChanTest.LevelTowerWitnesses,
   `Chan.Proofs.FractalBasics, `ChanTest.FractalBasicsWitnesses,
   `Chan.Proofs.ForceSpecBasics, `ChanTest.ForceSpecWitnesses,
   `ChanTest.ForceSpecOnlineWitness]
  []
  "/var/tmp/fm-pre-verify-2655-r1/dump-real.tsv")
