import ChanTest.LevelTowerWitnesses

open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Proofs.CanonicalTower
open ChanTest.LevelTowerWitnesses

#eval confirmationTower.stages?.map (fun p => p.1.map (fun (q : Stage Nat × List Nat) => (q.1.raw, q.2)))
#eval rightmostTower.stages?.map (fun p => p.1.map (fun (q : Stage Nat × List Nat) => (q.1.raw, q.2)))
#eval shiftedBaseTower.stages?.map (fun p => (p.2.raw, p.2.items.length))
