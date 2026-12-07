import ChanTest.Fm2555StructureWitnesses
import build.BaselineReachability
import build.BaselineReachableTrend
import Chan.Proofs.TowerCloseout
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Signal Chan.Proofs.DirectionReadersDefs
open ChanTest.Fm2555StructureWitnesses
def cert (r : BlockRule.{0}) (xs : List (Seg Int)) (ms : List Nat) : Option (StageLedger r 1 xs ms) :=
  if h : ms = [0] then some (h ▸ {
    validMarks := by simp
    price := fun i => DirectedEndpoints.fromSeg xs[i.val]
    legal := by simp
    completed := []
    aligned := by simp
    centers := []
    chronological := by simp
    actual := by simp
    respectsCuts := by simp
    accounts := by simp
    origin := 0
    originBounded := Nat.zero_le _
    } : StageLedger r 1 xs ms) else none
example : ((Decomposition.ofTowerStage? odd3FlatTower 1 (cert _)).map (fun d => (readOpen d 0,readClose d 0,readPrice d 0))) = some (some .up,some .up,none) := by decide
example : ((Decomposition.ofTowerStage? even4All3Tower 1 (cert _)).map (fun d => (readOpen d 0,readClose d 0,readPrice d 0))) = some (some .up,some .down,none) := by decide
example : ((Decomposition.ofTowerStage? even4OpenPriceTower 1 (cert _)).map (fun d => (readOpen d 0,readClose d 0,readPrice d 0))) = some (some .up,some .down,some .up) := by decide

example {r : BlockRule} {base : AltSeq Int} {dir : CoarseDirPolicy}
    (t : LevelTower r dir base) (k : Nat) (cert) (d : Decomposition Int)
    (h : Decomposition.ofTowerStage? t k cert = some d) :
    d.closingDir? = t.closingDir? k := Chan.Proofs.TowerCloseout.ofTowerStage_closingDir_eq t k cert d h

example {r : BlockRule} {base : AltSeq Int} {dir : CoarseDirPolicy}
    (t : LevelTower r dir base) (k : Nat) (cert) (d : Decomposition Int)
    (h : Decomposition.ofTowerStage? t k cert = some d) :
    d.closingDir? = t.closingDir? k := Chan.Proofs.TowerCloseout.ofTowerStage_closingDir_eq t k cert d h

example {p : CarryNineParams} {xs : List (Seg Int)} {past : List Nat} {k i j : Nat}
    (hr : (carryNineRule p).rank k xs past i j = some 0)
    (hc : atCarryCap p xs i j = false) :
    (carryNineRule p).confirmed k xs past i j = false := Chan.Proofs.TowerCloseout.carryNine_ordinary_unconfirmed hr hc

example {p : CarryNineParams} {xs : List (Seg Int)} {past : List Nat} {k i j seed : Nat}
    (hr : (carryNineRule p).rank k xs past i j = some 0)
    (hs : carrySeed? p xs (carryStart p i) = some seed) (hj : j < seed+9) :
    (carryNineRule p).confirmed k xs past i j = false := Chan.Proofs.TowerCloseout.carryNine_beforeCap_unconfirmed hr hs hj
