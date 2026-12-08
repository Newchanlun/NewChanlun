import Chan.Proofs.LevelTowerBasics
import ChanTest.LevelTowerWitnesses

open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Proofs.CanonicalTower
open ChanTest.LevelTowerWitnesses Chan.Proofs.LevelTowerBasics

def snapC : (h : List Nat) → LevelTower confirmationOmitted policy ((fun _ => alternating9) h) :=
  fun _ => confirmationTower

-- 第 0 个切点行（对应深度 1 的阶段原始边界 [0,3,6,9]）
#eval (cutPresent snapC 0 1 [], cutPresent snapC 0 3 [], cutPresent snapC 1 3 [], cutPresent snapC 1 9 [], cutPresent snapC 2 0 [])
-- 深度 0 阶段（底层）的原始边界与深度 1 阶段原始边界
#eval confirmationTower.stages?.map (fun p => p.1.map (fun (q : Stage Nat × List Nat) => q.1.raw))
#eval confirmationTower.closingDir? 1 0
#eval confirmationTower.closingDir? 0 0
