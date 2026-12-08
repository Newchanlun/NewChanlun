import Chan.Proofs.LevelTowerBasics
import ChanTest.LevelTowerWitnesses

open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Proofs.CanonicalTower
open ChanTest.LevelTowerWitnesses Chan.Proofs.LevelTowerBasics

def snapC : (h : List Nat) → LevelTower confirmationOmitted policy ((fun _ => alternating9) h) :=
  fun _ => confirmationTower

-- 切点行与各层原始边界
#eval confirmationTower.cuts
#eval (confirmationTower.stages?.map (fun p => (p.1.map (fun q => q.1.raw), p.2.raw)))
-- 第 0 个切点行下标读数
#eval (cutPresent snapC 0 1 [], cutPresent snapC 0 3 [])
example : cutPresent snapC 0 1 [] = false := by decide +kernel
example : cutPresent snapC 0 3 [] = true := by decide +kernel
