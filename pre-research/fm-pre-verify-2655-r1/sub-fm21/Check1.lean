import Chan.Proofs.LevelTowerBasics
import ChanTest.LevelTowerWitnesses

open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Proofs.CanonicalTower
open ChanTest.LevelTowerWitnesses

-- 段数
#eval (reportedBase.items.length, alternating9.items.length, alternating12.items.length,
  ChanTest.LevelTowerWitnesses.b.items.length, ps.length, soleSegment.items.length)
-- 价位
#eval reportedBase.items.map (fun s => (s.entry, s.exit))
#eval soleSegment.items.map (fun s => (s.entry, s.exit))
-- 切点表
#eval confirmationTower.cuts
#eval rightmostTower.cuts
#eval shiftedBaseTower.cuts
#eval tower.cuts
#eval (groupedThree.cuts, groupedFour.cuts)
-- reported 的 ends 在别的 past 上
#eval (sameLevelRule 0 noCapRule).ends 0 reportedBase.items [7] 1
-- firstFlag 各层
#eval (firstFlag confirmationOmitted confirmationTower 0, firstFlag confirmationOmitted confirmationTower 1,
  firstFlag confirmationOmitted confirmationTower 2)
-- firstFlag 读取的局部切点
#eval confirmationTower.stages?.map (fun (lv, _) => lv.map (fun (s, c) => (s.raw, c)))
-- rowLastBlock
#eval rightmostTower.cuts.map rowLastBlock
-- reads 的原始标志（去掉 contains 合取）
def rawLow (n : Nat) : Bool :=
  let xs := prices ((List.range (n+1)).map (·%2))
  delayed.confirmed 0 xs [3,0] 6 9
#eval (List.range 11).map rawLow
#eval (List.range 11).map reads
-- 上层局部块 (0,3) 对应的原始坐标
def upperRaw (n : Nat) : Option (List Nat × List Nat) := Id.run do
  let xs := prices ((List.range (n+1)).map (·%2))
  let st : Stage Nat := ⟨xs,List.range (n+1)⟩
  let lo := (List.range (n/3+1)).map (3*·)
  let rows := if n < 3 then [] else if n < 9 then [lo] else [lo,[0,9]]
  let some (lv,_) := realize policy st rows | return none
  return (lv[1]?).map (fun (s,c) => (s.raw, c))
#eval upperRaw 9
#eval upperRaw 10
-- restartFirstEnds
#eval (restartFirstEnds shiftedBaseTower 0, restartFirstEnds shiftedBaseTower 1)
