import Chan.Defs.Level.CarryNine
import Chan.Proofs.CanonicalTowerExistence
import ChanLab.Proved.Tower.Prefix

open Chan.Defs.Level Chan.Proofs.CanonicalTower ChanLab.Tower

-- 构造一条清晰的双中枢上涨趋势（两个 3 段中枢彻底波动分离，各带离开段）：
-- 枢 1: [0,3,1,4] (核心 [1,3], 波动 [0,4]), 离开到 10: [4,10]
-- 枢 2: [10,7,9,6] (波动 [6,10], 核心 [7,9]) 与枢 1 的波动 [0,4] 彻底分离！
-- 再离开到 16，甚至再走第三个中枢 [16,13,15,12,20]:
#eval do
  let r := carryNineRule CarryNineParams.default
  let ps := [0, 3, 1, 4, 2, 10, 7, 9, 6, 16, 13, 15, 12, 20]
  let xs := prices ps
  IO.println s!"len={xs.length}"
  IO.println s!"walkRow={walkRow r 0 xs [] 0}"
  IO.println s!"confirmedRow={confirmedRow r 0 xs}"
  -- 验证前两段中枢的 relPos:
  let z1 := Chan.Defs.Center.Center.window? xs 0 4
  let z2 := Chan.Defs.Center.Center.window? xs 5 8
  IO.println s!"z1.isSome={z1.isSome} z2.isSome={z2.isSome}"
  if let (some c1, some c2) := (z1, z2) then
    IO.println s!"relPos(z1.zZone, z2.zZone)={repr (Chan.Defs.Center.relPos c1.zZone c2.zZone)}"
