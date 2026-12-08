import Chan.Defs.Level.CarryNine
import Chan.Proofs.CanonicalTowerExistence
import ChanLab.Proved.Tower.Prefix
import ChanLabTools.SmallModel

open Chan.Defs.Level Chan.Proofs.CanonicalTower ChanLab.Tower ChanLabTools.SmallModel

#eval do
  let r := carryNineRule CarryNineParams.default
  -- 严格交替的上升趋势（两座波动区间彻底分离的中枢 + 离开）：
  -- 段0..3: 4->0->3->2->8 (核[2,3], 波动[0,8]); 段4: 8->7 (脱核, 且是离开段? 再拉高到 15: 段5 7->15);
  -- 段6..8: 15->11->13->12 (枢2 核[12,13], 波动[11,15], 彻底高于[0,8]!); 段9: 12->20; 段10: 20->18 (脱核)
  let ps := [4, 0, 3, 2, 8, 7, 15, 11, 13, 12, 20, 18, 25, 21, 23, 22, 30, 28]
  let isZig := (zigzag? ps).isSome
  let xs := prices ps
  IO.println s!"isZigzag={isZig} len={xs.length}"
  IO.println s!"walkRow={walkRow r 0 xs [] 0}"
  IO.println s!"confirmedRow={confirmedRow r 0 xs}"
  for j in [0 : xs.length + 1] do
    let c := carryClass CarryNineParams.default xs [] 0 j
    let s := r.rank 0 xs [] 0 j
    let cf := r.confirmed 0 xs [] 0 j
    if c.isSome then
      IO.println s!"  j={j} class={repr c} rank={repr s} confirmed={cf}"
