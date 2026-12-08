import Chan.Proofs.ForceSpecBasics
import ChanTest.ForceSpecWitnesses
import ChanTest.ForceSpecOnlineWitness

open Chan.Defs.Alt Chan.Defs.Dynamics Chan.Defs.Signal
open Chan.Proofs.ForceSpecBasics Chan.Proofs.StructImpulseBasics

-- scheduledSpeedPotential 边界
#eval (scheduledSpeedPotential (fun _ => none)).sample [1,2] 5            -- 期望 0（时刻表 none）
#eval (scheduledSpeedPotential (fun _ => some (2,2))).sample [1,2,3] 5    -- 期望 0（i = j）
#eval (scheduledSpeedPotential (fun _ => some (3,1))).sample [1,2,3] 5    -- 期望 0（i > j）
#eval (scheduledSpeedPotential (fun _ => some (0,3))).sample [1,2] 7      -- 期望 0（j 超过已到达长度）
#eval (scheduledSpeedPotential (fun _ => some (0,2))).sample [1,2] 7      -- 期望 3（j 恰为当前样本）
#eval (scheduledSpeedPotential (fun _ => some (1,2))).sample [1,2] 7      -- 期望 5
#eval (scheduledSpeedPotential (fun _ => some (0,1))).sample [1,4] 7      -- 期望 3（j 在过去样本内）
#eval (scheduledSpeedPotential (fun _ => some (0,1))).sample [] 7         -- 期望 0（第一个样本，j=1 > 0）
#eval (scheduledSpeedPotential (fun _ => some (0,0))).sample [] 7         -- 期望 0（第一个样本，i=j）
-- unitSpeedPotential
#eval unitSpeedPotential.sample [] 5        -- 期望 0（首个样本）
#eval unitSpeedPotential.sample [1,4] 9     -- 期望 5
#eval unitSpeedPotential.sample [3] 1       -- 期望 -2
#eval unitSpeedPotential.sample [0,0,10] 4  -- 期望 -6
-- clippedPotential、pricePotential
#eval clippedPotential.sample [100] (-3)
#eval pricePotential.sample [100] (-3)
-- dipWindow 读数
#eval impulseFromRest .up (dipWindow 1 (by decide))
#eval impulseFromRest .up (dipWindow (1/2) (by decide))
#eval impulseFromRest .up mergedDipWindow
#eval speeds .up (dipWindow 3 (by decide))
#eval ((dipWindow 2 (by decide)).first :: (dipWindow 2 (by decide)).rest).map
  (fun l => (l.seg.source.first, l.seg.source.last, l.prices.entry, l.prices.exit, l.seg.dir == .up))
#eval [mergedDipWindow.first].map
  (fun l => (l.seg.source.first, l.seg.source.last, l.prices.entry, l.prices.exit, mergedDipWindow.rest.length))
-- CommonSpeedBranch 边界：零、不等长
example : CommonSpeedBranch [0, 1] [-1, 2, -5] := by decide
example : ¬ CommonSpeedBranch [1] [-1] := by decide
example : CommonSpeedBranch [] [-1] := by decide
