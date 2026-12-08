import Chan.Proofs.ForceSpecBasics
import ChanTest.ForceSpecWitnesses
import ChanTest.ForceSpecOnlineWitness

open Chan.Defs.Alt Chan.Defs.Dynamics Chan.Defs.Signal
open Chan.Proofs.ForceSpecBasics Chan.Proofs.StructImpulseBasics

#eval impulseFromRest .up (dipWindow (1/2) (by decide +kernel))   -- 期望 ⟨3/2, 7⟩
example : CommonSpeedBranch [0, 1] [-1, 2, -5] := by unfold CommonSpeedBranch; decide
example : ¬ CommonSpeedBranch [1] [-1] := by unfold CommonSpeedBranch; decide
example : CommonSpeedBranch [] [-1] := by unfold CommonSpeedBranch; decide

open ChanTest.ForceSpecWitnesses in
section
#eval (zLo.core.lo, zLo.core.hi, zHi.core.lo, zHi.core.hi)
#eval (zLo.a.source.first, zLo.a.source.last, zLo.b.source.first, zLo.c.source.last)
#eval recipes.length
#eval recipes.map signature
#eval [hinge 1, hinge 2, hinge 4, hinge 5]
#eval (point.earlier.first, point.earlier.last, pair.earlier.last, second.earlier.first, twoLegs.later.first, twoLegs.later.last)
#eval [evalForce priceSpec [0,2,4,6] .up .earlier, evalForce priceSpec [0,2,4,6] .up .later]
#eval [evalForce priceSpec [0,3,4,6] .up .earlier, evalForce priceSpec [0,3,4,6] .up .later]
-- taggedLeg：结构方向被覆盖，端价仍来自 leg
#eval let l := taggedLeg .down 1 2 (by decide) 0 2
  (l.seg.dir == .down, l.seg.range.lo, l.seg.range.hi, l.prices.entry, l.prices.exit, l.speedAlong .up)
-- 两条 needs 判例的速度与增量
#eval [speeds .up (taggedWin 0 2 3), speeds .up (taggedWin 0 1 4), speeds .up (taggedWin 0 3 7)]
#eval [speeds .up (taggedWin 0 1 4), speeds .up (taggedWin 0 2 7), speeds .up (taggedWin 0 3 11)]
#eval [(taggedLeg .up 0 1 (by decide) (-2) 0).speedAlong .up, (taggedLeg .up 0 1 (by decide) 0 0).speedAlong .up]
end

open ChanTest.ForceSpecOnlineWitness in
section
#eval [hinge 9, hinge 10, hinge 11, hinge 0]
#eval warped
#eval (spec.window.earlier.first, spec.window.earlier.last, spec.window.later.first, spec.window.later.last, spec.window.anchor.isNone)
#eval (warpedFrame.opened, ChanTest.Closeout2322Regressions.w13aAFrame.opened)
#eval (both 0 [0,10,6,9,7,11]).isSome
#eval (both 0 warped).isSome
#eval (both 1 warped).isSome
#eval (both 0 [0,10,6,9,7]).isSome
end
