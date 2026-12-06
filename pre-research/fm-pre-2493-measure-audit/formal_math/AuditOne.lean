import ChanExplore.Measure2493.PartAConsumers
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Order Chan.Defs.Level
open ChanExplore.Measure2493 ChanExplore.Measure2493.PartA
def changed := ysA2.set 2 (ysA2Net[2]'(by decide +kernel))
def z0 := (Center.window? changed 0 3).get (by decide +kernel)
def z1 := (Center.window? changed 5 8).get (by decide +kernel)
def fin : Finished changed := ⟨0, 8, by decide +kernel, [z0,z1], by decide +kernel, by decide +kernel, by decide +kernel⟩
example : ((ysA2.zip ysA2Net).zipIdx.filter fun p => p.1.1.dir != p.1.2.dir).map Prod.snd = [2,4] := by decide +kernel
example : (z0.zZone.hull.lo,z0.zZone.hull.hi) = (0,24) ∧ relPos z0.zZone z1.zZone = .separatedUp ∧ expandsWith z0 z1 = false ∧ classifyTrend fin = some .uptrend := by decide +kernel
#eval (z1.zZone.hull.lo, z1.zZone.hull.hi)
#eval (towerA2_C9.cuts, finA2Curr.first, finA2Curr.stop)
