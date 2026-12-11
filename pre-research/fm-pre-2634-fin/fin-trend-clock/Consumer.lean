import Witness
import ClockSeam.Market
open FinTrend ChanLab.Fin.FiniteCallMarket
open FinClockFrame Chan.Defs.Alt Chan.Defs.Dynamics

-- 原树上同时加入两个到期日不改变全支撑无套利条件。
example {m n : Time} {W : Time → Leaf → ℝ} (h : ClockSeam.Financed m n W)
    (h₀ : W 0 none = 0) (hw : ∀ v, 0 ≤ W 81 v) : ¬ ∃ v, 0 < W 81 v :=
  ClockSeam.expandedNoArb h h₀ hw

#check commonBand
#check noTrendWindow
#check sameSource
#check online_eq_consol
#print axioms sameSource
#print axioms commonBand
#print axioms realTwo
#eval snap H19
#eval snap H81
