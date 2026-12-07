import ChanTest.Closeout2322Witnesses
import ChanTest.Closeout2321Regressions
#check @Chan.Defs.Dynamics.divJudge
#check @Chan.Defs.Signal.isFirstBuy
open ChanTest.Closeout2322Witnesses
example : let j := Chan.Defs.Dynamics.divJudge fpRecipe .strict hFP
          j (fpDecomp fpConnUp) fpZ2 3 7 = true ∧
          j (fpDecomp fpConnDown) fpZ2 3 7 = true ∧
          Chan.Defs.Signal.isFirstBuy (fpDecomp fpConnUp) j 8 = false ∧
          Chan.Defs.Signal.isFirstBuy (fpDecomp fpConnDown) j 8 = true := by decide +kernel
#check ChanTest.Closeout2321Regressions.w14_15_fractalDirect_and_klineOverlap
