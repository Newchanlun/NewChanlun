import ChanTest.KlineBasicsWitnesses
import Chan.Proofs.KlineBasics
import Chan.Proofs.ProxyKernel
import Chan.Proofs.StructImpulseBasics
import ChanTest.StructImpulseWitnesses

open Chan.Defs Chan.Defs.Base Chan.Defs.Dynamics Chan.Defs.Alt
open ChanTest.KlineBasicsWitnesses
example : let x := bar 5 10 (by decide)
          let y := bar 6 9 (by decide)
          klineNormalize ⟨.up⟩ [x] = klineNormalize ⟨.down⟩ [x] ∧
          klineNormalize ⟨.up⟩ [x,y] ≠ klineNormalize ⟨.down⟩ [x,y] := by decide +kernel
example : let xs := [bar 5 10 (by decide), bar 6 9 (by decide)]
          let out := klineNormalize ⟨.up⟩ xs
          (klineNormalize ⟨.up⟩ (out.map (·.range))).map (·.rawCount) ≠ out.map (·.rawCount) := by decide +kernel
open ChanTest.StructImpulseWitnesses

