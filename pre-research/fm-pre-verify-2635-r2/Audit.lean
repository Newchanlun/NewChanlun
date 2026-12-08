import Chan.Proofs.KlineBasics
import Chan.Proofs.ProxyKernel
import ChanTest.KlineBasicsWitnesses
import ChanTest.CenterBasicsWitnesses
import ChanTest.StructImpulseWitnesses

open Chan.Defs.Order Chan.Defs.Base Chan.Defs.Path Chan.Defs.Alt
open ChanTest.KlineBasicsWitnesses

#check Chan.Proofs.KlineBasics.klineNormalize_of_inclusionFree
#check Chan.Proofs.KlineBasics.klineNormalize_idempotent_range
#check Chan.Proofs.KlineBasics.klineNormalize_rawCount_sum
#check Chan.Proofs.KlineBasics.klineNormalize_snoc_nil
#check Chan.Proofs.KlineBasics.klineNormalize_snoc_of_inclusion
#check Chan.Proofs.KlineBasics.klineNormalize_snoc_of_not_inclusion

example : let a := klineNormalize ⟨.up⟩ firstPairIncl
          let b := klineNormalize ⟨.down⟩ (a.map (·.range))
          a.map (·.range) = b.map (·.range) ∧ a.map (·.rawCount) = [2] ∧ b.map (·.rawCount) = [1] := by
  decide +kernel

example : let xs := [bar 5 10 (by decide)]
          let b := bar 6 9 (by decide)
          keys (klineNormalize ⟨.up⟩ xs) = keys (klineNormalize ⟨.down⟩ xs) ∧
          xs ++ [b] = firstPairIncl ∧
          keys (klineNormalize ⟨.up⟩ firstPairIncl) = [[6,10,0,1,1,0]] ∧
          keys (klineNormalize ⟨.down⟩ firstPairIncl) = [[5,9,0,1,0,1]] := by decide +kernel

example : let x := bar 1 1 (by decide)
          keys (klineNormalize ⟨.up⟩ [x,x]) = keys (klineNormalize ⟨.down⟩ [x,x]) := by decide +kernel

example : keys (klineNormalize ⟨.up⟩ growBase) = [[1,5,0,0,0,0],[3,8,1,1,1,1]] ∧
          keys (klineNormalize ⟨.up⟩ (growBase ++ [bar 4 7 (by decide)])) =
            [[1,5,0,0,0,0],[4,8,1,2,2,1]] := by decide +kernel

example : hasInclusion (bar 2 6 (by decide)) (bar 1 9 (by decide)) ∧
          hasInclusion (bar 1 9 (by decide)) (bar 3 8 (by decide)) ∧
          ¬ hasInclusion (bar 2 6 (by decide)) (bar 3 8 (by decide)) ∧
          keys (klineNormalize ⟨.up⟩ nonTransitive) = [[3,9,0,2,2,1]] := by decide +kernel

open Chan.Defs.Center ChanTest.CenterBasicsWitnesses
example : (window? xsNonAlt 0 3).map (fun z => decide (z.zSegs = Chan.Proofs.CenterBasics.evens z.cover)) = some false := by decide +kernel

open Chan.Proofs.ProxyKernel Chan.Proxy
#check fine_paths_agree_on_coarse_samples
#check fine_ema_separates
example : let p : EmaParams := ⟨1/2, by decide +kernel, by decide +kernel, .firstValue⟩
          emaSeq p fineA 3 = 0 ∧ emaSeq p fineB 3 = 1/4 := by decide +kernel

open ChanTest.StructImpulseWitnesses Chan.Defs.Dynamics Chan.Proofs.StructImpulseBasics
#check fromRest_positiveVariation_eq_peak_of_unimodal
example : speeds .up wBC = [-1,2] ∧ (impulseFromRest .up wBC).positiveVariation = 3 := by decide +kernel
example : speeds .up (single legC) = [2] ∧
          (impulseFromRest .up (single legC)).positiveVariation = 2 := by decide +kernel

example : impulseFromRest .up dipTenth = ⟨11/10,31/5⟩ ∧
          impulseFromRest .up dipThousandth = ⟨1001/1000,3001/500⟩ ∧
          impulseFromRest .up (single (leg 0 3 (by decide) 0 6)) = ⟨2,2⟩ := by decide +kernel

example : sumSingles .up 9 wBC = 1 ∧ impulseIn .endpointDiff .up wBC = 3 := by decide +kernel

#check compensated_profile
example : let F := compensated .up (fun _ => 0)
          F 0 (single legC) = 0 ∧ F (-1) (single legC) = 1 ∧ F 5 wBC = -4 ∧
          F 5 (single legB) = -5 ∧
          F 5 wBC = F 5 (single legB) + F (legB.speedAlong .up) (single legC) := by decide +kernel

