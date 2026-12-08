module
import Chan.Audit.Separation.CenterChoice
import Chan.Proofs.CenterBasics
import Chan.Proofs.KlineBasics
import Chan.Proofs.ProxyKernel
import Chan.Proofs.StructImpulseBasics
import all Chan.Proofs.PenStateMachine
import all Chan.Proofs.DirectionReadersStructure
import all Chan.Proofs.SecondPointCandidatesMirror
import all Chan.Proofs.RhythmBlindDraft
import Chan.Proofs.DivergenceCloseout
import ChanExplore.Examples
import ChanTest.KlineBasicsWitnesses
import ChanTest.StructImpulseWitnesses

open Chan.Defs Chan.Defs.Center Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Dynamics
#check Chan.Audit.Separation.CenterChoice.geom_spec
#check Chan.Audit.Separation.CenterChoice.geom_loc
#check Chan.Audit.Separation.CenterChoice.F0_spec
#check Chan.Audit.Separation.CenterChoice.first_implies_geom
#check Chan.Audit.Separation.CenterChoice.B2
#check Chan.Audit.Separation.CenterChoice.S3_F0
#check Chan.Proofs.InterfaceLaws.thirdAt_dual
#check Chan.Proofs.DirectionReadersStructure.dualCenter_extendsWith
#check Chan.Proofs.SecondPointCandidatesMirror.dualCenter_extendsWith
#check Chan.Proofs.RhythmBlindDraft.shapeOf
#check Chan.Proofs.PenStateMachine.normalized_free
#check Chan.Proofs.DivergenceCloseout.maSignedArea_eq_endpointDiff
#check Chan.Proofs.DivergenceCloseout.maAvgForce_eq_abs_signed_of_sameSide
#check ChanExplore.outerDropsHigh_found
#print equations Chan.Defs.Dynamics.readSamples
#print equations Chan.Defs.Dynamics.impulseIn
#print equations Chan.Defs.Dynamics.impulsePre
#print equations Chan.Defs.Dynamics.impulseZero
#print equations Chan.Proxy.maSignedArea
open ChanTest.KlineBasicsWitnesses
example : let x := bar 1 1 (by decide)
          hasInclusion x x ∧ klineNormalize ⟨.up⟩ [x,x] = klineNormalize ⟨.down⟩ [x,x] := by decide +kernel
example : let x := bar 1 1 (by decide)
          let y := bar 2 2 (by decide)
          klineNormalize ⟨.up⟩ [x,y] = klineNormalize ⟨.up⟩ [x] ++ [MergedBar.singleton y 1] := by decide +kernel

