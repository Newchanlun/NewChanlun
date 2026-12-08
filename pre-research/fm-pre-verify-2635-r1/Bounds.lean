import ChanTest.StructImpulseWitnesses
import Chan.Proofs.StructImpulseBasics
open Chan.Defs.Dynamics Chan.Proofs.StructImpulseBasics ChanTest.StructImpulseWitnesses
private def nonSingle : EndpointReading := fun _ w => if w.rest.isEmpty then 0 else 1
example : WindowLocal nonSingle ∧ SingleZero none nonSingle ∧ nonSingle 0 wBC = 1 := by
  refine ⟨fun _ _ _ => rfl, ?_, by decide +kernel⟩
  intro u w h _
  simp [nonSingle,h]
example : speeds .up wBC = [-1,2] ∧ (impulseFromRest .up wBC).positiveVariation = 3 :=
  raw_unimodal_positive_peak_is_insufficient

