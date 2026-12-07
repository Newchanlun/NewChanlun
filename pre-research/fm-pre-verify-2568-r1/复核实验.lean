import ChanTest.Fm2556SmallToBigWitnesses
import ChanTest.Fm2556ExtremeRefWitnesses
import ChanTest.Fm2556NestedAndLimitsWitnesses
import Chan.Proofs.DivergenceCloseout
import Chan.Proofs.DivergenceLimitsInternalBranch
import ChanTest.Fm2556InternalBranchWitnesses
open Chan.Defs Chan.Defs.Signal Chan.Defs.Level Chan.Defs.Dynamics Chan.Defs.Dynamics.DivGeometry
example : ChanTest.Fm2556SmallToBigWitnesses.bigZ3.core = ⟨8,10, by decide⟩ := by decide +kernel
example : @ChanTest.Fm2556ExtremeRefWitnesses.mkSegP = @ChanTest.Fm2556InternalBranchWitnesses.mkSeg2 := rfl
open Chan.Proofs.DivergenceLimitsInternalBranch Chan.Proofs.DivergenceCloseout
example : @sameScope_zStart_is_singleton = @last_scope_is_singleton := rfl
example : @consolWindowPair_zStart_entry_none = @second_branch_entry_always_none := rfl
open ChanTest.Fm2556NestedAndLimitsWitnesses Chan.Proofs.DivergenceLimitsBoundedTerm Chan.Defs.Path Chan.Defs.Limits
#check @clockOne
def pendingZero (_ : Unit) (d : Decomposition ℚ) : Prop := d.depth = 0 ∧ d.steps = []
example : BoundedTerminationUniform ruleL clockOne (fun _ => True) 1 pendingZero completeNonEmpty (fun _ _ => False) ∧
    ¬ BoundedTerminationPerLayer ruleL clockOne (fun _ => True) (fun _ => 0) pendingZero completeNonEmpty (fun _ _ => False) := by
  constructor
  · intro x hx n k id hp
    exact unboundedDepthUniform.2 x hx n k id hp.2
  · intro h
    obtain ⟨m, h1, h2, _⟩ := h (fun _ => 0) trivial 0 0 () (show pendingZero () (clockOne 0 []).val from ⟨rfl,unboundedDepthUniform.1 0⟩)
    exact (Nat.not_lt_of_ge (show m ≤ 0 from h2)) h1
open ChanTest.Fm2556InternalBranchWitnesses.P25
def noOpen : DivFrame ChanTest.Fm2556InternalBranchWitnesses.ruleW 0 hEntryPre :=
  {ePreFrame with opened := none, boundary := by intro j hj; cases hj}
example : ePrev.stop < eZ.start ∧ (sameScope noOpen.stage 0 hEntryPre.length).reverse = [eZ,ePrev] ∧
    (consolWindowPair noOpen ePrev.stop .up).1 = none := by decide +kernel
#check ChanTest.Fm2556ExtremeRefWitnesses.Poly.alternatingJoined
#check ChanTest.Fm2556InternalBranchWitnesses.P25.realTrendSeparation
