module

public import Chan.Audit.Separation.Fm82ThirdPoints

/-!
# FM-82：B-11 固定首对读法仅加交替前提仍不等价
-/

@[expose] public section

namespace Chan.Audit.Math.Fm82ThirdPointRefutation

open Chan.Audit.Separation.CenterChoice Chan.Audit.Separation.Fm82ThirdPoints

/-- B-11：同一五段反例否证没有共端前提的 B4Claim。 -/
theorem refuteFixedPairUnderAlternating : ¬ B4Claim.{0} := by
  intro claim
  have chain : fixedSteps.IsChain (fun a b => a.dir ≠ b.dir) := by decide +kernel
  have alt : Alternating fixedSteps := by
    intro n a b ha hb
    obtain ⟨_, ha'⟩ := List.getElem?_eq_some_iff.mp ha
    obtain ⟨hn, hb'⟩ := List.getElem?_eq_some_iff.mp hb
    simpa only [ha', hb'] using List.isChain_iff_getElem.mp chain n hn
  have h := claim Nat fixedCenter .up fixedSteps 3 alt
  rw [fixedPairSeparates.1, fixedPairSeparates.2] at h
  contradiction

end Chan.Audit.Math.Fm82ThirdPointRefutation
