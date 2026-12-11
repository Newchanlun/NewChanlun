module
public import Chan.Defs.Dynamics.Divergence
public import Chan.Proofs.SignalBasics

@[expose] public section
namespace CutBridge
open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Signal Chan.Defs.Dynamics
abbrev down (a b : Center ℚ) := gapDown a.zZone.hull b.zZone.hull
theorem pricesAgree (d e : Decomposition ℚ) (hs : d.steps = e.steps) (i : Nat) :
    d.prices? i = e.prices? i := by
  by_cases h : i < d.steps.length
  · have he : i < e.steps.length := hs ▸ h
    simp only [Decomposition.prices?,h,he,↓reduceDIte]
    rw [(d.ledger.price ⟨i,h⟩).bound.1,(d.ledger.price ⟨i,h⟩).bound.2,
      (e.ledger.price ⟨i,he⟩).bound.1,(e.ledger.price ⟨i,he⟩).bound.2]
    simp [hs]
  · have he : ¬ i < e.steps.length := hs ▸ h
    simp [Decomposition.prices?,h,he]

/-- 正式 divJudge 不看分块表本身：同段、同枢表、同收笔、同历史，任何配方及严格/非严格档一致。 -/
theorem judgeAgree (d e : Decomposition ℚ) (hs : d.steps = e.steps)
    (hc : d.ledger.centers = e.ledger.centers) (hd : d.closingDir? = e.closingDir?)
    (r : ForceRecipe) (m : ForceCompareMode) (ps : List ℚ) (z : Center ℚ) (i j : Nat) :
    divJudge r m ps d z i j = divJudge r m ps e z i j := by
  simp only [divJudge,DivGeometry.trendWindowOfDecomp?,hs,hc,hd]

end CutBridge
