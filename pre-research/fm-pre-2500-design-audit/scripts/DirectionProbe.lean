import ChanTest.Fm2500RealEndpoints
import ChanTest.Fm10bChoiceCases
import Chan.Defs.Dynamics.StructImpulse
open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Signal Chan.Defs.Dynamics Chan.Defs.Center Chan.Defs.Level
open ChanTest.Fm10bChoiceCases Chan.Proofs.RealEndpoints ChanTest.Fm2500RealEndpoints
namespace Independent2500
def rise : Seg ℚ := ⟨.up, ⟨0,3,by decide⟩, ⟨0,1,by decide⟩, 0,3,by decide,by decide⟩
def fall : Seg ℚ := ⟨.up, ⟨0,3,by decide⟩, ⟨1,2,by decide⟩, 3,1,by decide,by decide⟩
def xs := [rise, fall]
def d : Decomposition ℚ :=
  let l : StageLedger noCapRule 1 xs [0] := {
    validMarks := by simp
    price := fun i => segDirectedEndpoints xs[i]
    legal := by simp
    completed := []
    aligned := rfl
    centers := []
    chronological := by simp
    actual := by simp
    respectsCuts := by simp
    accounts := by simp
    origin := 0
    originBounded := by decide }
  ⟨1,noCapRule,xs,[0],l,fun i => xs[i]?.map Seg.dir,by simp⟩
example : (ForceWindow.ofDecomp? d 0 1 none).isSome = true ∧
    rise.priceDir? = some .up ∧ fall.priceDir? = some .down := by decide +kernel
def leg1 : ImpulseLeg := ⟨rise,segDirectedEndpoints rise,by decide⟩
def leg2 : ImpulseLeg :=
  let s : Seg ℚ := ⟨.down, ⟨3,4,by decide⟩, ⟨1,2,by decide⟩, 3,4,by decide,by decide⟩
  ⟨s, segDirectedEndpoints s,by change 1 < 2; decide⟩
example : leg1.followedBy leg2 ∧ leg1.speedAlong .up > 0 ∧ leg2.speedAlong .up > 0 := by
  exact ⟨⟨by decide, Or.inl rfl⟩,by decide +kernel,by decide +kernel⟩
def t : Seg Nat := ⟨.down, ⟨0,2,by decide⟩, ⟨3,4,by decide⟩,0,2,by decide,by decide⟩
def u : Seg Nat := ⟨.up, ⟨1,2,by decide⟩, ⟨4,5,by decide⟩,2,1,by decide,by decide⟩
def ns := [seg .up 2 4 0, seg .down 2 4 1, seg .up 2 4 2, t, u]
def z := center ns 3 (by decide)
def sd := one ns z 1 (by decide)
example : isConfirmedOscillationBuy sd 4 = true ∧ t.priceDir? = some .up ∧ u.priceDir? = some .down := by decide +kernel
example : (psA6.length-1, psA7.length-1, hBTC.length) = (34,36,504) := by decide +kernel
example : (btcRaw.length, (btcRaw.zip btcRaw.tail).countP (fun p => p.1.2.1 != p.2.1)) = (126,13) := by decide +kernel
end Independent2500
