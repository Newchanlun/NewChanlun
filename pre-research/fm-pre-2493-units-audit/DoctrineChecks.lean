import ChanExplore.Units2493.WitnessEval
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Center
open ChanExplore.Units2493 ChanExplore.Units2493.Design1 ChanExplore.Units2493.ShapeAndRelation
open ChanExplore.Units2493.WitnessEval
namespace UnitsAudit.Doctrine
def mid : AltSeq Nat :=
  ⟨[mkSeg .up 0 3 0 (by decide),mkSeg .down 0 3 1 (by decide),mkSeg .up 0 3 2 (by decide),
    mkSeg .down 0 1 3 (by decide),mkSeg .up 0 3 4 (by decide),mkSeg .down 2 3 5 (by decide),
    mkSeg .up 0 3 6 (by decide),mkSeg .down 0 3 7 (by decide),mkSeg .up 0 3 8 (by decide)],by decide⟩
example : (Chan.Defs.Center.window? mid.items 0 9).isSome = true ∧ CanSeedCenter mid.items 3 = false ∧
    CanSeedCenter mid.items 6 = true ∧ execWalkUnit d1CarryRule 0 mid.items [] 0 10 =
      some [⟨0,3,.center⟩,⟨3,4,.conn⟩] := by decide +kernel
example : layer1CoreAt k6LastFail9.items 0 = some (0,2) ∧
  layer1CoreAt k6LastFail9.items 3 = some (2,2) ∧ layer1CoreAt k6LastFail9.items 6 = none := by decide +kernel
def flat : AltSeq Nat := ⟨(List.range 9).map (fun i =>
  mkSeg (if i % 2 == 0 then .up else .down) 1 1 i (by decide)),by decide⟩
example : execWalkUnit d1CarryRule 0 flat.items [] 0 10 =
  some [⟨0,3,.center⟩,⟨3,6,.center⟩,⟨6,9,.center⟩] := by decide +kernel
end UnitsAudit.Doctrine
