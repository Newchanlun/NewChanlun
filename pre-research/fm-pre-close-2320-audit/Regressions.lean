import Chan.Defs.Signal.Points
import Chan.Defs.Level.CarryNine
import Chan.Defs.Level.Canonical
import Chan.Defs.Level.SameLevel
import Chan.Defs.Level.NoCap
import Chan.Defs.Alt.Zigzag
import Chan.Defs.Path.History
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order Chan.Defs.Path Chan.Defs.Signal
namespace AuditRegression
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
def mk (d : Dir) (lo hi : Int) (i : Nat) (h : lo ≤ hi := by decide) : Seg Int :=
  let r : Bar Int := ⟨lo,hi,h⟩
  match d with
  | .up => ⟨.up,r,⟨i,i,le_rfl⟩,lo,hi,⟨le_rfl,h⟩,⟨h,le_rfl⟩⟩
  | .down => ⟨.down,r,⟨i,i,le_rfl⟩,hi,lo,⟨h,le_rfl⟩,⟨le_rfl,h⟩⟩
def empty : AltSeq Int := ⟨[],by decide⟩
def par := CarryNineParams.default
def seeded := carryNineRule {par with timing := .seeded}
def carry := carryNineRule par
def sameR := sameLevelRule 0 noCapRule
def permit (stop : Nat) : BlockRule.{0} where
  rank _ _ _ i j := if i == 0 && j == stop then some 0 else none
  confirmed _ _ _ _ _ := false
def checkDir (xs : List (Seg Int)) (i : Nat) := xs[i]?.map Seg.dir
def yes : StrengthJudge Int := fun _ _ _ _ => true

def zigPair : List (Seg Int) := [mk .up 0 10 0, mk .down 2 8 1]
def zigSingle : List (Seg Int) := [mk .up 0 10 0]
def w8aSteps : List (Seg Int) := [mk .down 10 20 0, mk .up 10 20 1, mk .down 10 20 2, mk .up 10 30 3, mk .down 25 30 4]
def w8bSteps : List (Seg Int) := [mk .up 10 20 0, mk .down 10 20 1, mk .up 10 20 2, mk .down 5 20 3, mk .up 5 8 4]
def w9bNine : List (Seg Int) := [mk .up 10 20 0, mk .down 10 20 1, mk .up 10 20 2, mk .down 10 20 3, mk .up 10 20 4, mk .down 10 20 5, mk .up 10 20 6, mk .down 10 20 7, mk .up 10 20 8]
def w9cSteps : List (Seg Int) := [mk .down 0 5 0, mk .up 10 20 1, mk .down 10 20 2, mk .up 10 20 3, mk .down 10 20 4, mk .up 10 20 5, mk .down 10 20 6, mk .up 10 20 7, mk .down 10 20 8, mk .up 10 20 9]
def w9dSteps : List (Seg Int) := [mk .up 0 1 0, mk .down 10 20 1, mk .up 10 20 2, mk .down 10 20 3]
def w10aSteps : List (Seg Int) := [mk .up 10 20 0, mk .down 10 20 1, mk .up 10 20 2, mk .down 10 20 3, mk .up 30 40 4, mk .down 30 40 5, mk .up 30 40 6, mk .down 50 60 7]
def w11aSteps : List (Seg Int) := [mk .up 10 20 0, mk .down 10 20 1, mk .up 10 20 2, mk .down 0 10 3, mk .up 0 10 4, mk .down 0 10 5, mk .up 20 30 6, mk .down 20 30 7, mk .up 20 30 8]
def w11bSteps : List (Seg Int) := [mk .up 0 5 0, mk .down 10 20 1, mk .up 10 20 2, mk .down 10 20 3, mk .up 25 30 4, mk .down 26 30 5]
def w11cSteps : List (Seg Int) := [mk .up 10 20 0, mk .down 10 20 1, mk .up 10 20 2, mk .down 0 5 3]
def w11dSteps : List (Seg Int) := [mk .down 0 20 0, mk .up 10 20 1, mk .down 10 20 2, mk .up 25 35 3, mk .down 22 35 4, mk .up 18 30 5, mk .down 18 30 6]
def w17bSingle : List (Seg Int) := [mk .up 10 20 0, mk .down 10 20 1, mk .up 10 20 2, mk .down 2 15 3]
def w17bPrior : List (Seg Int) := [mk .down 50 60 0, mk .up 40 50 1, mk .down 40 50 2, mk .up 40 50 3, mk .down 20 40 4, mk .up 10 25 5, mk .down 5 20 6, mk .up 10 20 7, mk .down 2 20 8, mk .up 2 15 9, mk .down 11 15 10]
def w19aSteps : List (Seg Int) := [mk .down 10 30 0, mk .up 10 20 1, mk .down 5 20 2, mk .up 5 8 3]
def w19bSteps : List (Seg Int) := [mk .up 0 20 0, mk .down 10 20 1, mk .up 10 25 2, mk .down 22 25 3]
def w20aSteps : List (Seg Int) := [mk .down 0 5 0, mk .up 10 20 1, mk .down 10 20 2, mk .up 10 20 3, mk .down 8 15 4]
def w17a : List (Seg Int) := [mk .up 40 50 0, mk .down 40 50 1, mk .up 40 50 2, mk .down 20 40 3, mk .up 10 25 4, mk .down 5 20 5, mk .up 10 20 6, mk .down 8 20 7, mk .up 8 15 8, mk .down 11 15 9]
def w17sell : List (Seg Int) := [mk .down 10 20 0, mk .up 10 20 1, mk .down 10 20 2, mk .up 20 40 3, mk .down 35 50 4, mk .up 40 55 5, mk .down 40 50 6, mk .up 40 52 7, mk .down 45 52 8, mk .up 45 49 9]
def w18 : List (Seg Int) := [mk .up 40 50 0, mk .down 40 50 1, mk .up 40 50 2, mk .down 20 40 3, mk .up 10 25 4, mk .down 5 20 5, mk .up 10 20 6, mk .down 3 20 7, mk .up 3 28 8, mk .down 20 28 9]
def q029 : List (Seg Int) := [mk .down 10 20 0, mk .up 10 20 1, mk .down 10 20 2, mk .up 10 30 3, mk .down 22 30 4, mk .up 22 29 5]
def q040 : List (Seg Int) := [mk .down 10 20 0, mk .up 10 20 1, mk .down 10 20 2, mk .up 10 30 3, mk .down 22 30 4, mk .up 22 40 5]
def q129 : List (Seg Int) := [mk .down 10 20 0, mk .up 10 20 1, mk .down 10 20 2, mk .up 25 30 3, mk .down 26 30 4, mk .up 26 29 5]
def q140 : List (Seg Int) := [mk .down 10 20 0, mk .up 10 20 1, mk .down 10 20 2, mk .up 25 30 3, mk .down 26 30 4, mk .up 26 40 5]
def phaseSeq : List (Seg Int) := [mk .down 0 5 0, mk .up 10 20 1, mk .down 10 20 2, mk .up 10 20 3, mk .down 30 40 4, mk .up 30 40 5, mk .down 30 40 6]
def sellTouch : List (Seg Int) := [mk .up 30 35 0, mk .down 10 20 1, mk .up 10 20 2, mk .down 10 20 3, mk .up 15 22 4]
def bounce := w20aSteps ++ [mk .up 8 18 5]
def gapBounce := w20aSteps ++ [mk .up 9 18 5]
def readAt (h : List Nat) (i : Nat) : Option Nat := if i = 0 then (if h.contains 2 then none else some 10) else if i = 1 then some 20 else none
theorem w1 : RevisionCount.measure [0,1] [2] [0,1] (by decide) (fun _ => 0) readAt = ⟨1,some 0⟩ := by decide
theorem w4mirror : (dualAltSeq empty).items = [] := by decide
theorem w4unique (x : AltSeq Int) (h : x.items = []) : x = empty := by cases x; cases h; rfl
theorem w5a : (zigPair[0]?.map Seg.zigEnd) ≠ (zigPair[1]?.map Seg.zigStart) := by decide
def single : Zigzag Int := ⟨⟨zigSingle,by decide⟩,by decide⟩
theorem w5b (z : Zigzag Int) (h : z.toAltSeq = single.toAltSeq) : z = single := by cases z; cases h; rfl
theorem w7 : ¬ Laminar [(3,3)] ∧ ¬ Laminar [(1,4),(3,2)] := by decide
theorem w8a : ((Center.window? w8aSteps 0 3).any fun z => decide (z.thirdBuyEvent w8aSteps[3] w8aSteps[4])) = true ∧ ((Center.window? w8aSteps 0 4).any fun z => z.destroyed w8aSteps) = true := by decide
theorem w8b : ((Center.window? w8bSteps 0 3).any fun z => decide (z.thirdSellEvent w8bSteps[3] w8bSteps[4])) = true ∧ ((Center.window? w8bSteps 0 4).any fun z => z.destroyed w8bSteps) = true := by decide
theorem w9b : seeded.rank 0 (w9bNine.take 3) [] 0 3 = some 0 ∧ seeded.confirmed 0 (w9bNine.take 3) [] 0 3 = false ∧ seeded.preferred 0 w9bNine [] 0 3 = false := by decide
theorem w9c : (carryNineRule {par with entry := .requireEntry}).rank 0 w9cSteps [] 0 10 = some 2 ∧ blockExtWithin 9 w9cSteps = true ∧ BlockLengthBounded (carryNineRule {par with entry := .requireEntry}) 9 0 w9cSteps [] 0 = false := by decide
theorem w9d : DeterministicBlocks sameR 0 w9dSteps [0] = true := by decide
theorem w9dTail : (sameR.ends 0 w9dSteps [] 0).isEmpty = true ∧ (sameR.ends 0 w9dSteps [] 1).isEmpty = false := by decide
def bottom := Stage.bottom (⟨w10aSteps,by decide⟩ : AltSeq Int)
theorem w10a : ((bottom.ascend .firstSegment [0,4,7]).map (fun p => p.2.items.map Seg.dir)) = some [.up,.up] := by decide
theorem w10b : seeded.rank 0 w9bNine [] 0 3 = some 0 ∧ seeded.preferred 0 w9bNine [] 0 3 = false ∧ seeded.preferred 0 w9bNine [] 0 9 = true ∧ seeded.rank 0 w9bNine [0] 3 6 = some 0 ∧ seeded.rank 0 w9bNine [3,0] 6 9 = some 0 := by decide
theorem w11a : nineAt w11aSteps 0 = false ∧ carry.rank 0 w11aSteps [] 0 9 = some 0 ∧ carry.confirmed 0 w11aSteps [] 0 9 = true := by decide
theorem w11b : firstSeedFrom w11bSteps 0 = some 1 ∧ carry.rank 0 w11bSteps [] 0 4 = some 0 := by decide
theorem w11c : carry.rank 0 w11cSteps [] 0 3 = some 0 := by decide
theorem w11d : carry.rank 0 w11dSteps [] 0 7 = some 2 := by decide
theorem w14a : ((Center.window? q040 0 4).any fun z => TrendFormingProspect q040 [z] .up 6) = true ∧ ((Center.window? q029 0 4).any fun z => TrendFormingProspect q029 [z] .up 6) = false := by decide
theorem w14b : ((Center.window? q140 0 3).any fun z => TrendFormingProspect q140 [z] .up 6) = true ∧ ((Center.window? q129 0 3).any fun z => TrendFormingProspect q129 [z] .up 6) = false := by decide
def w17aDz0 := (Center.window? w17a 0 3).get (by decide)
def w17aDz4 := (Center.window? w17a 4 7).get (by decide)
def w17aDF : Finished w17a := ⟨0,8,by decide,[w17aDz0, w17aDz4],by decide,by decide,by decide⟩
def w17aDL : StageLedger (permit 8) 1 w17a [0,8] where
  validMarks := by decide
  price i := DirectedEndpoints.fromSeg w17a[i.val]
  legal := by decide
  completed := [w17aDF]
  aligned := by decide
  centers := [w17aDz0, w17aDz4]
  chronological := by decide
  actual := by decide
  respectsCuts := by decide
  accounts := by decide
  origin := 8
  originBounded := by decide
def w17aD : Decomposition Int := ⟨1,(permit 8),w17a,[0,8],w17aDL,checkDir w17a,by intros; rfl⟩
theorem w17aPoint : isFirstBuy w17aD yes 8 = true ∧ isSecondBuy w17aD yes 10 = true := by decide
def w17sellDz0 := (Center.window? w17sell 0 3).get (by decide)
def w17sellDz4 := (Center.window? w17sell 4 7).get (by decide)
def w17sellDF : Finished w17sell := ⟨0,8,by decide,[w17sellDz0, w17sellDz4],by decide,by decide,by decide⟩
def w17sellDL : StageLedger (permit 8) 1 w17sell [0,8] where
  validMarks := by decide
  price i := DirectedEndpoints.fromSeg w17sell[i.val]
  legal := by decide
  completed := [w17sellDF]
  aligned := by decide
  centers := [w17sellDz0, w17sellDz4]
  chronological := by decide
  actual := by decide
  respectsCuts := by decide
  accounts := by decide
  origin := 8
  originBounded := by decide
def w17sellD : Decomposition Int := ⟨1,(permit 8),w17sell,[0,8],w17sellDL,checkDir w17sell,by intros; rfl⟩
theorem w17sellPoint : isFirstSell w17sellD yes 8 = true ∧ isSecondSell w17sellD yes 10 = true := by decide
def w18Dz0 := (Center.window? w18 0 3).get (by decide)
def w18Dz4 := (Center.window? w18 4 7).get (by decide)
def w18DF : Finished w18 := ⟨0,8,by decide,[w18Dz0, w18Dz4],by decide,by decide,by decide⟩
def w18DL : StageLedger (permit 8) 1 w18 [0,8] where
  validMarks := by decide
  price i := DirectedEndpoints.fromSeg w18[i.val]
  legal := by decide
  completed := [w18DF]
  aligned := by decide
  centers := [w18Dz0, w18Dz4]
  chronological := by decide
  actual := by decide
  respectsCuts := by decide
  accounts := by decide
  origin := 8
  originBounded := by decide
def w18D : Decomposition Int := ⟨1,(permit 8),w18,[0,8],w18DL,checkDir w18,by intros; rfl⟩
theorem w18Point : isFirstBuy w18D yes 8 = true ∧ isSecondBuy w18D yes 10 = true ∧ secondStrength? w18D yes .up 10 = some .intermediate := by decide
def singz0 := (Center.window? w17bSingle 0 3).get (by decide)
def singF : Finished w17bSingle := ⟨0,4,by decide,[singz0],by decide,by decide,by decide⟩
def singL : StageLedger (permit 4) 1 w17bSingle [0,4] where
  validMarks := by decide
  price i := DirectedEndpoints.fromSeg w17bSingle[i.val]
  legal := by decide
  completed := [singF]
  aligned := by decide
  centers := [singz0]
  chronological := by decide
  actual := by decide
  respectsCuts := by decide
  accounts := by decide
  origin := 0
  originBounded := by decide
def sing : Decomposition Int := ⟨1,(permit 4),w17bSingle,[0,4],singL,checkDir w17bSingle,by intros; rfl⟩
theorem w17bFake : classifyTrend singF = some .consolidation ∧ isFirstBuy sing yes 4 = false := by decide
def priorDz1 := (Center.window? w17bPrior 1 4).get (by decide)
def priorDz5 := (Center.window? w17bPrior 5 8).get (by decide)
def priorDF : Finished w17bPrior := ⟨0,9,by decide,[priorDz1, priorDz5],by decide,by decide,by decide⟩
def priorDL : StageLedger (permit 9) 1 w17bPrior [0,9] where
  validMarks := by decide
  price i := DirectedEndpoints.fromSeg w17bPrior[i.val]
  legal := by decide
  completed := [priorDF]
  aligned := by decide
  centers := [priorDz1, priorDz5]
  chronological := by decide
  actual := by decide
  respectsCuts := by decide
  accounts := by decide
  origin := 9
  originBounded := by decide
def priorD : Decomposition Int := ⟨1,(permit 9),w17bPrior,[0,9],priorDL,checkDir w17bPrior,by intros; rfl⟩
theorem w17bPriorGate : isFirstBuy priorD (fun _ _ i j => decide (i=0 ∧ j=8)) 9 = false ∧ isFirstBuy priorD (fun _ _ i j => decide (i=4 ∧ j=8)) 9 = true := by decide
def w19a0z0 := (Center.window? w19aSteps 0 3).get (by decide)
def w19a0L : StageLedger (permit 0) 0 w19aSteps [0] where
  validMarks := by decide
  price i := DirectedEndpoints.fromSeg w19aSteps[i.val]
  legal := by decide
  completed := []
  aligned := by decide
  centers := [w19a0z0]
  chronological := by decide
  actual := by decide
  respectsCuts := by decide
  accounts := by decide
  origin := 0
  originBounded := by decide
def w19a0 : Decomposition Int := ⟨0,(permit 0),w19aSteps,[0],w19a0L,checkDir w19aSteps,by intros; rfl⟩
def w19a1z0 := (Center.window? w19aSteps 0 3).get (by decide)
def w19a1L : StageLedger (permit 0) 1 w19aSteps [0] where
  validMarks := by decide
  price i := DirectedEndpoints.fromSeg w19aSteps[i.val]
  legal := by decide
  completed := []
  aligned := by decide
  centers := [w19a1z0]
  chronological := by decide
  actual := by decide
  respectsCuts := by decide
  accounts := by decide
  origin := 0
  originBounded := by decide
def w19a1 : Decomposition Int := ⟨1,(permit 0),w19aSteps,[0],w19a1L,checkDir w19aSteps,by intros; rfl⟩
theorem w19a : isThirdSell w19a1 4 = false ∧ isPseudoThirdSell w19a0 4 = false ∧ w19a0z0.thirdShapeAt .down w19aSteps 2 = true := by decide
def w19b0z0 := (Center.window? w19bSteps 0 3).get (by decide)
def w19b0L : StageLedger (permit 0) 0 w19bSteps [0] where
  validMarks := by decide
  price i := DirectedEndpoints.fromSeg w19bSteps[i.val]
  legal := by decide
  completed := []
  aligned := by decide
  centers := [w19b0z0]
  chronological := by decide
  actual := by decide
  respectsCuts := by decide
  accounts := by decide
  origin := 0
  originBounded := by decide
def w19b0 : Decomposition Int := ⟨0,(permit 0),w19bSteps,[0],w19b0L,checkDir w19bSteps,by intros; rfl⟩
def w19b1z0 := (Center.window? w19bSteps 0 3).get (by decide)
def w19b1L : StageLedger (permit 0) 1 w19bSteps [0] where
  validMarks := by decide
  price i := DirectedEndpoints.fromSeg w19bSteps[i.val]
  legal := by decide
  completed := []
  aligned := by decide
  centers := [w19b1z0]
  chronological := by decide
  actual := by decide
  respectsCuts := by decide
  accounts := by decide
  origin := 0
  originBounded := by decide
def w19b1 : Decomposition Int := ⟨1,(permit 0),w19bSteps,[0],w19b1L,checkDir w19bSteps,by intros; rfl⟩
theorem w19b : isThirdBuy w19b1 4 = false ∧ isPseudoThirdBuy w19b0 4 = false ∧ w19b0z0.thirdShapeAt .up w19bSteps 2 = true := by decide
def w19c3z0 := (Center.window? w8aSteps 0 3).get (by decide)
def w19c3L : StageLedger (permit 0) 0 w8aSteps [0] where
  validMarks := by decide
  price i := DirectedEndpoints.fromSeg w8aSteps[i.val]
  legal := by decide
  completed := []
  aligned := by decide
  centers := [w19c3z0]
  chronological := by decide
  actual := by decide
  respectsCuts := by decide
  accounts := by decide
  origin := 0
  originBounded := by decide
def w19c3 : Decomposition Int := ⟨0,(permit 0),w8aSteps,[0],w19c3L,checkDir w8aSteps,by intros; rfl⟩
def w19c4z0 := (Center.window? w8aSteps 0 4).get (by decide)
def w19c4L : StageLedger (permit 0) 0 w8aSteps [0] where
  validMarks := by decide
  price i := DirectedEndpoints.fromSeg w8aSteps[i.val]
  legal := by decide
  completed := []
  aligned := by decide
  centers := [w19c4z0]
  chronological := by decide
  actual := by decide
  respectsCuts := by decide
  accounts := by decide
  origin := 0
  originBounded := by decide
def w19c4 : Decomposition Int := ⟨0,(permit 0),w8aSteps,[0],w19c4L,checkDir w8aSteps,by intros; rfl⟩
theorem w19c : isThirdBuy w19c3 5 = false ∧ isPseudoThirdBuy w19c3 5 = false ∧ isThirdBuy w19c4 5 = false ∧ isPseudoThirdBuy w19c4 5 = true := by decide
def touchz1 := (Center.window? w20aSteps 1 5).get (by decide)
def touchL : StageLedger (permit 0) 0 w20aSteps [0] where
  validMarks := by decide
  price i := DirectedEndpoints.fromSeg w20aSteps[i.val]
  legal := by decide
  completed := []
  aligned := by decide
  centers := [touchz1]
  chronological := by decide
  actual := by decide
  respectsCuts := by decide
  accounts := by decide
  origin := 0
  originBounded := by decide
def touch : Decomposition Int := ⟨0,(permit 0),w20aSteps,[0],touchL,checkDir w20aSteps,by intros; rfl⟩
def reversalz1 := (Center.window? bounce 1 5).get (by decide)
def reversalL : StageLedger (permit 0) 0 bounce [0] where
  validMarks := by decide
  price i := DirectedEndpoints.fromSeg bounce[i.val]
  legal := by decide
  completed := []
  aligned := by decide
  centers := [reversalz1]
  chronological := by decide
  actual := by decide
  respectsCuts := by decide
  accounts := by decide
  origin := 0
  originBounded := by decide
def reversal : Decomposition Int := ⟨0,(permit 0),bounce,[0],reversalL,checkDir bounce,by intros; rfl⟩
def gapRevz1 := (Center.window? gapBounce 1 5).get (by decide)
def gapRevL : StageLedger (permit 0) 0 gapBounce [0] where
  validMarks := by decide
  price i := DirectedEndpoints.fromSeg gapBounce[i.val]
  legal := by decide
  completed := []
  aligned := by decide
  centers := [gapRevz1]
  chronological := by decide
  actual := by decide
  respectsCuts := by decide
  accounts := by decide
  origin := 1
  originBounded := by decide
def gapRev : Decomposition Int := ⟨0,(permit 0),gapBounce,[0],gapRevL,checkDir gapBounce,by intros; rfl⟩
def touchSellz1 := (Center.window? sellTouch 1 5).get (by decide)
def touchSellL : StageLedger (permit 0) 0 sellTouch [0] where
  validMarks := by decide
  price i := DirectedEndpoints.fromSeg sellTouch[i.val]
  legal := by decide
  completed := []
  aligned := by decide
  centers := [touchSellz1]
  chronological := by decide
  actual := by decide
  respectsCuts := by decide
  accounts := by decide
  origin := 1
  originBounded := by decide
def touchSell : Decomposition Int := ⟨0,(permit 0),sellTouch,[0],touchSellL,checkDir sellTouch,by intros; rfl⟩
theorem w20a : isOscillationBuy touch 5 = true ∧ isConfirmedOscillationBuy touch 5 = false ∧ isConfirmedOscillationBuy reversal 5 = true := by decide
theorem w20b : isOscillationBuy gapRev 5 = true ∧ isConfirmedOscillationBuy gapRev 5 = true := by decide
theorem w20c : isOscillationSell touchSell 5 = true ∧ isConfirmedOscillationSell touchSell 5 = false := by decide
theorem w2 : sampleCandidatesOn (fun _ => true) (fun (xs : List Nat) => min xs.length 2) [] [[],[0],[1]] = [0,1] ∧ min ([0,0] : List Nat).length 2 = 2 := by decide
theorem w2exact (x : PendingCandidates (fun (xs : List Nat) => min xs.length 2) [] (fun _ => True)) : 2 ∈ x.values := (x.exactImage _).mpr ⟨[0,0],trivial,by decide⟩
theorem w3 : ((SmallModel.compress ([⟨10,20,by decide⟩,⟨20,30,by decide⟩] : List (Bar Int))).cells.map (fun b => (b.lo.val,b.hi.val))) = [(0,1),(1,2)] := by decide
def row : CutChain 6 := ⟨[2,5],by decide,by decide,by decide⟩
def nested : NestedCuts 6 := ⟨[row,row],by decide⟩
theorem w6 : ¬ row.anchoredZero ∧ nested.rows.length = 2 := by decide
theorem w6empty (c : CutChain 6) : c.marks ≠ [] := c.nonempty
theorem w9a : BlockRule.coarsen [mk .up 10 20 0] 0 5 .firstSegment = none := by decide
def upper := (((Stage.bottom (⟨w9bNine,by decide⟩ : AltSeq Int)).ascend .firstSegment [0,3,6,9]).get (by decide)).2.items
theorem w12 : sameR.rank 1 upper [] 0 3 = none ∧ (sameLevelRule 1 seeded).rank 0 w9bNine [] 0 9 = some 2 ∧ (sameLevelRule 1 seeded).rank 1 upper [] 0 3 = some 0 := by decide
theorem w13 : noCapRule.rank 0 w8bSteps [] 0 4 = some 0 ∧ noCapRule.rank 0 w11cSteps [] 0 3 = none := by decide
def phaseDz1 := (Center.window? phaseSeq 1 4).get (by decide)
def phaseDz4 := (Center.window? phaseSeq 4 7).get (by decide)
def phaseDL : StageLedger (permit 0) 0 phaseSeq [0] where
  validMarks := by decide
  price i := DirectedEndpoints.fromSeg phaseSeq[i.val]
  legal := by decide
  completed := []
  aligned := by decide
  centers := [phaseDz1, phaseDz4]
  chronological := by decide
  actual := by decide
  respectsCuts := by decide
  accounts := by decide
  origin := 1
  originBounded := by decide
def phaseD : Decomposition Int := ⟨0,(permit 0),phaseSeq,[0],phaseDL,checkDir phaseSeq,by intros; rfl⟩
theorem w15 : phaseAt phaseD 7 = some .oscillation ∧ phaseAt phaseD 8 = none ∧ phaseAt phaseD 0 = none := by decide
def refZone : Bar Int := ⟨10,20,by decide⟩
def test16 (gap actual : Bool) (xs : List (Seg Int)) (p : Int × Int) :=
  BreakoutRetest .up refZone xs 2 (fun _ => some p) gap actual
def twoGap := [mk .up 22 30 0,mk .down 25 30 1]
def wick : Seg Int := ⟨.up,⟨15,30,by decide⟩,⟨0,0,le_rfl⟩,15,18,by decide,by decide⟩
def twoWick := [wick,mk .down 25 30 1]
theorem w16 : ([false,true].all fun gap => [false,true].all fun act => !(test16 gap act twoGap (22,30))) = true ∧ test16 true true twoWick (15,18) = false ∧ test16 true false twoWick (15,18) = true := by decide
def otherSeg : Seg Int := ⟨.up,⟨0,10,by decide⟩,⟨0,0,le_rfl⟩,9,1,by decide,by decide⟩
def reversed : Zigzag Int := ⟨⟨[otherSeg],by decide⟩,by decide⟩
theorem w5bData : reversed.toAltSeq ≠ single.toAltSeq := by decide
theorem w8seedOnly :
    ((Center.window? w8aSteps 0 3).any fun z => z.destroyed w8aSteps) = false ∧
    ((Center.window? w8bSteps 0 3).any fun z => z.destroyed w8bSteps) = false := by decide
theorem w10aRule : noCapRule.rank 0 w10aSteps [] 0 4 = some 0 ∧
    noCapRule.rank 0 w10aSteps [0] 4 7 = none := by decide
end AuditRegression
