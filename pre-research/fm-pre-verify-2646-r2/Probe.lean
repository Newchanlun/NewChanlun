import Chan.Audit.Separation.Fm80Decomp
import Chan.Audit.Cases.Fm82Lesson54
import Chan.Audit.Separation.Fm82WeakSafety
import Chan.Audit.Cases.Fm82BottomThirdSell
import Chan.Audit.Math.Fm83Return
import Chan.Audit.Separation.Fm83Windows
import Chan.Audit.Separation.Fm83Nest
import Chan.Audit.Math.Fm83NestLiteral
import Chan.Audit.Cases.Fm85AuthorCases

open Chan.Defs Chan.Defs.Center Chan.Defs.Level Chan.Defs.Signal Chan.Defs.Dynamics
open Chan.Defs.Alt Chan.Defs.Path
open Chan.Audit.Separation Chan.Audit.Cases Chan.Audit.Math
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Fm80Decomp in
example : basePrices.length = 16 ∧ base.items.length = 15 ∧
    (sellAtRaw splitTower 15, sellAtRaw mergedTower 15) = (some true, some false) := by decide +kernel

open Fm82Lesson54 in
example : counterCenter.thirdShapeAt .down counterSteps 2 = true ∧
    isThirdSell counterStage 4 = false ∧ touchCenter.thirdShapeAt .down touchSteps 2 = false := by decide +kernel

open Fm82WeakSafety in
example : [8,9,10,11,12,100].map exitPath = [14,12,14,11,11,11] := by decide +kernel

open Fm82BottomThirdSell Fm82SecondBuy in
example : oldView.steps = newView.steps ∧ (oldView.depth,newView.depth) = (1,1) ∧
    (oldView.marks,newView.marks) = ([0],[0,8]) ∧ (oldView.ledger.origin,newView.ledger.origin) = (0,8) ∧
    isThirdSell oldView 9 = true ∧ isFirstBuy newView (judge .higherRetest) 8 = true ∧
    secondStrength? newView (judge .higherRetest) .up 10 = some .intermediate ∧
    newView.prices? 7 = some (19,14) ∧ newView.prices? 8 = some (14,17) ∧
    newView.prices? 9 = some (17,15) := by decide +kernel
example : Fm82BottomThirdSell.oldView.rule = noCapRule := rfl
example : Fm82BottomThirdSell.newView.rule = Fm82SecondBuy.sampleRule := rfl

def emb : OrderEmb Nat Nat := ⟨id, fun _ _ => Iff.rfl⟩
def emptyCheck (r : BlockRule.{0}) := checkStageInterfaceLaws r 0 [] [] emb [] 0 0
example : Fm83Consol.witnessRule.rank 0 ([] : List (Seg Nat)) [] 0 0 = some 1 ∧
    Fm83Nest.rule.rank 0 ([] : List (Seg Nat)) [] 0 0 = some 0 ∧
    emptyCheck Fm83Consol.witnessRule = false ∧ emptyCheck Fm83Nest.rule = false := by decide +kernel
theorem failsLaw (r : BlockRule.{0}) (h : emptyCheck r = false) : ¬ InterfaceLaws r := by
  intro law
  have t : emptyCheck r = true := law 0 [] [] emb [] 0 0
  exact Bool.noConfusion (h.symm.trans t)
example : ¬ InterfaceLaws Fm83Consol.witnessRule := failsLaw _ (by decide +kernel)
example : ¬ InterfaceLaws Fm83Nest.rule := failsLaw _ (by decide +kernel)
open Fm83Consol in
example : postHoc [5] = true ∧ DivTouchedCore witnessRule analysis 0 0 w13aH [5] .up spec .strict = false := by decide +kernel
open Fm83Return in
example : [9,10,11,12].map priceT = [8,9,8,9] := by decide +kernel
open Fm83Windows in
example : trendEndClassify Fm83Turn.anySeededRule analysis 0 0 history [11] .up cSpec .strict .divergentExit = true ∧
    trendEndClassify Fm83Consol.witnessRule directAnalysis 0 0 w16PH [8,9] .up directSpec .strict .reverseThird = true := by decide +kernel
open Fm83Turn in
example : hW1.length - 1 = 12 ∧ ledger1_hW1.completed.length = 0 ∧
    ledger1_fullW1.completed.length = 2 := by decide +kernel
open Fm83Nest in
example : (NestedDivChain rule validLower 0 crossingH .up afterBridge .strict [(2,topSpan),(0,topSpan)],
    StrictNestedDivChain rule validLower 0 crossingH .up afterBridge .strict [(2,topSpan),(0,topSpan)]) = (true,false) := by decide +kernel
open Fm83NestLiteral in
example : chain.map (fun r => (r.level,r.hasSameLevelDiv)) = [(2,true),(1,false),(0,true)] ∧
    (chain[1]?).map (·.turnedBySmallToLarge) = some true := by decide +kernel
open Fm85AuthorCases in
example : (topRawIndices (bars031WithHigh 538650 (by decide)),topRawIndices (bars031WithHigh 538660 (by decide))) = ([2],[1]) ∧
    segs043.length = 4 ∧ (Center.CanSeedCenter segs043 0,Center.CanSeedCenter segs043 1) = (true,true) := by decide +kernel
