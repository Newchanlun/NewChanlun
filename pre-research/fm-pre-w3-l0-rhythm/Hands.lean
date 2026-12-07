import Chan.Defs.Signal.Rhythm
namespace HandCases
open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Path Chan.Defs.Level Chan.Defs.Center Chan.Defs.Signal
set_option maxRecDepth 16384
def segs (ps : List Nat) : List (Seg Nat) :=
  (ps.zip ps.tail).zipIdx.map fun ((a,b),i) =>
    Seg.ofBounds (if a < b then .up else .down)
      ⟨min a b, max a b, (min_le_left _ _).trans (le_max_left _ _)⟩ ⟨i,i+1,by omega⟩
      a b ⟨min_le_left _ _,le_max_left _ _⟩ ⟨min_le_right _ _,le_max_right _ _⟩

def handRule : BlockRule.{0} where
  rank _ _ _ i j := if i == 0 && j == 8 then some 0 else none
  confirmed _ _ _ _ _ := false

def hand? (ps : List Nat) (zstart depth : Nat) : Option (Decomposition Nat) := do
  let xs := segs ps
  let za := Center.window? xs 0 3
  let zb := Center.window? xs 4 7
  let zc := Center.window? xs zstart (zstart+4)
  match za, zb, zc with
  | some a, some b, some c =>
    if hf : (0 < 8 ∧ 8 ≤ xs.length) ∧
        (∀ z ∈ [a,b], 0 ≤ z.start ∧ z.stop ≤ 8 ∧ xs.extract z.start z.stop = z.cover) ∧
        [a,b].Pairwise (fun x y => x.stop ≤ y.start) ∧
        (∀ i ∈ List.range 8, 0 ≤ i → i+3 ≤ 8 → CanSeedCenter xs i = true →
          [a,b].any (fun z => decide (i < z.stop ∧ z.start < i+3)) = true) then
      let f : Finished xs := ⟨0,8,hf.1,[a,b],hf.2.1,hf.2.2.1,hf.2.2.2⟩
      let zs : List (Center Nat) := [a,b,c]
      if h : zs.Pairwise (fun x y => x.stop ≤ y.start) ∧
          (∀ z ∈ zs, z.stop ≤ xs.length ∧ xs.extract z.start z.stop = z.cover) ∧
          (∀ z ∈ zs, ∀ j ∈ ([0,8] : List Nat), j ≤ z.start ∨ z.stop ≤ j) ∧
          (zs.filter (fun z => decide (0 ≤ z.start ∧ z.stop ≤ 8)) = [a,b]) then
        let ledger : StageLedger handRule depth xs [0,8] := {
          validMarks := ⟨by decide, by decide, by intro j hj; simp at hj; rcases hj with rfl | rfl <;> omega⟩
          price i := DirectedEndpoints.fromSeg xs[i.val]
          legal := by
            intro p hp
            have he : p = ((0,8),0) := by simpa using hp
            subst p
            rfl
          completed := [f]
          aligned := rfl
          centers := zs
          chronological := h.1
          actual := h.2.1
          respectsCuts := h.2.2.1
          accounts := by intro t ht; simp at ht; subst t; exact h.2.2.2
          origin := 8
          originBounded := hf.1.2 }
        some ⟨depth,handRule,xs,[0,8],ledger,(fun i => xs[i]?.map Seg.dir),by intros; rfl⟩
      else none
    else none
  | _, _, _ => none

def failPrices := [12,14,12,14,6,8,6,8,1,4,2,4,0,1]
def completePrices := [12,14,12,14,6,8,6,8,1,3,2,4,2,5,4]
def buyFail := (hand? failPrices 8 0).get (by decide)
def buyDone := (hand? completePrices 9 0).get (by decide)
def sellFail := (hand? (failPrices.map (14-·)) 8 1).get (by decide)
def sellDone := (hand? (completePrices.map (14-·)) 9 1).get (by decide)
def j : StrengthJudge Nat := fun _ _ _ _ => true

theorem handBoundaries :
    firstPoint buyFail j .up 8 = true ∧ isPseudoThirdSell buyFail 13 = true ∧
    rhythmAt? buyFail j 12 = some .bottom ∧
    inConstruction buyFail j .up 13 = false ∧
    constructionOutcome? buyFail j .up 13 = some .failed ∧
    firstPoint buyDone j .up 8 = true ∧ isPseudoThirdBuy buyDone 14 = true ∧
    rhythmAt? buyDone j 13 = some .bottom ∧
    constructionOutcome? buyDone j .up 14 = some .completed ∧
    rhythmAt? buyDone j 14 = some .middle ∧
    firstPoint sellFail j .down 8 = true ∧ isThirdBuy sellFail 13 = true ∧
    rhythmAt? sellFail j 12 = some .top ∧
    constructionOutcome? sellFail j .down 13 = some .failed ∧
    firstPoint sellDone j .down 8 = true ∧ isThirdSell sellDone 14 = true ∧
    constructionOutcome? sellDone j .down 14 = some .completed := by decide +kernel

def fromZero := { buyDone with ledger := {buyDone.ledger with origin := 0, originBounded := by decide}}
theorem fixedOrigin :
    rhythmAt? fromZero j 8 = none ∧
    rhythmAt? buyDone j 8 = some .bottom := by decide


theorem guards :
    constructionOutcome? buyDone j .up 7 = none ∧
    constructionOutcome? buyDone j .up 15 = none ∧
    constructionOutcome? buyDone j .down 8 = none ∧
    rhythmAt? buyDone j 7 = none ∧ rhythmAt? buyDone j 15 = none ∧
    inConstruction buyDone j .down 8 = false ∧
    firstPoint fromZero j .up 0 = false ∧ inConstruction fromZero j .up 0 = false ∧
    buyDone.recent 8 11 = none ∧ constructionOutcome? buyDone j .up 11 = some .forming ∧
    (buyDone.recent 8 12).isSome ∧ inConstruction buyDone j .up 14 = false := by decide +kernel
def touchPrices := [12,14,12,14,6,8,6,8,1,3,2,4,2,5,3]
def touchDec := (hand? touchPrices 9 0).get (by decide)
theorem strictTouch :
    phaseAt touchDec 14 = some .oscillation ∧ isPseudoThirdBuy touchDec 14 = false ∧
    constructionOutcome? touchDec j .up 14 = some .forming := by decide +kernel
end HandCases
