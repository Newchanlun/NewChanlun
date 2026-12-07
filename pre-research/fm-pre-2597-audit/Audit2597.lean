import Research2597.CasesAndWitnesses

namespace Audit2597
open Research2597
open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Signal Chan.Defs.Level
open Chan.Proofs.DirectionReadersDefs Chan.Proofs.DirectionReadersStructure
open ChanTest.Fm2556SmallToBigWitnesses

/-- 只承诺给定的段、观察起点与空枢账，不声称来自规范塔。 -/
def blank (xs : List (Seg ℚ)) (n start : Nat) (hs : start ≤ xs.length) : Decomposition ℚ where
  depth := n
  rule := ruleS
  steps := xs
  marks := [0]
  closingDir? := fun i => xs[i]?.map Seg.dir
  closingAtBase := fun _ _ => rfl
  ledger := {
    validMarks := by simp
    price := fun i => DirectedEndpoints.fromSeg xs[i.val]
    legal := by simp
    completed := []
    aligned := rfl
    centers := []
    chronological := by simp
    actual := by simp
    respectsCuts := by simp
    accounts := by simp
    origin := start
    originBounded := hs }

/-- 以指定操作层、观察起点处第一段的实际起价为锚，不必看到起点前的段。
    同向指离开方向与候选方向相同。不破用实际末价，平价放行。 -/
def fromLeave (level : Nat) (d : Decomposition ℚ) (side : Dir) (cut : Nat) : Bool :=
  if d.depth != level || cut != d.origin + 2 || phaseAt d cut != some .transition then false
  else match d.steps[cut-2]?, d.steps[cut-1]? with
    | some a, some b => a.dir == side && b.dir == side.flip && !ahead side.flip b.exit a.entry
    | _, _ => false

def gTwo := blank [gReb,gTest] 0 0 (by decide)
theorem startTwo :
    fromLeave 0 gTwo .down 2 = true ∧ fromLeave 1 gTwo .down 2 = false ∧
    secondStrengthCore cfgC5a gTwo alwaysFalseJudge alwaysFalseConsol none .down 2 = none ∧
    secondStrengthCore cfgC6 gTwo alwaysFalseJudge alwaysFalseConsol none .down 2 = none := by decide +kernel

theorem allWith_needPrior (cfg : SecondConfig) (d : Decomposition ℚ)
    (j : StrengthJudge ℚ) (c : RetestConsolJudge ℚ) (s : Option (SubFirstCtx ℚ))
    (x : Option DynamicsCtx) (side : Dir) (k : Nat) (hk : k < 3) :
    secondStrengthWith cfg d j c s x side k = none := by simp [secondStrengthWith,hk]

/-- 两个观察视图：把前一切点已发生的三类或震荡事件作为锚，再检查同向离开与回试。
    同层、同起始段前缀。反向三类是竞争读法，不由买卖镜像自动推出。 -/
inductive Event where | thirdSame | thirdOpposite | oscill
def fromEvent (tag : Event) (level : Nat) (old now : Decomposition ℚ)
    (side : Dir) (cut : Nat) : Bool :=
  let j := cut - 2
  fromLeave level now side cut && decide (old.depth = level ∧
    old.steps.take j = now.steps.take j) &&
    match tag with
    | .thirdSame => thirdPoint old side j
    | .thirdOpposite => thirdPoint old side.flip j
    | .oscill => oscillationPoint old side j

def nextUp := mkSegQ .up 16 21 16 21 17 18 (by decide) (by decide) (by decide) (by decide)
def nextDown := mkSegQ .down 18 21 21 18 18 19 (by decide) (by decide) (by decide) (by decide)
def nextSellA := mkSegQ .down 12 16 16 12 17 18 (by decide) (by decide) (by decide) (by decide)
def nextSellB := mkSegQ .up 12 15 12 15 18 19 (by decide) (by decide) (by decide) (by decide)
def afterThird := blank (dT6OldSteps ++ [nextUp,nextDown]) 1 10 (by decide)
def afterThirdRev := blank (dT6OldSteps ++ [nextSellA,nextSellB]) 1 10 (by decide)
def afterOsc := blank (oSteps ++ [
  mkSegQ .up 10 13 10 13 6 7 (by decide) (by decide) (by decide) (by decide),
  mkSegQ .down 11 13 13 11 7 8 (by decide) (by decide) (by decide) (by decide)]) 1 6 (by decide)
theorem independentAnchors :
    fromEvent .thirdSame 1 dT6OldWithExt afterThird .up 12 = true ∧
    fromEvent .oscill 1 dT6OldWithExt afterThird .up 12 = false ∧
    fromEvent .thirdOpposite 1 dT6OldWithExt afterThirdRev .down 12 = true ∧
    fromEvent .oscill 1 dT4 afterOsc .up 8 = true ∧
    fromEvent .thirdSame 1 dT4 afterOsc .up 8 = false := by decide +kernel

/-- 同一候选侧，收笔端与后一段起点可因不共端而不同。 -/
def gapReb := mkSegQ .down 12 16 16 12 1 2 (by decide) (by decide) (by decide) (by decide)
def gapD := blank [gPrev,gapReb,gTest] 0 1 (by decide)
theorem gapAnchorChoice :
    fromLeave 0 gapD .down 3 = false ∧
    secondStrengthCore cfgC5a gapD alwaysFalseJudge alwaysFalseConsol none .down 3 = some .intermediate := by decide +kernel

def justOrigin (d : Decomposition ℚ) (k : Nat) (h : k ≤ d.steps.length) : Decomposition ℚ :=
  {d with ledger := {d.ledger with origin := k, originBounded := h}}
theorem originIsNotEnough :
    thirdPoint (justOrigin dT6New 0 (by decide)) .up 10 = false ∧
    thirdPoint dT6OldWithExt .up 10 = true ∧
    dT6New.steps = dT6OldWithExt.steps := by decide +kernel

def foreignRule :=
  secondStrengthWith cfgC1a dSL1Big alwaysFalseJudge alwaysFalseConsol none (some dynCtxT1aExt) .up 10
theorem hdynMatters :
    foreignRule = some .intermediate ∧
    secondStrengthWith cfgC1b dSL1Big alwaysFalseJudge alwaysFalseConsol none
      (some dynCtxT1aExt) .up 10 = some .intermediate := by decide +kernel

theorem localNotAtOrigin :
    let d := justOrigin dT7 0 (by decide)
    d.origin ≠ 3-2 ∧
    secondStrengthCore cfgC5a d alwaysFalseJudge alwaysFalseConsol none .down 3 = some .intermediate := by decide +kernel

theorem firstTrueWeak :
    let j : StrengthJudge ℚ := fun _ _ _ _ => true
    firstPoint dT5 j .up 8 = true ∧ secondStrength? dT5 j .up 10 = some .weak ∧
    secondStrengthCore cfgC5a dT5 j (realConsolRetestJudge recipe2597 .strict hT5) none .up 10 = none ∧
    secondStrengthCore cfgC4a dT5 j alwaysFalseConsol none .up 10 = none := by decide +kernel

def seamBad (d : Decomposition ℚ) : Bool :=
  decide (3 < d.steps.length) && decide (readClose d 2 ≠ (readOpen d 3).map Dir.flip)
theorem badSeams :
    [dT1a,dT1b,dT2,dT3,dT4,dT5,dT6New,dT6OldWithExt,dSL1Big,
     mkRuleReachD1 noCapRule].all seamBad = true := by decide +kernel

theorem cannotExtract {r : BlockRule.{0}} {base : AltSeq ℚ}
    (t : LevelTower r .firstSegment base) (n : Nat) (cert) (d : Decomposition ℚ)
    (bad : seamBad d = true) :
    Decomposition.ofTowerStage? t (n+1) cert ≠ some d := by
  intro h
  simp [seamBad] at bad
  exact bad.2 (tower_seam_alternates t n cert d h (i := 2) bad.1)

set_option pp.universes true in
#check @secondStrength?
set_option pp.universes true in
#check @isSecondBuy
set_option pp.universes true in
#check @isSecondSell
set_option pp.universes true in
#check @firstPoint
set_option pp.universes true in
#check @thirdPoint
set_option pp.universes true in
#check @oscillationPoint
#print axioms cannotExtract
#print axioms badSeams
#print axioms startTwo
#print axioms allWith_needPrior
#print axioms independentAnchors
#print axioms gapAnchorChoice
#print axioms hdynMatters
#print axioms firstTrueWeak
#print axioms originIsNotEnough
#print axioms localNotAtOrigin
end Audit2597
