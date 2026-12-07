import Fixtures
open W ChanTest.RhythmWitnesses Chan.Defs.Signal
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

def cross (dual : Bool) : Decomposition Nat :=
  (two? (priceList false true dual) 0 1).get
    (by cases dual <;> decide)

example :
    hits (cross false) j = [(8,.up),(19,.down)] ∧
    oldAt (cross false) j 8 .up 19 = some .forming ∧
    F.rhythmTimeline? (cross false) j 18 = some .bottom ∧
    F.rhythmTimeline? (cross false) j 19 = some .top ∧
    F.rhythmTimeline? (cross true) j 18 = some .top ∧
    F.rhythmTimeline? (cross true) j 19 = some .bottom := by decide +kernel

def spaced := (two? (priceList false false false) 0 1).get (by decide)
example :
    hits spaced j = [(8,.up),(19,.down)] ∧
    oldAt spaced j 8 .up 14 = some .completed ∧
    F.rhythmAnchor? spaced j 18 = some 8 ∧
    F.rhythmTimeline? spaced j 18 = some .middle ∧
    F.rhythmTimeline? spaced j 19 = some .top := by decide +kernel

def sideByPrice : StrengthJudge Nat := fun d _ _ _ =>
  (d.prices? 0).any fun ab => decide (ab.1 < 20)
def dualFail := (hand? (failPrices.map (64-·)) 8 0).get (by decide)
example :
    F.rhythmTimeline? buyFail sideByPrice 8 = some .bottom ∧
    F.rhythmTimeline? dualFail sideByPrice 8 = none := by decide +kernel

def lookAhead : StrengthJudge Nat := fun d _ _ _ =>
  (d.prices? 13).any fun ab => decide (ab.2 = 24)
example :
    (cross false).steps.take 8 = spaced.steps.take 8 ∧
    F.rhythmTimeline? (cross false) lookAhead 8 = some .bottom ∧
    F.rhythmTimeline? spaced lookAhead 8 = none := by decide +kernel
