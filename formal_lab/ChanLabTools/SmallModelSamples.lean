module

public import ChanLabTools.SmallModel

@[expose] public section

namespace ChanLabTools.SmallModelSamples

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open ChanLabTools.SmallModel

/-- 待证说法：每个三段窗口都有公共交。 -/
def allTriplesOverlap (xs : Segs) : Bool :=
  (List.range (xs.length - 2)).all (tripleOverlap xs)

/-- 待证说法：每个成核三段窗口都有非退化的核。 -/
def coreAlwaysStrict (xs : Segs) : Bool :=
  (List.range (xs.length - 2)).all fun i =>
    match Center.window? xs i (i+3) with
    | none => true
    | some z => decide (z.core.lo < z.core.hi)

/-- 待证说法：只要有成核，首窗一定成核。 -/
def firstSeedAlwaysZero (xs : Segs) : Bool :=
  match firstSeedFrom xs 0 with
  | none => true
  | some i => i == 0

/-- 对读 Chan.Proofs.AltBasics.zigzag_triple_overlaps_iff。 -/
def tripleCriterion (xs : Segs) : Bool :=
  (List.range (xs.length - 2)).all fun i =>
    tripleOverlap xs i == withTriple xs i (fun a _ c => decide (overlaps a.range c.range))

/-- 对读 Chan.Proofs.InterfaceLaws.canSeedCenter_of_window3。 -/
def windowSeeds (xs : Segs) : Bool :=
  (List.range xs.length).all fun i =>
    !(Center.window? xs i (i+3)).isSome || CanSeedCenter xs i

/-- 对读 Chan.Proofs.OrderIntervals.overlaps_iff_not_gap。 -/
def overlapNotGap (xs : Segs) : Bool :=
  (List.range (xs.length - 2)).all fun i =>
    withTriple xs i fun a _ c =>
      decide (overlaps a.range c.range) == !(decide (gapUp a.range c.range ∨ gapDown a.range c.range))

def coreLow (xs : Segs) : Option Nat :=
  (Center.window? xs 0 3).map (fun z => z.core.lo)

def hullLow (xs : Segs) : Option Nat :=
  (Center.window? xs 0 3).map (fun z => z.zone.hull.lo)

def coreLowAgain (xs : Segs) : Option Nat :=
  (Center.window? xs 0 3).map (fun z => z.core.lo)

/-- #2476 校准：每个九段同核窗口的中组是否成核。 -/
def nineMiddle (xs : Segs) : Bool :=
  (List.range (xs.length - 8)).all fun i =>
    !(Center.window? xs i (i+9)).isSome || CanSeedCenter xs (i+3)

/-- #2476 校准：每个九段同核窗口的末组是否成核。 -/
def nineLast (xs : Segs) : Bool :=
  (List.range (xs.length - 8)).all fun i =>
    !(Center.window? xs i (i+9)).isSome || CanSeedCenter xs (i+6)

end ChanLabTools.SmallModelSamples
