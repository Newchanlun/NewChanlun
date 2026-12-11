import Cross
import Edge
import ChanLab.Proved.Tower.StructuralStopLoss
namespace BrokenExample
open Cross Causal Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Order ChanLab.Tower
def t (v : Q) := feed initial [v,5,16,12,15]
def tail : List Q := [12,15,10,15]
def ticks (t0 : Tape) (p : List Q) := (List.range (p.length+1)).map (fun n => feed t0 (p.take n))
def read (t : Tape) := do
  let s ← alt? t
  let xs := s.items
  let n := xs.length
  let z ← Center.window? xs 0 6
  let next : Option (Center Q) := (firstSeedFrom xs 6).bind fun a => Center.window? xs a n
  return (n,z.zZone.hull.hi,(next.map fun (a : Center Q) => (a.core.lo,a.core.hi,a.zZone.hull.lo)), earlyTimingPullback xs 0 n,blockExtWithin 9 xs,rule.rank 0 xs [] 0 6,rule.confirmed 0 xs [] 0 6,confirmedRow rule 0 xs)
/-- 固定成熟起步后先完整发两块，再从源拍 18 作另一个真实未发块。 -/
def u (v : Q) := feed initial ((List.range 15).map (fun i => if i%2=0 then 8 else 4) ++
    [4,v,6,13,6,12,6,16,12,15])
def tail2 : List Q := [12,15]

structure Geom where
  clock : Nat
  lower : Causal.State Q
  oldBook : List Block
  pieces : Nat
  seed : Nat
  brokenAt : Nat
  run : Nat
  core : Q × Q
  band : Q × Q
  candidate : Option Nat
  confirmed : Bool
  fullBody : Block
  post : List Piece
  boundOK : Bool
  deriving DecidableEq

def visible (i b : Nat) (t : Tape) : Option Geom := do
  let l ← book t
  let xs := (← alt? t).items
  let s ← firstSeedFrom xs i
  let z ← Center.window? xs s b
  return ⟨t.clock,pack t.corners,l,xs.length,s,b,extRun xs s,(z.core.lo,z.core.hi),
    (z.zone.hull.lo,z.zone.hull.hi),rule.rank 0 xs [] i b,rule.confirmed 0 xs [] i b,
    block (i,xs.length) (← BlockRule.coarsen xs i xs.length .firstSegment),t.closed.drop b,
    blockExtWithin 9 (xs.drop i)⟩

def zzBounds (i b : Nat) (t : Tape) := do
  let xs := (← alt? t).items
  let z ← Center.window? xs i b
  return (z.zZone.hull.lo,z.zZone.hull.hi)

def diagnostics (i : Nat) (t : Tape) := do
  let xs := (← alt? t).items
  let m := xs.length
  return (m,earlyTimingPullback xs i m,blockExtWithin 9 (xs.extract i m),
    extRun (xs.extract i m) 1,rule.rank 0 xs [] i m,rule.confirmed 0 xs [] i m,confirmedRow rule 0 xs)

def deltaWord (t : Tape) : List Q → List (Option (List Block))
  | [] => []
  | q::qs => let next := push t q; delta t next :: deltaWord next qs

def block9 : Block := ⟨0,9,false,0,9,4,16,8,12⟩
def block11 : Block := ⟨0,11,false,0,11,4,16,8,10⟩
def block29 : Block := ⟨18,29,false,18,29,4,16,8,12⟩
set_option maxRecDepth 120000
set_option maxHeartbeats 8000000

def old_z_pair : Bool := decide (
    visible 0 6 (t 12) = visible 0 6 (t 10) ∧ (visible 0 6 (t 12)).isSome = true ∧
    zzBounds 0 6 (t 12) = some (4,12) ∧ zzBounds 0 6 (t 10) = some (4,10) ∧
    deltaWord (t 12) tail = [some [],some [block9],some [],some []] ∧
    deltaWord (t 10) tail = [some [],some [],some [],some [block11]])
#guard old_z_pair

def budget_pair : Bool := decide (
    visible 18 26 (u 12) = visible 18 26 (u 10) ∧ (visible 18 26 (u 10)).isSome = true ∧
    zzBounds 18 26 (u 12) = some (4,13) ∧ zzBounds 18 26 (u 10) = some (4,13) ∧
    deltaWord (u 12) tail2 = [some [],some []] ∧
    deltaWord (u 10) tail2 = [some [],some [block29]])
#guard budget_pair

def budget_difference : Bool :=
    diagnostics 18 (feed (u 12) tail2) == some (29,true,false,10,none,false,[9,18]) &&
    diagnostics 18 (feed (u 10) tail2) == some (29,true,true,7,some 2,true,[9,18,29])
#guard budget_difference

theorem lower_common (qs : List Q) :
    rawObs (t 12).clock (t 12).corners qs = rawObs (t 10).clock (t 10).corners qs ∧
    rawObs (u 12).clock (u 12).corners qs = rawObs (u 10).clock (u 10).corners qs := by
  simp only [← packed_obs]
  constructor <;> rfl

#eval ((ticks (t 10) tail).map read)
#eval ((ticks (t 12) tail).map read)
#eval (diagnostics 18 (feed (u 12) tail2),diagnostics 18 (feed (u 10) tail2))

def consume (i b : Nat) (t : Tape) := do
  let xs := (← alt? t).items
  let s ← firstSeedFrom xs i
  let z ← Center.window? xs s b
  let v ← xs[b]?
  return AfterBreak.firstCut (AfterBreak.startEdge i b (decide (s+4 ≤ b)) (AfterBreak.edgeOf z v)
    (AfterBreak.bank (xs.extract i b))) (xs.drop b)
#guard (ticks (t 12) tail).map (consume 0 6) == [some none,some none,some (some (0,9)),some (some (0,9)),some (some (0,9))]
#guard (ticks (t 10) tail).map (consume 0 6) == [some none,some none,some none,some none,some (some (0,11))]
#guard consume 18 26 (feed (u 12) tail2) == some none
#guard consume 18 26 (feed (u 10) tail2) == some (some (18,29))
def oldReturn := do
  let xs := (← alt? (feed (u 12) (tail2++[8,15]))).items
  let old ← Center.window? xs 18 26
  let back ← xs.getLast?
  return (decide (old.extendsWith back),(Center.window? xs 18 xs.length).isSome,confirmedRow rule 0 xs)
#guard oldReturn == some (true,false,[9,18])
def admissible (t : Tape) := (alt? t).any fun a =>
  a.items.all (fun s => decide (0 < s.range.lo ∧ s.range.lo < s.range.hi)) &&
  (a.items.zip a.items.tail).all (fun p => decide (p.1.exit = p.2.entry ∧
    p.1.source.last = p.2.source.first ∧ p.1.zigEnd = p.2.zigStart))
#guard [feed (t 10) tail,feed (t 12) tail,feed (u 12) (tail2++[8,15]),feed (u 10) tail2].all admissible
#eval (old_z_pair,budget_pair,budget_difference,oldReturn)
#print axioms AfterBreak.edge_native
#print axioms AfterBreak.no_rejoin
#print axioms AfterBreak.ordinary_not_published
#print axioms AfterBreak.Budget.budget_native
#print axioms lower_common

end BrokenExample
