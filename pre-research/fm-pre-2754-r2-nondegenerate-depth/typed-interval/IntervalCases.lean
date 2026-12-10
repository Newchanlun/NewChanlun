import TypedInterval
import Chan.Proofs.CanonicalTowerExistence

namespace R2.Interval.Cases
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Path
open Chan.Proofs.CanonicalTower
set_option maxRecDepth 32000
set_option maxHeartbeats 1000000

def saw := prices [2,0,2,0,4,1,5,3,5,3]
def market (v : Bool) := prices [12,10,12,10,12,10,12,10,12,10,if v then 17 else 16,11,15,
  12,20,18,22,17,20,17,20,17,20,17,20,17,20]

structure Seen where
  a : Nat
  b : Nat
  windows : List (Nat × Nat)
  tag : Option TrendKind
  deriving DecidableEq

def read {P : Type _} [LinearOrder P] (xs : List (Seg P)) (a b : Nat) (k : TrendKind) : Option Seen :=
  (search xs a b k).map fun f => ⟨f.first,f.stop,f.centers.map fun z => (z.start,z.stop),classifyTrend f⟩

def verdicts {P : Type _} [LinearOrder P] (xs : List (Seg P)) (a b : Nat) :=
  [TrendKind.uptrend,.downtrend,.consolidation].map fun k => (search xs a b k).isSome

/-- 从原自然数报价到有理数报价 (2S+1)/3，是严格保序映射而非换一批手填段。 -/
def quote : OrderEmb Nat ℚ := .strict (fun x => ((2:ℚ)*x+1)/3) (by
  intro x y h
  change ((2:ℚ)*x+1)/3 < ((2:ℚ)*y+1)/3
  have h' : (x:ℚ) < (y:ℚ) := by exact_mod_cast h
  exact div_lt_div_of_pos_right (add_lt_add_left (mul_lt_mul_of_pos_left h' (by decide)) 1) (by decide))

theorem qVerdicts : verdicts ((market false).map (Seg.mapEmb quote)) 9 17 = [true,false,false] ∧
    verdicts ((market true).map (Seg.mapEmb quote)) 9 17 = [false,false,false] := by decide +kernel

theorem witnesses : verdicts saw 0 9 = [true,false,false] ∧ verdicts (market false) 9 17 = [true,false,false] ∧
    verdicts (market true) 9 17 = [false,false,false] := by decide +kernel

theorem concreteBooks :
    read saw 0 9 .uptrend = some ⟨0,9,[(0,4),(6,9)],some .uptrend⟩ ∧
    read (market false) 9 17 .uptrend = some ⟨9,17,[(9,12),(14,17)],some .uptrend⟩ ∧
    read ((market false).map dualSeg) 9 17 .downtrend = some ⟨9,17,[(9,12),(14,17)],some .downtrend⟩ := by
  decide +kernel

theorem noType : ¬∃ f : Finished (market true), f.first = 9 ∧ f.stop = 17 ∧ (classifyTrend f).isSome := by
  rintro ⟨f,ha,hb,h⟩
  obtain ⟨k,hk⟩ := Option.isSome_iff_exists.mp h
  have gate := (search_iff (market true) 9 17 k).2 ⟨f,ha,hb,hk⟩
  have all := witnesses.2.2
  cases k <;> simp [verdicts] at all <;> simp_all

/-- 八段一次最多容两枢；这里核对从源到宿的所有上涨双枢选择。 -/
def choices (v : Bool) := Id.run do
  let xs := market v
  let vs := vertices xs 9 17
  return vs.flatMap fun z => vs.filterMap fun w =>
    if quiet xs 9 z.start && edge xs .uptrend z w && quiet xs w.stop 17 then
      some ((z.start,z.stop),(w.start,w.stop)) else none

def coords (v : Bool) := (vertices (market v) 9 17).map fun z => (z.start,z.stop)

theorem sameWindows_fourToZero :
    coords false = [(9,12),(9,13),(9,14),(10,13),(10,14),(11,14),(13,16),(13,17),(14,17)] ∧
    coords true = coords false ∧
    choices false = [((9,12),(14,17)),((9,13),(14,17)),((10,13),(14,17)),((10,14),(14,17))] ∧
    choices true = [] := by decide +kernel

#print axioms sameWindows_fourToZero
#print axioms fixedBook_iff
#print axioms search_none_iff
#print axioms R2.Interval.search_iff
#print axioms R2.Interval.search_sound
#print axioms concreteBooks
#print axioms qVerdicts
#print axioms noType

end R2.Interval.Cases
