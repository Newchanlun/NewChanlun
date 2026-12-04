import ChanTest.StabilityEval
import ChanExplore.Minimum
namespace FM33.Study
open FM33.Eval FM33.Stable Chan.Defs.Base Chan.Defs.Alt
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def short : List Int := [4,5,4,6,1,4,3,5,2,5,1,5,0]
def diff8 : List Int := [6,8,4,6,0,8,2,5,0]
def shadow : List Int := [3,7,5,6,5,8,4,6,4,8,2,6,2,8,6,8,3,6,1]

def clockAt (x : List Int) (n : Nat) :=
  let ps := pens x
  (segmentBreakIdx .main .up (ps.take n) (ps.drop n)).map fun (t,r) => (n+t,r)

theorem first_first : clockAt short 3 = some (12,.noGap) ∧
    clockAt short 7 = some (10,.noGap) ∧ loyal short (pens short) = true := by decide
#print axioms first_first

def views (ps : List (Pen Int)) :=
  (fmt (segmentTrace .main ps 0),fmt (segmentTraceByTime .main ps 0),fmt (segmentTrace extreme ps 0))

theorem short_views : views (pens short) =
    ([(0,3,"N"),(3,9,"O")],[(0,7,"N"),(7,5,"O")],[(0,3,"N"),(3,9,"O")]) ∧
    fmt (closed .main ((pens short).take 10)) = [(0,7,"N")] ∧ anyRewrite short = true := by decide
#print axioms short_views

theorem diff8_views : views (pens diff8) =
    ([(0,5,"N"),(5,3,"O")],[(0,5,"N"),(5,3,"O")],[(0,5,"O")]) := by decide
#print axioms diff8_views

theorem shadowed : clockAt shadow 5 = some (10,.noGap) ∧ clockAt shadow 9 = some (18,.noGap) ∧
    clockAt shadow 13 = some (16,.noGap) ∧
    ([5,9,13].all fun n => (eligible .main 0 n (pens shadow)).isSome) = true ∧
    anyRewrite shadow = false := by decide
#print axioms shadowed

def loose : List (Pen Int) := pens [0,5,1,10,3,7] ++ pens [12,5,8,4] ++ pens [10,2]

theorem bare_nine : loose.length = 9 ∧ fmt (closed .main (loose.take 8)) = [(0,5,"N")] ∧
    views loose = ([(0,3,"N")],[(0,5,"N"),(5,3,"O")],[(0,3,"N")]) := by decide
#print axioms bare_nine

theorem bare_not_prefix : ¬ closed .main (loose.take 8) <+: closed .main loose := by decide
#print axioms bare_not_prefix

def bareGates := pens [0,2,1] ++ pens [12,9] ++ pens [8,1] ++ pens [0,5]

theorem two_gates_alone : isExtremeVertex .up (bareGates.take 3) = true ∧
    isExtremeVertex .up bareGates = true ∧
    (bareGates.map fun p => p.stop.pivot.extreme) = [2,1,9,1,5] := by decide
#print axioms two_gates_alone
theorem S5_bare_min :
    IsLeast {n : Nat | ∃ ps : List (Pen Int), ps.length = n ∧
      ∃ k, ¬ closed .main (ps.take k) <+: closed .main ps} 9 := by
  refine ⟨⟨loose,bare_nine.1,8,bare_not_prefix⟩,?_⟩
  rintro _ ⟨ps,rfl,k,h⟩
  exact S5_lower .main ps k h
#print axioms S5_bare_min

theorem S5_line_witness : (pens short).length = 12 ∧ loyal short (pens short) = true ∧
    ¬ closed .main ((pens short).take 10) <+: closed .main (pens short) := by decide
#print axioms S5_line_witness
end FM33.Study
