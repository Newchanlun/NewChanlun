import ChanTest.AbsorbEval

namespace FM33.Lesson81
open Chan.Defs.Base Chan.Defs.Alt
open FM33.Absorb.Eval (rawBars pensOf penData expectedPens)

-- Vertices stay unscaled; interpolation uses exact rationals.
def case1g : List ℚ := [0,3,1,9,6,8,5,7,6,10]
def case2g : List ℚ := [0,3,1,8,5,7,3,6,5,9]

def cases81 : List (String × List ℚ × Nat) :=
  [("1a",[0,3,1,9,6,8,5,8,6,10],1),
   ("1b",[0,3,1,9,6,8,5,8,6,9],1),
   ("1c",[0,3,1,10,6,8,5,8,6,9],1),
   ("1d",[0,3,1,9,6,7,5,8,6,10],1),
   ("1e",[0,3,1,9,6,7,5,8,6,9],1),
   ("1f",[0,3,1,10,6,7,5,8,6,9],1),
   ("1g",case1g,3),
   ("1h",[0,3,1,9,6,8,5,7,6,9],3),
   ("1i",[0,3,1,10,6,8,5,7,6,9],3),
   ("2a",[0,3,1,8,5,7,3,7,5,9],1),
   ("2b",[0,3,1,8,5,7,3,7,5,8],1),
   ("2c",[0,3,1,9,5,7,3,7,5,8],1),
   ("2d",[0,3,1,8,5,6,3,7,5,9],1),
   ("2e",[0,3,1,8,5,6,3,7,5,8],1),
   ("2f",[0,3,1,9,5,6,3,7,5,8],1),
   ("2g",case2g,3),
   ("2h",[0,3,1,8,5,7,3,6,5,8],3),
   ("2i",[0,3,1,9,5,7,3,6,5,8],3)]

def anyThree : SegRuleConfig := { SegRuleConfig.main with breakConfirm := .anyThreePens }
def extreme : SegRuleConfig := { SegRuleConfig.main with pivot := .extremeVertex }

def term : Option SegTermKind → String
  | none => "O"
  | some .noGap => "N"
  | some .secondFractal => "F"

def rows {P : Type _} [LinearOrder P] (ss : List (Segment P)) : List (Nat × Nat × String) :=
  ss.map fun s => (s.firstPen, s.firstPen + 3 + s.more.length, term s.endedBy)

def intended {P : Type _} [LinearOrder P] (ss : List (Segment P)) (n : Nat) : Bool :=
  let endpoints := (rows ss).map fun (start, stop, _) => (start, stop)
  if n = 1 then endpoints == [(0,9)] else endpoints == [(0,3),(3,6),(6,9)]

def baseline : IO Unit := do
  for (label, vs, count) in cases81 do
    let ps := pensOf vs
    let exact := ps.length == 9 && decide (penData ps = expectedPens .up vs)
    IO.println s!"{label} raw={(rawBars vs).length} pens={ps.length} exact={exact}"
    unless exact do
      IO.println s!"  parsed={repr (penData ps)}"
      continue
    for (arm, cfg) in [("main",SegRuleConfig.main),("anyThreePens",anyThree),("extremeVertex",extreme)] do
      let ss := segmentTrace cfg ps 0
      IO.println s!"  {arm}: {ss.length} {repr (rows ss)} match={intended ss count}"

end FM33.Lesson81
