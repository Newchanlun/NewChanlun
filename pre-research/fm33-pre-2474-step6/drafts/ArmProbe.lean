import Chan.Defs.Base.Segment

namespace Step6.ArmProbe
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order

def point (x : Int) (n : Nat) : MergedBar Int := .singleton ⟨x, x, le_rfl⟩ n

def vertex (d : Dir) (x : Int) (i : Nat) : LocalFractal Int :=
  match d with
  | .up => ⟨i, point (x+1) i, point x (i+1), point (x+1) (i+2), .bottom, by
      simp [point, MergedBar.singleton, classifyTriple, Bar.strictUp, Bar.strictDown]
      split_ifs <;> first | rfl | omega⟩
  | .down => ⟨i, point (x-1) i, point x (i+1), point (x-1) (i+2), .top, by
      simp [point, MergedBar.singleton, classifyTriple, Bar.strictUp, Bar.strictDown]
      split_ifs <;> first | rfl | omega⟩

def vertices (d : Dir) (i : Nat) : List Int → List (LocalFractal Int)
  | [] => []
  | x :: xs => vertex d x i :: vertices d.flip (i+4) xs

def fromDir (d : Dir) (xs : List Int) : List (Pen Int) :=
  match vertices d 0 xs with
  | [] => []
  | a :: as => connectPivots ⟨a, none, by simp⟩ as

def pens (xs : List Int) : List (Pen Int) :=
  fromDir (if xs[0]! < xs[1]! then .up else .down) xs

def configs : List (String × SegRuleConfig) :=
  [("main", .main),
   ("thirdPen+extreme", ⟨.thirdPenBreaksFirst, .extremeVertex⟩),
   ("anyThree+eachTurn", ⟨.anyThreePens, .eachTurningPoint⟩),
   ("anyThree+extreme", ⟨.anyThreePens, .extremeVertex⟩)]

def fmtK : Option SegTermKind → String
  | none => "O"
  | some .noGap => "N"
  | some .secondFractal => "F"

def summary (c : SegRuleConfig) (vs : List Int) : List (Nat × Nat × String) :=
  (segmentTrace c (pens vs) 0).map fun s => (s.firstPen, s.firstPen + 3 + s.more.length, fmtK s.endedBy)

def pCases : List (String × List Int) :=
  [("tie6",      [0, 1, 0, 2, 1, 2, 0]),
   ("gap8",      [0, 1, 0, 2, 0, 2, 1, 2, 0]),
   ("confirm9",  [0, 1, 0, 2, 1, 2, 0, 1, 0, 2]),
   ("second9",   [0, 1, 0, 3, 2, 3, 0, 2, 1, 4]),
   ("sweep11",   [0, 1, 0, 2, 1, 2, 0, 1, 0, 1, 0, 2]),
   ("mainRw12",  [0, 7, 6, 8, 2, 4, 3, 8, 4, 8, 3, 8, 0]),
   ("time13",    [2, 4, 2, 8, 6, 7, 4, 8, 3, 6, 1, 5, 4, 6])]

def main : IO Unit := do
  for (cname, vs) in pCases do
    IO.println s!"CASE {cname} v={vs}"
    for (aname, cfg) in configs do
      IO.println s!"  {aname}: {summary cfg vs}"

end Step6.ArmProbe

def main : IO Unit := Step6.ArmProbe.main
