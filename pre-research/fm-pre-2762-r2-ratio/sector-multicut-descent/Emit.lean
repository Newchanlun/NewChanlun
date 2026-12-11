import IntTest
open Multi.Fast QSC Chan.Defs.Order
def lst (s : List String) := "[" ++ String.intercalate "," s ++ "]"
def segSrc (s : SegId) := "⟨." ++ (if s.dir==.up then "up" else "down") ++ s!",⟨{s.source.first},{s.source.last},by decide⟩⟩"
def rowSrc (r : TraceRow) := "⟨" ++ segSrc r.segment ++ s!",{r.firstPen},{r.lastPen}," ++
  (match r.endedBy with | none => "none" | some .noGap => "some .noGap" | some .secondFractal => "some .secondFractal") ++ "⟩"
def ctrSrc (r : CenterId) := s!"⟨{r.start},{r.stop}," ++ lst (r.cover.map segSrc) ++ "," ++ lst (r.zSegs.map segSrc) ++ "⟩"
def seenSrc (s : Seen) := "⟨" ++ lst (s.rows.map ctrSrc) ++ "," ++
  (match s.branch with | some .expansionUp => "some .expansionUp" | some .separatedUp => "some .separatedUp" | _ => "none") ++ "⟩"
def main : IO Unit := do
  IO.println "import IntTest\nnamespace Multi.Fast\nopen QSC"
  for (tag,s) in [("E",short),("U",tall)] do
    IO.println <| "def explicit" ++ tag ++ " : Signature := ⟨" ++ lst (s.trace.map rowSrc) ++ ",\n" ++ seenSrc s.full ++ ",\n" ++ seenSrc s.ended ++ "⟩"
  IO.println "end Multi.Fast"
