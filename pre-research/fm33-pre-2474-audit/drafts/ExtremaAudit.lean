import ChanTest.Table2474Lesson79
import ChanTest.Div2474Enum

open FM33.Table2474 Chan.Defs.Base
open FM33.Table2474.Lesson79
open FM33.Table2474.Enum
def auditExtrema : IO Unit := do
  for (label, _, vertices, _) in allCases do
    let pens := pensOfRat (toRatList vertices)
    for (id, rows) in [("4", FM33.Absorb.B.traceB pens 0), ("7", FM33.Combo.traceB81 pens 0)] do
      IO.println s!"判例|{label}|{id}|{rows.length}"
      for row in rows do
        if let some r := inspectRow pens row then
          IO.println s!"段|{label}|{id}|{r.startVertex}|{r.endVertex}|{fmtKind r.endedBy}|{r.startPrice}|{r.endPrice}|{r.actualMin}|{r.actualMax}|{r.reducedHullLo}|{r.reducedHullHi}|{r.startIsActualExt}|{r.endIsActualExt}"
def cornerCheck : IO Unit := do
  for (label, _, v, _) in allCases do
    if label.startsWith "81" then
      let w := v.zipIdx.map (fun (x,j) => if j % 2 == 1 then x+1 else x)
      let p := pensOfRat (toRatList w)
      let orig := pensOfRat (toRatList v)
      let runAll := fun ps => [runC1 ps 0, runC2 ps 0, runC3 ps 0, runC4 ps 0, runC5 ps 0, runC6 ps 0, runC7 ps 0, runC8 ps 0, runC8b ps 0]
      IO.println s!"格角|{label}|{w}|{penSummaryRat p == expectedSummaryRat .up (toRatList w)}|{runAll p == runAll orig}"
#eval auditExtrema
#eval cornerCheck
