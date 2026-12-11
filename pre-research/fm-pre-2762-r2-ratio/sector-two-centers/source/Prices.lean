import TwoCenters
open SectorTwoCenters
def main : IO Unit := do
  IO.println "行情\t原K拍\tP\tQ\tB"
  for (label,w) in ([("甲",World.a),("乙",World.b),("丙",World.c)] : List (String × World)) do
    for (((p,q),b),t) in ((((P w).zip (Q w)).zip (B w)).zipIdx) do
      IO.println s!"{label}\t{t}\t{p}\t{q}\t{b}"
