import PointPath
open PointPath TO43
def main : IO Unit := do
  IO.println "beat,lower_point,upper_point,bid_depth"
  for (b,j) in PointPath.stem.zipIdx do
    let q := Frame.quote ⟨j+1,b,{}⟩
    IO.println s!"{j+1},{q.px},{q.px},{q.depth}"
  IO.println s!"{PointPath.stem.length+1},18751,19249,1"
