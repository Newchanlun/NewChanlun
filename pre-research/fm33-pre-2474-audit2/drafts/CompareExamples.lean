import ChanTest.ComboExtremaWitness
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
open FM33.Absorb FM33.Combo FM33.Table2474
namespace Audit.Examples
def vals : List (List Int) := [
 [1,2,0,3,1,2,0], [0,4,1,2,0,3,1,2,0], [1,4,1,2,0,3,1,2,0],
 [0,2,1,4,2,3,1,5,0,2,1,3], [4,2,3,1,5,2,3,2,4,1,2,0]]
def showRows (rs : List SegRow) := rs.map fun (i,j,r) =>
  (i,j,match r with | none => "待定" | some .noGap => "无缺口" | some .secondFractal => "第二种")
def run : IO Unit := do
  for xs in vals do
    let ps := FM33.Eval.pens xs
    IO.println s!"{xs} 组合={repr (showRows (runC7 ps))} 主线={repr (showRows (runC1 ps))} 8b={repr (showRows (runC8b ps))}"
end Audit.Examples
#eval Audit.Examples.run
