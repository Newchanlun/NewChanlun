import Chan.Defs.Base.Pen
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
namespace EqualR1
def bs : List (MergedBar Int) :=
  (([1,0,48,47,46,45,8,9,10,11,40,39,38,37,0,17,18,19,32,31] : List Int).zipIdx).map
    fun (v,i) => MergedBar.singleton ⟨v,v+3,by omega⟩ i
def fs := scanLocalFractals bs
#eval fs.map fun f => (f.center,f.extreme)
#eval fs.flatMap fun x => fs.filterMap fun y =>
  if decide (ValidPenPair oldPenRule bs x y) then some (x.center,y.center) else none
#eval (parsePens oldPenRule bs .preferEarlier).map fun p => (p.start.pivot.center,p.stop.pivot.center)
end EqualR1
