import NestInput
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level
open R2.WholeDeep R2.CanonDeep R2.StreamDepth R2.Nested
namespace R2.FinitePair.Case92
def motif :List Nat:=[0,1,0,1,0,2,1,3,2,4,3,9,6,7,5,6,4,9,8,11,10,11]
def ladder : List Nat:=[0,11,22,33,44,45,56,67,68,79,80,91]
def coarse : List Nat:=motif.map (fun j=>ladder[j]!)
/-- 整数精确注入，而非把某个有理数舍入。端点映到全宽，内部秩保持原整数。 -/
def portion (a b j:Nat):Nat:=
 if j=11 then b else if a<b then a+j else a-j
def qs:List Nat:=[0]++(coarse.zip coarse.tail).flatMap (fun (a,b)=>motif.tail.map (portion a b))++[90]
def history:List ℚ:=qs.map (fun q=>(100+q:Nat))
end R2.FinitePair.Case92
