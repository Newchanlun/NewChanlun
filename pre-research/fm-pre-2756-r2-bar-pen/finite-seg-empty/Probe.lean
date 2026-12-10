import First
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec R2.Wipe
namespace R2.SegProbe
def bit (h:List (Bar F)):Bool:=(segmentTrace .main (parsePens oldPenRule (klineNormalize ⟨.up⟩ h) .preferEarlier) 0).isEmpty
def pts (h:List Nat):List (Bar F):=h.map fun x=>pt (price x)
/-- [] 或价格集的长度 1、2 后缀；每根单价 K 线。 -/
def short : List (List (Bar F)):=
 let a:List Nat:=[0,1,5,9,13,17,18]
 [[]]++(a.map fun x=>pts [x])++a.flatMap (fun x=>a.map (fun y=>pts [x,y]))
def sweeps:List (List (Bar F)):=
 (List.range 4).flatMap fun n=>[[0,1,5,9,5,1],[18,17,13,9,13,17],[0,18],[1,5,13,5]].map fun pat=>pts ((List.replicate (n+1) pat).flatten)
def sig (h:List (Bar F)):= (short++sweeps).map fun t=>bit (h++t)
#eval ((short++sweeps).length,
  let ss:=(List.range 5).map (fun k=>sig (actualBars k).dropLast)
  (ss.map fun x=>x.count true, ss.map (fun x=>ss.map (fun y=>decide (x=y)))))
end R2.SegProbe
