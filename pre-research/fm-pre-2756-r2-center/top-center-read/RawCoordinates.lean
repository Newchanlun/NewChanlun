import RealTickets
import WipeInput
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Order Chan.Defs.Path Chan.Exec
namespace R2.TopCase
def missing:Ticket:=⟨1,[],false,[],[],none,none⟩
def badWindow:Ticket:=⟨2,[],false,[],[],none,none⟩
def traceBase (r:BlockRule.{0}) (h:List (Bar Int)):=(execMachine (cfg r)).eval h
def endpoint (r:BlockRule.{0}) (h:List (Bar Int)) (d k:Nat):=
 (((execStage (cfg r) h d).join.bind fun (s,_)=>s.items[k]?).map fun x=>(x.entry,x.exit,spanCode x.source))
def rawPair (h:List (Bar Int)) (i j:Nat):=(h[i]?.map Bar.lo,h[j]?.map Bar.lo)
def caseUpper (n:Nat):=read rS (big.take n) 1 0 7 7
def wipeSummary (h:List (Bar Int)):=let snap:=traceBase rC h
 (h.length,snap.base.items.length,snap.cuts,(read rC h 1 0 3 3).status)
#eval (wipeSummary BarTower.old,wipeSummary (BarTower.old++[BarTower.extra]))
#eval (endpoint rS (big.take 790) 1 7,endpoint rS (big.take 790) 1 8, rawPair big 616 700,rawPair big 700 784)
#eval (small.length,read rC small 0 0 4 3)
#eval (caseUpper 760,caseUpper 790)
#eval (read rC (big.take 790) 1 0 7 7, (traceBase rS (big.take 790)).cuts,(traceBase rC (big.take 790)).cuts)
end R2.TopCase
