import Refitted
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Proofs.CanonicalTower
open R2.Whole R2.WholeDeep.Refit
/-- 实跑冻住的整区间换账解图器，输出块坐标及类型编码（1涨、-1跌、0盘、2无）。 -/
def showKind : Option TrendKind → Int
  | some .uptrend => 1
  | some .downtrend => -1
  | some .consolidation => 0
  | none => 2
#eval (decompose (bookOracle s.items ms none) 8).map fun (ids,fs)=>
   (ids,fs.map fun (f:Finished s.items)=>(f.first,f.stop,showKind (classifyTrend f)))
