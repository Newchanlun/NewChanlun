import Bound92
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Center Chan.Defs.Order Chan.Defs.Path Chan.Defs.Limits
open Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws ChanLab.Tower
open R2.CanonDeep R2.StreamDepth R2.Nested R2.ND R2.Delayed R2.Whole R2.WholeDeep R2.LivePair
open R2.Directional R2.Interval R2.AllDepth
namespace R2.Bounded
set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
namespace Probe
open Case92
def label : Option TrendKind → String | some .uptrend=>"涨" | some .downtrend=>"跌" | some .consolidation=>"盘整" | none=>"无"
def info {xs:List (Seg ℚ)} (f:Finished xs) := (f.first,f.stop,label (classifyTrend f),f.centers.map Center.start)
def scan (m:Nat) :=
 let s:=st upper m 21
 let ms:=R2.Whole.marks rule 1 s.items
 let bank:=netBank s.items ms
 let ans:=result 1 s
 let pairs : Option (List Bool) :=do
   let bs←bank;let (_,ps)←ans
   (List.range (m/21)).mapM fun i=>do
     let l : Finished s.items ←bs[2*i]?;let r : Finished s.items ←bs[2*i+1]?;let g : Finished s.items ←ps[i]?
     return decide (g.centers=l.centers++r.centers)
 (m, ms,bank.map (List.map info),ans.map (fun p=>(p.1,p.2.map info)),publishAt s 1 (ms.length-3),pairs)
-- 在已证等于当拍实收段列的 stage 上，直接执行各原函数。
#eval [20,21,30,31,41,42,51,52].map scan
/-- 从空状态连续消费二层实收的 52 个事件。保留所列拍的完整档案和末次实返上送 stage 的原段界。 -/
def secondReplay :=
 let select:List Nat:=[20,21,30,31,41,42,51,52]
 ((events upper 52 21).zipIdx.foldl (fun z ev=>
   let state:=push 1 z.1 ev.1
   let m:=ev.2+1
   let trace:=if m∈select then z.2++[(m,state.saved,state.next.getLast?.join.map Stage.raw)] else z.2
   (state,trace)) (R2.AllDepth.empty,([] : List (Nat × Table × Option (List Nat))))).2
#eval secondReplay
-- 端到端有限报价入口（仅此处不是代入计数等式）。
#eval readHistory (prefixOf two.tape 32) 0
#eval readHistory (prefixOf two.tape 33) 0
-- 算术读数：System.actual 已证等于有限入口。
#eval [1,33,443,453,662,663,883,894,1103,1104,1545].map (fun q=>(q,R2.AllDepth.count q 1,R2.AllDepth.count q 2))
#eval let ps:=prefixOf two.tape 882
      (ps.eraseDups.length,ps.foldl min 1000,ps.foldl max 0,two.tape 0,two.tape 882)
end Probe
end R2.Bounded
