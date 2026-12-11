import LedgerChoice
import RawCoordinates
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Level Chan.Exec
namespace R2.TopCase
def ledgerSide (on:Bool):=bookThird? (cfg rS) (big.take 790) 1 (certifyWindow on rS 1 0 7) 0 .down 7
/- 小型回归消费者；按同一个公开入口从原 K 线运行，对照逐项预期，不重跑正式数据表。 -/
#eval show IO Unit from do
 let h:=big.take 790
 unless small.length==169 && read rC small 0 0 4 3==smallTicket && read rS small 0 0 4 3==smallTicket do throw (IO.userError "底层正式向下事件或来源不合")
 unless caseUpper 760==upperTicket false && caseUpper 790==upperTicket true do throw (IO.userError "第1层回试到达前后不合")
 unless read rC h 1 0 7 7==badWindow && read rC small 2 0 3 3==missing do throw (IO.userError "缺窗和缺层混淆")
 unless endpoint rS h 1 7==some (6500,3800,616,700) && endpoint rS h 1 8==some (3800,5500,700,784) && rawPair h 616 700==(some 6500,some 3800) && rawPair h 700 784==(some 3800,some 5500) do throw (IO.userError "粗段端点/原 K 坐标不合")
 unless (traceBase rS h).cuts==[[0,3,6,9,12,15,18,21,24,27]] && (traceBase rC h).cuts==[[0,8,17,26]] do throw (IO.userError "两规则真实行表不合")
 unless wipeSummary BarTower.old==(343,10,[[0,9]],2) && wipeSummary (BarTower.old++[BarTower.extra])==(344,0,[],1) do throw (IO.userError "追加第344根的回写未传播")
 unless ledgerSide false==some none && ledgerSide true==some (some true) do throw (IO.userError "账本选择分离失败")
 IO.println "790 根同一行情，同一 rS 实际塔顶：[0,7) 几何事件为真；空枢账给 some none，选此窗的合法枢账给 some (some true)。"
 IO.println "从原 K 线开始的两个规则、底层与上层、闭来源、760/790 及343/344、两本合法账：全部通过。"
end R2.TopCase
