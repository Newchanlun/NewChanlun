import LockedRead
namespace R2.TopCase
open Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Order Chan.Defs.Level Chan.Exec
set_option maxHeartbeats 6000000
set_option maxRecDepth 60000
def smallTicket:Ticket:=⟨3,[800,800,300,1800],true,[0,1,2,3,4],[(4,48),(48,84),(84,96),(96,132)],some (96,132),some (132,144)⟩
def upperTicket (completion:Bool):Ticket:=⟨3,[10400,14400,3000,18000],completion,[0,3,6,9,12,15,18,21],
 [(4,112),(112,196),(196,280),(280,364),(364,448),(448,532),(532,616)],some (616,700),if completion then some (700,784) else none⟩
def batchRead (r:BlockRule.{0}) (h:List (Bar Int)) (dep i j k:Nat):Ticket:=
 let s:=batchSnapshot (cfg r) h
 ticket (classifyRead ((realize .firstSegment (Stage.bottom s.base) s.cuts).map (pick dep)) (readAcc i j .down k))
theorem readBatch (r:BlockRule.{0}) (h:List (Bar Int)) (dep i j k:Nat):
 read r h dep i j k=batchRead r h dep i j k:=by
 unfold read machineRead execStage batchRead;rw [execMachine_refines]
#print axioms readBatch
-- 将正例的整份计算放在独立消费者：通用精化由内核证明；不引入 native_decide 公理。
end R2.TopCase
