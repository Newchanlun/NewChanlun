import Worlds
open SectorTree.Worlds QSC.Markets QCert Chan.Defs.Base
namespace SectorTree.Worlds
def exactWord (v : Quotes) := decide (Prog.verify (oracle (bars v)) (readyQ Cases.pol oldPenRule times) logA = some keys?)
set_option maxRecDepth 180000
set_option maxHeartbeats 12000000
theorem notEmptyKeys : keys?.isSome = true := by decide +kernel
/-- Both indistinguishable markets really satisfy the same successful, source-labelled pen log. -/
theorem allTwinWords : [World.mixed,.swap].all (fun w => [Stock.a,.b,.c,.d].all
  (fun n => exactWord (feed w n))) = true := by decide +kernel
end SectorTree.Worlds
