import MachineCenter
import Chan.Proofs.CanonicalTowerHistory
namespace R2.TopCase
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Path Chan.Defs.Level Chan.Exec Chan.Proofs.CanonicalTower
abbrev rC:=Chan.Proofs.CanonicalTower.History.defaultCarryRule.{0}
abbrev rS:=sameLevelRule 0 rC
def cfg (r:BlockRule.{0}):ExecConfig.{0}:=⟨⟨.up⟩,⟨oldPenRule,.preferEarlier⟩,.main,0,r,.firstSegment⟩
theorem locked_isSome (h:List (Bar Int)):
 (execLevelTower? (cfg rC) h).isSome=true ∧ (execLevelTower? (cfg rS) h).isSome=true:=
 ⟨execLevelTower_isSome _ _ carry_det carry_minThree,execLevelTower_isSome _ _ (sameLevel_zero_det _) (sameLevel_zero_minThree _)⟩
/-- 第一次变换造次级折转，最后用四根严格单价棒铺每条小边。所有数据从根输入，不输入段表。 -/
def edge (a b:Int) (t:List Int):List Int:=t.map fun r=>a*10+(b-a)*r
def word (ps:List Int) (t:List Int):List Int:=(ps.zip ps.tail).flatMap (fun (a,b)=>edge a b t)++(ps.getLast?.toList.map (·*10))
def make (ps pat:List Int):List (Bar Int):=(word (word ps pat) [0,2,5,8]).map (fun a=>⟨a,a,le_rfl⟩)
def seed:List Int:=[20,10,16,8,15,9,14,3,8,2,7,1,6,0,4]
def small:=make seed [0,7,2]
def big:=make (word seed [0,7,2]) [0,6,3,7,5,9,7]
structure Ticket where
 status:Nat
 zone:List Int
 event:Bool
 edges:List Nat
 spans:List (Nat×Nat)
 leave:Option (Nat×Nat)
 back:Option (Nat×Nat)
 deriving Repr,DecidableEq
def spanCode (s:Span):= (s.first,s.last)
def ticket:Status (Observed Int)→Ticket
 | .invalidTower=>⟨0,[],false,[],[],none,none⟩
 | .noLayer=>⟨1,[],false,[],[],none,none⟩
 | .noWindow=>⟨2,[],false,[],[],none,none⟩
 | .observed x=>⟨3,[x.zone.core.lo,x.zone.core.hi,x.zone.hull.lo,x.zone.hull.hi],x.third,
    x.covered.baseEdges,x.covered.bars.map spanCode,x.leave.map spanCode,x.back.map spanCode⟩
def read (r:BlockRule.{0}) (h:List (Bar Int)) (dep i j k:Nat):=ticket (machineRead (cfg r) h dep i j .down k)
#print axioms locked_isSome
end R2.TopCase
