import Small
import Rigidity
import Replay
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec R2.Future R2.TernObs R2.TernObs.Market R2.Head.Checked
namespace Phase.Evidence
def anchors (j:Nat):=
  let bs:=norm pol Slack.seed
  ((scanLocalFractals bs).take j).foldl (penPivots.stepPivots (rawEdge oldPenRule bs)) []
def list20:List (List (Nat×List Nat)):=((anchors 20).take 2).map (fun c=>(members c).map (fun m=>(m.1.center,Corridor.centers m.2.reverse)))
theorem foldBase:list20=[[(20,[1,6,15])],[(15,[1,6]),(19,[1,6]),(17,[1,6])]]:=by decide +kernel
def triple:Corridor.Word:=(R2.Wipe.anchor (base pol Slack.seed)).take 3
def prefixSteps:=Corridor.steps .preferLater (stableBars pol Slack.seed) triple 4
theorem four (u:List B) (q:Mixed.out (Mixed.stateAt pol Slack.seed u)=true):
  let bs:=norm pol (Slack.seed++u)
  ∃x t,Corridor.nativeSteps .preferLater bs (R2.Wipe.anchor (stack oldPenRule bs)) 4 =
      some (prefixSteps.map (·++x::t)):=by
  exact Corridor.replayRegion seedDeep (w:=triple) (by decide +kernel) (by decide +kernel) u q
theorem fourPositions:prefixSteps.map Corridor.centers=[[1,6,15],[1,8,15],[3,8,15],[3,10,15],[5,10,15]]:=by decide +kernel
def block:=pts 10 A C1
theorem pump (r:Fin 5):block.foldl step (.c r)=.c r:=by revert r;decide +kernel
theorem pumps (m:Nat) (r:Fin 5): (R2.Head.repeatWord block m).foldl step (.c r)=.c r:=by
  induction m with
  | zero=>rfl
  | succ k ih=>simp only [R2.Head.repeatWord,List.foldl_append,ih,pump]
def w (m:Nat):List B:=R2.Head.repeatWord block m++pts 4 A C1
theorem predictedFlip (m:Nat):
    predict (word (w m))=true ∧ predict (word (w m++[A]))=false:=by
  simp only [allWords,w,List.foldl_append,start,pumps];decide
def native (u:List B):Bool:=
  (segmentTrace .main (parsePens oldPenRule (klineNormalize pol (Slack.seed++u)) .preferLater) 0).isEmpty
def reps:List (List B):=qs.map rep
def audit:Bool:=reps.all (fun p=>pulseTests.all (fun z=>decide (native (p++z)=forecast (p.foldl step start) z)))
def ns (n:Nat):= (scanLocalFractals (norm pol (Slack.v n))).length
def lateTrace (n:Nat):=
  let w:=Slack.v n
  (Slack.stepRows w (Slack.anchor w) (5+n+15)).drop 4
def beforeHead (n:Nat):= (lateTrace n).takeWhile (fun path=>path.head?=some 5)
def shifts (n:Nat):= (beforeHead n).length-1
def checks (n:Nat):= (ns n,shifts n,(lateTrace n).head?.bind List.getLast?,native (pts n A C1))
#eval (reps.length,pulseTests.length,audit)
#eval [4,5,14,15,24,25].map checks
#print axioms four
#print axioms predictedFlip
end Phase.Evidence
