import PriceGraph
import Replay
import Slack
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec R2.Future R2.TernObs R2.TernObs.Market R2.Head.Checked
namespace NativeQuietConsumer
abbrev B:=Bar F
def bitAt (p:InitIncludePolicy) (t:PenTiePolicy) (w:List B):Bool:=
  (segmentTrace .main (parsePens oldPenRule (klineNormalize p w) t) 0).isEmpty
theorem mixedCone (w:List B):
  bitAt pol .preferEarlier (Corridor.H++w)=Mixed.out (w.foldl Mixed.next .one) ∧
    bitAt pol .preferLater (Corridor.H++w)=false:=⟨Corridor.earlier _,Corridor.later _⟩
theorem briefCounterexample :
    Slack.flat.length=Slack.input2.length ∧ Slack.pack Slack.flat=Slack.pack Slack.input2 ∧
      bitAt pol .preferLater (Slack.flat++[A])=false ∧ bitAt pol .preferLater (Slack.input2++[A])=true:=
  ⟨Slack.equalRaw.1,Slack.equalRaw.2.2.1,Slack.equalRaw.2.2.2.2⟩
#print axioms mixedCone
#print axioms briefCounterexample
#eval (Corridor.transfer pol .preferEarlier Corridor.H 3 6,Corridor.transfer pol .preferLater Corridor.H 3 6)
#eval Corridor.script16
#eval [Slack.flat,Slack.input2,Slack.flat++[A],Slack.input2++[A]].map (bitAt pol .preferLater)
end NativeQuietConsumer
