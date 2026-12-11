import Sample
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec R2.Future R2.TernObs R2.TernObs.Market R2.Head.Checked Mixed.Examples
namespace Slack
abbrev B:=Bar F
def seed:=(s 16).set 15 A
def v (n:Nat):List B:=seed++pts n A C1
def anchor (w:List B):Corridor.Word:=R2.Wipe.anchor (stack oldPenRule (norm pol w))
def ret (w:List B):Corridor.Word:=penPivots oldPenRule (norm pol w) .preferLater
def rows (w:List B):= (segmentTrace .main (parsePens oldPenRule (norm pol w) .preferLater) 0).map (fun r=>(r.a.dir,r.endedBy.isSome))
def clocks (w:List B):= (Mixed.encode (Mixed.startAt pol w),(base pol w).length,Mixed.lowFrames (base pol w),Mixed.admit pol w)
def pack (w:List B):= (clocks w,anchor w,(ret w).map mark,rows w)
def input0:=v 0
def input2:=v 2
theorem same:pack input0=pack input2:=by decide +kernel
theorem pre:
   clocks input0=(.one,7,true,none) ∧ rows input0=[(.down,false)] ∧
   Corridor.centers (anchor input0)=[1,6,15,20,25,30,35] ∧
   Corridor.centers (ret input0)=[2,7,12,17,22,27,32,37] ∧
   Corridor.centers (ret input2)=[4,9,14,19,24,29,34,39] :=by decide +kernel
theorem nextProbe:
   Mixed.stateAt pol input0 [A]=.zero ∧ Mixed.stateAt pol input2 [A]=.zero ∧
   rows (input0++[A])=[(.down,false)] ∧ rows (input2++[A])=[] ∧
   Mixed.nativeAt pol .preferLater (input0++[A])=false ∧ Mixed.nativeAt pol .preferLater (input2++[A])=true:=by decide +kernel
theorem noPrediction {S:Type} (summary:List B→S) (collision:summary input0=summary input2):
    ¬∃f:S→Bool,∀w:List B,f (summary w)=Mixed.nativeAt pol .preferLater (w++[A]):=by
  rintro ⟨f,ok⟩;have e:=(ok input0).symm.trans ((congrArg f collision).trans (ok input2))
  rw [nextProbe.2.2.2.2.1,nextProbe.2.2.2.2.2] at e;contradiction
theorem noPack:¬∃f: _ →Bool,∀w:List B,f (pack w)=Mixed.nativeAt pol .preferLater (w++[A]):=noPrediction pack same
def stepRows (w:List B) (chain:Corridor.Word):Nat→List (List Nat)
 | 0=>[Corridor.centers chain]
 | n+1=>Corridor.centers chain::(match repairAt oldPenRule .preferLater (norm pol w) none chain with
     | none=>[]|some v=>stepRows w v n)
def start4:List Nat:=[5,10,15,20,25,30,35,40]
def route:List (List Nat):=[
 [5,10,15,20,25,30,35,42],[5,10,15,20,25,30,37,42],[5,10,15,20,25,32,37,42],
 [5,10,15,20,27,32,37,42],[5,10,15,22,27,32,37,42],[5,10,17,22,27,32,37,42],
 [5,12,17,22,27,32,37,42],[2,7,12,17,22,27,32,37,42]]
/-- 第五根行情没有改变折栈的锚；原生逐次修补才把尾端新空位传回旧首。 -/
theorem ripple:
    v 4++[A]=v 5 ∧ anchor (v 4)=anchor (v 5) ∧
    Mixed.stateAt pol (v 4) [A]=.zero ∧ rows (v 4)=[] ∧ rows (v 5)=[(.down,false)] ∧
    (stepRows (v 4) (anchor (v 4)) 15).drop 4=[start4] ∧
    (stepRows (v 5) (anchor (v 5)) 15).drop 4=start4::route:=by
  repeat' apply And.intro
  all_goals decide +kernel
theorem commonFour:(stepRows (v 4) (anchor (v 4)) 15).take 5=(stepRows (v 5) (anchor (v 5)) 15).take 5:=by decide +kernel
/-- 规范扫描的最新候选中心，比折栈末端还晚多少根规范棒。 -/
def room (w:List B):Option Nat:=do
 let last←(scanLocalFractals (norm pol w)).getLast?
 let used←(anchor w).getLast?
 return last.center-used.center
theorem slackSizes:
    [input0,input2,input0++[A],input2++[A],v 4,v 5].map room =
      [some 2,some 4,some 3,some 0,some 1,some 2] ∧
    (norm pol input0).length=39 ∧ (norm pol input2).length=41 :=by decide +kernel
def flat:=seed++[C1,C1]
theorem equalRaw:
    flat.length=input2.length ∧ flat.length=42 ∧ pack flat=pack input2 ∧ room flat=some 2 ∧
    Mixed.nativeAt pol .preferLater (flat++[A])=false ∧ Mixed.nativeAt pol .preferLater (input2++[A])=true:=by
  repeat' apply And.intro
  all_goals decide +kernel
#print axioms equalRaw
#print axioms slackSizes
#print axioms same
#print axioms noPack
#print axioms ripple
end Slack
