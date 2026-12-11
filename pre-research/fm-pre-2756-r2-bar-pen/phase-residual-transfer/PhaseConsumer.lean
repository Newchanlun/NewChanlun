import Pump
import Fold
import Wave
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec R2.Future R2.TernObs R2.TernObs.Market R2.Head.Checked
namespace Phase.Consumer
def native:=Evidence.native
def wordP (u:List B):=(penPivots oldPenRule (norm pol (Slack.seed++u)) .preferLater).map mark
/-- 纸笔归纳在 Lean 消费接口上的精确目标。它只谈保留端点的标签，不涉及预测机或段表。 -/
def Ends (N:Nat) (ms:List V):Prop:=
  if N%5<2 then ∃b t,ms=Mixed.weak::b::t ∧ top∉t else Both ms
def ShapeLaw:Prop:=∀u:List B,Mixed.out (Mixed.stateAt pol Slack.seed u)=true →
  Ends (scanLocalFractals (norm pol (Slack.seed++u))).length (wordP u)
theorem readout (law:ShapeLaw) (u:List B):native u=output (u.foldl step start):=by
  rw [←allWords,numeric]
  cases quiet:Mixed.out (Mixed.stateAt pol Slack.seed u) with
  | false=>
    have b:=Mixed.absorbs pol Slack.seed seedDeep .preferLater u quiet
    simpa only [native,Evidence.native,bit,segView,List.isEmpty_map,Bool.false_and] using b
  | true=>
    have endpoint:=law u quiet
    have gate:native u=false ↔ live (wordP u):=trueGate oldPenRule _ _
    rw [Bool.true_and]
    by_cases room:(scanLocalFractals (norm pol (Slack.seed++u))).length%5<2
    · simp only [Ends,room,ite_true] at endpoint
      obtain ⟨b,t,eq,no⟩:=endpoint
      rw [eq] at gate
      simp only [room,decide_true]
      cases e:native u with
      | true=>rfl
      | false=>obtain ⟨x,xm,hit⟩:=gate.mp e
               exact False.elim (no ((Mixed.weakHit hit) ▸ xm))
    · simp only [Ends,room,ite_false] at endpoint
      simp only [room,decide_false]
      apply gate.mpr (liveOfBoth _ _ endpoint)
      apply (List.isChain_map _).mpr
      exact (Chan.Proofs.PenBridge.penPivots_isChain_validPenPair oldPenRule _ _).imp (fun {_ _} h=>geo h)
theorem quotient (law:ShapeLaw) (u v:List B):
    (∀w:List B,native (u++w)=native (v++w)) ↔ u.foldl step start=v.foldl step start:=by
  simp only [readout law,List.foldl_append];exact futureEq _ _
theorem pumped (law:ShapeLaw) (m n:Nat) (v:List B):
    native (Evidence.w m++v)=native (Evidence.w n++v):=by
  apply (quotient law _ _).mpr _ v
  simp only [Evidence.w,List.foldl_append,start,Evidence.pumps]
theorem capCheck:
  native (rep .upper)=true ∧ native (rep .two)=true ∧
  native (rep .upper++[C1])=true ∧ native (rep .two++[C1])=false:=by
  repeat' apply And.intro
  all_goals decide +kernel
#print axioms capCheck
#print axioms pumped
end Phase.Consumer
