import Residual
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec R2.Future R2.TernObs R2.TernObs.Market R2.Head.Checked T3Local T3Belt
namespace T3Controls
set_option maxRecDepth 20000
def allSix:List B := [A,B01,wide,C1,D,R2.TernObs.Market.E]
theorem allListed (x:B):x∈allSix:=by
  rcases x with ⟨l,h,ord⟩
  revert l h
  decide +kernel
theorem shortAgree (x:B):answer (low 10++[x])=answer (low 11++[x]):=by
  have same:allSix.all (fun b=>answer (low 10++[b])==answer (low 11++[b]))=true:=by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp same x (allListed x))
theorem minProbe (z:List B) (diff:answer (low 10++z)≠answer (low 11++z)) : 2≤z.length:=by
  match z with
  | []=>exact False.elim (diff (by decide +kernel))
  | [x]=>exact False.elim (diff (shortAgree x))
  | _::_::_=>simp

def market (n:Nat) (flip:Bool):List B:= pts n (if flip then C1 else A) (if flip then A else C1) ++ [R2.TernObs.Market.E,A,C1]
def event (h:List B) (i:Nat) :=
  let ds:=scanLocalFractals (stableBars pol h)
  ds[i]?.map (fun x=> let s:=walkPre pol h (ds.take i);
                       (x.center,s.length,(penPivots.stepPivots (T3Local.E pol h) s x).length))
theorem rawEvent (h:List B) (i center before after:Nat) (ev:event h i=some (center,before,after))
    (deep:5≤before) (down:after<before):SealedDrop pol h:=by
  unfold event at ev
  generalize dsE:scanLocalFractals (stableBars pol h)=ds at ev
  obtain ⟨x,get,ok⟩:=Option.map_eq_some_iff.mp ev
  simp only [Prod.mk.injEq] at ok
  refine ⟨ds.take i,x,ds.drop (i+1),?_,ok.2.1 ▸ deep,?_⟩
  · rw [dsE];have z:=List.take_append_drop i ds
    rw [List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp get).1,(List.getElem?_eq_some_iff.mp get).2] at z
    exact z.symm
  · rw [ok.2.1,ok.2.2];exact down
theorem sharpDepth :
    event (market 17 false) 16=some (17,4,3) ∧ answer (market 17 false)=true ∧
    event (market 22 true) 21=some (22,5,4) := by decide +kernel
theorem actualSink (tie:PenTiePolicy) (z:List B):bit pol tie (market 22 true++z)=false:=
  rawSink pol _ (rawEvent _ _ _ _ _ sharpDepth.2.2 (by decide) (by decide)) tie z
#print axioms minProbe
#print axioms actualSink
end T3Controls
