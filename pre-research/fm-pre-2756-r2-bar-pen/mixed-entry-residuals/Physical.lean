import Examples
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec R2.Future R2.TernObs T3Local R2.TernObs.Market R2.Head.Checked
namespace Mixed
def alpha:List B :=[A,B01,wide,C1,D,R2.TernObs.Market.E]
theorem alphabet (x:B):x∈alpha:=by rcases x with ⟨l,h,ord⟩;revert l h;decide +kernel
def reset (s:DState) :DState:={s with seen:=false}
def warmStep (s:DState) (b:B):DState:=reset (feed s b)
def idleStart (d:Chan.Defs.Alt.Dir):DState:=⟨none,none,none,d,false⟩
def pc (k:KlineState F):DState:=
  ⟨R2.SegEmpty.Raw.takeR k.doneRev.tail,R2.SegEmpty.Raw.takeR k.doneRev,k.pending.map MergedBar.range,k.dir,false⟩
theorem warmProject (k:KlineState F) (b:B):pc (k.step b)=warmStep (pc k) b:=by
  rcases k with ⟨r,p,d,n⟩;cases p with
  | none=>rfl
  | some a=>by_cases z:hasInclusion a.range b <;>
            simp [pc,warmStep,reset,KlineState.step,R2.SegEmpty.Raw.takeR,feed,z,R2.SegEmpty.Raw.rangeComb,MergedBar.singleton]
theorem warm (p:InitIncludePolicy) (h:List B):startAt p h=h.foldl warmStep (idleStart p.initial):=by
  change pc (R2.Head.stream p h)=_
  induction h using List.reverseRecOn with
  | nil=>rfl
  | append_singleton a b ih=>
    have step:R2.Head.stream p (a++[b])=(R2.Head.stream p a).step b:=by simp [R2.Head.stream,Machine.run];rfl
    rw [step,warmProject,ih,List.foldl_append];rfl
def mature (s:DState):Bool:=s.lag2.isSome && s.lag1.isSome && s.pending.isSome
theorem matureFrom {p h a b} (pin:Pin (stableBars p h) a b):mature (startAt p h)=true:=by
  let k:=R2.Head.stream p h
  have mt:=pin.am;rw [←sealed] at mt
  change a∈scanLocalFractals k.doneRev.reverse at mt
  change (k.doneRev.tail.head?.map MergedBar.range).isSome && (k.doneRev.head?.map MergedBar.range).isSome && (k.pending.map MergedBar.range).isSome at *
  cases pend:k.pending with
  | none=>have z:k.doneRev=[]:=R2.Head.sane p h pend;rw [z] at mt;contradiction
  | some bar=>cases r:k.doneRev with
    | nil=>rw [r] at mt;contradiction
    | cons c t=>cases t with
      | nil=>rw [r] at mt;contradiction
      | cons d t=>rfl
end Mixed
