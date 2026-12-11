import Certified
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec R2.Future R2.TernObs R2.TernObs.Market R2.Head.Checked
namespace Mixed
namespace Examples
def hi (n:Nat):List B:=pts n R2.TernObs.Market.E C1
def band:List B:=pts 24 A C1
def s (n:Nat):List B:=hi n++band
def pos:List B:=(hi 10).set 1 A++band
def ss (h:List B):T3Local.Path:=scanLocalFractals (stableBars pol h)
def chk (h:List B) (want:V) (bound:Bool):Bool:=
  match ss h, (ss h)[5]? with
  | a::_,some b=>decide (mark a=want) && coreB pol h a b && (!bound || earlyB (stableBars pol h) b)
  | _,_=>false
theorem checked:chk (s 10) weak true=true ∧ chk (s 12) weak true=true ∧ chk pos bottom false=true ∧
    startAt pol (s 10)=startAt pol (s 12) ∧ startAt pol pos=startAt pol (s 10) := by
  decide +kernel
theorem hasWait {h:List B} (q:chk h weak true=true):∃a b,Waiting pol h a b:=by
  unfold chk at q;split at q
  · rename_i a l b _ _
    simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_true,Bool.false_or] at q
    exact ⟨a,b,common (coreOK q.1.2) q.1.1 (earlyOK q.2)⟩
  · contradiction
theorem hasStrong {h:List B} (q:chk h bottom false=true):∃a b,Core pol h a b ∧ mark a=bottom:=by
  unfold chk at q;split at q
  · rename_i a l b _ _
    simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_false,Bool.true_or,and_true] at q
    exact ⟨a,b,coreOK q.2,q.1⟩
  · contradiction
theorem wait10 (u:List B):bit pol .preferEarlier (s 10++u)=read (u.foldl feed (startAt pol (s 10))):=by
  obtain ⟨a,b,z⟩:=hasWait checked.1;exact waitingMachine _ _ _ _ z u
theorem sameRight (u:List B):bit pol .preferEarlier (s 10++u)=bit pol .preferEarlier (s 12++u):=by
  obtain ⟨a,b,z⟩:=hasWait checked.2.1
  rw [wait10,waitingMachine _ _ _ _ z,checked.2.2.2.1]
theorem alwaysPos (u:List B):bit pol .preferEarlier (pos++u)=false:=by
  obtain ⟨a,b,c,k⟩:=hasStrong checked.2.2.1;exact permanent _ _ _ _ c k u
def r :DState:=startAt pol (s 10)
theorem idle:r=⟨some C1,some A,some C1,.up,false⟩ ∧ [A,C1].foldl feed r=r ∧ read r=true:=by decide +kernel
theorem delay (n:Nat):(R2.Head.repeatWord [A,C1] n).foldl feed r=r:=by
  induction n with
  | zero=>rfl
  | succ n ih=>simp only [R2.Head.repeatWord,List.foldl_append,ih,idle.2.1]
theorem remoteBit (n:Nat) :
    bit pol .preferEarlier (s 10++R2.Head.repeatWord [A,C1] n)=true ∧
    bit pol .preferEarlier (pos++R2.Head.repeatWord [A,C1] n)=false:=by
  refine ⟨?_,alwaysPos _⟩
  rw [wait10];change read ((R2.Head.repeatWord [A,C1] n).foldl feed r)=true;rw [delay,idle.2.2]
theorem controls :
    [[],[D],[D,A],[wide],[wide,A],[B01,A],[R2.TernObs.Market.E,C1]].map (fun u=>bit pol .preferEarlier (s 10++u))=
        [true,true,false,true,false,true,false] ∧
    (s 10).length=34 ∧ pos.length=34 ∧ (s 10).drop 2=pos.drop 2 ∧
    (s 10)[0]?=pos[0]? ∧ (s 10)[1]?=some C1 ∧ pos[1]?=some A :=by decide +kernel
#print axioms sameRight
#print axioms remoteBit
end Examples
end Mixed
