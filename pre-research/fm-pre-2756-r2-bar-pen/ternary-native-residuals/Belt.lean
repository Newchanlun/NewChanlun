import Paths
import LossGate
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec Chan.Proofs.KlineBasics Chan.Proofs.PenInvariantsBase
open R2.Future R2.TernObs R2.TernObs.Market R2.Head.Checked
namespace T3Belt
open T3Local
def seed := R2.Head.repeatWord pulseBlock 12
def earlySeed := R2.Head.repeatWord pulseBlock 11
def old := stableBars pol earlySeed
def pool := scanLocalFractals old
def first : Fr F := pool[0]'(by decide +kernel)
def second : Fr F := pool[5]'(by decide +kernel)
def cert (w:Path):Bool := match w.reverse with
 | a::b::t=>decide (a=first ∧ b=second) && decide (bottom∈t.map mark)
 | _=>false
theorem certSpec (w:Path) : cert w=true ↔ ∃t,w.reverse=first::second::t ∧ bottom∈t.map mark:=by
  cases h:w.reverse with
  | nil=>simp [cert,h]
  | cons a t=>cases t with
    | nil=>simp [cert,h]
    | cons b r=>simp [cert,h,and_assoc]
theorem grows (x:Fr F) (w:Path) (p:cert w=true):cert (x::w)=true:=by
  obtain ⟨t,eq,hit⟩:=(certSpec w).mp p
  exact (certSpec _).mpr ⟨t++[x],by simp [eq],by simp [hit]⟩
def topCheck (s:st F):Bool:= match s with
  | a::b::_=>[a,b].all (fun c=>(members c).all (fun m=>cert (m.1::m.2)))
  | _=>false
theorem topOK (s:st F) (c:topCheck s=true):TopTwo (fun w=>cert w=true) s:=by
  match s with
  | []|[_]=>contradiction
  | a::b::r=>simpa [topCheck,TopTwo,Records,List.all_eq_true] using c
set_option maxRecDepth 32000
theorem fixed: topCheck (base pol seed)=true ∧ (base pol seed).length=5 ∧
    first∈pool ∧ second∈pool ∧ mark first=(.top,1) ∧ mark second=bottom ∧
    beforeChoice (rawEdge oldPenRule old) pool none first second=none ∧
    preferChoice .preferEarlier (rawEdge oldPenRule old) pool none first second=none ∧
    midChoice (rawEdge oldPenRule old) pool first second=none ∧
    (pool.all (fun x=> !(penPivots.preferPivot .preferEarlier x second && rawEdge oldPenRule old first x)))=true:=by
  decide +kernel

theorem slots (post:List (K F)) (tail:Path) (k:Option Path):
    slot .preferEarlier (rawEdge oldPenRule (old++post)) (scanLocalFractals (old++post)) none first second tail k=k := by
  rw [stableSlotRaw _ _ _ _ _ _ _ fixed.2.2.1 fixed.2.2.2.1]
  obtain ⟨h,j,l,_⟩:=fixed.2.2.2.2.2.2
  change slot .preferEarlier (rawEdge oldPenRule old) pool none first second tail k=k
  simp only [slot,h,j,l]
theorem oldFirst (post:List (K F)) (x:Fr F) (mem:x∈scanLocalFractals (old++post)) :
    ¬ (penPivots.preferPivot .preferEarlier x second=true ∧ rawEdge oldPenRule (old++post) first x=true) := by
  rintro ⟨pr,edge⟩
  have b:=fixed.2.2.2.2.2.1
  obtain ⟨bk,bv⟩:=Prod.mk.inj b
  have early:x.first<second.first:=by
    simp only [penPivots.preferPivot,penPivots.betterExtreme,bk,bv,reduceCtorEq,ite_false,
      Fin.not_lt_zero,decide_false,Bool.and_false,Bool.false_or,Bool.and_eq_true,ite_true,decide_eq_true_eq] at pr
    exact pr.2
  obtain ⟨extra,eq,late⟩:=suffixScan old post
  rcases List.mem_append.mp (eq ▸ mem) with m|m
  · have n:=List.all_eq_true.mp fixed.2.2.2.2.2.2.2.2.2 x m
    have e : ValidPenPair oldPenRule old first x := by
      apply (validPenPair_congr_take oldPenRule (old++post) old old.length first x (by simp) ?_).mp (of_decide_eq_true edge)
      have le:=centerBound 0 old x m;simp at le;omega
    simp only [pr,decide_eq_true e,Bool.and_self,Bool.not_true] at n
    contradiction
  · have hi:=late x m
    have sz:old.length=21:=by decide +kernel
    have sb:second.first=5:=by decide +kernel
    unfold LocalFractal.center at hi;omega

theorem keepHead (post:List (K F)) (c:Fr F) (t out:Path)
    (rep:repairAt oldPenRule .preferEarlier (old++post) none (first::second::c::t)=some out):
    ∃tail,out=first::second::tail := by
  rw [repairAt,fullSlot,slots] at rep
  obtain ⟨v,hv,rfl⟩:=Option.map_eq_some_iff.mp rep
  rw [fullSlot] at hv
  let e:=rawEdge oldPenRule (old++post)
  let ds:=scanLocalFractals (old++post)
  have no:preferChoice .preferEarlier e ds (some first) second c=none:=by
    apply List.find?_eq_none.mpr
    intro x m bad
    simp only [Option.all_some,Bool.and_eq_true] at bad
    exact oldFirst post x m bad.1
  simp only [slot,beforeChoice,Option.isNone_some,Bool.false_eq_true,ite_false] at hv
  rw [no] at hv
  cases mi:midChoice e ds second c with
  | none=>rw [show midChoice (rawEdge oldPenRule (old++post)) (scanLocalFractals (old++post)) second c=none from mi] at hv
          obtain ⟨w,_,rfl⟩:=Option.map_eq_some_iff.mp hv;exact ⟨_,rfl⟩
  | some p=>obtain ⟨j,k⟩:=p;rw [show midChoice (rawEdge oldPenRule (old++post)) (scanLocalFractals (old++post)) second c=some (j,k) from mi] at hv
            cases hv;exact ⟨_,rfl⟩

theorem stableLive (post:List (K F)) (fuel:Nat) (xs:Path)
    (hd:∃t,xs=first::second::t) (liveIn:live (xs.map mark)):
    live ((penPivots.saturatePivots .preferEarlier (rawEdge oldPenRule (old++post)) (scanLocalFractals (old++post)) fuel xs).map mark) := by
  induction fuel generalizing xs with
  | zero=>exact liveIn
  | succ n ih=>
    rw [penPivots.saturatePivots];split
    · exact liveIn
    · rename_i ys rep
      obtain ⟨t,rfl⟩:=hd
      cases t with
      | nil=>simp [live] at liveIn
      | cons c t=>obtain ⟨t',rfl⟩:=keepHead post c t ys rep
                  exact ih _ ⟨_,rfl⟩ (monotoneGate _ _ _ _ (repairEmbed _ _ _ _ _ _ rep) (drefl _) liveIn)
end T3Belt
