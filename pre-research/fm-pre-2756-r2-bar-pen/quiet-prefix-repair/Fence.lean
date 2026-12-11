import PrefixStep
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec R2.Future R2.TernObs T3Local
namespace Corridor
def fenceB (bs:Books) (a b c:Fr F):Bool:=
  let ds:=scanLocalFractals bs
  sealedIn bs [a,b,c] && decide (mark a=Mixed.weak ∧ mark c=bottom) &&
  clear .preferEarlier bs none a b && clear .preferEarlier bs (some a) b c &&
  ds.all (fun x=> !(penPivots.preferPivot .preferEarlier x c) && decide (mark x=top → x.first≤c.first))

structure Fence (bs:Books) (a b c:Fr F):Prop where
  ma:a∈scanLocalFractals bs
  mb:b∈scanLocalFractals bs
  mc:c∈scanLocalFractals bs
  weak:mark a=Mixed.weak
  low:mark c=bottom
  ab:clear .preferEarlier bs none a b=true
  bc:clear .preferEarlier bs (some a) b c=true
  earliest:∀ x∈scanLocalFractals bs,penPivots.preferPivot .preferEarlier x c=false
  lastTop:∀ x∈scanLocalFractals bs,mark x=top→x.first≤c.first
theorem fenceOK {bs a b c} (good:fenceB bs a b c=true):Fence bs a b c:=by
  simp only [fenceB,sealedIn,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,decide_eq_true_eq,
    List.all_eq_true,Bool.not_eq_true'] at good
  obtain ⟨⟨⟨⟨⟨ma,mb,mc⟩,weak,lo⟩,ab⟩,bc⟩,pool⟩:=good
  exact ⟨ma,mb,mc,weak,lo,ab,bc,fun x m=>(pool x m).1,fun x m=>(pool x m).2⟩
theorem noC {bs a b c} (f:Fence bs a b c) (post:Books) (x:Fr F) (xm:x∈scanLocalFractals (bs++post)):
    penPivots.preferPivot .preferEarlier x c=false:=by
  obtain ⟨extra,split,late⟩:=suffixScan bs post
  rcases List.mem_append.mp (split ▸ xm) with old|new
  · exact f.earliest x old
  · have hc:=centerBound 0 bs c f.mc;have hx:=late x new
    simp only [Nat.zero_add] at hc
    have n:¬x.first<c.first:=by unfold LocalFractal.center at hc hx;omega
    simp [penPivots.preferPivot,cannotBeat x c (.inl f.low),n]
theorem quietSlot {tie bs pr a b} (ma:a∈scanLocalFractals bs) (mb:b∈scanLocalFractals bs)
    (z:clear tie bs pr a b=true) (post:Books) (tail:Word) (k:Option Word):
    slot tie (rawEdge oldPenRule (bs++post)) (scanLocalFractals (bs++post)) pr a b tail k=k:=by
  rw [stableSlotRaw _ _ _ _ _ _ _ ma mb]
  have s:=slotCases tie bs pr a b tail [] k k
  simpa only [List.append_nil,z,ite_true] using s
theorem keep3 {bs a b c} (f:Fence bs a b c) (post:Books) (d:Fr F) (t out:Word)
    (step:repairAt oldPenRule .preferEarlier (bs++post) none (a::b::c::d::t)=some out):
    ∃tail,out=a::b::c::tail:=by
  rw [repairAt,fullSlot,quietSlot f.ma f.mb f.ab] at step
  obtain ⟨w,h,rfl⟩:=Option.map_eq_some_iff.mp step
  rw [fullSlot,quietSlot f.mb f.mc f.bc] at h
  obtain ⟨v,h',rfl⟩:=Option.map_eq_some_iff.mp h
  let e:=rawEdge oldPenRule (bs++post);let ds:=scanLocalFractals (bs++post)
  have nope:preferChoice .preferEarlier e ds (some b) c d=none:=by
    apply List.find?_eq_none.mpr
    intro x xm
    simp [noC f post x xm]
  rw [fullSlot] at h'
  change slot .preferEarlier e ds (some b) c d t _=some v at h'
  simp only [slot,beforeChoice,Option.isNone_some,Bool.false_eq_true,ite_false,nope] at h'
  cases m:midChoice e ds c d with
  | some xy=>obtain ⟨x,y⟩:=xy;rw [m] at h';cases h';exact ⟨_,rfl⟩
  | none=>rw [m] at h';obtain ⟨tail,_,rfl⟩:=Option.map_eq_some_iff.mp h';exact ⟨_,rfl⟩
theorem remains {bs a b c} (f:Fence bs a b c) (post:Books) (fuel:Nat) (d:Fr F) (t:Word):
    ∃tail,penPivots.saturatePivots .preferEarlier (rawEdge oldPenRule (bs++post)) (scanLocalFractals (bs++post)) fuel (a::b::c::d::t)=a::b::c::tail:=by
  induction fuel generalizing d t with
  | zero=>exact ⟨_,rfl⟩
  | succ n ih=>
    rw [penPivots.saturatePivots];split
    · exact ⟨_,rfl⟩
    · rename_i ys step
      obtain ⟨tail,eq⟩:=keep3 f post d t ys step
      have sz:=Mixed.embedSize (repairEmbed _ _ _ _ _ _ step)
      rw [eq] at sz ⊢
      cases tail with
      | nil=>simp at sz;omega
      | cons x r=>exact ih x r
theorem noGate {bs a b c} (f:Fence bs a b c) (post:Books) (r:Word)
    (chain:(a::b::c::r).IsChain (ValidPenPair oldPenRule (bs++post)))
    (old:∀x∈r,mark x=top → x∈scanLocalFractals bs):¬live ((a::b::c::r).map mark):=by
  rintro ⟨v,mem,hitV⟩
  rw [f.weak] at hitV
  have et:=Mixed.weakHit hitV
  change v∈mark c::r.map mark at mem
  rcases List.mem_cons.mp mem with first|rest
  · rw [first,f.low] at et;contradiction
  · obtain ⟨x,xm,xe⟩:=List.mem_map.mp rest
    have high:=xe.trans et
    have up:=f.lastTop x (old x xm high) high
    have gap:=Mixed.far c r chain.tail.tail x xm
    omega
#print axioms remains
end Corridor
