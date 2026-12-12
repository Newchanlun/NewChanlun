module

public import ChanLab.Proved.Base.MixedEntry.Quiet

/-! 只重放右邻已封入块内的修补；取早的三端界在任意真实延伸上仍受保护。 -/

@[expose] public section

namespace ChanLab.Base.TernaryResidual.QuietPrefix
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Proofs.KlineBasics
open ScanCore Fold Guard Drop

abbrev B:=Bar F
abbrev Word:=List (Fr F)
abbrev Books:=List (K F)
def sealedIn (bs:Books) (w:Word):Bool:=w.all (fun x=>decide (x∈scanLocalFractals bs))
/-- 只扫有冻结右邻的槽；最后一端交给未知尾，绝不拿它当单端修补。 -/
def inside (tie:PenTiePolicy) (bs:Books) (prior:Option (Fr F)):Word→Option Word
 | a::b::t => slot tie (rawEdge oldPenRule bs) (scanLocalFractals bs) prior a b t
                ((inside tie bs (some a) (b::t)).map (a::·))
 | _=>none
def clear (tie:PenTiePolicy) (bs:Books) (prior:Option (Fr F)) (a b:Fr F):Bool:=
  let e:=rawEdge oldPenRule bs;let ds:=scanLocalFractals bs
  (beforeChoice e ds prior a b).isNone && (preferChoice tie e ds prior a b).isNone && (midChoice e ds a b).isNone
theorem slotCases (tie:PenTiePolicy) (bs:Books) (prior:Option (Fr F)) (a b:Fr F) (w v:Word) (k k':Option Word):
   slot tie (rawEdge oldPenRule bs) (scanLocalFractals bs) prior a b (w++v) k' =
   if clear tie bs prior a b then k' else (slot tie (rawEdge oldPenRule bs) (scanLocalFractals bs) prior a b w k).map (·++v):=by
  cases j:beforeChoice (rawEdge oldPenRule bs) (scanLocalFractals bs) prior a b with
  | some pair=>cases pair;simp [clear,slot,j]
  | none=>cases p:preferChoice tie (rawEdge oldPenRule bs) (scanLocalFractals bs) prior a b with
    | some x=>simp [clear,slot,j,p]
    | none=>cases m:midChoice (rawEdge oldPenRule bs) (scanLocalFractals bs) a b with
      | some pair=>cases pair;simp [clear,slot,j,p,m]
      | none=>simp [clear,slot,j,p,m]
theorem pull {tie bs prior w r} (localize:inside tie bs prior w=some r)
    (mem:∀x∈w,x∈scanLocalFractals bs) (post:Books) (tail:Word):
    repairAt oldPenRule tie (bs++post) prior (w++tail)=some (r++tail):=by
  match w with
  | []|[_]=>contradiction
  | a::b::t=>
    have sa:=mem a (by simp);have sb:=mem b (by simp)
    change slot _ _ _ _ a b t _=some r at localize
    change penPivots.penRepair _ _ _ _ (a::b::(t++tail))=_
    rw [fullSlot,stableSlotRaw _ _ _ _ _ _ _ sa sb,slotCases _ _ _ _ _ t tail ((inside tie bs (some a) (b::t)).map (a::·))]
    cases c:clear tie bs prior a b with
    | false=>rw [localize];rfl
    | true=>
      have e:=slotCases tie bs prior a b t [] ((inside tie bs (some a) (b::t)).map (a::·)) ((inside tie bs (some a) (b::t)).map (a::·))
      simp only [c,ite_true,List.append_nil] at e
      rw [e] at localize
      obtain ⟨l,h,rfl⟩:=Option.map_eq_some_iff.mp localize
      have inner:=pull h (fun x hx=>mem x (by simp [hx])) post tail
      change penPivots.penRepair _ _ _ _ (b::(t++tail))=some (l++tail) at inner
      simp only [ite_true,inner,Option.map_some,List.cons_append]
termination_by w.length

def Head (w:Word) (rev:Word):Prop:=∃x z,rev.reverse=w++x::z
theorem closedHead (w:Word) (x:Fr F) (v:Word) (h:Head w v):Head w (x::v):=by
  obtain ⟨u,t,e⟩:=h;exact ⟨u,t++[x],by simp [e]⟩
theorem headAnchor (w:Word) {s:st F} (ok:TopTwo (Head w) s):∃x z,Anchor.anchor s=w++x::z:=by
  match s with
  | []|[_]=>contradiction
  | a::b::t=>exact ok.1 a.first (by simp [members])
def membersB (w:Word) : st F→Bool
 | a::b::_=>[a,b].all (fun f=>(members f).all (fun m=>decide (w <+: (m.1::m.2).reverse) && decide (w.length < (m.1::m.2).length)))
 | _=>false
theorem asHead {w v:Word} (pf:w <+: v.reverse) (sz:w.length<v.length):Head w v:=by
  obtain ⟨t,e⟩:=pf
  cases t with
  | nil=>simp only [List.append_nil] at e;rw [←List.length_reverse (as:=v),←e] at sz;omega
  | cons a t=>exact ⟨a,t,e.symm⟩
theorem membersOK {w s} (yes:membersB w s=true):TopTwo (Head w) s:=by
  match s with
  | []|[_]=>contradiction
  | a::b::t=>
    simp only [membersB,List.all_cons,List.all_nil,Bool.and_true,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq] at yes
    exact ⟨fun m hm=>asHead (yes.1 m hm).1 (yes.1 m hm).2,fun m hm=>asHead (yes.2 m hm).1 (yes.2 m hm).2⟩

def fenceB (bs:Books) (a b c:Fr F):Bool:=
  let ds:=scanLocalFractals bs
  sealedIn bs [a,b,c] && decide (mark a=MixedEntry.weak ∧ mark c=bottom) &&
  clear .preferEarlier bs none a b && clear .preferEarlier bs (some a) b c &&
  ds.all (fun x=> !(penPivots.preferPivot .preferEarlier x c) && decide (mark x=top → x.first≤c.first))

structure Fence (bs:Books) (a b c:Fr F):Prop where
  ma:a∈scanLocalFractals bs
  mb:b∈scanLocalFractals bs
  mc:c∈scanLocalFractals bs
  weak:mark a=MixedEntry.weak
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
theorem quietSlot {tie bs pr a b} (ma:a∈scanLocalFractals bs) (mb:b∈scanLocalFractals bs)
    (z:clear tie bs pr a b=true) (post:Books) (tail:Word) (k:Option Word):
    slot tie (rawEdge oldPenRule (bs++post)) (scanLocalFractals (bs++post)) pr a b tail k=k:=by
  rw [stableSlotRaw _ _ _ _ _ _ _ ma mb]
  have s:=slotCases tie bs pr a b tail [] k k
  simpa only [List.append_nil,z,ite_true] using s
theorem keep3 {bs a b c} (f:Fence bs a b c) (post:Books) (d:Fr F) (t out:Word)
    (step:repairAt oldPenRule .preferEarlier (bs++post) none (a::b::c::d::t)=some out):
    ∃tail,out=a::b::c::tail:=by
  have noC {bs a b c} (f:Fence bs a b c) (post:Books) (x:Fr F) (xm:x∈scanLocalFractals (bs++post)):
      penPivots.preferPivot .preferEarlier x c=false:=by
    obtain ⟨extra,split,late⟩:=suffixScan bs post
    rcases List.mem_append.mp (split ▸ xm) with old|new
    · exact f.earliest x old
    · have hc:=centerBound 0 bs c f.mc;have hx:=late x new
      simp only [Nat.zero_add] at hc
      have n:¬x.first<c.first:=by unfold LocalFractal.center at hc hx;omega
      simp [penPivots.preferPivot,cannotBeat x c (.inl f.low),n]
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
      have sz:=MixedEntry.embedSize (repairEmbed _ _ _ _ _ _ step)
      rw [eq] at sz ⊢
      cases tail with
      | nil=>simp at sz
      | cons x r=>exact ih x r
theorem noGate {bs a b c} (f:Fence bs a b c) (post:Books) (r:Word)
    (chain:(a::b::c::r).IsChain (ValidPenPair oldPenRule (bs++post)))
    (old:∀x∈r,mark x=top → x∈scanLocalFractals bs):¬live ((a::b::c::r).map mark):=by
  have weakHit {v:V} (h:hit MixedEntry.weak v):v=top:=by
    rcases v with ⟨k,p⟩;change FractalKind.bottom≠k ∧ decide (1<p)=true at h
    cases k with
    | bottom=>simp at h
    | top=>change (FractalKind.top,p)=(FractalKind.top,(2:F));congr 1;apply Fin.ext;have lt:=of_decide_eq_true h.2
           change 1<p.val at lt;have:=p.isLt;change p.val=2;omega
  rintro ⟨v,mem,hitV⟩
  rw [f.weak] at hitV
  have et:=weakHit hitV
  change v∈mark c::r.map mark at mem
  rcases List.mem_cons.mp mem with first|rest
  · rw [first,f.low] at et;contradiction
  · obtain ⟨x,xm,xe⟩:=List.mem_map.mp rest
    have high:=xe.trans et
    have up:=f.lastTop x (old x xm high) high
    have gap:=MixedEntry.far c r chain.tail.tail x xm
    omega

end ChanLab.Base.TernaryResidual.QuietPrefix
