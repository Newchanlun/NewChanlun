module

public import ChanLab.Proved.Base.TernaryResidual.Drop

/-! 四帧低带入口：首两端与其后的底在取早修补中保留。 -/

@[expose] public section

namespace ChanLab.Base.TernaryResidual

section
open Chan.Defs Chan.Defs.Base Chan.Defs.Order ScanCore Fold Guard

namespace Drop
abbrev Path := List (Fr F)
def Records (P:Path→Prop) (c:C F):Prop:=∀m∈members c,P (m.1::m.2)
def TopTwo (P:Path→Prop) : st F → Prop
  | a::b::_=>Records P a ∧ Records P b
  | _=>False
theorem linkProps (P:Path→Prop) (e:Edge) (x:Fr F) (c:C F) (w:Path)
    (g:Records P c) (ok:link (e · x) (some c)=some w):P w:=by
  simp only [link,Option.map_eq_some_iff] at ok
  obtain ⟨m,hm,rfl⟩:=ok
  exact g _ (List.mem_of_mem_filter (List.mem_of_mem_head? hm))
theorem oneRecord (P:Path→Prop) (x:Fr F) (w:Path) (ok:P (x::w)):Records P ⟨(x,w),[]⟩:=by
  intro m hm;simp only [members,List.mem_singleton] at hm;subst m;exact ok
theorem aug (P:Path→Prop) (x:Fr F) (w:Path) (c:C F) (g:Records P c) (ok:P (x::w)):
    Records P {c with laterRev:=(x,w)::c.laterRev}:=by
  intro m hm
  change m∈c.first::(x,w)::c.laterRev at hm
  rcases List.mem_cons.mp hm with first|rest
  · exact g _ (by simp [members,first])
  · rcases List.mem_cons.mp rest with rfl|old
    · exact ok
    · exact g _ (by simp [members,old])

/-- 只要栈高不下降，最新两帧所有成员路径共有的、对追加端点封闭的性质就会保留。 -/
theorem transport (P:Path→Prop) (up:∀x w,P w→P (x::w)) (e:Edge) (x:Fr F) (s:st F)
    (two:TopTwo P s) :
    let n:=applied (localPlan e x s) x s
    s.length≤n.length → TopTwo P n := by
  match s with
  | []|[_]=>contradiction
  | a::b::rest=>
    simp only [localPlan,List.head?_cons]
    split
    · cases z:link (e · x) (some b) with
      | none=>exact fun _=>two
      | some w=>exact fun _=>⟨aug _ x w a two.1 (up _ _ (linkProps _ _ _ _ _ two.2 z)),two.2⟩
    · split
      · simp only [undo₁,List.head?_cons];split
        · cases z:link (e · x) (some b) with
          | none=>exact fun _=>two
          | some w=>exact fun _=>⟨oneRecord _ x w (up _ _ (linkProps _ _ _ _ _ two.2 z)),two.2⟩
        · exact fun _=>two
      · cases z:link (e · x) (some a) with
        | some w=>exact fun _=>⟨oneRecord _ x w (up _ _ (linkProps _ _ _ _ _ two.1 z)),two.1⟩
        | none=>
          simp only [undo₁];split
          · cases y:link (e · x) rest.head? with
            | none=>exact fun _=>two
            | some w=>simp [onUndo,applied]
          · exact fun _=>two

theorem carry (P:Path→Prop) (up:∀x w,P w→P (x::w)) (pol:InitIncludePolicy) (h:List (Bar F))
    (pre extra:Path) (sc:scanLocalFractals (norm pol h)=pre++extra)
    (init:5≤(walkPre pol h pre).length ∧ TopTwo P (walkPre pol h pre)):
    Locked (stack oldPenRule (norm pol h)) ∨ TopTwo P (stack oldPenRule (norm pol h)) := by
  induction extra generalizing pre with
  | nil=>
    rw [List.append_nil] at sc
    exact .inr (by simpa only [stack,sc,walkPre] using init.2)
  | cons x more ih=>
    let s:=walkPre pol h pre
    let n:=penPivots.stepPivots (E pol h) s x
    have scan:=scanExact pol h pre more x sc
    by_cases fall:n.length<s.length
    · left;have lk:=(lossLock pol h pre more x sc fall).2 init.1
      unfold stack;rw [sc,List.foldl_append,List.foldl_cons];exact lockPersists _ _ _ lk
    · have no:=Nat.le_of_not_gt fall
      have carry:TopTwo P n:=by
        change applied (localPlan (E pol h) x s) x s = n at scan
        rw [←scan] at no ⊢
        exact transport _ up _ x s init.2 no
      have next:walkPre pol h (pre++[x])=n:=by simp [walkPre,n,s]
      apply ih (pre++[x]) (by simpa using sc)
      rw [next];exact ⟨init.1.trans no,carry⟩
end Drop
end

section
open Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Order ScanCore Fold

namespace Guard
theorem passDom {a b u v:Fr F} (start:Dom a b) (win:hit (mark a) (mark u)) (best:Dom u v):hit (mark b) (mark v):=by
 obtain ⟨ab,h⟩:=start;obtain ⟨uv,j⟩:=best
 have neq:a.kind≠u.kind:=win.1
 have q:=win.2
 refine ⟨(fun eq=>neq (ab.trans (eq.trans uv.symm))),?_⟩
 change advances (if b.kind=.bottom then .up else .down) b.extreme v.extreme=true
 change advances (if a.kind=.bottom then .up else .down) a.extreme u.extreme=true at q
 cases ka:a.kind with
 | top=>
   have ku:u.kind=.bottom:=by cases k:u.kind <;> simp_all
   have kb:=ab.symm.trans ka
   simp only [ka,ku,kb,advances,reduceCtorEq,ite_false,ite_true,decide_eq_true_eq] at h j q ⊢
   exact j.trans_lt (q.trans_le h)
 | bottom=>
   have ku:u.kind=.top:=by cases k:u.kind <;> simp_all
   have kb:=ab.symm.trans ka
   simp only [ka,ku,kb,advances,reduceCtorEq,ite_false,ite_true,decide_eq_true_eq] at h j q ⊢
   exact h.trans_lt (q.trans_le j)
theorem monotoneGate (a b:Fr F) (xs ys:List (Fr F)) (h:Emb (a::xs) (b::ys)) (start:Dom a b)
 (old:live ((a::xs).map mark)):live ((b::ys).map mark):=by
 cases xs with
 | nil=>exact old.elim
 | cons c tail=>
   obtain ⟨u,hu,hitU⟩:=old
   obtain ⟨p,hm,eq⟩:=List.mem_map.mp hu
   have z:p∈(a::c::tail).drop 2:=hm
   obtain ⟨q,mem,d⟩:=embMem2 h z
   cases ys with
   | nil=>simp at mem
   | cons y ys=>exact ⟨mark q,List.mem_map.mpr ⟨q,mem,rfl⟩,passDom start (eq ▸ hitU) d⟩
end Guard
end

section
open Chan.Defs Chan.Defs.Base Chan.Defs.Order ScanCore Chan.Proofs.KlineBasics Chan.Proofs.PenInvariantsBase
open Fold Guard Guard.Market Cycle.Checked

namespace Orbit
open Drop
def earlySeed := Cycle.repeatWord pulseBlock 11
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
set_option maxRecDepth 32000
/-- 已封低带的首两端、端价与三个实际修补槽位。 -/
theorem fixed: first∈pool ∧ second∈pool ∧ mark first=(.top,1) ∧ mark second=bottom ∧
    beforeChoice (rawEdge oldPenRule old) pool none first second=none ∧
    preferChoice .preferEarlier (rawEdge oldPenRule old) pool none first second=none ∧
    midChoice (rawEdge oldPenRule old) pool first second=none ∧
    (pool.all (fun x=> !(penPivots.preferPivot .preferEarlier x second && rawEdge oldPenRule old first x)))=true:=by
  decide +kernel

theorem slots (post:List (K F)) (tail:Path) (k:Option Path):
    slot .preferEarlier (rawEdge oldPenRule (old++post)) (scanLocalFractals (old++post)) none first second tail k=k := by
  rw [stableSlotRaw _ _ _ _ _ _ _ fixed.1 fixed.2.1]
  obtain ⟨h,j,l,_⟩:=fixed.2.2.2.2
  change slot .preferEarlier (rawEdge oldPenRule old) pool none first second tail k=k
  simp only [slot,h,j,l]
theorem oldFirst (post:List (K F)) (x:Fr F) (mem:x∈scanLocalFractals (old++post)) :
    ¬ (penPivots.preferPivot .preferEarlier x second=true ∧ rawEdge oldPenRule (old++post) first x=true) := by
  rintro ⟨pr,edge⟩
  have b:=fixed.2.2.2.1
  obtain ⟨bk,bv⟩:=Prod.mk.inj b
  have early:x.first<second.first:=by
    simp only [penPivots.preferPivot,penPivots.betterExtreme,bk,bv,reduceCtorEq,ite_false,
      Fin.not_lt_zero,decide_false,Bool.and_false,Bool.false_or,Bool.and_eq_true,ite_true,decide_eq_true_eq] at pr
    exact pr.2
  obtain ⟨extra,eq,late⟩:=suffixScan old post
  rcases List.mem_append.mp (eq ▸ mem) with m|m
  · have n:=List.all_eq_true.mp fixed.2.2.2.2.2.2.2 x m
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
end Orbit
end

section
open Chan.Defs Chan.Defs.Base Chan.Defs.Order ScanCore Chan.Proofs.KlineBasics Fold Guard Cycle.Checked
open Drop

namespace Orbit
theorem anchorCert (s:st F) (ok:TopTwo (fun w=>cert w=true) s):
    ∃t,Anchor.anchor s=first::second::t ∧ bottom∈t.map mark := by
  match s with
  | []|[_]=>contradiction
  | a::b::r=>exact (certSpec _).mp (ok.1 a.first (by simp [members]))
def low (n:Nat):=Cycle.repeatWord pulseBlock n
theorem lowAdd (n k:Nat):low (n+k)=low n++low k:=by
  induction k with
  | zero=>simp [low,Cycle.repeatWord]
  | succ k ih=>change low (n+k)++pulseBlock = low n++(low k++pulseBlock);rw [ih,List.append_assoc]
end Orbit
end

section
open Chan.Defs Chan.Defs.Base Chan.Defs.Order ScanCore Chan.Proofs.KlineBasics Fold Guard Guard.Market
open Drop Cycle.Checked

namespace Orbit
set_option maxRecDepth 22000
def s₄:=stack oldPenRule old
def leader:=(s₄[0]'(by decide +kernel)).first
def below:=s₄[1]'(by decide +kernel)
def deeper:=s₄.drop 2
abbrev frame (alt:List (Fr F × Path)):C F:=⟨leader,alt⟩
def stage (s:st F):Prop:=∃alt,s=frame alt::below::deeper ∧ Records (fun w=>cert w=true) (frame alt)
def short (w:Path):Bool:= match w.reverse with
  | a::b::_::_=>decide (a=first ∧ b=second)
  | _=>false
theorem entry:
    s₄=(frame (s₄[0]'(by decide +kernel)).laterRev)::below::deeper ∧
    (members (s₄[0]'(by decide +kernel))).all (fun m=>cert (m.1::m.2))=true ∧
    (members below).all (fun m=>short (m.1::m.2))=true ∧
    leader.1∈pool ∧ leader.1.center=16 ∧ leader.1.middle.range=A ∧ mark leader.1=bottom ∧
    mark below.first.1=(.top,1) ∧ deeper.length=2 ∧ old.length=21:=by
  refine ⟨rfl,?_⟩;decide +kernel

theorem entryStage:stage s₄:=by
  refine ⟨_,entry.1,?_⟩
  exact List.all_eq_true.mp entry.2.1
theorem fourth (x:Fr F) (w:Path) (sm:penPivots.equalExtreme x leader.1=true) (sh:short w=true):
    cert (x::w)=true:=by
  have m:mark x=bottom:=by rw [←entry.2.2.2.2.2.2.1];simpa [mark,penPivots.equalExtreme] using sm
  cases e:w.reverse with
  | nil=>simp [short,e] at sh
  | cons a t=>cases t with
    | nil=>simp [short,e] at sh
    | cons b rest=>cases rest with
      | nil=>simp [short,e] at sh
      | cons c r=>simp [short,e] at sh;obtain ⟨rfl,rfl⟩:=sh
                  apply (certSpec _).mpr;exact ⟨(c::r)++[x],by simp [e],by simp [m]⟩

theorem toHigh (h:List B) (post:List (K F)) (eq:norm pol h=old++post) (x:Fr F)
    (mx:x∈scanLocalFractals (norm pol h)) (late:20≤x.center) (hi:mark x=top):E pol h leader.1 x=true:=by
  obtain ⟨k,v⟩:=Prod.mk.inj hi
  obtain ⟨kd,vd⟩:=Prod.mk.inj entry.2.2.2.2.2.2.1
  have mid:=entry.2.2.2.2.2.1
  have center:=entry.2.2.2.2.1
  have sub:pool<+:scanLocalFractals (norm pol h):=by
    obtain ⟨more,z,_⟩:=suffixScan old post;exact ⟨more,by rw [eq,z];rfl⟩
  have my:=sub.subset entry.2.2.2.1
  have order:leader.1.first+3≤x.first:=by unfold LocalFractal.center at center late;omega
  have dt:=rawTime pol h _ _ my mx (by omega)
  have roomX:=shapeRoom x
  change x.kind=.top at k
  change leader.1.kind=.bottom at kd
  have hh: x.middle.range.hi=2:=by simpa [LocalFractal.extreme,k] using v
  change (if x.kind=.top then 0<x.middle.range.lo else x.middle.range.hi<2) at roomX
  simp only [k,ite_true] at roomX
  apply decide_eq_true
  refine ⟨by simp [kd,k],order,by change leader.1.center+4≤x.center;omega,by change leader.1.extremeAt+1+0≤x.extremeAt;omega,?_,by simp [oldPenRule],?_⟩
  · simp only [kd,ite_true,mid,Bar.strictUp,hh];exact ⟨roomX,by decide⟩
  · apply List.all_eq_true.mpr;intro q _
    change leader.1.extreme=0 at vd;change x.extreme=2 at v
    simp [vd,v,Fin.le_def]; have:=q.range.hi.isLt;omega

theorem phaseStep (h:List B) (post:List (K F)) (eq:norm pol h=old++post) (x:Fr F) (mx:x∈scanLocalFractals (norm pol h))
    (late:20≤x.center) (s:st F) (ph:stage s):
    let new:=applied (localPlan (E pol h) x s) x s
    stage new ∨ (5≤new.length ∧ TopTwo (fun w=>cert w=true) new) := by
  obtain ⟨alt,rfl,g⟩:=ph
  let c:=frame alt
  have size:=entry.2.2.2.2.2.2.2.2.1
  have same:stage (c::below::deeper):=⟨alt,rfl,g⟩
  have sr:Records (fun w=>short w=true) below:=List.all_eq_true.mp entry.2.2.1
  change (stage _ ∨ _)
  simp only [localPlan,List.head?_cons]
  split
  · rename_i matchx
    cases l:link (E pol h · x) (some below) with
    | none=>exact .inl same
    | some w=>exact .inl ⟨_,rfl,aug _ x w c g (fourth x w matchx (linkProps _ _ _ _ _ sr l))⟩
  · split
    · have nb:penPivots.betterExtreme x (frame alt).first.1=false:=cannotBeat _ _ (.inl entry.2.2.2.2.2.2.1)
      simp only [undo₁,nb,Bool.false_eq_true,ite_false];exact .inl same
    · cases l:link (E pol h · x) (some (frame alt)) with
      | some w=>exact .inr ⟨by simp [applied,size],oneRecord _ x w (grows _ _ (linkProps _ _ _ _ _ g l)),g⟩
      | none=>
        have nb:penPivots.betterExtreme x below.first.1=false:=by
          apply Bool.eq_false_iff.mpr;intro better
          obtain ⟨kb,vb⟩:=Prod.mk.inj entry.2.2.2.2.2.2.2.1
          change below.first.1.kind=.top at kb;change below.first.1.extreme=1 at vb
          simp only [penPivots.betterExtreme,kb,vb,ite_true,Bool.and_eq_true,decide_eq_true_eq] at better
          have hi:mark x=top:=Prod.ext better.1 (by apply Fin.ext;have lt:=better.2;have := x.extreme.isLt;change 1<x.extreme.val at lt;change x.extreme.val=2;omega)
          obtain ⟨w,ok⟩:=(found (Drop.E pol h · x) (frame alt)).mpr ⟨leader,by simp [members],toHigh h post eq x mx late hi⟩
          rw [l] at ok;contradiction
        simp only [undo₁,nb,Bool.false_eq_true,ite_false];exact .inl same
end Orbit
end

end ChanLab.Base.TernaryResidual
