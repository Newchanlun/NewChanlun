module

public import ChanLab.Proved.Base.MixedEntry.Front

/-! 按原生扫描更新突破位；以已封首对证明等待入口与永久非空入口。 -/

@[expose] public section

namespace ChanLab.Base.TernaryResidual

section
open Chan.Defs Chan.Defs.Base Chan.Defs.Order ScanCore Chan.Proofs.KlineBasics Fold Guard Drop
namespace MixedEntry
abbrev B:=Bar F
structure DState where
  lag2:Option B
  lag1:Option B
  pending:Option B
  dir:Chan.Defs.Alt.Dir
  seen:Bool
  deriving DecidableEq

def pulse (r s:Option B) (a:B):Bool:=match r,s with
  | some p,some q=>decide (PenRead.Raw.wmark p q a=some top)
  | _,_=>false
def feed (d:DState) (b:B):DState:=
  match d.pending with
  | none=>{d with pending:=some b}
  | some a=>if hasInclusion a b then {d with pending:=some (PenRead.Raw.combine d.dir a b)}
    else ⟨d.lag1,some a,some b,if a.hi<b.hi then .up else .down,d.seen || pulse d.lag2 d.lag1 a⟩
def read (d:DState):Bool:= !(d.seen || d.pending.any (pulse d.lag2 d.lag1))
def watch (cut:Nat) (rev:List (K F)):Bool:=decide (top∈(((scanLocalFractals rev.reverse).drop cut).map mark))
def project (cut:Nat) (k:KlineState F):DState:=
  ⟨PenRead.Raw.takeR k.doneRev.tail,PenRead.Raw.takeR k.doneRev,k.pending.map MergedBar.range,k.dir,watch cut k.doneRev⟩
def count (k:KlineState F):Nat:=(scanLocalFractals k.doneRev.reverse).length

theorem oneWin (i:Nat) (c b a:K F):
    decide (top∈(window3 i c b a).map mark)=decide (PenRead.Raw.wmark c.range b.range a.range=some top):=by
  have bridge:PenRead.Raw.wmark c.range b.range a.range =
      (Cycle.turn c.range b.range a.range).map (fun k=> (k,if k=.top then b.range.hi else b.range.lo)):=by
    cases h:classifyTriple c.range b.range a.range with
    | none=>simp only [Cycle.turn,PenRead.Raw.wmark,h,Option.map_none]
    | some v=>cases v <;> simp only [Cycle.turn,PenRead.Raw.wmark,h,Option.map_none,Option.map_some,ite_true,ite_false,reduceCtorEq]
  rw [bridge];rcases Cycle.winCases i c b a with ⟨w,t⟩|⟨x,w,_,m,t⟩
  · rw [w,t];rfl
  · rw [w,t];cases k:x.kind <;> simp [mark,LocalFractal.extreme,k,m,eq_comm]
theorem snocSeen (cut:Nat) (r:List (K F)) (a:K F) (bd:cut≤(scanLocalFractals r.reverse).length):
    watch cut (a::r)= (watch cut r || pulse (PenRead.Raw.takeR r.tail) (PenRead.Raw.takeR r) a.range):=by
  unfold watch
  simp only [scanSnoc,List.drop_append_of_le_length bd,List.map_append,List.mem_append]
  have both (a b:Prop) [Decidable a] [Decidable b]:decide (a ∨ b)=(decide a || decide b):=by by_cases h:a <;> simp [h]
  rw [both];congr 1
  cases r with
  | nil=>rfl
  | cons b t=>cases t with
    | nil=>rfl
    | cons c s=>exact oneWin _ c b a

theorem stepProject (cut:Nat) (k:KlineState F) (b:B) (bd:cut≤count k):
    project cut (k.step b)=feed (project cut k) b ∧ cut≤count (k.step b):=by
  rcases k with ⟨r,p,d,n⟩
  cases p with
  | none=>exact ⟨rfl,bd⟩
  | some a=>
    change cut≤(scanLocalFractals r.reverse).length at bd
    by_cases incl:hasInclusion a.range b
    · exact ⟨by simp [KlineState.step,feed,project,incl,PenRead.Raw.rangeComb,MergedBar.singleton],by simpa [count,KlineState.step,incl] using bd⟩
    · refine ⟨?_,?_⟩
      · simp [KlineState.step,feed,project,incl,PenRead.Raw.takeR,MergedBar.singleton]
        simpa [PenRead.Raw.takeR] using snocSeen cut r a bd
      · simp only [KlineState.step,incl,ite_false,count,scanSnoc,List.length_append];omega
theorem extendProject (u:List B) (cut:Nat) (k:KlineState F) (bd:cut≤count k):
    project cut (u.foldl KlineState.step k)=u.foldl feed (project cut k) ∧ cut≤count (u.foldl KlineState.step k):=by
  induction u generalizing k with
  | nil=>exact ⟨rfl,bd⟩
  | cons x t ih=>obtain ⟨a,b⟩:=stepProject cut k x bd
                 simpa only [List.foldl_cons,←a] using ih _ b
theorem flush (cut:Nat) (k:KlineState F) (bd:cut≤count k) (sane:k.pending=none→k.doneRev=[]):
    read (project cut k)= !decide (top∈((scanLocalFractals k.read).drop cut).map mark):=by
  rcases k with ⟨r,p,d,n⟩
  cases p with
  | none=>have er:r=[]:=sane rfl;subst r;simp [read,project,watch,KlineState.read,scanLocalFractals,scanFractalsFrom]
  | some a=>change (!(watch cut r || pulse _ _ a.range))=(!(watch cut (a::r)))
            rw [snocSeen _ _ _ bd];rfl

def startAt (p:InitIncludePolicy) (h:List B):DState:=
  let k:=Cycle.stream p h
  ⟨PenRead.Raw.takeR k.doneRev.tail,PenRead.Raw.takeR k.doneRev,k.pending.map MergedBar.range,k.dir,false⟩
theorem sealed (p:InitIncludePolicy) (h:List B):
    (Cycle.stream p h).doneRev.reverse=stableBars p h:=by
  let k:=Cycle.stream p h
  have z:k.read=norm p h:=Cycle.stream_read p h
  change k.doneRev.reverse=(norm p h).dropLast
  rw [←z]
  cases hp:k.pending with
  | none=>have er:k.doneRev=[]:=Cycle.sane p h hp
          simp [KlineState.read,hp,er]
  | some a=>simp [KlineState.read,hp]

theorem detector (p:InitIncludePolicy) (h u:List B):
    read (u.foldl feed (startAt p h))= !decide (top∈(Extra p h u).map mark):=by
  let k:=Cycle.stream p h
  let N:=count k
  have init:project N k=startAt p h:=by
    simp only [project,startAt,watch,N,count,k,List.drop_length,List.map_nil,List.not_mem_nil,decide_false]
  have after:u.foldl KlineState.step k=Cycle.stream p (h++u):=by
    simp only [Cycle.stream,List.foldl_append,k]
  obtain ⟨go,bd⟩:=extendProject u N k le_rfl
  rw [init,after] at go;rw [after] at bd;rw [←go,flush N _ bd (Cycle.sane p (h++u))]
  change (!decide (top∈((scanLocalFractals (Cycle.stream p (h++u)).read).drop N).map mark))=_
  rw [show (Cycle.stream p (h++u)).read=norm p (h++u) from Cycle.stream_read p _]
  simp only [N,count,k,sealed,Extra];rfl

theorem waitingMachine (p:InitIncludePolicy) (h:List B) (a b:Fr F) (ok:Waiting p h a b) (u:List B):
    emptyAt p .preferEarlier (h++u)=read (u.foldl feed (startAt p h)):=(law p h a b ok u).trans (detector p h u).symm
end MixedEntry
end

section
open Chan.Defs Chan.Defs.Base Chan.Defs.Order ScanCore Fold Guard Drop
namespace MixedEntry
def Wide (a b:Fr F) (w:Path):Prop:=Prefix a b w ∧ 4≤w.length
theorem firstLive {bs:List (K F)} {a b:Fr F} {xs:Path} (str:mark a=bottom)
    (front:Front a b xs) (len:4≤xs.length) (g:xs.IsChain (ValidPenPair oldPenRule bs)):live (xs.map mark):=by
  obtain ⟨c,t,rfl⟩:=front
  cases t with
  | nil=>simp at len
  | cons d r=>
    have ab:=geo (List.isChain_cons_cons.mp g).1;have bc:=geo (List.isChain_cons_cons.mp g.tail).1
    have cd:=geo (List.isChain_cons_cons.mp g.tail.tail).1
    have ne₁:=ab.1;have ne₂:=bc.1;have ne₃:=cd.1
    have kd:d.kind=.top:=by
      have kc:=congrArg Prod.fst str
      change a.kind=.bottom at kc
      change a.kind≠b.kind at ne₁;change b.kind≠c.kind at ne₂;change c.kind≠d.kind at ne₃
      cases i:b.kind <;> cases j:c.kind <;> cases k:d.kind <;> simp_all
    have z:0<d.extreme:=by simpa [zone,mark,kd] using (zones cd).2
    exact ⟨mark d,by simp,by rw [str];simpa [mark,kd,hit,bottom,dir,advances] using z⟩
structure Core (p:InitIncludePolicy) (h:List B) (a b:Fr F):Prop where
  pin:Pin (stableBars p h) a b
  deep:5≤(base p h).length
  low:Lows (base p h)
  paths:TopTwo (Wide a b) (base p h)
theorem common {p h a b} (c:Core p h a b) (f:mark a=weak)
    (e:∀x∈scanLocalFractals (stableBars p h),mark x=top→x.first<b.first+8):Waiting p h a b:=by
  refine ⟨c.pin,f,e,c.deep,c.low,?_⟩;have z:=c.paths
  generalize base p h=s at z ⊢
  match s with
  | []|[_]=>contradiction
  | d::g::t=>exact ⟨fun x m=>(z.1 x m).1,fun x m=>(z.2 x m).1⟩
theorem permanentAt (p:InitIncludePolicy) (h:List B) (a b:Fr F) (pin:Pin (stableBars p h) a b)
    (deep:5≤(base p h).length) (paths:TopTwo (Wide a b) (base p h)) (str:mark a=bottom) (u:List B):
    emptyAt p .preferEarlier (h++u)=false := by
  have wideUp (a b x:Fr F) (w:Path) (p:Wide a b w):Wide a b (x::w):=⟨prefixUp _ _ _ _ p.1,by have:=p.2;simp only [List.length_cons];omega⟩
  let old:=stableBars p h;let bs:=norm p (h++u)
  obtain ⟨r,eq,sc,bnd⟩:=cut p h u
  rcases carry (Wide a b) (wideUp a b) p (h++u) (scanLocalFractals old) (Extra p h u) sc
    ⟨bnd ▸ deep,bnd ▸ paths⟩ with lock|good
  · exact lockedRead _ _ _ lock
  · have route:Front a b (Anchor.anchor (stack oldPenRule bs)) ∧ 4≤(Anchor.anchor (stack oldPenRule bs)).length:=by
      generalize stE:stack oldPenRule bs=s at *
      match s with
      | []|[_]=>contradiction
      | d::e::t=>
        have pair:=good.1 d.first (by simp [members])
        exact ⟨pair.1,by simpa only [Anchor.anchor,List.head?_cons,Option.map_some,Option.getD_some,List.length_reverse] using pair.2⟩
    have finalFront:Front a b (penPivots oldPenRule bs .preferEarlier):=by
      change Front a b (penPivots.saturatePivots .preferEarlier (rawEdge oldPenRule bs) (scanLocalFractals bs) _ (Anchor.anchor (stack oldPenRule bs)))
      change bs=old++r at eq;rw [eq] at route ⊢;exact saturatedFront pin _ _ _ route.1
    have em:Emb (Anchor.anchor (stack oldPenRule bs)) (penPivots oldPenRule bs .preferEarlier):=satEmbed _ _ _ _ _
    have yes:=firstLive str finalFront (route.2.trans (embedSize em)) (Chan.Proofs.PenBridge.penPivots_isChain_validPenPair oldPenRule bs .preferEarlier)
    simpa only [emptyAt,rows] using (trueGate oldPenRule bs .preferEarlier).mpr yes

def pinB (old:List (K F)) (a b:Fr F):Bool:=
  let ds:=scanLocalFractals old;let e:=rawEdge oldPenRule old
  decide (a∈ds ∧ b∈ds ∧ mark b=top ∧ beforeChoice e ds none a b=none ∧ preferChoice .preferEarlier e ds none a b=none ∧ midChoice e ds a b=none) &&
  ds.all (fun x=> !(penPivots.preferPivot .preferEarlier x b && e a x))
def wideB (a b:Fr F) (w:Path):Bool:=match w.reverse with
  | i::j::_::_::_=>decide (i=a ∧ j=b)
  | _=>false
def coreB (p:InitIncludePolicy) (h:List B) (a b:Fr F):Bool:=
  let old:=stableBars p h;let s:=base p h
  pinB old a b && decide (5≤s.length) && match s with
    | i::j::_=>decide (Low (mark i.first.1) ∧ Low (mark j.first.1)) &&
      [i,j].all (fun f=>(members f).all (fun m=>wideB a b (m.1::m.2)))
    | _=>false
theorem coreOK {p h a b} (yes:coreB p h a b=true):Core p h a b:=by
  have pinOK {old a b} (z:pinB old a b=true):Pin old a b:=by
    simp only [pinB,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at z
    obtain ⟨⟨m,n,q,v,w,j⟩,r⟩:=z
    exact ⟨m,n,q,v,w,j,fun x mx bad=>by have :=r x mx;rw [bad.1,bad.2] at this;contradiction⟩
  have wideOK {a b w} (yes:wideB a b w=true):Wide a b w:=by
    generalize eq:w.reverse=v at yes
    have len:=List.length_reverse (as:=w)
    rw [eq] at len
    match v with
    | []|[_]|[_,_]|[_,_,_]=>simp [wideB,eq] at yes
    | i::j::k::l::t=>
      have ⟨xi,xj⟩:i=a ∧ j=b:=by simpa only [wideB,eq,decide_eq_true_eq] using yes
      exact ⟨⟨k,l::t,by simpa only [xi,xj] using eq⟩,by simp only [List.length_cons] at len;omega⟩
  simp only [coreB,Bool.and_eq_true,decide_eq_true_eq] at yes
  obtain ⟨⟨pin,height⟩,rest⟩:=yes
  refine ⟨pinOK pin,height,?_,?_⟩
  all_goals
    generalize base p h=s at rest ⊢
    cases s with
    | nil=>contradiction
    | cons i ls=>cases ls with
      | nil=>contradiction
      | cons j t=>
        simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_cons,List.all_nil,Bool.and_true,List.all_eq_true] at rest
        first | exact rest.1 | exact ⟨fun m hm=>wideOK ((rest.2.1 _ hm)),fun m hm=>wideOK ((rest.2.2 _ hm))⟩
def earlyB (old:List (K F)) (b:Fr F) := (scanLocalFractals old).all
  (fun x=>decide (mark x=top → x.first<b.first+8))
theorem earlyOK {old b} (ok:earlyB old b=true):
    ∀x∈scanLocalFractals old,mark x=top → x.first<b.first+8:=by simpa only [earlyB,List.all_eq_true,decide_eq_true_eq] using ok
end MixedEntry
end

end ChanLab.Base.TernaryResidual
