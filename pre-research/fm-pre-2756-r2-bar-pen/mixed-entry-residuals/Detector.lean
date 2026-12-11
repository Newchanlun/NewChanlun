import Criteria
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec Chan.Proofs.KlineBasics R2.Future R2.TernObs T3Local
namespace Mixed
abbrev B:=Bar F
structure DState where
  lag2:Option B
  lag1:Option B
  pending:Option B
  dir:Chan.Defs.Alt.Dir
  seen:Bool
  deriving DecidableEq

def pulse (r s:Option B) (a:B):Bool:=match r,s with
  | some p,some q=>decide (R2.SegEmpty.Raw.wmark p q a=some top)
  | _,_=>false
def feed (d:DState) (b:B):DState:=
  match d.pending with
  | none=>{d with pending:=some b}
  | some a=>if hasInclusion a b then {d with pending:=some (R2.SegEmpty.Raw.combine d.dir a b)}
    else ⟨d.lag1,some a,some b,if a.hi<b.hi then .up else .down,d.seen || pulse d.lag2 d.lag1 a⟩
def read (d:DState):Bool:= !(d.seen || d.pending.any (pulse d.lag2 d.lag1))
def watch (cut:Nat) (rev:List (K F)):Bool:=decide (top∈(((scanLocalFractals rev.reverse).drop cut).map mark))
def project (cut:Nat) (k:KlineState F):DState:=
  ⟨R2.SegEmpty.Raw.takeR k.doneRev.tail,R2.SegEmpty.Raw.takeR k.doneRev,k.pending.map MergedBar.range,k.dir,watch cut k.doneRev⟩
def count (k:KlineState F):Nat:=(scanLocalFractals k.doneRev.reverse).length

theorem oneWin (i:Nat) (c b a:K F):
    decide (top∈(window3 i c b a).map mark)=decide (R2.SegEmpty.Raw.wmark c.range b.range a.range=some top):=by
  have bridge:R2.SegEmpty.Raw.wmark c.range b.range a.range =
      (R2.Head.turn c.range b.range a.range).map (fun k=> (k,if k=.top then b.range.hi else b.range.lo)):=by
    cases h:classifyTriple c.range b.range a.range with
    | none=>simp only [R2.Head.turn,R2.SegEmpty.Raw.wmark,h,Option.map_none]
    | some v=>cases v <;> simp only [R2.Head.turn,R2.SegEmpty.Raw.wmark,h,Option.map_none,Option.map_some,ite_true,ite_false,reduceCtorEq]
  rw [bridge];rcases R2.Head.winCases i c b a with ⟨w,t⟩|⟨x,w,_,m,t⟩
  · rw [w,t];rfl
  · rw [w,t];cases k:x.kind <;> simp [mark,LocalFractal.extreme,k,m,eq_comm]
theorem snocSeen (cut:Nat) (r:List (K F)) (a:K F) (bd:cut≤(scanLocalFractals r.reverse).length):
    watch cut (a::r)= (watch cut r || pulse (R2.SegEmpty.Raw.takeR r.tail) (R2.SegEmpty.Raw.takeR r) a.range):=by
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
    · exact ⟨by simp [KlineState.step,feed,project,incl,R2.SegEmpty.Raw.rangeComb,MergedBar.singleton],by simpa [count,KlineState.step,incl] using bd⟩
    · refine ⟨?_,?_⟩
      · simp [KlineState.step,feed,project,incl,R2.SegEmpty.Raw.takeR,MergedBar.singleton]
        simpa [R2.SegEmpty.Raw.takeR] using snocSeen cut r a bd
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
  let k:=R2.Head.stream p h
  ⟨R2.SegEmpty.Raw.takeR k.doneRev.tail,R2.SegEmpty.Raw.takeR k.doneRev,k.pending.map MergedBar.range,k.dir,false⟩
theorem sealed (p:InitIncludePolicy) (h:List B):
    (R2.Head.stream p h).doneRev.reverse=stableBars p h:=by
  let k:=R2.Head.stream p h
  have z:k.read=norm p h:=klineMachine_refines p h
  change k.doneRev.reverse=(norm p h).dropLast
  rw [←z]
  cases hp:k.pending with
  | none=>have er:k.doneRev=[]:=R2.Head.sane p h hp
          simp [KlineState.read,hp,er]
  | some a=>simp [KlineState.read,hp]

theorem detector (p:InitIncludePolicy) (h u:List B):
    read (u.foldl feed (startAt p h))= !decide (top∈(Extra p h u).map mark):=by
  let k:=R2.Head.stream p h
  let N:=count k
  have init:project N k=startAt p h:=by
    simp only [project,startAt,watch,N,count,k,List.drop_length,List.map_nil,List.not_mem_nil,decide_false]
  have after:u.foldl KlineState.step k=R2.Head.stream p (h++u):=by
    simp only [R2.Head.stream,Machine.run,List.foldl_append,k];rfl
  obtain ⟨go,bd⟩:=extendProject u N k le_rfl
  rw [init,after] at go;rw [after] at bd;rw [←go,flush N _ bd (R2.Head.sane p (h++u))]
  change (!decide (top∈((scanLocalFractals ((klineMachine p).run (h++u)).read).drop N).map mark))=_
  rw [show ((klineMachine p).run (h++u)).read=norm p (h++u) from klineMachine_refines p _]
  simp only [N,count,k,sealed,Extra];rfl

theorem waitingMachine (p:InitIncludePolicy) (h:List B) (a b:Fr F) (ok:Waiting p h a b) (u:List B):
    bit p .preferEarlier (h++u)=read (u.foldl feed (startAt p h)):=(law p h a b ok u).trans (detector p h u).symm
#print axioms waitingMachine
end Mixed
